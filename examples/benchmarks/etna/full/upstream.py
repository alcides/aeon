"""Compile the pinned Etna implementations and all their annotated mutants.

Only run this on a trusted checkout. Haskell sources are compiled in a
temporary directory. Each generated executable reads (property, argument)
pairs and reports the reference outcome followed by each mutant outcome.
"""

from pathlib import Path
import re
import subprocess

REVISION = "f22b56be223b88a277f2823fb4c69867ccc53199"
MODULES = {
    "bst": ("Impl",),
    "rbt": ("Impl",),
    "stlc": ("Impl",),
    "fsub": ("Impl", "Util", "Type"),
    "luparser": ("LuParser", "PrettyPrinter"),
}
MARKER = re.compile(r"\{-!!\s*(\w+)\s*-\}")


def mutate(text, name):
    marker = next((m for m in MARKER.finditer(text) if m[1] == name), None)
    if not marker:
        return text
    start = list(re.finditer(r"(?m)^[ \t]*\{-!\s*-\}.*?\n", text[: marker.start()]))[-1]
    end = MARKER.search(text, start.end())
    replacement = re.match(r"\s*\{-! *\n(.*?)\n[ \t]*-\}", text[marker.end() :], re.S)
    assert end and replacement, name
    # The second no-balance annotation calls the Either-returning wrapper
    # where a Tree is required. Mirror the first mutation's recursive ins.
    new = replacement[1].replace("(insert x vx b)", "(ins x vx b)")
    new = new.replace("FieldName <$> nameP", "FieldName <$> (VarName <$> nameP)")
    return text[: start.start()] + new + "\n" + text[end.start() :]


def compile_suite(root: Path, work: Path, workload: str):
    directory = "LuParser" if workload == "luparser" else workload.upper()
    prefix = f"workloads/Haskell/{directory}/src"

    def read(module):
        return subprocess.check_output(["git", "-C", str(root), "show", f"{REVISION}:{prefix}/{module}.hs"], text=True)

    work.mkdir(parents=True, exist_ok=True)
    spec = read("Spec")
    props = re.findall(r"^(prop_\w+) :: Task", spec, re.M)
    texts = {m: read(m) for m in MODULES[workload]}
    names = ["reference"] + [n for s in texts.values() for n in MARKER.findall(s)]
    assert len(set(names)) == len(names)
    if workload == "luparser":
        for m in ("Level", "LuSyntax", "Parser"):
            code = read(m)
            if m == "LuSyntax":
                code = code.replace("deriving (", "deriving (Read, ")
                code = code.replace("deriving\n    ( Eq", "deriving\n    ( Read, Eq")
            (work / f"{m}.hs").write_text(code)
        spec = spec.replace("import Test.QuickCheck qualified as QC", "")
    (work / "Bridge.hs").write_text("""module Bridge where
type Task a = a -> Maybe Bool
infixr 0 -->
(-->) :: Bool -> Bool -> Maybe Bool
pre --> ok = if pre then Just ok else Nothing
""")
    imports = []
    calls = []
    for i, name in enumerate(names):
        variants = dict(texts, Spec=spec)
        for mod, text in variants.items():
            text = mutate(text, name).replace("import Etna.Lib", "import Bridge")
            text = text.replace("import GHC.Base (eqChar)", "").replace("eqChar", "(==)")
            for other in variants:
                text = re.sub(rf"\b{other}\b", f"{other}{i}", text)
            if mod == "Spec":
                text += "\nrun :: String -> String -> Maybe Bool\n"
                for prop in props:
                    text += f'run "{prop}" s = {prop} (read s)\n'
            (work / f"{mod}{i}.hs").write_text(text)
        imports.append(f"import qualified Spec{i}")
        calls.append(f"Spec{i}.run p s")
    main = (
        """module Main where
import Control.Exception
import System.Timeout
"""
        + "\n".join(imports)
        + """
outcome :: Maybe Bool -> IO Char
outcome v = catch (do
    r <- timeout 100000 (evaluate (case v of Nothing -> '-'; Just True -> 'P'; Just False -> 'F'))
    return (maybe 'T' id r)) handler
  where handler :: SomeException -> IO Char
        handler _ = return 'E'
run line = do
  let (p,s) = break (== ' ') line
  results <- mapM outcome ["""
        + ",".join(calls)
        + """]
  putStrLn results
main = getContents >>= mapM_ run . lines
"""
    )
    (work / "Main.hs").write_text(main)
    subprocess.run(["ghc", "-j4", "-v0", "-w", "-O0", "Main.hs", "-o", "replay"], cwd=work, check=True)
    return props, names


def lua_value(node):
    import json

    tag, *a = node
    tag = tag.removeprefix("Lua_")

    def ident(i):
        return f'(VarName "x{i}")'

    if tag in ("noFields", "named", "keyed", "stop", "sequence"):
        items = []
        block = tag in ("stop", "sequence")
        while tag not in ("noFields", "stop"):
            if tag == "sequence":
                items.append(lua_value(a[0]))
            elif tag == "named":
                items.append(f"(FieldName {ident(a[0])} {lua_value(a[1])})")
            else:
                items.append(f"(FieldKey {lua_value(a[0])} {lua_value(a[1])})")
            tag, *a = a[-1]
            tag = tag.removeprefix("Lua_")
        fields = "[" + ",".join(items) + "]"
        return f"(Block {fields})" if block else fields
    if tag == "ident":
        return f"(Name {ident(a[0])})"
    if tag == "dot":
        return f"(Dot {lua_value(a[0])} {ident(a[1])})"
    if tag == "unary":
        op = ("Neg", "Not", "Len")[a[0]]
        return f"(Op1 {op} {lua_value(a[1])})"
    if tag == "binary":
        op = "Plus Minus Times Divide Modulo Eq Gt Ge Lt Le Concat".split()[a[1]]
        return f"(Op2 {lua_value(a[0])} {op} {lua_value(a[2])})"
    name = {
        "nilVal": "NilVal",
        "intVal": "IntVal",
        "boolVal": "BoolVal",
        "stringVal": "StringVal",
        "index": "Proj",
        "value": "Val",
        "variable": "Var",
        "table": "TableConst",
        "skip": "Empty",
        "assign": "Assign",
        "branch": "If",
        "loop": "While",
        "repeatBlock": "Repeat",
    }[tag]
    fields = [lua_value(v) if isinstance(v, tuple) else json.dumps(v) if isinstance(v, str) else str(v) for v in a]
    return "(" + " ".join([name, *fields]) + ")"


def serialize(w, args):
    from .calculus import elaborate

    def tree(v):
        if isinstance(v, bool):
            return f"(Val {v})"
        if isinstance(v, int):
            return f"(Key ({v}))"
        if v[0] == "Tree_empty":
            return "E"
        color = "" if w == "bst" else "B " if v[3] else "R "
        return f"(T {color}{tree(v[-2])} {tree(v[1])} {tree(v[2])} {tree(v[-1])})"

    def term(v):
        if not isinstance(v, tuple):
            return str(v)
        name = {
            "bool": "TBool",
            "top": "Top",
            "arr": "TFun" if w == "stlc" else "Arr",
            "tv": "TVar",
            "all": "All",
            "lit": "Bool",
            "var": "Var",
            "abs": "Abs",
            "app": "App",
            "tabs": "TAbs",
            "tapp": "TApp",
        }[v[0]]
        return "(" + " ".join([name, *map(term, v[1:])]) + ")"

    if w in ("bst", "rbt"):
        return "(" + ",".join(map(tree, args)) + ")"
    if w == "luparser":
        return lua_value(args[0])
    return term(elaborate(args[0], w == "fsub"))
