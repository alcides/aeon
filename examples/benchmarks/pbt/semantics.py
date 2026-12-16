"""Independent transition oracles for the typed language and its stack code."""

import operator

OPS = {
    "plus": operator.add,
    "minus": lambda a, b: max(0, a - b),
    "times": operator.mul,
    "le": operator.le,
    "eq": operator.eq,
    "both": operator.and_,
}


def store(s):
    out = {}
    while len(s) > 1:
        tag, key, value, s = s
        out.setdefault((tag, key), value)
    return {k: v for k, v in out.items() if v}


def pack(env):
    s = ("State_initial",)
    for (tag, key), value in env.items():
        s = (tag, key, value, s)
    return s


def derive(e, s):
    env = store(s)
    todo = [e]
    values = []
    while todo:
        node = todo.pop()
        if isinstance(node, str):
            if node == "neg":
                values.append(not values.pop())
            else:
                r = values.pop()
                values.append(OPS[node](values.pop(), r))
            continue
        tag = node[0].split("_")[1]
        if tag in ("lit", "truth"):
            values.append(node[1])
        elif tag == "var":
            values.append(env.get(("State_number", node[1]), 0))
        elif tag == "read":
            values.append(env.get(("State_flag", node[1]), False))
        else:
            todo.extend((tag, *reversed(node[1:])))
    (result,) = values
    return result


def command(cmd, s, transition):
    """Compare every Aeon step with an independent control stack and map.
    A repeated configuration is a cycle. Non-repeating divergence is left
    to the runner watchdog, never reported as a successful termination.
    """
    work = ("Tasks_run", cmd, ("Tasks_end",))
    env = store(s)
    seen = set()
    while len(work) > 1:
        key = (work, frozenset(env.items()))
        if key in seen:
            return True
        seen.add(key)
        s = pack(env)
        _, next_work, next_state = transition(("Config_config", work, s))
        _, current, rest = work
        match current:
            case ("Command_skip",):
                pass
            case ("Command_assign" | "Command_setFlag", i, e):
                k = ("State_number" if current[0] == "Command_assign" else "State_flag", i)
                v = derive(e, s)
                if v:
                    env[k] = v
                else:
                    env.pop(k, None)
            case ("Command_seq", a, b):
                rest = ("Tasks_run", a, ("Tasks_run", b, rest))
            case ("Command_branch", t, a, b):
                rest = ("Tasks_run", a if derive(t, s) else b, rest)
            case ("Command_loop", t, body):
                if derive(t, s):
                    rest = ("Tasks_run", body, work)
            case _:
                raise ValueError(current)
        if rest != next_work or store(next_state) != env:
            return False
        work = rest
    return True


def successors(e, s):
    match e:
        case ("Expr_lit", _):
            return
        case ("Expr_var", _):
            yield ("Expr_lit", derive(e, s))
        case (op, l, r):
            for x in successors(l, s):
                yield (op, x, r)
            if l[0] == "Expr_lit":
                for y in successors(r, s):
                    yield (op, l, y)
                if r[0] == "Expr_lit":
                    yield ("Expr_lit", OPS[op[5:]](l[1], r[1]))


def deterministic(e, s):
    expected = derive(e, s)
    while e[0] != "Expr_lit":
        steps = list(successors(e, s))
        if len(steps) != 1:
            return False
        e = steps[0]
    return e[1] == expected and not list(successors(e, s))


def values(stack):
    result = []
    while len(stack) > 1:
        _, top, stack = stack
        result.append(top)
    return result[::-1]


def stack(code, s, initial, result):
    env = store(s)
    data = values(initial)
    binary = {
        "add": operator.add,
        "sub": OPS["minus"],
        "mul": operator.mul,
        "equalTo": operator.eq,
        "atMost": operator.le,
        "andOp": lambda a, b: bool(a and b),
    }
    while code[0] != "Code_halt":
        tag = code[0][5:]
        if tag == "push":
            data.append(code[1])
        elif tag == "load":
            data.append(env.get(("State_number", code[1]), 0))
        elif tag == "loadFlag":
            data.append(int(env.get(("State_flag", code[1]), False)))
        elif tag == "invert":
            if data:
                data[-1] = int(not data[-1])
        elif tag in binary:
            if len(data) >= 2:
                right = data.pop()
                data.append(int(binary[tag](data.pop(), right)))
        else:
            raise ValueError(tag)
        code = code[-1]
    return data == values(result)


def loop_free(cmd):
    pending = [cmd]
    while pending:
        node = pending.pop()
        if node[0] == "Command_loop":
            return False
        pending.extend(c for c in node[1:] if isinstance(c, tuple) and c[0].startswith("Command_"))
    return True
