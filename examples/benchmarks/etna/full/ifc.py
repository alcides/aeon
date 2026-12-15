"""One-step IFC machine and smart SSNI from Etna's Coq workload.

An instruction uses registers 0 and 1 as sources and 2 as its destination.
Labels are bit sets in the four-point diamond. The four rule fields encode
the two sides of a flow check, the result label and the new PC label.
"""

from dataclasses import dataclass
import json
from pathlib import Path
from typing import NamedTuple

RULES = json.loads(Path(__file__).with_name("rules.json").read_text())
OPS = tuple(name for name in RULES if "_" not in name)


class Pointer(NamedTuple):
    block: int
    stamp: int
    offset: int


@dataclass(frozen=True)
class State:
    code: tuple
    pc: tuple
    regs: tuple
    stack: tuple
    memory: dict


def flows(a, b):
    return a & b == a


def view(st, obs):
    """Project exactly the components visible to the observer."""

    def atoms(regs):
        return tuple((label, value if flows(label, obs) else None) for value, label in regs)

    heap = {
        k: (lab, atoms(cells) if flows(lab, obs) else None) for k, (lab, cells) in st.memory.items() if flows(k[1], obs)
    }
    stack = [(pc, atoms(regs), dest, label) if flows(pc[1], obs) else None for pc, regs, dest, label in st.stack]
    if flows(st.pc[1], obs):
        return st.code, heap, stack, st.pc, atoms(st.regs)
    while stack and stack[0] is None:
        stack.pop(0)
    return st.code, heap, stack


def well_formed(st):
    for obs in range(4):
        pending = []
        seen = set()

        def visit(regs):
            pending.extend(v[:2] for v, l in regs if isinstance(v, Pointer) and flows(l, obs))

        if flows(st.pc[1], obs):
            visit(st.regs)
        for pc, regs, _, _ in st.stack:
            if flows(pc[1], obs):
                visit(regs)
        while pending:
            key = pending.pop()
            if key in seen:
                continue
            seen.add(key)
            if not flows(key[1], obs):
                return False
            if key in st.memory:
                lab, cells = st.memory[key]
                if flows(lab, obs):
                    visit(cells)
    return True


def step(st, rule):
    j, pc = st.pc
    op = st.code[j]
    regs, stack, mem = st.regs, st.stack, st.memory
    (x, a), (y, b), _ = regs
    labels = (pc, a, b)
    if op == "OpBRet":
        saved, old, dest, limit = stack[0]
        x, a = regs[dest]
        labels = (pc, a, limit, saved[1])
    if op in ("OpLoad", "OpStore", "OpWrite", "OpMLab", "OpMSize"):
        frame, cells = mem[x[:2]]
        val, lab = cells[x.offset]
        labels = (pc, a, frame, lab) if op == "OpLoad" else (pc, a, frame, b, lab)
    if op == "OpAlloc":
        labels = (pc, a, b, y)

    def join(indices):
        result = 0
        for i in indices:
            result |= labels[int(i)]
        return result

    lhs, rhs, output, control = rule
    if not flows(join(lhs), join(rhs)):
        return None
    result = join(output)
    addr = j + 1
    dest = 2
    write = None
    match op:
        case "OpJump":
            addr = x
        case "OpBNZ":
            addr = j + 1 if x == 0 else j + 2
        case "OpBCall":
            stack = (((j + 1, result), regs, dest, y), *stack)
            addr = x
        case "OpBRet":
            regs, stack, addr, write = old, stack[1:], saved[0], x
        case "OpStore" | "OpWrite":
            updated = (*cells[: x.offset], (y, result), *cells[x.offset + 1 :])
            mem = {**mem, x[:2]: (frame, updated)}
        case "OpAlloc":
            stamp = pc | a | b
            block = sum(l == stamp for _, l in mem)
            write = Pointer(block, stamp, 0)
            mem = {**mem, write[:2]: (y, ((0, 0),) * x)}
        case "OpLab":
            write = a
        case "OpPcLab":
            write = pc
        case "OpPutLab":
            write = 0
        case "OpPut":
            write = 1
        case "OpMLab":
            write = frame
        case "OpMov":
            write = x
        case "OpBinOp":
            write = x + y
        case "OpLoad":
            write = val
        case "OpPGetOff":
            write = x.offset
        case "OpPSetOff":
            write = x._replace(offset=y)
        case "OpMSize":
            write = len(cells)
        case "OpNop":
            pass
        case _:
            raise ValueError(op)
    if write is not None:
        regs = (*regs[:dest], (write, result), *regs[dest + 1 :])
    return State(st.code, (addr, join(control)), regs, stack, mem)


def variation(op, pair, alternate):
    _, obs, pc, a, b, c, d, x, y = pair

    def choose(label):
        return y if alternate and not flows(label, obs) else x

    # Two frames with different labels and lengths allow a secret pointer
    # to select a different frame. Both runs share all public cells.
    memory = {(0, 0): (b, ((choose(c), c), (1, d))), (1, 0): (b ^ 1, ((2, c), (3, d), (4, d)))}
    first, second = choose(a), choose(b)
    if op in ("OpLoad", "OpStore", "OpWrite", "OpMLab", "OpMSize", "OpPGetOff", "OpPSetOff"):
        first = Pointer(first % 2, 0, first // 2 % 2)
    if op in ("OpStore", "OpWrite"):
        second, b = choose(c), c
    if op == "OpAlloc":
        first = abs(first) % 8
    if op in ("OpAlloc", "OpBCall"):
        second %= 4
    empty = ((0, 0),) * 3
    stack = (((1, c), empty, 2, b),) if op == "OpBRet" else ()
    regs = ((first, a), (second, b), (first, a))
    return State((op,), (0, pc), regs, stack, memory)


def check(op, rule, pair):
    obs = pair[1]
    left, right = (variation(op, pair, alt) for alt in (False, True))
    if view(left, obs) != view(right, obs) or not well_formed(left) or not well_formed(right):
        raise ValueError("Invalid input variation")
    one = step(left, rule)
    if one is None:
        return None
    high = not flows(left.pc[1], obs)
    if high and not flows(one.pc[1], obs):
        return view(left, obs) == view(one, obs) and well_formed(one)
    two = step(right, rule)
    if two is None:
        return None
    if high and not flows(two.pc[1], obs):
        return True
    return view(one, obs) == view(two, obs) and well_formed(one) and well_formed(two)


def ssni(pair, mutant=None):
    for op in OPS:
        rule = RULES[mutant] if mutant and mutant.startswith(op + "_") else RULES[op]
        if check(op, rule, pair) is False:
            return False
    return True
