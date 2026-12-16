"""Small executable models of the systems workloads."""

from .relations import items
from .structures import inorder


def ring(cap, start, size, value):
    data = [None] * cap
    for i in range(size):
        data[(start + i) % cap] = i
    data[(start + size) % cap] = value
    output = []
    for _ in range(size + 1):
        output.append(data[start])
        start = (start + 1) % cap
    return output == [*range(size), value]


def dispatch(arrivals, departures, slots):
    landing, takeoff = arrivals, departures
    for _ in range(slots):
        if landing:
            landing -= 1
        elif takeoff:
            takeoff -= 1
    return (landing, takeoff) == (max(0, arrivals - slots), max(0, departures - max(0, slots - arrivals)))


def allocate(blocks, n, explicit, compact):
    memory = {}
    offset = 0
    while len(blocks) > 1:
        _, size, free, blocks = blocks
        memory[offset] = (size, free)
        offset += size
    original = memory.copy()
    free_list = [i for i, (_, free) in memory.items() if free]

    def scan():
        i = 0
        while i < offset:
            yield i
            i += memory[i][0]

    addr = next(i for i in (free_list if explicit else scan()) if memory[i][1] and memory[i][0] >= n)
    size, _ = memory[addr]
    memory[addr] = (n, False)
    free_list.remove(addr)
    if n < size:
        memory[addr + n] = (size - n, True)
        free_list.append(addr + n)

    def valid():
        positions = list(scan())
        return (
            set(positions) == set(memory)
            and positions[-1] + memory[positions[-1]][0] == offset
            and sorted(free_list) == [i for i in positions if memory[i][1]]
        )

    if not valid() or sum(memory[i][0] for i in free_list) + n != sum(s for s, f in original.values() if f):
        return False
    memory[addr] = (n, True)
    free_list.append(addr)
    if compact:
        for i in reversed(list(scan())):
            s, f = memory[i]
            if f and i + s in free_list:
                memory[i] = (s + memory.pop(i + s)[0], True)
                free_list.remove(i + s)
    return valid() and (
        memory == original
        if compact
        else sum(memory[i][0] for i in free_list) == sum(s for s, f in original.values() if f)
    )


def relocate_list(t, base, mode):
    values = list(items(t))
    end = len(values) - 1
    image = {
        2 * i: (x, 2 if i < end else (-2 * end if mode == "circular" else None), -2 if i else None)
        for i, x in enumerate(values)
    }

    def walk(origin):
        memory = {origin + offset: node for offset, node in image.items()}
        addr = origin
        result = []
        for _ in values:
            x, step, _ = memory[addr]
            result.append(x)
            addr = None if step is None else addr + step
        if mode == "circular" and addr != origin:
            return False
        if mode != "circular" and addr is not None:
            return False
        if mode == "double":
            addr = origin + 2 * end
            for x in reversed(values):
                value, _, step = memory[addr]
                if value != x:
                    return False
                addr = None if step is None else addr + step
            if addr is not None:
                return False
        return result == values and (mode != "sorted" or result == sorted(values))

    return walk(0) and walk(base)


def relocate_tree(t, base, avl):
    image = []

    def pack(node):
        if len(node) == 1:
            return None
        index = len(image)
        image.append(None)
        _, k, l, r = node
        image[index] = (k, pack(l), pack(r))
        return index

    root = pack(t)
    memory = dict(enumerate(image, base))

    def visit(i):
        if i is None:
            return []
        k, l, r = memory[base + i]
        return visit(l) + [k] + visit(r)

    keys = inorder(t, avl)
    return visit(root) == keys == sorted(set(keys))
