"""Persistent red-black map operations on Aeon's Map tuples.

The colour flag is true for black. Deletion returns a deficient subtree
internally. The caller restores the black count by rotating or recolouring.
"""

EMPTY = ("Map_tip",)


def node(k, v, black, left=EMPTY, right=EMPTY):
    return ("Map_branch", k, v, black, left, right)


def red(t):
    return t != EMPTY and not t[3]


def paint(t, black):
    return t if t == EMPTY else node(t[1], t[2], black, t[4], t[5])


def rotate(t, side):
    # Promote the child on the given side. Preserve the old root colour.
    _, k, v, b, left, right = t
    if side == 0:
        _, key, value, _, a, middle = left
        return node(key, value, b, a, node(k, v, False, middle, right))
    _, key, value, _, middle, c = right
    return node(key, value, b, node(k, v, False, left, middle), c)


def rebuild(t, side, child):
    return node(t[1], t[2], t[3], child if side == 0 else t[4], child if side == 1 else t[5])


def insert(k, v, t):
    def go(tree):
        if tree == EMPTY:
            return node(k, v, False)
        if tree[1] == k:
            return node(k, v, *tree[3:])
        side = int(k > tree[1])
        child = go(tree[4 + side])
        parent = rebuild(tree, side, child)
        if red(tree) or not red(child):
            return parent
        if red(child[5 - side]):
            parent = rebuild(parent, side, rotate(child, 1 - side))
        elif not red(child[4 + side]):
            return parent
        top = rotate(parent, side)
        return node(top[1], top[2], False, paint(top[4], True), paint(top[5], True))

    return paint(go(t), True)


def repair(t, side):
    other = 1 - side
    sibling = t[4 + other]
    if red(sibling):
        top = rotate(t, other)
        fixed, deficit = repair(top[4 + side], side)
        assert not deficit
        return rebuild(top, side, fixed), False
    near, far = sibling[4 + side], sibling[4 + other]
    if not red(near) and not red(far):
        return paint(rebuild(t, other, paint(sibling, False)), True), not red(t)
    if not red(far):
        t = rebuild(t, other, rotate(sibling, side))
    top = rotate(t, other)
    return node(top[1], top[2], top[3], paint(top[4], True), paint(top[5], True)), False


def delete(k, t):
    def go(key, tree):
        if tree == EMPTY:
            return tree, False
        if tree[1] == key:
            if EMPTY in tree[4:]:
                child = tree[5] if tree[4] == EMPTY else tree[4]
                return paint(child, True), tree[3] and not red(child)
            successor = tree[5]
            while successor[4] != EMPTY:
                successor = successor[4]
            key = successor[1]
            tree = node(key, successor[2], *tree[3:])
        side = int(key >= tree[1])
        child, deficit = go(key, tree[4 + side])
        updated = rebuild(tree, side, child)
        return repair(updated, side) if deficit else (updated, False)

    return go(k, t)[0]
