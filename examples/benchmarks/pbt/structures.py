"""Oracles on the original constructor trees. No insertion-based input generation."""


def height(t):
    return 0 if len(t) == 1 else 1 + max(height(t[2]), height(t[3]))


def balance(t):
    return height(t[2]) - height(t[3])


def rotate(t, left):
    tag, k, a, b = t
    _, pivot, x, y = b if left else a
    if left:
        return (tag, pivot, (tag, k, a, x), y)
    return (tag, pivot, x, (tag, k, y, b))


def put(t, k, avl=True):
    if len(t) == 1:
        return ("Tree_node", k, t, t)
    tag, x, l, r = t
    if x == k:
        return t
    if k < x:
        l = put(l, k, avl)
    else:
        r = put(r, k, avl)
    result = (tag, x, l, r)
    if not avl:
        return result
    if balance(result) > 1:
        if balance(l) < 0:
            l = rotate(l, True)
        return rotate((tag, x, l, r), False)
    if balance(result) < -1:
        if balance(r) > 0:
            r = rotate(r, False)
        return rotate((tag, x, l, r), True)
    return result


def inorder(t, avl=False):
    if len(t) == 1:
        return []
    _, x, l, r = t
    if avl and abs(balance(t)) > 1:
        raise ValueError("unbalanced")
    return inorder(l, avl) + [x] + inorder(r, avl)


def insert(t, k, avl):
    keys = inorder(t, avl)
    return keys == sorted(set(keys)) and inorder(put(t, k, avl), avl) == sorted(set(keys) | {k})


def heap(t, n, leftist):
    def validate(h):
        if len(h) == 1:
            return [], 0
        _, x, l, r = h
        a, i = validate(l)
        b, j = validate(r)
        if (leftist and i < j) or any(y < x for y in a + b):
            raise ValueError("heap invariant")
        return [x] + a + b, 1 + min(i, j)

    def meld(a, b):
        if len(a) == 1:
            return b
        if len(b) == 1:
            return a
        if a[1] > b[1]:
            a, b = b, a
        tag, k, l, r = a
        r = meld(r, b)
        if validate(l)[1] < validate(r)[1]:
            l, r = r, l
        return tag, k, l, r

    xs, _ = validate(t)
    out = []
    while len(t) > 1:
        _, k, l, r = t
        out.append(k)
        t = meld(l, r)
        validate(t)
    return (n is None or n == len(xs)) and out == sorted(xs)


def delete(t, k):
    """Delete along one search path, rebuilding changed subtrees by median."""

    def rebuild(keys):
        if not keys:
            return ("Tree_leaf",)
        mid = len(keys) // 2
        return ("Tree_node", keys[mid], rebuild(keys[:mid]), rebuild(keys[mid + 1 :]))

    def remove(t):
        if len(t) == 1:
            return t
        _, x, l, r = t
        if k == x:
            return rebuild(inorder(l) + inorder(r))
        if k < x:
            l = remove(l)
        else:
            r = remove(r)
        return rebuild(inorder(l) + [x] + inorder(r))

    def balanced(t):
        if len(t) == 1:
            return 0
        a, b = balanced(t[2]), balanced(t[3])
        if a + b > 1 and max(a, b) > 3 * min(a, b):
            raise ValueError("size balance")
        return a + b + 1

    balanced(t)
    out = remove(t)
    balanced(out)
    return inorder(out) == sorted(set(inorder(t)) - {k})
