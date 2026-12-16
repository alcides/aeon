"""Measure structure on checked inputs without constraining generation."""


def shape(t):
    if isinstance(t, (list, tuple)):
        return tuple(v if i == 0 and isinstance(v, str) else shape(v) for i, v in enumerate(t))
    return type(t).__name__


def structural(values):
    lengths = set()
    repeats = set()
    labels = set()
    heights = set()
    black = set()

    def height(t):
        return 0 if len(t) == 1 else 1 + max(height(t[-2]), height(t[-1]))

    for args in values:
        for t in args:
            if not isinstance(t, (tuple, list)) or not t:
                continue
            if t[0] in (
                "Tree_leaf",
                "Tree_node",
                "ColorTree_empty",
                "ColorTree_branch",
                "Colored_leaf",
                "Colored_node",
            ):
                heights.add(height(t))
            if t[0] in ("ColorTree_empty", "ColorTree_branch"):
                h = 0
                while len(t) > 1:
                    h += int(t[2])
                    t = t[-2]
                black.add(h)
            if t[0] in ("Nats_nil", "Nats_cons"):
                seen = set()
                n = 0
                while len(t) > 1:
                    if t[1] in seen:
                        repeats.add(n)
                    seen.add(t[1])
                    n += 1
                    t = t[2]
                lengths.add(n)
                labels.update(seen)
    result = {}
    if lengths:
        result.update(lengths=sorted(lengths), repeat_positions=sorted(repeats), distinct_elements=len(labels))
    if heights:
        result["heights"] = sorted(heights)
    if black:
        result["black_heights"] = sorted(black)
    return result
