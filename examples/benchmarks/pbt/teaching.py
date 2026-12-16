"""Decode recursive text inputs and check directory results independently."""


def text(t):
    chars = []
    while len(t) > 1:
        _, code, t = t
        chars.append(chr(code))
    return "".join(chars)


def elements(t):
    while len(t) > 1:
        _, item, t = t
        yield item


def tokens(t):
    return [text(x) for x in elements(t)]


def database(d):
    return [tokens(row) for row in elements(d)]


def check_layout(layout, target, count, size, found, paths):
    def visit(t, prefix):
        files = []
        children = []
        while t[0] != "Layout_folder":
            if t[0] == "Layout_document":
                _, name, content, t = t
                files.append((text(name), text(content)))
            else:
                _, child, t = t
                children.append(child)
        path = prefix + [text(t[1])]
        hits = [path] if any(name == target for name, _ in files) else []
        total = len(files)
        usage = total + len(children) + sum(len(s) for _, s in files)
        for child in children:
            n, u, h = visit(child, path)
            total += n
            usage += u
            hits.extend(h)
        return total, usage, hits

    n, u, h = visit(layout, [])
    return (count, size, found, [list(elements(p)) for p in elements(paths)]) == (n, u, bool(h), h)
