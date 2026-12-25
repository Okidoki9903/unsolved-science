"""Build and score two pendants meeting the same old private vertex."""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
PRIVATE = HERE.parent
MATCH = run_path(str(PRIVATE / "odd-verify.py"))
ZERO = run_path(str(PRIVATE / "ordinary.py"))
PURE = run_path(str(PRIVATE.parent / "pure" / "check.py"))


def widths(m, residue):
    n = 4 * m + residue
    if n < 14:
        family = ("zero", "one")[residue]
        pairs = PURE["verify"](n, PURE["construct_" + family](m))
        return sorted(((n + q, q - p) for p, q in pairs), reverse=True)
    if residue == 0:
        return ZERO["ordinary_widths"](m)
    return [item[:2] for item in MATCH["widths"](m)]


def omitted(m, residue, code):
    family, k = code
    if family == "tail":
        return 4 * m + residue - 1 - k
    if family == "macro":
        return 2 * m + 1 - residue + k
    if family == "half":
        return 2 * m + 1 + (m // 2 if isinstance(m, int) else m / 2) + k
    if family == "third":
        return 2 * m + 1 + (2 * m // 3 if isinstance(m, int) else 2 * m / 3) + k
    raise ValueError("unknown omitted-row family", family)


def offsets(w, g, shape):
    points = (0, g if shape < 3 else w - g, w)
    i = shape % 3
    return tuple(x - points[i] for j, x in enumerate(points) if i != j)


def score(n, core, caps, host):
    if len(core) != n - 2 or len(caps) != 2:
        raise ValueError("wrong triangle count")
    visited, joints = set(), set()
    for i, row in enumerate(core):
        points = set(row)
        shared = points & visited
        if len(points) != 3 or len(shared) != bool(i) or (i and (not shared <= set(core[i - 1]) or shared & joints)):
            raise ValueError("invalid old snake", i)
        joints.update(shared)
        visited.update(points)
    anchor, = set(caps[0]) & visited
    if anchor in joints or anchor not in core[host]:
        raise ValueError("attachment anchor was not private", host)
    for row in caps:
        points = set(row)
        if len(points) != 3 or points & visited != {anchor}:
            raise ValueError("new triangles do not share just the prescribed anchor")
        visited.update(points)
    if len(visited) != 2 * n + 1 or min(visited) != 0 or max(visited) != 3 * n:
        raise ValueError("vertex labeling range")
    edges = sorted(abs(a - b) for row in (*core, *caps) for a, b in combinations(row, 2))
    if edges != list(range(1, 3 * n + 1)):
        raise ValueError("edge spectrum")


def build(m, residue, site, recipe):
    n = 4 * m + residue
    first, second, reverse, side, shapes, pins = recipe
    a, b = omitted(m, residue, first), omitted(m, residue, second)
    source = widths(m, residue)
    kept = [i for i in range(n) if i not in (a, b)]
    outline, pools, rails = MATCH["matching_frame"](n, [source[i] for i in kept], True, 0)
    host = n - 3 - site if reverse else site
    l, r, g = outline[host]
    anchor = r - g if side else l + g
    caps = [(anchor, *(anchor + x for x in offsets(*source[i], shape)))
            for i, shape in zip((a, b), shapes, strict=True)]
    fixed = {host: anchor}
    specials = (m, 2 * m - 1, 2 * m) if residue else (2 * m, 2 * m + 1, n - 1)
    for orig, side in zip(specials, pins, strict=True):
        if orig in kept and (i := kept.index(orig)) != host:
            l, r, g = outline[i]
            fixed[i] = r - g if side else l + g
    reserved = [*fixed.values(), *(x for cap in caps for x in cap[1:])]
    blocked = set(reserved)
    if len(blocked) != len(reserved) or blocked & rails or min(blocked) < 0 or max(blocked) > 3 * n:
        raise ValueError("reserved labels collide", n, site, recipe)
    options = [pool - blocked for pool in pools]
    for i, label in fixed.items():
        options[i] = {label}
    tips = MATCH["matching"](options)
    if tips is None:
        raise ValueError("literal matching failed", n, site, recipe)
    core = [(l, r, x) for (l, r, _), x in zip(outline, tips, strict=True)]
    score(n, core, caps, host)
    return core, caps


def place(n, layout, removed, site):
    outline, pools, rails = layout
    for anchor in sorted(pools[site]):
        choices = [tuple(MATCH["pendant_options"](anchor, *row, 3 * n, rails)) for row in removed]
        for left, right in product(*choices):
            if left & right:
                continue
            blocked = left | right | {anchor}
            options = [pool - blocked for pool in pools]
            options[site] = {anchor}
            tips = MATCH["matching"](options)
            if tips is None:
                continue
            core = [(l, r, x) for (l, r, _), x in zip(outline, tips, strict=True)]
            score(n, core, [(anchor, *left), (anchor, *right)], site)
            return True
    return False


def try_rows(n, source, indices, pending):
    for a, b in combinations(indices, 2):
        rows = [row for i, row in enumerate(source) if i not in (a, b)]
        for shift, right in product(range(3 * n - rows[0][0] + 1), (1, 0)):
            layout = MATCH["matching_frame"](n, rows, right, shift)
            if layout is None:
                continue
            for site in sorted(pending):
                if any(place(n, layout, (source[a], source[b]), i) for i in {site, n - 3 - site}):
                    pending.remove(site)
            if not pending:
                return


def finite(m, residue):
    n = 4 * m + residue
    pending = set(range(2 * m - 1 + residue))
    tiny = {4: (0, ((0, 12, 3), (3, 4, 9)), ((0, 11, 7), (0, 2, 10))),
            5: (1, ((2, 13, 6), (0, 13, 5), (5, 8, 14)), ((0, 15, 1), (0, 10, 12)))}
    if n in tiny:
        i, core, caps = tiny[n]
        score(n, core, caps, i)
        pending.remove(i)
    if not pending:
        return
    source = widths(m, residue)
    rows = list(range(n - 1, max(0, n - 13), -1))
    for anchor in (2 * m, m, n - 2 - 2 * (m - 1) // 3, 2 * m + m // 3):
        rows.extend(i for i in range(anchor - 2, anchor + 3) if 1 <= i < n)
    if n >= 14:
        try_rows(n, source, tuple(dict.fromkeys(rows)), pending)
    if pending and n <= 101:
        try_rows(n, source, list(range(n - 1, -1, -1)), pending)
    if pending:
        raise ValueError("unresolved finite sites", n, sorted(pending))
