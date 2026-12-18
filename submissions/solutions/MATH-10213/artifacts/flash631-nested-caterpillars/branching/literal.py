"""Shared pairings, literal construction and block-tree checks."""

from pathlib import Path
from runpy import run_path


ARTIFACT = Path(__file__).resolve().parents[1]
PRIVATE = ARTIFACT / "private"
ORDINARY = run_path(str(PRIVATE / "ordinary.py"))
ODD = run_path(str(PRIVATE / "odd-verify.py"))
HOOKED = run_path(str(PRIVATE / "hooked-recipes.py"))
SCORER = run_path(str(ARTIFACT / "check_zero_three.py"))


def pairing(m, residue):
    tables = (ORDINARY["ordinary_widths"], ODD["widths"], HOOKED["hilton"], HOOKED["okeefe"])
    rows = [row[:2] for row in tables[residue](m)]
    SCORER["verify_pairing"](rows, residue >= 2)
    return rows


def triangle(anchor, width, gap, shape=3):
    offsets = {0: (gap, width), 1: (-gap, width - gap), 3: (width - gap, width)}
    x, y = offsets[shape]
    return anchor, anchor + x, anchor + y


def nested_core(rows, omitted, fixed_side, anchors=None, reserved=()):
    kept = [(i, row) for i, row in enumerate(rows) if i not in omitted]
    outline = ORDINARY["make_outline"]([row for _, row in kept], True)
    fixed = {}
    for j, ((i, _), (left, right, gap)) in enumerate(zip(kept, outline, strict=True)):
        use_left = fixed_side(i)
        if use_left is not None:
            fixed[j] = left + gap if use_left else right - gap
    occupied = {x for left, right, _ in outline for x in (left, right)} | set(fixed.values()) | set(reserved)
    core = []
    for j, (left, right, gap) in enumerate(outline):
        if anchors is not None and j in anchors:
            tip = anchors[j]
            if tip != left + gap:
                raise ValueError("wrong prescribed anchor")
        else:
            tip = fixed.get(j, right - gap if left + gap in occupied else left + gap)
        core.append((left, right, tip))
    return core


def score(n, sites, core, pendants):
    rows = [*core, *pendants]
    if len(rows) != n or len(pendants) != len(sites):
        raise ValueError("wrong triangle inventory")
    graph, incidence = SCORER["labeled_graph"](rows)
    if max(map(len, graph.values())) != 4:
        raise ValueError("wrong maximum degree")
    tree = {i: set() for i in range(n)}
    for label in graph:
        if len(incidence[label]) == 2:
            a, b = (-i - 1 for i in incidence[label])
            tree[a].add(b)
            tree[b].add(a)
        elif len(incidence[label]) != 1:
            raise ValueError("a vertex belongs to three or more triangles")
    actual = {(a, b) for a, neighbors in tree.items() for b in neighbors if a < b}
    expected = ({(i, i + 1) for i in range(len(core) - 1)} |
                {(site, len(core) + j) for j, site in enumerate(sites)})
    if actual != expected:
        raise ValueError("wrong block path or attachment sites")

    # Recover the positions without using core indices to orient the trimmed path.
    interior = {i for i in tree if len(tree[i]) > 1}
    ends = [i for i in interior if len(tree[i] & interior) == 1]
    if len(ends) != 2:
        raise ValueError("leaf-deleted block tree must have two ends")
    path = [ends[0]]
    while onward := (tree[path[-1]] & interior) - set(path[-2:-1]):
        (following,) = onward
        path.append(following)
    if set(path) != interior:
        raise ValueError("leaf-deleted path missed a block")
    recovered = tuple(i for i, block in enumerate(path, 1) if len(tree[block]) == 3)
    reflected = tuple(sorted(len(path) + 1 - i for i in recovered))
    if tuple(sites) not in (recovered, reflected):
        raise ValueError("could not recover sites up to reflection")
    return min(recovered, reflected)
