"""Shared hooked pairings, literal checking and the finite small-order search."""

from itertools import groupby
from pathlib import Path
from runpy import run_path


ARTIFACT = Path(__file__).resolve().parents[2]
PRIVATE = ARTIFACT / "private"
MATCH = run_path(str(PRIVATE / "odd-verify.py"))["matching"]
OKEEFE = run_path(str(PRIVATE / "hooked-recipes.py"))["okeefe"]
CHECK_ZERO_THREE = run_path(str(ARTIFACT / "check_zero_three.py"))
HILTON = CHECK_ZERO_THREE["hooked_parameters"]
SCORE = CHECK_ZERO_THREE["labeled_graph"]


def words(s, a, b):
    w = "".join("RL"[i % 2] * (1 + (i == a) + (i == b)) for i in range(4 * s - 4))
    v = w[::-1]
    if v[0] == "L":
        v = v.translate(str.maketrans("RL", "LR"))
    return tuple(dict.fromkeys((w, v)))


def frames(rows, word):
    lo, hi = 0, rows[0][0]
    outline = [(lo, hi, rows[0][1])]
    for (width, gap), side in zip(rows[1:], word):
        if side == "R":
            hi = lo + width
        else:
            lo = hi - width
        outline.append((lo, hi, gap))
    return outline


def translations(anchor, w, g):
    for shape in ((0, g, w), (0, w - g, w)):
        for v in shape:
            yield tuple(anchor + a - v for a in shape if a != v)


def literal(s, triangles, word):
    n = 4 * s - 1
    if len(triangles) != n:
        raise ValueError("triangle count")
    labels, joins = set(), []
    for i, row in enumerate(triangles):
        vertices = set(row)
        intersection = vertices & labels
        if len(vertices) != 3 or len(intersection) != int(i > 0):
            raise ValueError("row intersection")
        if i:
            if not intersection <= set(triangles[i - 1]):
                raise ValueError("nonconsecutive attachment")
            joins.append(intersection.pop())
        labels.update(vertices)
    actual = [len(list(rows)) for _, rows in groupby(joins)]
    wanted = [len(list(run)) for _, run in groupby(word)]
    if actual != wanted or len(set(joins)) != len(actual):
        raise ValueError("prescribed joints")
    SCORE(triangles)


def match_prefix(n, rows, caps, word, ordered_tail=False):
    outline = frames(rows, word)
    m = len(outline)
    rail = {v for l, r, _ in outline for v in (l, r)}
    forbidden = rail | {3 * n}
    if 3 * n in rail:
        return None
    options = [{l + g, r - g} - forbidden for l, r, g in outline]
    if not all(options):
        return None

    def matched(banned, fixed_last):
        reduced = [pool - banned for pool in options]
        if fixed_last is not None:
            reduced[-1] = {fixed_last}
        if not all(reduced):
            return None
        labels = MATCH(reduced)
        if labels is None:
            return None
        return [(l, r, z) for (l, r, _), z in zip(outline, labels, strict=True)]

    if not caps:
        return matched(set(), None)
    if matched(set(), None) is None:
        return None
    left, right, _ = outline[-1]
    incoming = left if word[m - 2] == "R" else right

    def graft(last, old, tail, unused, used, fixed_last=None):
        if not unused:
            core = matched(used, fixed_last)
            return core + tail if core is not None else None
        move = m + len(tail) - 1
        repeat = word[move] == word[move - 1]
        choices = unused[:1] if ordered_tail else unused
        for anchor in last:
            if (anchor == old) != repeat:
                continue
            forced = anchor if not tail and anchor not in (left, right) else fixed_last
            next_used = used | ({forced} if forced is not None else set())
            for row in choices:
                for new in translations(anchor, *row):
                    if min(new) < 0 or max(new) > 3 * n + 1 or any(x in forbidden or x in next_used for x in new):
                        continue
                    triangle = (anchor, *new)
                    remaining = tuple(r for r in unused if r != row)
                    if built := graft(triangle, anchor, tail + [triangle], remaining,
                                      next_used | set(new), forced):
                        return built
        return None

    return graft((left, right, *sorted(options[-1])), incoming, [], caps, set())


def templates(s, depth):
    n = 4 * s - 1
    families = [("O", [row[:2] for row in OKEEFE(s)]), ("H", HILTON(s - 1))]
    for name, rows in families:
        yield name, rows, ()
    for name, rows in families:
        for d in range(1, depth + 1):
            for indices in ([*range(n - d, n)], [2 * s, *range(n - d + 1, n)],
                            [2 * s - 1, *range(n - d + 1, n)]):
                if len(set(indices)) != d:
                    continue
                keep = [r for i, r in enumerate(rows) if i not in indices]
                remove = tuple(rows[i] for i in indices)
                yield f"{name}:{','.join(str(i) for i in indices)}", keep, remove
