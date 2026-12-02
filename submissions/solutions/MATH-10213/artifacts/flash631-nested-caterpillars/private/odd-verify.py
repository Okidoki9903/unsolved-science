"""Replay the finite order-4m+1 cases and literal affine-schedule samples."""

from collections import Counter
from itertools import combinations
from pathlib import Path
from time import perf_counter
import json


ROOT = Path(__file__).resolve().parent


def widths(m):
    rows = [(p, 4 * m + 1 - 2 * p, "early") for p in range(1, m + 1)]
    rows.append((m + 1, 1, "unit"))
    rows.extend((p, 4 * m + 3 - 2 * p, "early") for p in range(m + 3, 2 * m + 1))
    rows.extend([(2 * m + 1, 4 * m + 1, "large"), (2 * m + 2, 2 * m - 1, "middle")])
    rows.extend((p, 12 * m + 4 - 2 * p, "late") for p in range(4 * m + 2, 6 * m + 2))
    return [(12 * m + 4 - p, gap, tag) for p, gap, tag in rows]


def fixed_frame(m, d, flip_middle=False):
    rows = widths(m)
    cap, gap, _ = rows.pop(len(rows) - 1 - d)
    left, right = 0, 12 * m + 3
    outline = []
    fixed = {}
    for i, (width, g, tag) in enumerate(rows):
        if i:
            if i % 2:
                right = left + width
            else:
                left = right - width
        outline.append((left, right, g))
        if tag == "unit":
            fixed[i] = left + g if m % 2 else right - g
        elif tag == "large":
            fixed[i] = left + g
        elif tag == "middle":
            fixed[i] = right - g if bool(m % 2) != flip_middle else left + g
        elif tag == "late":
            fixed[i] = right - g
    endpoints = {x for left, right, _ in outline for x in (left, right)}
    return (cap, gap), outline, fixed, endpoints


def attach(m, information, i, place):
    cap, outline, fixed, endpoints = information
    left, right, gap = outline[i]
    width, g = cap
    anchor, additions = place(left, right, gap, width, g)
    if anchor in endpoints or len(set(additions) | {anchor}) != 3:
        return None
    used = endpoints | set(additions) | {anchor}
    if len(set(additions) & endpoints) or min(additions) < 0 or max(additions) > 12 * m + 3:
        return None
    fixed_labels = [tip for j, tip in fixed.items() if i != j]
    if len(set(fixed_labels)) != len(fixed_labels) or used.intersection(fixed_labels):
        return None
    used.update(fixed_labels)
    rows = []
    for j, (a, b, x) in enumerate(outline):
        if i == j:
            tip = anchor
        elif j in fixed:
            tip = fixed[j]
        else:
            tip = a + x if a + x not in used else b - x
            if tip in used:
                return None
            used.add(tip)
        rows.append((a, b, tip))
    return rows, (*additions, anchor)


def placements(a, b, x, width, gap):
    for candidate in (a + x, b - x):
        for shape in ((0, gap, width), (0, width - gap, width)):
            for position in shape:
                yield candidate, tuple(candidate + p - position for p in shape if p != position)


def matching_frame(n, rows, opens_right, shift):
    left, right = shift, shift + rows[0][0]
    outline = []
    for i, (width, gap) in enumerate(rows):
        if i:
            if (i % 2 == 1) == opens_right:
                right = left + width
            else:
                left = right - width
        outline.append((left, right, gap))
    endpoints = {v for left, right, _ in outline for v in (left, right)}
    # Strictly descending widths and alternating moves make the endpoints fresh.
    if n % 4 >= 2 and 3 * n in endpoints:
        return None
    forbidden = endpoints | ({3 * n} if n % 4 >= 2 else set())
    options = [{left + gap, right - gap} - forbidden for left, right, gap in outline]
    if any(not pool for pool in options):
        return None
    return outline, options, forbidden


def matching(options):
    owner = {}

    def augment(row, seen):
        for label in sorted(options[row]):
            if label in seen:
                continue
            seen.add(label)
            if label not in owner or augment(owner[label], seen):
                owner[label] = row
                return True
        return False

    for i in sorted(range(len(options)), key=lambda row: len(options[row])):
        if not augment(i, set()):
            return None
    labels = {row: label for label, row in owner.items()}
    return [labels[i] for i in range(len(options))]


def pendant_options(anchor, width, gap, top, forbidden):
    tested = set()
    for shape in ((0, gap, width), (0, width - gap, width)):
        for origin in shape:
            other = frozenset(anchor + s - origin for s in shape if s != origin)
            if other not in tested and min(other) >= 0 and max(other) <= top and not other & forbidden:
                tested.add(other)
                yield other


def at_site(n, structure, cap, site):
    outline, options, forbidden = structure
    width, gap = cap
    top = 3 * n + (n % 4 >= 2)
    for anchor in sorted(options[site]):
        for additions in pendant_options(anchor, width, gap, top, forbidden):
            reduced = [pool - additions for pool in options]
            reduced[site] = {anchor}
            labels = matching(reduced)
            if labels is None:
                continue
            rows = [(left, right, label) for (left, right, _), label in zip(outline, labels)]
            pendant = tuple(sorted(additions | {anchor}))
            verify(n, rows, pendant, site)
            return rows, pendant
    return None


def verify(n, core, pendant, site):
    rows = [*core, pendant]
    uses = Counter(v for row in rows for v in row)
    assert len(rows) == n and len(uses) == 2 * n + 1 and max(uses.values()) == 2
    assert min(uses) == 0 and max(uses) == 3 * n + (n % 4 >= 2)
    assert n % 4 < 2 or 3 * n not in uses
    joined = set()
    for i, triangle in enumerate(core):
        points = set(triangle)
        assert len(points) == 3
        assert len(points & joined) == bool(i)
        if i:
            assert points & joined <= set(core[i - 1])
        joined.update(points)
    assert len(set(pendant) & joined) == 1
    (anchor,) = set(pendant) & joined
    assert sum(anchor in row for row in core) == 1 and anchor in core[site]
    assert sorted(abs(a - b) for row in rows for a, b in combinations(row, 2)) == (
        list(range(1, 3 * n)) + [3 * n + (n % 4 >= 2)]
    )


def finite(m):
    n = 4 * m + 1
    if m == 1:
        params = sorted(((n + q, q - p) for p, q in ((1, 4), (2, 6), (3, 8), (5, 7), (9, 10))),
                        reverse=True)
    else:
        params = [(w, g) for w, g, _ in widths(m)]
    missing = set(range(2 * m))
    for removed in range(n - 1, -1, -1):
        core = params[:removed] + params[removed + 1:]
        for shift in range(3 * n - core[0][0] + 1):
            for right in (True, False):
                layout = matching_frame(n, core, right, shift)
                if layout is None:
                    continue
                for site in sorted(missing):
                    for i in (site, 4 * m - 1 - site):
                        if at_site(n, layout, params[removed], i):
                            missing.remove(site)
                            break
                if not missing:
                    return []
    return sorted(missing)


def scheduled(m, site, table):
    m0 = 120 + m % 6
    t = (m - m0) // 6
    for parity, lo, ds, hi, dt, d, flip, reflected, placement, override in table[str(m0)]:
        if site % 2 == parity and lo + ds * t <= site <= hi + dt * t:
            break
    else:
        raise ValueError((m, site, "no recipe"))
    parameters = fixed_frame(m, d, flip)
    if override:
        _, outline, fixed, _ = parameters
        row = 2 * m + 1 + 2 * ((m - 2) // 6)
        left, _, gap = outline[row]
        fixed[row] = left + gap
    i = 4 * m - 1 - site if reflected else site

    def place(*values):
        return tuple(placements(*values))[placement]

    witness = attach(m, parameters, i, place)
    if not witness:
        raise ValueError((m, site, "recipe fails on literal replay"))
    core, pendant = witness
    verify(4 * m + 1, core, pendant, i)


def main():
    start = perf_counter()
    unknown = {}
    for m in range(1, 120):
        if missing := finite(m):
            unknown[4 * m + 1] = missing
    table = json.loads((ROOT / "odd-schedule.json").read_text(encoding="utf-8"))
    sampled = 0
    for m in (120, 121, 122, 123, 124, 125, 133, 134, 153, 232, 391):
        for site in range(2 * m):
            scheduled(m, site, table)
            sampled += 1
    proof = {
        "finiteOrders": 119, "finiteLastOrder": 477, "finiteSiteTargets": 14280,
        "finiteUnknowns": unknown, "sampledFormulaPlacements": sampled,
        "elapsedSeconds": round(perf_counter() - start, 6),
    }
    (ROOT / "odd-literal-replay.json").write_text(json.dumps(proof, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(proof, indent=2))
    if unknown:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
