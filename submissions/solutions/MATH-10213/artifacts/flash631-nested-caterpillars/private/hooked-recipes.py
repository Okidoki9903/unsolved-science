"""Construct hooked private-pendant placements for the literal replay."""

from itertools import product
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
VERIFY = run_path(str(HERE / "odd-verify.py"))["verify"]


def hilton(m):
    n = 4 * m + 2
    rows = [(8 * m + 5, 2 * m + 3, "A")]
    rows.extend((8 * m + 4 - i, 4 * m + 1 - 2 * i, "free") for i in range(1, m - 1))
    rows.append((7 * m + 5, 1, "C"))
    rows.extend((8 * m + 3 - i, 4 * m + 1 - 2 * i, "free") for i in range(m, 2 * m))
    rows.append((6 * m + 3, 4 * m + 1, "F"))
    rows.extend((4 * m + 3 - j, 4 * m + 2 - 2 * j, "late") for j in range(2 * m + 1))
    return [(n + q, gap, tag) for q, gap, tag in rows]


def okeefe(s):
    rows = [(12 * s - 2, 4 * s - 1, "A")]
    rows.extend((12 * s - 3 - i, 4 * s - 2 - 2 * i, "free") for i in range(1, 2 * s - 1))
    rows.extend(((10 * s - 2, 4 * s - 2, "H"), (8 * s - 2, 2 * s - 1, "F")))
    rows.extend((8 * s - 2 - j, 4 * s - 1 - 2 * j - 2 * (j >= s), "late")
                for j in range(1, 2 * s - 2))
    rows.append((5 * s, 1, "C"))
    return rows


def okeefe_even(m):
    n = 4 * m + 2
    rows = [(8 * m + 5, 4 * m + 2, "A")]
    rows.extend((8 * m + 4 - i, 4 * m + 1 - 2 * i, "free") for i in range(1, m))
    rows.append((7 * m + 4, 1, "C"))
    rows.extend((7 * m + 3 - i, 2 * m + 1 - 2 * i, "free") for i in range(1, m))
    rows.extend(((6 * m + 3, 2 * m + 1, "E"), (6 * m + 2, 4 * m + 1, "F")))
    rows.extend((4 * m + 2 - i, 4 * m + 2 - 2 * i, "late") for i in range(1, 2 * m + 1))
    return [(n + q, gap, tag) for q, gap, tag in rows]


def placements(a, b, g, width, gap):
    for tip in (a + g, b - g):
        for shape in ((0, gap, width), (0, width - gap, width)):
            for origin in shape:
                yield tip, tuple(tip + x - origin for x in shape if x != origin)


def layout(n, data, removed, sides):
    rows = data[:removed] + data[removed + 1:]
    lo, hi = 0, 3 * n + 1
    fixed = {}
    boxes = []
    for i, (width, gap, tag) in enumerate(rows):
        if i % 2:
            hi = lo + width
        else:
            lo = hi - width
        boxes.append((lo, hi, gap))
        if tag != "free":
            fixed[i] = lo + gap if sides[tag] else hi - gap
    endpoints = {x for lo, hi, _ in boxes for x in (lo, hi)} | {3 * n}
    return (*data[removed][:2], boxes, fixed, endpoints)


def attach(n, known, site, tip, additions):
    _, _, boxes, fixed, endpoints = known
    required = set(additions) | {tip}
    if len(required) != 3 or min(required) < 0 or max(required) > 3 * n + 1 or required & endpoints:
        return None
    fixed_labels = [v for j, v in fixed.items() if j != site]
    occupied = endpoints | required
    if occupied.intersection(fixed_labels) or len(set(fixed_labels)) != len(fixed_labels):
        return None
    occupied.update(fixed_labels)
    core = []
    for i, (lo, hi, gap) in enumerate(boxes):
        if i == site:
            label = tip
        elif i in fixed:
            label = fixed[i]
        else:
            label = lo + gap if lo + gap not in occupied else hi - gap
            if label in occupied:
                return None
            occupied.add(label)
        core.append((lo, hi, label))
    return core, (*additions, tip)


def layouts(n, k, residue, cap_count):
    if residue == 2:
        data = hilton(k)
        for d in range(cap_count):
            for invert in (0, 1):
                sides = {"A": True, "F": True, "C": bool(k % 2) == bool(invert), "late": False}
                yield (d, invert), layout(n, data, n - 1 - d, sides)
    else:
        data = okeefe(k)
        middle = 2 * (k - 1) // 3 + 1
        common = ((0, 0, 0, 0, 1), (0, 0, 0, 1, 1), (0, 0, 1, 0, 1),
                  (0, 0, 1, 1, 1), (1, 0, 0, 0, 1))
        if k >= 20:
            remaining = [flag for flag in product((0, 1), repeat=5) if flag not in common]
            pairs = [(d, flag) for choices in (common, remaining)
                     for d in (0, -1, *range(middle, middle + 11)) for flag in choices]
        else:
            pairs = product((*range(cap_count), -1), product((0, 1), repeat=5))
        for d, flags in pairs:
            index = n - 1 - d if d >= 0 else 2 * k
            if not 2 <= index < n:
                continue
            if d >= cap_count and not flags[-1]:
                continue
            sides = dict(zip(("A", "H", "F", "C", "late"), flags, strict=True))
            yield (d, *flags), layout(n, data, index, sides)


def probe(k, residue, cap_count=6):
    n = 4 * k + 2 if residue == 2 else 4 * k - 1
    missing = set(range(n // 2))
    wins = {}
    for fields, info in layouts(n, k, residue, cap_count):
        width, gap, boxes, fixed, endpoints = info
        eligible = None
        owners = {}
        for row, label in fixed.items():
            owners.setdefault(label, set()).add(row)
        for label, rows in owners.items():
            if label in endpoints or len(rows) > 2:
                allowed = rows if len(rows) == 1 else set()
            elif len(rows) == 2:
                allowed = rows
            else:
                continue
            eligible = allowed if eligible is None else allowed & eligible
        if eligible == set():
            continue
        for site in sorted(missing):
            for i in (site, n - 2 - site):
                if eligible is not None and i not in eligible:
                    continue
                for shape, (tip, new) in enumerate(placements(*boxes[i], width, gap)):
                    if rows := attach(n, info, i, tip, new):
                        VERIFY(n, *rows, i)
                        wins[site] = (*fields, i != site, shape)
                        missing.remove(site)
                        break
                if site not in missing:
                    break
        if not missing:
            break
    return wins, sorted(missing)
