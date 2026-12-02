"""Replay a fixed triangle difference partition for every pendant count."""

import argparse
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import re
from runpy import run_path


HERE = Path(__file__).resolve().parent
RULER = dict(A=(1, 0, 0), B=(0, 1, 0), C=(0, 0, 1),
             D=(1, 1, 0), E=(0, 1, 1), F=(1, 1, 1))
UPPER = {"M": (1,)}

# Each line is h, j, x, y. Its triangles are (0, h, j) and (j, x, y).
# The first string of every odd entry gives the two tips of its bare vane.
ODD = {
    5: ("7 12", (
        "9 3 5 13", "4 15 1 2",
    )),
    7: ("A-2 F+1", (
        "10 13 2 14", "8 15 1 6", "F+5 A+3 D+2 F+3",
        "D-2 F-2 A D", "E-1 F-1 C E-2", "F+6 F C-2 E+1",
        "C+2 F+2 A+1 D+3", "C+3 F+4 C+1 E+2", "F+8 F+10 3 7",
    )),
    9: ("4 14", (
        "7 M+11 3 9", "12 15 2 13", "M+3 M+12 5 6",
        "M+5 M+10 1 M+2",
    )),
    11: ("12 M+17", (
        "1 M+14 M+1 M+6", "15 4 2 M+12", "M+9 6 9 M+13",
        "7 M+19 3 13", "M+15 14 5 M+16",
    )),
    13: ("M+1 M+6", (
        "6 4 M+13 M+14", "7 M+22 14 M+19", "9 M+23 5 M+8",
        "11 M+24 8 M+10", "M+11 M+21 2 M+9", "M+12 M+20 3 M+7",
    )),
    15: ("6 M+22", (
        "M+26 3 M+8 M+20", "M+25 4 M+10 M+11", "M+24 5 12 M+14",
        "M+31 11 9 M+19", "M+29 14 1 M+15",
        "M+27 M+12 8 M+21", "M+28 M+18 7 15",
    )),
}


def read_json(path):
    return json.loads(path.read_text(encoding="utf-8"))


def spectrum(n):
    q = 3 * n
    return {*range(1, q), q + int(n % 4 in (2, 3))}


def triangle_rows(arm, zero):
    h, j, x, y = arm
    return (zero, h, j), (j, x, y)


def affine_value(form, point):
    return sum(c * x for c, x in zip(form, (*point, 1), strict=True))


def affine_gaps(row, lower_bounds):
    """Take signs valid throughout the coordinate lower bounds."""
    gaps = []
    for a, b in combinations(row, 2):
        delta = tuple(x - y for x, y in zip(a, b, strict=True))
        signs = (delta, tuple(-x for x in delta))
        gap, = [v for v in signs if min(v[:-1]) >= 0 and
                affine_value(v, lower_bounds) > 0]
        gaps.append(gap)
    return tuple(gaps)


def split_gaps(gaps, add):
    """Find the two smaller gaps and the unique gap equal to their sum."""
    for index, c in enumerate(gaps):
        a, b = gaps[:index] + gaps[index + 1:]
        if add(a, b) == c:
            return a, b, c
    raise AssertionError(f"No additive triangle triple in {gaps}")


def affine_add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def check_local(arms, bare, bounds, expected):
    """Verify all difference forms and that every nonzero mark is in the band."""
    zero = (0,) * (len(bounds) + 1)
    marks = [v for arm in arms for v in arm] + [v for pair in bare for v in pair]
    assert len(marks) == len(set(marks)) and set(marks) <= expected
    arm_rows = [tuple(affine_gaps(row, bounds) for row in triangle_rows(arm, zero))
                for arm in arms]
    all_gaps = [gap for group in arm_rows for row in group for gap in row]
    for pair in bare:
        all_gaps.extend(affine_gaps((zero, *pair), bounds))
    assert Counter(all_gaps) == Counter(expected)
    return arm_rows


def regular_menu(arms, arm_rows):
    """Enumerate all 64 selections in a regular six-arm group by coefficients."""
    ordered = [[split_gaps(triple, affine_add) for triple in rows] for rows in arm_rows]
    counts = [0] * 7
    chosen = {}
    for size in range(7):
        for subset in combinations(range(6), size):
            occupied = {v for i in subset for v in arms[i]}
            if all(c not in occupied and (a not in occupied or b not in occupied)
                   for i, rows in enumerate(ordered) if i not in subset
                   for a, b, c in rows):
                counts[size] += 1
                chosen.setdefault(size, subset)
    assert counts == [1, 3, 5, 6, 5, 3, 1]
    return chosen, counts


def band(bases, offsets):
    return {(*base, offset) for base in bases.values() for offset in offsets}


def equal_arm(entries, reflect=False):
    return tuple((0, 0, 0, v) if isinstance(v, int) else
                 (*RULER[v[0]], -v[1] if reflect else v[1]) for v in entries)


def odd_mark(term, bases):
    if term.isdecimal():
        return (0,) * len(next(iter(bases.values()))) + (int(term),)
    symbol, shift = re.fullmatch(r"([A-FM])([+-]\d+)?", term).groups()
    return (*bases[symbol], int(shift or 0))


def even_cap(path):
    data = read_json(path)
    arms = []
    for root, pendant in data["cap"]:
        zero, j, h = root
        shared, x, y = pendant
        assert zero == ["L", 0] and shared == j
        arms.append(tuple(({"L": 0, "H": 1}[symbol], offset)
                          for symbol, offset in (h, j, x, y)))
    return tuple(arms)


def symbolic_tables(equal_arms, equal_tables):
    regular = {}
    exceptional = {}
    menus = {}
    for parity, offsets in [(0, range(-3, 3)), (1, range(-2, 4))]:
        arms = tuple(equal_arm(row, reflect=bool(parity)) for row in equal_tables["SIX"])
        gaps = check_local(arms, (), (18, 18, 18), band(RULER, offsets))
        regular[parity] = arms
        menus[parity] = regular_menu(arms, gaps)

    # Key v in n = 12L + v. A replacement uses the maximal ruler's coordinates.
    ordinary = band(RULER, range(-3, 3))
    for v, name in ((4, "EIGHT"), (8, "TEN")):
        arms = tuple(equal_arm(row) for row in equal_tables[name])
        expected = ordinary | {(0, 0, 0, i) for i in range(1, 15)}
        if v == 4:
            expected -= {(1, 1, 1, 1), (1, 1, 1, 2)}
        else:
            expected |= {(1, 1, 1, i) for i in range(3, 13)}
        check_local(arms, (), (18, 18, 18), expected)
        exceptional[v] = (True, arms, ())

    for k in (3, 5, 6, 7):
        v = 2 * k
        arms = even_cap(equal_arms / f"cap-14-{k}.json")
        width = 3 * v - 14
        expected = {(0, i) for i in range(1, 15)} | band(UPPER, range(1, width))
        expected.add((1, width + (k % 2)))
        assert len(arms) == k
        check_local(arms, (), (194,), expected)
        exceptional[v] = (False, arms, ())

    for v, (bare_line, arm_lines) in ODD.items():
        replacement = v == 7
        bases = RULER if replacement else UPPER
        bare = (tuple(odd_mark(t, bases) for t in bare_line.split()),)
        arms = tuple(tuple(odd_mark(t, bases) for t in row.split()) for row in arm_lines)
        if replacement:
            expected = (band(RULER, range(-2, 4)) |
                        {(0, 0, 0, i) for i in range(1, 16)} |
                        {(1, 1, 1, i) for i in (4, 5, 6, 7, 8, 10)})
            bounds = (18, 18, 18)
        else:
            width = 3 * v - 15
            expected = {(0, i) for i in range(1, 16)} | band(UPPER, range(1, width))
            if width:
                expected.add((1, width + int(v % 4 == 3)))
            bounds = (195,)
        assert 2 * len(arms) + len(bare) == v + 12 * replacement
        check_local(arms, bare, bounds, expected)
        exceptional[v] = (replacement, arms, bare)
    return regular, exceptional, menus


def literal_gaps(row):
    return tuple(sorted(abs(a - b) for a, b in combinations(row, 2)))


def materialize(arms, bare, keep):
    keep = set(keep)
    assert keep <= set(range(len(arms)))
    occupied = {v for i in keep for v in arms[i]} | {v for pair in bare for v in pair}
    assert len(occupied) == 4 * len(keep) + 2 * len(bare) and 0 not in occupied
    rows = [(0, *pair) for pair in bare]
    for i, arm in enumerate(arms):
        for row in triangle_rows(arm, 0):
            if i in keep:
                rows.append(row)
                continue
            a, b, c = literal_gaps(row)
            assert 0 < a < b < c and a + b == c
            assert c not in occupied and (a not in occupied or b not in occupied)
            middle = b if a in occupied else a
            rows.append((0, middle, c))
            occupied.update((middle, c))
    return rows


def partition(rows):
    return Counter(map(literal_gaps, rows))


def verify_graph(n, d, rows, wanted_partition):
    assert len(rows) == n and partition(rows) == wanted_partition
    allowed = spectrum(n)
    assert Counter(gap for row in rows for gap in literal_gaps(row)) == Counter(allowed)
    vertices = {v for row in rows for v in row}
    assert 0 in vertices and len(vertices) == 2 * n + 1 and vertices <= ({0} | allowed)
    adjacency = {v: set() for v in vertices}
    for row in rows:
        assert len(row) == len(set(row)) == 3
        for a, b in combinations(row, 2):
            assert b not in adjacency[a]
            adjacency[a].add(b)
            adjacency[b].add(a)

    # Recover the windmill and all its pendants from edges alone.
    neighbors = adjacency[0]
    assert len(neighbors) == 2 * (n - d)
    seen = {0}
    attached = 0
    for h in sorted(neighbors):
        if h in seen:
            continue
        j, = adjacency[h] & neighbors
        assert adjacency[j] & neighbors == {h}
        seen.update((h, j))
        extra_h = adjacency[h] - {0, j}
        extra_j = adjacency[j] - {0, h}
        assert not (extra_h and extra_j)
        extra = extra_h or extra_j
        if extra:
            joint = h if extra_h else j
            x, y = extra
            assert not (extra & (seen | neighbors))
            assert adjacency[x] == {joint, y} and adjacency[y] == {joint, x}
            seen.update(extra)
            attached += 1
    assert attached == d and seen == vertices


def check_small(equal_arms):
    even_masks = read_json(HERE / "even-retain.json")
    odd = read_json(HERE / "odd-small.json")
    even = read_json(equal_arms / "ordinary-small.json")
    strict = read_json(equal_arms / "strict-small.json")
    assert set(map(int, even)) == set(range(4, 64, 4))
    assert set(map(int, strict)) == set(range(2, 64, 4))
    even.update({n: record["arms"] for n, record in strict.items()})
    assert set(even_masks) == set(even)
    assert set(map(int, odd)) == set(range(1, 64, 2))
    totals = [0, 0]
    for n in range(1, 64):
        key = str(n)
        if n % 2:
            arms, bare, masks = odd[key]["arms"], [odd[key]["bare"]], odd[key]["keep"]
        else:
            arms, bare, masks = even[key], [], even_masks[key]
        assert len(arms) == n // 2 and len(masks) == n // 2 + 1
        original = materialize(arms, bare, range(len(arms)))
        target = partition(original)
        for d, hex_mask in enumerate(masks):
            mask = int(hex_mask, 16)
            assert 0 <= mask < 1 << len(arms) and mask.bit_count() == d
            keep = [i for i in range(len(arms)) if mask & (1 << i)]
            verify_graph(n, d, materialize(arms, bare, keep), target)
            totals[n % 2] += 1
    assert totals == [527, 528]
    return totals


def check_boundary(rulers, regular, exceptional, menus):
    L = len(rulers)
    assert L == 5
    assert all(len(r) == len(set(r)) == 4 and list(r) == sorted(r) for r in rulers)
    assert Counter(y - x for marks in rulers for x, y in combinations(marks, 2)) == (
        Counter(range(3, 6 * L + 3))
    )
    maximal = max(rulers, key=lambda marks: marks[-1] - marks[0])

    def scaled_gaps(marks):
        return tuple(6 * (y - x) for x, y in zip(marks, marks[1:]))

    def evaluate(rows, point):
        return tuple(tuple(affine_value(v, point) for v in row) for row in rows)

    checked = {}
    for v in range(4, 16):
        n = 12 * L + v
        parity = n % 2
        replacement, special_arms, special_bare = exceptional[v]
        ordinary = [evaluate(regular[parity], scaled_gaps(r)) for r in rulers
                    if not (replacement and r == maximal)]
        point = scaled_gaps(maximal) if replacement else (36 * L + 14 + parity,)
        special = evaluate(special_arms, point)
        bare = evaluate(special_bare, point)
        capacity = 6 * len(ordinary)
        extra = len(special)
        assert capacity + extra == n // 2 and extra <= capacity + 1
        original = materialize(special, bare, range(extra))
        for arms in ordinary:
            original.extend(materialize(arms, (), range(6)))
        target = partition(original)
        verify_graph(n, n // 2, original, target)
        for d in range(n // 2 + 1):
            keep_extra = d > capacity
            remaining = d - extra * keep_extra
            rows = materialize(special, bare, range(extra) if keep_extra else ())
            for arms in ordinary:
                keep_count = min(6, remaining)
                rows.extend(materialize(arms, (), menus[parity][0][keep_count]))
                remaining -= keep_count
            assert remaining == 0
            verify_graph(n, d, rows, target)
        checked[n] = n // 2 + 1
    assert sum(checked.values()) == 426
    return checked


def reject_invalid_controls():
    strict_hole = [(0, 2, 7), (2, 3, 6)]
    cases = [
        (1, 0, [(0, 1, 1)], [(0, 1, 3)]),
        (1, 0, [(0, 1, 2)], [(0, 1, 2)]),
        (2, 1, strict_hole, strict_hole),
    ]
    for n, d, rows, same_partition in cases:
        try:
            verify_graph(n, d, rows, partition(same_partition))
        except AssertionError:
            continue
        raise AssertionError("Accepted an invalid control")
    wrong_topology = [(0, 1, 4), (0, 2, 7)]
    verify_graph(2, 0, wrong_topology, partition(wrong_topology))
    try:
        verify_graph(2, 1, wrong_topology, partition(wrong_topology))
    except AssertionError:
        return len(cases) + 1
    raise AssertionError("Accepted the correct spectrum on the wrong topology")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions execute")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--equal-arms", type=Path, default=HERE.parent / "equal-arms",
                        help="directory containing the sibling fully decorated proof")
    args = parser.parse_args()
    equal_arms = args.equal_arms.resolve()
    equal_tables = run_path(str(equal_arms / "check.py"))
    regular, exceptional, menus = symbolic_tables(equal_arms, equal_tables)
    even, odd = check_small(equal_arms)
    boundary = check_boundary(equal_tables["DEFECT3"], regular, exceptional, menus)
    report = {
        "regular_keep_subset_counts": {"even": menus[0][1], "odd": menus[1][1]},
        "regular_keep_examples_one_based": {
            name: [[i + 1 for i in keep] for keep in menus[p][0].values()]
            for p, name in enumerate(("even", "odd"))
        },
        "exceptional_templates": sorted(exceptional),
        "small_cases": {"even": even, "odd": odd, "total": even + odd},
        "boundary_cases": boundary,
        "boundary_total": sum(boundary.values()),
        "rejected_controls": reject_invalid_controls(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
