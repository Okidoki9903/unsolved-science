"""Construct pure triangular snakes directly from Skolem pairs in all four residues."""

from itertools import combinations
import json


def construct_zero(m):
    if m == 1:
        return [(0, 12, 3), (0, 11, 4), (1, 11, 9), (1, 7, 2)]
    if m == 2:
        return [(0, 24, 8), (1, 24, 18), (1, 23, 5), (2, 23, 4),
                (2, 22, 9), (7, 22, 10), (7, 21, 16), (6, 16, 17)]
    rows = [(12 * m - j, 4 * m - 2 * j, "early") for j in range(2 * m)]
    rows.extend([(10 * m, 4 * m - 1, "exception"), (8 * m - 1, 2 * m - 1, "exception")])
    rows.extend((8 * m - 1 - a, 4 * m - 1 - 2 * a, "late") for a in range(1, m))
    rows.extend((7 * m - 1 - b, 2 * m - 3 - 2 * b, "late") for b in range(m - 2))
    triangles = []
    left, right = 0, 12 * m
    for i, (width, gap, role) in enumerate(rows):
        if i % 2:
            left = right - width
        else:
            right = left + width
        from_right = role == "exception" or (role == "early" and left + gap > 3 * m)
        private = right - gap if from_right else left + gap
        triangles.append((left, right, private))
    triangles.append((private, private + 1, private + 5 * m + 1))
    return triangles


def construct_one(m):
    if m == 0:
        return [(0, 1, 3)]
    if m == 1:
        return [(0, 1, 15), (1, 14, 6), (14, 2, 4), (2, 9, 13), (9, 3, 12)]

    # p is the lower endpoint in Bang's pairing before reflection.
    rows = [(p, 4 * m + 1 - 2 * p, "early") for p in range(1, m + 1)]
    rows.append((m + 1, 1, "unit"))
    rows.extend((p, 4 * m + 3 - 2 * p, "early") for p in range(m + 3, 2 * m + 1))
    rows.extend([(2 * m + 1, 4 * m + 1, "large"), (2 * m + 2, 2 * m - 1, "middle")])
    rows.extend((p, 12 * m + 4 - 2 * p, "late") for p in range(4 * m + 2, 6 * m + 2))
    left, right = 0, 12 * m + 3
    intervals = []
    for i, (p, gap, role) in enumerate(rows):
        width = 12 * m + 4 - p
        if i % 2:
            left = right - width
        else:
            right = left + width
        intervals.append((left, right, gap, role))
    late_left = intervals[2 * m + 1][0]
    triangles = []
    for i, (left, right, gap, role) in enumerate(intervals):
        from_right = (role == "early" and left + gap >= late_left - 1
                      or role == "large" or (role == "unit" and i % 2 == 1))
        private = right - gap if from_right else left + gap
        triangles.append((left, right, private))
    return triangles


def construct_two(m):
    if m == 0:
        return [(0, 2, 7), (0, 1, 4)]
    if m == 1:
        return [(0, 17, 19), (0, 12, 16), (1, 6, 16), (1, 4, 15), (2, 8, 15), (2, 3, 11)]
    if m == 2:
        return [(0, 6, 31), (0, 26, 29), (1, 28, 29), (1, 20, 25), (2, 18, 25),
                (2, 15, 24), (3, 13, 24), (3, 11, 23), (5, 9, 23), (5, 7, 22)]

    n = 4 * m + 2
    rows = [(8 * m + 5, 2 * m + 3, "A")]
    rows.extend((8 * m + 4 - i, 4 * m + 1 - 2 * i, "B") for i in range(1, m - 1))
    rows.append((7 * m + 5, 1, "C"))
    rows.extend((8 * m + 3 - i, 4 * m + 1 - 2 * i, "D") for i in range(m, 2 * m))
    rows.append((6 * m + 3, 4 * m + 1, "F"))
    rows.extend((4 * m + 3 - j, 4 * m + 2 - 2 * j, "G") for j in range(2 * m + 1))
    left, right = 0, 3 * n + 1
    triangles = []
    for i, (q, gap, role) in enumerate(rows):
        width = n + q
        if i % 2:
            right = left + width
        else:
            left = right - width
        from_left = (role in ("A", "F") or role == "C" and m % 2 == 0
                     or role in ("B", "D") and left + gap >= 2 * m + 4)
        if m == 3:
            from_left = "LLRLLRRLLLLRLR"[i] == "L"
        private = left + gap if from_left else right - gap
        triangles.append((left, private, right))
    return triangles


def construct_three(m):
    s = m + 1
    if s == 1:
        return [(0, 2, 10), (0, 3, 7), (1, 6, 7)]
    if s == 2:
        return [(0, 22, 15), (0, 20, 16), (1, 20, 3), (1, 19, 7),
                (5, 19, 8), (5, 18, 13), (4, 13, 14)]

    rows = [(0, 12 * s - 2, 8 * s - 1)]
    for i in range(1, 2 * s - 1):
        left = i // 2
        right = left + 12 * s - 3 - i
        gap = 4 * s - 2 - 2 * i
        low = left + gap
        private = low if low <= 3 * s - 1 and low != 2 * s else right - gap
        rows.append((left, right, private))
    rows.append((s - 1, 11 * s - 3, 7 * s - 1))

    # Omit F from the sorted path and attach its triangle after C.
    for j in range(1, 2 * s - 2):
        left = 3 * s + (j - 1) // 2
        right = 11 * s - 3 - j // 2
        gap = 4 * s - 1 - 2 * j - 2 * (j >= s)
        rows.append((left, right, left + gap))
    rows.append((4 * s - 2, 9 * s - 2, 4 * s - 1))
    rows.append((2 * s, 4 * s - 1, 10 * s - 2))
    return rows


def published_positions(m, residue):
    """Recover the published pairs independently of the placement formulas."""
    if residue == 0 and m >= 3:
        rows = [(4 * m + j, 8 * m - j) for j in range(2 * m)]
        rows += [(2 * m + 1, 6 * m), (2 * m, 4 * m - 1), (m, m + 1)]
        rows += [(j, 4 * m - 1 - j) for j in range(1, m)]
        rows += [(m + 2 + j, 3 * m - 1 - j) for j in range(m - 2)]
        return set(rows)
    if residue == 1 and m >= 2:
        rows = [(4 * m + 2 + j, 8 * m + 2 - j) for j in range(2 * m)]
        rows += [(2 * m + 1, 6 * m + 2), (2 * m + 2, 4 * m + 1), (m + 1, m + 2)]
        rows += [(j, 4 * m + 1 - j) for j in range(1, m + 1)]
        rows += [(m + 2 + j, 3 * m + 1 - j) for j in range(1, m - 1)]
        return {(8 * m + 3 - q, 8 * m + 3 - p) for p, q in rows}
    if residue == 2 and m >= 3:
        rows = [(2 * m + 2 - j, 2 * m + 2 + j) for j in range(1, 2 * m + 2)]
        rows += [(7 * m + 4, 7 * m + 5), (6 * m + 2, 8 * m + 5), (2 * m + 2, 6 * m + 3)]
        rows += [(6 * m + 2 - j, 6 * m + 3 + j) for j in range(1, m + 1)]
        rows += [(5 * m + 2 - j, 7 * m + 5 + j) for j in range(1, m - 1)]
        return set(rows)
    if residue == 3 and m >= 1:
        s = m + 1
        rows = [(4 * s, 8 * s - 1), (s, s + 1), (s - 1, 3 * s),
                (2 * s, 4 * s - 1), (2 * s + 1, 6 * s - 1)]
        rows += [(4 * s + i, 8 * s - 2 - i) for i in range(1, 2 * s - 1)]
        rows += [(i, 4 * s - 1 - i) for i in range(1, s - 1)]
        rows += [(s + 1 + i, 3 * s - i) for i in range(1, s - 1)]
        return set(rows)
    return None


def require(condition, n, description):
    if not condition:
        raise ValueError(f"Order {n}: {description}")


def verify(n, rows):
    """Check the actual graph and the pair induced by each triangle separately."""
    m, residue = divmod(n, 4)
    hooked = residue >= 2
    require(len(rows) == n, n, "wrong number of blocks")
    labels_seen, preceding, previous_join = set(), set(), set()
    all_differences = []
    gaps, positions, pairs = [], [], set()
    for i, row in enumerate(rows):
        labels = set(row)
        join = labels & labels_seen
        require(len(labels) == 3 and len(join) == bool(i), n, f"invalid triangle or join at row {i}")
        require(join <= preceding and not join & previous_join, n, f"block path at row {i}")
        labels_seen.update(labels)
        preceding, previous_join = labels, join

        gap, middle, maximum = sorted(abs(a - b) for a, b in combinations(row, 2))
        require(0 < gap <= n < middle < maximum and gap + middle == maximum,
                n, f"unique small gap at row {i}")
        pair = (middle - n, maximum - n)
        all_differences.extend((gap, middle, maximum))
        gaps.append(gap)
        positions.extend(pair)
        pairs.add(pair)

    require(len(labels_seen) == 2 * n + 1 and min(labels_seen) == 0
            and max(labels_seen) == 3 * n + hooked, n, "vertex range")
    require(not hooked or 3 * n not in labels_seen, n, "forbidden hooked vertex")
    require(sorted(all_differences) == list(range(1, 3 * n)) + [3 * n + hooked],
            n, "literal edge spectrum")
    require(sorted(gaps) == list(range(1, n + 1)), n, "all small Skolem gaps")
    require(sorted(positions) == list(range(1, 2 * n)) + [2 * n + hooked],
            n, "Skolem position partition")
    published = published_positions(m, residue)
    if published is not None:
        require(pairs == published, n, "literal result differs from published pairing")
    return sorted(pairs)


def main():
    constructors = (construct_zero, construct_one, construct_two, construct_three)
    through = 2051
    small_pairs = {}
    for n in range(1, through + 1):
        m, residue = divmod(n, 4)
        pairs = verify(n, constructors[residue](m))
        if n <= 10 or n == 14:
            small_pairs[n] = pairs

    failures = [
        ("disconnected", [(0, 2, 7), (1, 4, 5)], "invalid triangle or join"),
        ("forbidden vertex", [(0, 2, 7), (2, 3, 6)], "forbidden hooked vertex"),
    ]
    for name, rows, expected in failures:
        try:
            verify(2, rows)
        except ValueError as error:
            require(expected in str(error), 2, f"{name} control rejected by wrong check")
        else:
            raise ValueError(f"Order 2: accepted {name} control")

    print(json.dumps({
        "verifiedOrders": through,
        "verifiedTriangles": through * (through + 1) // 2,
        "checkedPublishedPairFamilies": 4,
        "smallOrderPairs": small_pairs,
        "rejectedControls": [name for name, _, _ in failures],
    }, indent=2))


if __name__ == "__main__":
    main()
