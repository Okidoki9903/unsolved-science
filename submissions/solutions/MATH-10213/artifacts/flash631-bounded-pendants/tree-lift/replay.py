"""Exact constructive checks, with explicit small starting witnesses."""
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import combinations_with_replacement
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from lift import apex_set, arm_lengths, expand, fan_expand, folded, spider, verify


# Published pair formulas from the common-table checker, reused for the four fold examples.
def bank(n):
    """Published Skolem (0,1), O'Keefe (3), Hilton (2) slot formulas; the output rows are checked in verify."""
    e = (0, 1, 2, -1)[n % 4]
    m = (n-e)//4
    def pair(i):
        if e == 2:
            if i == 0:
                return 6*m+2, 8*m+5
            if i < m-1:
                return 4*m+3+i, 8*m+4-i
            if i == m-1:
                return 7*m+4, 7*m+5
            if i < 2*m:
                return 4*m+2+i, 8*m+3-i
            if i == 2*m:
                return 2*m+2, 6*m+3
            h = i-2*m-1
            return h+1, 4*m+3-h
        if e == -1:
            if i == 0:
                return 4*m, 8*m-1
            if i < 2*m-1:
                return 4*m+i, 8*m-2-i
            if i == 2*m-1:
                return 2*m+1, 6*m-1
            if i == 2*m:
                return 2*m, 4*m-1
            if i == 4*m-2:
                return m, m+1
            h = i-2*m
            return h+2*(h >= m), 4*m-1-h
        if i < 2*m:
            return 4*m+2*e+i, 8*m+2*e-i
        if i == 2*m:
            return 2*m+1, 6*m+2*e
        if i == 2*m+1:
            return 2*m+2*e, 4*m-1+2*e
        if i == 4*m+e-1:
            return m+e, m+1+e
        h = i-2*m-1
        return h+2*(h >= m+e), 4*m-1+2*e-h
    rows = tuple(pair(i) for i in range(n))
    return rows



PAIR6 = ((3, 9), (8, 13), (2, 6), (1, 4), (5, 7), (10, 11))
PAIR8 = ((4, 12), (9, 16), (2, 8), (1, 6), (7, 11), (10, 13), (3, 5), (14, 15))
PAIR12 = ((23, 24), (19, 22), (9, 21), (18, 20), (4, 15), (6, 14), (8, 13),
          (7, 16), (1, 5), (11, 17), (3, 10), (2, 12))
PAIR24 = ((26, 48), (28, 46), (45, 47), (20, 44), (32, 42), (17, 40), (24, 41),
          (16, 36), (34, 38), (25, 39), (22, 33), (37, 43), (14, 35), (21, 29),
          (5, 18), (11, 30), (12, 27), (7, 23), (19, 31), (10, 15), (4, 13),
          (1, 8), (2, 3), (6, 9))
PAIR48 = ((66,96), (54,94), (50,92), (57,95), (47,93), (73,91), (42,90), (87,89),
          (72,86), (84,88), (63,83), (79,85), (37,82), (70,78), (45,81), (68,80),
          (29,76), (48,77), (52,74), (32,71), (43,69), (41,75), (39,67), (33,64),
          (17,61), (22,65), (53,62), (26,58), (24,59), (38,55), (36,60), (8,49),
          (19,56), (1,28), (15,40), (2,35), (44,51), (23,46), (12,31), (13,34),
          (14,27), (20,30), (5,21), (7,18), (10,25), (3,4), (6,9), (11,16))


def seeds():
    six = spider((1, 5, 6), (4, 3, 2), PAIR6)
    eight = spider((1, 6, 7, 8), (4, 2, 5, 3), PAIR8)
    twenty_four = spider(range(2, 25, 2), range(23, 0, -2), PAIR24)
    forty_eight = spider(range(2, 49, 2), range(47, 0, -2), PAIR48)
    fork_edges = ((0, 1), (0, 3), (0, 11), (0, 12), (1, 8), (1, 10), (3, 5),
                  (3, 9), (6, 11), (7, 11), (2, 12), (4, 12))
    lookup = {q-p: (p, q) for p, q in PAIR12}
    forks = [(a, b, *lookup[b-a]) for a, b in fork_edges]
    return six, eight, forks, twenty_four, forty_eight


def loads_from_triangles(rows):
    """Recover the hub-vane child counts from full triangles, treating labels as opaque."""
    n = len(rows)
    triples = [(a, b, n+a+q) for a, b, _, q in rows]
    incident = defaultdict(list)
    for i, tri in enumerate(triples):
        for x in tri:
            incident[x].append(i)
    visited = set(incident[0])
    counts = Counter()
    for i in incident[0]:
        groups = [[j for j in incident[x] if j != i] for x in triples[i] if x != 0]
        if all(groups):
            raise AssertionError("both hub-vane tips decorated")
        children = [j for group in groups for j in group]
        if visited.intersection(children):
            raise AssertionError("unexpectedly shared branch")
        visited.update(children)
        counts[len(children)] += 1
    if len(visited) != n:
        raise AssertionError("unaccounted deeper triangle")
    return dict(sorted(counts.items()))


def require(value, why):
    if not value:
        raise AssertionError(why)


def sample(rows):
    n = len(rows)
    return dict(n=n, vertices=2*n+1, edges=3*n, loads=loads_from_triangles(rows),
                row_sha256=sha256(json.dumps(rows, separators=(",", ":")).encode()).hexdigest())


def main():
    six, eight, forks, cap, wide = seeds()
    for rows in (six, eight, forks, cap, wide):
        verify(rows)
    record = {"seed_rows": {str(len(rows)): rows for rows in (six, eight, forks, cap, wide)}}
    stages = [eight]
    for _ in range(2):
        stages.append(expand(stages[-1], cap))
    pure = []
    stages.extend((expand(eight, wide), expand(stages[1], wide)))
    for i, rows in enumerate(stages):
        candidates = [rows]
        if i in (0, 1, 3):
            candidates.append(expand(rows, six))
        for candidate in candidates:
            n = len(candidate)
            require(arm_lengths(candidate) == {2: n//2}, "incorrect arm lengths")
            require(loads_from_triangles(candidate) == {1: n//2}, "incorrect cactus arms")
            pure.append(sample(candidate))
    record["fully_subdivided"] = pure
    # Each seed fork retains one matched child bundle and independently routes its other one.
    reference = expand(forks, cap)
    offsets = apex_set(reference)
    pairs = {(p, q) for _, _, p, q in reference}
    controlled = [7, 2, 5, 10]
    outcomes = set()
    for profile in combinations_with_replacement(range(5), 4):
        broadcasts = [(gap, group) for gap, k in zip(controlled, profile, strict=True)
                      for group in range(1, k+1)]
        rows = expand(forks, cap, broadcasts)
        verify(rows)
        require(apex_set(rows) == offsets and {(p,q) for _,_,p,q in rows} == pairs,
                "changed high labels or physical pairings")
        expected = Counter({1: 12, 2: 196})
        for k in profile:
            if k:
                expected[2] -= 12*k+1
                expected[1] += 12*k
                expected[2+12*k] += 1
        expected = {k:v for k,v in expected.items() if v}
        actual = loads_from_triangles(rows)
        require(actual == expected and 0 not in actual, "incorrect fork distribution")
        outcomes.add(tuple(actual.items()))
    require(len(outcomes) == 70, "nonisomorphic profile count")
    record["mixed"] = dict(n=len(reference), vertices=2*len(reference)+1,
                           profiles=len(outcomes), common_table=True, common_vertex_labels=True,
                           representative_loads=sample(reference)["loads"])
    one = [(0,1,1,2)]
    tables, shapes, marks = set(), set(), set()
    for mask in range(256):
        rows = fan_expand(eight, one, [i+1 for i in range(8) if mask >> i & 1])
        verify(rows)
        tables.add(tuple(sorted((p,q) for _,_,p,q in rows)))
        shapes.add(tuple(loads_from_triangles(rows).items()))
        marks.add(apex_set(rows))
    require((len(tables),len(shapes),len(marks)) == (256,1,1), "fan expansion count")
    record["threefold"] = dict(n=25, distinct_tables=256, distinct_shapes=1, distinct_label_sets=1)
    loads = [1,2,3,7,11,21]
    folded_cases = []
    for n in range(12*sum(loads)+120, 12*sum(loads)+124):
        rows = folded(bank(n), loads)
        verify(rows)
        want = Counter(loads)
        want[0] = n-sum(loads)-len(loads)
        require(loads_from_triangles(rows) == dict(want), "folded branch loads")
        folded_cases.append(sample(rows))
    record["folded"] = folded_cases
    # An impossible ordinary leaf-zero labeling and the small hooked exception.
    invalid = [(min(8-a,8-b), max(8-a,8-b), p, q) for a,b,p,q in eight]
    try:
        verify(invalid)
    except ValueError as error:
        record["rejected_complement"] = str(error)
    else:
        raise AssertionError("bad complement accepted")
    verify([(0,2,3,5), (1,2,1,2)])
    record["hooked_star_leaf_zero_exception"] = 2
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
