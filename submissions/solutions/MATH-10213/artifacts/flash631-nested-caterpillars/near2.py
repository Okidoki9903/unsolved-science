"""Nested interval construction for n = 4m+2, using O'Keefe's pairing."""

from collections import Counter
from itertools import groupby, product


def build(m, bits):
    n = 4*m+2
    rows = [(8*m+5, 4*m+2, "bulk")]
    rows.extend((8*m+4-i, 4*m+1-2*i, "bulk") for i in range(1,m))
    rows.append((7*m+4, 1, "C"))
    rows.extend((7*m+3-i, 2*m+1-2*i, "bulk") for i in range(1,m))
    rows.extend([(6*m+3, 2*m+1, "E"), (6*m+2, 4*m+1, "F")])
    rows.extend((4*m+2-i, 4*m+2-2*i, "late") for i in range(1,2*m+1))
    assert {a for q,g,_ in rows for a in (q-g,q)} == set(range(1,2*n)) | {2*n+1}
    assert {g for _,g,_ in rows} == set(range(1,n+1))
    slots = 2*m-1
    if len(bits) != slots//4:
        raise ValueError("Each complete four-step group requires one bit.")
    if m == 1:
        return [(0,13,19), (2,3,19), (2,14,17),
                (2,7,16), (5,9,16), (6,8,16)], "LRRLL"
    tail = "".join("RRLL" if bit else "RLRL" for bit in bits) + "RLR"[:slots%4]
    left = 0
    directions = []
    triangles = []
    for i, (q, g, kind) in enumerate(rows):
        if i:
            drop = rows[i-1][0]-q
            if kind == "late":
                step = "L" if drop > 1 else tail[4*m-q]
            else:
                early = 8*m+5-q
                step = "L" if drop == 1 and early%3 else "R"
                if m%3 == 1 and kind == "F":
                    step = "R"
                if m%3 == 2 and early in (m,m+1):
                    step = "R" if early == m else "L"
            directions.append(step)
            if step == "L":
                left += drop
        right = left+n+q
        cutoff = 15 if m == 5 else 16*m//5
        use_left = kind == "late" or (kind == "bulk" and left+g <= cutoff)
        if m == 2 and kind == "E":
            use_left = True
        private = left+g if use_left else right-g
        triangles.append((left, private, right))
    return triangles, "".join(directions)


def check(m, bits):
    n = 4*m+2
    triangles, word = build(m, bits)
    incidence = Counter(x for row in triangles for x in row)
    edges = [d for a,p,b in triangles for d in (p-a,b-p,b-a)]
    target = set(range(1,3*n)) | {3*n+1}
    assert len(triangles) == n and len(incidence) == 2*n+1
    assert set(edges) == target and len(edges) == len(target)
    assert set(incidence) <= target | {0} and 0 in incidence
    assert 2*max(incidence.values()) <= 6
    cuts = {v for v,d in incidence.items() if d > 1}
    adj = {v: set() for v in cuts}
    for row in triangles:
        endpoints = cuts.intersection(row)
        assert 1 <= len(endpoints) <= 2
        if len(endpoints) == 2:
            a,b = endpoints
            adj[a].add(b)
            adj[b].add(a)
    ends = [v for v, other in adj.items() if len(other) == 1]
    assert len(ends) == 2
    order = []
    previous, v = None, ends[0]
    while True:
        order.append(incidence[v]-1)
        following = adj[v]-{previous}
        if not following:
            break
        assert len(following) == 1
        previous, v = v, following.pop()
    assert len(order) == len(cuts)
    runs = [len(list(g)) for _,g in groupby(word)]
    assert order == runs or order == runs[::-1]
    if m >= 3:
        assert word.startswith("R") and runs[0] == 2 and runs[-1] == 1
    return min(tuple(order),tuple(order[::-1]))


if __name__ == "__main__":
    for m in range(1,100):
        size = (2*m-1)//4
        check(m, [0]*size)
        check(m, [1]*size)
    checks = 0
    for m in list(range(100,171)) + [200,201,256,501,1000]:
        k = (2*m-1)//4
        for seed in (0,1,2,3,7):
            bits = [0 if seed == 0 else 1 if seed == 1 else ((i*seed+i//3)%5)%2
                    for i in range(k)]
            check(m,bits)
            checks += 1
    classes = set()
    m = 100
    for data in product((0,1),repeat=8):
        classes.add(check(m,list(data) + [0]*((2*m-1)//4-8)))
    assert len(classes) >= 128
    print(f"198 extreme programs at m=1..99; {checks} full spectra and path recoveries;"
          f" {len(classes)} shape types for 256 programs at m=100.")
