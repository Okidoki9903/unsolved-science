"""Fixed shifted O'Keefe construction when only one move letter may repeat."""
from collections import Counter
from itertools import combinations, groupby
from random import Random


def audit(graph, word):
    n = len(graph)
    seen, joints, lengths, gaps, slots = set(), [], [], [], []
    for i, row in enumerate(graph):
        shared = seen.intersection(row)
        if len(shared) != int(i>0) or (i>0 and not shared.issubset(graph[i-1])):
            raise ValueError("incorrect incidence", i, row)
        if shared:
            joints.append(shared.pop())
        seen.update(row)
        small, a, b = sorted(abs(x-y) for x,y in combinations(row,2))
        lengths.extend((small,a,b))
        gaps.append(small)
        slots.extend((a-n,b-n))
    ranges = lambda xs: [len(list(block)) for _,block in groupby(xs)]
    actual, expected = ranges(joints), ranges(word)
    if (len(seen)!=2*n+1 or not seen.issubset(set(range(3*n))|{3*n+1})
            or sorted(lengths)!=[*range(1,3*n),3*n+1] or sorted(gaps)!=list(range(1,n+1))
            or sorted(slots)!=[*range(1,2*n),2*n+1]
            or actual not in (expected,expected[::-1]) or len(set(joints))!=len(actual)):
        raise ValueError("incorrect hook spectrum or joint sequence",n,word)


def build(s, word):
    n = 4 * s - 1
    if len(word) != n-1 or set(word)-{"L","R"} or "RR" in word:
        raise ValueError("invalid one-parity word",n)
    c = 2 * s - 1
    directions = []
    for heavy in (word, word[::-1]):
        if heavy[c] == "L":
            w = heavy.translate(str.maketrans("LR", "RL"))
            u = w[:c].count("L") + sum(w[i] == "L" for i in (0, s, c - 1))
            directions.append((u == 2, u, w))
    _, u, moves = min(directions)
    table = [(12*s-2, 4*s-1, "A"), (12*s-4, 2*s-1, "K")]
    for i in range(2, 2*s-1):
        table.append((12*s-3-i-int(i>s), 1 if i==s else 4*s-1-2*i, "unit" if i==s else "early"))
    table.extend([(10*s-4, 4*s-3, "B"), (8*s-2, 4*s-2, "F")])
    table.extend((8*s-2-j, 4*s-2-2*j, "late") for j in range(1, 2*s-1))
    l, r = 0, 12*s-2
    frame = []
    for i, (width, gap, role) in enumerate(table):
        if i and moves[i-1] == "L":
            l = r - width
        else:
            r = l + width
        frame.append((l, r, gap, role))
    if u != frame[c][0] or moves[c] != "R":
        raise ValueError("central endpoint disagrees with its prefix formula")
    U = frame[-1][0]
    emergency = u == 2 and moves[c-1] == "L"
    fixed = {}
    switches = 0
    for i, (l, r, g, role) in enumerate(frame):
        if role == "early":
            continue
        if role == "A":
            tip = l + g
        elif role == "K":
            tip = r-g if emergency else l+g
        elif role == "unit":
            tip = l+1 if moves[i]=="L" else r-1
        elif role == "B":
            tip = r-g if u==2 else l+g
        elif role == "F":
            tip = r-g if u==1 else l+g
        else:
            tip = r-g
            if u==2 and tip==fixed[c]:
                tip = l+g
                switches += 1
        fixed[i] = tip
    stops = set(fixed.values())
    for i, (l, r, g, role) in enumerate(frame):
        if role == "early":
            fixed[i] = l+g if l+g>U and l+g not in stops else r-g
    graph = [(l, fixed[i], r) for i, (l, r, _, _) in enumerate(frame)]
    if moves[0] == "L":
        graph = [tuple(12*s-2-x for x in row) for row in graph]
    audit(graph, word)
    return (u if u<3 else 3, emergency, switches)


def controls():
    rng = Random(1021303)
    hits = Counter()
    for s in (10, 11, 12, 13, 17, 24, 44, 99):
        N = 4*s-2
        for ones in sorted({0, 1, 2, 3, 4, 5, s//2, s, 2*s-4}):
            for _ in range(18):
                slots = sorted(rng.sample(range(N-ones+1), ones))
                word = ["L"] * N
                for j, slot in enumerate(slots):
                    word[slot+j] = "R"
                word = "".join(word)
                if sum(x==y for x,y in zip(word,word[1:]))>=6:
                    hits[build(s,word)] += 1
        for j in range(1, 2*s-2):
            for k in (0,1,2):
                late = ("LR"*s)[:j] + "R"*(2*s-2-j)
                # Make physical L isolated in each portion.
                if k==2:
                    first = "R"*(2*s-2)+"L"
                elif k==1:
                    first = "R"*(s-2)+"L"+"R"*s
                else:
                    first = "R"*(2*s-1)
                heavy = (first+"R"+late).translate(str.maketrans("LR","RL"))
                hits[build(s,heavy)] += 1
    print("literal hooked spectra and exact run lists", sum(hits.values()), sorted(hits.items()))
    try:
        audit([(0,0,1)], "")
    except ValueError:
        return
    raise ValueError("invalid example passed the independent graph scorer")


if __name__ == "__main__":
    controls()
