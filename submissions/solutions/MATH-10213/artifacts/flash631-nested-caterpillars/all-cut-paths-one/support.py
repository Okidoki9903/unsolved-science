"""Reversed Bang pairing, base frames and literal Skolem/cut-path checks.

Pairing and frame formulas follow the proof linked in README.md. The pairing and
scorer are shared with the earlier prescribed_one.py research artifact.
"""
from collections import Counter
from itertools import combinations, groupby, product

FLIP = str.maketrans("LR", "RL")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def parts(m):
    return ([(p,4*m+1-2*p,"early") for p in range(1,m+1)]
            + [(m+1,1,"unit")]
            + [(p,4*m+3-2*p,"early") for p in range(m+3,2*m+1)]
            + [(2*m+1,4*m+1,"large"),(2*m+2,2*m-1,"middle")]
            + [(p,12*m+4-2*p,"late") for p in range(4*m+2,6*m+2)])


def audit(rows,word):
    n=len(rows)
    labels=Counter(v for row in rows for v in row)
    positions=[]
    small=[]
    seen=set()
    joints=[]
    for row in rows:
        meet=set(row)&seen
        if seen:
            if len(meet)!=1:raise ValueError(("incidence",n,row))
            joint,=meet
            joints.append(joint)
        seen.update(row)
        a,b,c=sorted(abs(v-w) for v,w in combinations(row,2))
        if not a<=n<b or c!=a+b:raise ValueError(("Skolem triangle",row))
        small.append(a)
        positions.extend((b-n,c-n))
    target=[len(list(g))+1 for _,g in groupby(word)]
    profile=[len(list(g))+1 for _,g in groupby(joints)]
    if (len(labels)!=2*n+1 or sorted(small)!=list(range(1,n+1))
            or sorted(positions)!=list(range(1,2*n+1))
            or min(labels)!=0 or max(labels)!=3*n or
            profile not in (target,target[::-1]) or
            any(v not in rows[i] or v not in rows[i+1] for i,v in enumerate(joints)) or
            len(set(joints))!=len(profile)):
        raise ValueError((n,word))


def original_frame(m, word, turn):
    c = 2*m
    require(word[c] == "L", "large move must shrink left")
    left, right = 0, 12*m+3
    frame = []
    for i, (p, gap, role) in enumerate(parts(m)):
        width = 12*m+4-p-(turn and role == "unit")
        if i and word[i-1] == "L":
            left = right-width
        else:
            right = left+width
        frame.append((left, right, gap, role))
    cutoff = frame[c][0]+2*m-2
    graph = []
    for i, (left, right, gap, role) in enumerate(frame):
        low = left+gap
        if role == "unit" and turn:
            tip = left-1 if word[i-1] == "L" else right+1
        elif role == "large" or (role == "early" and low > cutoff) or (
            role == "unit" and word[i] == "R"
        ):
            tip = right-gap
        else:
            tip = low
        graph.append((left, right, tip))
    return graph


def original(m, word):
    for reading, turn in product((word, word[::-1]), (False, True)):
        graph = original_frame(m, reading, turn)
        try:
            audit(graph, word)
        except ValueError:
            continue
        return graph
    return None
