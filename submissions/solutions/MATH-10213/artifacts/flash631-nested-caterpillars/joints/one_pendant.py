"""Construct an ordinary triangular snake with one leaf triangle at a chosen joint."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path


def construct(m, residue, position):
    n = 4*m+residue
    if not 1 <= position <= n-2 or residue not in (0, 1) or m < 1:
        raise ValueError("Expected an interior joint of an ordinary snake.")
    turn = min(position, n-1-position)
    if m < 4:
        filename=Path(__file__).with_name("small_joint.json")
        return json.loads(filename.read_text(encoding="utf8"))[str(n)][str(turn)]
    if residue == 0:
        rows = [(12*m-j, 4*m-2*j, "early") for j in range(2*m)]
        rows.extend([(10*m, 4*m-1, "large"), (8*m-1, 2*m-1, "middle")])
        rows.extend((8*m-1-a, 4*m-1-2*a, "late") for a in range(1, m))
        rows.extend((7*m-1-b, 2*m-3-2*b, "late") for b in range(m-2))
    else:
        params = [(p, 4*m+1-2*p, "early") for p in range(1,m+1)]
        params.append((m+1,1,"unit"))
        params.extend((p,4*m+3-2*p,"early") for p in range(m+3,2*m+1))
        params.extend([(2*m+1,4*m+1,"large"),(2*m+2,2*m-1,"middle")])
        params.extend((p,12*m+4-2*p,"late") for p in range(4*m+2,6*m+2))
        rows = [(12*m+4-p,g,role) for p,g,role in params]
    left, right = 0, 3*n
    placement = []
    for i,(width,gap,role) in enumerate(rows):
        move_left = bool(i%2) != (i<=turn)
        if i and move_left:
            left = right-width
        else:
            right = left+width
        placement.append((left,right,gap,role))
    middle_left = next(L for L,R,g,tag in placement if tag=="middle")
    cutoff = middle_left-1 if residue==0 else middle_left+2*m-2
    triangles=[]
    for i,(L,R,g,tag) in enumerate(placement):
        use_right = tag == "large" or (tag=="early" and L+g>cutoff)
        if tag=="unit":
            use_right = placement[i+1][1] < R
        elif tag=="middle" and residue==0:
            use_right = not (turn%2 and m%3==0)
        p = R-g if use_right else L+g
        triangles.append((L,R,p))
    if residue==0:
        triangles.append((p,p+1,p+5*m+1))
    return triangles


def verify(rows, prescribed):
    n=len(rows)
    adjacency={}
    differences=[]
    positions=[]
    for row in rows:
        a,b,c=sorted(abs(x-y) for x,y in combinations(row,2))
        if not (a<=n<b and b+a==c):
            raise ValueError("triangle fails Skolem bands")
        positions.extend((b-n,c-n))
        for a,b in combinations(row,2):
            adjacency.setdefault(a,set()).add(b)
            adjacency.setdefault(b,set()).add(a)
            differences.append(abs(a-b))
    if len(adjacency)!=2*n+1 or sorted(differences)!=list(range(1,3*n+1)):
        raise ValueError(("labels",n,prescribed))
    if min(adjacency)!=0 or max(adjacency)!=3*n:
        raise ValueError(("range",n,prescribed))
    if sorted(positions)!=list(range(1,2*n+1)):
        raise ValueError("pair positions")
    degrees=Counter(len(ns) for ns in adjacency.values())
    if degrees!=Counter({6:1,4:n-3,2:n+3}):
        raise ValueError(("degrees",n,prescribed,degrees))
    cuts={v for v in adjacency if len(adjacency[v])>2}
    current=next(v for v in cuts if len(adjacency[v]&cuts)==1)
    seen=set()
    location=None
    while True:
        seen.add(current)
        if len(adjacency[current])==6:
            location=len(seen)
        others=(adjacency[current]&cuts)-seen
        if not others:break
        if len(others)!=1:raise ValueError("branched cut path")
        current=others.pop()
    if seen!=cuts or location not in (prescribed,n-1-prescribed):
        raise ValueError(("location",n,prescribed,location))


if __name__=="__main__":
    total=0
    for m in range(1,51):
        for residue in (0,1):
            for position in range(1,(4*m+residue-1)//2+1):
                verify(construct(m,residue,position),position)
                total+=1
    print(total,"literal prescribed-joint graphs")
