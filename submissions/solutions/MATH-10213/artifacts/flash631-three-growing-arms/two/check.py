"""Construct near-graceful three-arm cacti from Hilton's hooked pair bank."""
from collections import Counter, defaultdict
from itertools import combinations
import json


def pairs(m):
    """Pairs (p,q) in decreasing q; the bank omits slot 8m+4."""
    return ([(6*m+2,8*m+5)]
            + [(4*m+3+i,8*m+4-i) for i in range(1,m-1)]
            + [(7*m+4,7*m+5)]
            + [(4*m+2+i,8*m+3-i) for i in range(m,2*m)]
            + [(2*m+2,6*m+3)]
            + [(h+1,4*m+3-h) for h in range(2*m+1)])


def directions(m,k,j):
    a = (3*j)//2
    if k<1 or j<1:
        return ()
    result = []
    if 9*k+5<=a<=m-3*k:
        result.append(1)
    if 3*k+2<=a<=m-9*k-4:
        result.append(-1)
    return tuple(result)


def verify(m,selected,host,spine_size,branch_size):
    """Check each Skolem row and precisely the intended incidence tree."""
    n = 4*m+2
    labels = defaultdict(list)
    lengths = []
    slots = []
    short_edges = []
    for i,(p,q,triangle) in enumerate(selected):
        if len(set(triangle))!=3 or any(not 0<=v<=3*n+1 or v==3*n for v in triangle):
            raise ValueError("inadmissible label",i,triangle)
        edge_set = sorted(abs(a-b) for a,b in combinations(triangle,2))
        if edge_set!=[q-p,n+p,n+q]:
            raise ValueError("row difference mismatch",i,triangle,(p,q))
        slots.extend((p,q))
        short_edges.append(q-p)
        lengths.extend(edge_set)
        for v in triangle:
            labels[v].append(i)
    if (len(selected)!=n or len(labels)!=2*n+1 or
        sorted(slots)!=[*range(1,2*n),2*n+1] or sorted(short_edges)!=list(range(1,n+1)) or
        sorted(lengths)!=[*range(1,3*n),3*n+1]):
        raise ValueError("wrong Skolem or graph inventory")
    expected = {(i,i+1) for i in range(n-1) if i!=spine_size-1}
    expected.add((host,spine_size))
    joins = Counter(tuple(v) for v in labels.values() if len(v)>1)
    if joins!=Counter(expected):
        raise ValueError("wrong block tree",m,host)
    arms = (host,spine_size-host-1,branch_size)
    if not 0<arms[2]<arms[1]<arms[0]:
        raise ValueError("wrong arm order")
    return arms


def build(m,k,j,sign):
    if sign not in directions(m,k,j):
        raise ValueError("outside the proved parameter range",m,k,j,sign)
    n = 4*m+2
    beta = int(m%2==0)
    x = 5*m+beta+2-(3*j)//2
    residue = (2*m+1+beta-x if sign==1 else x-2*m-beta)%3
    d0 = residue if (residue-k+1)%2==0 else residue+3
    dist = [12*(i//2)+d0+3*(i%2) for i in range(k)]
    donated = {n-1-d for d in dist}
    bank = pairs(m)
    keep = [i for i in range(n) if i not in donated]
    left, right = 0,3*n+1
    coords = []
    omission_moves = 0
    for i,index in enumerate(keep):
        p,q = bank[index]
        width = n+q
        if i%2:
            right = left+width
        else:
            left = right-width
        if i and index>keep[i-1]+1:
            if index!=keep[i-1]+2 or i%2==0:
                raise ValueError("donor skip did not move right",m,k,j)
            omission_moves += 1
        coords.append((p,q,left,right))
    U = coords[-1][2]
    if U!=2*m+beta-k//2 or omission_moves!=k-int(d0==0):
        raise ValueError("incorrect rail accounting",m,k,j,U,omission_moves)
    host = 2*m+1+j
    if keep[host]!=host:
        raise ValueError("host lies after a withheld row",m,k,j)
    placed = []
    for i,(p,q,l,r) in enumerate(coords):
        g = q-p
        low = l+g
        if i==0 or i==2*m or i==host:
            tip = low
        elif i==m-1:
            tip = l+1 if beta else r-1
        elif i<2*m:
            tip = low if low>U and low!=2*m+3 else r-g
        else:
            tip = r-g
        placed.append((p,q,(l,r,tip)))
    if placed[host][2][-1]!=x:
        raise ValueError("incorrect host tip",m,k,j)
    root = x
    for i,d in enumerate(dist):
        p,q = bank[n-1-d]
        gap = q-p
        if (n+q,gap)!=(6*m+5+d,2+2*d):
            raise ValueError("wrong donor rows",m,k,j,d)
        following = root+sign*(-1 if i%2 else 1)*gap
        high = min(root,following)+n+q
        placed.append((p,q,(root,following,high)))
        root = following
    arms = verify(m,placed,host,len(keep),k)
    return [tri for _,_,tri in placed],arms,d0


def controls():
    cases = set()
    for m in range(17,51):
        for k in range(1,m//12+1):
            for j in range(1,(2*m+1)//3+1):
                for sign in directions(m,k,j):
                    cases.add((m,k,j,sign))
    for m in (63,64,65,95,96,97,98,127,128,129,191,192,193,255,256,257,319,320,321,511,512,513):
        for k in {1,m//32,m//24,m//18-1,m//18,m//18+1,m//12-1,m//12}:
            if k<1:
                continue
            eligible = {sign:[] for sign in (-1,1)}
            for j in range(1,(2*m+1)//3+1):
                for sign in directions(m,k,j):
                    eligible[sign].append(j)
            for sign,js in eligible.items():
                if js:
                    cases.update((m,k,j,sign) for j in {js[0],js[-1],js[len(js)//2]})
    outcomes = Counter()
    ntri = 0
    for m,k,j,sign in sorted(cases):
        graph,arms,d0 = build(m,k,j,sign)
        outcomes[sign,d0] += 1
        ntri += len(graph)
    if set(outcomes)!={(-1,d) for d in (1,2,4,5)}|{(1,d) for d in (0,2,3,5)}:
        raise ValueError("missing tested donor offset",outcomes)
    invalid = ((16,1,7,1),(64,0,20,1),(64,5,24,-1),(100,2,1,1),(100,2,70,-1),(96,1,24,0))
    for case in invalid:
        try:
            build(*case)
        except ValueError as exc:
            if exc.args[0]!="outside the proved parameter range":
                raise
        else:
            raise ValueError("invalid parameter accepted",case)
    count = {f"{a},{b}":c for (a,b),c in sorted(outcomes.items())}
    print(json.dumps({"literal graphs":len(cases),"triangles":ntri,"negative controls":len(invalid),
                      "counts by sign and first distance":count,"largest order":max(4*m+2 for m,k,j,d in cases)}))


if __name__=="__main__":
    controls()
