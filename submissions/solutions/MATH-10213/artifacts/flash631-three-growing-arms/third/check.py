"""Hooked Skolem labelings for prescribed three-arm cacti at order 4m-1."""
from collections import Counter, defaultdict
from itertools import combinations
import json


def pairs(m):
    """Return the O'Keefe slots in decreasing order of the upper slot."""
    return ([(4*m,8*m-1)]
            + [(4*m+i,8*m-2-i) for i in range(1,2*m-1)]
            + [(2*m+1,6*m-1),(2*m,4*m-1)]
            + [(h+2*(h>=m),4*m-1-h) for h in range(1,2*m-2)]
            + [(m,m+1)])


def directions(m,k,j):
    if k<1 or j<1:
        return ()
    a = (3*j)//2
    return tuple(sign for sign,lo,hi in (
        (1,9*k+12,m-3*k-12),
        (-1,3*k+12,m-9*k-12),
    ) if lo<=a<=hi)


def verify(n,placed,host,spine_size):
    labels = defaultdict(list)
    slots = []
    short = []
    edges = []
    for i,(p,q,triangle) in enumerate(placed):
        if len(set(triangle))!=3 or any(not 0<=v<=3*n+1 or v==3*n for v in triangle):
            raise ValueError("wrong vertex range or hook",i,triangle)
        lengths = sorted(abs(a-b) for a,b in combinations(triangle,2))
        if lengths!=[q-p,n+p,n+q]:
            raise ValueError("wrong row differences",i,lengths,(p,q))
        slots.extend((p,q))
        short.append(q-p)
        edges.extend(lengths)
        for v in triangle:
            labels[v].append(i)
    if (len(placed)!=n or len(labels)!=2*n+1 or sorted(slots)!=[*range(1,2*n),2*n+1]
        or sorted(short)!=list(range(1,n+1)) or sorted(edges)!=[*range(1,3*n),3*n+1]):
        raise ValueError("wrong complete inventory")
    intended = {(i,i+1) for i in range(n-1) if i!=spine_size-1}
    intended.add((host,spine_size))
    actual = Counter(tuple(inc) for inc in labels.values() if len(inc)>1)
    if actual!=Counter(intended):
        raise ValueError("wrong block-incidence tree")
    arms = (host,spine_size-1-host,n-spine_size)
    if not 0<arms[2]<arms[1]<arms[0]:
        raise ValueError("wrong arm order",arms)
    return arms


def build(m,k,j,sign):
    if sign not in directions(m,k,j):
        raise ValueError("outside the proved parameter ranges",m,k,j,sign)
    n = 4*m-1
    top = 3*n+1
    b = int(m%3==1)
    x = 5*m+b-(3*j)//2
    anchor = x-1+b
    residue = (sign*(2*m-anchor))%3
    d0 = residue if (residue-k)%2==0 else residue+3
    distances = [12*(i//2)+d0+3*(i%2) for i in range(k)]
    donors = {n-2-d for d in distances}
    bank = pairs(m)
    retained = [i for i in range(n-1) if i not in donors]
    raw_host = 2*m+j
    host = raw_host+b
    if (len(retained),retained[raw_host])!=(n-1-k,raw_host):
        raise ValueError("donors were not after the host")
    left, right = 0,top
    skip_moves = 0
    frame = []
    splice = None
    for i,index in enumerate(retained):
        p,q = bank[index]
        width = n+q
        if i%2:
            left = right-width
        else:
            if b and index==2*m:
                splice = (left,left+1,left+5*m)
                left += 1
            right = left+width
        if i and index!=retained[i-1]+1:
            if index!=retained[i-1]+2 or i%2:
                raise ValueError("omitted width bonus did not move right",i,index)
            skip_moves += 1
        frame.append((p,q,left,right))
    U = left
    if U!=m+1+b+(2*m-2-k)//2 or skip_moves!=k-int(d0==0):
        raise ValueError("wrong rail accounting",U,skip_moves)
    placed = []
    for i,(p,q,l,r) in enumerate(frame):
        if b and i==2*m:
            if splice!=(m+1,m+2,6*m+1):
                raise ValueError("wrong splice labels",splice)
            placed.append((*bank[-1],splice))
        g = q-p
        if 1<=i<2*m-1:
            lo = l+g
            tip = lo if lo>U and lo!=3*m+b else r-g
        else:
            tip = l+g if i in (0,2*m-1,2*m,raw_host) else r-g
        placed.append((p,q,(l,r,tip)))
    if placed[host][2][2]!=x:
        raise ValueError("wrong host tip")
    spine_size = len(placed)
    if not b:
        placed.append((*bank[-1],(x,anchor,x+5*m-1)))
    joint = anchor
    for i,d in enumerate(distances):
        p,q = bank[n-2-d]
        if (n+q,q-p)!=(6*m+1+d,3+2*d):
            raise ValueError("wrong donor width or gap",d)
        following = joint+sign*(-1 if i%2 else 1)*(q-p)
        far = min(joint,following)+n+q
        placed.append((p,q,(joint,following,far)))
        joint = following
    reflected = [(p,q,tuple(top-v for v in tri)) for p,q,tri in placed]
    arms = verify(n,reflected,host,spine_size)
    if arms!=(2*m+b+j,2*m-3-k-j,k+1-b):
        raise ValueError("wrong specified lengths",arms)
    return [tri for _,_,tri in reflected],arms,d0


def count_profiles(m,first_k=1):
    def count(lo,hi):
        return max(0,(2*hi+1)//3-(2*lo+2)//3+1)
    total = 0
    for k in range(first_k,(m-24)//12+1):
        p,q = 9*k+12,m-3*k-12
        r,s = 3*k+12,m-9*k-12
        total += count(p,q)+count(r,s)-count(max(p,r),min(q,s))
    return total


def controls():
    cases = set()
    for m in range(36,70):
        profiles = set()
        for k in range(1,(m-24)//12+1):
            for j in range(1,(2*m+1)//3+1):
                for sign in directions(m,k,j):
                    cases.add((m,k,j,sign))
                    profiles.add((k,j))
        if len(profiles)!=count_profiles(m):
            raise ValueError("profile count failed",m)
    for m in (95,96,97,98,127,128,129,191,192,193,255,256,257,319,320,321,511,512,513,809,810,811):
        for k in {1,2,m//24,m//18-1,m//18,m//18+1,(m-24)//12-1,(m-24)//12}:
            available = {sign:[] for sign in (1,-1)}
            for j in range(1,(2*m+1)//3+1):
                for sign in directions(m,k,j):
                    available[sign].append(j)
            for sign,js in available.items():
                if js:
                    cases.update((m,k,j,sign) for j in {js[0],js[len(js)//2],js[-1]})
    seen = Counter()
    ntri = last = splice = 0
    for m,k,j,sign in sorted(cases):
        graph,_,d0 = build(m,k,j,sign)
        ntri += len(graph)
        last += d0==0
        splice += m%3==1
        seen[m%3,sign,d0] += 1
    possible = {(r,sign,d) for r in range(3) for sign in (1,-1) for d in range(6)
                if d%3 in {sign*(1-2*(r==1))%3,sign*(2-2*(r==1))%3}}
    if set(seen)!=possible:
        raise ValueError("insufficient offset cases",possible-set(seen))
    bad_inputs = ((35,1,10,-1),(100,0,20,1),(96,9,31,1),
                  (100,2,1,1),(100,2,70,-1),(96,1,24,0))
    for case in bad_inputs:
        try:
            build(*case)
        except ValueError as failure:
            if failure.args[0]!="outside the proved parameter ranges":
                raise
        else:
            raise ValueError("invalid parameter accepted",case)
    print(json.dumps({"literal constructions":len(cases),"triangles":ntri,"bridged unit rows":splice,
                      "last regular row donated":last,"negative controls":len(bad_inputs),
                      "largest order":max(4*m-1 for m,k,j,sign in cases),
                      "residue, sign and distance counts":{f"{r},{s},{d}":v for (r,s,d),v in sorted(seen.items())},
                      "shape count at m=10000":count_profiles(10000),
                      "linear-arm count at m=10000":count_profiles(10000,417)}))


if __name__=="__main__":
    controls()
