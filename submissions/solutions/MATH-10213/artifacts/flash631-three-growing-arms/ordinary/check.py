"""Construct ordinary graceful three-arm cacti from the Skolem and Bang banks."""
from collections import Counter, defaultdict
from itertools import combinations
import json


def pairs(m,e):
    """The ordered slot pairs for 4m+e, for e equal to zero or one."""
    last = 2*m-3+e
    return ([(4*m+2*e+i,8*m+2*e-i) for i in range(2*m)]
            + [(2*m+1,6*m+2*e),(2*m+2*e,4*m-1+2*e)]
            + [(h+2*(h>=m+e),4*m-1+2*e-h) for h in range(1,last+1)]
            + [(m+e,m+1+e)])


def directions(m,e,k,j):
    if e not in (0,1) or k<1 or j<1:
        return ()
    a = (3*j)//2
    return tuple(s for s,lo,hi in (
        (1,9*k+4,m-3*k-3+2*e),
        (-1,3*k,m-9*k-7+2*e),
    ) if lo<=a<=hi)


def verify(n,rows,host,spine_size):
    labels = defaultdict(list)
    edges = []
    slots = []
    gaps = []
    for i,(p,q,triangle) in enumerate(rows):
        if len(set(triangle))!=3 or any(not 0<=v<=3*n for v in triangle):
            raise ValueError("inadmissible vertex",i,triangle)
        differences = sorted(abs(a-b) for a,b in combinations(triangle,2))
        if differences!=[q-p,n+p,n+q]:
            raise ValueError("wrong row differences",i,triangle,(p,q))
        edges.extend(differences)
        slots.extend((p,q))
        gaps.append(q-p)
        for a in triangle:
            labels[a].append(i)
    if (len(rows)!=n or len(labels)!=2*n+1 or sorted(edges)!=list(range(1,3*n+1))
        or sorted(slots)!=list(range(1,2*n+1)) or sorted(gaps)!=list(range(1,n+1))):
        raise ValueError("wrong complete inventory")
    intended = {(i,i+1) for i in range(n-1) if i!=spine_size-1}
    intended.add((host,spine_size))
    shared = Counter(tuple(v) for v in labels.values() if len(v)>1)
    if shared!=Counter(intended):
        raise ValueError("wrong complete block tree")
    arms = (host,spine_size-host-1,n-spine_size)
    if not 0<arms[2]<arms[1]<arms[0]:
        raise ValueError("wrong arm order",arms)
    return arms


def build(m,e,k,j,sign):
    """Return literal triangles, sorted arm lengths and the first donor distance."""
    if sign not in directions(m,e,k,j):
        raise ValueError("outside the proved ranges",m,e,k,j,sign)
    n = 4*m+e
    x = 5*m-1+2*e-(3*j)//2
    A = x-1
    residue = (sign*(2*m-A-2*e))%3
    d0 = residue if (residue-k-e)%2==0 else residue+3
    distances = [12*(i//2)+d0+3*(i%2) for i in range(k)]
    remove = {n-1,*(n-2-d for d in distances)}
    bank = pairs(m,e)
    keep = [i for i in range(n) if i not in remove]
    host = 2*m+1+j
    if keep[host]!=host:
        raise ValueError("wrong retained host")
    left,right = 0,3*n
    rails = []
    skips = 0
    for i,index in enumerate(keep):
        p,q = bank[index]
        width = n+q
        if i%2:
            right = left+width
        else:
            left = right-width
        if i and index!=keep[i-1]+1:
            if index!=keep[i-1]+2 or i%2==0:
                raise ValueError("omission failed to give a right move",i,index)
            skips += 1
        rails.append((p,q,left,right))
    U = left
    if U!=m+(2*m-2+e-k)//2 or skips!=k-int(d0==0):
        raise ValueError("wrong total rail loss",U,skips)
    out = []
    for i,(p,q,l,r) in enumerate(rails):
        g = q-p
        lo = l+g
        if i<2*m:
            tip = lo if lo>U and lo!=3*m-1 else r-g
        elif i in (2*m,2*m+1,host):
            tip = lo
        else:
            tip = r-g
        out.append((p,q,(l,r,tip)))
    if out[host][-1][-1]!=x:
        raise ValueError("incorrect host tip")
    p,q = bank[-1]
    out.append((p,q,(x,A,x+5*m+2*e)))
    root = A
    for index,d in enumerate(distances):
        p,q = bank[n-2-d]
        if (n+q,q-p)!=(6*m+2+2*e+d,3+2*d):
            raise ValueError("wrong regular donor row",d)
        following = root+sign*(-1 if index%2 else 1)*(q-p)
        tip = min(root,following)+n+q
        out.append((p,q,(root,following,tip)))
        root = following
    arms = verify(n,out,host,len(keep))
    return [triangle for _,_,triangle in out],arms,d0


def count_profiles(m,e,first_k=1):
    def count(lo,hi):
        return max(0,(2*hi+1)//3-(2*lo+2)//3+1)
    total = 0
    for k in range(first_k,(m-7+2*e)//12+1):
        p,q = 9*k+4,m-3*k-3+2*e
        r,s = 3*k,m-9*k-7+2*e
        total += count(p,q)+count(r,s)-count(max(p,r),min(q,s))
    return total


def controls():
    cases = set()
    for e in (0,1):
        for m in range(17,51):
            profiles = set()
            for k in range(1,m//12+1):
                for j in range(1,(2*m+1)//3+1):
                    for sign in directions(m,e,k,j):
                        cases.add((m,e,k,j,sign))
                        profiles.add((k,j))
            if len(profiles)!=count_profiles(m,e):
                raise ValueError("count disagrees with direct enumeration",m,e)
        for m in (63,64,65,95,96,97,98,127,128,129,191,192,193,255,256,257,319,320,321,511,512,513):
            for k in {1,m//32,m//24,m//18-1,m//18,m//18+1,m//12-1,m//12}:
                if k<1:
                    continue
                cases_by_sign = {d:[] for d in (1,-1)}
                for j in range(1,(2*m+1)//3+1):
                    for sign in directions(m,e,k,j):
                        cases_by_sign[sign].append(j)
                for sign,js in cases_by_sign.items():
                    if js:
                        cases.update((m,e,k,j,sign) for j in {js[0],js[-1],js[len(js)//2]})
    buckets = Counter()
    ntri = 0
    for m,e,k,j,sign in sorted(cases):
        graph,_,d0 = build(m,e,k,j,sign)
        buckets[e,sign,d0] += 1
        ntri += len(graph)
    possible = {(e,sign,d) for e in (0,1) for sign in (-1,1) for d in range(6)
                if d%3 in {sign*(2-e)%3,sign*(3-e)%3}}
    if set(buckets)!=possible:
        raise ValueError("missing an offset case",buckets)
    invalid = ((16,0,1,7,1),(64,2,0,20,1),(64,0,5,24,-1),
               (100,1,2,1,1),(100,0,2,70,-1),(96,1,1,24,0))
    for case in invalid:
        try:
            build(*case)
        except ValueError as exc:
            if exc.args[0]!="outside the proved ranges":
                raise
        else:
            raise ValueError("invalid parameter passed",case)
    counts = {f"{e},{s},{d}":v for (e,s,d),v in sorted(buckets.items())}
    print(json.dumps({"literal graphs":len(cases),"triangles":ntri,"negative controls":len(invalid),
                      "largest order":max(4*m+e for m,e,k,j,d in cases),
                      "counts by residue, sign and distance":counts,
                      "shape counts at m=10000":[count_profiles(10000,e) for e in (0,1)],
                      "linear-arm counts at m=10000":[count_profiles(10000,e,417) for e in (0,1)]}))


if __name__=="__main__":
    controls()
