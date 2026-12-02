"""Replay a modular seed and the completion together on seven prescribed marks."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import runpy

seed = runpy.run_path(str(Path(__file__).with_name("check_seed.py")))


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def choose_low(rows, low, high, count, z, H):
    """Build the graph from actual outside labels and use descending component sizes."""
    low_owner = {z + low + x: i for i, row in enumerate(rows) for x in row}
    adj = [set() for _ in rows]
    for i, row in enumerate(rows):
        for x in row:
            j = low_owner.get(high-z-x)
            if j is not None and j != i:
                adj[i].add(j)
                adj[j].add(i)
    reserved = {i for i, (_, y) in enumerate(rows) if z+low+y>H}
    require(all(not adj[i] for i in reserved), "reserved pair is not isolated")
    require(sum(map(len, adj)) < len(rows)-len(reserved), "component edge bound")
    todo = set(range(len(rows))) - reserved
    groups = []
    while todo:
        stack = [todo.pop()]
        group = list(stack)
        while stack:
            new = adj[stack.pop()] & todo
            todo.difference_update(new)
            stack.extend(new)
            group.extend(new)
        groups.append(group)
    low_rows = set()
    for group in sorted(groups, key=len, reverse=True):
        if len(group) <= count:
            low_rows.update(group)
            count -= len(group)
    require(count == 0, "missing component size")
    return low_rows


def replay():
    g, q, e = 61, 4, 3
    parents = (0, 1, 2)
    A0, marks, prefix = seed["build"](parents, g, q, seed["repeated"](3*q, 4))
    # An ordinary length-23, defect-eight pairing, with starts in increasing gap order.
    tiny = (4,6,35,25,18,9,26,27,16,2,5,24,21,13,7,8,20,14,11,1,10,17,3)
    pad = seed["inflate"]([(x,x+d) for d,x in enumerate(tiny,8)], 1215)
    seed["pairing"](pad, A0+1)
    A = A0+len(pad)
    R = A-2*q
    shifted = 2*(A0-3*q)
    prefix.extend((0,-shifted-p,-shifted-t) for p,t in pad)
    require(len(prefix) == R, "protected seed size")

    ell = (g-1)//2
    require(A % g == ell, "effective seed residue")
    d = (A-ell)//g+1
    tail = seed["extremal"](d-1)
    front = seed["extremal"](d+len(tail)-1)
    base = front + [(x+2*len(front),y+2*len(front)) for x,y in tail]
    seed["pairing"](base,d)
    M = len(base)
    m = g*M
    z = A+m
    n, H = z-2*q, z+2*m
    require(n == R+m and n%4 == A%4 == 1 and M%4 == 0, "ordinary control residues")
    seed["literal"](prefix,q,A,H,parents=parents)

    low_marks = sorted(x for x in marks if x>0)
    high_marks = sorted(-x for x in marks if x<0)
    require(len(low_marks)==4 and len(high_marks)==2, "seven-mark fixture")
    seed_low = max(x for row in prefix for x in row)
    require(all(x%g == 0 for x in [*low_marks,*high_marks]), "nonmodular mark")
    require(all(seed_low<x<=z for x in high_marks), "high offsets")
    v = max(low_marks)//g
    require(A-max(high_marks)>=g*(v+1), "reserved-slot gap")
    quota = 2*(M-v)
    high = H+high_marks[-1]
    secondary = [
        (W, W, high, load)
        for W, load in zip(low_marks, (2*M+3,3*M+7,M//3,4*M+12), strict=True)
    ]
    secondary.append((H+high_marks[0],0,H+high_marks[0],M+19))
    remaining = m-sum(load for _,_,_,load in secondary)
    loads = {0:(remaining+1)//2, high:remaining//2}
    loads.update({hub:load for hub,_,_,load in secondary})
    principal = {k:loads[k] for k in (0,high)}

    def reflected_residue(a):
        return (ell-a)%g+1

    require(sorted(reflected_residue(i)-i for i in range(1,g+1))
            == list(range(-ell,ell+1)), "inflation gaps")
    available = [tuple(sorted({i,reflected_residue(i)})) for i in range(1,g+1)
                 if i<=reflected_residue(i)]
    double_orbits = [pair for pair in available if len(pair)==2]
    active = set(available)
    vertices, edges = bytearray(3*n+1), bytearray(3*n+1)
    observed = Counter()

    def score_edges(triangle):
        for a,b in combinations(triangle,2):
            d0 = abs(a-b)
            require(1<=d0<=3*n and not edges[d0], "wrong or repeated edge difference")
            edges[d0] = 1

    for row in prefix:
        actual = tuple(x if x>=0 else H-x for x in row)
        for x in actual:
            require(0<=x<=3*n, "seed label range")
            vertices[x] = 1
        score_edges(actual)
    require(vertices.count(1)==2*R+1, "seed vertex count")

    def petal(hub, x, y):
        require(0<=hub<=3*n and vertices[hub] and seed_low<x<=H and seed_low<y<=H,
                "petal range")
        require(x != y and not vertices[x] and not vertices[y], "petal label collision")
        vertices[x] = vertices[y] = 1
        score_edges((hub,x,y))
        observed[hub] += 1

    def place(orbit, low, high_hub, take_low):
        rows = [(g*(x-1)+a,g*(y-1)+reflected_residue(a)) for x,y in base for a in orbit]
        low_rows = choose_low(rows,low,high_hub,take_low,z,H)
        for i,(x,y) in enumerate(rows):
            if i in low_rows:
                petal(low,z+low+x,z+low+y)
            else:
                petal(high_hub,high_hub-z-x,high_hub-z-y)

    used_double = 0
    for hub, low, upper, demand in secondary:
        while demand:
            orbit = double_orbits.pop()
            active.remove(orbit)
            take = min(quota,demand)
            demand -= take
            used_double += 1
            if hub == low:
                place(orbit,low,upper,take)
                principal[high] -= 2*M-take
            else:
                place(orbit,low,upper,2*M-take)
                principal[0] -= 2*M-take
    require(min(principal.values())>=0, "principal surplus budget")
    for orbit in sorted(active):
        size = len(orbit)*M
        take = min(size,principal[0])
        place(orbit,0,high,take)
        principal[0] -= take
        principal[high] -= size-take
    require(all(x==0 for x in principal.values()), "principal demand remains")
    require(observed==loads and vertices.count(1)==2*n+1 and edges.count(1)==3*n,
            "literal order, fan sizes and full spectrum")

    rejected = 0
    for (hub,x,y), failure in [
        ((low_marks[0],H+low_marks[0],H), "petal range"),
        ((0,z+1,z+1), "petal label collision"),
    ]:
        try:
            petal(hub,x,y)
        except ValueError as error:
            require(str(error)==failure, "incorrect corruption diagnostic")
            rejected += 1
        else:
            raise ValueError("invalid petal accepted")
    return dict(order=n, coreBlocks=e, markedVertices=len(loads), modulus=g,
                seedBlocks=R, freeTriangles=m, allocatedDoubleOrbits=used_double,
                actualAddedLoads=dict(sorted({**loads,0:loads[0]+R-e}.items())),
                rejectedCorruptions=rejected)


def pruning_cases():
    chosen_sets = cuts = 0
    for n in range(1,5):
        for history in product(*(range(2*i+1) for i in range(n))):
            blocks = [{parent,2*i+1,2*i+2} for i,parent in enumerate(history)]
            incidence = Counter(v for row in blocks for v in row)
            cut_vertices = {v for v,c in incidence.items() if c>1}
            if len(cut_vertices)>=2:
                retained = sum(len(row&cut_vertices)>=2 for row in blocks)
                require(1<=retained<=len(cut_vertices)-1, "cut-vertex core size")
                cuts += 1
            for k in range(2,2*n+2):
                for marks in map(set,combinations(range(2*n+1),k)):
                    dark = sum(not row&marks for row in blocks)
                    retained = sum(len(row&marks)!=1 or any(incidence[v]>1 for v in row-marks)
                                   for row in blocks)
                    require(1<=retained<=2*dark+2*(k-1), "arbitrary marked core size")
                    chosen_sets += 1
    return dict(arbitraryMarkedSets=chosen_sets, cutVertexSets=cuts)


def threshold_cases():
    cases = 0
    C = 110_000_000_000
    for e in (*range(1,17),63,128,1024):
        for k in (2,*sorted({min(6,2*e+1),e+1,2*e+1}-{2})):
            g = 12000*k*k+1
            ell = (g-1)//2
            D = max(3*e,12)
            for n in range(C*e*k**3,C*e*k**3+12):
                q = 4*((ell-n)*pow(8,-1,g)%g)
                p = 3*g*(D+1)+3*q+4
                p += (-p)%4
                p += 4*(-(5*(3*(p+3*q)+1)+4)*pow(60,-1,g)%g)
                r = 3*(p+3*q)+1
                A0 = 3*r+1
                A = 3*A0+1
                A += (n-A)%4
                A += 4*((ell-A)*pow(4,-1,g)%g)
                R = A-2*q
                d = (A-ell)//g+1
                v = A0//g
                M, residue = divmod(n-R,g)
                h0 = max(2*d-1,v,4)
                h = h0+(-h0)%4
                Umax = 4*r+2+2*g*D
                require(R<=A<=6000*g*e and v<=1301*e and A-Umax>=g*(v+1),
                        "seed to lift bounds")
                require(residue==M%4==0 and M>=max(2*v,2*d+3*h), "bulk sizes")
                require(n>=max(2*(378*e+94),1512*k*R,6048*k*g*v), "load budget")
                cases += 1
    return cases


if __name__ == "__main__":
    print(json.dumps(dict(combined=replay(), pruning=pruning_cases(),
                          thresholdCases=threshold_cases()),indent=2))
