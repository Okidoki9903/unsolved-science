"""Check the vacant strip by constructing every vertex and edge of two cacti."""

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json
import runpy


def require(condition, message):
    if not condition:
        raise ValueError(message)


def from_starts(defect, starts):
    return [(x, x + j) for j, x in enumerate(starts, defect)]


def consecutive(a):
    """Two consecutive extremal ordinary Langford ranges starting at a+1."""
    result = []
    for b in (a, 3*a+1):
        shift = 2*len(result)
        for x in range(1, 2*b+2):
            y = (3*b+3 if x <= b+1 else 5*b+4) - x
            result.append((shift+x, shift+y))
    return result


def extremal(a):
    return [(x, (3*a+3 if x <= a+1 else 5*a+4)-x) for x in range(1,2*a+2)]


def check_pairs(rows, defect, hooked=False):
    k = len(rows)
    expected = list(range(1, 2*k+1))
    if hooked:
        expected[-1] += 1
    require(all(x < y for x,y in rows) and
            sorted(p for row in rows for p in row) == expected, "pairing positions")
    require(sorted(y-x for x,y in rows) == list(range(defect,defect+k)), "pairing gaps")


def components(rows, low, upper, z):
    """Find cross-type collisions from the literal placed labels."""
    down = {z+low+p:i for i,row in enumerate(rows) for p in row}
    adjacency = [set() for _ in rows]
    for i,row in enumerate(rows):
        for p in row:
            j = down.get(upper-z-p)
            if j is not None and i != j:
                adjacency[i].add(j)
                adjacency[j].add(i)
    require(sum(map(len,adjacency)) < len(rows), "strict edge bound")
    groups = []
    pending = set(range(len(rows)))
    while pending:
        frontier = [pending.pop()]
        group = set(frontier)
        while frontier:
            extra = adjacency[frontier.pop()] & pending
            pending -= extra
            frontier.extend(extra)
            group.update(extra)
        groups.append(group)
    sizes = 1
    for group in groups:
        sizes |= sizes << len(group)
    require(sizes == (1 << (len(rows)+1))-1, "split count missing")
    return groups


def tree_plan(orbits, labels, wants, M, last_key):
    tree = runpy.run_path(str(Path(__file__).with_name("check_tree.py")))
    witness = tree["solve"](wants, 2, M)
    require(witness is not None, "tree allocation")
    tree["replay"](wants, 2, M, witness)
    singleton, groups = witness
    key = next(k for k, rows in orbits.items() if len(rows)==M)
    require(singleton==0, "singleton at zero in this fixture")
    yield key, labels[0], labels[2], M
    normalized = [(labels[i],labels[j],take) if i<2 else (labels[j],labels[i],rest)
                  for i,take,j,rest in groups]
    first = next(i for i,(low,_,take) in enumerate(normalized) if low==labels[1] and take==2*M)
    yield last_key, *normalized.pop(first)
    others = [k for k in orbits if k not in (key,last_key)]
    for k, (low,high,take) in zip(others,normalized,strict=True):
        yield k, low, high, take


def replay(g, q, initial, front, tail, hooked, omit_pivot=False, use_tree=False):
    A = 3*q+len(initial)
    h, T = len(front), A+len(front)
    final = T+len(tail)
    ell = (g-1)//2
    check_pairs(initial,3*q+1)
    check_pairs(front,A+1)
    check_pairs(tail,T+1,hooked)
    require(A%4==0 and h%(4*g)==0 and h>=2*A+1 and final%g==ell, "seed arithmetic")
    require(final>=3*T+1 and (final%4 in (2,3))==hooked, "terminal length and parity")

    R = final-2*q
    d = (final-ell)//g+1
    base = consecutive(d-1)
    M, m = len(base),g*len(base)
    n, z = R+m,final+m
    H = z+2*m
    cap = 3*n+int(hooked)
    check_pairs(base,d)
    require(M%4==0 and z==n+2*q and z%g==ell and H+2*(final-3*q)==3*n,
            "bulk arithmetic")

    W = g
    core = next((x,y) for x,y in initial if y-x==W)
    U = core[1]+2*h
    upper = H+U
    require(W<=A and U%g==0 and T<U<=final-g, "shifted mark clearance")
    core_labels = (0,W,upper)
    extra_offsets = (g,4*g) if use_tree else ()
    extra_hubs = tuple(H+2*h+x for x in extra_offsets)
    marked_rows = [row for row in initial if set(row)&set(extra_offsets)]
    require(core not in marked_rows and len(marked_rows)==len(extra_hubs), "distinct core vanes")
    require(all(T<v-H<=final-g and (v-H)%g==0 for v in extra_hubs), "extra mark clearance")
    root_rows = []
    if q:
        require(q==4, "fixture shim size")
        small = [(1,5),(2,3),(6,8),(4,7)]
        check_pairs(small,1)
        root_rows.extend((q+x,q+y) for x,y in small)
    root_rows.extend((H+2*h+x,H+2*h+y) for x,y in initial if (x,y)!=core)
    pivots = 0
    for x,y in front:
        use_low = x<=W and not (omit_pivot and x==W)
        root_rows.append((y-x if use_low else H+x,H+y))
        pivots += use_low
    offset = H+2*(T-3*q)
    root_rows.extend((offset+x,offset+y) for x,y in tail)
    require(len(root_rows)+1==R, "physical seed size")

    vertices = bytearray(cap+1)
    edge_set = bytearray(cap+1)
    load = Counter()

    def edges(hub,x,y):
        for a,b in combinations((hub,x,y),2):
            gap = abs(a-b)
            require(1<=gap<=cap and not edge_set[gap], "edge difference collision")
            edge_set[gap] = 1

    for v in core_labels:
        vertices[v] = 1
    edges(*core_labels)

    def add(hub,x,y):
        require(vertices[hub] and 0<x<y<=cap, "literal label range")
        require(not vertices[x] and not vertices[y], "vertex label collision")
        vertices[x] = vertices[y] = 1
        edges(hub,x,y)
        load[hub] += 1

    for x,y in root_rows:
        add(0,x,y)
    require(all(vertices[i] for i in extra_hubs), "extra marks are in the seed")
    core_size = 1+len(extra_hubs)
    load[0] -= len(extra_hubs)
    expected_seed = (b"\x01"*final + b"\x00"*(H-final) +
                     b"\x01"*(cap-H-2*hooked) + b"\x00\x01"*hooked)
    require(edge_set[1:]==expected_seed, "seed difference bands")
    if not omit_pivot:
        require(pivots==W and not any(vertices[H+1:H+W+1]), "vacant strip")

    def involution(a):
        return (ell-a)%g+1

    orbits = defaultdict(list)
    for x,y in base:
        for a in range(1,g+1):
            b = involution(a)
            orbits[min(a,b)].append((g*(x-1)+a,g*(y-1)+b))
    all_rows = [row for rows in orbits.values() for row in rows]
    check_pairs(all_rows,final+1)
    last_key = next(key for key, rows in orbits.items() if any(y==2*m for _,y in rows))
    if use_tree:
        labels = (0,W,upper,*extra_hubs)
        wants = (12000,7000,6500,4500,2940)
        require(sum(wants[:2])>=2*len(labels)*M and sum(wants[2:])>=2*len(labels)*M,
                "two residual mass inequalities")
        expected = dict(zip(labels,wants,strict=True))
        expected[0] += R-core_size
        plan = tree_plan(orbits,labels,wants,M,last_key)
    else:
        plan = ((key,W if key==last_key or key%3!=0 else 0,upper,None) for key in orbits)
    slots_used_in_strip = 0
    for key,low,high,take in plan:
        rows = orbits[key]
        groups = components(rows,low,high,z)
        if take is None:
            if key==last_key:
                last = next(i for i,(_,y) in enumerate(rows) if y==2*m)
                select = next(group for group in groups if last in group)
            else:
                select = groups[0]
            require(0<len(select)<len(rows), "both types used in the orbit")
        else:
            select = set()
            for group in sorted(groups,key=len,reverse=True):
                if len(group)<=take:
                    select.update(group)
                    take -= len(group)
            require(take==0, "planned split")
        for i,(x,y) in enumerate(rows):
            if i in select:
                a,b = z+low+x,z+low+y
                slots_used_in_strip += (a>H)+(b>H)
                add(low,a,b)
            else:
                add(high,high-z-y,high-z-x)
    require(vertices[H+W] and slots_used_in_strip>0, "last bulk slot used at low mark")
    require(sum(load.values())+core_size==n and vertices.count(1)==2*n+1, "cactus size")
    require(edge_set[1:]==b"\x01"*(3*n-hooked)+b"\x00\x01"*hooked, "final differences")
    require(load[0]>R-core_size if g>1 else load[0]==R-core_size, "root allocation")
    require(load[W]>0 and load[upper]>0, "nonroot allocation")
    if use_tree:
        require(load==expected, "five literal requested loads")
    return dict(g=g,q=q,startingA=A,prepended=h,pivots=pivots,finalA=final,
                seedTriangles=R,coreTriangles=core_size,finalOrder=n,hooked=hooked,
                pairOrbits=len(orbits),treeAllocation=use_tree,
                labelsInVacantStrip=slots_used_in_strip,loads=dict(sorted(load.items())))


def main():
    short = (11,41,46,13,43,32,47,5,33,25,29,10,2,38,3,4,34,16,7,1,8,6,27,9,12,21,26,18)
    ordinary_initial = [(5*(x-1)+1+i,5*(y-1)+1+(2*i)%5)
                        for x,y in from_starts(3,short) for i in range(5)]
    ordinary = (61,4,ordinary_initial,consecutive(152),extremal(1372),False)
    hooked_front = (19,12,8,6,1,3,11,9,4,2,5,7)
    hooked_tail = (33,23,35,6,27,16,20,18,12,30,9,17,34,19,22,32,25,28,31,11,3,1,5,29,
                   24,4,14,15,7,21,8,13,2,10)
    hooked = (1,0,[(1,5),(2,3),(6,8),(4,7)],from_starts(5,hooked_front),
              from_starts(17,hooked_tail),True)
    examples = [replay(*ordinary),replay(*hooked),replay(*ordinary,use_tree=True)]
    failures = 0
    for args in (ordinary,hooked):
        try:
            replay(*args,omit_pivot=True)
        except ValueError as error:
            require(str(error)=="vertex label collision", "wrong negative-control failure")
            failures += 1
        else:
            raise ValueError("missing pivot did not cause a collision")
    return dict(examples=examples,missingPivotsRejected=failures)


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
