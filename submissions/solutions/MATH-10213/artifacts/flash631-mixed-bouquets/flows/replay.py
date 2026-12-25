"""Lift literal labelled snakes, forget the labels, and recover directed flows."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, permutations, product
from math import factorial, prod
import json


SEEDS = {
    4: ((0,12,9), (12,1,8), (1,11,3), (11,5,10)),
    5: ((0,1,15), (1,14,6), (14,2,4), (2,9,13), (9,3,12)),
}
RULERS = ((0,1,7,23), (0,2,14,19), (0,3,13,21), (0,4,15,24))
PAIRS = (
    ((1,9),(3,10),(5,11),(2,7),(8,12),(13,16),(4,6),(14,15)),
    ((1,11),(3,12),(5,13),(7,14),(2,8),(4,9),(6,10)),
)
HOOK = ((1,4),(5,7),(2,3))
EVEN = [p for p in permutations(range(4))
        if sum(x>y for i,x in enumerate(p) for y in p[i+1:]) % 2 == 0]


def cap(m, hooked):
    b = int(hooked)
    low = [(0,8+2*b+p,8+2*b+q) for p,q in PAIRS[b]]
    high = 147*m+24
    return low + ([(0,high+p,high+q) for p,q in HOOK] if hooked else [])


def options(m):
    # Local slots are parent, forward child, side child, vacant. Every child
    # cell is filled afresh, so slots only have to be consistent within a row.
    seed = SEEDS[m]
    return [[[tuple(tuple(49*v+r[p[h]]-r[p[d]] for h,v in enumerate(row))
                    for p in EVEN) for d in (0,3)] for row in seed] for r in RULERS]


def lift(m, masks, choices, hooked):
    rows = [tuple(49*v for v in row) for row in SEEDS[m]]
    for layer, mask in enumerate(masks):
        for i in range(m):
            collapsed = i == 0 or mask & (1 << (i-1))
            rows.extend(choices[layer][i][0 if collapsed else 1])
    return rows+cap(m,hooked)


def flow(m, masks):
    count = Counter()
    for mask in masks:
        path = [0]+[i for i in range(1,m) if mask & (1 << (i-1))]+[m]
        count.update(zip(path,path[1:]))
    return count


def signed(rows):
    return [(y-x,z-x,z-y) for x,y,z in rows]


def graph(rows):
    adj = defaultdict(list)
    for i,row in enumerate(rows,1):
        for v in row:
            adj[-i].append(v)
            adj[v].append(-i)
    return adj


def root_tree(adj,root):
    order = [root]
    parent = {root:None}
    for v in order:
        for w in adj[v]:
            if w == parent[v]:
                continue
            assert w not in parent
            parent[w] = v
            order.append(w)
    assert len(order) == len(adj)
    return parent,order


def shape_and_centroid(adj):
    # The canonical form uses the tree centroid(s), without any designated
    # vertex, flow, layer, backbone, or label. Include the incidence node kind.
    start = next(iter(adj))
    parent,order = root_tree(adj,start)
    size = {}
    centers = []
    for v in reversed(order):
        sizes = [size[w] for w in adj[v] if parent[w]==v]
        size[v] = 1+sum(sizes)
        if 2*max([len(adj)-size[v],*sizes]) <= len(adj):
            centers.append(v)
    def code(v,previous):
        return ('V' if v>=0 else 'B')+'('+''.join(sorted(
            code(w,v) for w in adj[v] if w!=previous))+')'
    return min(code(v,None) for v in centers), 0 in centers


def decode(adj,m,c):
    largest = max(len(neighbors) for v,neighbors in adj.items() if v>=0)
    roots = [v for v,neighbors in adj.items() if v>=0 and len(neighbors)==largest]
    assert len(roots)==1 and 2*largest==2*(49+c)
    def vertex(v,via):
        blocks = [tuple(sorted(vertex(w,b) for w in adj[b] if w!=v))
                  for b in adj[v] if b!=via]
        return tuple(sorted(blocks))
    site = vertex(roots[0],None)
    lengths = {}
    pure = ()
    for length in range(1,m+1):
        pure = ((),(pure,) if length>1 else ())
        lengths[pure] = length
    result = Counter()
    for i in range(m):
        counts = Counter(site)
        if i==0:
            counts[((),())] -= c
        singleton = []
        for branch,k in counts.items():
            assert k>=0
            q,r = divmod(k,12)
            if q:
                j = i+lengths[branch]
                assert i<j<=m
                result[i,j] += q
            if r:
                assert r==1
                singleton.append(branch)
        assert len(singleton)==1 and singleton[0][0]==()
        site = singleton[0][1]
    assert site==()
    return result


def transfer():
    parts = ((4,),(3,1),(2,2),(2,1,1),(1,1,1,1))
    matrix = []
    for part in parts:
        counts = Counter()
        for remain in product(*(range(x+1) for x in (*part,4))):
            if sum(remain)==4:
                counts[tuple(sorted(filter(None,remain),reverse=True))]+=1
        matrix.append([counts[p] for p in parts])
    values = []
    vector = [1]*len(parts)
    for m in range(1,11):
        values.append(vector[0])
        vector = [sum(a*b for a,b in zip(row,vector)) for row in matrix]
    return matrix,values


def fiber_size(arcs,m):
    result = 1
    for i in range(m):
        loads = [arcs[i,j] for j in range(i+1,m+1)]
        result *= factorial(sum(loads))//prod(factorial(a) for a in loads)
    return result


def check(m,hooked,ordered):
    choices = options(m)
    baseline = lift(m,(0,)*4,choices,hooked)
    vertices = {v for row in baseline for v in row}
    diffs = signed(baseline)
    n = len(baseline)
    assert sorted(abs(d) for ds in diffs for d in ds)==[*range(1,3*n),3*n+int(hooked)]
    assert len(vertices)==2*n+1 and max(vertices)==3*n+int(hooked)
    assert not hooked or 3*n not in vertices
    menus = range(1 << (m-1))
    schedules = product(menus, repeat=4) if ordered else combinations_with_replacement(menus,4)
    shapes = {}
    flows = {}
    fiber_counts = Counter()
    noncentroid = 0
    total = 0
    for masks in schedules:
        rows = lift(m,masks,choices,hooked)
        assert signed(rows)==diffs and {v for row in rows for v in row}==vertices
        adj = graph(rows)
        canonical, root_is_centroid = shape_and_centroid(adj)
        noncentroid += int(not root_is_centroid)
        recovered = decode(adj,m,len(cap(m,hooked)))
        assert recovered==flow(m,masks)
        key = tuple(sorted(recovered.items()))
        assert shapes.setdefault(canonical,key)==key and flows.setdefault(key,canonical)==canonical
        weight = 1 if ordered else factorial(4)//prod(factorial(k) for k in Counter(masks).values())
        fiber_counts[key] += weight
        total += 1
    assert len(shapes)==transfer()[1][m-1]
    assert sum(fiber_counts.values())==2**(4*(m-1))
    for key,k in fiber_counts.items():
        assert k==fiber_size(Counter(dict(key)),m)
    return dict(m=m,hooked=hooked,triangles=n,degree=2*(49+len(cap(m,hooked))),
                schedules=total,ordered=ordered,canonical_shapes=len(shapes),
                ordered_fiber_histogram=sorted(Counter(fiber_counts.values()).items()),
                root_not_centroid_schedules=noncentroid)


if __name__=='__main__':
    matrix, counts = transfer()
    cases = [check(4,False,True),check(4,True,False),check(5,False,False),
             check(5,True,False)]
    print(json.dumps(dict(matrix=matrix,shape_counts=counts,literal_checks=cases),indent=2))
