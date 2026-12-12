"""Literal and structural checks for the two marked vertices construction."""
import importlib.util
from itertools import combinations, product
import json
from pathlib import Path
import sys


def need(condition, reason):
    if not condition:
        raise ValueError(reason)


def import_linear(path):
    spec = importlib.util.spec_from_file_location('linear_seed', path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def orient(parents, target):
    """Reorder the two new children per block to put target in colour C."""
    route = [target]
    while route[-1]:
        route.append(parents[(route[-1]-1)//2])
    forced = {v:'AB'[depth % 2] for depth,v in enumerate(reversed(route))}
    forced[target] = 'C'
    new_id, colours, changed = {0:0}, {0:'A'}, []
    for i,p in enumerate(parents):
        children = [2*i+1, 2*i+2]
        available = [c for c in 'ABC' if c != colours[p]]
        if any(v in forced and forced[v] != c for v,c in zip(children,available)):
            children.reverse()
        changed.append(new_id[p])
        for new,old,c in zip((2*i+1,2*i+2),children,available):
            need(old not in forced or forced[old] == c, 'path colouring')
            new_id[old], colours[old] = new,c
    need(colours[target]=='C', 'target colour')
    return changed, new_id[target]


def components(pairs, k):
    owner = {p:i for i,pair in enumerate(pairs) for p in pair}
    links = [set() for pair in pairs]
    for p,i in owner.items():
        j = owner.get(k-p)
        if j is not None and j != i:
            links[i].add(j)
    need(sum(map(len,links)) < len(pairs), 'component edge bound')
    seen, groups = set(), []
    for i in range(len(pairs)):
        if i in seen:
            continue
        group, todo = {i}, [i]
        while todo:
            fresh = links[todo.pop()] - group
            todo.extend(fresh)
            group.update(fresh)
        groups.append(group)
        seen.update(group)
    groups.sort(key=len)
    limit = 0
    for g in groups:
        need(len(g)<=limit+1, 'gap in attainable loads')
        limit += len(g)
    return groups


def pairing(pairs, deficit, hooked=False):
    size = len(pairs)
    positions = set(range(1,2*size+1))
    if hooked:
        positions ^= {2*size, 2*size+1}
    need(sorted(y-x for x,y in pairs)==list(range(deficit,deficit+size)), 'pair differences')
    need({x for pair in pairs for x in pair}==positions, 'pair positions')


def demo(labels, blocks, e, target, pad, bulk, cases):
    S, R = len(blocks), len(blocks)+len(pad)
    hooked = R%4==2
    pairing(pad, S+1, hooked)
    pairing(bulk, R+1)
    n, U = R+len(bulk), -labels[target]
    m, H = n-R, 3*n-2*R
    need(S < U < R and S%4==0 and (n%4>=2)==hooked, 'seed and order')
    need(n>=3*R+1, 'bulk length')
    need(R-e <= (n-e+1)//2, 'larger fan insufficient')
    base = [tuple(v if v>=0 else H-v for v in (labels[j] for j in tri)) for tri in blocks]
    base.extend((0,H+2*S+x,H+2*S+y) for x,y in pad)
    target_label = H+U
    need(all(tri[0]==0 for tri in base[e:]), 'noncore root attachment')
    groups = components(bulk,n-2*R+U)
    weights = set(range(1,3*n+1))
    if hooked:
        weights ^= {3*n,3*n+1}
    for count in cases:
        left,selected = count,set()
        for group in reversed(groups):
            if left>=len(group):
                selected.update(group)
                left -= len(group)
        need(left==0, 'unattained split')
        tris = base.copy()
        for i,(x,y) in enumerate(bulk):
            tri = (0,n+x,n+y)
            tris.append(tuple(target_label-v for v in tri) if i in selected else tri)
        added = tris[e:]
        need(sum(tri[0]==target_label for tri in added)==count and
             sum(tri[0]==0 for tri in added)==n-e-count, 'new hub incidences')
        marks = {v for tri in tris for v in tri}
        need(len(marks)==2*n+1 and min(marks)==0 and max(marks)==max(weights), 'literal vertices')
        diffs = [abs(a-b) for tri in tris for a,b in combinations(tri,2)]
        need(len(diffs)==3*n and len(set(diffs))==len(diffs) and set(diffs)==weights,
             'literal edge multiset')
    return {'order':n, 'core':e, 'targetOffset':U, 'splits':len(cases),
            'maxComponent':max(map(len,groups)), 'components':len(groups)}


def main(linear):
    oriented = 0
    for e in range(1,5):
        for parents in product(*(range(2*i+1) for i in range(e))):
            for target in range(1,2*e+1):
                order,v = orient(parents,target)
                plan = linear.plan(order)
                linear.check_plan(order,plan)
                U = -linear.label_mark(plan,*plan.vertices[v])
                need(plan.seed_order < U <= 2*plan.seed_order, 'target offset')
                oriented += 1

    ext = lambda r:list(linear.extremal_pairs(r))
    def bulk(r,two_blocks):
        pairs = ext(r)
        if two_blocks:
            shift = 2*len(pairs)
            pairs += [(x+shift,y+shift) for x,y in ext(3*r+1)]
        return pairs

    # Two core triangles meet at H+8, and the target H+7 is not adjacent to 0.
    # Replace (0,H+6,H+7) by (H+8,1,H+7); their three differences agree.
    labels = [0,-4,-8,1,-7,-2,-5,-1,-3]
    blocks = [(0,1,2),(2,3,4),(0,5,6),(0,7,8)]
    hooked = [(1,15),(3,16),(2,13),(7,19),(8,18),(12,21),(10,17),(5,11),(6,14),(4,9)]
    result = []
    for tail in [ext(4),hooked]:
        R = 4+len(tail)
        for two_blocks in [False,True]:
            pairs = bulk(R,two_blocks)
            result.append(demo(labels,blocks,2,4,tail,pairs,range(len(pairs)+1)))

    for parents,target in [([0,2,4],6), ([0,0,3,5,6],9)]:
        order,v = orient(parents,target)
        plan = linear.plan(order)
        labels,blocks = linear.materialize(plan)
        tail = ext(plan.seed_order)
        R = plan.seed_order+len(tail)
        pairs = bulk(R,False)
        m = len(pairs)
        n = m+R
        counts = [0,1,m//3,(n-len(parents))//2,m-1,m]
        result.append(demo(labels,blocks,len(parents),v,tail,pairs,counts))
    return {'markedPlantedCoresTested':oriented,'literalCases':result}


if __name__=='__main__':
    path = Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('linear.py')
    print(json.dumps(main(import_linear(path)),indent=2))
