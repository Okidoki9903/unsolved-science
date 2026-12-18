"""Build the fan product and verify literal incidences and Rosa spectra."""

from collections import Counter, defaultdict
from itertools import combinations
import json


def require(condition, problem):
    if not condition:
        raise ValueError(problem)


def vertex_set(blocks):
    return {v for row in blocks for v in row}


def root_order(blocks):
    """Reconstruct the rooted block–vertex incidence tree from unordered rows."""
    at = defaultdict(list)
    for i,row in enumerate(blocks):
        require(len(set(row))==3, "triangle has repeated endpoint")
        for v in row:
            at[v].append(i)
    pending = [0]
    seen_vertices, seen_rows = {0}, set()
    result = []
    for p in pending:
        for i in at[p]:
            if i in seen_rows:
                continue
            seen_rows.add(i)
            x,y = (v for v in blocks[i] if v!=p)
            require(x not in seen_vertices and y not in seen_vertices, "incidence contains a cycle")
            seen_vertices.update((x,y))
            pending.extend((x,y))
            result.append((p,x,y))
    require(len(result)==len(blocks), "triangles disconnected from zero")
    return result


def score(blocks, hooked=False):
    N = len(blocks)
    cap = 3*N+int(hooked)
    vertices = vertex_set(blocks)
    require(len(vertices)==2*N+1 and min(vertices)==0 and max(vertices)==cap, "vertex inventory")
    gaps = sorted(abs(a-b) for row in blocks for a,b in combinations(row,2))
    want = list(range(1,3*N+1))
    if hooked:
        want[-1] += 1
    require(gaps==want, "edge differences")
    root_order(blocks)
    return Counter(v for row in blocks for v in row)


def pairing(k):
    hooked = k%4 in (2,3)
    limit = 2*k+int(hooked)
    slots = set(range(1,limit+1))
    if hooked:
        slots.remove(2*k)
    rows = {}

    def find(gap, vacant):
        if not gap:
            return True
        for x in sorted(vacant):
            y = x+gap
            if y in vacant:
                rows[gap] = x,y
                if find(gap-1,vacant-{x,y}):
                    return True
        return False

    require(find(k,slots), "fixture pairing unavailable")
    require(sorted(y-x for x,y in rows.values())==list(range(1,k+1)), "pairing gap inventory")
    require(sorted(u for pair in rows.values() for u in pair)==sorted(slots), "pairing slot inventory")
    return rows


def offsets(k, pairs):
    cycles = {}
    perm = {0:0}
    for a,(p,q) in pairs.items():
        b,c = k+p,k+q
        cycle = -a,-c,-b,a,c,b
        moves = dict(zip(cycle,cycle[1:]+cycle[:1]))
        require(set(moves)==set(moves.values())=={v-u for u,v in moves.items()},
                "each six-cycle must preserve its signed differences")
        require(not (set(moves)&set(perm)), "offset cycles overlap")
        cycles[a] = moves
        perm.update(moves)
    s = 3*k
    expected = set(range(-s,s+1))
    if k%4 in (2,3):
        expected ^= {-s,s,-s-1,s+1}
    require(set(perm)==set(perm.values())=={v-u for u,v in perm.items()}==expected,
            "offset permutation")
    require(len({u%(2*s+1) for u in perm})==len(perm), "offset residues")
    return cycles


def decorate(base,k,pairs,cap=None,templates=None):
    old = score(base)
    s,t = 3*k,6*k+1
    near = k%4 in (2,3)
    if cap is None:
        cap = [(0,k+p,k+q) for p,q in pairs.values()]
    require(len(cap)==k, "cap order")
    cap_counts = score(cap,hooked=near)
    cycles = offsets(k,pairs)
    sources = {a:base for a in cycles} if templates is None else templates
    require(sources.keys()==cycles.keys(), "one template per six-cycle")
    rows = [tuple(t*a for a in row) for row in base]
    fan_load = Counter()
    for a,moves in cycles.items():
        template = sources[a]
        require(len(template)==len(base), "template order must match center")
        score(template)
        for p,x,y in root_order(template):
            require(p in old, f"template parent label {p} is absent from center")
            rows.extend((t*p,t*x+u,t*y+v) for u,v in moves.items())
            fan_load[p] += len(moves)
    overlap = vertex_set(rows)&set(cap_counts)
    require(overlap=={0}, f"cap overlap at {sorted(overlap-{0})}")
    rows.extend(cap)
    require(len(rows)==t*len(base)+k and (len(rows)%4 in (2,3))==near, "order and parity")
    counts = score(rows,hooked=near)
    require(not near or 3*len(rows) not in counts, "almost-graceful top hole")
    for a in old:
        extra_at_zero = cap_counts[0] if a==0 else 0
        require(counts[t*a]==old[a]+fan_load[a]+extra_at_zero, "old vertex fan")
    for a in set(cap_counts)-{0}:
        require(counts[a]==cap_counts[a], "cap vertex fan")
    centers = {t*a for a in old}
    require(all(degree==1 for a,degree in counts.items() if a not in centers and a not in cap_counts),
            "new fan vertices are private")
    report = dict(baseBlocks=len(base),capBlocks=k,order=len(rows),near=near,
                  cuts=sum(d>1 for d in counts.values()),
                  oldCuts=sum(d>1 for d in old.values()),maxDegree=2*max(counts.values()))
    if templates is not None:
        report["addedAtCenterLabels"] = dict(sorted(fan_load.items()))
    return rows,report


def rejects(expected, test):
    try:
        test()
    except ValueError as error:
        require(str(error)==expected, f"wrong negative-control diagnosis: {error}")
    else:
        raise ValueError("invalid composition accepted")


def main():
    one = [(0,1,3)]
    omit_one = [(0,2,3)]
    # First independent graceful snake found in each of two short exhaustive searches.
    four = [(0,1,12),(1,11,4),(11,2,6),(2,8,10)]
    five = [(0,1,15),(1,14,6),(14,2,4),(2,9,13),(9,3,12)]
    # Root is a middle cut vertex in this published example (Dyer et al. 2012, Fig. 2).
    interior = [(12,8,0),(0,9,11),(11,4,1),(1,6,7)]
    # The order-three cap is a snake rooted at an end and omits vertex label nine.
    almost = [(0,2,10),(2,1,7),(1,4,8)]
    leaves_high_label = [(0,2,7),(2,3,6)]
    pairs = {k:pairing(k) for k in range(1,13)}
    controls = [decorate(base,k,pairs[k])[1]
                for base in (one,four,five,interior) for k in pairs]
    special = []
    for base,cap in ((five,four),(four,almost),(five,almost),(omit_one,leaves_high_label)):
        k = len(cap)
        special.append(decorate(base,k,pairs[k],cap)[1])
    enlarged,_ = decorate(five,1,pairs[1],one)
    special.append(decorate(enlarged,3,pairs[3],almost)[1])
    rejects("cap overlap at [6]",lambda: decorate(one,2,pairs[2],leaves_high_label))

    # The center is a windmill; these two snake templates have different child sets.
    center = [(0,1,7),(0,2,12),(0,8,11),(0,5,9)]
    require(len({frozenset(vertex_set(x)) for x in (center,four,interior)})==3,
            "three distinct vertex-label sets")
    preferred = {1:four,2:interior}
    _, hooked_mix = decorate(center,2,pairs[2],templates=preferred)
    loads = {0:18,1:12,2:6,11:12}
    require(hooked_mix["addedAtCenterLabels"]==loads, "literal mixed hooked fan counts")
    _, ordinary_mix = decorate(center,4,pairs[4],templates={**preferred,3:four,4:interior})
    require(ordinary_mix["addedAtCenterLabels"]=={a:2*v for a,v in loads.items()},
            "literal mixed ordinary fan counts")
    extreme_cycle = next(a for a,moves in offsets(2,pairs[2]).items() if -7 in moves)
    separated = {a:omit_one if a==extreme_cycle else one for a in pairs[2]}
    _, compatible = decorate(one,2,pairs[2],leaves_high_label,templates=separated)
    require(compatible["addedAtCenterLabels"]=={0:12}, "literal mixed compatible fan count")
    swapped = {a:one if a==extreme_cycle else omit_one for a in pairs[2]}
    rejects("cap overlap at [6]",lambda: decorate(one,2,pairs[2],leaves_high_label,templates=swapped))
    plain_center = [(0,4+p,4+q) for p,q in pairs[4].values()]
    rejects("template parent label 1 is absent from center",
            lambda: decorate(plain_center,2,pairs[2],templates=preferred))
    summary = {"windmillCompositions":len(controls),
               "gracefulWindmillCompositions":sum(not c["near"] for c in controls),
               "hookedWindmillCompositions":sum(c["near"] for c in controls),
               "largestWindmillOrder":max(c["order"] for c in controls),
               "independentCaps":special,
               "independentTemplates":[hooked_mix,ordinary_mix,compatible],
               "expectedCapCollisions":2,"expectedMissingTemplateParents":1}
    return summary


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
