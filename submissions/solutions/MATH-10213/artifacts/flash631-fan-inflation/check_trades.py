"""Replay the local switches on complete graceful and hooked labelings."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import runpy

lib = runpy.run_path(str(Path(__file__).with_name("check.py")))
require, root_order, score = (lib[name] for name in ("require","root_order","score"))

SMALL = {
    2: [(1,3,4),(2,5,7)],
    3: [(2,3,5),(1,7,8),(4,6,10)],
    4: [(1,5,6),(2,8,10),(3,9,12),(4,7,11)],
    5: [(1,5,6),(2,10,12),(3,11,14),(4,9,13),(7,8,15)],
    6: [(1,4,5),(2,12,14),(3,13,16),(6,9,15),(7,10,17),(8,11,19)],
    7: [(1,3,4),(2,14,16),(5,12,17),(6,13,19),(7,15,22),(8,10,18),(9,11,20)],
}


def langford_triples(k):
    """Find a tiny literal defect-four factor to accompany the reserved triple."""
    m = k-1
    slots = set(range(1,2*m+1))
    if k%4 in (2,3):
        slots ^= {2*m,2*m+1}

    def find(d, vacant):
        if d==3:
            return ()
        for a in sorted(vacant):
            b = a+d
            if b in vacant:
                tail = find(d-1,vacant-{a,b})
                if tail is not None:
                    return ((d,a,b),)+tail
        return None

    pairs = find(k+2,slots)
    require(pairs is not None, "literal Langford factor")
    require(sorted(b-a for _,a,b in pairs)==list(range(4,k+3)), "Langford gap inventory")
    require(sorted(p for _,a,b in pairs for p in (a,b))==sorted(slots), "Langford slot inventory")
    return [(1,2,3),*((d,k+2+a,k+2+b) for d,a,b in pairs)]


def factor(k):
    near = k%4 in (2,3)
    s,t = 3*k,6*k+1
    triples = SMALL[k] if k in SMALL else langford_triples(k)
    want = list(range(1,s+1))
    if near:
        want[-1] += 1
    require(sorted(x for row in triples for x in row)==want, "positive offset partition")
    P = {0:0}
    for a,b,c in triples:
        require(0<a<b<c and a+b==c, "sum triple")
        cycle = -a,-c,-b,a,c,b
        P.update(zip(cycle,cycle[1:]+cycle[:1]))
    require(set(P)==set(P.values())=={P[u]-u for u in P}, "permutation difference inventory")
    require(len({u%t for u in P})==t, "complete offset residues")
    a,b,c = triples[0]
    halves = (frozenset((-a,-b,c)),frozenset((-c,a,b)))
    for group in halves:
        require({-P[u] for u in group}==group, "first column of three-row switch")
        require({-u for u in group}=={P[u] for u in group}, "second column of three-row switch")
    hosts = {-u-P[u] for group in halves for u in group}
    require(hosts=={q for h in (b-a,c+a,c+b) for q in (-h,h)}, "host offset formula")
    require(len(hosts)==6 and 0 not in hosts and hosts<=set(P), "six available hosts")
    pairs = lib["pairing"](k)
    cap = [(0,k+p,k+q) for p,q in pairs.values()]
    score(cap,hooked=near)
    return P,halves,cap,triples[0]


def inflation(ordered,k,P,cap,states):
    t = 6*k+1
    rows = []
    used = {0}
    changes = Counter()
    for (z,x,y),moved in zip(ordered,states,strict=True):
        require(z!=0 or not moved, "a switched block must have a nonroot parent")
        local = []
        for u,v in P.items():
            h = -u-v if u in moved else 0
            local.append((t*z+h,t*x+u+h,t*y+v+h))
            if h:
                changes[t*z+h] += 1
                changes[t*z] -= 1
        require({a for _,a,_ in local}=={t*x+u for u in P}, "first child column changed")
        require({b for _,_,b in local}=={t*y+u for u in P}, "second child column changed")
        for p,a,b in local:
            require(p in used and a not in used and b not in used and a!=b,
                    "a row must meet the grown cactus in exactly its parent")
            used.update((a,b))
        rows.extend(local)
    for p,a,b in root_order(cap):
        require(p in used and a not in used and b not in used, "cap collided with a fan cell")
        used.update((a,b))
    rows.extend(cap)
    near = k%4 in (2,3)
    counts = score(rows,hooked=near)
    require(not near or 3*len(rows) not in counts, "hooked top vertex hole")
    return rows, counts, changes


def spine_signature(rows, counts, n, k):
    t = 6*k+1
    high = max(counts.values())
    roots = [a for a,r in counts.items() if r==high]
    require(roots==[0] and high in (t+k,2*t+k), "root recovered from incidence")
    eligible = {a:(t+1-r)//3 for a,r in counts.items() if r in (t+1,t-2,t-5)}
    spine = set(eligible)
    if high==2*t+k:
        spine.add(0)
    require(len(spine)==n-1, "old spine size recovered")
    adj = {a:set() for a in spine}
    for row in rows:
        for a,b in combinations(spine.intersection(row),2):
            adj[a].add(b)
            adj[b].add(a)
    ends = [a for a,nb in adj.items() if len(nb)==1]
    require(len(ends)==2 and all(len(nb) in (1,2) for nb in adj.values()), "recovered spine degrees")
    value = ends[0]
    visited = {value}
    signature = []
    while True:
        signature.append(eligible.get(value,-1))
        nxt = adj[value]-visited
        if not nxt:
            break
        value, = nxt
        visited.add(value)
    require(visited==spine, "recovered spine connected")
    seq = tuple(signature)
    return min(seq,seq[::-1])


def rejects(expected, run):
    try:
        run()
    except ValueError as error:
        require(str(error)==expected, f"negative control: {error}")
    else:
        raise ValueError("invalid switch accepted")


def main():
    end = [(0,1,12),(1,11,4),(11,2,6),(2,8,10)]
    interior = [(12,8,0),(0,9,11),(11,4,1),(1,6,7)]
    branch = [(12,11,5),(12,10,0),(12,4,1),(12,7,3)]
    runs = []
    for k in range(2,12):
        P,halves,cap,triple = factor(k)
        case_counts = {}
        signatures_by_base = {}
        for name,base in (("endSnake",end),("interiorSnake",interior),("branched",branch)):
            score(base)
            ordered = root_order(base)
            empty = tuple(frozenset() for _ in ordered)
            _, invariant, _ = inflation(ordered,k,P,cap,empty)
            options = [(*halves,halves[0]|halves[1],frozenset()) if z else (frozenset(),)
                       for z,_,_ in ordered]
            case_counts[name] = 0
            signatures = set()
            old_cut_count = sum(r>1 for r in invariant.values())
            for states in product(*options):
                rows, counts, changes = inflation(ordered,k,P,cap,states)
                require(len(rows)==(6*k+1)*len(ordered)+k, "final order")
                require(set(counts)==set(invariant), "switch changed literal vertex set")
                expected = invariant.copy()
                expected.update(changes)
                require(counts==expected, "literal fan transfer counts")
                hosts_created = sum(n>0 for n in changes.values())
                require(sum(n>1 for n in counts.values())==old_cut_count+hosts_created,
                        "new cut vertex counts")
                if name!="branched":
                    require(max(counts.values())<=13*k+2, "snake maximum degree")
                    signatures.add(spine_signature(rows,counts,len(ordered),k))
                case_counts[name] += 1
            if name!="branched":
                eligible = sum(z!=0 for z,_,_ in ordered)
                require(2*len(signatures)>=3**eligible, "unlabelled degree signature lower bound")
                signatures_by_base[name] = len(signatures)
        runs.append(dict(k=k,order=4*(6*k+1)+k,hooked=k%4 in (2,3),
                         switchedTriple=triple,states=case_counts,spineSignatures=signatures_by_base))

    P,halves,cap,_ = factor(2)
    ordered = root_order(end)
    empty = (frozenset(),)*len(ordered)
    rejects("a switched block must have a nonroot parent",
            lambda: inflation(ordered,2,P,cap,(halves[0],*empty[1:])))
    rejects("first child column changed",
            lambda: inflation(ordered,2,P,cap,(empty[0],frozenset({-1}),*empty[2:])))
    return dict(factors=runs,statesTested=sum(sum(row["states"].values()) for row in runs),
                expectedRootAndSingleRowFailures=2)


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
