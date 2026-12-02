"""Independently verify the symbolic tiles and literal inflated cacti."""

from collections import defaultdict
from itertools import combinations
from pathlib import Path
import json


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def cactus(rows, root):
    by_vertex=defaultdict(list)
    for i,row in enumerate(rows):
        require(len(set(row))==3,"triangle has distinct vertices")
        for v in row:
            by_vertex[v].append(i)
    require(len(by_vertex)==2*len(rows)+1 and root in by_vertex,"vertex inventory")
    seen={root}
    blocks=set()
    queue=[root]
    for v in queue:
        for i in by_vertex[v]:
            if i not in blocks:
                blocks.add(i)
                for a in rows[i]:
                    if a not in seen:
                        queue.append(a)
                        seen.add(a)
    require(len(blocks)==len(rows),"connected incidence graph")
    return by_vertex


def symbolic(record):
    s,h=record["s"],record["h"]
    t=2*s+1
    hook=record["hookOutput"]
    cap=list(range(-s,3*h+1))
    if hook:
        cap[-1]+=1
    formal={(0,i):(0,0,i) for i in range(s+1)}
    formal.update({(1,i):(1,0,i) for i in range(-s,s+1)})
    formal.update({(2,i):(0,1,i) for i in cap})
    rows=[tuple(tuple(v) for v in row) for row in record["triangles"]]
    used=cactus(rows,(0,0))
    require(len(rows)==t+h and (1,0) in used and (2,0) in used,"anchor and block count")
    got=[]
    for row in rows:
        for a,b in combinations(sorted(row),2):
            got.append(tuple(y-x for x,y in zip(formal[a],formal[b],strict=True)))
    target=[(0,0,i) for i in range(1,s+1)]
    target+=[(1,0,i) for i in range(-s,s+1)]
    target+=[(-1,1,i) for i in range(-s,s+1)]
    target+=[(0,1,i) for i in cap]
    require(sorted(got)==sorted(target),"exact affine edge differences")
    mode=record["mode"]
    fixed={(0,0),(1,0),(2,0)}
    if mode!="free":
        require(tuple(sorted(fixed)) in rows,"central triangle selected")
        for row in rows:
            anchors=set(row)&fixed
            require(len(anchors) in (1,3),"petals have one anchor")
            if anchors!=fixed and mode.startswith("star"):
                require(anchors=={("ABC".index(mode[-1]),0)},"single-center star")
    return rows


def complete(s):
    offsets=set(range(-s,s+1))

    def extend(keys,images,diffs):
        if not keys:
            return {0:0}
        b=min(keys,key=lambda x:(sum(c-x in diffs for c in images),x))
        for c in sorted(images):
            if c-b in diffs:
                chosen=extend(keys-{b},images-{c},diffs-{c-b})
                if chosen is not None:
                    return {**chosen,b:c}
        return None

    P=extend(offsets-{0},offsets-{0},offsets-{0})
    if P is not None:
        require(set(P)==set(P.values())=={P[x]-x for x in P}==offsets,"complete fixed-center permutation")
    return P


BASES=[[(0,1,3)],[(0,2,3)],
       [(0,1,12),(1,11,4),(11,2,6),(2,8,10)],
       [(0,8,12),(0,9,11),(11,4,1),(1,6,7)],
       [(0,1,15),(1,14,6),(14,2,4),(2,9,13),(9,3,12)]]


def rooted(rows):
    by_vertex=cactus(rows,0)
    used=set()
    queue=[0]
    result=[]
    for p in queue:
        for i in by_vertex[p]:
            if i not in used:
                used.add(i)
                a,b=(v for v in rows[i] if v!=p)
                result.append((p,a,b))
                queue.extend((a,b))
    return result


def compose(base, record, P):
    n=len(base)
    s,h=record["s"],record["h"]
    t=2*s+1
    H=3*t*n
    hook=record["hookOutput"]
    need=list(range(1,3*n+1))
    require(sorted(abs(a-b) for row in base for a,b in combinations(row,2))==need,"graceful base")
    oriented=rooted(base)
    p,a,b=next(row for row in oriented if 0 in row and 3*n in row)
    d=next(x for x in (p,a,b) if x not in (0,3*n))
    D=t*d
    old=(p,a,b)
    rows=[]
    for z,x,y in (row for row in oriented if row!=old):
        rows.extend((t*z,t*x+i,t*y+j) for i,j in P.items())
    outside = {label for row in rows for label in row}
    tile = [tuple((0, D, H)[cell] + offset for cell, offset in row)
            for row in symbolic(record)]
    inside = {label for row in tile for label in row}
    require(outside & inside <= {0, D, H}, "join uses only the three anchors")
    rows.extend(tile)
    n_final=t*n+h
    require(len(rows)==n_final and (n_final%4 in (2,3))==hook,"order and parity")
    used=cactus(rows,0)
    for label, blocks in cactus(base, 0).items():
        if len(blocks) > 1:
            require(len(used[t * label]) > 1, "old cut vertex survives")
    actual_blocks = {frozenset(row) for row in rows}
    for triangle in oriented:
        if triangle != old or record["mode"] != "free":
            require(frozenset(t * label for label in triangle) in actual_blocks,
                    "scaled central triangle survives")
    require(min(used)==0 and max(used)==3*n_final+int(hook),"literal range")
    require(not hook or 3*n_final not in used,"hook vertex hole")
    wanted=list(range(1,3*n_final))+[3*n_final+int(hook)]
    require(sorted(abs(a-b) for row in rows for a,b in combinations(row,2))==wanted,"literal full spectrum")


def independently_exclude_s2h0():
    # This search uses literal lengths, rather than the affine token encoding or a SAT solver.
    points=[0,1,2]+list(range(98,103))+[998,999,1000]
    needed={1,2}|set(range(98,103))|set(range(898,903))|{998,999,1000}
    rows=defaultdict(list)
    for tri in combinations(points,3):
        edges={b-a for a,b in combinations(tri,2)}
        if len(edges)==3 and edges<=needed:
            for edge in edges:
                rows[edge].append((tri,edges))
    states=leaves=0

    def visit(left,chosen):
        nonlocal states,leaves
        states+=1
        if not left:
            leaves+=1
            if len({a for row in chosen for a in row})==len(points):
                try:
                    cactus(chosen,0)
                except ValueError:
                    return
                raise ValueError("unexpected s=2,h=0 tile")
            return
        d=min(left,key=lambda x:(sum(es<=left for _,es in rows[x]),x))
        for tri,edges in rows[d]:
            if edges<=left:
                visit(left-edges,chosen+[tri])

    visit(needed,[])
    return dict(states=states,exactCovers=leaves,connectedTiles=0)


def shifted_impossible(s,h):
    t=2*s+1
    # At most s small gaps are available, forcing at least s+h+1 ABC rows.
    for x in range(s+h+1,t+1):
        # In the shifted model sum(AC offsets over ABC) >= x*x.
        twice_upper=x*(6*h-x+1)+2
        require(2*x*x>twice_upper,"near-input offset-sum exclusion")


def short_pairing(order,defect,hook=False):
    cells=set(range(1,2*order+1))
    if hook:
        cells ^= {2*order,2*order+1}

    def fill(gap,free):
        if gap<defect:
            return ()
        for a in sorted(free):
            b=a+gap
            if b in free:
                tail=fill(gap-1,free-{a,b})
                if tail is not None:
                    return ((a,b),)+tail
        return None

    rows=fill(defect+order-1,cells)
    require(rows is not None,"short Skolem or Langford pairing")
    return rows


def analytic_star(s,h):
    u=(s-h)//2
    v=h-u
    hook=h%4 in (2,3)
    rows=[((0,0),(1,b),(2,2*b+s if b<=0 else 2*b-s-1)) for b in range(-s,s+1)]
    rows += [((0,0),(0,u+a),(0,u+b)) for a,b in short_pairing(u,1)]
    rows += [((0,0),(2,s+a),(2,s+b)) for a,b in short_pairing(v,3*u+1,hook)]
    witness=dict(s=s,h=h,hookOutput=hook,mode="free",triangles=rows)
    require(all((0,0) in row for row in symbolic(witness)),"analytic star at zero")


def main():
    data=json.loads(Path(__file__).with_name("extreme_tiles.json").read_text(encoding="utf-8"))
    perms={}
    for size,images in data["fixedCenterMaps"].items():
        s=int(size)
        offsets=set(range(-s,s+1))
        P=dict(zip(range(-s,s+1),images,strict=True))
        require(P[0]==0 and set(P.values())=={P[x]-x for x in P}==offsets,"fixed-center map")
        perms[s]=P
    require(set(perms)=={3,4,5,6} and complete(1) is None and complete(2) is None,
            "fixed-center scope")
    tested_pairs=set()
    composed=0
    for row in data["tiles"]:
        symbolic(row)
        s,h=row["s"],row["h"]
        require(row["hookOutput"]==(h%4 in (2,3)),"output spectrum type")
        require((s,h) not in tested_pairs,"unique pair certificate")
        tested_pairs.add((s,h))
        if s in perms:
            for base in BASES:
                candidates=[base,[tuple(3*len(base)-z for z in tri) for tri in base]]
                for example in candidates:
                    compose(example,row,perms[s])
                    composed+=1
    expected={(s,h) for s in range(1,7) for h in range(s%2,s+1,2)}-{(2,0)}
    require(tested_pairs==expected,"tile parameter inventory")
    shifted_controls=0
    for s in range(1,65):
        for h in range(s%2,s+1,2):
            shifted_impossible(s,h)
            shifted_controls+=1
    stars=[(s,s) for s in range(1,7)]+[(10,8)]
    for s,h in stars:
        analytic_star(s,h)
    return dict(symbolicPositiveTiles=len(tested_pairs),fixedCenterHalfWidths=sorted(perms),
                fullCompositions=composed,s2h0Independent=independently_exclude_s2h0(),
                analyticStarControls=len(stars),shiftedInequalityControls=shifted_controls)


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
