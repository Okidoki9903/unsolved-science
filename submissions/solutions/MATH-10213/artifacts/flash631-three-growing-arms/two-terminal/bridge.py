"""Join two prescribed rooted triangular cacti by a long, pure triangular snake."""
from pathlib import Path
from runpy import run_path
from collections import Counter
from bisect import bisect_left


shared = run_path(str(Path(__file__).resolve().parents[1]/"terminal"/"check.py"))
pair = shared["pair"]


def legal_grafts(m, orig, width, gamma, rho, distances, low_blocked, upper_occupied):
    """Yield each legal distance and the corresponding two normalized marks."""
    upper = orig >= width
    u = orig-width if upper else orig
    plus = 2*u <= 9*m
    residue = (gamma if upper else rho-width-u if plus else u-gamma+width-rho)%3
    first = next(d for d in (2,4,6) if d%3 == residue)
    budget = (m-38)//24
    for d in range(first,6*budget+1,6):
        if d in distances:
            continue
        gap = gamma+2*d
        if upper:
            lo,hi = (u+gamma+d,u+gap) if plus else (u-d,u-gap)
        else:
            lo,hi = (u+gap,u+d) if plus else (u-gap,u-gamma-d)
        if lo not in low_blocked and hi not in upper_occupied:
            yield d,lo,hi


def choose_grafts(m, e, parents, roots, width, gamma, rho, reserve, forbidden, choose):
    """Forbid collisions in the physical low and upper intervals separately."""
    low_occupied = set(roots)
    low_blocked = {v+t for v in roots for t in (-1,0,1)} | set(forbidden)
    upper_occupied = set()
    actual = list(roots)
    distances = set()
    out = []
    protected = shared["reserve_route"](parents, len(roots)) if reserve else {}
    modes = Counter()
    for i,parent in enumerate(parents[:len(parents)-int(reserve)]):
        orig = actual[parent]
        upper = orig >= width
        options = legal_grafts(m,orig,width,gamma,rho,distances,low_blocked,upper_occupied)
        if choose is None:
            selected = next(options,None)
            if selected is None:
                raise ValueError("no allowed row",i)
            d,lo,hi = selected
        else:
            by_distance = {d:(lo,hi) for d,lo,hi in options}
            d = choose(i,tuple(by_distance))
            if d not in by_distance:
                raise ValueError("selected distance is not an allowed row",i,d)
            lo,hi = by_distance[d]
        if (width+hi-rho)%3 or not all(4*m+16 <= v <= 5*m-16 for v in (lo,hi)):
            raise ValueError("interval or residue")
        distances.add(d)
        low_occupied.add(lo)
        low_blocked.update((lo-1,lo,lo+1))
        upper_occupied.add(hi)
        left_id = len(roots)+2*i
        children = (width+hi,lo) if protected.get(i)==left_id+1 else (lo,width+hi)
        out.append((d,(orig,*children),(parent,left_id,left_id+1)))
        actual.extend(children)
        modes["upper" if upper else "low"] += 1
    if reserve:
        i = len(parents)-1
        parent = parents[i]
        u = actual[parent]
        if u >= width or u in forbidden:
            raise ValueError("protected unit placement failed")
        n = 4*m+e
        p,q = pair(m,e,n-1)
        left_id = len(roots)+2*i
        unit = -1 if u-1 not in low_occupied else 1
        if u+unit in low_occupied:
            raise ValueError("reserved low is blocked on both sides")
        out.append((None,(u,u+unit,u+n+q-int(unit<0)),(parent,left_id,left_id+1)))
        if len(roots)>2:
            modes["unit up" if unit>0 else "unit down"] += 1
    return distances,out,modes


def build(m, e, parents, choose=None, *, sites=(), vertex_sites=()):
    """End roots are 0 and 1. Interior roots follow in the specified site order."""
    k = len(parents)
    host_count = 2+len(sites)
    if (e not in (-1,0,1,2) or k < 1 or m < max(432,72*(k+2)+24*len(sites))
        or tuple(sites)!=tuple(sorted(set(sites)))
        or tuple(vertex_sites)!=tuple(sorted(set(vertex_sites)))
        or not set(vertex_sites)<=set(sites) or any(j%2 for j in vertex_sites)
        or vertex_sites and any(v-u<2 for u,v in zip(sites,sites[1:]))
        or any(not (m+3)//4<=j<=m//2 for j in sites)
        or any(not 0 <= p < host_count+2*i for i,p in enumerate(parents))):
        raise ValueError("input outside two-root family")
    n = 4*m+e
    b = int(e == -1 and m%3 == 1)
    beta = int(m%2 == 0)
    reserve = e != 2 and not b
    F = 2*m+int(e in (0,1))
    base = F+int(e == 2)
    if e == 2:
        ell,left0,W0,gamma,rho = 2*m,m+beta,6*m+5,2,8*m+6+beta
    elif e == -1:
        ell,left0,W0,gamma,rho = 2*m-3,m+1+b,6*m+1,3,8*m+1
    else:
        ell,left0,W0,gamma,rho = 2*m-3+e,m,6*m+2+2*e,3,8*m+3*e+2
    flipped = len(vertex_sites)%2
    U = left0+(ell+1-flipped)//2-1
    end_tip = U+gamma
    h1 = 2*((7 if sites else 5)*m//16)
    if flipped:
        h1 = 7*m//8
        h1 -= (h1-1)%2
    if e == -1:
        h1 = 3*m//4
        residue = next(j for j in range(6) if j%2==flipped and (j+b+1+flipped)%3==0)
        h1 -= (h1-residue)%6
    h2 = (15 if sites else 13)*m//16
    h2 -= (h2-1+flipped)%2
    special1,special2 = base+h1,base+h2
    p1,q1 = pair(m,e,special1)
    p2,q2 = pair(m,e,special2)
    inventory = shared["Inventory"](n,e)
    top = inventory.top
    exterior = 0 if e == -1 else top
    root1 = n+p1 if e == -1 else top-n-q1
    other1 = n+q1 if e == -1 else top-(q1-p1)
    root2,other2 = end_tip+q2-p2,end_tip+n+q2
    forbidden = set()
    if reserve:
        width_z = n+pair(m,e,n-1)[1]
        forbidden = {v-width_z+1 for v in (other1,other2)}
    if forbidden & {root1,root2} or abs(root1-root2)<2:
        raise ValueError("invalid initial roots")
    roots = [root1,root2]
    site_ids = {base+j:2+i for i,j in enumerate(sites)}
    if sites:
        unavailable = {v+h for v in roots for h in (-1,0,1)}
        if reserve:
            unavailable.update(v+h for v in forbidden for h in (-1,0))
        chi = b if e==-1 else beta+2 if e==2 else 2*e-1
        additions = [5*m+chi-3*j//2-(j%2)*(bisect_left(vertex_sites,j)%2) for j in sites]
        if any(u in unavailable for u in additions):
            raise ValueError("end-marker separation invariant failed")
        roots.extend(additions)
    distances,grafts,counts = choose_grafts(
        m,e,parents,roots,W0,gamma,rho,reserve,forbidden,choose)
    removed = {base+ell-d for d in distances}|{special1,special2}
    if e != 2:
        removed.add(n-1)
    left,right = 0,top
    left_id,right_id = host_count+2*k,host_count+2*k+1
    exterior_id = left_id if e == -1 else right_id
    fresh = host_count+2*k+2
    i = 0
    last = -1
    for index in range(n):
        if index in removed:
            continue
        p,q = pair(m,e,index)
        width,gap = n+q,q-p
        local_flip = bisect_left(vertex_sites,index-base)%2
        move_right = (bool(i%2) != (e == -1)) != bool(local_flip)
        if i:
            if b and i == F:
                pz,qz = pair(m,e,n-1)
                inventory.emit(pz,qz,(left,left+1,left+5*m),(left_id,fresh,fresh+1))
                left += 1
                left_id = fresh
                fresh += 2
            if move_right:
                right = left+width
                right_id = fresh
            else:
                left = right-width
                left_id = fresh
            fresh += 1
            if index-last not in (1,2):
                raise ValueError("adjacent omissions")
            if index in (special1+1,special2+1) and not move_right:
                raise ValueError("middle omitted row paid on the wrong side")
        lo,hi = left+gap,right-gap
        if index in site_ids:
            tip = lo
            if tip != roots[site_ids[index]]:
                raise ValueError("incorrect interior site formula")
        elif flipped and b and index-base==(2*m+1)//3:
            tip = lo
            if tip!=4*m:
                raise ValueError("O'Keefe unit repair")
        elif index == base+ell:
            tip = lo
            if tip != end_tip or left != U:
                raise ValueError("final private")
            end_id = fresh
        elif e == 2:
            if i in (0,F):
                tip = lo
            elif i == m-1:
                tip = left+1 if beta else right-1
            elif i<F:
                tip = lo if lo>U and lo not in (2*m+3,end_tip) else hi
            else:
                tip = hi
        elif e == -1:
            if i in (0,F-1,F):
                tip = lo
            elif i<F-1:
                tip = lo if lo>U and lo not in (3*m+b,end_tip) else hi
            else:
                tip = hi
        elif i in (F-1,F):
            tip = lo
        elif i<F-1:
            tip = lo if lo>U and lo not in (3*m-1,end_tip) else hi
        else:
            tip = hi
        tip_id = site_ids.get(index,fresh)
        inventory.emit(p,q,(left,right,tip),(left_id,right_id,tip_id))
        fresh += int(index not in site_ids)
        last = index
        i += 1
    inventory.emit(p1,q1,(exterior,root1,other1),(exterior_id,0,fresh))
    inventory.emit(p2,q2,(end_tip,root2,other2),(end_id,1,fresh+1))
    for d,labels,ids in grafts:
        p,q=pair(m,e,n-1 if d is None else base+ell-d)
        inventory.emit(p,q,labels,ids)
    inventory.finish()
    return dict(counts),n


if __name__=="__main__":
    totals = Counter()
    for parents in ((0,),(1,),(0,1),(0,1,3,4,5,6),(0,1,0,1,0,1,0,1),(0,1,3,5,7,9,11)):
        for e in (-1,0,1,2):
            for delta in (0,1,2):
                _,n=build(max(432,72*(len(parents)+2))+delta,e,parents)
                totals["graphs"] += 1
                totals["triangles"] += n
    print(dict(totals))
