"""Join two prescribed rooted triangular cacti by a long, pure triangular snake."""
from pathlib import Path
from runpy import run_path
from collections import Counter
from bisect import bisect_right


shared = run_path(str(Path(__file__).resolve().parents[1]/"terminal"/"check.py"))
pair = shared["pair"]


def legal_grafts(m, orig, width, gamma, rho, distances, low_blocked, upper_occupied, excess=0):
    """Yield each legal distance and the corresponding two normalized marks."""
    upper = orig >= width
    u = orig-width if upper else orig
    plus = 2*u <= 9*m
    residue = (gamma if upper else rho-width-u if plus else u-gamma+width-rho)%3
    first = next(d for d in (2,4,6) if d%3 == residue)
    budget = (m-38-8*excess)//24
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


def choose_grafts(m, e, parents, roots, width, gamma, rho, reserve, forbidden, choose,
                  excess=0, reserve_markers=()):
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
        options = legal_grafts(m,orig,width,gamma,rho,distances,low_blocked,upper_occupied,excess)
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
        pad = 16+4*excess
        if (width+hi-rho)%3 or not all(4*m+pad <= v <= 5*m-pad for v in (lo,hi)):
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
        unit_width = n+q
        unit = next((step for step in (-1,1) if u+step not in low_occupied
                     and u+unit_width-int(step<0) not in reserve_markers),None)
        if unit is None:
            raise ValueError("reserved low is blocked on both sides")
        out.append((None,(u,u+unit,u+unit_width-int(unit<0)),(parent,left_id,left_id+1)))
        if len(roots)>2:
            modes["unit up" if unit>0 else "unit down"] += 1
    return distances,out,modes


def reserve_leaf(parents, roots):
    """Move a suitable leaf last, keeping the other blocks in their given order."""
    host_count = len(roots)
    used = set(parents)
    leaves = [i for i in range(len(parents))
              if host_count+2*i not in used and host_count+2*i+1 not in used]
    chosen = min(leaves,key=lambda i: (parents[i]<host_count,
                                      roots[parents[i]] if parents[i]<host_count else 0,i))
    order = [i for i in range(len(parents)) if i!=chosen]+[chosen]
    old_ids = list(range(host_count))+[v for i in order
                                      for v in (host_count+2*i,host_count+2*i+1)]
    new_ids = {old:new for new,old in enumerate(old_ids)}
    return tuple(new_ids[parents[i]] for i in order),order,old_ids


def build(m, e, parents, choose=None, *, sites=(), vertex_sites=(), groups=()):
    """End roots are 0 and 1. Interior attachment roots follow in site order."""
    sites,vertex_sites,groups = tuple(sites),tuple(vertex_sites),tuple(groups)
    k = len(parents)
    host_count = 2+len(sites)
    lower,upper = (m+3)//4,m//2
    high_degree = bool(groups)
    base_threshold = 72*(k+2)+24*len(sites)
    if (e not in (-1,0,1,2) or k < 1 or sites!=tuple(sorted(set(sites)))
        or any(not lower<=j<=upper for j in sites)
        or any(not 0 <= p < host_count+2*i for i,p in enumerate(parents))):
        raise ValueError("input outside two-root family")
    if high_degree:
        if vertex_sites or not set(range(2,host_count))<=set(parents):
            raise ValueError("input outside high-degree junction family")
        q = 0
        last = lower-2
        for a,r in groups:
            if r<1 or not lower<=a<=a+r-1<=upper or a<last+2:
                raise ValueError("invalid or insufficiently separated junction group")
            q += r
            last = a+r
        if m<1024*(q+1)+base_threshold:
            raise ValueError("input outside high-degree junction family")
        pendant_sites = {j for a,r in groups for j in range(a,a+r)}
        halo = {j for a,r in groups for j in (a-1,a+r)}
        if halo.intersection(sites) or halo.intersection(pendant_sites):
            raise ValueError("attachment site touches a junction group")
    else:
        if (m<max(432,base_threshold)
            or vertex_sites!=tuple(sorted(set(vertex_sites)))
            or not set(vertex_sites)<=set(sites) or any(j%2 for j in vertex_sites)
            or vertex_sites and any(v-u<2 for u,v in zip(sites,sites[1:]))):
            raise ValueError("input outside two-root family")
        groups = tuple((j,1) for j in vertex_sites)
    extra_moves = {}
    left_counts = [0]
    for a,r in groups:
        move_right = (a-len(extra_moves))%2==0
        for j in range(a+1,a+r+1):
            extra_moves[j] = move_right
            left_counts.append(left_counts[-1]+int(not move_right))
    extra_positions = tuple(extra_moves)
    q = len(extra_moves)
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
    flipped = q%2
    surplus = left_counts[-1]-q//2
    if e==2 and surplus>0:
        raise ValueError("junction rail surplus has the wrong sign")
    U = left0+(ell+1-flipped)//2-1+surplus
    end_tip = U+gamma
    h1 = 2*((7 if sites or high_degree else 5)*m//16)
    if flipped:
        h1 = 7*m//8
        h1 -= (h1-1)%2
    if e == -1:
        h1 = 3*m//4
        residue = next(j for j in range(6) if j%2==flipped and (j+b+1+flipped+surplus)%3==0)
        h1 -= (h1-residue)%6
    h2 = (15 if sites or high_degree else 13)*m//16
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
        additions = []
        for j in sites:
            t = bisect_right(extra_positions,j)
            additions.append(5*m+chi+(j-t+1)//2+left_counts[t]-2*j)
        if any(u in unavailable for u in additions):
            raise ValueError("end-marker separation invariant failed")
        roots.extend(additions)
    graft_parents = parents
    reserve_markers = ()
    if reserve and high_degree:
        graft_parents,order,old_ids = reserve_leaf(parents,roots)
        forbidden |= {v-1 for v in forbidden}
        reserve_markers = (other1,other2)
    distances,grafts,counts = choose_grafts(
        m,e,graft_parents,roots,W0,gamma,rho,reserve,forbidden,choose,
        q if high_degree else 0,reserve_markers)
    if reserve and high_degree:
        grafts = [graft for _,graft in sorted(
            (i,(d,labels,tuple(old_ids[v] for v in ids)))
            for i,(d,labels,ids) in zip(order,grafts,strict=True))]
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
        local = index-base
        local_flip = bisect_right(extra_positions,local)%2
        move_right = extra_moves.get(local,(bool(i%2) != (e == -1)) != bool(local_flip))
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
        elif b and m//2<local<h1 and hi==6*m+1:
            tip = lo
            # The repair lies in the residue 4m modulo three, skipped by early lows.
            if not 4*m+2*surplus<=tip<=4*m+2*surplus+2:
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
