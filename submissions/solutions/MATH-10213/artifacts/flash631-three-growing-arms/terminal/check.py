"""Stream exact terminal snake extensions of arbitrary rooted triangular cacti."""
from array import array
from collections import Counter
from itertools import combinations
import json


def pair(m,e,i):
    """Read one slot pair from the selected bank."""
    if e==2:
        if i==0:
            return 6*m+2,8*m+5
        if i<m-1:
            return 4*m+3+i,8*m+4-i
        if i==m-1:
            return 7*m+4,7*m+5
        if i<2*m:
            return 4*m+2+i,8*m+3-i
        if i==2*m:
            return 2*m+2,6*m+3
        h = i-2*m-1
        return h+1,4*m+3-h
    if e==-1:
        if i==0:
            return 4*m,8*m-1
        if i<2*m-1:
            return 4*m+i,8*m-2-i
        if i==2*m-1:
            return 2*m+1,6*m-1
        if i==2*m:
            return 2*m,4*m-1
        if i==4*m-2:
            return m,m+1
        h = i-2*m
        return h+2*(h>=m),4*m-1-h
    if i<2*m:
        return 4*m+2*e+i,8*m+2*e-i
    if i==2*m:
        return 2*m+1,6*m+2*e
    if i==2*m+1:
        return 2*m+2*e,4*m-1+2*e
    if i==4*m+e-1:
        return m+e,m+1+e
    h = i-2*m-1
    return h+2*(h>=m+e),4*m-1+2*e-h


class Inventory:
    """Check a bijection between abstract vertices and used physical marks."""
    def __init__(self,n,e):
        self.n = n
        self.hook = int(e in (-1,2))
        self.top = 3*n+self.hook
        self.reflect = e==-1
        self.abstract = array("i",[-1])*(self.top+1)
        self.marks = array("i",[-1])*(2*n+1)
        self.edges = bytearray(self.top+1)
        self.slots = bytearray(2*n+self.hook+1)
        self.gaps = bytearray(n+1)
        self.row_count = self.unique = 0

    def emit(self,p,q,triangle,identities):
        if self.reflect:
            triangle = tuple(self.top-v for v in triangle)
        if len(set(triangle))!=3 or any(v<0 or v>self.top or self.hook and v==3*self.n for v in triangle):
            raise ValueError("wrong vertex spectrum",triangle)
        a,b,c = sorted(triangle)
        lengths = sorted((b-a,c-b,c-a))
        expected = [q-p,self.n+p,self.n+q]
        if lengths!=expected or any(self.edges[x] for x in lengths):
            raise ValueError("wrong edge differences",triangle,(p,q))
        if (not 0<p<q<len(self.slots) or q-p>self.n or
            self.slots[p] or self.slots[q] or self.gaps[q-p] or self.hook and 2*self.n in (p,q)):
            raise ValueError("wrong slot or gap inventory",p,q)
        if self.hook and 3*self.n in lengths:
            raise ValueError("edge hook")
        self.slots[p] = self.slots[q] = self.gaps[q-p] = 1
        for x in lengths:
            self.edges[x] = 1
        for physical,logical in zip(triangle,identities,strict=True):
            if not 0<=logical<len(self.marks):
                raise ValueError("abstract vertex outside intended graph",logical)
            old = self.marks[logical]
            previous = self.abstract[physical]
            if old==-1 and previous==-1:
                self.marks[logical] = physical
                self.abstract[physical] = logical
                self.unique += 1
            elif old!=physical or previous!=logical:
                raise ValueError("wrong abstract vertex incidence",physical,logical)
        self.row_count += 1

    def finish(self):
        if (self.row_count,self.unique)!=(self.n,2*self.n+1):
            raise ValueError("incomplete graph",self.row_count,self.unique)


def reserve_route(parents,host_count):
    """Assign low children along the unique path to the last block's parent."""
    low_child = {}
    vertex = parents[-1]
    while vertex>=host_count:
        row = (vertex-host_count)//2
        low_child[row] = vertex
        vertex = parents[row]
    return low_child


def mark_decorations(m,e,parents,roots,W0,gamma,rho,reserve,forbidden):
    n = 4*m+e
    H = 192*(len(parents)+2)
    host_count = len(roots)
    actual = list(roots)
    normalized = set(roots)
    blocked = {v+s for v in roots for s in (-1,0,1)} | set(forbidden)
    distances = set()
    chosen = []
    counts = Counter()
    low_child = reserve_route(parents,host_count) if reserve else {}
    regular = parents[:-1] if reserve else parents
    for i,parent in enumerate(regular):
        mark = actual[parent]
        high = mark>=W0
        u = mark-W0 if high else mark
        plus = 2*u<=9*m
        residue = (gamma if high else rho-W0-u if plus else u-gamma+W0-rho)%3
        start = next(d for d in (2,4,6) if d%3==residue)
        for d in range(start,H+1,6):
            if d in distances:
                continue
            gap = gamma+2*d
            if high:
                low,upper = (u+gamma+d,u+gap) if plus else (u-d,u-gap)
            else:
                low,upper = (u+gap,u+d) if plus else (u-gap,u-gamma-d)
            if low not in blocked and upper not in blocked and abs(low-upper)>1:
                break
        else:
            raise ValueError("proved candidate budget exhausted",m,e,i)
        if (W0+upper-rho)%3 or any(not 17*m-4<=4*v<=19*m+16 for v in (low,upper)):
            raise ValueError("normalization invariant",i,low,upper)
        distances.add(d)
        normalized.update((low,upper))
        blocked.update(v+s for v in (low,upper) for s in (-1,0,1))
        first = host_count+2*i
        children = (W0+upper,low) if low_child.get(i)==first+1 else (low,W0+upper)
        actual.extend(children)
        chosen.append((d,(mark,*children),(parent,first,first+1)))
        counts[f"{'high' if high else 'low'} {'positive' if plus else 'negative'}"] += 1
        counts["protected swaps"] += low_child.get(i)==first+1
    if reserve:
        i = len(parents)-1
        parent = parents[i]
        u = actual[parent]
        if u>=W0 or u-1 in normalized:
            raise ValueError("reserved leaf did not have a fresh low joint",u)
        p,q = pair(m,e,n-1)
        chosen.append((None,(u,u-1,u+n+q-1),(parent,host_count+2*i,host_count+2*i+1)))
        counts["reserved leaves"] += 1
    return distances,chosen,counts



def build(m,e,parents):
    """Parent 0 is the rooted cactus's vertex that meets the end of the snake."""
    K = len(parents)
    if (e not in (-1,0,1,2) or K<1 or m<4096*(K+2)
        or any(not 0<=v<1+2*i for i,v in enumerate(parents))):
        raise ValueError("outside the proved input ranges",m,e,parents)
    n = 4*m+e
    b = int(e==-1 and m%3==1)
    beta = int(m%2==0)
    reserve = e!=2 and not b
    F = 2*m+int(e in (0,1))
    base = F+int(e==2)
    if e==2:
        ell,left0,W0,gamma,rho = 2*m,m+beta,6*m+5,2,8*m+6+beta
    elif e==-1:
        ell,left0,W0,gamma,rho = 2*m-3,m+1+b,6*m+1,3,8*m+1
    else:
        ell,left0,W0,gamma,rho = 2*m-3+e,m,6*m+2+2*e,3,8*m+3*e+2
    U = left0+ell//2
    h = 2*(5*m//16)
    if e==-1:
        h = 3*m//4
        h -= (h-2*b)%6
    special = base+h
    special_p,special_q = pair(m,e,special)
    width,gap = n+special_q,special_q-special_p
    check = Inventory(n,e)
    exterior = 0 if e==-1 else check.top
    root = width-gap if e==-1 else exterior-width
    other = width if e==-1 else exterior-gap
    forbidden = ()
    if reserve:
        zwidth = n+pair(m,e,n-1)[1]
        forbidden = (other-zwidth+1,)
        if root in forbidden:
            raise ValueError("reserved Z would collide at the initial root")
    distances,decorations,counts = mark_decorations(m,e,parents,[root],W0,gamma,rho,reserve,forbidden)
    removed = {base+ell-d for d in distances}|{special}
    if e!=2:
        removed.add(n-1)
    if not h<m<ell-max(distances,default=0):
        raise ValueError("premature omission")
    L,R = 0,check.top
    left_id,right_id = 2*K+1,2*K+2
    exterior_id = left_id if e==-1 else right_id
    next_id = 2*K+3
    i = skipped_left = skipped_right = 0
    last_index = -1
    for index in range(n):
        if index in removed:
            continue
        p,q = pair(m,e,index)
        width,gap = n+q,q-p
        move_right = bool(i%2)!=(e==-1)
        if i:
            if b and i==F:
                pz,qz = pair(m,e,n-1)
                check.emit(pz,qz,(L,L+1,L+5*m),(left_id,next_id,next_id+1))
                L += 1
                left_id = next_id
                next_id += 2
            if move_right:
                R = L+width
                right_id = next_id
            else:
                L = R-width
                left_id = next_id
            next_id += 1
            if index!=last_index+1:
                if index!=last_index+2 or index==special+1 and not move_right:
                    raise ValueError("unexpected omission size or side")
                skipped_right += move_right
                skipped_left += not move_right
        elif R-L!=width:
            raise ValueError("wrong opening width")
        lo,hi = L+gap,R-gap
        if e==2:
            if i in (0,F):
                tip = lo
            elif i==m-1:
                tip = L+1 if beta else R-1
            elif i<F:
                tip = lo if lo>U and lo!=2*m+3 else hi
            else:
                tip = hi
        elif e==-1:
            if i in (0,F-1,F):
                tip = lo
            elif i<F-1:
                tip = lo if lo>U and lo!=3*m+b else hi
            else:
                tip = hi
        elif i in (F-1,F):
            tip = lo
        elif i<F-1:
            tip = lo if lo>U and lo!=3*m-1 else hi
        else:
            tip = hi
        check.emit(p,q,(L,R,tip),(left_id,right_id,next_id))
        next_id += 1
        i += 1
        last_index = index
    if (L!=U or check.row_count!=n-K-1 or next_id!=2*n
        or skipped_left!=(len(distances)+int(ell%2==0))//2
        or skipped_left+skipped_right!=len(distances)+1):
        raise ValueError("wrong retained rail or size",L,U,skipped_left,skipped_right)
    check.emit(special_p,special_q,(exterior,root,other),(exterior_id,0,next_id))
    for d,tri,ids in decorations:
        index = n-1 if d is None else base+ell-d
        check.emit(*pair(m,e,index),tri,ids)
    check.finish()
    return counts|Counter({"triangles":n,"snake":n-K,"left skips":skipped_left,
                           "right skips":skipped_right,"unit splice":b,
                           "bridge row":h,"root":root,"bridge private":other})


def cases():
    controls = [(e,shift,(0,)) for e in (-1,0,1,2) for shift in (0,1,2,5)]
    chain = (0,*(2*i for i in range(1,10)))
    branching = (0,1,2,3,4,5,6)
    controls += [(-1,0,chain),(0,1,chain),(1,0,(0,)*13),(2,1,(0,)*11),
                 (-1,1,branching),(2,0,branching)]
    outcomes = []
    modes = Counter()
    checked_triangles = 0
    for e,shift,parents in controls:
        m = 4096*(len(parents)+2)+shift
        row = build(m,e,parents)
        outcomes.append({"e":e,"m":m,"K":len(parents),"result":dict(row)})
        checked_triangles += row["triangles"]
        modes.update({k:v for k,v in row.items() if k in
                      ("reserved leaves","protected swaps","unit splice","low negative",
                       "high negative","low positive","high positive")})
    if not all(modes[k] for k in ("reserved leaves","unit splice","protected swaps","high negative")):
        raise ValueError("missing expected terminal mode",modes)
    bad_inputs = ((12287,0,(0,)),(12288,3,(0,)),(16384,2,(0,3)),(12288,1,()))
    for case in bad_inputs:
        try:
            build(*case)
        except ValueError as error:
            if error.args[0]!="outside the proved input ranges":
                raise
        else:
            raise ValueError("invalid input passed",case)
    print(json.dumps({"graphs":len(controls),"triangles":checked_triangles,
                      "negative controls":len(bad_inputs),"modes":dict(modes),"cases":outcomes}))


if __name__=="__main__":
    cases()
