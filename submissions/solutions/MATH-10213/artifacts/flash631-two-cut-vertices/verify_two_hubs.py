"""Construct every two-hub split from a single ordinary or hooked Skolem pairing."""
from itertools import combinations


def require(ok, message):
    if not ok:
        raise ValueError(message)


def skolem_pairs(n):
    """Enumerate all pairings in difference-descending order, without symmetry quotients."""
    hook = n % 4 in (2, 3)
    slots = set(range(1, 2*n+1+hook))
    if hook:
        slots.remove(2*n)
    pairs = [None]*n
    def visit(j, available):
        if not j:
            yield tuple(pairs)
            return
        for a in sorted(available):
            if a+j in available:
                pairs[j-1] = (a, a+j)
                yield from visit(j-1, available-{a,a+j})
    yield from visit(n,slots)


def all_splits(pairs):
    n=len(pairs)
    require(all(b-a == j for j,(a,b) in enumerate(pairs,1)), "differences")
    hook=n%4 in (2,3)
    expected={*range(1,2*n),2*n+int(hook)}
    owner={s:j for j,pair in enumerate(pairs) for s in pair}
    require(len(owner)==2*n and set(owner)==expected, "positions")
    base=[(0,n+a,n+b) for a,b in pairs]
    yield 0,base
    if n<=2:
        return
    d=1 if n%2 else 2*int(hook)
    pstar=2*n-d
    hub=n+pstar
    fixed={j for s,j in owner.items() if s>=pstar}
    free=set(range(n))-fixed
    adj={j:set() for j in free}
    for p in range(1,n-d):
        q=n-d-p
        if p>=q:
            continue
        a,b=owner[p],owner[q]
        if a!=b:
            require(a in free and b in free,"fixed triangle conflicts")
            adj[a].add(b)
            adj[b].add(a)
    require(sum(map(len,adj.values())) < len(free),"sparsity")
    comp=[]
    unseen=set(free)
    while unseen:
        group=set()
        queue=[unseen.pop()]
        while queue:
            j=queue.pop()
            group.add(j)
            for k in adj[j]&unseen:
                unseen.remove(k)
                queue.append(k)
        comp.append(group)
    represent={0:set()}
    for group in sorted(comp,key=len):
        represent.update({k+len(group):taken|group for k,taken in list(represent.items())})
    require(set(represent)==set(range(len(free)+1)), "component subset sums")
    for b in range(1,(n-1)//2+1):
        moved=represent[b]
        bumps=[tuple(hub-v for v in triple) if j in moved else triple
               for j,triple in enumerate(base)]
        yield b,bumps


def inspect(n, b, triangles):
    labels=set()
    spectrum=[]
    incidence={}
    for t in triangles:
        require(len(set(t))==3,"degenerate face")
        labels.update(t)
        for x in t:
            incidence[x]=incidence.get(x,0)+1
        spectrum.extend(abs(x-y) for x,y in combinations(t,2))
    require(len(labels)==2*n+1 and min(labels)==0 and max(labels)<=3*n+(n%4 in (2,3)),
            "vertex count or labels")
    require(sorted(spectrum)==[*range(1,3*n),3*n+int(n%4 in (2,3))], "edge labels")
    if b==0:
        require(all(0 in t for t in triangles), "ordinary windmill")
    else:
        hubs={x for x,mult in incidence.items() if mult>1}
        require(sorted(incidence[x]-1 for x in hubs)==sorted((n-1-b,b)), "hub loads")
        require(sum(hubs.issubset(t) for t in triangles)==1, "missing bridge triangle")


if __name__=="__main__":
    control=[(0,14,15),(0,7,9),(14,4,1),(0,8,12),(0,6,11)]
    inspect(5,1,control)
    for wrong_load, last, reason in [
        (2, (0,6,11), "hub loads"),
        (1, (0,6,10), "edge labels"),
        (1, (0,6,9), "vertex count or labels"),
    ]:
        try:
            inspect(5,wrong_load,control[:-1]+[last])
        except ValueError as error:
            require(str(error)==reason,"unexpected control failure")
        else:
            raise ValueError("accepted damaged control")
    total=splits=0
    for n in range(1,10):
        count=0
        for pairs in skolem_pairs(n):
            count+=1
            for b,triangles in all_splits(pairs):
                inspect(n,b,triangles)
                splits+=1
        require(count>0,"order missing")
        total+=count
        print(f"order {n}: all {count} Skolem pairings")
    print(f"PASS {total} pairings, {splits} directly verified hub splits")
