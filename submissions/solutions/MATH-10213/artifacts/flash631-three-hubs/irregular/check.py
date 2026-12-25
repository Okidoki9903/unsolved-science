"""Small literal tests of the two-fan extension, without third-party packages."""
from collections import Counter
from itertools import combinations


def require(ok, text):
    if not ok:
        raise ValueError(text)


def pairing(first, last, slots):
    """Exact cover. Each row covers its difference and two outer positions."""
    columns = {}
    for j in range(first, last+1):
        for p in sorted(slots):
            if p+j in slots:
                row = (-j,p,p+j)
                for col in row:
                    columns.setdefault(col, set()).add(row)
    budget = 100000
    def visit(active, rows):
        nonlocal budget
        budget -= 1
        require(budget >= 0, "pairing search budget")
        if not active:
            return rows
        col = min(active,key=lambda c:(len(active[c]),c))
        for row in sorted(active[col]):
            excluded = set().union(*(active[c] for c in row))
            smaller = {c:rs-excluded for c,rs in active.items() if c not in row}
            answer = visit(smaller, rows+[row[1:]])
            if answer is not None:
                return answer
    answer = visit(columns,[])
    require(answer is not None and {v for p in answer for v in p} == slots,"bad positions")
    require(sorted(q-p for p,q in answer)==list(range(first,last+1)),"bad differences")
    return answer


def check(n, c):
    r = next(r for r in range(c+1,c+4) if r%4 in (0,1))
    h = r-c-1
    d = (0,1,2,1)[n%4]
    s,k,H = 2*n-d,n-d,3*n-d
    require(n>=4*r+4,"order")
    prefix = pairing(1,r,set(range(1,2*r+1)))
    slots = {*range(2*r+1,2*n),2*n+int(n%4>=2)}
    suffix = pairing(r+1,n,slots)
    prefix.sort(key=lambda qr:(2*r not in qr,qr))
    core = [tuple(n+2*r-x for x in (0,n+p,n+q)) if i<=c else (0,n+p,n+q)
            for i,(p,q) in enumerate(prefix)]
    core_labels = {v for t in core for v in t}
    U = {v-n for v in core_labels if v>n}
    L = 2*r-1
    owner = {q:i for i,pair in enumerate(suffix) for q in pair}
    free = {i for i,(p,q) in enumerate(suffix) if q<s-L}
    adj = {i:set() for i in free}
    for p in slots:
        q=k-p
        if q not in slots or p>=q or owner[p]==owner[q]:
            continue
        require(owner[p] in free and owner[q] in free,"fixed endpoint participates")
        adj[owner[p]].add(owner[q])
        adj[owner[q]].add(owner[p])
    marked = {owner[k-u] for u in U if k-u in owner}
    groups = []
    unseen = set(free)
    while unseen:
        todo=[unseen.pop()]
        group=set(todo)
        while todo:
            for j in adj[todo.pop()] & unseen:
                unseen.remove(j)
                group.add(j)
                todo.append(j)
        if group.isdisjoint(marked):
            groups.append(group)
    choose={0:set()}
    for group in groups:
        choose.update({j+len(group):taken|group for j,taken in choose.items()})
    bound=k//2-r-2*h
    require(max(choose)>=bound,"insufficient unmarked capacity")
    require(set(choose)==set(range(max(choose)+1)),"incomplete subset sums")
    for b in range(1,bound+1):
        triangles=core+[tuple(H-x for x in (0,n+p,n+q)) if i in choose[b] else (0,n+p,n+q)
                        for i,(p,q) in enumerate(suffix)]
        counts=Counter(x for t in triangles for x in t)
        a=n-c-b-2
        require({x:v for x,v in counts.items() if v>1}=={0:a+2,n+2*r:c+1,H:b+1},"cut degrees")
        require(sum(0 in t and n+2*r in t for t in triangles)==1,"first bridge")
        require(sum(0 in t and H in t for t in triangles)==1,"second bridge")
        require(all(not (H in t and n+2*r in t) for t in triangles),"bridge topology")
        require(len(counts)==2*n+1 and min(counts)==0 and max(counts)<=3*n+int(n%4>=2),"vertex labels")
        gaps=sorted(abs(v-w) for t in triangles for v,w in combinations(t,2))
        require(gaps==[*range(1,3*n),3*n+int(n%4>=2)],"literal edge spectrum")
    return bound,max(choose)


if __name__=="__main__":
    checks=0
    for c,n in [(c,n) for c in (1,2,3) for n in range(20,24)]+[(4,24)]:
        bound,actual=check(n,c)
        checks+=bound
        print(f"c={c}, n={n}: certified b through {bound}; example capacity {actual}")
    print(f"PASS {checks} lists of labelled triangles")
