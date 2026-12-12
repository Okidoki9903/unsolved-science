"""Power-of-two cycle and theta certificates over arbitrary abelian groups."""
from collections import defaultdict

BASE=sorted({tuple(sorted(edge)) for i in range(5) for edge in
             ((i,(i+1)%5),(i,5+i),(5+i,5+(i+2)%5))})
TREE={(i,i+1) for i in range(4)}|{(i,5+i) for i in range(5)}
CHORDS=sorted(set(BASE)-TREE)


def constraints(edges):
    n=1+max(max(e) for e in edges)
    adj=[[] for _ in range(n)]
    for i,(a,b) in enumerate(edges):
        # Encode complete signed edge-incidence vectors using wide digit spacing.
        v=1<<(12*i)
        adj[a].append((b,v))
        adj[b].append((a,-v))
    cycles=set()
    clauses=set()
    for s in range(n):
        paths=defaultdict(list)
        def visit(t,mask,flow,length,minimum):
            if t>s and length<=13:
                paths[t,length].append((mask^(1<<t)^(1<<s),flow))
            for u,d in adj[t]:
                if u==s and length+1 in (4,8,16) and s==minimum:
                    cycles.add(abs(flow+d))
                if not (mask>>u)&1 and length<15:
                    visit(u,mask|1<<u,flow+d,length+1,min(minimum,u))
        visit(s,1<<s,0,0,s)
        for t in range(s+1,n):
            for L in (8,16):
                for i in range(1,L//3+1):
                    for j in range(i,(L-i)//2+1):
                        k=L-i-j
                        for am,a in paths[t,i]:
                            for bm,b in paths[t,j]:
                                if am&bm or (i==j and a>=b):continue
                                for cm,c in paths[t,k]:
                                    if (am|bm)&cm or (j==k and b>=c):continue
                                    clauses.add(tuple(sorted((abs(a-b),abs(a-c),abs(b-c)))))
    return sorted(cycles),sorted(clauses)
