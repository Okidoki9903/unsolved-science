import itertools, sys
def gt(n, adj, verts):
    # total domination number of induced subgraph on verts (list); returns (size, set) or None if isolated vertex
    vs=list(verts); S=set(vs)
    N={v: (adj[v]&S) for v in vs}
    if any(len(N[v])==0 for v in vs): return None
    for r in range(1,len(vs)+1):
        for D in itertools.combinations(vs,r):
            Ds=set(D)
            if all(N[v]&Ds for v in vs): return r,D
def check(name,edges,k):
    n=max(max(e) for e in edges)+1
    adj=[set() for _ in range(n)]
    for a,b in edges:
        assert a!=b and b not in adj[a], (a,b)
        adj[a].add(b); adj[b].add(a)
    deg=[len(a) for a in adj]
    D=max(deg); d=min(deg)
    # connectivity
    seen={0}; st=[0]
    while st:
        x=st.pop()
        for y in adj[x]:
            if y not in seen: seen.add(y); st.append(y)
    g=gt(n,adj,range(n))
    leaves=[v for v in range(n) if deg[v]==1]
    exempt=set(u for l in leaves for u in adj[l])
    ok = g[0]==k and n==D+k
    res=[]
    for v in range(n):
        if v in exempt: continue
        r=gt(n,adj,[u for u in range(n) if u!=v])
        res.append((v,r[0] if r else None))
        if r is None or r[0]>=k: ok=False
    print(name, "n",n,"|E|",len(edges),"Delta",D,"delta",d,"conn",len(seen)==n,"gt",g[0],"n==D+k",n==D+k,"crit-vals",sorted(set(x[1] for x in res)),"OK" if ok else "FAIL")
    return ok
G14=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(1,3),(1,4),(1,10),(2,6),(2,8),(2,10),(3,9),(3,13),(4,5),(4,11),(5,6),(5,7),(5,11),(6,13),(7,9),(7,12),(8,9),(8,10),(9,10),(10,11),(12,13)]
G12=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,4),(1,7),(1,11),(2,6),(2,8),(3,5),(3,6),(3,9),(4,5),(4,8),(5,10),(6,11),(7,9),(8,9),(10,11)]
G16=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(0,8),(0,9),(1,2),(1,3),(1,4),(1,11),(2,5),(2,12),(3,13),(4,6),(4,15),(5,10),(6,9),(6,14),(7,8),(7,11),(8,9),(8,12),(9,10),(10,11),(12,14),(13,15)]
G18=G14+[(0,14),(14,15),(15,16),(16,17),(0,17)]
G12H4=G12+[(0,14),(0,15),(0,16),(0,17),(12,14),(12,15),(13,16),(13,17),(12,13),(14,17),(15,16)]
G12C5=G12+[(0,12),(12,13),(13,14),(14,15),(15,0)]
check("G14",G14,5); check("G12",G12,5); check("G16",G16,7); check("G18",G18,7); check("G12H4",G12H4,7); check("G12C5",G12C5,7)
