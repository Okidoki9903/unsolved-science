# Independent check of the structural claims on the repo [[132,24,7]] artifact.
# Uses only the artifact and the qubit permutation from aut.json (which is re-verified here).
# Shares no code with plift.cpp / lift.c. Pure Python ints. Usage: z2lift_independent.py <artifact.json> <aut.json>
import json, itertools, collections, sys
ART=sys.argv[1]  # path to submissions/solutions/PHYS-0001/artifacts/sanjog-p-phys-0001-132-24-7.json
d=json.load(open(ART)); HX=d['H_X']; HZ=d['H_Z']; n=len(HX[0])
g=json.load(open(sys.argv[2]))['gens'][0][:n]
assert sorted(g)==list(range(n))
sup=lambda M:[frozenset(j for j,b in enumerate(r) if b) for r in M]
SX,SZ=sup(HX),sup(HZ)
img=lambda s:frozenset(g[j] for j in s)
assert set(map(img,SX))==set(SX) and set(map(img,SZ))==set(SZ), 'not an automorphism'
# qubit orbits
lab={}; qorb=[]
for j in range(n):
    if j in lab: continue
    o=len(qorb); c=j; s=0; cyc=[]
    while c not in lab:
        lab[c]=(o,s); cyc.append(c); c=g[c]; s+=1
    qorb.append(cyc)
print('qubit orbits',len(qorb),'sizes',sorted(set(map(len,qorb))))
def check_orbits(S):
    seen=set(); reps=[]
    for s in S:
        if s in seen: continue
        reps.append(s); c=s; m=0
        while c not in seen:
            seen.add(c); c=img(c); m+=1
        assert m==11
    return reps
RX,RZ=check_orbits(SX),check_orbits(SZ)
print('check orbits',len(RX),len(RZ))
PX=[{lab[j][0]:lab[j][1] for j in s} for s in RX]
PZ=[{lab[j][0]:lab[j][1] for j in s} for s in RZ]
assert all(len(p)==6 for p in PX+PZ), 'a check meets an orbit twice'
print('every check meets 6 distinct qubit orbits: True')
ov=collections.Counter(len(set(a)&set(b)) for a in PX for b in PZ)
print('base X/Z row overlap sizes',dict(ov))
Q=len(qorb)
def lift(PXv,PZv,L):
    # PXv: list of dict orbit->voltage. returns rows as ints over Q*L qubits
    f=lambda P:[sum(1<<(q*L+(a+v)%L) for q,v in p.items()) for p in P for a in range(L)]
    return f(PXv),f(PZv)
def rref(rows):
    piv={}
    for r in rows:
        for b,v in piv.items():
            if r>>b&1: r^=v
        if r:
            b=r.bit_length()-1
            for k in list(piv):
                if piv[k]>>b&1: piv[k]^=r
            piv[b]=r
    return piv
def inspan(piv,v):
    while v:
        b=v.bit_length()-1
        if b not in piv: return False
        v^=piv[b]
    return True
# sanity: L=11 lift from my protograph reproduces the artifact's row sets exactly (up to qubit relabel (o,s)->o*11+s)
hx,hz=lift(PX,PZ,11)
relab=lambda s:sum(1<<(lab[j][0]*11+lab[j][1]) for j in s)
assert set(hx)==set(map(relab,SX)) and set(hz)==set(map(relab,SZ))
print('L=11 lift of extracted protograph == artifact: True; ranks',len(rref(hx)),len(rref(hz)))
# base code L=1
bx,bz=lift([{q:0 for q in p} for p in PX],[{q:0 for q in p} for p in PZ],1)
print('base ranks',len(rref(bx)),len(rref(bz)),'k',Q-len(rref(bx))-len(rref(bz)))
# ---- all commuting Z2 lifts: a linear system over GF(2) ----
edges=[('X',i,q) for i,p in enumerate(PX) for q in sorted(p)]+[('Z',i,q) for i,p in enumerate(PZ) for q in sorted(p)]
eid={e:k for k,e in enumerate(edges)}; E=len(edges)
cons=[]
for i,a in enumerate(PX):
    for j,b in enumerate(PZ):
        com=sorted(set(a)&set(b))
        dq=[(1<<eid[('X',i,q)])|(1<<eid[('Z',j,q)]) for q in com]
        if len(com)==2: cons.append(dq[0]^dq[1])
        elif len(com)==4: cons.append(dq[0]^dq[1]^dq[2]^dq[3])
        else: assert len(com)==0, com
# brute-force validation of the linearisation for overlap 2 and 4 (commute iff every residue class count is even)
for m in (2,4):
    for dv in itertools.product((0,1),repeat=m):
        comm=all(sum(1 for x in dv if x==r)%2==0 for r in (0,1))
        assert comm==(sum(dv)%2==0)
cp=rref(cons); r=len(cp)
# solution space basis (nullspace of cons)
def nullspace(rows,E):
    piv=rref(rows); pb=set(piv); basis=[]
    for f in range(E):
        if f in pb: continue
        v=1<<f
        for b,row in piv.items():
            if row>>f&1: v|=1<<b
        basis.append(v)
    return basis
sol=nullspace(cons,E)
assert all(bin(c&s).count('1')%2==0 for c in cons for s in sol)
# gauge: switch a qubit orbit (flip all edges at q) or a check orbit (flip all its edges)
gauge=[sum(1<<k for k,e in enumerate(edges) if e[2]==q) for q in range(Q)]
gauge+=[sum(1<<k for k,e in enumerate(edges) if e[0]==t and e[1]==i) for t,P in (('X',PX),('Z',PZ)) for i in range(len(P))]
gp=rref(gauge)
assert all(bin(c&s).count('1')%2==0 for c in cons for s in gauge)
# complement of gauge inside solution space
cur=dict(gp); comp=[]
def add(piv,v):
    for b in sorted(piv,reverse=True):
        if v>>b&1: v^=piv[b]
    if v:
        piv[v.bit_length()-1]=v; return True
    return False
for s in sol:
    if add(cur,s): comp.append(s)
print('edges',E,'constraint rank',r,'solution dim',len(sol),'gauge dim',len(gp),'classes 2^%d = %d'%(len(comp),2**len(comp)))
def mind2(Hc,Hs,N):
    """min weight (1 or 2) of v in ker Hc not in rowspace Hs, else None"""
    cols=[0]*N
    for i,row in enumerate(Hc):
        while row:
            b=row&-row; cols[b.bit_length()-1]|=1<<i; row^=b
    piv=rref(Hs); best=None
    for j in range(N):
        if cols[j]==0 and not inspan(piv,1<<j): return 1
    by=collections.defaultdict(list)
    for j,c in enumerate(cols): by[c].append(j)
    for c,js in by.items():
        for a,b in itertools.combinations(js,2):
            if not inspan(piv,(1<<a)|(1<<b)): return 2
    return None
hist=collections.Counter(); khist=collections.Counter()
for mask in range(2**len(comp)):
    v=0
    for t in range(len(comp)):
        if mask>>t&1: v^=comp[t]
    PXv=[{q:(v>>eid[('X',i,q)])&1 for q in p} for i,p in enumerate(PX)]
    PZv=[{q:(v>>eid[('Z',i,q)])&1 for q in p} for i,p in enumerate(PZ)]
    hx,hz=lift(PXv,PZv,2)
    if mask<64: assert all(bin(a&b).count('1')%2==0 for a in hx for b in hz)
    k=2*Q-len(rref(hx))-len(rref(hz))
    a=mind2(hx,hz,2*Q); b=mind2(hz,hx,2*Q)
    m=min([x for x in (a,b) if x] or [99])
    hist[m]+=1; khist[k]+=1
print('Z2 lifts: min logical weight histogram (99 = none of weight<=2):',dict(hist))
print('Z2 lifts: k histogram',dict(sorted(khist.items())))
