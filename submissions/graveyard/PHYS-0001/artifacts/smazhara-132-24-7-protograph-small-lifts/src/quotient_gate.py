# Gate: automorphism group of the repo [[132,24,7]] artifact, quotient protograph, rebuild at order 11. Needs numpy + pynauty.
# Usage: quotient_gate.py <path to sanjog-p-phys-0001-132-24-7.json>; writes proto.json and rebuilt_132.json to the current directory.
import json, numpy as np, pynauty, collections
import sys
SRC=sys.argv[1]  # path to submissions/solutions/PHYS-0001/artifacts/sanjog-p-phys-0001-132-24-7.json
d=json.load(open(SRC))
HX=np.array(d['H_X']);HZ=np.array(d['H_Z']);n=HX.shape[1];mx=len(HX);mz=len(HZ)
adj={i:[] for i in range(n+mx+mz)}
for r in range(mx):
    for c in np.nonzero(HX[r])[0]: adj[n+r].append(int(c))
for r in range(mz):
    for c in np.nonzero(HZ[r])[0]: adj[n+mx+r].append(int(c))
g=pynauty.Graph(n+mx+mz,directed=False,adjacency_dict=adj,vertex_coloring=[set(range(n)),set(range(n,n+mx)),set(range(n+mx,n+mx+mz))])
gens,m1,m2,orb,norb=pynauty.autgrp(g)
print('colour-preserving aut order',m1*10**m2,'gens',len(gens),'orbits',norb)
# also X<->Z swapping allowed
g2=pynauty.Graph(n+mx+mz,directed=False,adjacency_dict=adj,vertex_coloring=[set(range(n)),set(range(n,n+mx+mz))])
print('aut order allowing X/Z swap',pynauty.autgrp(g2)[1:3])
assert len(gens)==1
p=gens[0]
# verify automorphism from scratch
rowsX={frozenset(np.nonzero(r)[0].tolist()) for r in HX}; rowsZ={frozenset(np.nonzero(r)[0].tolist()) for r in HZ}
assert {frozenset(p[c] for c in r) for r in rowsX}==rowsX and {frozenset(p[c] for c in r) for r in rowsZ}==rowsZ
lab={};reps=sorted(set(orb))
for r in reps:
    j=r
    for s in range(11): lab[j]=(r,s); j=p[j]
    assert j==r
qo=[r for r in reps if r<n]; xo=[r for r in reps if n<=r<n+mx]; zo=[r for r in reps if r>=n+mx]
print('qubit orbits',len(qo),'X orbits',len(xo),'Z orbits',len(zo))
qi={r:i for i,r in enumerate(qo)}
def proto(H,off,orbs):
    P=[]
    for r in orbs:
        row=[]
        for c in np.nonzero(H[r-off])[0]:
            o,s=lab[int(c)]; row.append((qi[o],s))
        P.append(sorted(row))
    return P
PX=proto(HX,n,xo);PZ=proto(HZ,n+mx,zo)
assert all(len({q for q,_ in r})==6 for r in PX+PZ)
print('PX',PX);print('PZ',PZ)
json.dump({'PX':PX,'PZ':PZ},open('proto.json','w'))
# rebuild
def lift(P,L):
    M=[]
    for r in P:
        for t in range(L):
            row=[0]*(12*L)
            for q,s in r: row[q*L+(s+t)%L]^=1
            M.append(row)
    return M
RX=lift(PX,11);RZ=lift(PZ,11)
# compare with artifact up to the qubit relabelling (orbit,shift)
colmap={c:qi[lab[c][0]]*11+lab[c][1] for c in range(n)}
A={frozenset(colmap[c] for c in r) for r in rowsX}; B={frozenset(colmap[c] for c in r) for r in rowsZ}
assert A=={frozenset(i for i,v in enumerate(r) if v) for r in RX}
assert B=={frozenset(i for i,v in enumerate(r) if v) for r in RZ}
print('GATE OK: Z11 lift of quotient equals the artifact (as sets of checks, after relabelling)')
json.dump({'name':'rebuilt_132_24_7_from_Z11_quotient','H_X':RX,'H_Z':RZ,'claimed_distance':7},open('rebuilt_132.json','w'))
ov=collections.Counter()
for a in PX:
    for b in PZ: ov[len({q for q,_ in a}&{q for q,_ in b})]+=1
print('base overlaps',dict(ov))
