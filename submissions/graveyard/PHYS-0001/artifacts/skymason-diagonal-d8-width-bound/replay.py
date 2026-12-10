"""PHYS-0001: monomial diagonal-D8 width obstruction.

Scope: two strictly wide factors over the 72 cosets of diagonal D8 in
S4 x S4. Each occupied cell is a single action permutation. Both maxima
of each base incidence matrix are <=3. Checks are the native CSS product.

Why a short local word is logical:
A factor kernel word supported in one self-action orbit translates under
the commuting opposite group. Project one occupied base column onto one
opposite orbit and vary the other base index. For a singleton projection,
the translations span all ambient coordinates there, exceeding the rank
of the opposite image since it is wide. For a matched pair, let N=1+tau
where tau is the relevant fixed-point-free involution on that opposite
orbit, commuting with the opposite action. The translated projections
span ker N (one vector per pair). The opposite image V is a quotient of
a free GF(2)[N]/(N^2) module with one generator per input pair. Thus
dim(V/NV) <= number of input pairs. If ker N were contained in V then
dim(V/NV)=dim(ker(N|V)) would equal the larger number of output pairs.
Hence some translate is genuinely outside the opposite stabilizer image.

Local exclusions for quantum distance >=9:
1. Zero columns or distinct singleton columns at one row give <=2.
2. A path of length <=6 of degree-two columns between rows marked by
   singleton columns gives a word of that length +2. Transport from
   either endpoint, choosing one coordinate per edge and per singleton.
   Likewise an entirely marked ternary column gives a word of weight 4.
   These words have a singleton projection and the argument above applies.
3. Parallel degree-two columns have a cyclic S4 transport holonomy g.
   Following one cycle gives a word of weight 2 ord(g) <=8. The support
   on a selected opposite orbit is g's cycle intersected with a conjugate
   D8, giving a singleton or a matching pair on a suitable orbit. For
   order 1/2/3 the intersection is at most 2; for order 4 pick a conjugate
   D8 that does not contain g. The nontrivial element in a two-point
   intersection is the involution tau above.

Counting proof. Let L be the singleton-marked rows and U=m-L.
Let a and b count degree-two columns on marked/unmarked and on two
unmarked rows. Let e count ternaries. All marked/marked degree-two
columns are excluded. Each unmarked row has at most one mark neighbor.
Call the a unmarked mark-neighbors W; the remaining s=U-a rows are V.
Define delta=3U-a-2b and D=5m-3n. Counting all incidences gives
2D >= s+delta. Each ternary touches an unmarked row, so e<=delta.
Then n-m=a+b+e-U <= U+(delta-s)/2.

W-W edges form a matching because they can only join attachments of the
same mark, which has at most two attachments. A V row has at most two W
neighbors and they have the same mark (else the path has length four).
Let p=#W-W, q=#W-V, alpha=a-2p, beta=2s-q.
The W slack is delta_W=2a-2p-q=U-3s+alpha+beta.
At least s-beta V rows have two W neighbors. If the two are not matched,
both are among the alpha unmatched W rows, each with at most two outgoing
edges to V. Thus at least G>=s-beta-alpha V rows have a matched pair.
Such G rows cannot be adjacent: their marks are distinct (each consumes
both W of its mark, and both W are then saturated), so adjacency gives
a path of length five. Remaining V rows can accept at most s+beta-G of
the G rows' third incidences. With delta_V=delta-delta_W, therefore
2G<=s+beta+delta_V, so s<=3(beta+alpha+delta_V).
Consequently U<=delta+8s/3 and n-m<=13(delta+s)/6<=13D/3.
Rearrangement gives 21n<=34m. This proves the contrapositive.
The finite tests below check group intersections and a full GF(2) control;
they are not an exhaustive enumeration or a threshold experiment.
"""
from itertools import permutations, product
import json

G=list(permutations(range(4)))
I=G[0]
def mul(p,q):return tuple(p[i] for i in q)
def prod(p,q):return mul(p[0],q[0]),mul(p[1],q[1])
r=(1,2,3,0)
s=(0,3,2,1)
powers=[I]
for _ in range(3):powers.append(mul(powers[-1],r))
D=powers+[mul(x,s) for x in powers]
rep=[]; idx={}
for g in product(G,repeat=2):
    if g not in idx:
        for h in D:idx[prod(g,(h,h))]=len(rep)
        rep.append(g)
F=len(rep)
assert F==72
L,R=([[idx[prod((p,I) if a==0 else (I,p),g)] for g in rep] for p in G] for a in (0,1))
assert all(p[q[i]]==q[p[i]] for p,q in product(L,R) for i in range(F))
assert all(all(p[i]!=i for i in range(F)) for A in (L,R) for p in A[1:])
for P,Q in ((L,R),(R,L)):
    for g in P:
        hit=[]
        for i in range(F):
            orbit=[];j=i
            while j not in orbit:
                orbit.append(j);j=g[j]
            assert j==i
            hit.append(len(set(orbit)&{p[i] for p in Q}))
        assert min(hit)<=2 and len(orbit)<=4

def make(P):
    A=[[None]*9 for _ in range(5)]
    for i in range(5):
        A[i][i]=P[G.index(r)] if i==4 else P[0]
        A[(i+1)%5][i]=P[0]
        if i<4:A[i][i+5]=P[0]
    A[4][0]=P[G.index((1,0,2,3))]
    return A

A,B=make(L),make(R)
def inv(p):return [p.index(i) for i in range(F)]
def css(A,B):
    rows=[]
    for i,j,t in product(range(5),range(9),range(F)):
        q=0
        for h,p in enumerate(A[i]):
            if p:q^=1<<((h*9+j)*F+inv(p)[t])
        for h in range(5):
            if B[h][j]:q^=1<<((81+i*5+h)*F+B[h][j][t])
        rows.append(q)
    return rows
X=css(A,B)
# Reorder data and auxiliary axes after exchanging A and B.
def reorder(v):
    z=0
    while v:
        u=v&-v;v^=u;i,t=divmod(u.bit_length()-1,F)
        if i<81:j,k=divmod(i,9);i=k*9+j
        else:j,k=divmod(i-81,5);i=81+k*5+j
        z^=1<<(i*F+t)
    return z
Z=list(map(reorder,css(B,A)))
N=106*F
def bank(rows):
    P={}
    for r in rows:
        while r:
            i=r.bit_length()-1
            if i not in P:P[i]=r;break
            r^=P[i]
    return P
def reduce(v,P):
    while v and v.bit_length()-1 in P:v^=P[v.bit_length()-1]
    return v
def signatures(rows):
    C=[0]*N
    for i,r in enumerate(rows):
        while r:
            b=r&-r;r^=b;C[b.bit_length()-1]^=1<<i
    return C
XC,ZC=signatures(X),signatures(Z)
def zero(w,C):
    s=0
    while w:
        t=w&-w;w^=t;s^=C[t.bit_length()-1]
    return not s
assert all(zero(r,ZC) for r in X)
parents=list(range(N))
def root(i):
    while i!=parents[i]:
        parents[i]=parents[parents[i]];i=parents[i]
    return i
for r in X+Z:
    if not r:continue
    a=(r&-r).bit_length()-1
    while r:
        b=r&-r;r^=b
        parents[root(b.bit_length()-1)]=root(a)
assert len({root(i) for i in range(N)})==1
PX,PZ=bank(X),bank(Z)
assert N-len(PX)-len(PZ)==1152 and max(r.bit_count() for r in X+Z)==6
for C,P,idxs in ((ZC,PX,[519,87,447]),(XC,PZ,[4551,663,3903])):
    w=sum(1<<i for i in idxs)
    assert zero(w,C) and reduce(w,P)
    seen={}
    for i,s in enumerate(C):
        assert s or not reduce(1<<i,P)
        if s in seen:assert not reduce((1<<i)^(1<<seen[s]),P)
        else:seen[s]=i
print(json.dumps(dict(fiber=F,n=N,k=1152,d=3,check_weight=6,rank_X=len(PX),rank_Z=len(PZ))))
