"""PHYS-0001: width and rate obstruction for subcubic multi-permutation blocks.

Scope: strictly wide native CSS factors on the 72 cosets of diagonal D8
in S4 x S4. The two actions commute and each is free. A cell is a GF(2)
sum of distinct action permutations, with row and column degrees counted
with multiplicity and capped by three. In this action these degrees equal
the expanded row and column weights: different permutations in a cell
give different coordinates. No assumption about the number of doubled
or tripled cells is needed. We show that distance >8 requires 21n<=34m
for either factor, and rate >=15% then forces combined normalized row
defect >=83/840.

Local logicals and augmentation
-------------------------------
A zero column, two singleton columns meeting one row, a path of at most
six ordinary degree-two columns between rows marked by singleton columns,
or an ordinary ternary entirely on marked rows gives a factor kernel word
on at most eight positions. It has a singleton projection in one base
column on a suitable opposite orbit. Translating by the opposite action
and varying the opposite base coordinate spans more output coordinates
than the opposite stabilizer image can cover, since it is strictly wide.

For parallel ordinary degree-two columns, use an alternating transport
cycle of weight 2 ord(g)<=8 for g in S4. For an isolated doubled column
use the sum along the P^{-1}Q cycle, of weight ord(g)<=4. On a suitable
opposite orbit, an intersection with the cycle is one point or a matched
pair: the cyclic subgroup intersects a conjugate D8 in at most two
points, choosing a conjugate omitting the 4-cycle in the order-four case.
For a matched pair, translations span the kernel of e=1+tau, with tau
the free involution commuting with the opposite action on that orbit.
If U is the opposite stabilizer image on the projected coordinates,
then dim ker(e|U)=dim U/eU is at most the smaller number of input pairs:
the input is free over F2[e]/(e^2). It cannot contain all output pairs,
so some translate is a nontrivial logical. The argument remains valid
for opposite sums of commuting action permutations.

Thus, for distance >8 every doubled column has one additional monomial
at another base row. These two rows cannot both be marked: one variable
of the doubled column gives two distinct positions in the doubled row
and one in the other, canceled with marked singleton columns by three
coordinates. The doubled-column projection is a singleton, giving a
logical of weight four. A tripled block occupies its entire original
column and row capacities; in particular its original row is not marked.

Turn each doubled P+Q into P plus an auxiliary variable z at its original
row and add a row z+Qx=0. Do the same twice for a tripled P+Q+R.
Eliminating the new rows and variables recovers the original factor
direct sum identities; invertible elementary operations commute with the
opposite action. Hence row defect over each opposite invariant
coefficient space and encoded dimension are preserved, but physical
length in the augmented presentation is different. Rates below use
the original length. Each new row is unmarked, and is a leaf of the
degree-two-column graph. Each changed original column is now ternary
and touches at least two unmarked rows (or all three for a tripled cell).
An auxiliary edge can never occur in a marked-to-marked path or a
parallel pair, and a changed ternary cannot be fully marked. Thus the
monomial short-logical exclusions in the augmented matrix transfer to the
original factor without adding any physical error positions.

Width count
-----------
Use augmented row and column counts M=m+t, N=n+t, t the number of added
units. A marked row meets one singleton. Let U be the unmarked rows, W
their neighbors of marked rows in the simple degree-two-column graph,
and V the other unmarked rows, size s. No unmarked row is adjacent to two
marks. Let a=|W|, p the number of W-W edges, q the number of W-V edges,
alpha=a-2p, beta=2s-q. W-W is a matching between neighbors of the same
mark: otherwise there is a short marked path, and each mark has at most
two neighbors. Any V row has at most two W neighbors, attached to the
same mark. Define delta as degree-two capacity remaining on all unmarked
rows, delta_V its contribution from V, kappa as all unused row capacity,
and e as the number of ternaries.

At least G>=s-beta-alpha V rows have a matched pair of W neighbors.
Indeed at least s-beta have two W neighbors. Those with two unmatched
neighbors use two of the at most 2alpha incidences from unmatched W.
The G rows cannot be adjacent: their marks are distinct and full, so
such adjacency would give a path of length five. Each G row has one
slot after its two W neighbors. At most delta_V of these slots are
unused by degree-two edges, and there are at most s+beta-G free slots
among the other V rows once their W incidences are accounted for.
Hence 2G<=s+beta+delta_V and s<=3beta+2alpha+delta_V.
The W contribution to delta is U-3s+alpha+beta, giving
3U<=3delta+8s-alpha-2delta_V.

With D=5M-3N, degree counting gives 2D=s+delta+2kappa and
N-M=U+(delta-s)/2-(delta-e). Substituting these bounds yields:
  42N <= 68M - 13kappa - 2delta - alpha - 2delta_V - 3(delta-e).
Write b and h for original numbers of doubled and tripled cells, so
t=b+2h. Each auxiliary gives one unused row slot (kappa>=t) and one
extra unmarked ternary incidence (so delta-e>=2t). Since e>=b+h=t-h,
also delta>=3t-h. Write w and v for auxiliary leaves attached to
marked and unmarked rows; alpha>=w and delta_V>=2v. The aggregate
penalty is at least 25t+w+4v-2h = 26t+3v-2h. Because each tripled
cell contributes two leaves in V, v>=2h. Substitute M,N to obtain
42n<=68m-3v+2h<=68m. This includes the previously screened 4x7, 8x13,
and 9x15 attached-binomial cases. It does not exclude narrower shapes.

Rate bound
----------
Let r=n/m, s=q/p for the original m-by-n and p-by-q matrices. Normalize
their expanded row defects by 72m and 72p to obtain a and b. In the X
dependency count, first impose A^T on each of the q opposite positions
and then apply B on copies of ker(A^T). Its restricted cokernel is
bounded by p copies of that kernel. The analogous Z estimate uses
ker(B^T). This yields
   k/N <= ((r-1)(s-1) + s*a + r*b)/(r*s+1),   N=72(nq+mp).
For d>8 both ratios lie in [1,34/21]. The bilinear gap
3(r*s+1)/20 - (r-1)(s-1) has its minimum at the upper corner of
that rectangle. Since s*a+r*b <= (34/21)*(a+b), at target rate
a+b>=83/840. This is necessary, not an achievable rate, nor a threshold.

Replay below independently checks the integer incidence identities on
seeded support controls, not random noise and not an enumeration.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from random import Random
import json
def audit(n,m,ds,ts,orig):
 t=len(ds)+2*len(ts); M=m+t; N=n+t
 singleton=[C[0] for C in orig if len(C)==1]
 marks=set(singleton)
 if len(marks)<len(singleton) or any(q in marks and r in marks for q,r in ds):return
 C1=[list(C) for C in orig]+[[q,r,m+j] for j,(q,r) in enumerate(ds)]+[[q,m+j] for j,(q,_) in enumerate(ds)]
 for j,x in enumerate(ts):
  i=m+len(ds)+2*j; assert x not in marks
  C1.extend([[x,i,i+1],[x,i],[x,i+1]])
 assert len(C1)==N
 edges=[tuple(sorted(C)) for C in C1 if len(C)==2]
 triple=[C for C in C1 if len(C)==3]
 if len(set(edges))<len(edges) or any(all(q in marks for q in C) for C in triple):return
 adj=[set() for _ in range(M)]
 for q,r in edges:adj[q].add(r); adj[r].add(q)
 for q in marks:
  V={q}; A={q}
  for j in range(6):
   A=set.union(set(),*[adj[r] for r in A])-V
   V|=A
  if (V-{q})&marks:return
 un=set(range(M))-marks; W=set.union(set(),*[adj[q] for q in marks]); assert W<=un
 V=un-W; s=len(V); U=len(un)
 kap=3*M-sum(map(len,C1)); delta=sum(3-len(adj[q]) for q in un); e=len(triple); D=5*M-3*N
 a=len(W); p=sum(set(E)<=W for E in edges); q=sum(len(set(E)&W)==1 and len(set(E)&V)==1 for E in edges)
 alpha=a-2*p; beta=2*s-q; deltaV=sum(3-len(adj[q]) for q in V)
 w=sum(x in marks for x,y in ds);v=t-w
 assert 2*D==s+delta+2*kap
 assert N-M==F(2*U+delta-s,2)-(delta-e)
 assert s<=3*beta+2*alpha+deltaV
 assert 3*U<=3*delta+8*s-alpha-2*deltaV
 assert kap>=t and delta-e>=2*t and delta>=2*t+len(ds)+len(ts) and alpha>=w and deltaV>=2*v
 assert 42*N<=68*M-13*kap-2*delta-alpha-2*deltaV-3*(delta-e)
 assert 42*n<=68*m-3*v+2*len(ts)
 assert 42*n<=68*m
 return (len(ds),v,w,len(ts))
rng=Random(12070404); counters=Counter(); visited=0
for i in range(49000):
 m=rng.randrange(4,26); want=rng.randrange(1,min(7,m)+1); cap=[3]*m
 ds=[];ts=[]
 for j in range(rng.randrange(0,5)):
  X=[i for i,x in enumerate(cap) if x>=3]
  if not X:break
  x=rng.choice(X);ts.append(x);cap[x]-=3
 for j in range(want):
  X=[i for i,x in enumerate(cap) if x>=2]
  if not X:break
  x=rng.choice(X);Y=[i for i,xr in enumerate(cap) if xr and i!=x]
  if not Y:break
  y=rng.choice(Y);ds.append((x,y));cap[x]-=2;cap[y]-=1
 orig=[]
 for _ in range(rng.randrange(m,2*m+1)):
  choices=[i for i,z in enumerate(cap) if z>0]
  if not choices:break
  w=min(len(choices),rng.choices([1,2,3],[1,3,4])[0])
  C=rng.sample(choices,w);orig.append(C)
  for x in C:cap[x]-=1
 n=len(ds)+len(ts)+len(orig);visited+=1
 if n>m:
  s=audit(n,m,ds,ts,orig)
  if s:counters[s]+=1
R=F(34,21);target=F(3,20)
tests=[target*(r*s+1)-(r-1)*(s-1) for r,s in product([F(1),R],repeat=2)]
assert tests[-1]==min(tests) and tests[-1]/R==F(83,840)
assert sum(v for (t,a,b,h),v in counters.items() if a and b)>0
print(json.dumps(dict(controls=sum(counters.values()),total=visited,max_doubles=max(t for t,a,b,h in counters),with_triples=sum(v for (t,a,b,h),v in counters.items() if h),mixed_double_triple=sum(v for (t,a,b,h),v in counters.items() if t and h),both_aux_types=sum(v for (t,a,b,h),v in counters.items() if a and b),defect_floor='83/840'),sort_keys=True))

# Exact reconstruction of the two free commuting actions and holonomy
# intersections used by the local logical argument.
from itertools import permutations
S=list(permutations(range(4))); identity=S[0]
def mul(x,y):return tuple(x[i] for i in y)
def pairmul(x,y):return (mul(x[0],y[0]),mul(x[1],y[1]))
rotation=(1,2,3,0); reflection=(0,3,2,1)
rot=[identity]
for _ in range(3):rot.append(mul(rotation,rot[-1]))
D8=rot+[mul(x,reflection) for x in rot]
coset={};reps=[]
for v0 in product(S,repeat=2):
 if v0 in coset:continue
 for h0 in D8:coset[pairmul(v0,(h0,h0))]=len(reps)
 reps.append(v0)
assert len(reps)==72
L,R=([tuple(coset[pairmul((g,identity) if j==0 else (identity,g),v0)]
      for v0 in reps) for g in S] for j in [0,1])
assert all(l[r[q]]==r[l[q]] for l,r,q in product(L,R,range(72)))
for X,Y in [(L,R),(R,L)]:
 for g in X[1:]:
  intersections=[]
  for q in range(72):
   orbit=[q];p=g[q]
   while p!=q:orbit.append(p);p=g[p]
   assert 2<=len(orbit)<=4
   intersections.append(len(set(orbit)&{y[q] for y in Y}))
  assert min(intersections) in (1,2)
for m,n in [(4,7),(8,13),(9,15)]:assert 21*n>34*m
print(json.dumps({'cosets':len(reps),'nonidentity_holonomies_checked':46,'excluded_width_fixtures':[[4,7],[8,13],[9,15]]},sort_keys=True))
