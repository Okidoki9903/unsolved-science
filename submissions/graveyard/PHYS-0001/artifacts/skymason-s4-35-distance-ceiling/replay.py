#!/usr/bin/env python3
"""Replay the bounded PHYS-0001 native S4 3-by-5 product obstruction.

Python 3.10+ standard library only. All algebra is exact over GF(2).
The accompanying proof explains why the enumerated necessary conditions
cover every potentially connected high-rate code in the stated scope.
This script creates no files and makes no network requests.

# PHYS-0001: Native 3×5 coset products on the 18-point S4 fiber

**Scope.** Both factors have three base check rows and five base columns. The fiber is
`(S4 × S4)/H`, with `H = {(x,y) ∈ D8 × D8 : xC4 = yC4}` via the common quotient C2.
The left coordinate actions commute. Each cell is any F2 sum of its corresponding
24 permutation operators. Both factors have expanded row and column weights at most
three. Use the native CSS checks, without generator replacement or extra qubits.
**Result:** a connected construction in this scope with rate at least 15% has distance
at most three. No family scaling or threshold claim is made.

1. **Translation and projection.** A factor kernel support translates by the opposite
   action. Put the translated support in a common opposite base column in the data
   block. Projection of the opposite stabilizer row space onto one fixed factor
   base column and a single opposite orbit is contained in the restricted opposite
   factor row space. For a support with a singleton base column, varying the opposite
   base column and translating its fiber reaches every standard unit of that
   restriction; there are more units (5s) than rows (3s), where s is the orbit
   size. At least one zero-syndrome translate is therefore not a stabilizer. This
   also handles factor zero columns and duplicate columns across two base columns.
   For two columns in the same base, projection to one of two distinct opposite
   orbits reduces to the singleton case. In the same orbit, pair translates span
   the even-parity subspaces of the components of their edge graph. The transitive
   orbit has six points; each component has size two or six on this fiber. The
   six-point case gives dimension 5×5>3×6 over the five opposite base columns.
   In the matching case the involution τ commutes with the opposite action. If
   the entire pair-span lay in the projected row space U, U would contain the
   output kernel of N=I+τ. Then dim(U/NU)=dim ker(N|U) would be 5s/2, yet U is
   an equivariant image of 3 copies of the orbit module, giving at most 3s/2.
   Hence at least one pair is outside the stabilizers. The code can have distance
   above two only if all expanded columns of each factor are distinct and nonzero.

2. **A deficient factor must exist.** The code has 612 qubits, with 270 rows per
   sector. Each sector has five disjoint data copies of the appropriate expanded
   factor. If both expanded factors have full row rank 54, then each CSS sector
   has rank 270, k=72 and rate 11.76%. Thus rate ≥15% forces one factor to be
   rank deficient. Each factor splits into three equivalent six-point restrictions,
   so a deficient restriction has 18 rows and 30 columns. The fixed-point-free
   deck involution acts on its left kernel; because (I+τ)^2=0, a nonzero left
   kernel has a nonzero deck-fixed dependency.

3. **Dependency support and crossing.** Let T be the union of supports of all local
   left-kernel vectors. Any column incident to T hits it at least twice. At most
   floor(3|T|/2) columns meet T; the others number at most 2(18−|T|), since a
   degree-one column uses a distinct row and other columns use at least two
   incidences. Thirty columns force |T|≤12. At equality both incidence budgets
   are exhausted and no column crosses the cut. For any deck-invariant
   dependency support with no crossing, transport the cut to the other
   two orbits by the opposite action (its restriction stabilizer acts by identity
   or deck swap). Coloring each data variable by which side it meets and each
   auxiliary variable by its factor row makes all native checks monochromatic.
   Both colors are occupied, so the graph disconnects. Therefore a connected
   candidate has |T|≤10 and a nonzero dependency on up to five of nine deck pairs
   (381 masks). Independent output permutations from the action group in each
   base row preserve the action algebra and can put any chosen subset of the three
   deck pairs into canonical order. Permuting base rows leaves 12 cases.

4. **Exact local enumeration.** The complete cell span has dimension 14, with
   4,097 nonzero operators meeting both cell caps. Form exact local column
   profile options, preserving degree, dependency parity, and occupied leaf
   slots; require at least one crossing column. Eleven mask classes have no
   compatible set of five column profiles. For the four-row mask (0,0,2),
   if the selected row block has only even cells, the full six-row sum is
   also a dependency and its mask is already ruled out. An odd cell forces
   its two complementary rows to XOR to all six ones, disjoint weight
   three each, exhausting their capacity. It is unique. The reduced residual
   has 3,795 profile multisets per axis. Fully expanding the effective labels,
   exact distinct nonzero syndrome joins leaves 30 feasible multisets and
   48,640 assignments per axis. Every one has three distinct syndromes that
   sum to zero and span at least two base columns, hence has at least one
   singleton base column. Step 1 lifts this to a true logical of weight three.

The nine controls in the replay independently rebuild both binary matrices, verify
commutation, weight, ranks and exact distance three in both sectors, including
the disconnected [[612,104,3]] control (`d_X=d_Z=3`). They are checks of the
implementation, not the exhaustive argument by themselves.

"""
import collections
import functools
import itertools
import json
from itertools import combinations, combinations_with_replacement, permutations, product

G=list(permutations(range(4)));I=G[0];P=list(product(G,G))
def mul(x,y):return tuple(x[i] for i in y)
def mult(x,y):return mul(x[0],y[0]),mul(x[1],y[1])
r=(1,2,3,0);s=(0,3,2,1)
C=[I]
for _ in range(3):C.append(mul(C[-1],r))
D=C+[mul(x,s) for x in C];grade={x:i//4 for i,x in enumerate(D)}
H=[(x,y) for x in D for y in D if grade[x]==grade[y]]
assert len(set(H))==32 and all(mult(a,b) in H for a,b in product(H,H))
idx={};reps=[]
for x in P:
 if x not in idx:
  for h in H:idx[mult(x,h)]=len(reps)
  reps.append(x)
L=[[idx[mult((g,I),v)] for v in reps] for g in G]
R=[[idx[mult((I,g),v)] for v in reps] for g in G]
n=len(reps)
assert n==18 and all(len(set(p))==n for p in L+R)
assert all(a[b[i]]==b[a[i]] for a,b in product(L,R) for i in range(n))
assert all(set(a)==set(range(n)) for a in L+R)

def orbit(A):
 return sorted(set(tuple(sorted({a[i] for a in A})) for i in range(n)))

# Right multiplication by a reflection in one D8 factor normalizes H.
J = [idx[mult(g, (s, I))] for g in reps]
assert all(J[J[i]] == i and J[i] != i for i in range(n))
assert all(p[J[i]] == J[p[i]] for p in L+R for i in range(n))
assert all(len(o) == 6 for P in (L,R) for o in orbit(P))

def transpose(a,t):
 return tuple(sum(((v>>j)&1)<<i for i,v in enumerate(a)) for j in range(t))

def op(P,f):
 a=[0]*n
 for p in f:
  for i,j in enumerate(P[p]):a[i]^=1<<j
 return tuple(a)

def cat(P):
 out={}
 short={op(P,f) for f in itertools.chain(itertools.combinations(range(24),1),itertools.combinations(range(24),2))}
 for f in itertools.chain.from_iterable(itertools.combinations(range(24),k) for k in range(1,5)):
  a=op(P,f)
  if not any(a):continue
  b=transpose(a,n);w=tuple(x.bit_count() for x in a);v=tuple(x.bit_count() for x in b)
  if max(max(w),max(v))>3:continue
  out.setdefault(a,(f,a,b,w,v,a in short))
 return out

def rank(S):
 piv={}
 for z in S:
  while z:
   t=z.bit_length()-1
   if t in piv:z^=piv[t]
   else:piv[t]=z;break
 return piv

def reduced(z,p):
 while z:
  t=z.bit_length()-1
  if t not in p:return z
  z^=p[t]
 return z

def tr(A):return list(zip(*A))

def rows(a,m,b,k,adj):
 r=[]
 for i in range(len(a)):
  for j in range(k):
   for q in range(n):
    z=0
    for u,t in enumerate(a[i]):
     if t:z|=t[adj][q]<<((u*k+j)*n)
    for u,t in enumerate(b[j]):
     if t:z|=t[3-adj][q]<<((m*k+i*len(b[j])+u)*n)
    r.append(z)
 return r

def css(A,B):
 a,b=len(A[0]),len(B[0])
 return rows(A,a,tr(B),b,1),rows(B,b,tr(A),a,1)

def zs(A,B,Z):
 u,a=len(A),len(A[0]);v,b=len(B),len(B[0]);sq=(1<<n)-1;N=a*b
 mp=[(t%b)*a+t//b for t in []] # explicit layout mapping
 mp=[(j*a+i,i*b+j) for j in range(b) for i in range(a)]+[(N+i*u+j,N+j*v+i) for i in range(v) for j in range(u)]
 return [sum(((z>>(p*n))&sq)<<(q*n) for p,q in mp) for z in Z]

def connected(XZ,N):
 parent=list(range(N))
 def f(x):
  while x!=parent[x]:
   parent[x]=parent[parent[x]];x=parent[x]
  return x
 for z in XZ:
  if not z:continue
  low=z&-z; x=low.bit_length()-1;z^=low
  while z:
   low=z&-z; y=low.bit_length()-1;z^=low
   parent[f(y)]=f(x)
 return len(set(f(i) for i in range(N)))==1

def low(S,O,N,P,maxw=4):
 cols=transpose(O,N)
 rep={}
 for i,c in enumerate(cols):
  if not c and reduced(1<<i,P):return [i]
  if c in rep and reduced((1<<i)^(1<<rep[c]),P):return [i,rep[c]]
  rep.setdefault(c,i)
 buckets=[[] for _ in O]
 for c in rep:
  z=c
  while z:
   q=z&-z;buckets[q.bit_length()-1].append(c);z^=q
 if maxw<3:return None
 neighbors={}
 for group in buckets:
  for c,d in itertools.combinations(group,2):
   neighbors.setdefault(c,set()).add(d);neighbors.setdefault(d,set()).add(c)
   e=c^d
   if e and e in rep:
    ii=[rep[t] for t in (c,d,e)]
    if reduced(sum(1<<i for i in ii),P):return ii
 if maxw<4:return None
 for c,ss in neighbors.items():
  for d,e in itertools.combinations(sorted(ss),2):
   h=c^d^e
   if h and h in rep:
    ii=[rep[t] for t in(c,d,e,h)]
    if reduced(sum(1<<i for i in ii),P):return ii

C=[cat(P) for P in (L,R)]

def expand(P,S):
 vec=[]; piv={}
 for i in range(len(P)):
  z=sum(v<<(j*n) for j,v in enumerate(op(P,[i])))
  if reduced(z,piv):
   vec.append((z,1<<i));piv=rank([u for u,v in vec])
 assert len(vec)==14
 alls=[(0,0)]
 for z,m in vec:alls+=[(u^z,v^m) for u,v in alls]
 out={}
 for z,m in alls:
  if not z:continue
  a=tuple((z>>(j*n))&((1<<n)-1) for j in range(n))
  w=tuple(x.bit_count() for x in a)
  if max(w)>3:continue
  b=transpose(a,n);v=tuple(x.bit_count() for x in b)
  if max(v)>3:continue
  out[a]=S.get(a,(tuple(i for i in range(24) if (m>>i)&1),a,b,w,v,False))
 assert out.keys()>=S.keys()
 return out

def factor(H):
 return [sum(p[1][i]<<(j*n) for j,p in enumerate(r) if p) for r in H for i in range(n)]

def perms(O,t):
 return [i for i,x in enumerate(O) if x&(1<<t)]

def independent(A,B):
 ar,ac=len(A),len(A[0]);br,bc=len(B),len(B[0]);cut=ac*bc*n
 xx=[0]*(ar*bc*n);zz=[0]*(ac*br*n)
 for i,j,q in itertools.product(range(ac),range(bc),range(n)):
  v=1<<((i*bc+j)*n+q)
  for h in range(ar):
   p=A[h][i]
   if p:
    for t in perms(p[1],q):xx[(h*bc+j)*n+t]^=v
  for h in range(br):
   p=B[h][j]
   if p:
    for t in perms(p[1],q):zz[(i*br+h)*n+t]^=v
 for i,j,q in itertools.product(range(ar),range(br),range(n)):
  v=1<<(cut+(i*br+j)*n+q)
  for h in range(bc):
   p=B[j][h]
   if p:
    for t in perms(p[2],q):xx[(i*bc+h)*n+t]^=v
  for h in range(ac):
   p=A[i][h]
   if p:
    for t in perms(p[2],q):zz[(h*br+j)*n+t]^=v
 return xx,zz

def local_catalog(P,S):
 o=orbit(P)[0];loc={v:i for i,v in enumerate(o)}
 r=[]
 for p in [None]+list(S.values()):
  a=[0]*6 if p is None else [sum(((p[1][q]>>v)&1)<<loc[v] for v in o) for q in o]
  b=transpose(a,6)
  r.append((p,tuple(a),b,tuple(x.bit_count() for x in a),tuple(x.bit_count() for x in b)))
 return r

def evalmask(a,m):
 v=0
 while m:
  x=m&-m;m^=x;v^=a[x.bit_length()-1]
 return v

def uv(A,P,Q):
 o=orbit(P)[0];T=factor(A)
 select=lambda os,k:sum(1<<(j*n+i) for j in range(k) for i in os)
 raw=[T[i*n+v]&select(o,5) for i in range(3) for v in o]
 j0=[i for i in o if i<J[i]]
 s=select(j0,5)
 quot=[(T[i*n+v]^T[i*n+J[v]])&s for i in range(3) for v in j0]
 u,v=18-len(rank(raw)),9-len(rank(quot))
 assert v<=u<=2*v
 # factor commutes with opposite stabilizer and restriction stabilizer consists of identity/deck.
 for q in Q:
  if q[o[0]] in o:
   assert tuple(q[i] for i in o) in (tuple(o),tuple(J[i] for i in o))
 return u,v

def row_def(l,r):
 u,v=l;a,b=r
 return (2*v-u)*(6+b)+(u-v)*(12+a)

def mask_catalog(P,S):
 O=orbit(P)[0];local={q:i for i,q in enumerate(O)}
 D=[q for q in O if q<J[q]]
 locate={q:i for i,t in enumerate(D) for q in (t,J[t])}
 k=[local[q] for q in D]
 for t in range(4):
  orb={tuple(sorted(locate[p[q]] for q in D[:t])) for p in P}
  assert len(orb)==len(list(combinations(range(3),t)))
 def blockmask(num):return sum(1<<local[q] for p in D[:num] for q in (p,J[p]))
 T=local_catalog(P,S);profiles=[]
 for num in range(4):
  m=blockmask(num);T0=collections.defaultdict(list)
  for p,a,b,r,c in T:
   syn=evalmask(a,m)
   leaf=tuple(locate[O[b[i].bit_length()-1]] if b[i].bit_count()==1 else -1 for i in k)
   tt=(tuple(r[i] for i in k),tuple(c[i] for i in k),leaf,syn,tuple((b[i]&m).bit_count() for i in k))
   T0[tt].append((p,a,b,r,c))
  profiles.append(T0)
 return profiles,tuple(blockmask(i) for i in range(4)),k

def tab(S,a,b,c):
 L0=list(S[a]);L1=list(S[b]);L2=collections.defaultdict(list)
 for v in S[c]:L2[v[3]].append(v)
 out=collections.defaultdict(list)
 maskcols=[((1<<a)-1),((1<<b)-1),((1<<c)-1)]
 for x,y in product(L0,L1):
  w=[i+j for i,j in zip(x[1],y[1])]
  if max(w)>3:continue
  for z in L2[x[3]^y[3]]:
   cw=[i+j for i,j in zip(w,z[1])]
   if min(cw)<1 or max(cw)>3:continue
   groups=(x,y,z);checks=[]
   for i,t in enumerate(cw):
    if t==1:
     h=next(h for h,x0 in enumerate(groups) if x0[1][i]); q=groups[h][2][i]
     assert q>=0
     checks.append(3*h+q)
   if len(checks)!=len(set(checks)):continue
   r=x[0]+y[0]+z[0];u=sum(1<<q for q in checks)
   cross=any(0<sum(e[4][v] for e in groups)<cw[v] for v in range(3))
   out[r,u,cross].append(groups)
 return out

def fore(G):
 H={k:v for k,v in G.items() if k[0][-1] in (0,3)}
 hg=[]
 for (r,m,c),v in H.items():
  # Third row deck pair #2 is complement, which must have load 3 in the lone odd column, 0 elsewhere
  h=[z for z in v if (z[2][0][-1]==3 and z[2][0][0]%2==1) or (z[2][0][-1]==0 and z[2][0][0]%2==0)]
  if h:hg.append(((r,m,c),h))
 return dict(hg)

def census(S):
 ks=sorted(S,key=lambda q:(sum(q[0]),q))
 out=[];cnt=0;depth=0
 def rec(st,k,cap,leaf,cross,odd,seq):
  nonlocal cnt,depth
  cnt+=1;depth=max(depth,k)
  if k==5:
   if odd and cross:out.append(tuple(seq))
   return
  for i in range(st,len(ks)):
   q=ks[i];r,m,c=q
   if sum(r)*(5-k)>sum(cap):break
   if leaf&m:continue
   v=tuple(x-y for x,y in zip(cap,r))
   if min(v)<0:continue
   rec(i,k+1,v,leaf|m,cross or c,odd or r[-1]==3,seq+[i])
 rec(0,0,(3,)*9,0,False,False,[])
 return ks,out,cnt,depth

def exact_case(i,P,Q,lst,raw):
 S=expand(P,C[i]);T,m,J0=mask_catalog(P,S)

 print('loaded',i,len(lst),len(raw),flush=True)
 # Each full local syndrome is an integer in 18 bits. A column block signature
 # is the set of exactly six nonzero and pairwise-distinct physical syndromes.
 set_to_bit={}
 def bit(v):
  if v not in set_to_bit:set_to_bit[v]=1<<len(set_to_bit)
  return set_to_bit[v]
 O={};cart=0;valid=0
 for j,(sig,ss) in sorted(raw.items()):
  rr={}
  for seq in ss:
   a,b,c=[T[m0][x] for m0,x in zip((0,0,2),seq)]
   cart+=len(a)*len(b)*len(c)
   for A,B,C0 in product(a,b,c):
    ab=[x|(y<<6) for x,y in zip(A[2],B[2])]
    co=tuple(x|(y<<12) for x,y in zip(ab,C0[2]))
    if 0 in co or len(set(co))!=6:continue
    valid+=1
    mask=sum(bit(z) for z in co)
    rr.setdefault(mask,(A[0],B[0],C0[0]))
  O[int(j)]=rr
 print('signature enumeration',i,cart,valid,sum(len(v) for v in O.values()),len(set_to_bit),len({j for j,v in O.items() if not v}),flush=True)
 inverse={m.bit_length()-1:x for x,m in set_to_bit.items()}
 O0=orbit(P)[0];key_idx={q:i for i,q in enumerate(O0)}
 jp=[j*6+key_idx[q] for j in range(3) for q in O0 if q<J[q]]
 def qcols(z):
  y=0
  for i,p in enumerate(jp):
   j=(p//6)*6+key_idx[J[O0[p%6]]]
   if ((z>>p)^(z>>j))&1:y|=1<<i
  return y
 def smallrank(C):
  piv=[0]*18;r=0
  for v in C:
   while v:
    d=v.bit_length()-1
    if piv[d]:v^=piv[d]
    else:piv[d]=v;r+=1;break
  return r
 @functools.lru_cache(maxsize=300000)
 def defect(mask):
  z=[]
  while mask:
   v=mask&-mask;mask^=v;z.append(inverse[v.bit_length()-1])
  return (18-smallrank(z),9-smallrank(qcols(x) for x in z))
 toggle_cache={}
 def smaller(arr,mask):
  # Three distinct syndromes summing to zero, not all from the same base:
  # if different bases then at least one appears only once in a triple.
  ints=[]
  for t in arr:
   if t not in toggle_cache:
    zz=[];u=t
    while u:
     h=u&-u;u^=h;zz.append(inverse[h.bit_length()-1])
    toggle_cache[t]=tuple(zz)
   ints.extend(toggle_cache[t])
  mp={z:i//6 for i,z in enumerate(ints)}
  for i,v in enumerate(ints):
   for w in ints[i+1:]:
    t=v^w
    if t in mp and len({mp[v],mp[w],mp[t]})>1:return True
  return False
 h=collections.Counter();factors0=[]; tall=collections.Counter(); total=0;unique=set(); chosen={}; ws=collections.Counter(); survivor={}
 for inds in lst:
  seq=tuple(sorted(inds,key=lambda j:(len(O[j]),j)))
  if not O[seq[0]]:
   h['locally impossible']+=1;continue
  n0=[0]
  def rec(i0,mask,arr):
   if i0==5:
    n0[0]+=1
    u=defect(mask);tall[u]+=1;unique.add(mask)
    tr0=smaller(arr,mask);ws[u,tr0]+=1
    if not tr0:survivor.setdefault(u,(seq[:],arr[:]))
    if u not in chosen:
     A=tr([O[j][m] for j,m in zip(seq,arr)]); assert uv(A,P,Q)==u
     chosen[u]=(A,u)
    return
   j=seq[i0]
   for c in O[j]:
    if c&mask:continue
    if i0 and seq[i0-1]==j and c<arr[-1]:continue
    rec(i0+1,mask|c,arr+[c])
  rec(0,0,[])
  h['feasible tuple' if n0[0] else 'no disjoint signatures']+=1;total+=n0[0]
 print('exact rank',i,h,tall,total,len(unique),defect.cache_info(),flush=True)
 assert total == 48640 and len(unique) == 38272
 assert h == {'locally impossible': 3765, 'feasible tuple': 30}
 assert tall == {(1,1):42560,(2,1):3040,(2,2):3040}
 assert not survivor and all(has_triple for (_,has_triple) in ws)
 print('factor singleton-base triples',i,ws,flush=True)
 for u,(seq,arr) in survivor.items():
  A=tr([O[j][m] for j,m in zip(seq,arr)])
  print('no such triple',i,u,[[x[0] if x else None for x in r] for r in A],flush=True)
 factors0=list(chosen.values()) 
 return factors0


def crossing_exists(G):
 """Complete finite profile screen over five unordered base columns."""
 K=sorted(G,key=lambda x:(sum(x[0]),x))
 @functools.lru_cache(maxsize=None)
 def dfs(st,r,u,depth,cross):
  if depth==5:return cross
  for j in range(st,len(K)):
   w,m,b=K[j]
   if sum(w)*(5-depth)>sum(r):break
   if u&m:continue
   rr=tuple(x-y for x,y in zip(r,w))
   if min(rr)>=0 and dfs(j,rr,u|m,depth+1,cross or b):return True
  return False
 return dfs(0,(3,)*9,0,0,False)

def solve(A,B):
 X,Z=css(A,B);Z=zs(A,B,Z)
 N=(len(A[0])*len(B[0])+len(A)*len(B))*n
 return N,X,Z,rank(X),rank(Z)

def main():
 for P,Q in ((L,R),(R,L)):
  same=collections.Counter(); OO=orbit(Q)
  for o in orbit(P):
   for g in Q:
    if g[o[0]] in o:
     assert tuple(g[q] for q in o) in (tuple(o),tuple(J[q] for q in o))
  for q,r in combinations(range(n),2):
   if not any(q in o and r in o for o in OO): same["separate"]+=1; continue
   vectors={(1<<p[q])^(1<<p[r]) for p in Q}
   same[len(rank(vectors))]+=1
  assert same=={"separate":108,3:9,5:36}
 cases=[x for x in combinations_with_replacement(range(4),3) if 1<=sum(x)<=5]
 assert sum(len(list(combinations(range(9),d))) for d in range(1,6))==381
 assert len(cases)==12
 result=[]
 for i,(P,Q) in enumerate(((L,R),(R,L))):
  S=expand(P,C[i]);assert len(S)==4097
  T,_,_=mask_catalog(P,S)
  survives=[]
  for mask in cases:
   G0=tab(T,*mask)
   if crossing_exists(G0):survives.append(mask)
  assert survives==[(0,0,2)]
  print('axis',i,'12 normalized classes, crossing survives only',survives,flush=True)
  G=fore(tab(T,0,0,2));ks,seqs,steps,_=census(G)
  assert (len(G),len(seqs),steps)==(417,3795,10028)
  raw={j:(ks[j],G[ks[j]]) for seq in seqs for j in seq}
  assert len(raw)==137
  result.append(exact_case(i,P,Q,seqs,raw))
 controls=[]
 for (A,a),(B,b) in product(*result):
  N,X,Z,S,T=solve(A,B);k=N-len(S)-len(T)
  V,W=independent(A,B)
  assert X==V and sorted(Z)==sorted(W)
  assert max(x.bit_count() for x in X+Z)==6
  assert not any((x&z).bit_count()%2 for x in X for z in Z)
  assert 72+row_def(a,b)+row_def(b,a)==k
  x=low(X,Z,N,S,3);z=low(Z,X,N,T,3)
  assert len(x)==len(z)==3
  for v,own,opp in ((x,S,Z),(z,T,X)):
   w=sum(1<<i for i in v)
   assert reduced(w,own) and all((s&w).bit_count()%2==0 for s in opp)
  is_connected=connected(X+Z,N)
  assert not is_connected
  controls.append(dict(u_v_a=a,u_v_b=b,n=N,k=k,d_x=3,d_z=3,connected=is_connected,X_support=x,Z_support=z))
 assert len(controls)==9 and max(c['k'] for c in controls)==104
 print(json.dumps({'verified_controls':controls},sort_keys=True))

if __name__=='__main__':
 main()
