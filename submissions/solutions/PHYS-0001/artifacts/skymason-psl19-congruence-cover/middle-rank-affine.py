"""Exact GF(2) ranks by testing hyperplane quotient fixed spaces of the congruence kernel."""
import json,sys
from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from functools import lru_cache
P=Path(__file__).resolve().parent
def mul(A,B,m):
 a,b,c,d=A;e,f,g,h=B
 return ((a*e+b*g)%m,(a*f+b*h)%m,(c*e+d*g)%m,(c*f+d*h)%m)
def inv(A,m):
 a,b,c,d=A
 return (d,-b%m,-c%m,a)
def minus(A,m):return tuple(-x%m for x in A)
p=19;m=p*p;I=(1,0,0,1)
def norm(A):return min(A,minus(A,m),key=lambda z:tuple(a%p for a in z))
G=sorted({min(g,minus(g,p)) for g in product(range(p),repeat=4) if (g[0]*g[3]-g[1]*g[2])%p==1})
assert len(G)==3420
ids={g:i for i,g in enumerate(G)}
def lift(g):
 a,b,c,d=g
 u=((a*d-b*c)-1)//p
 for i,c in enumerate((d,-c,-b,a)):
  if c%p:
   x=list(g);x[i]+=p*(-u*pow(c,-1,p)%p)
   A=tuple(x);assert (A[0]*A[3]-A[1]*A[2])%m==1
   return A
 raise AssertionError(g)
S=list(map(lift,G))
def line(a):
 w=next(x for x in a if x)
 return tuple(z*pow(w,-1,p)%p for z in a)
lines={line(a) for a in product(range(p),repeat=3) if any(a)}
orbits=[]
while lines:
 u,v,w=min(lines); B=(u,v,w,-u%p)
 orb={line(mul(mul(g,B,p),inv(g,p),p)[:3]) for g in G}
 assert orb<=lines
 lines-=orb
 orbits.append(((2*u%p,w,v),len(orb)))
assert sorted(n for _,n in orbits)==[20,171,190]
V=list(map(int,(Path(sys.argv[1]) if len(sys.argv)>1 else P/'level2.txt').read_text().split()))
assert V[0]==m
rows=[[tuple(V[1+5*(6*r+j):6+5*(6*r+j)]) for j in range(6)] for r in range(16)]
N=p*len(G)
@lru_cache(maxsize=None)
def affine(A):
 P=[];E=[]
 for x in S:
  y=norm(mul(x,A,m))
  j=ids[tuple(t%p for t in y)]
  z=mul(y,inv(S[j],m),m)
  assert tuple(t%p for t in z)==I
  P.append(j)
  E.append(((z[0]-1)//p,z[1]//p,z[2]//p))
 assert len(set(P))==len(G)
 return P,E

def quotient_rank(f):
 @lru_cache(maxsize=None)
 def perm(A):
  P,E=affine(A);out=[]
  for j,(a,b,c) in zip(P,E):
   inc=(f[0]*a+f[1]*b+f[2]*c)%p
   out.extend(j*p+(i+inc)%p for i in range(p))
  return out
 ans=[]
 for s in (0,1):
  C=defaultdict(list)
  for r in range(8):
   for q,*e in rows[s*8+r]:C[q].append((r,tuple(e)))
  D=[];A=defaultdict(list)
  for q,r in sorted(C.items()):
   if len(r)==2:
    (i,g),(j,h)=r;t=mul(g,inv(h,m),m)
    D.append((i,j,t));A[i].append((j,t));A[j].append((i,inv(t,m)))
  paths={0:I};pending=[0]
  for i in pending:
   for j,g in A[i]:
    if j not in paths:paths[j]=mul(paths[i],g,m);pending.append(j)
  assert len(paths)==8
  loop={norm(mul(mul(paths[i],a,m),inv(paths[j],m),m)) for i,j,a in D}-{I}
  edge=[perm(a) for a in sorted(loop)]
  orbs=[-1]*N;sizes=[]
  for i in range(N):
   if orbs[i]>=0:continue
   frontier=[i];orbs[i]=len(sizes)
   for j in frontier:
    for a in edge:
     k=a[j]
     if orbs[k]<0:orbs[k]=orbs[i];frontier.append(k)
   sizes.append(len(frontier))
  piv={}
  for q,rr in sorted(C.items()):
   if len(rr)==2:continue
   imgs=[perm(norm(mul(inv(e,m),inv(paths[r],m),m))) for r,e in rr]
   for xs in zip(*imgs):
    v=0
    for x in xs:v^=1<<orbs[x]
    while v:
     t=v.bit_length()
     if t not in piv:piv[t]=v;break
     v^=piv[t]
    if len(piv)==len(sizes):break
   if len(piv)==len(sizes):break
  ans.append(dict(sector=s,reduced_variables=len(sizes),pivot_count=len(piv),orbit_sizes=dict(sorted(Counter(sizes).items())),rank=8*N-len(sizes)+len(piv)))
 return ans
for f,orb in orbits:
 print(json.dumps(dict(functional=f,conjugate_hyperplanes=orb,quotient_site_count=N,results=quotient_rank(f))),flush=True)
