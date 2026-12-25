"""Verify local-support certificates by independent modular arithmetic."""
from collections import Counter
from pathlib import Path
from functools import lru_cache
import sys,json
t=list(map(int,Path(sys.argv[1]).read_text().split()));m=t[0]
edges=[[] for _ in range(16)]
adj=[[] for _ in range(19)]
def inv(a,b,c,d):return d,-b,-c,a
for j in range(96):
 b,*g=t[1+5*j:6+5*j];r=j//6
 edges[r].append((b,tuple(g)));adj[b].append((r,inv(*g)))
def canonical_coset(x):
 a,b,c,d=min((x,tuple(-v%m for v in x)),key=lambda v:tuple(y%19 for y in v))
 want_a,want_b=a%19,b%19
 i,j=(want_a-a)//19,(want_b-b)//19
 u=(i*d-j*c)%19
 v=(j*a-i*b)%19
 y=((a+19*(u*a+v*c))%m,(b+19*(u*b+v*d))%m,((1-19*u)*c)%m,((1-19*u)*d)%m)
 assert y[:2]==(want_a,want_b)
 return y
@lru_cache(maxsize=500000)
def mat(a,b):
 x=((a[0]*b[0]+a[1]*b[2])%m,(a[0]*b[1]+a[1]*b[3])%m,(a[2]*b[0]+a[3]*b[2])%m,(a[2]*b[1]+a[3]*b[3])%m)
 return canonical_coset(x)
@lru_cache(maxsize=500000)
def unpack(v):
 z=tuple((v>>j)&511 for j in (32,23,14,5))
 assert (z[0]*z[3]-z[1]*z[2])%m==1 and all(x<m for x in z)
 assert z==canonical_coset(z)
 return v%32,z
for s in (0,1):
 files=[Path(f) for f in sys.argv[2:] if f'-s{s}-' in f]
 count=0;claimed=0;roots=[];nodes=0;weights=Counter();products=Counter()
 for f in files:
  for l in f.read_text().splitlines():
   if l.startswith('CERT '):
    lhs,rhs=l[5:].split(' /'); q=list(map(unpack,map(int,lhs.split())));r=list(map(unpack,map(int,rhs.split())))
    assert len(set(q))==len(q) and len(set(r))==len(r) and all(j//8==1-s for j,_ in r)
    a=Counter((b,mat(g,e)) for j,g in r for b,e in edges[j]);a={p for p,v in a.items() if v%2}
    assert a==set(q)
    a=Counter((j,mat(g,e)) for b,g in q for j,e in adj[b] if j//8==s)
    assert all(v%2==0 for v in a.values())
    count+=1;weights[len(q)]+=1;products[len(r)]+=1
   elif l.startswith('root '):
    p=l.split()
    assert p[-1]=='EXHAUSTED'
    roots.append(int(p[1]));nodes+=int(p[3]);claimed+=int(p[5])
   else:raise RuntimeError(l)
 assert sorted(roots)==[i for i in range(19) for _ in range(20)] and count==claimed
 print(json.dumps(dict(sector=s,roots=len(roots),nodes=nodes,verified_certificates=count,weights=dict(sorted(weights.items())),product_sizes=dict(sorted(products.items())),modulus=m)))
