"""Verify local-support certificates by independent modular arithmetic."""
from collections import Counter
from pathlib import Path
import sys,json
t=list(map(int,Path(sys.argv[1]).read_text().split()));m=t[0]
edges=[[] for _ in range(16)]
adj=[[] for _ in range(19)]
def inv(a,b,c,d):return d,-b,-c,a
for j in range(96):
 b,*g=t[1+5*j:6+5*j];r=j//6
 edges[r].append((b,g));adj[b].append((r,inv(*g)))
def mat(a,b):
 x=((a[0]*b[0]+a[1]*b[2])%m,(a[0]*b[1]+a[1]*b[3])%m,(a[2]*b[0]+a[3]*b[2])%m,(a[2]*b[1]+a[3]*b[3])%m)
 return min(x,tuple(-y%m for y in x))
def unpack(v):
 z=tuple((v>>j)&511 for j in (32,23,14,5))
 assert (z[0]*z[3]-z[1]*z[2])%m==1 and all(x<m for x in z)
 assert z<=tuple(-x%m for x in z)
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
 assert sorted(roots)==list(range(19)) and count==claimed
 print(json.dumps(dict(sector=s,roots=len(roots),nodes=nodes,verified_certificates=count,weights=dict(sorted(weights.items())),product_sizes=dict(sorted(products.items())),modulus=m)))
