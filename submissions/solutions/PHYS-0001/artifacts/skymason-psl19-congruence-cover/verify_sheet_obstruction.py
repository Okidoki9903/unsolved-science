"""Exact replay for type-dependent auxiliary cover obstruction examples."""
from itertools import product
from pathlib import Path
import json,shutil,subprocess,sys,tempfile
P=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as d:
 d=Path(d)
 for name in ('construction.json','presentation.py'):shutil.copyfile(P/name,d/name)
 subprocess.run((sys.executable,'presentation.py'),cwd=d,check=True,capture_output=True)
 T=json.loads((d/'presentation.json').read_text())
N=T['active'];assert N==[71,88,93,95]
E={int(k):(r,q-16) for k,(r,q,*_) in T['edge_list'].items()}
by={v:k for k,v in E.items()}
def sums(w):
 return [w.count(i)-w.count(-i) for i in N]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
rel=[sums(t) for t in T['remaining_relators']]
w=[]
for a,b,q in json.loads((P/'odd-tower-walk.json').read_text())['walk']:
 w+=T['edge_mapping'][str(by[8+a,q])]
 w+=[-x for x in reversed(T['edge_mapping'][str(by[8+b,q])])]
walk=sums(w)
d=(1,-2,-2,-3)
assert all(dot(t,d)==0 for t in rel) and dot(walk,d)==0
assert d[0]==1
M=[sum(1<<q for i,q in E.values() if i==r) for r in range(8)]
minor=[0,1,2,3,4,6,7,9]
piv=set()
for row in M:
 z=sum(((row>>j)&1)<<k for k,j in enumerate(minor))
 while z:
  j=z.bit_length()-1
  prev=next((p for p in piv if p.bit_length()-1==j),None)
  if prev is None:piv.add(z);break
  z^=prev
assert len(piv)==8 and all(row.bit_count()==6 for row in M)
# A concrete exact solve, independent of the augmentation proof.
def solve(A):
 p={}
 for z,b in A:
  while z:
   j=z.bit_length()-1
   if j not in p:p[j]=(z,b);break
   x,y=p[j];z^=x;b^=y
  if not z:assert not b
 h=0
 for j,(z,b) in sorted(p.items()):
  if ((z&h).bit_count()%2)^b:h|=1<<j
 assert all((z&h).bit_count()%2==b for z,b in A)
 return h,len(p)
def muldi(k):
 def op(x,y):
  a,b=x%k,x//k;c,d=y%k,y//k
  return ((a+(-1 if b else 1)*c)%k)+k*(b^d)
 return op
def actions(m,op,images,size=None):
 def ev(word,gens):
  out=0
  for v in word:
   a=gens[abs(v)];out=op(out,a if v>0 else inverse[a])
  return out
 inverse=[next(j for j in range(m) if op(i,j)==0 and op(j,i)==0) for i in range(m)]
 I=dict(zip(N,images))
 for w in T['remaining_relators']:
  if ev(w,I)!=0:return None
 values={int(k):ev(word,I) for k,word in T['edge_mapping'].items()}
 assert all(ev(word,values)==0 for word in T['raw_relators'])
 group=[0];seen={0}
 for g in group:
  for v in images:
   y=op(g,v)
   if y not in seen:seen.add(y);group.append(y)
 if len(seen)!=m:return None
 A=[]
 for r in range(8):
  for g in range(m):
   z=0
   for k,(a,q) in E.items():
    if a==r:z^=1<<(q*m+op(g,values[k]))
   A.append((z,0))
 for q in range(19):A.append((((1<<m)-1)<<(q*m),1))
 h,rk=solve(A)
 return dict(sheets=m,generators=images,equations=len(A),rank=rk,verified_relators=len(T['raw_relators']),odd_sheet_sums=19,certificate_hex=hex(h))
reports=[]
for m in (2,3,5,8,12,32):
 r=actions(m,lambda a,b:(a+b)%m,[z%m for z in (0,2,4,5)])
 assert r;reports.append(dict(group=f'C{m}',**r))
for k in (3,4):
 rand=muldi(k)
 r=next((r for img in product(range(2*k),repeat=4) if (r:=actions(2*k,rand,list(img))) is not None),None)
 assert r;reports.append(dict(group=f'D{2*k}',**r))
print(json.dumps(dict(active_generators=N,minor=minor,relator_exponent_sums=rel,walk_exponent_sum=walk,primitive_zero_voltage_character=d,examples=reports),indent=2))
