"""Verify the fixed modular voltages and permanent logical pair, with no dependencies."""
import json,collections
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def read(s):return json.loads((ROOT/s).read_text())
d=read("construction.json")
E={int(i):tuple(w) for i,w in read("modular-edge-words.json").items()}
W=read("persistent-witness.json")
def inv(w):return tuple(1 if a==1 else 5-a for a in w[::-1])
def prod(a,b):
 a=list(a)
 for x in b:
  assert x in (1,2,3)
  if a and (a[-1]==1)==(x==1):
   v=a.pop()
   if x!=1:
    t=(v+x-2)%3
    if t:a.append(t+1)
  else:a.append(x)
 return tuple(a)
X,Z=(d["checks"][s] for s in ("X","Z"))
q,m,t=(d[s] for s in ("q","m","multiplier"))
def finite_mul(a,b):return ((a[0]+pow(t,a[1],q)*b[0])%q,(a[1]+b[1])%m)
def finite_inv(a):return ((-pow(t,-a[1]%m,q)*a[0])%q,-a[1]%m)
table={}; ledger=[]
for i,row in enumerate(X+Z):
 assert len(row)==6 and len({u for u,*_ in row})==6
 table[i]={}
 for u,a,b in row:
  ledger.append((i,16+u))
  table[i][u]=((a,b),E[len(ledger)])
assert len(ledger)==96 and len(table)==16
relations=[]
for i in range(8):
 for j in range(8,16):
  pairs=collections.defaultdict(list)
  for u in sorted(table[i].keys() & table[j].keys()):
   (a,e),(b,f)=table[i][u],table[j][u]
   pairs[finite_mul(a,finite_inv(b))].append(prod(e,inv(f)))
  for w in pairs.values():
   assert len(w)==2 and w[0]==w[1]
   relations.append(w)
assert len(relations)==60
neighbors=collections.defaultdict(list)
for k,(i,j) in enumerate(ledger,1):
 neighbors[i].append((j,k)); neighbors[j].append((i,k))
vis={0}; todo=[0]; tree=[]
for i in todo:
 for j,k in neighbors[i]:
  if j in vis:continue
  vis.add(j);todo.append(j);tree.append(k)
assert len(tree)==34 and len(vis)==35 and all(not E[k] for k in tree)
assert E[71]==(2,) and E[95]==(1,)
supports={s:[(b,tuple(w)) for b,w in W[s]] for s in ("X","Z")}
for s,v in supports.items():
 assert len(set(v))==len(v) and len({k for k,w in v})==len(v)
 syndrome=set()
 checks=range(8,16) if s=="X" else range(8)
 for b,w in v:
  for c in checks:
   if b not in table[c]:continue
   e=table[c][b][1]; hit=(c,prod(w,inv(e)))
   if hit in syndrome:syndrome.remove(hit)
   else:syndrome.add(hit)
 assert not syndrome
common=set(k for k,w in supports["X"])&set(k for k,w in supports["Z"])
assert common=={12} and len(set(supports["X"])&set(supports["Z"]))==1
assert len(supports["Z"])==4 and len(supports["X"])==7
print(json.dumps(dict(base_vertices=35,incidences=96,checks=16,qubits_per_fiber=19,paired_relations=60,tree_edges=34,Z_logical_weight=4,X_logical_weight=7,common_qubit_block=12),indent=2))
