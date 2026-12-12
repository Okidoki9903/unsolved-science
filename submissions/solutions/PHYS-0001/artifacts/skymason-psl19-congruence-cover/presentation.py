"""Generate the marked voltage presentation of the published 3857-qubit seed."""
import collections,itertools,json
from pathlib import Path
d=json.loads(Path("construction.json").read_text())
x,z=(d["checks"][s] for s in ("X","Z"))
q,m,t=(d[k] for k in ("q","m","multiplier"))
e={}; neigh=collections.defaultdict(list)
for i,r in enumerate(x+z):
 for (u,a,b) in r:
  key=len(e)+1
  e[key]=(i,u+16,a,b)
  neigh[i].append((u+16,key));neigh[u+16].append((i,-key))
def mul(g,h):return ((g[0]+pow(t,g[1],q)*h[0])%q,(g[1]+h[1])%m)
def inv(g):return ((-pow(t,-g[1]%m,q)*g[0])%q,-g[1]%m)
def red(w,circ=False):
 a=[]
 for v in w:
  if v==0: continue
  if a and a[-1]==-v:a.pop()
  else:a.append(v)
 if circ:
  while len(a)>1 and a[0]==-a[-1]:a=a[1:-1]
 return tuple(a)
def minus(w):return tuple(-v for v in w[::-1])
pot={0:(0,0)};seen=[0];tree=set()
for v in seen:
 for u,g in neigh[v]:
  if u in pot:continue
  seen.append(u);tree.add(abs(g));p=e[abs(g)][2:];pot[u]=mul(pot[v],p if g>0 else inv(p))
assert len(pot)==35 and len(tree)==34
tokens={(i,u-16):key for key,(i,u,*_) in e.items()}
r0=[]
for i,xr in enumerate(x):
 xm={u:(a,b) for u,a,b in xr}
 for j,zr in enumerate(z,8):
  groups=collections.defaultdict(list)
  for u,a,b in zr:
   if u in xm:groups[mul(xm[u],inv((a,b)))].append(u)
  for cells in groups.values():
   assert len(cells)==2
   c,d0=cells
   r0.append((tokens[i,c],-tokens[j,c],tokens[j,d0],-tokens[i,d0]))
gau={k:mul(mul(pot[i],(a,b)),inv(pot[u])) for k,(i,u,a,b) in e.items()}
assert all(gau[k]==(0,0) for k in tree)
def evaluate(w,mapping,product=mul,inverse=inv,unit=(0,0)):
 result=unit
 for v in w:
  p=mapping[abs(v)];result=product(result,p if v>0 else inverse(p))
 return result
assert all(evaluate(w,gau)==(0,0) for w in r0)
orbit=[(0,0)];found=set(orbit)
for a in orbit:
 for b in set(gau.values()):
  c=mul(a,b)
  if c not in found:found.add(c);orbit.append(c)
assert len(orbit)==203
active=set(e)-tree; rel=[red((v for v in w if abs(v) not in tree),True) for w in r0]
mapping={i:() if i in tree else (i,) for i in e}
def subst(w,k,expr,circ=False):
 return red((y for v in w for y in (expr if v==k else minus(expr) if v==-k else (v,))),circ)
trace=[]
while True:
 rel=list(dict.fromkeys(w for w in rel if w))
 options=[]
 for i,w in enumerate(rel):
  one=collections.Counter(map(abs,w))
  for j,v in enumerate(w):
   k=abs(v)
   if one[k]==1:
    U=w[j+1:]+w[:j];expr=minus(U) if v>0 else U
    overhead=sum(sum(abs(c)==k for c in w0) for w0 in rel)*max(0,len(expr)-1)
    options.append((overhead,len(expr),k,i,expr))
 if not options:break
 _,_,k,i,expr=min(options);active.remove(k)
 trace.append({"eliminate":k,"via":rel[i],"substitute":expr})
 rel=[subst(w,k,expr,True) for j,w in enumerate(rel) if i!=j]
 mapping={j:subst(w,k,expr) for j,w in mapping.items()}
assert set().union(*(set(map(abs,w)) for w in rel)).issubset(active)
assert all(set(map(abs,w)).issubset(active) for w in mapping.values())
def fw(lookup,w):return red(v for t in w for v in (lookup[abs(t)] if t>0 else minus(lookup[abs(t)])))
pairs=[]
for i,j in itertools.combinations(sorted(active),2):
 f={v:(1,) if v==i else (2,) if v==j else () for v in active}
 ed={l:fw(f,w) for l,w in mapping.items()}
 if all(not fw(ed,r) for r in r0) and ed[i]==(1,) and ed[j]==(2,):pairs.append((i,j))
report=dict(tree=sorted(tree),raw_relators=r0,generator_count=96-len(tree),relator_count=len(r0),trace=trace,active=sorted(active),remaining_relators=rel,edge_mapping=mapping,edge_list=e,free_pair_retractions=pairs)
Path('presentation.json').write_text(json.dumps(report,indent=2)+'\n')
print('raw',96-len(tree),len(r0),'simplified',len(active),len(rel),'active',sorted(active),'remaining',rel,'free-pair retractions',pairs)
