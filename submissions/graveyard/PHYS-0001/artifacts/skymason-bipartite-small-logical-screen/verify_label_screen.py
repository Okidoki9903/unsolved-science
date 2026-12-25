"""Replay label-independent short logicals for the archived marked CSS patterns."""
from pathlib import Path
import argparse,collections,itertools,json,zipfile
P=Path(__file__).resolve().parent
def red(w,cyclic=False):
 z=[]
 for t in w:
  if z and z[-1]==-t:z.pop()
  else:z.append(t)
 if cyclic:
  a,b=0,len(z)
  while b-a>1 and z[a]==-z[b-1]:a+=1;b-=1
  z=z[a:b]
 return tuple(z)
def inv(w):return tuple(-v for v in reversed(w))
def check_transform(t):
 """Replay every single-occurrence substitution, including constrained presentations."""
 tree=set(t['tree'])
 assert len(tree)==34
 G=collections.defaultdict(list);edges={int(i):v for i,v in t['edges'].items()}
 for k in tree:
  a,b=edges[k];b+=16;G[a].append(b);G[b].append(a)
 visited={0};q=[0]
 for a in q:
  for b in G[a]:
   if b not in visited:q.append(b);visited.add(b)
 assert len(visited)==35
 target={(r,q) for r,w in enumerate(t['X']+t['Z']) for q in range(19) if w>>q&1}
 assert len(edges)==96 and set(map(tuple,edges.values()))==target
 covered=collections.Counter()
 for i,j,k,l in t['relations']:
  assert i>0 and j<0 and k>0 and l<0
  (r,a),(s,b),(s1,c),(r1,d)=edges[i],edges[-j],edges[k],edges[-l]
  assert r<8<=s and r==r1 and s==s1 and a==b and c==d and a!=c
  covered[r,s,a]+=1;covered[r,s,c]+=1
 assert covered==collections.Counter((r,s,q) for r in range(8) for s in range(8,16) for q in range(19) if (r,q) in target and (s,q) in target)
 active=set(map(int,t['edges']))-tree
 H=[red((v for v in r if abs(v) in active),True) for r in t['relations']]
 W={int(e):((int(e),) if int(e) in active else ()) for e in t['edges']}
 while True:
  H=list(dict.fromkeys(w for w in H if w))
  counts=collections.Counter(abs(u) for w in H for u in w)
  steps=[]
  for j,w in enumerate(H):
   c=collections.Counter(map(abs,w))
   for i,u in enumerate(w):
    k=abs(u)
    if c[k]!=1:continue
    z=w[i+1:]+w[:i];z=inv(z) if u>0 else z
    steps.append(((counts[k]-1)*max(0,len(z)-1),len(z),k,j,z))
  if not steps:break
  a,b,g,j,z=min(steps)
  active.remove(g);v=inv(z)
  def sub(w,cyc=False):
   return red((i for u in w for i in (z if u==g else v if u==-g else (u,))),cyc)
  H=[sub(w,True) if g in w or -g in w else w for i,w in enumerate(H) if i!=j]
  W={k:sub(w) if g in w or -g in w else w for k,w in W.items()}
 assert active==set(t['active'])
 assert H==[tuple(w) for w in t['reduced']]
 assert W=={int(k):tuple(w) for k,w in t['edge_map'].items()}
 return W
def spans(rows):
 S={0}
 for a in rows:S|={x^a for x in S}
 return S
def marked(t):
 E=check_transform(t)
 by=[collections.defaultdict(list),collections.defaultdict(list)]
 for k,(r,b) in t['edges'].items():by[r//8][b].append((r,E[int(k)]))
 return by
def tree_positions(L):
 """For any pair equation sets, propagate once and check all edges separately."""
 C=collections.defaultdict(list)
 for i,v,j,w in L:
  a=red(inv(v)+w)
  C[i].append((j,a));C[j].append((i,inv(a)))
 pos={};defects=[]
 for i in C:
  if i in pos:continue
  pos[i]=();front=[i]
  for u in front:
   for v,w in C[u]:
    h=red(pos[u]+w)
    if v not in pos:front.append(v);pos[v]=h
    else: defects.append(red(inv(pos[v])+h))
 return pos,defects
def cert(t,s,cols,pos):
 """Directly verify the free words and the projected nonstabilizer independently."""
 f=marked(t)[s];x=0;hits=collections.Counter()
 sites=set()
 for q,w in zip(cols,pos):
  item=(q,tuple(w));x^=1<<q
  if item in sites:sites.remove(item)
  else:sites.add(item)
 for q,w in sites:
  for r,v in f[q]:hits[r,red(w+inv(v))]+=1
 assert all(v%2==0 for v in hits.values())
 assert x not in spans(t['Z' if s==0 else 'X'])
 return len(sites),x
def matchings(v):
 if not v:
  yield []
  return
 a=v[0]
 for j in range(1,len(v)):
  for ls in matchings(v[1:j]+v[j+1:]):
   yield [(*a,*v[j])]+ls
def kernel(H):
 basis={};ker=[]
 for j in range(19):
  u=sum((1<<i) for i,q in enumerate(H) if q>>j&1)
  v=1<<j
  while u:
   k=u.bit_length()
   if k not in basis:
    basis[k]=(u,v);break
   a,b=basis[k];u^=a;v^=b
  if not u:ker.append(v)
 V=[0]
 for a in ker:V+=[b^a for b in V]
 assert len(V)==len(set(V))
 return V
def translate(lists,n):
 def scan(z,A,B):
  if z==len(lists):return B
  for m in lists[z]:
   c=A[:];v=B[:];good=True
   for i,d,j,e in m:
    x=red(v[i]+inv(d)+e)
    if c[i]==c[j]:
     if x!=v[j]:good=False;break
    else:
     w=red(x+inv(v[j]));src=c[j];dst=c[i]
     for p in range(n):
      if c[p]==src:c[p]=dst;v[p]=red(w+v[p])
   if good:
    out=scan(z+1,c,v)
    if out is not None:return out
  return None
 return scan(0,list(range(n)),[()]*n)
def run(t,cap):
 R=marked(t)
 cut=[]
 for s in (0,1):
  H=t['X' if s==0 else 'Z'];other=spans(t['Z' if s==0 else 'X'])
  qlist=sorted((w for w in kernel(H) if 3<=w.bit_count()<=cap and w not in other),key=lambda w:(w.bit_count(),w))
  for x in qlist:
   Q=[j for j in range(19) if x>>j&1]
   groups=collections.defaultdict(list)
   for i,q in enumerate(Q):
    for r,w in R[s][q]:groups[r].append((i,w))
   assert all(len(v)%2==0 for v in groups.values())
   L=[list(matchings(v)) for v in sorted(groups.values(),key=len)]
   z=translate(L,len(Q))
   if z is not None:
    assert cert(t,s,Q,z)==(len(Q),x)
    cut.append(dict(trial=t['trial'],sector=s,columns=Q,words=z));break
 return cut

def main():
 p=argparse.ArgumentParser()
 p.add_argument('--reproduce-search',action='store_true')
 a=p.parse_args()
 with zipfile.ZipFile(P/'checked-cases.zip') as z:finite=json.loads(z.read('finite-records.json'))['templates']
 with zipfile.ZipFile(P/'label-screen-inputs.zip') as z:data=json.loads(z.read('marks.json'))
 T={str(x['trial']):x for x in data}
 assert len(T)==len(data)==833 and len(finite)==381
 assert all(T[k]==v for k,v in finite.items())
 receipt=json.loads((P/'label-screen-receipts.json').read_text())
 by={}
 for w in receipt['certificates']:
  k=str(w['trial']);assert k not in by and k in T
  got,projected=cert(T[k],w['sector'],w['columns'],w['words'])
  assert 3<=got==len(w['columns'])<=8
  assert len(set(w['columns']))==len(w['columns'])
  by[k]=got
 assert set(T)-set(by)=={'157','714'}
 if a.reproduce_search:
  ans={}
  for k,t in T.items():
   W=run(t,8)
   if W:ans[k]=min(len(z['columns']) for z in W)
  assert ans==by
 for w in receipt['repeated_type_certificates']:
  k=str(w['trial']);assert k not in by and k in T
  n,z=cert(T[k],w['sector'],w['columns'],w['words'])
  assert 3<=n==w['weight']<=8 and len(set(w['columns']))<len(w['columns'])
  by[k]=n
 assert set(T)-set(by)=={'714'}
 print(json.dumps(dict(marks=len(T),all_archived_finite_marks_ruled_out=sum(x in by for x in finite),archived_finite_marks=len(finite),universal_bounds=len(by),repeated_type_certificates=len(receipt['repeated_type_certificates']),by_weight=dict(sorted(collections.Counter(by.values()).items())),unresolved=sorted(set(T)-set(by))),indent=2)
 )
if __name__=='__main__':main()
