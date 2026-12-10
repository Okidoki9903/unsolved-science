import json,itertools,collections,time,random
def vec(a):return sum(1<<i for i in a)
def ids(v):
 while v:
  t=v&-v;v^=t;yield t.bit_length()-1
def echelon(rows):
 p={}
 for x in rows:
  while x:
   i=x.bit_length()-1
   if i not in p:p[i]=x;break
   x^=p[i]
 return p
def systematic(R,order):
 W=R.copy(); p=[]; r=0
 for j in order:
  i=next((i for i in range(r,len(W)) if W[i]>>j&1),None)
  if i is None:continue
  W[r],W[i]=W[i],W[r]
  for i in range(len(W)):
   if i!=r and W[i]>>j&1:W[i]^=W[r]
  r+=1;p.append(j)
 assert all(not x for x in W[r:])
 return W[:r],p
def enumerate_small(S,n,w):
 r=len(echelon(S));rng=random.Random(42)
 for _ in range(100):
  col=list(range(n));rng.shuffle(col)
  R,P=systematic(S,col)
  assert len(R)==r
  masked=[v&~vec(P) for v in S]
  S2,J=systematic(masked,[j for j in range(n) if j not in P])
  if len(J)==r:break
 else: raise ValueError("No disjoint information-set proof found")
 assert not(set(P)&set(J))
 SS,Q=systematic(S,J)
 assert Q==J and len(SS)==r
 out=set()
 for rows,p in ((R,P),(SS,J)):
  mask=vec(p);assert [x&mask for x in rows]==[1<<j for j in p]
  for j in range(1,w//2+1):
   for t in itertools.combinations(rows,j):
    x=0
    for y in t:x^=y
    if x.bit_count()<=w:out.add(x)
 return out
if __name__=='__main__':
 for f in ['176-48','184-50']:
  d=json.load(open(f+'-10.json'))
  for tag,raw in d['checks'].items():
   S=list(map(vec,raw));t=time.monotonic()
   found=enumerate_small(S,d['n'],10)
   print(f,tag,time.monotonic()-t,len(found),collections.Counter(v.bit_count() for v in found),len(found-set(S)),flush=True)
