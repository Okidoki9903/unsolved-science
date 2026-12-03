"""Independently check explicit logical witness records from the bounded pattern screen."""
import collections,json,zipfile,sys
from functools import lru_cache
from pathlib import Path
P=Path(__file__).resolve().parent;I=(1,0,0,1)
def read_inputs():
 with zipfile.ZipFile(P/'checked-cases.zip') as z:
  assert set(z.namelist())=={'finite-records.json','symbolic-records.json'}
  return [json.loads(z.read(i)) for i in ('finite-records.json','symbolic-records.json')]
def inv(w):return tuple(-x for x in reversed(w))
def sr(w):
 z=[]
 for u in w:
  if z and z[-1]==-u:z.pop()
  else:z.append(u)
 return tuple(z)
def sw(w,e):return sr(x for u in w for x in (e[abs(u)] if u>0 else inv(e[abs(u)])))
def symbolic(S):
 for a in S['proofs']:
  t=S['templates'][str(a['trial'])];r=a['sector']
  if a['scope']=='all-lifts-of-free-marked-presentation':
   assert not t['reduced'];V=set(t['active'])
  else:
   assert a['scope']=='chosen-free-retraction';V=set(t['free_pairs'][0])
  e={k:sr(u for u in v if abs(u) in V) for k,v in t['edge_map'].items()}
  assert all(not sw(w,{int(k):v for k,v in e.items()}) for w in t['relations'])
  c=collections.defaultdict(list)
  for m,(j,q) in t['edges'].items():
   if j//8==r:c[q].append((j,e[m]))
  positions={(q,tuple(w)) for q,w in a['witness']}
  assert 0<len(positions)==a['bound']<=5
  x=0;s=collections.Counter()
  for q,g in positions:
   x^=1<<q
   for j,w in c[q]:s[j,sr(g+inv(w))]+=1
  assert all(v%2==0 for v in s.values())
  h={0}
  for j in t['Z' if r==0 else 'X']:h|={v^j for v in h}
  assert x==a['projected_type_mask'] and x not in h
 return dict(sectors=len(S['proofs']),marked_sets=len({q['trial'] for q in S['proofs']}),full_free_marks=len({q['trial'] for q in S['proofs'] if q['scope']=='all-lifts-of-free-marked-presentation'}))
@lru_cache(None)
def group(p):
 def norm(g):
  x=tuple(t%p for t in g);return min(x,tuple(-t%p for t in x))
 @lru_cache(None)
 def mul(a,b):
  x,y,z,w=a; e,f,g,h=b
  return norm((x*e+y*g,x*f+y*h,z*e+w*g,z*f+w*h))
 def inverse(t):return norm((t[3],-t[1],-t[2],t[0]))
 def word(w,a):
  t=I
  for u in w:t=mul(t,a[abs(u)] if u>0 else inverse(a[abs(u)]))
  return t
 U=norm((1,1,0,1));S=norm((0,-1,1,0));ls=[I];pos={I:0}
 for a in ls:
  for b in (S,U):
   c=mul(a,b)
   if c not in pos:pos[c]=len(ls);ls.append(c)
 assert len(ls)==p*(p*p-1)//2
 return ls,pos,mul,inverse,word
def reduce(x,T):
 while x:
  j=x.bit_length()
  if j not in T:return x
  x^=T[j]
 return 0
def shape(t,strict):
 E={int(k):tuple(v) for k,v in t['edges'].items()}
 target={(r,q) for r,h in enumerate(t['X']+t['Z']) for q in range(19) if h>>q&1}
 assert len(E)==96 and set(E.values())==target
 seen=collections.Counter()
 for e,f,g,h in t['relations']:
  assert e>0 and f<0 and g>0 and h<0
  (x,b),(z,q),(z2,u),(x2,v)=E[e],E[-f],E[g],E[-h]
  assert x<8<=z and x==x2 and z==z2 and b==q and u==v and q!=u
  seen[x,z,q]+=1;seen[x,z,u]+=1
 assert seen==collections.Counter((x,z,q) for x in range(8) for z in range(8,16) for q in range(19) if (x,q) in target and (z,q) in target)
 if not strict:return
 for sector in (0,1):
  c=[tuple(r for r in range(8*sector,8*sector+8) if (r,q) in target) for q in range(19)]
  assert len(set(c))==19 and all(len(a) in (2,3) for a in c)
  adj=collections.defaultdict(list);color={}
  for q in c:
   if len(q)==2:
    a,b=q;adj[a].append(b);adj[b].append(a)
  for u in range(8*sector,8*sector+8):
   if u in color:continue
   color[u]=0;ls=[u]
   for a in ls:
    for b in adj[a]:
     if b not in color:color[b]=color[a]^1;ls.append(b)
     else:assert color[a]^color[b]
def finite(D):
 result=collections.Counter()
 for t in D['templates'].values():shape(t,True)
 for p,i,gen,sec,w,kind in D['cases']:
  t=D['templates'][str(i)]
  G,at,mul,inverse,word=group(p);N=len(G)
  f={int(k):tuple(v) for k,v in gen.items()}
  front=[I];seen={I}
  for u in front:
   for v in f.values():
    a=mul(u,v)
    if a not in seen:seen.add(a);front.append(a)
  assert len(seen)==N
  ed={int(k):word(w,f) for k,w in t['edge_map'].items()}
  assert all(word(w,ed)==I for w in t['relations'])
  A=[[] for _ in range(16)];B=collections.defaultdict(list)
  for k,(r,q) in t['edges'].items():
   a=ed[int(k)];A[r].append((q,a))
   if r//8==sec:B[q].append((r,inverse(a)))
  assert all(len(r)==6 and len({q for q,g in r})==6 for r in A)
  syndrome=collections.Counter()
  assert len(w)==len(set(w)) and 0<len(w)<=8
  for x in w:
   assert 0<=x<19*N
   q,g=divmod(x,N)
   for r,a in B[q]:syndrome[r,at[mul(G[g],a)]]+=1
  assert all(h%2==0 for h in syndrome.values())
  K={}
  for r in A[(1-sec)*8:(2-sec)*8]:
   for z in G:
    v=sum(1<<(q*N+at[mul(z,a)]) for q,a in r)
    v=reduce(v,K)
    if v:K[v.bit_length()]=v
  assert reduce(sum(1<<j for j in w),K)
  result[p,kind]+=1
 return {f'PSL(2,{p}) {k}':v for (p,k),v in sorted(result.items())}
F,S=read_inputs()
for t in S['templates'].values():shape(t,False)
out=dict(symbolic=symbolic(S))
if '--symbolic-only' not in sys.argv:out['finite']=finite(F)
print(json.dumps(out,indent=2))
