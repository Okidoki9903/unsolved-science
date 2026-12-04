from itertools import combinations
from pathlib import Path
import hashlib,json,os
I=Path(os.environ.get('CPM_INPUTS',str(Path(__file__).resolve().parent)))
SHA={'348-58-11':'380626be2703570aee0924ffec580efa5eb68e0e1a8aab75448165d0a36c9409','372-62-11':'f841dc2d5110a0174420766d929b9eaa5c4984d2175160e05a9be23837ae7458'}
def template(name):
 raw=(I/f'{name}.json').read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA[name]
 d=json.loads(raw);P=d['n']//12
 N=d['n'];S=[d['checks'][s] for s in ('X','Z')]
 G=[];byrow=[];matches=[];gateidx={}
 for s,rows in enumerate(S):
  for o in range(len(rows)//P):
   local=[]
   for qi in sorted(rows[o*P]):
    j,g=divmod(qi,P)
    i=len(G);G.append((s,o,j,g));gateidx[(s,o,j)]=i;local.append(i)
   assert len(local)==6 and len({G[i][2] for i in local})==6
   for q in range(P):
    assert set(rows[o*P+q])=={j*P+(g+q)%P for _,_,j,g in (G[i] for i in local)}
   byrow.append(local)
 for o in range(len(S[0])//P):
  for w in range(len(S[1])//P):
   for k in range(P):
    m=[]
    for j in range(12):
     i=gateidx.get((0,o,j));l=gateidx.get((1,w,j))
     if i is not None and l is not None and (G[i][3]-G[l][3])%P==k:m.append((i,l))
    if m:
     assert len(m)%2==0;matches.append(m)
 col=[list(combinations([i for i,(_,_,j,_) in enumerate(G) if j==q],2)) for q in range(12)]
 return d,G,byrow,[e for p in col for e in p],matches

if __name__=='__main__':
 for name in ('348-58-11','372-62-11'):
  _,G,rows,col,par=template(name)
  with open(name+'.model','w') as w:
   print(len(rows),len(col),len(par),file=w)
   for x in rows+col:print(*x,file=w)
   for q in par:print(len(q),*(j for p in q for j in p),file=w)
