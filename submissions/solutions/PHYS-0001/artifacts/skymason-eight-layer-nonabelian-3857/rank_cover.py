"""Verify the explicit public cover's GF(2) dimensions and weights."""
import collections,json,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"source"))
from cover_eight import geometry
def check():
 g=geometry(203);n=g.n
 def words(rows): return [sum(1<<q for q in r) for r in rows]
 def rank(rs):
  piv={}
  for x in rs:
   while x:
    k=x.bit_length()
    if k not in piv:
     piv[k]=x;break
    x^=piv[k]
  return len(piv)
 for rows in (g.hx,g.hz):
  assert all(len(set(r))==len(r)==6 and all(0<=q<n for q in r) for r in rows)
 checks=[words(g.hx),words(g.hz)]
 defects=sum((x&z).bit_count()&1 for x in checks[0] for z in checks[1])
 ranks=list(map(rank,checks))
 assert defects==0 and ranks==[1624,1624]
 degree=collections.Counter(q for r in g.hx+g.hz for q in r)
 return dict(n=n,k=n-sum(ranks),max_generator_weight=6,rank_HX=ranks[0],rank_HZ=ranks[1],commutation_violations=defects,max_total_qubit_degree=max(degree.values()))
if __name__=="__main__": print(json.dumps(check(),indent=2))
