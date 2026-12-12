"""Audit the existing extraction calendar by relative group element, not by physical wire."""
import sys,json
from pathlib import Path
from collections import Counter
path=Path(__file__).resolve().parent
z=list(map(int,Path(sys.argv[1] if len(sys.argv)>1 else path/'level2-incidences.txt').read_text().split()))
cal=json.loads(Path(sys.argv[2] if len(sys.argv)>2 else path/'calendar_8.json').read_text())['calendar']
m=z[0];group_order=(19*(19**2-1)//2)*(m//19)**3
assert m in (19,361)
def rel(a,b):
 a,c,e,g=a; i,j,k,l=b
 h=((a*l-c*k)%m,(-a*j+c*i)%m,(e*l-g*k)%m,(-e*j+g*i)%m)
 return min(h,tuple(-x%m for x in h))
hooks=[[] for _ in range(19)]
for r,ts in enumerate(cal):
 assert sorted(ts)==list(range(1,9))
 data=sorted(ts[:6])
 assert ts[6]<data[1] and ts[7]>data[4]
 for i,slot in enumerate(ts[:6]):
  j=1+5*(6*r+i);b,*g=z[j:j+5]
  hooks[b].append((r,slot,g))
n=Counter();cross=Counter()
for conn in hooks:
 slots=[t for _,t,_ in conn]
 assert len(set(slots))==len(slots)
 for row_x,t,a in conn:
  if row_x>=8:continue
  for row_z,u,b in conn:
   if row_z<8:continue
   key=(row_x,row_z,rel(a,b));n[key]+=1;cross[key]+=int(t<u)
assert all(not (v%2) for v in n.values())
assert all(not (v%2) for v in cross.values())
print(json.dumps(dict(modulus=m,group_order=group_order,physical_qubits=19*group_order,weight=6,relative_overlap_orbits=len(n),checked_measuring_parities=len(n)*group_order,entangling_gates_per_layer=16*group_order,modeled_data_idles_four_rounds=4*(10*19-6*16)*group_order,layers=8),sort_keys=True))
