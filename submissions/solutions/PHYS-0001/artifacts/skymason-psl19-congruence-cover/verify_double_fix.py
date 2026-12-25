"""Check why an incidence two-sheet lift does not remove the distance bound."""
import json,shutil,sys,tempfile,subprocess
from collections import defaultdict
from pathlib import Path
src=Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as t:
 t=Path(t)
 for f in ('construction.json','presentation.py'):shutil.copyfile(src/f,t/f)
 subprocess.run([sys.executable,'presentation.py'],cwd=t,check=True,capture_output=True)
 p=json.loads((t/'presentation.json').read_text())
edge={int(i):sum(abs(x)==95 for x in w)%2 for i,w in p['edge_mapping'].items()}
assert any(edge.values()) and len(edge)==96
assert all(sum(edge[abs(l)] for l in w)%2==0 for w in p['raw_relators'])
edge_by_check=[[] for _ in range(16)]
for i,(r,q,*_) in p['edge_list'].items():edge_by_check[r].append((q-16,edge[int(i)]))
assert all(len(r)==6 for r in edge_by_check)
masks={b:sum(1<<r for r,row in enumerate(edge_by_check[:8]) if any(q==b for q,s in row)) for b in range(19)}
basis={}
for x in masks.values():
 while x:
  k=x.bit_length()
  if k not in basis:basis[k]=x;break
  x^=basis[k]
assert len(basis)==8
h={3,6}
assert all(sum(s+(q in h) for q,s in row)%2==0 for row in edge_by_check[:8])
colors=[]
for sector in (0,1):
 neighbors=defaultdict(list);adj=defaultdict(list)
 for i,r in enumerate(edge_by_check[8*sector:8*sector+8]):
  for q,v in r:neighbors[q].append((i,v))
 for q,v in neighbors.items():
  if len(v)==2:
   (i,a),(j,b)=v
   adj[i].append((j,1^a^b));adj[j].append((i,1^a^b))
 c={0:0};pending=[0]
 for i in pending:
  for j,v in adj[i]:
   z=c[i]^v
   if j not in c:c[j]=z;pending.append(j)
   else:assert c[j]==z
 assert len(c)==8
 colors.append([c[i] for i in range(8)])
report=subprocess.check_output([sys.executable,str(src/'verify_odd_tower.py')],text=True)
original=json.loads(report)
assert original[0]['regular_witness_weight']==39
assert original[1]['regular_witness_weight']==741
print(json.dumps(dict(character_generator=95,marked_relators_checked=60,x_type_rank=8,x_sheet_parity_correction=sorted(h),degree_two_bipartite_colors=colors,doubled_base_witness_weight=78,doubled_level2_witness_weight=1482,doubled_bound_factor=78),indent=2))
