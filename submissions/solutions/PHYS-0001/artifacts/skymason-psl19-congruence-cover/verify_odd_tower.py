"""Verify the odd-cycle witness and its congruence obstruction from archived inputs."""
import json,shutil,tempfile,subprocess,sys
from collections import Counter,defaultdict
from pathlib import Path
src=Path(__file__).resolve().parent
I=(1,0,0,1)
def multiply(a,b,m):
 return tuple(sum(a[2*r+k]*b[2*k+c] for k in (0,1))%m for r in (0,1) for c in (0,1))
def opposite(a,m):return tuple(-x%m for x in a)
def inv(a,m):return (a[3],-a[1]%m,-a[2]%m,a[0])
def std(a,m):return min(a,opposite(a,m))
def power(a,k,m):
 z=I
 while k:
  if k&1:z=multiply(z,a,m)
  a=multiply(a,a,m);k//=2
 return z
def word(w,g,m):
 x=I
 for i in w:
  b=g[abs(i)];x=multiply(x,b if i>0 else inv(b,m),m)
 return x
def middle_key(x):
 # Select the lift with lexicographically least mod-19 reduction.
 a,b,c,d=min((x,opposite(x,361)),key=lambda y:tuple(z%19 for z in y))
 i,j=(-(a//19),-(b//19))
 u,v=(i*d-j*c)%19,(j*a-i*b)%19
 y=multiply((1+19*u,19*v,0,(1-19*u)%361),(a,b,c,d),361)
 assert y[:2]==(a%19,b%19)
 return y
with tempfile.TemporaryDirectory() as tmp:
 for f in ('construction.json','presentation.py'):shutil.copyfile(src/f,Path(tmp)/f)
 subprocess.run([sys.executable,'presentation.py'],cwd=tmp,capture_output=True,check=True)
 data=json.loads((Path(tmp)/'presentation.json').read_text())
evidence=json.loads((src/'odd-tower-walk.json').read_text());trail=evidence['walk']
assert len(trail)==39 and trail[0][0]==trail[-1][1]==0
assert all(x[1]==y[0] for x,y in zip(trail,trail[1:]))
names=data['active']
line=next(l for l in (src/'PSL19.txt').read_text().splitlines() if l.startswith('ONTO'))
v=list(map(int,line.split()[1:17]))
bases=[(19,dict(zip(names,[tuple(v[i:i+4]) for i in range(0,16,4)])))]
for item in json.loads((src/'candidate-19-1-congruence-lifts.json').read_text()):
 bases.append((item['mod'],dict(zip(names,map(tuple,item['ordered_generator_images'])))))
report=[]
for r,(m,g) in enumerate(bases,1):
 assert m==19**r
 assert all(multiply(a,inv(a,m),m)==I for a in g.values())
 edges={int(k):word(w,g,m) for k,w in data['edge_mapping'].items()}
 assert len(data['raw_relators'])==60 and all(std(word(t,edges,m),m)==I for t in data['raw_relators'])
 incidence=defaultdict(dict)
 for k,(u,v,*_) in data['edge_list'].items():
  if u>=8:
   assert u-8 not in incidence[v-16]
   incidence[v-16][u-8]=edges[int(k)]
 hol=I
 for a,b,q in trail:
  assert set(incidence[q])=={a,b}
  hol=multiply(hol,multiply(incidence[q][a],inv(incidence[q][b],m),m),m)
 assert tuple(v%19 for v in hol) in (I,opposite(I,19))
 if hol[0]%19==18:hol=opposite(hol,m)
 t=19**(r-1)
 assert power(hol,t,m)==I
 if r>1:assert power(hol,t//19,m)!=I
 results=dict(exponent=r,modulus=m,group_order_of_voltage=t,certified_upper_weight=39*t)
 if r<=2:
  def support(n,origin,canonical):
   cur=canonical(origin);sites=Counter()
   for a,b,q in trail*n:
    y=multiply(cur,incidence[q][a],m)
    sites[q,canonical(y)]+=1
    cur=canonical(multiply(y,inv(incidence[q][b],m),m))
   assert canonical(cur)==canonical(origin)
   sites=[(q,g) for (q,g),v in sites.items() if v%2]
   parity=Counter((i,canonical(multiply(s,inv(l,m),m))) for q,s in sites for i,l in incidence[q].items())
   assert not any(v%2 for v in parity.values())
   assert len(sites)==39*n and len(sites)%2
   return len(sites)
  results['regular_witness_weight']=support(t,I,lambda a:std(a,m))
  if r==2:
   results['middle_witness_weight']=support(1,(1,0,4,1),middle_key)
 report.append(results)
print(json.dumps(report,indent=2))
