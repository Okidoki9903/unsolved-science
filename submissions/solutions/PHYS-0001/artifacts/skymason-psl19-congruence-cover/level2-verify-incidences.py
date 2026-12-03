"""Build and check the 96 edges at level two from the published construction data."""
import json,subprocess,sys,tempfile,shutil
from pathlib import Path
here=Path(__file__).resolve().parent
m=361
I=(1,0,0,1)
def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 z=((a*e+b*g)%m,(a*f+b*h)%m,(c*e+d*g)%m,(c*f+d*h)%m)
 return min(z,tuple(-v%m for v in z))
def inv(x):a,b,c,d=x;return (d,-b,-c,a)
def word(w,images):
 acc=I
 for i in w:
  A=images[abs(i)]
  acc=mul(acc,A if i>0 else inv(A))
 return acc
with tempfile.TemporaryDirectory() as d:
 p=Path(d)
 for f in ('construction.json','presentation.py'):shutil.copyfile(here/f,p/f)
 subprocess.run((sys.executable,'presentation.py'),cwd=p,check=True,capture_output=True)
 data=json.loads((p/'presentation.json').read_text())
 g=[tuple(x) for x in json.loads((here/'candidate-19-1-congruence-lifts.json').read_text())[0]['ordered_generator_images']]
 assert len(g)==4 and all((a*d-b*c)%m==1 for a,b,c,d in g)
 base=[tuple(map(int,l.split()[1+4*j:5+4*j])) for l in (here/'PSL19.txt').read_text().splitlines() if l.startswith('ONTO') for j in range(4)]
 assert len(base)==4
 for lhs,rhs in zip(g,base):
  a=tuple(x%19 for x in lhs);b=tuple(x%19 for x in rhs)
  assert a in (b,tuple(-x%19 for x in b))
 im=dict(zip(data['active'],g))
 e={int(k):word(w,im) for k,w in data['edge_mapping'].items()}
 assert len(e)==96 and all(word(w,e)==I for w in data['raw_relators'])
 assert all(e[j]==I for j in data['tree'])
 out=[str(m)]
 for r in range(16):
  rr=[(q-16,*e[int(j)]) for j,(t,q,*_) in data['edge_list'].items() if t==r]
  assert len(rr)==len({x[0] for x in rr})==6
  out.extend(' '.join(map(str,x)) for x in rr)
 assert (here/'level2-incidences.txt').read_text()=='\n'.join(out)+'\n'
 print('All 96 incidences reconstructed; all 60 commutation relators verified.')
