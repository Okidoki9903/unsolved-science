"""Lift the fixed 64,980-qubit label assignment to prime-power congruence groups."""
from pathlib import Path
import json,itertools
P=json.loads(Path('presentation.json').read_text())
p=19
init0=json.loads(Path('screen/19-1/psl19-result.json').read_text())['images']
keys=P['active']; initial=[tuple(init0[str(i)]) for i in keys]
rel=[[int(v) for v in row] for row in P['remaining_relators']]
I=(1,0,0,1)
def mul(A,B,m):
 a,b,c,d=A;e,f,g,h=B
 return ((a*e+b*g)%m,(a*f+b*h)%m,(c*e+d*g)%m,(c*f+d*h)%m)
def inv(A,m):a,b,c,d=A;return d%m,-b%m,-c%m,a%m
def word(w,g,m):
 A=I
 for v in w:
  b=g[keys.index(abs(v))];A=mul(A,b if v>0 else inv(b,m),m)
 return A
sign=[]
for row in rel:
 z=word(row,initial,p);assert z in (I,(p-1,0,0,p-1));sign.append(1 if z==I else -1)
def residual(g,m):
 z=[]
 for r,s in zip(rel,sign):
  A=word(r,g,m*p)
  w=[(s*a-b)%(m*p) for a,b in zip(A,I)]
  assert all(v%m==0 for v in w)
  a,b,c,d=[v//m for v in w];assert (a+d)%p==0
  z.extend([a,b,c])
 return z
def det(A):a,b,c,d=A;return a*d-b*c
def lift_det(A,m):
 a,b,c,d=A;delta=(det(A)-1)//m
 for j,v in enumerate((d,-c,-b,a)):
  if v%p:
   x=list(A);x[j]=(x[j]+m*(-delta*pow(v,-1,p)%p))%(m*p)
   assert det(x)%(m*p)==1
   return tuple(x)
 raise RuntimeError("no invertible cofactor")
def linear(M,b):
 H=[list(row)+[bi%p] for row,bi in zip(M,b)];pivot=[];l=0;n=len(M[0])
 for k in range(n):
  z=next((i for i in range(l,len(H)) if H[i][k]%p),None)
  if z is None:continue
  H[l],H[z]=H[z],H[l];i=pow(H[l][k],-1,p);H[l]=[x*i%p for x in H[l]]
  for j,row in enumerate(H):
   if j!=l:
    x=row[k];H[j]=[(v-x*w)%p for v,w in zip(row,H[l])]
  pivot.append(k);l+=1
 assert all(not row[-1] for row in H[l:])
 o=[0]*n
 for j,k in enumerate(pivot):o[k]=H[j][-1]
 return l,o
def adjust(g,j,B,m):
 o=list(g); o[j]=mul(o[j],tuple(a+m*b for a,b in zip(I,B)),m*p)
 return o
E=((1,0,0,-1),(0,1,0,0),(0,0,1,0))
g=initial
report=[]
for level in range(1,7):
 m=p**level;g=[lift_det(x,m) for x in g];b=residual(g,m)
 cols=[[(x-y)%p for x,y in zip(residual(adjust(g,j,B,m),m),b)] for j in range(4) for B in E]
 matrix=list(map(list,zip(*cols)))
 rank,x=linear(matrix,[-a for a in b])
 for j in range(4):g=adjust(g,j,[sum(c[i]*u for c,u in zip(E,x[3*j:3*j+3])) for i in range(4)],m)
 assert all(det(z)%(m*p)==1 for z in g)
 assert not any(residual(g,m))
 # Expand the original incidence labels and verify the 60 pair relators at every level.
 def word_on(w,G,mod):
  v=I
  for t in w:
   A=G[abs(t)];v=mul(v,A if t>0 else inv(A,mod),mod)
  return v
 edges={int(k):word(w,g,m*p) for k,w in P['edge_mapping'].items()}
 for r in P['raw_relators']:
  assert word_on(r,edges,m*p) in (I,(m*p-1,0,0,m*p-1))
 report.append(dict(exponent=level+1,mod=m*p,rank=rank,signs=sign,ordered_generator_images=g,jacobian_mod19=matrix))
 print(level+1,m*p,rank,g,flush=True)
assert all(r['rank']==6 for r in report)
assert all(r['jacobian_mod19']==report[0]['jacobian_mod19'] for r in report)
Path('candidate-19-1-congruence-lifts.json').write_text(json.dumps(report,indent=2)+'\n')
