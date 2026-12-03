import json,glob
import numpy as np

files=[json.load(open(p)) for p in sorted(glob.glob('cell_*_160.json'))]
rows=[]
for t in (5,6):
 for b in ('X','Z'):
  row={'period':t,'basis':b}
  for d in (8,10):
   cells=[c for c in files if (c['period'],c['basis'],c['depth'])==(t,b,d)]
   assert len(cells)==2 and len(set(c['circuit_sha256'] for c in cells))==1 and len(set(c['seed'] for c in cells))==2
   row[d]={'fails':np.sum([c['fails'] for c in cells],axis=0).tolist(),'n':sum(c['shots'] for c in cells),'banks':[c['fails'] for c in cells]}
  rows.append(row)
rng=np.random.default_rng(968660)
for k,name in enumerate(('marginal','three_herald')):
 a=np.array([r[8]['fails'][k] for r in rows]);b=np.array([r[10]['fails'][k] for r in rows]); n=np.array([r[8]['n'] for r in rows]);m=np.array([r[10]['n'] for r in rows]);
 alpha=rng.binomial(n,a/n,size=(100_000,len(n))).sum(axis=1)/sum(n)
 beta=rng.binomial(m,b/m,size=(100_000,len(m))).sum(axis=1)/sum(m)
 print(name,dict(eight=[int(sum(a)),int(sum(n))],ten=[int(sum(b)),int(sum(m))],difference_pct=100*(sum(a)/sum(n)-sum(b)/sum(m)),stratified_bootstrap_95_pp=(100*np.quantile(alpha-beta,[.025,.975])).tolist()))
print(json.dumps(rows,indent=2))
