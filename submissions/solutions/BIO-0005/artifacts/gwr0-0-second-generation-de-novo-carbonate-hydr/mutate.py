import sys, json; sys.path.insert(0,'.')
import numpy as np, rotalib
from Bio.PDB import PDBParser
lib=rotalib.load()
src=sys.argv[1]; out=sys.argv[2]
muts=json.loads(sys.argv[3])  # {"51": {"res":"ARG","rot":24}, ...}
p=PDBParser(QUIET=True).get_structure('d',src); res=[x for x in p[0]['A'] if x.id[0]==' ']
lines=[];k=0
for ri,rr in enumerate(res):
    key=str(ri)
    atoms=[]
    if key in muts:
        m=muts[key]; rn=m['res']; rot=lib[rn][m['rot']]
        N=np.array(rr['N'].coord,float);CA=np.array(rr['CA'].coord,float);C=np.array(rr['C'].coord,float)
        d=rotalib.place(rot,N,CA,C)
        for a in rr:
            if a.get_name() in ('N','CA','C','O'): atoms.append((a.get_name(),np.array(a.coord,float)))
        for nm in rotalib.SIDE[rn]: atoms.append((nm,d[nm]))
        newrn=rn
    else:
        for a in rr:
            if a.element=='H': continue
            atoms.append((a.get_name(),np.array(a.coord,float)))
        newrn=rr.get_resname()
    for nm,xyz in atoms:
        k+=1
        lines.append(f"ATOM  {k:5d} {nm:<4s} {newrn:3s} A{rr.id[1]:4d}    {xyz[0]:8.3f}{xyz[1]:8.3f}{xyz[2]:8.3f}  1.00 20.00           {nm[0]:>2s}")
lines+=['TER','END']
open(out,'w').write("\n".join(lines)+"\n")
print('wrote',out)
