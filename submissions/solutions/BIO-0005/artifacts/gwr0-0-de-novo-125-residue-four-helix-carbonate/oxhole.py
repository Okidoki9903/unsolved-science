import sys; sys.path.insert(0,'.')
import numpy as np, json
import build_backbone as bb, rotalib
L,loop=26,7
ch,_=bb.build_bundle(None,L=L,loop=loop,verbose=False)
lib=rotalib.load()
# use the relaxed structure for the pocket? rotamers are on the design backbone; use design_backbone
BB={ri:{nm:ch.atoms[ch.res[ri][nm]][1] for nm in ('N','CA','C','O') if ch.res[ri][nm] is not None} for ri in range(len(ch.res))}
def place(ri,rot): return rotalib.place(rot,BB[ri]['N'],BB[ri]['CA'],BB[ri]['C'])
# O position from the relaxed pocket, mapped approximately onto the design backbone? We use the relaxed PDB for donors instead.
from Bio.PDB import PDBParser, NeighborSearch
p=PDBParser(QUIET=True).get_structure('d','design_relaxed.pdb'); r=[x for x in p[0]['A'] if x.id[0]==' ']
OG=r[48]['OG'].coord.astype(float)
O=np.array([-6.7,-0.9,-3.0])
# C position: 1.23 from O, 3.0 from OG, angle 105 at C (choose the side away from protein)
v=OG-O; d=np.linalg.norm(v)
# solve triangle: |C-O|=1.23, |C-OG|=3.0, with O-C-OG angle 105
# place C = O + a*u + b*w where u = v/d, w perpendicular
a=(1.23**2 + d**2 - 3.0**2)/(2*d)
b=np.sqrt(max(0,1.23**2-a**2))
u=v/d
# pick w in the direction of the pocket opening (away from protein) - test both
atoms=[a for res in r for a in res if a.element!='H']
print('d(O,OG)=%.2f a=%.2f b=%.2f'%(d,a,b))
# candidates: residues with CB within 9 A of O, mutate to GLN/ASN/TYR, find donor atoms near O
hits=[]
for i,res in enumerate(r):
    if 'CB' not in res: continue
    cb=res['CB'].coord.astype(float)
    if np.linalg.norm(cb-O)>10: continue
    if i in (48,74,78): continue  # catalytic Ser/His/Asp
    for mut in ('GLN','ASN','TYR'):
        # place rotamers on the current backbone from the relaxed PDB
        N=res['N'].coord.astype(float); CA=res['CA'].coord.astype(float); C=res['C'].coord.astype(float)
        for k,rot in enumerate(lib[mut]):
            d=rotalib.place(rot,N,CA,C)
            donors=[]
            if mut=='GLN': donors=[('NE2',d['NE2'])]
            if mut=='ASN': donors=[('ND2',d['ND2'])]
            if mut=='TYR': donors=[('OH',d['OH'])]
            for nm,P in donors:
                dd=np.linalg.norm(P-O)
                if 2.6<=dd<=3.4:
                    hits.append((dd,i,res.get_resname(),res.id[1],mut,k,nm,P))
hits.sort()
print('donor hits',len(hits))
for h in hits[:20]: print('d %.2f  %s %d -> %s rot %d %s'%(h[0],h[2],h[3],h[4],h[5],h[6]))
