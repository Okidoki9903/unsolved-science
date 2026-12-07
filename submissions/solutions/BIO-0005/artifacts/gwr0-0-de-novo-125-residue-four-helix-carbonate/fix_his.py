import numpy as np
from Bio.PDB import PDBParser, PDBIO
p=PDBParser(QUIET=True).get_structure('d','design_relaxed.pdb')
r=[x for x in p[0]['A'] if x.id[0]==' ']
H=r[74]; S=r[48]
# drop HE2
H.detach_child('HE2')
# add HD1 pointing away from the ring (opposite CG/CE1)
ND1=H['ND1'].coord; CG=H['CG'].coord; CE1=H['CE1'].coord
v=ND1-0.5*(CG+CE1); v/=np.linalg.norm(v)
from Bio.PDB.Atom import Atom
hd1=Atom('HD1',ND1+1.01*v,0.0,1.0,'H',None,0,'H')
H.add(hd1)
# HG on Ser OG pointing to His NE2
OG=S['OG'].coord; NE2=H['NE2'].coord; u=NE2-OG; u/=np.linalg.norm(u)
S['HG'].set_coord(OG+0.97*u)
# rename HIS -> HID
H.resname='HID'
io=PDBIO(); io.set_structure(p); io.save('design_final.pdb')
print('wrote design_final.pdb; HD1',hd1.coord,'HG',S['HG'].coord)
