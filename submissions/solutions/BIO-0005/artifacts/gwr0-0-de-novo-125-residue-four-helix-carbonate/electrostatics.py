import json, numpy as np
from rdkit import Chem
from rdkit.Chem import AllChem

pose=json.load(open('dmc_pose.json'))
charges=json.load(open('protein_charges.json'))
prot_xyz=np.array([[x for x in p['q']] for p in []]) if False else None
# protein coords from design_final.pdb
from Bio.PDB import PDBParser
res=[x for x in PDBParser(QUIET=True).get_structure('d','design_final.pdb')[0]['A'] if x.id[0]==' ']
P=[]
for x in charges:
    r=res[x['res']]
    if x['name'] in r:
        P.append((np.array(r[x['name']].coord,float), x['q'], x['res'], x['name'], x['resname']))
Pxyz=np.array([p[0] for p in P]); Pq=np.array([p[1] for p in P])
# ligand charges
m=Chem.MolFromMolFile('dmc.mol',removeHs=False)
AllChem.ComputeGasteigerCharges(m)
lq=np.array([a.GetDoubleProp('_GasteigerCharge') for a in m.GetAtoms()])
lxyz=np.array(pose['lig_xyz']); syms=pose['lig_syms']
print('ligand charges',dict(zip([f'{s}{i}' for i,s in enumerate(syms)],np.round(lq,3))))
# identify carbonyl C (index 2 in dmc) and carbonyl O (index 3)
ci=2; oi=3
def interaction(q):
    # distance-dependent dielectric eps=4*r (r in A); energy kcal/mol
    e=0.0
    for i in range(len(lxyz)):
        r=np.linalg.norm(Pxyz-lxyz[i],axis=1)
        mask=r>1.2
        e+=332.0637*q[i]*np.sum(Pq[mask]/(4.0*r[mask]**2))
    return e
eR=interaction(lq)
lq2=lq.copy(); lq2[oi]-=0.5; lq2[ci]+=0.5
eI=interaction(lq2)
print('E_int reactant kcal/mol %.2f'%eR)
print('E_int oxyanion kcal/mol %.2f'%eI)
print('DeltaDelta E (I-R) kcal/mol %.2f'%(eI-eR))
# local H-bond partners
O=lxyz[oi]
for p in P:
    d=np.linalg.norm(p[0]-O)
    if d<3.6 and p[4] in ('GLN','TYR','HID','SER','ASP','THR'):
        print('  O_sub - %s%d:%s  %.2f A  q=%.3f'%(p[4],res[p[2]].id[1],p[3],d,p[1]))
json.dump({'E_int_reactant':float(eR),'E_int_oxyanion':float(eI),'ddE':float(eI-eR)},open('electrostatics.json','w'))
