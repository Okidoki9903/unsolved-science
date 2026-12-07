import json, time, numpy as np
from Bio.PDB import PDBParser
from pyscf import gto, dft, qmmm
pose=json.load(open('dmc_pose.json')); ch=json.load(open('protein_charges.json'))
res=[x for x in PDBParser(QUIET=True).get_structure('d','design_final.pdb')[0]['A'] if x.id[0]==' ']
atoms=[]; qmidx=set()
def add(ri,names):
    r=res[ri]
    for nm in names:
        a=r[nm]; atoms.append((a.element,np.array(a.coord,float))); qmidx.add((ri,nm))
add(48,['CB','HB2','HB3','OG','HG']); add(74,['CG','ND1','HD1','CD2','HD2','CE1','HE1','NE2'])
# cap His CG with H (replaces CB)
r=res[74]; cg=np.array(r['CG'].coord,float); cb=np.array(r['CB'].coord,float)
atoms.append(('H',cg+1.09*(cb-cg)/np.linalg.norm(cb-cg)))
# cap Ser CB with H at CA
for ri in (48,):
    r=res[ri]; cb=np.array(r['CB'].coord,float); ca=np.array(r['CA'].coord,float)
    atoms.append(('H',cb+1.09*(ca-cb)/np.linalg.norm(ca-cb)))
for sym,x in zip(pose['lig_syms'],pose['lig_xyz']): atoms.append((sym,np.array(x,float)))
mol=gto.M(atom='\n'.join(f"{e} {x[0]:.5f} {x[1]:.5f} {x[2]:.5f}" for e,x in atoms),basis='sto-3g',charge=0,spin=0,verbose=0)
print('natm',mol.natm,flush=True)
# MM charges within 16 A of QM centroid
cen=np.mean([x for _,x in atoms],axis=0); mm=[]
for x in ch:
    r=res[x['res']]
    if x['name'] not in r: continue
    if (x['res'],x['name']) in qmidx: continue
    p=np.array(r[x['name']].coord,float)
    if np.linalg.norm(p-cen)<16: mm.append((p,x['q']))
print('nmm',len(mm),flush=True)
t=time.time(); mf=dft.RKS(mol); mf.xc='b3lyp'; mf.conv_tol=1e-4; mf.max_cycle=40; e0=mf.kernel(); print('gas',e0,'t',time.time()-t,flush=True)
t=time.time(); mf2=dft.RKS(mol); mf2.xc='b3lyp'; mf2.conv_tol=1e-4; mf2.max_cycle=40
mf2=qmmm.mm_charge(mf2,np.array([p for p,_ in mm]),np.array([q for _,q in mm]),unit='Angstrom'); e1=mf2.kernel(); print('qmmm',e1,'t',time.time()-t,flush=True)
json.dump({'natm':int(mol.natm),'nmm':len(mm),'e_gas':float(e0),'e_qmmm':float(e1)},open('qm_small_R.json','w'))
