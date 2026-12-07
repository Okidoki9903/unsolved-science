import sys; sys.path.insert(0,'.')
import numpy as np, json, math
from rdkit import Chem
from Bio.PDB import PDBParser, NeighborSearch

ligfile=sys.argv[1] if len(sys.argv)>1 else 'epc.mol'
P=PDBParser(QUIET=True).get_structure('d','design_relaxed.pdb')
res=[x for x in P[0]['A'] if x.id[0]==' ']
prot=[a for r in res for a in r if a.element!='H']
ns=NeighborSearch(prot)
OG=res[48]['OG'].coord.astype(float)
Q=res[51]['NE2'].coord.astype(float); Y=res[81]['OH'].coord.astype(float)
O=np.array([-5.8,-0.84,-2.33])
u=(OG-O); u/=np.linalg.norm(u); d=np.linalg.norm(OG-O)
a=(1.23**2+d**2-3.0**2)/(2*d); b=math.sqrt(max(0,1.23**2-a**2))
tmp=np.array([0.,0.,1.])
if abs(u@tmp)>0.9: tmp=np.array([1.,0.,0.])
w1=np.cross(u,tmp); w1/=np.linalg.norm(w1); w2=np.cross(u,w1)

mols=[m for m in Chem.SDMolSupplier(ligfile,removeHs=False)]
def score(xyz,syms,rings):
    s=0.0; nclash=0
    for i,p in enumerate(xyz):
        if syms[i]=='H': continue
        for at in ns.search(p,3.4):
            dd=np.linalg.norm(p-at.coord)
            if dd<2.3: s+=500.0*(2.3-dd)**2; nclash+=1
            elif dd<3.2: s+=20.0*(3.2-dd)**2
            elif at.element=='C' and syms[i]=='C' and dd<5.0: s-=0.05
    for ring in rings:
        cen=xyz[ring].mean(0)
        # buried: count protein C within 5.5
        nc=sum(1 for at in ns.search(cen,5.5) if at.element=='C')
        s-=0.15*nc
        for ri in (47,50,77,81,82,115):
            rn=res[ri].get_resname()
            if rn not in ('PHE','TYR'): continue
            names=['CG','CD1','CD2','CE1','CE2','CZ']
            try: pts=np.array([res[ri][nm].coord for nm in names],dtype=float)
            except KeyError: continue
            pc=pts.mean(0); dd=np.linalg.norm(cen-pc)
            if 4.0<dd<6.5: s-=3.0
    return s,nclash

best=None
for mi,mol in enumerate(mols):
    if mol is None: continue
    conf=mol.GetConformer()
    xyz0=np.array([[conf.GetAtomPosition(i).x,conf.GetAtomPosition(i).y,conf.GetAtomPosition(i).z] for i in range(mol.GetNumAtoms())])
    syms=[a.GetSymbol() for a in mol.GetAtoms()]
    # carbonyl C and O: find C with two O neighbors and a double bond O
    Cidx=None; Oidx=None
    for at in mol.GetAtoms():
        if at.GetSymbol()=='C':
            os=[n.GetIdx() for n in at.GetNeighbors() if n.GetSymbol()=='O']
            if len(os)==3: Cidx=at.GetIdx(); break
    # carbonyl O = the O with no heavy neighbor besides C
    for bd in mol.GetAtomWithIdx(Cidx).GetBonds():
        if bd.GetBondTypeAsDouble()==2.0:
            n=bd.GetOtherAtom(mol.GetAtomWithIdx(Cidx))
            if n.GetSymbol()=='O': Oidx=n.GetIdx()
    C0=xyz0[Cidx]; O0=xyz0[Oidx]
    v=O0-C0; v/=np.linalg.norm(v)
    rings=[]
    for ring in mol.GetRingInfo().AtomRings():
        if len(ring)==6 and all(mol.GetAtomWithIdx(i).GetSymbol()=='C' for i in ring):
            rings.append(list(ring))
    for w in (w1,-w1,w2,-w2):
        Ct=O+a*u+b*w
        tv=O-Ct; tv/=np.linalg.norm(tv)
        vv=np.cross(v,tv); c=float(v@tv); ss=np.linalg.norm(vv)
        if ss<1e-8: R0=np.eye(3) if c>0 else np.diag([1.,-1.,-1.])
        else:
            vx=np.array([[0,-vv[2],vv[1]],[vv[2],0,-vv[0]],[-vv[1],vv[0],0]])
            R0=np.eye(3)+vx+vx@vx*((1-c)/(ss**2))
        x0=(xyz0-C0)@R0.T
        # Rodrigues about tv
        K=np.array([[0,-tv[2],tv[1]],[tv[2],0,-tv[0]],[-tv[1],tv[0],0]])
        for ang in np.arange(0,360,10):
            a_=math.radians(ang)
            Rz=np.eye(3)+math.sin(a_)*K+(1-math.cos(a_))*(K@K)
            xyz=x0@Rz.T+Ct
            s,nc=score(xyz,syms,rings)
            if best is None or (s,nc)<(best[0],best[1]): best=(s,nc,xyz.copy(),mol,mi,ang,w,Ct,Cidx,Oidx,syms,rings)
print('best score %.2f clashes %d mol %d ang %.0f'%(best[0],best[1],best[4],best[5]))
json.dump({'C':best[7].tolist(),'O':O.tolist(),'score':float(best[0]),'clashes':int(best[1]),'angle':float(best[5]),
           'lig_xyz':best[2].tolist(),'lig_syms':[x for x in best[10]]},open(ligfile.replace('.mol','_pose.json'),'w'))
# write complex
xyz=best[2]; mol=best[3]; syms=best[10]
lines=[]; k=0
for resi,r in enumerate(res):
    for at in r:
        if at.element=='H': continue
        k+=1; p=at.coord
        lines.append(f"ATOM  {k:5d} {at.get_name():<4s} {r.get_resname():3s} A{r.id[1]:4d}    {p[0]:8.3f}{p[1]:8.3f}{p[2]:8.3f}  1.00 20.00           {at.element:>2s}")
for i in range(mol.GetNumAtoms()):
    if syms[i]=='H': continue
    k+=1; p=xyz[i]
    lines.append(f"HETATM{k:5d} {syms[i]}{str(i):<3s} LIG B   1    {p[0]:8.3f}{p[1]:8.3f}{p[2]:8.3f}  1.00 20.00           {syms[i]:>2s}")
lines+=["TER","END"]
open(ligfile.replace('.mol','_complex.pdb'),'w').write("\n".join(lines)+"\n")
print('wrote',ligfile.replace('.mol','_complex.pdb'))
