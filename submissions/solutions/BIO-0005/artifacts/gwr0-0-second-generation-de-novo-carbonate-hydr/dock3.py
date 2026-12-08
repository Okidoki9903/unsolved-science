import sys, json, math, numpy as np
from rdkit import Chem
from Bio.PDB import PDBParser, NeighborSearch
prot_pdb=sys.argv[1]; O=np.array([float(x) for x in sys.argv[2:5]]); out=sys.argv[5]
p=PDBParser(QUIET=True).get_structure('d',prot_pdb)
res=[x for x in p[0]['A'] if x.id[0]==' ']
OG=np.array(res[48]['OG'].coord,float)
heavy=[a for r in res for a in r if a.element!='H']; ns=NeighborSearch(heavy)
d=np.linalg.norm(OG-O); u=(OG-O)/d
a=(1.23**2+d**2-3.0**2)/(2*d); b=math.sqrt(max(0,1.23**2-a**2))
tmp=np.array([0.,0.,1.]) if abs(u[2])<0.9 else np.array([1.,0.,0.])
w1=np.cross(u,tmp); w1/=np.linalg.norm(w1); w2=np.cross(u,w1)
mols=[m for m in Chem.SDMolSupplier('dmc.mol',removeHs=False)]
def score(xyz,syms):
    s=0; ncl=0
    for i,P in enumerate(xyz):
        if syms[i]=='H': continue
        for at in ns.search(P,4.2):
            dd=np.linalg.norm(P-at.coord)
            if dd<2.2: s+=800*(2.2-dd)**2; ncl+=1
            elif dd<3.2: s+=30*(3.2-dd)**2
            elif at.element=='C' and syms[i]=='C' and dd<5.0: s-=0.05
    return s,ncl
best=None
for mol in mols:
    if mol is None: continue
    conf=mol.GetConformer()
    xyz0=np.array([[conf.GetAtomPosition(i).x,conf.GetAtomPosition(i).y,conf.GetAtomPosition(i).z] for i in range(mol.GetNumAtoms())])
    syms=[a.GetSymbol() for a in mol.GetAtoms()]
    Cidx=next(a.GetIdx() for a in mol.GetAtoms() if a.GetSymbol()=='C' and len([n for n in a.GetNeighbors() if n.GetSymbol()=='O'])==3)
    Oidx=next(bd.GetOtherAtom(mol.GetAtomWithIdx(Cidx)).GetIdx() for bd in mol.GetAtomWithIdx(Cidx).GetBonds() if bd.GetBondTypeAsDouble()==2.0 and bd.GetOtherAtom(mol.GetAtomWithIdx(Cidx)).GetSymbol()=='O')
    C0=xyz0[Cidx]; O0=xyz0[Oidx]; v=(O0-C0)/np.linalg.norm(O0-C0)
    for w in (w1,-w1,w2,-w2):
        Ct=O+a*u+b*w; tv=(O-Ct)/np.linalg.norm(O-Ct)
        vv=np.cross(v,tv); c=float(v@tv); ss=np.linalg.norm(vv)
        if ss<1e-8: R0=np.eye(3) if c>0 else np.diag([1.,-1.,-1.])
        else:
            vx=np.array([[0,-vv[2],vv[1]],[vv[2],0,-vv[0]],[-vv[1],vv[0],0]]); R0=np.eye(3)+vx+vx@vx*((1-c)/(ss**2))
        x0=(xyz0-C0)@R0.T
        K=np.array([[0,-tv[2],tv[1]],[tv[2],0,-tv[0]],[-tv[1],tv[0],0]])
        for ang in np.arange(0,360,10):
            aa=math.radians(ang); Rz=np.eye(3)+math.sin(aa)*K+(1-math.cos(aa))*(K@K)
            xyz=x0@Rz.T+Ct
            s,nc=score(xyz,syms)
            if best is None or (s,nc)<(best[0],best[1]): best=(s,nc,xyz.copy(),ang,w,Ct,syms)
print('best score %.2f clashes %d ang %.0f'%(best[0],best[1],best[3]))
# write pose json and complex pdb
json.dump({'O':O.tolist(),'C':best[5].tolist(),'score':float(best[0]),'clashes':int(best[1]),
           'lig_xyz':best[2].tolist(),'lig_syms':best[6],'angle':float(best[3])},open(out,'w'))
lines=[];k=0
for r in res:
    for at in r:
        if at.element=='H': continue
        k+=1; P=at.coord
        lines.append(f"ATOM  {k:5d} {at.get_name():<4s} {r.get_resname():3s} A{r.id[1]:4d}    {P[0]:8.3f}{P[1]:8.3f}{P[2]:8.3f}  1.00 20.00           {at.element:>2s}")
for i,s in enumerate(best[6]):
    if s=='H': continue
    k+=1; P=best[2][i]
    lines.append(f"HETATM{k:5d} {s}{str(i):<3s} LIG B   1    {P[0]:8.3f}{P[1]:8.3f}{P[2]:8.3f}  1.00 20.00           {s:>2s}")
lines+=['TER','END']
open(out[:-5]+'_complex.pdb','w').write("\n".join(lines)+"\n")
print('wrote',out)
