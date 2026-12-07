"""Small backbone-independent rotamer library extracted from public PDB entries.

For every standard residue in the template structures the side-chain heavy atoms are
expressed in the local frame (CA; e1=N-CA, e2=component of C-CA orthogonal to e1,
e3=e1 x e2).  Placing a rotamer on a designed backbone is then a rigid transform.
"""
import numpy as np, glob, collections
from Bio.PDB import PDBParser

STD = set("ALA ARG ASN ASP CYS GLN GLU GLY HIS ILE LEU LYS MET PHE PRO SER THR TRP TYR VAL".split())
SIDE = {
 'ALA':['CB'],'ARG':['CB','CG','CD','NE','CZ','NH1','NH2'],'ASN':['CB','CG','OD1','ND2'],
 'ASP':['CB','CG','OD1','OD2'],'CYS':['CB','SG'],'GLN':['CB','CG','CD','OE1','NE2'],
 'GLU':['CB','CG','CD','OE1','OE2'],'GLY':[],'HIS':['CB','CG','ND1','CD2','CE1','NE2'],
 'ILE':['CB','CG1','CG2','CD1'],'LEU':['CB','CG','CD1','CD2'],'LYS':['CB','CG','CD','CE','NZ'],
 'MET':['CB','CG','SD','CE'],'PHE':['CB','CG','CD1','CD2','CE1','CE2','CZ'],
 'PRO':['CB','CG','CD'],'SER':['CB','OG'],'THR':['CB','OG1','CG2'],
 'TRP':['CB','CG','CD1','CD2','NE1','CE2','CE3','CZ2','CZ3','CH2'],
 'TYR':['CB','CG','CD1','CD2','CE1','CE2','CZ','OH'],'VAL':['CB','CG1','CG2']}

def local_frame(N,CA,C):
    e1=(N-CA); e1/=np.linalg.norm(e1)
    v=C-CA; v=v-(v@e1)*e1; e2=v/np.linalg.norm(v)
    e3=np.cross(e1,e2)
    return np.array([e1,e2,e3])

def extract(paths):
    lib=collections.defaultdict(list)
    for p in paths:
        try: s=PDBParser(QUIET=True).get_structure('x',p)
        except Exception: continue
        for model in s:
            for ch in model:
                for r in ch:
                    if r.id[0]!=' ' or r.get_resname() not in STD: continue
                    rn=r.get_resname()
                    need=['N','CA','C']+SIDE[rn]
                    if not all(a in r for a in need): continue
                    F=local_frame(r['N'].coord,r['CA'].coord,r['C'].coord)
                    d={}
                    ok=True
                    for a in need:
                        v=(r[a].coord-r['CA'].coord)@F.T
                        if not np.isfinite(v).all(): ok=False; break
                        d[a]=v
                    if ok: lib[rn].append(d)
    return lib

def dedup(lib, per_type=40):
    out={}
    for rn,rots in lib.items():
        seen={}
        for d in rots:
            key=tuple(np.round([d[a] for a in SIDE[rn]],1).ravel())
            if key not in seen: seen[key]=d
        # deterministic subset: sort by key and take spread
        items=sorted(seen.items())
        if len(items)>per_type:
            idx=np.linspace(0,len(items)-1,per_type).round().astype(int)
            items=[items[i] for i in idx]
        out[rn]=[v for k,v in items]
    return out

def load(globpat='pdb/*.pdb'):
    return dedup(extract(sorted(glob.glob(globpat))))

def place(rot, N,CA,C):
    F=local_frame(N,CA,C)
    return {a: CA + v@F for a,v in rot.items()}
