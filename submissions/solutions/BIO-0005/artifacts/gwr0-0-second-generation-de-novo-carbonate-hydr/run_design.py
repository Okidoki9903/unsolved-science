#!/usr/bin/env python3
"""Reproduce the deposited PCase-2 design checks (BIO-0005)."""
import json, sys, numpy as np
from Bio.PDB import PDBParser
AA={'ALA':'A','ARG':'R','ASN':'N','ASP':'D','CYS':'C','GLN':'Q','GLU':'E','GLY':'G','HIS':'H','HID':'H','HIE':'H','HIP':'H','ILE':'I','LEU':'L','LYS':'K','MET':'M','PHE':'F','PRO':'P','SER':'S','THR':'T','TRP':'W','TYR':'Y','VAL':'V'}
def main():
    res=json.load(open('results.json')); pose=json.load(open('pose.json'))
    st=PDBParser(QUIET=True).get_structure('pc','design.pdb'); ch=list(st[0])[0]
    r=[x for x in ch if x.id[0]==' ']
    def at(i,n): return r[i][n].coord.astype(float)
    checks=[]
    def chk(name,got,want,tol):
        ok=abs(got-want)<=tol; checks.append((name,got,want,tol,ok))
    chk('n_residues',len(r),res['structure']['n_residues'],0)
    chk('OG-NE2',float(np.linalg.norm(at(48,'OG')-at(74,'NE2'))),res['catalytic_site']['Ser49_OG_to_His75_NE2_A'],0.05)
    chk('ND1-OD2',float(np.linalg.norm(at(74,'ND1')-at(78,'OD2'))),res['catalytic_site']['His75_ND1_to_Asp79_OD2_A'],0.05)
    ca=np.array([x['CA'].coord for x in r]); rg=float(np.sqrt(((ca-ca.mean(0))**2).sum(1).mean()))
    chk('Rg',rg,res['structure']['radius_of_gyration_A'],0.10)
    hb=sum(1 for i in range(len(r)-4) if 'O' in r[i] and 'N' in r[i+4] and np.linalg.norm(at(i,'O')-at(i+4,'N'))<3.3)
    chk('i,i+4 H-bonds',hb,res['structure']['helical_i_to_i4_hbonds'],3)
    seq=''.join(AA.get(x.get_resname(),'X') for x in r)
    fasta=''.join(l.strip() for l in open('design.fasta') if not l.startswith('>'))
    checks.append(('sequence',seq==fasta,True,0,seq==fasta))
    O=np.array(pose['O']);C=np.array(pose['C']);OG=at(48,'OG')
    chk('OG-carbonylC',float(np.linalg.norm(OG-C)),res['substrate_pose']['OG_to_carbonyl_C_A'],0.05)
    v1=OG-C;v2=O-C
    ang=float(np.degrees(np.arccos(np.dot(v1,v2)/np.linalg.norm(v1)/np.linalg.norm(v2))))
    chk('O-C-OG angle',ang,res['substrate_pose']['O_C_OG_angle_deg'],0.5)
    chk('Arg45 NH2-O',float(np.linalg.norm(at(44,'NH2')-O)),res['substrate_pose']['Arg45_NH2_to_carbonyl_O_A'],0.05)
    chk('Arg82 NH2-O',float(np.linalg.norm(at(81,'NH2')-O)),res['substrate_pose']['Arg82_NH2_to_carbonyl_O_A'],0.05)
    heavy=[(a,rr) for rr in r for a in rr if a.element!='H']
    clashes=0
    for i in range(len(heavy)):
        ai,ri=heavy[i]
        for j in range(i+1,len(heavy)):
            aj,rj=heavy[j]
            if ri is rj or abs(ri.id[1]-rj.id[1])<=1: continue
            if np.linalg.norm(ai.coord-aj.coord)<1.5: clashes+=1
    chk('heavy clashes <1.5A',clashes,0,0)
    ok=True
    for c in checks:
        print(('PASS' if c[-1] else 'FAIL'),c[0],c[1],'(expected',c[2],'+-',c[3],')'); ok&=bool(c[-1])
    print(json.dumps({'status':'PASS' if ok else 'FAIL','checks':len(checks)}))
    return 0 if ok else 1
if __name__=='__main__': sys.exit(main())
