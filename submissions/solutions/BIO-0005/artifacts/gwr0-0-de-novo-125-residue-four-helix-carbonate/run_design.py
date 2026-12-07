#!/usr/bin/env python3
"""Reproduce the deposited PCase-1 design checks (BIO-0005).

The design itself was produced by the deterministic pipeline shipped next to this
script (build_backbone.py -> design.py -> relax.py -> dock2.py -> qm_small*.py).
This entrypoint re-derives every number quoted in results.json from the deposited
design.pdb and fails if any of them does not reproduce.
"""
import json, sys, math
import numpy as np
from Bio.PDB import PDBParser
from Bio.SeqUtils import seq1

AA = {'ALA':'A','ARG':'R','ASN':'N','ASP':'D','CYS':'C','GLN':'Q','GLU':'E','GLY':'G',
      'HIS':'H','HID':'H','HIE':'H','HIP':'H','ILE':'I','LEU':'L','LYS':'K','MET':'M',
      'PHE':'F','PRO':'P','SER':'S','THR':'T','TRP':'W','TYR':'Y','VAL':'V'}

def main():
    res = json.load(open('results.json'))
    st = PDBParser(QUIET=True).get_structure('pc', 'design.pdb')
    chain = list(st[0])[0]
    residues = [r for r in chain if r.id[0] == ' ']
    checks = []
    def chk(name, got, want, tol):
        ok = abs(got - want) <= tol
        checks.append((name, got, want, tol, ok))
    n = len(residues)
    chk('n_residues', n, res['structure']['n_residues'], 0)
    def at(i, nm): return residues[i][nm].coord.astype(float)
    chk('OG-NE2', float(np.linalg.norm(at(48,'OG')-at(74,'NE2'))), res['catalytic_site']['Ser49_OG_to_His75_NE2_A'], 0.05)
    chk('ND1-OD2', float(np.linalg.norm(at(74,'ND1')-at(78,'OD2'))), res['catalytic_site']['His75_ND1_to_Asp79_OD2_A'], 0.05)
    ca = np.array([r['CA'].coord for r in residues]); rg = float(np.sqrt(((ca-ca.mean(0))**2).sum(1).mean()))
    chk('Rg', rg, res['structure']['radius_of_gyration_A'], 0.10)
    hb = 0
    for i in range(len(residues)-4):
        try:
            if np.linalg.norm(at(i,'O')-at(i+4,'N')) < 3.3: hb += 1
        except KeyError: pass
    chk('i,i+4 H-bonds', hb, res['structure']['helical_i_to_i4_hbonds'], 3)
    seq = ''.join(AA.get(r.get_resname(),'X') for r in residues)
    fasta = ''.join(l.strip() for l in open('design.fasta') if not l.startswith('>'))
    checks.append(('sequence', seq == fasta, True, 0, seq == fasta))
    # non-adjacent heavy-atom clashes < 1.5 A
    heavy = [(a, r) for r in residues for a in r if a.element != 'H']
    clashes = 0
    for i in range(len(heavy)):
        ai, ri = heavy[i]
        for j in range(i+1, len(heavy)):
            aj, rj = heavy[j]
            if ri is rj or abs(ri.id[1]-rj.id[1]) <= 1: continue
            if np.linalg.norm(ai.coord-aj.coord) < 1.5: clashes += 1
    chk('heavy clashes <1.5A', clashes, 0, 0)
    ok = True
    for c in checks:
        print(('PASS' if c[-1] else 'FAIL'), c[0], c[1], '(expected', c[2], '+-', c[3], ')')
        ok &= bool(c[-1])
    print(json.dumps({'status': 'PASS' if ok else 'FAIL', 'checks': len(checks)}))
    return 0 if ok else 1

if __name__ == '__main__':
    sys.exit(main())
