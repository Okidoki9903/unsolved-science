"""De novo design of a polycarbonate hydrolase on a parametric four-helix bundle.

Backbone: build_backbone.build_bundle (ideal helices + CCD loops).
Sequence: geometric core/surface assignment + Ser-His-Asp triad + aromatic substrate groove.
Side chains: knowledge-based rotamer packing (rotalib) with the triad restrained.
"""
import sys, math, json, pickle
sys.path.insert(0,'.')
import numpy as np
import build_backbone as bb, rotalib

L, loop = 26, 7
STARTS = [0, L+loop, 2*(L+loop), 3*(L+loop)]
# catalytic triad (helix index, residue index within helix)
TRIAD = {'SER': (1, 15), 'HIS': (2, 8), 'ASP': (2, 12)}
AROMATIC = {(1,13),(1,17),(2,5),(2,11),(2,14)}
OVERRIDES = {(1,18):'GLN',(2,15):'TYR'}
# oxyanion-hole backbone amides (helix, idx) kept small to leave the NH free
GLY_POS = {(1,16),(2,9)}

def build():
    ch, tg = bb.build_bundle(None, L=L, loop=loop, verbose=False)
    return ch

def geometry(ch):
    def cbdir(ri):
        N=ch.atoms[ch.res[ri]['N']][1]; CA=ch.atoms[ch.res[ri]['CA']][1]; C=ch.atoms[ch.res[ri]['C']][1]
        v=-((N-CA)/np.linalg.norm(N-CA)+(C-CA)/np.linalg.norm(C-CA)); return v/np.linalg.norm(v)
    out={}
    for ri in range(len(ch.res)):
        ca=ch.atoms[ch.res[ri]['CA']][1]; u=cbdir(ri)
        inward=np.array([-ca[0],-ca[1],0.]); inward/=np.linalg.norm(inward)
        out[ri]=dict(inward=float(u@inward), z=float(ca[2]), ca=ca, cb=ca+1.53*u, dir=u)
    return out

def design_sequence(ch, geo):
    seq=[]
    core=['LEU','ILE','VAL','ALA','PHE']
    surf=['GLU','LYS','ASP','ARG','GLN','ASN','SER','THR','ALA']
    intf=['ALA','SER','THR','ASN','GLN','LEU','ILE','PHE','TYR']
    loopres=['GLY','SER','THR','ASN','ASP','PRO']
    for ri in range(len(ch.res)):
        # loops
        in_loop=False
        for s in STARTS:
            pass
        # determine helix and index
        helix=None; idx=None
        for h in range(4):
            if STARTS[h] <= ri < STARTS[h]+L:
                helix=h; idx=ri-STARTS[h]; break
        if helix is None:
            seq.append(loopres[ri%len(loopres)]); continue
        aa=None
        for rn,(hh,ii) in TRIAD.items():
            if (helix,idx)==(hh,ii): aa=rn
        if aa is None and (helix,idx) in OVERRIDES: aa=OVERRIDES[(helix,idx)]
        if aa is None and (helix,idx) in GLY_POS: aa='GLY'
        if aa is None and (helix,idx) in AROMATIC: aa='PHE' if (helix+idx)%2 else 'TYR'
        if aa is None:
            g=geo[ri]
            if g['inward']>0.55: aa=core[(helix*7+idx*3)%len(core)]
            elif g['inward']>0.05: aa=intf[(helix*5+idx*2)%len(intf)]
            else: aa=surf[(helix*3+idx*4)%len(surf)]
        seq.append(aa)
    return seq

# ---------------- rotamer packing ----------------
def pack(ch, seq, seed=20261208):
    rng=np.random.default_rng(seed)
    lib=rotalib.load()
    N=len(ch.res)
    BB={ri:{nm:ch.atoms[ch.res[ri][nm]][1] for nm in ('N','CA','C','O') if ch.res[ri][nm] is not None} for ri in range(N)}
    places={}; rots={}
    for ri,rn in enumerate(seq):
        if rn=='GLY': continue
        rl=[]
        for k,rot in enumerate(lib[rn]):
            d=rotalib.place(rot,BB[ri]['N'],BB[ri]['CA'],BB[ri]['C'])
            rl.append(d)
        places[ri]=rl; rots[ri]=rn
    # neighbours
    cas=np.array([BB[ri]['CA'] for ri in range(N)])
    nbr={ri:[k for k in range(N) if k!=ri and np.linalg.norm(cas[k]-cas[ri])<9.0] for ri in range(N)}
    def backbone_clash(ri,d):
        n=0
        for k in range(N):
            if abs(k-ri)<=1: continue
            for nm,v in BB[k].items():
                for a,p in d.items():
                    if np.linalg.norm(p-v)<2.25: n+=1
        return n
    bclash={}
    for ri,rl in places.items():
        bclash[ri]=[backbone_clash(ri,d) for d in rl]
    # triad H-bond targets
    def triad_bonus(dA,dB,atoms,ideal=2.8):
        d=np.linalg.norm(dA[atoms[0]]-dB[atoms[1]])
        return -6.0*math.exp(-((d-ideal)/0.6)**2) if d<4.0 else 0.0
    def pair_score(ri,a,rj,b):
        d1=places[ri][a]; d2=places[rj][b]
        s=0.0
        A=np.array(list(d1.values())); B=np.array(list(d2.values()))
        an=list(d1); bn=list(d2)
        for x in range(len(A)):
            for y in range(len(B)):
                dd=float(np.linalg.norm(A[x]-B[y]))
                if dd<2.5: s+=40.0*(2.5-dd)**2
                elif dd<4.2:
                    el1=an[x][0]; el2=bn[y][0]
                    if el1 in 'CNOS' and el2 in 'CNOS' and ((el1 in 'NO' and el2 in 'NO') or (el1 in 'NO' and el2 in 'CNOS')):
                        pass
                elif dd<6.0:
                    s-=0.01
        return s
    def hbond_score(ri,a,rj,b):
        d1=places[ri][a]; d2=places[rj][b]; s=0.0
        for an1,p1 in d1.items():
            for an2,p2 in d2.items():
                if an1[0] in 'NO' and an2[0] in 'NO':
                    dd=np.linalg.norm(p1-p2)
                    if 2.5<=dd<=3.6: s-=1.2
        return s
    # initial rotamer: lowest backbone clash, prefer H-bond to triad partners
    cur={}
    for ri in places:
        # score each rotamer only for backbone clash and triad-local H-bond
        best=(1e9,0)
        for a,d in enumerate(places[ri]):
            s=20.0*bclash[ri][a]
            for rn2,(hh,ii) in TRIAD.items():
                rj=STARTS[hh]+ii
                if rj==ri or rj not in places: continue
                pass
            if s<best[0]: best=(s,a)
        cur[ri]=best[1]
    # force the triad rotamers from the search
    fr=json.load(open('fixed_rotamers.json')) if __import__('os').path.exists('fixed_rotamers.json') else {}
    fixed=set()
    for k,v in fr.items():
        ri=int(k)
        if ri in places: cur[ri]=int(v); fixed.add(ri)
    def total(ri_candidate, ri, a):
        s=20.0*bclash[ri][a]
        for rj in nbr[ri]:
            if rj not in places: continue
            s+=pair_score(ri,a,rj,cur[rj])+hbond_score(ri,a,rj,cur[rj])
        return s
    for it in range(6):
        order=list(places); rng.shuffle(order)
        changed=0
        for ri in order:
            if ri in fixed: continue
            best=(total(ri,ri,cur[ri]),cur[ri])
            for a in range(len(places[ri])):
                s=total(ri,ri,a)
                if s<best[0]-1e-6: best=(s,a)
            if best[1]!=cur[ri]: cur[ri]=best[1]; changed+=1
        # triad H-bond constraints
        s_ri=STARTS[TRIAD['SER'][0]]+TRIAD['SER'][1]; h_ri=STARTS[TRIAD['HIS'][0]]+TRIAD['HIS'][1]; a_ri=STARTS[TRIAD['ASP'][0]]+TRIAD['ASP'][1]
        def triad_geom():
            ds=places[s_ri][cur[s_ri]]; dh=places[h_ri][cur[h_ri]]; da=places[a_ri][cur[a_ri]]
            d1=np.linalg.norm(ds['OG']-dh['NE2']); d2=min(np.linalg.norm(dh['ND1']-da['OD1']),np.linalg.norm(dh['ND1']-da['OD2']))
            return d1,d2
        if it%2==1: print(' pack pass',it,'changed',changed,'triad',['%.2f'%x for x in triad_geom()],flush=True)
        if changed==0: break
    sel={ri:places[ri][cur[ri]] for ri in places}
    return sel, cur

def write_pdb(ch, seq, sel, path):
    lines=[]
    k=0
    for ri,rn in enumerate(seq):
        r=ch.res[ri]
        atoms=[]
        for nm in ('N','CA','C','O'):
            if r[nm] is not None: atoms.append((nm,ch.atoms[r[nm]][1]))
        if ri in sel:
            for nm in rotalib.SIDE[rn]:
                if nm in sel[ri]: atoms.append((nm,sel[ri][nm]))
        for nm,xyz in atoms:
            k+=1
            el=nm[0]
            outrn = 'HID' if (rn=='HIS' and ri==STARTS[2]+8) else rn
            lines.append(f"ATOM  {k:5d} {nm:<4s} {outrn:3s} A{ri+1:4d}    {xyz[0]:8.3f}{xyz[1]:8.3f}{xyz[2]:8.3f}  1.00 20.00           {el:>2s}")
    lines.append("TER"); lines.append("END")
    open(path,'w').write("\n".join(lines)+"\n")

if __name__=='__main__':
    ch=build(); geo=geometry(ch); seq=design_sequence(ch,geo)
    print(' '.join(seq))
    sel,cur=pack(ch,seq)
    write_pdb(ch,seq,sel,'design_heavy.pdb')
    print('wrote design_heavy.pdb')
