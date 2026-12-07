"""Parametric de novo four-helix bundle builder (NeRF backbone + CCD loop closure).

Builds an antiparallel up/down/up/down 4-helix bundle with ideal alpha-helical
backbone geometry. Helix axes lie on a cylinder of radius R; consecutive helices
are connected by short loops whose phi/psi are adjusted by cyclic coordinate
descent (CCD) so that each downstream helix lands on its pre-computed target.
"""
import numpy as np, math, json, sys

# ideal backbone internal coordinates (Engh & Huber / standard)
BL_NCA, BL_CAC, BL_CN, BL_CO = 1.458, 1.525, 1.329, 1.231
ANG_NCAC, ANG_CACN, ANG_CNCA, ANG_CCO = 111.2, 116.2, 121.7, 120.0
PHI_HELIX, PSI_HELIX, OMEGA = -57.0, -47.0, 180.0

def nerf(a,b,c,l,theta,phi):
    a,b,c = np.asarray(a,float),np.asarray(b,float),np.asarray(c,float)
    bc = c-b; bc /= np.linalg.norm(bc)
    n = np.cross(b-a, bc); n /= np.linalg.norm(n)
    m = np.cross(n, bc)
    th, ph = math.radians(theta), math.radians(phi)
    d = np.array([-l*math.cos(th), l*math.sin(th)*math.cos(ph), l*math.sin(th)*math.sin(ph)])
    return c + d[0]*bc + d[1]*m + d[2]*n

def rotation_about_axis(points, origin, axis, angle_deg):
    """Rotate points about the line (origin, axis) by angle (Rodrigues)."""
    axis = np.asarray(axis,float); axis /= np.linalg.norm(axis)
    a = math.radians(angle_deg)
    K = np.array([[0,-axis[2],axis[1]],[axis[2],0,-axis[0]],[-axis[1],axis[0],0]])
    R = np.eye(3) + math.sin(a)*K + (1-math.cos(a))*(K@K)
    P = np.asarray(points,float)
    return (P-origin)@R.T + origin

def build_helix(L, start_N=np.zeros(3), axis=np.array([0.,0.,1.]), phase=0.0):
    """Build an ideal alpha helix of L residues growing along `axis`, centre at start_N."""
    N = np.array([0.,0.,0.]); CA = np.array([BL_NCA,0.,0.])
    C = nerf(np.array([0.,1.,0.]), N, CA, BL_CAC, ANG_NCAC, 180.0)
    res = []
    for i in range(L):
        if i > 0:
            Np, CAp, Cp = res[-1]['N'], res[-1]['CA'], res[-1]['C']
            N = nerf(Np, CAp, Cp, BL_CN, ANG_CACN, PSI_HELIX)
            CA = nerf(CAp, Cp, N, BL_NCA, ANG_CNCA, OMEGA)
            C = nerf(Cp, N, CA, BL_CAC, ANG_NCAC, PHI_HELIX)
        res.append({'N':N.copy(),'CA':CA.copy(),'C':C.copy(),'O':None})
    for i in range(L):
        if i < L-1:
            Nnext = res[i+1]['N']
        else:
            Np, CAp, Cp = res[-1]['N'], res[-1]['CA'], res[-1]['C']
            Nnext = nerf(Np, CAp, Cp, BL_CN, ANG_CACN, PSI_HELIX)
        res[i]['O'] = nerf(res[i]['CA'], res[i]['C'], Nnext, BL_CO, ANG_CCO, 180.0)
    cas = np.array([r['CA'] for r in res]); cen = cas.mean(0)
    chain_ax = cas[-1]-cas[0]; chain_ax /= np.linalg.norm(chain_ax)
    def rot_from_to(u,v):
        u=np.asarray(u,float); u/=np.linalg.norm(u); v=np.asarray(v,float); v/=np.linalg.norm(v)
        vv=np.cross(u,v); c=float(u@v); ss=np.linalg.norm(vv)
        if ss < 1e-8:
            return np.eye(3) if c>0 else np.diag([1.,-1.,-1.])
        vx=np.array([[0,-vv[2],vv[1]],[vv[2],0,-vv[0]],[-vv[1],vv[0],0]])
        return np.eye(3)+vx+vx@vx*((1-c)/(ss**2))
    R1 = rot_from_to(chain_ax, np.array([0.,0.,1.]))
    for r in res:
        for k in ('N','CA','C','O'):
            p=(r[k]-cen)@R1.T
            a=math.radians(phase)
            Rz=np.array([[math.cos(a),-math.sin(a),0],[math.sin(a),math.cos(a),0],[0,0,1]])
            r[k]=p@Rz.T
    R2 = rot_from_to(np.array([0.,0.,1.]), np.asarray(axis,float))
    for r in res:
        for k in ('N','CA','C','O'):
            r[k]=r[k]@R2.T + np.asarray(start_N,float)
    return res

class Chain:
    def __init__(self):
        self.atoms=[]          # list of (name, xyz)
        self.res=[]            # list of dict(start index, name, keys->atom indices)
    def add_residue(self, name, N, CA, C):
        i=len(self.atoms); self.atoms += [('N',np.array(N,float)),('CA',np.array(CA,float)),('C',np.array(C,float))]
        self.res.append({'name':name,'N':i,'CA':i+1,'C':i+2,'O':None,'phis':None,'psis':None})
        return len(self.res)-1
    def set_O(self, ri, O):
        i=len(self.atoms); self.atoms.append(('O',np.array(O,float))); self.res[ri]['O']=i
    def rebuild_from(self, start_atom, func):
        pass

def build_residue_after(chain, ri, phi, psi):
    """Place residue ri (N,CA,C) after chain.res[ri-1] using phi/psi, then O of previous."""
    prev=chain.res[ri-1]
    Np=chain.atoms[prev['N']][1]; CAp=chain.atoms[prev['CA']][1]; Cp=chain.atoms[prev['C']][1]
    N=nerf(Np,CAp,Cp,BL_CN,ANG_CACN,psi_prev:=psi if False else chain.res[ri-1].get('psi',PSI_HELIX))
    # dihedral for N is psi of previous residue
    N=nerf(Np,CAp,Cp,BL_CN,ANG_CACN,chain.res[ri-1]['psi'])
    CA=nerf(CAp,Cp,N,BL_NCA,ANG_CNCA,OMEGA)
    C=nerf(Cp,N,CA,BL_CAC,ANG_NCAC,phi)
    chain.add_residue('GLY',N,CA,C)
    return N,CA,C

def finalize_O(chain, ri, next_N):
    """Place O of residue ri given the N of residue ri+1 (trans peptide)."""
    r=chain.res[ri]
    O=nerf(chain.atoms[r['CA']][1],chain.atoms[r['C']][1],next_N,BL_CO,ANG_CCO,180.0)
    chain.set_O(ri,O)

def ccd_close(chain, var_specs, target_atoms, target_xyz, passes=400, scan=12.0, step=1.0, tol=0.08):
    """CCD loop closure: for each rotatable loop dihedral, scan the rotation angle about
    its bond that minimises the summed squared deviation of all target atoms."""
    def total_err():
        return float(sum(np.sum((chain.atoms[a][1]-t)**2) for a,t in zip(target_atoms,target_xyz)))
    best_err=total_err()
    for it in range(passes):
        improved=False
        for (ib, ic, first, clamp) in var_specs:
            b=chain.atoms[ib][1]; c=chain.atoms[ic][1]
            axis=c-b; n=np.linalg.norm(axis)
            if n<1e-6: continue
            axis/=n
            idxs=list(range(first,len(chain.atoms)))
            xyz=np.array([chain.atoms[i][1] for i in idxs])
            moving=[(a-first,t) for a,t in zip(target_atoms,target_xyz) if a>=first]
            fixed=[(a,t) for a,t in zip(target_atoms,target_xyz) if a<first]
            base=sum(np.sum((chain.atoms[a][1]-t)**2) for a,t in fixed)
            best=(best_err if False else 1e18, 0.0, xyz)
            for ang in np.arange(-scan,scan+1e-9,step):
                new=rotation_about_axis(xyz,b,axis,ang)
                e=base+sum(np.sum((new[j]-t)**2) for j,t in moving)
                if e<best[0]: best=(e,ang,new)
            e,ang,new=best
            if abs(ang)>1e-6:
                for k,i in enumerate(idxs): chain.atoms[i]=(chain.atoms[i][0],new[k])
                if e < best_err-1e-6: improved=True
                best_err=e
        rmsd=math.sqrt(best_err/len(target_atoms))
        if rmsd < tol: break
        if not improved: break
    return np.array([np.linalg.norm(chain.atoms[a][1]-t) for a,t in zip(target_atoms,target_xyz)])

def build_bundle(seq, L=26, loop=5, R=6.8, phases=(0,0,0,0), verbose=True):
    """seq: list of 4*L+3*loop one-letter codes (ignored for geometry)."""
    pos=[]; ax=[]
    for h in range(4):
        th=math.radians(45+90*h); pos.append(np.array([R*math.cos(th),R*math.sin(th),0.]))
        ax.append(np.array([0.,0.,1.]) if h%2==0 else np.array([0.,0.,-1.]))
    # build target helices centered at z=0
    targets=[build_helix(L, start_N=np.zeros(3), axis=ax[h], phase=math.radians(phases[h])) for h in range(4)]
    # shift each target so its center is at pos[h]
    for h in range(4):
        cen=np.array([r['CA'] for r in targets[h]]).mean(0)
        for r in targets[h]:
            for k in ('N','CA','C','O'): r[k]=r[k]-cen+pos[h]
    chain=Chain()
    # first helix
    ri0=None
    for i in range(L):
        r=targets[0][i]
        ri=chain.add_residue('GLY',r['N'],r['CA'],r['C'])
        if i>0: finalize_O(chain,ri-1,r['N'])
        chain.res[ri]['phi']=PHI_HELIX; chain.res[ri]['psi']=PSI_HELIX
    finalize_O(chain, len(chain.res)-1, targets[0][-1]['N']+np.array([0,0,1.5]))
    # loops + helices 1..3
    for h in range(1,4):
        prev_end=len(chain.res)-1
        # loop residues built with initial phi/psi
        for j in range(loop):
            ri=len(chain.res)
            N=nerf(chain.atoms[chain.res[ri-1]['N']][1],chain.atoms[chain.res[ri-1]['CA']][1],
                   chain.atoms[chain.res[ri-1]['C']][1],BL_CN,ANG_CACN,-60.0)
            CA=nerf(chain.atoms[chain.res[ri-1]['CA']][1],chain.atoms[chain.res[ri-1]['C']][1],N,BL_NCA,ANG_CNCA,OMEGA)
            C=nerf(chain.atoms[chain.res[ri-1]['C']][1],N,CA,BL_CAC,ANG_NCAC,-80.0)
            chain.add_residue('GLY',N,CA,C)
            finalize_O(chain,ri-1,N)
            chain.res[ri]['phi']=-80.0; chain.res[ri]['psi']=-60.0
        # next helix
        for i in range(L):
            ri=len(chain.res)
            if i==0:
                phi,psi=PHI_HELIX,PSI_HELIX
            else:
                phi,psi=PHI_HELIX,PSI_HELIX
            N=nerf(chain.atoms[chain.res[ri-1]['N']][1],chain.atoms[chain.res[ri-1]['CA']][1],
                   chain.atoms[chain.res[ri-1]['C']][1],BL_CN,ANG_CACN,chain.res[ri-1]['psi'])
            CA=nerf(chain.atoms[chain.res[ri-1]['CA']][1],chain.atoms[chain.res[ri-1]['C']][1],N,BL_NCA,ANG_CNCA,OMEGA)
            C=nerf(chain.atoms[chain.res[ri-1]['C']][1],N,CA,BL_CAC,ANG_NCAC,phi)
            chain.add_residue('GLY',N,CA,C)
            finalize_O(chain,ri-1,N)
            chain.res[ri]['phi']=phi; chain.res[ri]['psi']=psi
        # CCD: variables are loop phi/psi and the preceding psi
        loop_start=prev_end+1
        var_specs=[]
        # psi of residue before loop: bond CA-C, moving from C onward
        ib=chain.res[loop_start-1]['CA']; ic=chain.res[loop_start-1]['C']; first=ic
        var_specs.append((ib,ic,first,None))
        for j in range(loop):
            ri=loop_start+j
            var_specs.append((chain.res[ri]['N'],chain.res[ri]['CA'],chain.res[ri]['CA'],None))
            var_specs.append((chain.res[ri]['CA'],chain.res[ri]['C'],chain.res[ri]['C'],None))
        helix_start=loop_start+loop
        tgt_atoms=[]; tgt_xyz=[]
        for i in (0,1,2,3,4):
            r=targets[h][i]
            tgt_atoms += [chain.res[helix_start+i]['N'],chain.res[helix_start+i]['CA'],chain.res[helix_start+i]['C']]
            tgt_xyz += [r['N'],r['CA'],r['C']]
        d=ccd_close(chain,var_specs,tgt_atoms,tgt_xyz,passes=250)
        if verbose: print(f"helix {h+1}: max target deviation {d.max():.2f} A")
    return chain, targets

if __name__=='__main__':
    L,loop=26,5
    chain,targets=build_bundle(None,L=L,loop=loop)
    print('residues',len(chain.res),'atoms',len(chain.atoms))
    # write backbone PDB
    with open('bundle_bb.pdb','w') as f:
        k=0
        for ri,r in enumerate(chain.res):
            for nm in ('N','CA','C','O'):
                idx=r[nm]
                if idx is None: continue
                xyz=chain.atoms[idx][1]
                k+=1
                f.write(f"ATOM  {k:5d} {nm:<4s} ALA A{ri+1:4d}    {xyz[0]:8.3f}{xyz[1]:8.3f}{xyz[2]:8.3f}  1.00 20.00           {nm[0]:>2s}\n")
        f.write("TER\nEND\n")
    print('wrote bundle_bb.pdb')
