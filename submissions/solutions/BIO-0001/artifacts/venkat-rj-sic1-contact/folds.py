"""Family-held-out C-alpha fragment resampling and weighted PED observable scores."""
import argparse, json, time
from pathlib import Path
import numpy as np
from scipy.spatial.distance import squareform,pdist
from scipy.stats import wasserstein_distance
from fetch import HERE,TARGETS

CLASSES={aa:i for i,group in enumerate(['PRO','GLY','ALA VAL LEU ILE MET','PHE TRP TYR','ASP GLU','LYS ARG HIS','ASN GLN SER THR CYS']) for aa in group.split()}

def frame(tri):
    u=tri[...,2,:]-tri[...,1,:]
    u=u/np.linalg.norm(u,axis=-1,keepdims=True)
    normal=np.cross(tri[...,1,:]-tri[...,0,:],u)
    normal/=np.linalg.norm(normal,axis=-1,keepdims=True)
    return np.stack([u,np.cross(normal,u),normal],axis=-2)

def bank(data,excluded):
    blocks=[];labels=[];weights=[]
    for entry,d in data.items():
        if TARGETS[entry]==excluded:continue
        xyz=d['xyz'];seq=d['seq'];w=d['weights']
        selected=np.unique(np.linspace(0,len(xyz)-1,min(len(xyz),64)).round().astype(int))
        p=w[selected]/sum(w[selected])
        coords=np.lib.stride_tricks.sliding_window_view(xyz[selected],7,axis=1).swapaxes(-1,-2)
        types=np.lib.stride_tricks.sliding_window_view(np.array([CLASSES[x] for x in seq]),7)
        distances=np.linalg.norm(np.diff(coords,axis=2),axis=-1)
        valid=((distances>2.7)&(distances<4.5)).all(axis=2)
        wi,si=np.nonzero(valid); windows=coords[wi,si]
        local=(windows-windows[:,2:3])@frame(windows[:,:3]).transpose(0,2,1)
        blocks.append(local); labels.append(types[si])
        mass=p[wi]/valid.sum(axis=1)[wi]
        weights.append(mass/mass.sum())
    return np.concatenate(blocks),np.concatenate(labels),np.concatenate(weights)

def sample(seq,library,aware,seed):
    blocks,labels,weights=library
    target=np.array([CLASSES[x] for x in seq])
    n=len(seq);size=128
    rng=np.random.default_rng(seed)
    chains=np.zeros((size,n,3))
    restarts=0
    def sampler(start):
        target_slice=target[start:start+7]
        increase=(labels[:,:len(target_slice)]==target_slice)*(np.where(target_slice<=1,1.35,.30))
        mass=weights*np.exp(increase.sum(axis=1)) if aware else weights
        return np.cumsum(mass)/mass.sum()
    cdfs={start:sampler(start) for start in range(0,n-3,4)}
    def draw(start,m):
        return np.minimum(len(blocks)-1,np.searchsorted(cdfs[start],rng.random(m)))
    for row in range(size):
        pos=3;chains[row,:3]=blocks[draw(0,1)[0],:3]
        while pos<n:
            start=pos-3;width=min(4,n-pos)
            basis=frame(chains[row,pos-3:pos])
            picks=draw(start,32)
            trials=blocks[picks,3:3+width]@basis+chains[row,pos-1]
            good=np.ones(len(picks),bool)
            for k in range(width):
                previous=chains[row,:pos+k-3]
                if len(previous):
                    good &= (((trials[:,k,None,:]-previous)**2).sum(axis=2)>=16).all(axis=1)
            if good.any():
                chains[row,pos:pos+width]=trials[np.argmax(good)]
                pos+=width
            else:
                restarts+=1
                if restarts>size*n:raise ValueError('sampler failed to escape blocked prefixes')
                pos=max(3,pos-12)
                if pos==3: chains[row,:3]=blocks[draw(0,1)[0],:3]
    return chains,restarts

def metrics(xyz,w):
    n=xyz.shape[1]
    rg=np.sqrt(np.mean(np.sum((xyz-xyz.mean(axis=1,keepdims=True))**2,axis=2),axis=1))
    m=np.triu_indices(n,12)
    contact=np.zeros(len(m[0]))
    for chain,weight in zip(xyz,w):
        contact+=weight*(squareform(pdist(chain))[m]<8)
    return rg,contact

def main(cache,seed,output,ensemble_dir):
    data={e:dict(np.load(cache/f'PED{e:05d}e001.npz')) for e in TARGETS}
    out=[]
    for e,d in data.items():
        ref,contacts=metrics(d['xyz'],d['weights'])
        lib=bank(data,TARGETS[e])
        for aware in (False,True):
            start=time.monotonic()
            chains,restarts=sample(d['seq'],lib,aware,seed+e)
            if ensemble_dir is not None:
                ensemble_dir.mkdir(exist_ok=True,parents=True)
                np.savez_compressed(ensemble_dir/f"{e}-{int(aware)}.npz",xyz=chains,resid=d["resid"])
            w=np.full(len(chains),1/len(chains));rg,cm=metrics(chains,w)
            record=dict(entry=e,family=TARGETS[e],aware=aware,n=len(d['seq']),windows=len(lib[0]),reference_rg=float(ref@d['weights']),rg=float(rg.mean()),w1=float(wasserstein_distance(ref,rg,d['weights'],w)),contact_mse=float(np.mean((cm-contacts)**2)),backtracks=restarts,conformers=len(w),seconds=time.monotonic()-start)
            out.append(record)
            print(e,aware,record['w1'],record['contact_mse'],flush=True)
    output.write_text(json.dumps(out,indent=2)+'\n')

if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('cache',type=Path)
    args.add_argument('--seed',type=int,default=19457)
    args.add_argument('--output',type=Path,default=HERE/'prediction.json')
    args.add_argument('--ensemble-dir',type=Path)
    opt=args.parse_args()
    main(opt.cache,opt.seed,opt.output,opt.ensemble_dir)
