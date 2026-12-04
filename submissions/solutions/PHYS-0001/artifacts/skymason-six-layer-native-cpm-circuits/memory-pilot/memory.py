#!/usr/bin/env python3
"""Stim memory circuits, independent checks and optional finite decoder pilot."""
import argparse,json,hashlib,os
from pathlib import Path
import numpy as np
import stim
from schedule_inputs import template

HERE=Path(__file__).resolve().parent
NAMES=('348-58-11','372-62-11')
SCHEDULES=Path(os.environ.get("CPM_SCHEDULES",str(HERE if (HERE/"348-58-11.layers.json").exists() else HERE.parent)))

def mask(js):return sum(1<<j for j in js)
def ids(x):
    while x:
        b=x&-x;x^=b;yield b.bit_length()-1
def reduce(x,piv):
    while x and x.bit_length()-1 in piv:x^=piv[x.bit_length()-1]
    return x
def basis(rows):
    p={}
    for x in rows:
        u=reduce(x,p)
        if u:p[u.bit_length()-1]=u
    return p
def null(rows,n):
    P=basis(rows)
    for j in range(n):
        if j in P:continue
        y=1<<j
        for i,h in sorted(P.items()):
            if (y&h).bit_count()%2:y|=1<<i
        assert all(not((y&m).bit_count()%2) for m in rows)
        yield y
def logicals(own,opp,n):
    P=basis(own);out=[]
    for w in sorted(null(opp,n),key=lambda w:(w.bit_count(),w)):
        z=reduce(w,P)
        if z:P[z.bit_length()-1]=z;out.append(w)
    return out
def calendar(name,style):
    d,G,_,_,_=template(name)
    layers=json.loads((SCHEDULES/f"{name}.layers.json").read_text())
    n=d["n"];P=n//12;rx=len(d["checks"]["X"]);L=[[] for _ in range(6 if style in ('six','pad') else 12)]
    for g,t in zip(G,layers):
        s,u,j,shift=g
        i=t if style in ('six','pad') else (t+6*s)
        for q in range(P):
            data=j*P+(q+shift)%P;anc=n+s*rx+u*P+q
            L[i].append((anc,data) if s==0 else (data,anc))
    for l in L:assert len(set(q for g in l for q in g))==2*len(l)
    if style=='pad':L=[v for l in L for v in (l,[])]
    return d,L
def make(name,mode,style,rounds,p,inject=None):
    d,L=calendar(name,style);n=d['n']
    XA=list(range(n,n+len(d['checks']['X'])));ZA=list(range(n+len(XA),n+len(XA)+len(d['checks']['Z'])))
    data=list(range(n)); anc=XA+ZA; Q=set(data+anc)
    ht=d['checks'][mode];opp=d['checks']['Z' if mode=='X' else 'X']
    obs=logicals(list(map(mask,ht)),list(map(mask,opp)),n)
    conj=logicals(list(map(mask,opp)),list(map(mask,ht)),n)
    assert len(obs)==len(conj)==d['k']
    C=stim.Circuit(); err='Z_ERROR' if mode=='X' else 'X_ERROR'
    C.append('RX' if mode=='X' else 'R',data)
    if p:C.append(err,data,p)
    if inject=='initial':C.append(err,[0],1)
    C.append('TICK')
    ix=0 if mode=='X' else len(XA)
    active=len(anc)
    for r in range(rounds):
        C.append('RX',XA);C.append('R',ZA)
        if p:
            C.append('Z_ERROR',XA,p);C.append('X_ERROR',ZA,p)
            C.append('DEPOLARIZE1',data,p/10)
        C.append('TICK')
        for layer in L:
            flat=[q for g in layer for q in g]
            C.append('CX',flat)
            if p:
                C.append('DEPOLARIZE2',flat,p)
                C.append('DEPOLARIZE1',sorted(Q-set(flat)),p/10)
            C.append('TICK')
        if p:
            C.append('Z_ERROR',XA,p);C.append('X_ERROR',ZA,p)
            C.append('DEPOLARIZE1',data,p/10)
        C.append('MX',XA);C.append('M',ZA)
        for i in range(len(ht)):
            j=ix+i-active
            rec=[stim.target_rec(j)]
            if r:rec.append(stim.target_rec(j-active))
            C.append('DETECTOR',rec,[float(i),float(r)])
        C.append('TICK')
    if inject=='logical':C.append(err,list(ids(conj[0])),1)
    if p:C.append(err,data,p)
    C.append('MX' if mode=='X' else 'M',data)
    for i,qs in enumerate(ht):
        C.append('DETECTOR',[stim.target_rec(q-n) for q in qs]+[stim.target_rec(ix+i-active-n)],
                 [float(i),float(rounds)])
    for i,qs in enumerate(obs):
        C.append('OBSERVABLE_INCLUDE',[stim.target_rec(q-n) for q in ids(qs)],i)
    return C,d,ht,obs

def checks(name,mode,style,rounds,p):
    c,d,H,obs=make(name,mode,style,rounds,0)
    e=c.detector_error_model(decompose_errors=False,allow_gauge_detectors=False)
    det,ob=c.compile_detector_sampler(seed=982).sample(24,separate_observables=True)
    assert not det.any() and not ob.any()
    assert e.num_detectors==len(H)*(rounds+1) and e.num_observables==d['k']
    ci,_,_,_=make(name,mode,style,rounds,0,'initial')
    di,oi=ci.compile_detector_sampler(seed=982).sample(12,separate_observables=True)
    expected=np.zeros(e.num_detectors,dtype=bool)
    expected[:len(H)]=[0 in h for h in H]
    assert all(np.array_equal(x,expected) for x in di)
    assert all(np.array_equal(x,[bool(w&1) for w in obs]) for x in oi)
    cl,_,_,_=make(name,mode,style,rounds,0,'logical')
    dl,ol=cl.compile_detector_sampler(seed=982).sample(12,separate_observables=True)
    assert not dl.any() and ol[0].any() and (ol==ol[0]).all()
    cn,_,_,_=make(name,mode,style,rounds,p)
    dem=cn.detector_error_model(decompose_errors=False,allow_gauge_detectors=False,
                                approximate_disjoint_errors=False,flatten_loops=True)
    assert dem.num_detectors==e.num_detectors and dem.num_observables==e.num_observables
    # Keep DEM hyperedges intact. Count physical signatures, not a circuit distance.
    by_size={}
    for op in dem:
        if op.type!='error':continue
        ts=op.targets_copy()
        assert all(not t.is_separator() for t in ts)
        s=sum(t.is_relative_detector_id() for t in ts)
        by_size[s]=by_size.get(s,0)+1
        assert s!=0 or not any(t.is_logical_observable_id() for t in ts), 'undetected single DEM mechanism'
    row=dict(name=name,mode=mode,schedule=style,rounds=rounds,p=p,detectors=dem.num_detectors,
             observables=dem.num_observables,mechanisms=dem.num_errors,
             signature_sizes=dict(sorted(by_size.items())),checked_zero_noise_frames=24,
             boundary_and_logical_fault_checks=True)
    return row,cn,dem
def pilot(c,dem,shots,seed):
    import scipy.sparse as sp
    from ldpc.bposd_decoder import BpOsdDecoder
    ds=[];di=[];ls=[];li=[];pr=[]
    for i,op in enumerate(e for e in dem if e.type=='error'):
        pr.append(op.args_copy()[0])
        for t in op.targets_copy():
            if t.is_relative_detector_id():ds.append(t.val);di.append(i)
            elif t.is_logical_observable_id():ls.append(t.val);li.append(i)
            else:raise ValueError('unexpected DEM target')
    H=sp.csc_matrix((np.ones(len(ds),dtype=np.uint8),(ds,di)),shape=(dem.num_detectors,len(pr)))
    O=sp.csr_matrix((np.ones(len(ls),dtype=np.uint8),(ls,li)),shape=(dem.num_observables,len(pr)))
    D=BpOsdDecoder(H,error_channel=pr,max_iter=25,bp_method='minimum_sum',
                  ms_scaling_factor=0.8,osd_method='OSD_0',osd_order=0)
    det,actual=c.compile_detector_sampler(seed=seed).sample(shots,separate_observables=True)
    nfail=nraw=nunsat=0
    per_obs=np.zeros(dem.num_observables,dtype=int)
    for y,u in zip(det,actual):
        x=D.decode(y.astype(np.uint8))
        predicted=np.asarray(O@x)%2
        fail=(predicted!=u)
        per_obs+=fail
        nfail+=bool(fail.any())
        nraw+=bool(u.any())
        nunsat+=bool(((H@x)%2!=y).any())
    assert nunsat==0
    return dict(shots=shots,logical_block_failures=nfail,raw_nontrivial_observable_frames=nraw,
                invalid_predictions=nunsat,sum_logical_bit_failures=int(per_obs.sum()),seed=seed)

def main():
    a=argparse.ArgumentParser()
    a.add_argument('--shots',type=int,default=0)
    a.add_argument('--rounds',type=int,default=4)
    a.add_argument('--seed-start',type=int,default=9181)
    a.add_argument('--p',type=float,default=0.002)
    a.add_argument('--styles',nargs='+',choices=('six','serial','pad'),default=('six','serial'))
    a.add_argument('--out',type=Path,default=HERE/'generated')
    opt=a.parse_args();opt.out.mkdir(parents=True,exist_ok=True)
    allrows=[]
    for name in NAMES:
        for mode in ('X','Z'):
            for style in opt.styles:
                r,c,d=checks(name,mode,style,opt.rounds,opt.p)
                stem=f"{name}-{mode}-{style}"
                for ext,v in [('stim',c),('dem',d)]:
                    w=str(v)+'\n';(opt.out/f"{stem}.{ext}").write_text(w)
                    r[ext+'_sha256']=hashlib.sha256(w.encode()).hexdigest()
                if opt.shots:r['pilot']=pilot(c,d,opt.shots,opt.seed_start+len(allrows)*233)
                print(name,mode,style,r['mechanisms'],r.get('pilot',''),flush=True)
                allrows.append(r)
    (opt.out/'receipt.json').write_text(json.dumps(allrows,indent=2)+'\n')

if __name__=='__main__':main()
