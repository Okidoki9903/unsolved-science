"""Finite, unpostselected decoder check. Use the terminal syndrome and both flag planes.

The simple flag decoder applies a first-order local correction for each nonzero
flag pair, then min-sum belief propagation plus OSD-0 on the terminal check
matrix. Both decoders receive exactly the same shots.
"""
from collections import Counter,defaultdict
from importlib.metadata import version
import json
from pathlib import Path
import argparse
import numpy as np
from scipy.sparse import csr_matrix
import ldpc
from flag_memory import build_checks,build,logical_basis,positions,ORDERS,ROUNDS,N,CHECKS,PROBABILITY


def local_modes():
    # X-check in X data-error frame; global Hadamard dual covers Z. Use masses
    # in units p/15. Multi-fault patterns are excluded from this prior only.
    names=ORDERS[2]; fidx={"F1":6,"F2":7}; S=8
    ids=[int(l[1])-1 if l[0]=="D" else fidx[l] for l in names]
    weights={f:Counter() for f in (1,2,3)}
    def deposit(t,word,mass):
        for target in ids[t:]:
            if word>>S&1:
                word^=1<<target
        flags=(word>>6)&3
        if flags:
            x=word&63
            can=min((x,x^63),key=lambda a:(a.bit_count(),a))
            weights[flags][can]+=mass
    for f in (6,7):
        deposit(0,1<<f,15)
        deposit(len(ids),1<<f,15)
    for t,q in enumerate(ids,1):
        for fault in (1<<q,1<<S,(1<<q)^(1<<S)):
            deposit(t,fault,4)
        for f in (6,7):
            if f!=q:
                deposit(t,1<<f,10)
    # Choose the frame minimizing expected quotient Hamming distance. Break
    # ties by weight then deterministic integer encoding.
    best={}
    for f,w in weights.items():
        def loss(v):
            return sum(k*min((v^u).bit_count(),6-(v^u).bit_count()) for u,k in w.items())
        best[f]=min(range(32),key=lambda v:(loss(v),min(v.bit_count(),6-v.bit_count()),v))
    return weights,best


def sparse(rows,n):
    ptrs=[0];ix=[]
    for v in rows:
        ix.extend(positions(v))
        ptrs.append(len(ix))
    return csr_matrix((np.ones(len(ix),dtype=np.uint8),ix,ptrs),shape=(len(rows),n))


def final_synd(ds,basis):
    c=CHECKS; acc=ds[:,:c].copy()
    off=c if basis=="X" else 2*c
    for v in range(ROUNDS-1):
        start=off+2*v*c
        acc^=ds[:,start:start+c]
    acc^=ds[:,-c:]
    return acc


def runs(shots, probabilities=(.00025,.0005,.001,.008), seed_base=843913):
    rows,geom=build_checks()
    weights,select=local_modes()
    report={"versions":{p:version(p) for p in ("stim","numpy","scipy","ldpc")},
            "flagsingle_counts_in_p_over_15":{f:dict(v) for f,v in weights.items()},
            "local_flag_corrections":select,"results":{}}
    degrees=np.asarray([4]*(4*(N//5))+[8]*(N//5))
    for b,basis in enumerate(("X","Z")):
        frame="Z" if basis=="X" else "X"
        obs=logical_basis(rows[frame],rows[basis])
        h=sparse(rows[basis],N);o=sparse(obs,N)
        order=np.array([[gate[1] if frame=="X" else gate[0] for gate in layer] for layer in geom[frame]]).T
        report["results"][basis]=[]
        for at,p in enumerate(probabilities):
            circ,flag,reg=build(rows,geom,obs,basis,2,p)
            seed=seed_base+100*b+at
            detections,truth=circ.compile_detector_sampler(seed=seed).sample(shots,separate_observables=True)
            # All per-round flags from the spreading check type are used. The
            # other check type cannot spread the Pauli component of this memory.
            fs=detections[:,flag].reshape(shots,ROUNDS,2,2,CHECKS)[:,:,int(frame=="Z")]
            pat=fs[:,:,0].astype(np.uint8)+2*fs[:,:,1].astype(np.uint8)
            syn=final_synd(detections[:,reg],basis)
            prior=(1-(1-2*p)**2*(1-16*p/15)**(ROUNDS*degrees)
                     *(1-4*p/3)**(ROUNDS*(24-degrees)))/2
            decoder=ldpc.BpOsdDecoder(h,error_channel=prior.tolist(),max_iter=30,bp_method="minimum_sum",ms_scaling_factor=.75,
                                       schedule="parallel",omp_thread_count=1,osd_method="OSD_0",osd_order=0)
            cells=Counter(); wrong=[0,0]; raised=0
            for ps,ss,tt in zip(pat,syn,truth):
                guessed=np.zeros(N,dtype=np.uint8)
                for f,mask in select.items():
                    active=np.flatnonzero(np.count_nonzero(ps==f,axis=0)%2)
                    for bit in positions(mask):
                        np.bitwise_xor.at(guessed,order[active,bit],1)
                bad=[]
                for i,initial in enumerate((np.zeros(N,dtype=np.uint8),guessed)):
                    residual=ss^(h@initial%2).astype(bool)
                    adjust=decoder.decode(residual.astype(np.uint8)) if residual.any() else np.zeros(N,dtype=np.uint8)
                    corrected=initial^adjust
                    assert np.array_equal(h@corrected%2,ss)
                    misses=int(np.count_nonzero((o@corrected%2)!=tt))
                    wrong[i]+=misses;bad.append(bool(misses))
                cells[(bad[0],bad[1])]+=1
                raised+=int(ps.any())
            one={"p":p,"shots":shots,"seed":seed,"terminal_only_block_failures":cells[(True,False)]+cells[(True,True)],
                 "flag_aware_block_failures":cells[(False,True)]+cells[(True,True)],
                 "saved_by_flag_correction":cells[(True,False)],"harmed_by_flag_correction":cells[(False,True)],
                 "terminal_only_wrong_observable_bits":wrong[0],"flag_aware_wrong_observable_bits":wrong[1],
                 "shots_with_relevant_flags":raised,"total_observable_bits":shots*554,"syndrome_mismatches":0,"postselected_shots":0}
            report["results"][basis].append(one)
            print(basis,p,one["terminal_only_block_failures"],one["flag_aware_block_failures"],flush=True)
    return report


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,required=True);ap.add_argument("--shots",type=int,default=128)
    ap.add_argument("--probabilities",nargs="+",type=float,default=[.00025,.0005,.001,.008])
    ap.add_argument("--seed-base",type=int,default=843913)
    a=ap.parse_args()
    if a.shots<1 or any(p<=0 or p>=1 for p in a.probabilities) or a.seed_base<0:
        ap.error("expected positive shots, probabilities strictly between zero and one, and a nonnegative seed")
    a.out.write_text(json.dumps(runs(a.shots,a.probabilities,a.seed_base),indent=2)+"\n")
