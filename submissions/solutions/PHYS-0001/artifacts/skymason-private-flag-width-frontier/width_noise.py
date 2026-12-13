"""Sample and decode finite memories at the three hardware-width breakpoints."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
from importlib.metadata import version
import json
from pathlib import Path
import os
import subprocess
import sys

HERE=Path(__file__).resolve().parent
DESIGN=json.loads((HERE/"noise_design.json").read_text())
FAMILY=json.loads((HERE/"calendar_family.json").read_text())


def calendar_for(lag):
    offset=FAMILY["row_offsets"][str(lag)]
    return {row:{label:[offset[row]+tick for tick in pair] for label,pair in entries.items()}
            for row,entries in FAMILY["base_calendar"].items()}


def retained_circuit(memory):
    import stim
    result=stim.Circuit()
    ids={int(original):new for new,original in enumerate(memory.order)}
    remap=[]
    i=0
    for op in memory.circuit:
        if op.name=="DETECTOR":
            if i in ids:
                result.append(op)
                remap.append(ids[i])
            i+=1
        else:
            result.append(op)
    assert i==memory.circuit.num_detectors and set(remap)==set(range(len(memory.order)))
    return result,remap


def sparse_columns(columns,height):
    import numpy as np
    from scipy.sparse import csc_matrix
    data=[]
    ends=[0]
    for column in columns:
        data.extend(column)
        ends.append(len(data))
    return csc_matrix((np.ones(len(data),dtype=np.uint8),data,ends),shape=(height,len(ends)-1)).tocsr()


def physical_model(memory,k):
    import numpy as np
    from collections import defaultdict
    from math import expm1,log1p
    retained,lookup=retained_circuit(memory)
    dem=retained.detector_error_model(decompose_errors=False,approximate_disjoint_errors=False)
    assert dem.num_observables==k and dem.num_detectors==len(lookup)
    channels=defaultdict(list)
    for instruction in dem.flattened():
        if instruction.type in ("detector","logical_observable"): continue
        if instruction.type!="error": raise ValueError(instruction.type)
        detectors=[];logical=[]
        for target in instruction.targets_copy():
            if target.is_relative_detector_id(): detectors.append(lookup[target.val])
            elif target.is_logical_observable_id(): logical.append(target.val)
            else: raise ValueError("unrecognized fault signature")
        if not detectors:
            if logical: raise ValueError("single undetectable logical")
            continue
        channels[tuple(sorted(detectors)),tuple(sorted(logical))].append(instruction.args_copy()[0])
    ordered=sorted(channels)
    weights=[-.5*expm1(sum(log1p(-2*p) for p in channels[c])) for c in ordered]
    h=sparse_columns((d for d,l in ordered),len(lookup))
    obs=sparse_columns((l for d,l in ordered),k)
    return h,obs,np.asarray(weights)


def digest(bits):
    import numpy as np
    return hashlib.sha256(np.packbits(bits,axis=1,bitorder="little").tobytes()).hexdigest()


def cell(lag,basis,p_index):
    import ldpc
    import numpy as np
    from block_readout import BlockReadout
    from family import check_matrices
    from recycled_stim import build_memory
    period=DESIGN["period"]; rounds=DESIGN["rounds"]; p=DESIGN["probabilities"][p_index]
    n,hx,hz=check_matrices(period)
    checks,stabs=(hx,hz) if basis=="X" else (hz,hx)
    scorer=BlockReadout(n,checks,stabs)
    memory=build_memory(period,basis,calendar_for(lag),rounds=rounds,p=p,observables=scorer.obs_masks())
    h,obs,priors=physical_model(memory,scorer.k)
    decoder=ldpc.BpLsdDecoder(h,error_channel=priors.tolist(),max_iter=15,bp_method="minimum_sum",
                              ms_scaling_factor=.75,schedule="parallel",omp_thread_count=1,
                              lsd_method="lsd_0",lsd_order=0,bits_per_step=1)
    converter=memory.circuit.compile_m2d_converter()
    bsize=DESIGN["shots_per_bank"][p_index]
    banks=[]
    for start in DESIGN["bank_starts"]:
        seed=start+1000*lag+100*int(basis=="Z")+p_index
        raw=memory.circuit.compile_sampler(seed=seed).sample(bsize)
        detectors,truth=converter.convert(measurements=raw,separate_observables=True)
        selected=detectors[:,memory.order].astype(np.uint8)
        # Terminal and logical outcomes are confined to scoring.
        cross=scorer.packed_logicals(raw[:,memory.terminal])
        assert np.array_equal(cross,np.packbits(truth,axis=1,bitorder="little"))
        counts=[]
        for y,expected in zip(selected,truth):
            predicted=decoder.decode(y).copy() if y.any() else np.zeros(h.shape[1],dtype=np.uint8)
            assert np.array_equal((h@predicted)%2,y)
            counts.append(int(np.count_nonzero(((obs@predicted)%2)^expected)))
        banks.append(dict(seed=seed,shots=bsize,wrong_logical_counts=counts,
                          detector_sha256=digest(selected),logical_sha256=digest(truth),
                          terminal_sha256=digest(raw[:,memory.terminal])))
    return dict(lag=lag,basis=basis,p=p,rounds=rounds,n=n,k=scorer.k,columns=len(priors),
                retained_detectors=h.shape[0],resources=memory.resources,banks=banks,
                versions={s:version(s) for s in ("stim","numpy","scipy","ldpc")})


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,required=True)
    ap.add_argument("--cell",nargs=3,metavar=("LAG","BASIS","P_INDEX"))
    ap.add_argument("--workers",type=int,default=2)
    args=ap.parse_args()
    if args.cell:
        lag,basis,i=args.cell
        data=cell(int(lag),basis,int(i))
        args.out.write_text(json.dumps(data,separators=(",",":"))+"\n")
        print(lag,basis,data["p"],sum(x>0 for a in data["banks"] for x in a["wrong_logical_counts"]),flush=True)
        return
    if args.workers<1: raise ValueError("workers must be positive")
    args.out.mkdir(parents=True,exist_ok=True)
    tasks=[(lag,b,i) for i in reversed(range(len(DESIGN["probabilities"])))
           for b in DESIGN["bases"] for lag in DESIGN["lags"]]
    def run(task):
        lag,b,i=task
        path=args.out/f"L{lag:02d}-{b}-P{i}.json"
        if path.exists(): raise ValueError("Output exists: "+str(path))
        env=dict(os.environ,OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1")
        subprocess.run([sys.executable,"-B",str(Path(__file__).resolve()),"--cell",str(lag),b,str(i),
                        "--out",str(path)],check=True,env=env)
    with ThreadPoolExecutor(max_workers=args.workers) as pool: list(pool.map(run,tasks))


if __name__=="__main__":
    main()
