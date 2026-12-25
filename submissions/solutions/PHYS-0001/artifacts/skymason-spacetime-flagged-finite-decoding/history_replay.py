"""Replay the sequential-decoder comparison for the four-round two-flag Cayley memory.

Place history_model.py beside this program. Pass the directory containing the
published flag_memory.py and flag_decoder.py via --project-files.
"""
import argparse
from hashlib import sha256
from importlib.metadata import version
import importlib.util
import json
from pathlib import Path
import sys
import numpy as np
from history_model import HistoryDecoder,_decoder,measurement_sensitivity

GRID=(.0005,.001,.002,.008)
OLD_INDEX={.0005:1,.001:2,.002:4,.008:3}
METHODS=("terminal","flag_only","history")
BASE=Path(__file__).resolve().parent


def seed_for(basis,p,batch):
    b=("X","Z").index(basis)
    if batch=="initial":
        return 843913+100*b+OLD_INDEX[p]
    return 1873901+100*b+GRID.index(p)


def load_project(path):
    def local(name):
        spec=importlib.util.spec_from_file_location(name,path/(name+".py"))
        mod=importlib.util.module_from_spec(spec);sys.modules[name]=mod
        spec.loader.exec_module(mod)
        return mod
    return local("flag_memory"),local("flag_decoder")


def split_detectors(detections,flag_ids,regular_ids,basis,checks):
    nshots=len(detections); rr=detections[:,regular_ids]
    half=checks if basis=="X" else 2*checks
    history=np.stack([rr[:,:checks]]+
             [rr[:,half+2*t*checks:half+(2*t+1)*checks] for t in range(3)]+
             [rr[:,-checks:]],axis=1)
    flag_sector=int(basis=="X")
    flags=detections[:,flag_ids].reshape(nshots,4,2,2,checks)[:,:,flag_sector]
    return history,flags


def three(history,flags,model,old_decoder,h,o,*,physical=False):
    frozen=model.flag_intervals(flags)
    closed=np.bitwise_xor.reduce(history,axis=0).astype(np.uint8)
    baseline=[]
    for guess in (model.empty,np.bitwise_xor.reduce(frozen,axis=0)):
        residual=closed^(h@guess%2)
        update=old_decoder.decode(residual).copy() if residual.any() else model.empty
        correction=guess^update
        assert np.array_equal(h@correction%2,closed)
        baseline.append(correction)
    history_pred,_,_=model.predict(history,flags,trace=True)
    frames=np.stack([*baseline,history_pred])
    return frames if physical else (o@frames.T%2).T.astype(bool)


def pack(a):
    return np.packbits(a,axis=-1,bitorder="little")


def controls(fm,baselines,rows,geo,basis,obs,h,o,model,old):
    frame="Z" if basis=="X" else "X";r,n=h.shape
    base,fg,rg=fm.build(rows,geo,obs,basis,2,0)
    conv=base.compile_m2d_converter(skip_reference_sample=True)
    # Sector records are 3r long in each of four rounds, followed by n data.
    loc=6*r*2+(0 if basis=="X" else 3*r)+7
    records=np.zeros((3,base.num_measurements),dtype=bool)
    records[1,loc]=True;records[2,base.num_measurements-n+17]=True
    # S-propagating fault immediately after the third data interaction of one
    # last-round gadget. The following flag gates expose its three-site suffix.
    event=geo[frame][2][0]
    data=event[1] if frame=="X" else event[0]
    pattern="XI" if frame=="X" else "IZ"
    altered,_,_=fm.build(rows,geo,obs,basis,2,0,local_faults=[(frame,0,data,pattern)])
    records=np.concatenate([records,altered.reference_sample()[None,:]])
    ds,truth=conv.convert(measurements=records,separate_observables=True)
    hist,flags=split_detectors(ds,fg,rg,basis,r)
    out={}
    for i,key in enumerate(("ideal","one_check_readout_round3","one_terminal_data_flip_q17","one_spreading_check_CNOT_D3")):
        preds=three(hist[i],flags[i],model,old,h,o)
        mismatch=np.count_nonzero(preds!=truth[i],axis=1)
        assert mismatch[2]==0 and (i!=3 or flags[i].sum()==2)
        out[key]={"history_block_weights":[int(v.sum()) for v in hist[i]],
                  "flags":int(flags[i].sum()),"actual_observable_flips":int(truth[i].sum()),
                  "wrong_observable_bits":dict(zip(METHODS,map(int,mismatch)))}
    assert out["one_check_readout_round3"]["history_block_weights"]==[0,0,1,1,0]
    # A terminal logical has identical syndrome and flags to the clean case;
    # every syndrome-only decoder outputs the same as on the clean record.
    raw=np.zeros((1,base.num_measurements),dtype=bool)
    raw[0,[base.num_measurements-n+i for i in fm.TERMINAL[basis]]]=True
    ds,truth=conv.convert(measurements=raw,separate_observables=True)
    assert not ds.any() and truth.any()
    out["ten_terminal_logical_flips"]={"zero_all_detectors":True,"nonzero_observable_bits":int(truth.sum())}
    return out


def audit(project=BASE,p=.001):
    import stim
    fm,old=load_project(project)
    rows,geom=fm.build_checks();out={}
    n=fm.N;r=fm.CHECKS
    data=list(range(n));meter=list(range(n,n+r));flags=list(range(n+r,n+3*r));wires=set(data+meter+flags)
    for side in ("X","Z"):
        h=old.sparse(rows[side],n)
        layers=[pairs for _,pairs in fm.gate_layers(side,2,geom[side])]
        counts=measurement_sensitivity(h,layers,side)
        model=(1-(1-4*p/3)**counts[0]*(1-16*p/15)**counts[1]*(1-2*p)**counts[2])/2
        c=stim.Circuit()
        datagate="MX" if side=="X" else "M"
        meterprep="RX" if side=="X" else "R"; otherprep="R" if side=="X" else "RX"
        meternoise="Z_ERROR" if side=="X" else "X_ERROR";othernoise="X_ERROR" if side=="X" else "Z_ERROR"
        c.append(meterprep,data)
        c.append("TICK");c.append(meterprep,meter);c.append(meternoise,meter,p)
        c.append(otherprep,flags);c.append(othernoise,flags,p)
        c.append("DEPOLARIZE1",data,p);c.append("TICK")
        for pairs in layers:
            ts=[q for gate in pairs for q in gate]
            c.append("CX",ts);c.append("DEPOLARIZE2",ts,p)
            c.append("DEPOLARIZE1",sorted(wires-set(ts)),p);c.append("TICK")
        c.append(datagate,meter,p);c.append("M" if side=="X" else "MX",flags,p)
        c.append("DEPOLARIZE1",data,p);c.append("TICK")
        c.append(datagate,data) # terminal reference is perfect at the extraction boundary
        for i,row in enumerate(rows[side]):
            c.append("DETECTOR",[stim.target_rec(i-n-3*r)]+[stim.target_rec(q-n) for q in fm.positions(row)])
        logs=np.zeros(r);terms=0
        for op in c.detector_error_model().flattened():
            if op.type!="error":continue
            ids=[t.val for t in op.targets_copy() if t.is_relative_detector_id()]
            logs[ids]+=np.log1p(-2*op.args_copy()[0])
            terms+=1
        stim_values=-np.expm1(logs)/2
        diff=float(np.max(np.abs(stim_values-model)))
        assert diff<1.e-11
        out[side]={"tested_all_check_marginals":r,"p":p,"independent_Stim_DEM_mechanisms":terms,
                   "minmax_marginal":list(map(float,(stim_values.min(),stim_values.max()))),
                   "maximum_absolute_error":diff}
    return out


def compact_controls(raw):
    return {key:[v.get("flags",0),v.get("actual_observable_flips",v.get("nonzero_observable_bits",0)),
                 list(v["wrong_observable_bits"].values()) if "wrong_observable_bits" in v else None]
            for key,v in raw.items()}


def encode_cell(basis,p,batch,seed,det,truth,pred):
    miss=np.count_nonzero(pred!=truth[None,:,:],axis=2)
    fail=miss>0
    pairs=[]
    for a,b in ((0,1),(0,2),(1,2)):
        pairs.append([int(np.count_nonzero(fail[a]&~fail[b])),int(np.count_nonzero(~fail[a]&fail[b]))])
    return {"basis":basis,"p":p,"batch":batch,"seed":seed,
            "block_failures":fail.sum(axis=1).tolist(),"wrong_bits":miss.sum(axis=1).tolist(),
            "repaired_harmed":pairs,
            "digests":[sha256(pack(x).tobytes()).hexdigest() for x in (det,truth,*pred)]}


def replay(project,shots=128):
    fm,prev=load_project(project)
    rows,geo=fm.build_checks()
    out={"shots_per_cell":shots,"n":fm.N,"k":554,"rounds":4,"method_order":list(METHODS),
         "pair_order":["terminal/flag_only","terminal/history","flag_only/history"],
         "digest_order":["all_detectors","all_observables","terminal","flag_only","history"],
         "versions":{x:version(x) for x in ("stim","ldpc","numpy","scipy")},
         "controls":{},"cells":[]}
    for basis in ("X","Z"):
        frame="Z" if basis=="X" else "X"
        obs=fm.logical_basis(rows[frame],rows[basis])
        h,o=prev.sparse(rows[basis],fm.N),prev.sparse(obs,fm.N)
        order=np.array([[ab[1] if frame=="X" else ab[0] for ab in layer] for layer in geo[frame]]).T
        matching=[g for _,g in fm.gate_layers(basis,2,geo[basis])]
        sens=measurement_sensitivity(h,matching,basis)
        deg=np.array([4]*(4*(fm.N//5))+[8]*(fm.N//5))
        for p in GRID:
            c,fg,rg=fm.build(rows,geo,obs,basis,2,p)
            model=HistoryDecoder(h,matching,order,basis,p,deg,sensitivity=sens)
            prior=(1-(1-2*p)**2*(1-16*p/15)**(4*deg)*(1-4*p/3)**(4*(24-deg)))/2
            old=_decoder(h,prior)
            if basis not in out["controls"]:
                out["controls"][basis]=compact_controls(controls(fm,prev,rows,geo,basis,obs,h,o,model,old))
            for batch in ("initial","fresh"):
                seed=seed_for(basis,p,batch)
                det,truth=c.compile_detector_sampler(seed=seed).sample(shots,separate_observables=True)
                histories,flags=split_detectors(det,fg,rg,basis,h.shape[0])
                assert np.array_equal(np.bitwise_xor.reduce(histories,axis=1),prev.final_synd(det[:,rg],basis))
                pred=np.stack([three(y,f,model,old,h,o) for y,f in zip(histories,flags)],axis=1)
                item=encode_cell(basis,p,batch,seed,det,truth,pred)
                out["cells"].append(item)
                print(basis,p,batch,item["block_failures"],flush=True)
    check=audit(project)
    out["independent_Stim_marginal_control"]={
        b:{"tested_all_check_marginals":v["tested_all_check_marginals"],
           "maximum_absolute_error_below_1e-11":v["maximum_absolute_error"]<1.e-11} for b,v in check.items()}
    return out


if __name__=="__main__":
    root=Path(__file__).resolve().parent
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--project-files",type=Path,default=root)
    ap.add_argument("--verify",type=Path,default=root/"sequential_results.json")
    ap.add_argument("--out",type=Path)
    args=ap.parse_args()
    expected=json.loads(args.verify.read_text())
    result=replay(args.project_files.resolve(),expected["shots_per_cell"])
    if args.out:
        args.out.write_text(json.dumps(result,indent=2)+"\n")
    if result!=expected:
        raise SystemExit("Replay differs from the supplied reference. Compare --out output and pinned versions.")
    print("Verified all fixed shots, matched scores, packed-array hashes and controls.")
