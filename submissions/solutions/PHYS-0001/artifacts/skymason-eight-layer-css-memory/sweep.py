import argparse,json,time,hashlib
from concurrent.futures import ProcessPoolExecutor
from importlib.metadata import version
from pathlib import Path
import numpy as np
from three import joint_tables
from herald import BlockReadout,Terminal,echelon,fault_model,guess,ldpc,reduce_row,to_mask
import parallel_circuit
import eight
from short_decoder import ShortTerminal

def run(z):
    period,basis,depth,p,shots,bank=z
    s=271000000+int(round(p*1000000))*10000+1000*depth+100*bank+10*period+int(basis=='Z')
    sim={8:eight,10:parallel_circuit}[depth]
    geo=sim.geometry(period)
    circuit,selected,hx,hz=sim.memory(period,basis,p)
    ideal,ideal_selected,*_=sim.memory(period,basis,0)
    assert circuit.num_detectors==ideal.num_detectors and np.array_equal(selected,ideal_selected)
    ideal.detector_error_model()
    assert not ideal.compile_detector_sampler(seed=111).sample(8).any()
    checks,stabs=(hx,hz) if basis=='X' else (hz,hx)
    pivots=echelon(to_mask(row) for row in stabs)
    scorer=BlockReadout(geo.n,checks,stabs)
    tm=time.perf_counter()
    model=fault_model(circuit,selected,geo.n,basis,pivots)
    terminal=(ShortTerminal if depth==8 else Terminal)(geo,checks,basis,p,4,'parallel')
    heralds,p0,p1,conditioned,summary=joint_tables(circuit,selected,model)
    column=np.arange(heralds.shape[0])
    params=dict(error_channel=model.priors.tolist(),max_iter=15,bp_method='minimum_sum',ms_scaling_factor=.75,schedule='parallel',omp_thread_count=1,input_vector_type='syndrome')
    solvers=[ldpc.BpDecoder(model.H,**params) for _ in range(2)]
    raw=circuit.compile_sampler(seed=s).sample(shots)
    events,_=circuit.compile_m2d_converter(skip_reference_sample=True).convert(measurements=raw,separate_observables=True)
    det=events[:,selected].astype(np.uint8)
    extra=np.pad(events,((0,0),(0,1)),constant_values=False)
    final=raw[:,-geo.n:].astype(np.uint8)
    weights=[]
    for i,y in enumerate(det):
        z0,z1,z2=extra[i,heralds].astype(np.uint8).T
        solvers[1].update_channel_probs(conditioned[z0+2*z1+4*z2,column])
        if not np.array_equal((terminal.h@final[i])%2,terminal.total(y)):
            raise AssertionError('Terminal detector check failed.')
        wrong=[]
        for solver in solvers:
            pred=guess(y,solver,model,terminal)
            err=int.from_bytes(np.packbits(pred^final[i],bitorder='little').tobytes(),'little')
            w=scorer.logical_mask(err).bit_count()
            assert bool(w)==bool(reduce_row(err,pivots))
            wrong.append(w)
        weights.append(wrong)
    r=dict(period=period,basis=basis,depth=depth,p=p,seed=s,bank=bank,shots=shots,n=geo.n,k=scorer.k,fails=np.count_nonzero(weights,axis=0).tolist(),
        mean_wrong=np.mean(weights,axis=0).tolist(),weight_records=weights,calibration=summary,timing_s=round(time.perf_counter()-tm,3),
        resources=sim.resource_counts(period,'parallel'), circuit_sha256=hashlib.sha256(str(circuit).encode()).hexdigest(),
        library_versions={lib:version(lib) for lib in ('stim','ldpc','numpy','scipy')})
    Path(f'sweep_{round(p*1000000):05d}_{period}{basis}_{depth}_{bank}_{shots}.json').write_text(json.dumps(r))
    print({k:r[k] for k in ('period','basis','depth','seed','shots','fails','timing_s')},flush=True)
    return r

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--shots',type=int,required=True);ap.add_argument('--banks',type=int,default=1)
    ap.add_argument('--p',nargs='+',type=float,required=True);ap.add_argument('--workers',type=int,default=4);ap.add_argument('--smoke',action='store_true');a=ap.parse_args()
    jobs=[(T,B,D,p,a.shots,i) for p in a.p for T in ([1] if a.smoke else [5,6]) for B in ('X','Z') for D in (8,10) for i in range(a.banks)]
    with ProcessPoolExecutor(max_workers=a.workers) as e:
        list(e.map(run,jobs))
