"""Count literal circuit operations and inject finite minimum-logical readout flips."""
import argparse
from collections import Counter
import json
from pathlib import Path

import numpy as np

from block_readout import BlockReadout
from parallel_circuit import geometry, memory, resource_counts

HERE=Path(__file__).resolve().parent


def operation_counts(period,scheme):
    c,_,_,_=memory(period,"Z",.008,1,scheme)
    n=geometry(period).n
    totals=Counter()
    active_tick=False
    for op in c:
        targets=op.targets_copy()
        if op.name=="TICK":
            totals["cnotticks"]+=active_tick
            active_tick=False
        elif op.name=="CX":
            totals["cnots"]+=len(targets)//2
            totals["data_cnot_exposure"]+=sum(q.value<n for q in targets)
            active_tick=True
        elif op.name=="DEPOLARIZE1":
            totals["idles"]+=len(targets)
            totals["data_idles"]+=sum(q.value<n for q in targets)
        elif op.name=="DEPOLARIZE2":
            totals["two_qubit_noise"]+=len(targets)//2
    predicted=resource_counts(period,scheme)
    assert totals["cnots"]==totals["two_qubit_noise"]==predicted["cnots_per_round"]
    assert predicted["live_wires"]==c.num_qubits
    assert predicted["cnot_layers"]==totals["cnotticks"]
    assert predicted["total_round_ticks"]+1==c.num_ticks
    assert predicted["data_idles_per_round"]==totals["data_idles"]
    assert predicted["all_idles_per_round"]==totals["idles"]
    return dict(**predicted,physical_data_cnot_exposure=totals["data_cnot_exposure"])


def witness(period,basis,scheme,stat):
    geo=geometry(period)
    checks,stabs=(geo.hx,geo.hz) if basis=="X" else (geo.hz,geo.hx)
    kind="Z" if basis=="X" else "X"
    support=stat[kind+"_witness"]
    scorer=BlockReadout(geo.n,checks,stabs)
    observables=scorer.obs_masks()
    word=sum(1<<q for q in support)
    expected=scorer.logical_mask(word)
    assert len(support)==stat["d_"+kind] and scorer.closed(word) and expected
    clean=memory(period,basis,0,4,scheme,observables=observables)[0]
    damaged=memory(period,basis,0,4,scheme,observables=observables,final_flip=support)[0]
    conv=clean.compile_m2d_converter()
    seed=88000000+1000*period+10*int(basis=="Z")+int(scheme=="parallel")
    records=np.concatenate((damaged.reference_sample()[None,:],damaged.compile_sampler(seed=seed).sample(4)))
    d,l=conv.convert(measurements=records,separate_observables=True)
    assert not d.any() and np.all(l==l[0])
    measured=int.from_bytes(np.packbits(l[0],bitorder="little").tobytes(),"little")
    assert measured==expected
    return dict(period=period,basis=basis,schedule=scheme,rounds=4,data_qubits=geo.n,k=scorer.k,
                support=support,physical_final_readout_flips=len(support),readout_pauli=kind,
                logical_observables_flipped=measured.bit_count(),detectors_flipped=0,tested_records=len(l),
                seed=seed,all_syndrome_and_flag_detectors=clean.num_detectors)


def run():
    native=json.loads((HERE/"static_witnesses.json").read_text())
    resources=[dict(period=r["period"],schedule=scheme,**operation_counts(r["period"],scheme))
               for r in native for scheme in ("serial","parallel","padded")]
    witnesses=[witness(r["period"],b,scheme,r) for r in native for b in ("X","Z")
               for scheme in ("serial","parallel")]
    return dict(resources=resources,witnesses=witnesses)


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,required=True)
    args=ap.parse_args()
    args.out.write_text(json.dumps(run(),indent=2)+"\n")
