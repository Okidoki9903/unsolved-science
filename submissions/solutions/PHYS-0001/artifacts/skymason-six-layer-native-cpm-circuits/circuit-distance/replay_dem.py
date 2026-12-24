#!/usr/bin/env python3
"""Convert explicit DEM signatures to distinct physical faults and replay in Stim."""
import argparse,json
from pathlib import Path
from collections import defaultdict
import stim
from memory import make

def search_locations(buckets,used=None):
    if used is None:used=set()
    if not buckets:return []
    for key,step in buckets[0]:
        if key in used:continue
        rest=search_locations(buckets[1:],used|{key})
        if rest is not None:return [step]+rest
    return None

def trace(name,mode,schedule,signatures,rows):
    c,*_=make(name,mode,schedule,4,.002)
    file=signatures.read_text().splitlines()
    filt=stim.DetectorErrorModel()
    syndrome=set();logical=0
    for row in rows:
        _,l,s,*ds=map(int,file[row+1].split());assert len(ds)==s
        ls=[j for j in range(64) if l>>j&1]
        syndrome.symmetric_difference_update(ds);logical^=l
        filt.append('error',.002,[stim.DemTarget.relative_detector_id(j) for j in ds]+
                                  [stim.DemTarget.logical_observable_id(j) for j in ls])
    assert not syndrome and logical
    ex=c.explain_detector_error_model_errors(dem_filter=filt)
    assert len(ex)==len(rows)
    buckets=[]
    for x in ex:
        cur={}
        for loc in x.circuit_error_locations:
            assert len(loc.stack_frames)==1 and loc.flipped_measurement is None
            idx=loc.stack_frames[0].instruction_offset; op=loc.instruction_targets
            p=[(v.gate_target.pauli_type,v.gate_target.qubit_value) for v in loc.flipped_pauli_product]
            key=(idx,op.target_range_start)
            assert c[idx].name==op.gate
            step=dict(instruction=idx,tick=loc.tick_offset,noise_gate=op.gate,
                      noise_targets=[v.gate_target.qubit_value for v in op.targets_in_range],paulis=p)
            cur[key]=step
        buckets.append(sorted(cur.items()))
    chosen=search_locations(sorted(buckets,key=len))
    if chosen is None:raise ValueError('no matching on distinct physical locations')
    insert=defaultdict(list)
    for w in chosen:insert[w['instruction']].extend(w['paulis'])
    out=stim.Circuit()
    for i,op in enumerate(c):
        if op.name not in ('DEPOLARIZE1','DEPOLARIZE2','X_ERROR','Z_ERROR'):out.append(op)
        for pauli,q in insert[i]:out.append(pauli+'_ERROR',[q],1)
    d,o=out.compile_detector_sampler(seed=501).sample(16,separate_observables=True)
    expected=[j for j in range(64) if logical>>j&1]
    assert not d.any() and (o==o[0]).all() and o[0].nonzero()[0].tolist()==expected
    return dict(code=name,basis=mode,schedule=schedule,rounds=4,verified_frames=16,
                detector_count=d.shape[1],witness_rows=rows,faults=chosen,flipped_observables=expected)

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__);a.add_argument('code');a.add_argument('basis')
    a.add_argument('schedule');a.add_argument('signatures',type=Path);a.add_argument('rows',nargs='+',type=int)
    o=a.parse_args();print(json.dumps(trace(o.code,o.basis,o.schedule,o.signatures,o.rows),indent=2))
