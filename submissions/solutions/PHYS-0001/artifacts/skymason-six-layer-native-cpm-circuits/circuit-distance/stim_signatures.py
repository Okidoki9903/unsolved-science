#!/usr/bin/env python3
"""Export full Stim detector and logical signatures; replay explicit circuit faults."""
import argparse,json,sys
from pathlib import Path
import stim
from memory import NAMES,calendar,make

CASES=[
    ('348-58-11','Z','serial',[(7,174,551),(6,47,598),(2,357,96),(2,435,224),(3,474,300),(3,480,306)],[]),
    ('372-62-11','X','serial',[(8,9,536),(9,306,668)],[29,79,142,184,257,329]),
]
def replay(case):
    name,mode,style,cx,read=case
    c,_,_,_=make(name,mode,style,4,0)
    _,layers=calendar(name,style)
    pairs={(s,q,t) for s,q,t in cx}
    found=set(); f=stim.Circuit(); i=0; gate='Z_ERROR' if mode=='X' else 'X_ERROR'
    for op in c:
        if op.name=='CX':
            f.append(op)
            if i//len(layers)==3:
                for q,t in layers[i%len(layers)]:
                    key=(i%len(layers),q,t)
                    if key in pairs:
                        f.append(gate,[q,t],1);found.add(key)
            i+=1
        else:
            if op.name in ('MX','M') and len(op.targets_copy())==int(name.split('-')[0]) and read:
                f.append(gate,read,1)
            f.append(op)
    assert found==pairs and len(found)==len(cx) and len(set(read))==len(read)
    d,o=f.compile_detector_sampler(seed=5123).sample(16,separate_observables=True)
    assert not d.any() and o[0].any() and (o==o[0]).all()
    return dict(code=name,basis=mode,schedule=style,rounds=4,cx_faults=cx,readout_faults=read,
                verified_frames=16,detectors=d.shape[1],flipped_observables=o[0].nonzero()[0].tolist())

def export(name,mode,style,path):
    c,_,_,_=make(name,mode,style,4,.002)
    dem=c.detector_error_model(decompose_errors=False,approximate_disjoint_errors=False,
                              allow_gauge_detectors=False,flatten_loops=True)
    signatures=set()
    for op in dem:
        if op.type!='error':continue
        ds,lo=[],0
        for t in op.targets_copy():
            if t.is_relative_detector_id():ds.append(t.val)
            elif t.is_logical_observable_id():lo^=1<<t.val
            else:raise ValueError(t)
        signatures.add((tuple(sorted(ds)),lo))
    p=int(name.split('-')[0])//12
    def rotate(ds,shift):
        return tuple(sorted(j-j%p+(j%p+shift)%p for j in ds))
    dsall={d for d,_ in signatures}
    assert all(rotate(d,1) in dsall for d in dsall)
    with path.open('w') as f:
        print(dem.num_detectors,len(signatures),file=f)
        for d,l in sorted(signatures):
            root=int(d==min(rotate(d,t) for t in range(p)))
            print(root,l,len(d),*d,file=f)

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--out',type=Path,required=True)
    args=a.parse_args();args.out.mkdir(parents=True,exist_ok=True)
    (args.out/'replay.json').write_text(json.dumps([replay(c) for c in CASES],indent=2)+'\n')
    for n in NAMES:
      for b in 'XZ':
        for s in ('six','serial','pad'):
          export(n,b,s,args.out/f'{n}-{b}-{s}.txt')
