"""Direct mixed-circuit controls for the three-herald conditional table."""
import json
from pathlib import Path

import numpy as np
from herald import BlockReadout, echelon, fault_model, geometry, memory, to_mask
from three import joint_tables


def direct(period=1,basis="X",p=.0015):
    geo=geometry(period)
    circuit,selected,hx,hz=memory(period,basis,p,4,"parallel")
    checks,stabs=(hx,hz) if basis=="X" else (hz,hx)
    scorer=BlockReadout(geo.n,checks,stabs)
    model=fault_model(circuit,selected,geo.n,basis,echelon(to_mask(s) for s in stabs))
    chosen,_,_,conditioned,_=joint_tables(circuit,selected,model)
    order={int(old):i for i,old in enumerate(selected)}
    h=model.H.tocsc()
    f=model.F.tocsc()
    keys={}
    logical=[]
    for j in range(h.shape[1]):
        keys[tuple(sorted(h.indices[h.indptr[j]:h.indptr[j+1]]))]=j
        terminal=f.indices[f.indptr[j]:f.indptr[j+1]]
        logical.append(scorer.logical_mask(to_mask(terminal)))
    marked=sorted(set(int(x) for x in np.linspace(0,model.H.shape[1]-1,29)))
    lookup={}
    for j in marked:
        for i,v in enumerate(chosen[j]):
            if v<circuit.num_detectors:
                lookup.setdefault(int(v),[]).append((j,1<<i))
    dist={j:np.eye(1,16,dtype=float).reshape(16) for j in marked}
    permutations={direction:np.arange(16)^direction for direction in range(1,16)}
    circuit,_,_,_=memory(period,basis,p,4,"parallel",observables=scorer.obs_masks())
    direct_model=circuit.detector_error_model(decompose_errors=False,approximate_disjoint_errors=False)
    count=0
    for op in direct_model.flattened():
        if op.type!="error":
            continue
        coeff=op.args_copy()[0]
        targets=op.targets_copy()
        det=[t.val for t in targets if t.is_relative_detector_id()]
        obs=sum(1<<t.val for t in targets if t.is_logical_observable_id())
        key=tuple(sorted(order[v] for v in det if v in order))
        col=keys[key] if key else None
        if obs!=(logical[col] if col is not None else 0):
            raise AssertionError("A direct full-model mechanism has an inconsistent logical action")
        count+=1
        pattern={col:8} if col in dist else {}
        for v in det:
            for j,bit in lookup.get(v,[]):
                pattern[j]=pattern.get(j,0)|bit
        for j,event in pattern.items():
            a=dist[j]
            dist[j]=(1-coeff)*a+coeff*a[permutations[event]]
    worst=0.
    states=0
    for j,distribution in dist.items():
        for state in range(8):
            mass=distribution[state]+distribution[state|8]
            if mass:
                q=distribution[state|8]/mass
                worst=max(worst,abs(q-conditioned[state,j]))
                states+=1
    if worst>2e-12:
        raise AssertionError(f"Direct marginalization differs by {worst}")
    return dict(period=period,basis=basis,n=geo.n,k=scorer.k,model_directions=count,
                all_projected_columns_agree_with_every_logical_action=True,
                directly_conditioned_columns=len(marked),positive_herald_patterns_tested=states,
                direct_conditional_max_error=worst)


if __name__=="__main__":
    here=Path(__file__).resolve().parent
    models=[direct(basis=b) for b in ("X","Z")]
    one=json.loads((here/"smoke.json").read_text())
    three=json.loads((here/"three-smoke.json").read_text())
    for a,b in zip(one["banks"],three["banks"]):
        assert a["seed"]==b["seed"] and a["terminal_sha256"]==b["terminal_sha256"] and a["detector_sha256"]==b["detector_sha256"]
        assert [v[:2] for v in a["wrong_logicals"]]==[v[:2] for v in b["wrong_logicals"]]
    result=dict(direct_physical_checks=models,smoke_baseline_and_one_herald_reproduced=True)
    (here/"three-controls.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result))
