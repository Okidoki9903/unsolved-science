"""One-round flagged Stim verification for the five-block prime metacyclic examples.

For each memory basis track one logical. Its opposite-sector witness intersects
it oddly. No size-scaling or Monte Carlo threshold is inferred.
"""
import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import numpy as np
import stim
from flag_memory import build,exact_transfer,from_sparse,count_locations


CODES={
    "d12":(67,66,2,(1541,2078),(67,872),
           [0,67,149,821,888,955,3737,4355,4489,4571,5176,5377],
           [0,1340,1541,2658,2881,3424,3890,9152,9932,10385,10721,11247]),
    "d11":(53,52,2,(1113,1167),(159,213),
           [159,318,441,685,700,859,2969,3197,3282,3297,3615],
           [583,966,1113,1606,2113,2226,5512,6007,6095,6544,7701]),
}


def prime_rows(p,h,action,a,b):
    m=p*h
    def times(first,second):
        i,x=divmod(first,p);j,y=divmod(second,p)
        return p*((i+j)%h)+(x+pow(action,i,p)*y)%p
    inv={x:next(t for t in range(m) if times(x,t)==times(t,x)==0) for x in (*a,*b)}
    xrows=[];zrows=[]
    for kind in range(2):
        for g in range(m):
            x=[4*m+g,4*m+times(g,inv[b[kind]])]
            z=[4*m+g,4*m+times(inv[a[kind]],g)]
            for j in range(2):
                x.extend(((2*j+kind)*m+g,(2*j+kind)*m+times(a[j],g)))
                z.extend(((2*kind+j)*m+g,(2*kind+j)*m+times(g,b[j])))
            xrows.append(sorted(x)); zrows.append(sorted(z))
    return 5*m,xrows,zrows


def pair_witness(checks,stabilizers,n,terminal):
    # For d12 the published minimum opposite witnesses intersect once. If an
    # alternate target code lacks this property, solve the linear equations
    # H_op l=0 and terminal.l=1 to pick an independent observable.
    w=sum(1<<q for q in terminal)
    pivots={}
    for eq,rhs in [(r,0) for r in checks]+[(w,1)]:
        while eq:
            i=eq.bit_length()-1
            if i not in pivots:
                pivots[i]=(eq,rhs)
                break
            other,bit=pivots[i]
            eq^=other;rhs^=bit
        if not eq and rhs:
            raise ValueError("terminal pattern has no anticommuting logical")
    result=0
    for i,(eq,rhs) in sorted(pivots.items()):
        if ((eq&result).bit_count()%2)^rhs:
            result|=1<<i
    assert (result&w).bit_count()%2 and all(not (result&c).bit_count()%2 for c in checks)
    return result


def run(which,reference=None,rounds=1,shots=0):
    p,h,act,a,b,xw,zw=CODES[which]
    n,hx,hz=prime_rows(p,h,act,a,b)
    if reference:
        spec=importlib.util.spec_from_file_location("external_certificate",reference);module=importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        n2,x2,z2=module.generate(module.CODES[which])
        assert (n,hx,hz)==(n2,x2,z2)
    rows,layers=from_sparse(n,hx,hz)
    m=n//5; checks=2*m
    exact_transfer(rows,layers,2)
    result={"n":n,"known_k":m+4,"static_distance":len(xw),"rounds":rounds,
            "included_observables_per_basis":1,"matched_independent_matrix_builder":bool(reference),
            "complete_Clifford_transfer_pass":True,"bases":{}}
    for side,obs_support,terminal in (("X",xw,zw),("Z",zw,xw)):
        other="Z" if side=="X" else "X"
        termmask=sum(1<<q for q in terminal)
        assert all((row&termmask).bit_count()%2==0 for row in rows[side])
        obs=sum(1<<q for q in obs_support)
        if not (obs&termmask).bit_count()%2:
            obs=pair_witness(rows[other],rows[side],n,terminal)
        assert all((row&obs).bit_count()%2==0 for row in rows[other]) and (obs&termmask).bit_count()%2
        physical,flags,regular=build(rows,layers,[obs],side,2,.008,rounds=rounds)
        circuit=physical.without_noise()
        print(which,side,"built",circuit.num_qubits,circuit.num_detectors,flush=True)
        model=circuit.detector_error_model()
        assert (model.num_detectors,model.num_observables)==(circuit.num_detectors,1)
        # All-zero outcomes are a valid reference: CSS preparations and all
        # syndrome measurements have positive signs and the circuit adds no Pauli
        # offsets. The detector error model independently checks determinism.
        converter=circuit.compile_m2d_converter(skip_reference_sample=True)
        raw=np.zeros((2,circuit.num_measurements),dtype=bool)
        raw[1,[circuit.num_measurements-n+q for q in terminal]]=True
        ds,os=converter.convert(measurements=raw,separate_observables=True)
        assert not ds.any() and not os[0].any() and os[1,0]
        result["bases"][side]={"qubits":circuit.num_qubits,"ancillas":circuit.num_qubits-n,
                 "all_detectors":circuit.num_detectors,"flag_detectors":len(flags),
                 "syndrome_detectors":len(regular),"detector_error_model_pass":True,
                 "CNOT_layers_per_round":20,"CNOTs_per_round":20*checks,"terminal_witness":terminal,
                 "terminal_weight":len(terminal),"observable_weight":obs.bit_count(),
                 "observed_and_terminal_intersection":(obs&termmask).bit_count(),
                 "detector_flips":0,"observed_logical_flips":1,"ideal_circuit_sha256":sha256(str(circuit).encode()).hexdigest()}
        if shots:
            seed=594000+rounds*20+len(xw)*2+int(side=="Z")
            sim=stim.FlipSimulator(batch_size=shots,num_qubits=physical.num_qubits,seed=seed)
            sim.do(physical)
            a=sim.get_detector_flips();b=sim.get_observable_flips()
            assert a.shape==(circuit.num_detectors,shots) and b.shape==(1,shots)
            result["bases"][side]["depolarizing_sanity"]={"p":.008,"shots":shots,"seed":seed,
                    "flags_on_all_shots":int(a[flags].sum()),"shots_with_any_flag":int(a[flags].any(axis=0).sum()),
                    "other_detector_flips":int(a[regular].sum()),"raw_single_observable_flips":int(b.sum()),
                    "postselected_shots":0,"physical_locations":count_locations(physical),
                    "noisy_circuit_sha256":sha256(str(physical).encode()).hexdigest()}
    return result


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--code",choices=CODES,default="d12")
    ap.add_argument("--compare-certificate",type=Path)
    ap.add_argument("--rounds",type=int,default=1)
    ap.add_argument("--shots",type=int,default=0)
    ap.add_argument("--out",type=Path,required=True)
    a=ap.parse_args();a.out.write_text(json.dumps(run(a.code,a.compare_certificate,a.rounds,a.shots),indent=2)+"\n")
