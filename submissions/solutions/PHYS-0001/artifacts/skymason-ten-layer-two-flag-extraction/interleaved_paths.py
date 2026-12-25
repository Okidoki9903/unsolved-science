"""Audit the emitted parallel Stim circuit, including correlated single-CNOT fault controls.

Run beside parallel_circuit.py or pass --models pointing to its directory.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import sys

import numpy as np
import stim


def mask(qubits):
    return sum(1 << int(q) for q in qubits)


def echelon(rows):
    pivots={}
    for v in rows:
        while v:
            low=v&-v
            if low not in pivots:
                pivots[low]=v
                break
            v ^= pivots[low]
    return pivots


def trivial(v,pivots):
    while v:
        low=v&-v
        if low not in pivots: return False
        v^=pivots[low]
    return True


def registers(q,n,c):
    if q<n: return ("data",q)
    reg,r=divmod(q-n,c)
    return "XZ"[reg//3],reg%3,r  # meter is register 0; subsequent two are flags


def parse_native(circuit,n,c):
    layers=[]
    by_owner={s:[] for s in range(c*2)}
    for op in circuit:
        if op.name!="CX": continue
        ends=[x.value for x in op.targets_copy()]
        if len(set(ends))!=len(ends): raise ValueError("CNOT layer is not a matching")
        layer=[]
        for u,v in zip(ends[::2],ends[1::2]):
            label_u=registers(u,n,c)
            if label_u[0]=="X" and label_u[1]==0:
                side="X"; meter,w=u,v
            else:
                side="Z"; meter,w=v,u
            a,reg,row=registers(meter,n,c)
            assert a==side and reg==0
            other=registers(w,n,c)
            assert other[0]=="data" or (other[0]==side and other[1] in (1,2) and other[2]==row)
            owner=row+c*(side=="Z")
            s=(side,row,meter,w,u,v)
            by_owner[owner].append(s)
            layer.append(s)
        assert {r+c*(s=="Z") for s,r,*_ in layer}==set(by_owner)
        layers.append(layer)
    assert len(layers)==10
    for row in by_owner.values():
        data=[v[3] for v in row if v[3]<n]
        private=[v[3] for v in row if v[3]>=n]
        assert len(data)==len(set(data))==6 and sorted(Counter(private).values())==[2,2]
    return layers,by_owner


def ideal_transfer(layers,hx,hz,n,c,width):
    actual=[1<<i for i in range(width)]
    for layer in layers:
        for side,row,meter,target,u,v in layer: actual[v]^=actual[u]
    expected=[1<<i for i in range(width)]
    for i,row in enumerate(hx):
        for q in row: expected[q]^=1<<(n+i)
    for i,row in enumerate(hz):
        expected[n+3*c+i]^=mask(row)
    return sum((a^e).bit_count() for a,e in zip(actual,expected))


def cones(layers,n,c,width):
    """All data/flag effects at every cut; meter outputs deliberately excluded."""
    for comp in ("X","Z"):
        output=[0]*width
        for q in range(n): output[q]=1<<q
        for q in range(n,width):
            side,reg,r=registers(q,n,c)
            if side==comp and reg:
                output[q]=1<<(n+(reg-1)*c+r)
        global_reach=output.copy()
        local_prediction=output.copy()
        for layer in reversed(layers):
            for side,row,meter,w,u,v in layer:
                if comp=="X": global_reach[u]^=global_reach[v]
                else: global_reach[v]^=global_reach[u]
                if side==comp: local_prediction[meter]^=output[w]
            assert global_reach==local_prediction, "data or flag error escaped its owning gadget"
    gates=sum(map(len,layers))
    return {"cut_wire_sites":(len(layers)+1)*width,
            "single_wire_Paulis_certified_by_linearity":3*(len(layers)+1)*width,
            "all_two_wire_post_CNOT_Paulis_certified_by_linearity":15*gates,
            "data_or_foreign_flag_transfer_mismatches":0}


def flag_detectors(circuit,n,c):
    records=[]
    count=0
    visits=Counter()
    fmap={}
    for op in circuit:
        if op.name in ("MX","M"):
            for t in op.targets_copy():
                q=t.value
                tag=registers(q,n,c)
                if tag[0]!="data" and tag[1]:
                    side,j,r=tag
                    index=(visits[q],side,j,r)
                    visits[q]+=1
                else:
                    index=None
                records.append(index)
        elif op.name=="DETECTOR":
            ts=op.targets_copy()
            if len(ts)==1 and records[ts[0].value] is not None:
                fmap[count]=records[ts[0].value]
            count+=1
    return fmap


def inject_and_check(circuit,by_owner,n,c,rounds,basis,kind,hidden,rows,shots):
    frame="Z" if basis=="X" else "X"
    gate_index=(rounds-1)*10+5
    if kind=="data":
        spreading=None
        data=q=4*(n//5)
        expected=1<<q
    else:
        side=kind
        owner=c*(side=="Z")
        local=by_owner[owner]
        spreading=local[4]
        _,_,meter,data,_,_=spreading
        assert data<n and sum(a[3]<n for a in local[:5])==3
        suffix=[a[3] for a in local[5:] if a[3]<n]
        assert len(suffix)==3
        expected=mask(suffix) if frame==kind else 1<<data
    altered=stim.Circuit()
    seen=0
    for op in circuit:
        if op.name=="CX" and seen==(rounds-1)*10 and kind=="data":
            altered.append("Y",[q])
        altered.append(op)
        if op.name=="CX":
            seen+=1
            if kind!="data" and seen==gate_index:
                # Meter Y has one spreading component; the opposite data Pauli
                # is a simultaneous error on the same active two-qubit channel.
                altered.append("Y",[meter])
                altered.append("Z" if side=="X" else "X",[data])
            if hidden and seen==rounds*10:
                start=n+3*c*(side=="Z")
                altered.append(side,[start+c,start+2*c])
    assert seen==rounds*10
    raw=altered.compile_sampler(seed=870004+int(basis=="X")+2*int(hidden)).sample(shots)
    y=circuit.compile_m2d_converter().convert(measurements=raw,separate_observables=True)[0]
    fmap=flag_detectors(circuit,n,c)
    assert len(fmap)==rounds*4*c
    expected_flags=set() if hidden or kind=="data" else {(rounds-1,side,1,0),(rounds-1,side,2,0)}
    for trace in y:
        flags={fmap[i] for i in np.flatnonzero(trace) if i in fmap}
        assert flags==expected_flags,flags
    basis_s=echelon(mask(row) for row in rows[frame])
    assert not trivial(expected,basis_s)
    for row in raw[:,-n:]:
        physical=int.from_bytes(np.packbits(row,bitorder="little").tobytes(),"little")
        assert trivial(physical^expected,basis_s)
        assert not trivial(physical,basis_s)
    return {"basis":basis,"fault":kind,"source":"data idle following ancillary preparation in the final round" if kind=="data" else "post-CNOT meter Y and opposite-type data Pauli at tick 5, row 0, final round",
            "masked_by_two_own_flag_readout_faults":hidden,"physical_fault_count":1+2*hidden,
            "nonzero_flags":len(expected_flags),"expected_data_support":list(i for i in range(n) if expected>>i&1),
            "all_shots_agree":shots}


def run(memory,period,rounds,shots):
    c0,_,hx,hz=memory(period,"X",0,rounds=1,schedule="parallel")
    n=c0.num_qubits*5//17; c=len(hx); width=c0.num_qubits
    assert n+c*6==width
    layers,by_owner=parse_native(c0,n,c)
    discrepancy=ideal_transfer(layers,hx,hz,n,c,width)
    assert discrepancy==0
    negative=None
    for i in range(len(layers)-1):
        trial=layers.copy(); trial[i],trial[i+1]=trial[i+1],trial[i]
        errors=ideal_transfer(trial,hx,hz,n,c,width)
        if errors:
            negative={"swapped_ticks":[i+1,i+2],"wrong_transfer_coefficients":errors}
            break
    assert negative is not None
    cone=cones(layers,n,c,width)
    probes=[]
    for basis in ("X","Z"):
        clean,_,_,_=memory(period,basis,0,rounds=rounds,schedule="parallel")
        clean.detector_error_model(decompose_errors=False,approximate_disjoint_errors=False)
        ideal=clean.compile_detector_sampler(seed=810001).sample(shots)
        assert not np.any(ideal)
        for kind,hidden in [("data",False),("X",False),("X",True),("Z",False),("Z",True)]:
            probes.append(inject_and_check(clean,by_owner,n,c,rounds,basis,kind,hidden,{"X":hx,"Z":hz},shots))
    return {"period":period,"n":n,"width":width,"rounds_in_Stim_controls":rounds,"entangling_layers":len(layers),
            "ideal_transfer_matrix_discrepancies":discrepancy,"invalid_schedule_control":negative,
            "raw_Pauli_cones_for_one_full_round":cone,"ideal_clean_shots_per_basis":shots,"injected_controls":probes}


def main():
    here=Path(__file__).resolve().parent
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--models",type=Path,default=here if (here/"parallel_circuit.py").is_file() else here.parent/"core")
    parser.add_argument("--period",type=int,default=1)
    parser.add_argument("--rounds",type=int,default=4)
    parser.add_argument("--shots",type=int,default=4)
    parser.add_argument("--out",type=Path)
    parser.add_argument("--suite",action="store_true",help="include local row costs and the T1/T10 four-round controls")
    args=parser.parse_args()
    sys.path.insert(0,str(args.models.resolve()))
    from parallel_circuit import memory
    if args.suite:
        from concurrent_flag_costs import audit_calendar
        local=audit_calendar(json.loads((args.models/"calendar.json").read_text()))
        report={"rounds":args.rounds,"Stim_shots_per_injected_control":args.shots,"local_flag_costs":local,"sizes":[]}
        for size in (1,10):
            entry=run(memory,size,args.rounds,args.shots)
            # All checks compare algebraic invariants against allowed ideal randomness.
            report["sizes"].append(entry)
    else:
        report=run(memory,args.period,args.rounds,args.shots)
    report=json.dumps(report,indent=2)+"\n"
    if args.out: args.out.write_text(report)
    else: print(report,end="")


if __name__=="__main__":
    main()
