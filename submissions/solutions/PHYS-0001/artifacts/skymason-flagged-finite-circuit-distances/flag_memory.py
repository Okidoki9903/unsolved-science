"""Exact-transfer, noisy Stim and injected-fault checks for flagged [[2750,554,10]] memory.

This standalone script uses Stim and NumPy, with no external data. It reconstructs
the static code of Unsolved Science pull request 3875. The ancillary registers are
reset and reused between the X and Z measurement phases.
"""
import argparse
from collections import Counter
from hashlib import sha256
from importlib.metadata import version
import json
from pathlib import Path

import numpy as np
import stim

M=550
N=5*M
CHECKS=2*M
ROUNDS=4
PROBABILITY=.008
ORDERS={
  0:("D1","D2","D3","D4","D5","D6"),
  1:("D1","F1","D2","D3","D4","D5","F1","D6"),
  2:("D1","F1","D2","F2","D3","D4","F1","D5","F2","D6"),
}
TERMINAL={"X":[0,5,114,119,223,228,332,337,441,446],
          "Z":[0,5,110,115,220,225,330,335,440,445]}
# Bare serial circuit-distance-eight counterexamples. Ancilla indices are
# translated to the common, reset-between-sectors meter register below.
# Each tuple is (sector, check row, data, Pauli) in physical CNOT target order.
HOOK8={
  "X":([100,540,1200,1205],
       [("Z",q,q,"ZZ") for q in (89,138,287,406)]),
  "Z":([],[("Z",60,60,"XX"),("Z",57,607,"XX"),("Z",175,725,"XX"),
           ("Z",294,844,"XX"),("Z",356,906,"XX"),("Z",538,1088,"XX"),
           ("X",175,175,"XX"),("X",356,356,"XX")]),
}


def group(x,y):
    xe,xz=divmod(x,10)
    ye,yz=divmod(y,10)
    xe,xr=divmod(xe,11)
    ye,yr=divmod(ye,11)
    return 10*((xr+pow(3,xe,11)*yr)%11+11*((xe+ye)%5))+(xz+yz)%10


def build_checks():
    a=(119,249);b=(115,247)
    inv={s:next(q for q in range(M) if group(s,q)==group(q,s)==0) for s in (*a,*b)}
    # In each sector these per-check triples of two-neighbor data blocks
    # give six complete conflict-free layers. Number 4 denotes V.
    blocks={"X":((4,2,0),(3,1,4)),"Z":((1,4,0),(3,2,4))}
    rows={};layers={}
    for side in ("X","Z"):
        rows[side]=[]
        layers[side]=[[] for _ in range(6)]
        for t in range(2):
            for g in range(M):
                word=[]
                for bnum in blocks[side][t]:
                    i,j=divmod(bnum,2)
                    if bnum==4:
                        other=group(g,inv[b[t]]) if side=="X" else group(inv[a[t]],g)
                    elif side=="X":
                        assert j==t
                        other=group(a[i],g)
                    else:
                        assert i==t
                        other=group(g,b[j])
                    word.extend((bnum*M+g,bnum*M+other))
                assert len(set(word))==6
                row=t*M+g
                rows[side].append(sum(1<<q for q in word))
                for k,q in enumerate(word):
                    s=N+row
                    layers[side][k].append((s,q) if side=="X" else (q,s))
        for layer in layers[side]:
            assert len(layer)==CHECKS and len({q for pair in layer for q in pair})==2*CHECKS
    assert all((x&z).bit_count()%2==0 for x in rows["X"] for z in rows["Z"])
    return rows,layers


def from_sparse(n,hx,hz):
    """Build the six data matchings per sector from arbitrary five-block Cayley rows."""
    m=n//5
    if n!=5*m or len(hx)!=len(hz) or len(hx)!=2*m:
        raise ValueError("expected five equal data blocks and two check types per sector")
    jobs={"X":((4,2,0),(3,1,4)),"Z":((1,4,0),(3,2,4))}
    rows={}; layers={}
    for side,raw in (("X",hx),("Z",hz)):
        rows[side]=[];layers[side]=[[] for _ in range(6)]
        for r,sites in enumerate(raw):
            t,g=divmod(r,m)
            assert len(sites)==len(set(sites))==6 and all(0<=q<n for q in sites)
            rows[side].append(sum(1<<q for q in sites))
            ordered=[]
            for b in jobs[side][t]:
                pair={q for q in sites if q//m==b}
                anchor=b*m+g
                assert len(pair)==2 and anchor in pair
                ordered.extend((anchor,(pair-{anchor}).pop()))
            for k,q in enumerate(ordered):
                anc=n+r
                layers[side][k].append((anc,q) if side=="X" else (q,anc))
        for col in layers[side]:
            assert len(col)==2*m and len({q for pair in col for q in pair})==4*m
    return rows,layers


def positions(mask):
    while mask:
        bit=mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def reduce_row(row, pivots):
    while row and row.bit_length()-1 in pivots:
        row ^= pivots[row.bit_length()-1]
    return row


def echelon(rows):
    pivots={}
    for row in rows:
        v=reduce_row(row,pivots)
        if v:
            pivots[v.bit_length()-1]=v
    return pivots


def logical_basis(checks,stabilizers):
    pivots,span=echelon(checks),echelon(stabilizers)
    assert len(pivots)==len(span)==1098
    result=[]
    equations=sorted(pivots.items())
    for f in range(N):
        if f in pivots:
            continue
        word=1<<f
        for i,row in equations:
            if (word&row).bit_count()%2:
                word|=1<<i
        reduced=reduce_row(word,span)
        if reduced:
            span[reduced.bit_length()-1]=reduced
            result.append(word)
    assert len(result)==554
    return result


def gate_layers(side,number,datalayers):
    checks=len(datalayers[0])
    n=5*(checks//2)
    out=[]
    for label in ORDERS[number]:
        index=int(label[1])-1
        if label[0]=="D":
            gates=datalayers[index]
        else:
            flags=n+(1+index)*checks
            gates=[(n+r,flags+r) if side=="X" else (flags+r,n+r) for r in range(checks)]
        assert len(gates)==checks and len({q for ab in gates for q in ab})==2*checks
        out.append((label,gates))
    return out


def exact_transfer(data_rows,datalayers,number):
    checks=len(data_rows["X"])
    n=5*(checks//2)
    total=n+(1+number)*checks
    # Row supports of this sparse full Clifford transfer stay small.
    for side in ("X","Z"):
        transfer=[{q} for q in range(total)]
        for _,gates in gate_layers(side,number,datalayers[side]):
            for control,target in gates:
                transfer[target].symmetric_difference_update(transfer[control])
        expected=[{q} for q in range(total)]
        for r,row in enumerate(data_rows[side]):
            if side=="Z":
                expected[n+r].update(positions(row))
            else:
                for q in positions(row):
                    expected[q].add(n+r)
        assert transfer==expected


def build(rows,geom,observables,basis,nflags,p,*,terminal=(),local_faults=(),rounds=ROUNDS):
    checks=len(rows["X"])
    n=5*(checks//2)
    assert 2*(n//5)==checks==len(rows["Z"])
    c=stim.Circuit()
    data=list(range(n)); syndrome=list(range(n,n+checks))
    fqubits=list(range(n+checks,n+(nflags+1)*checks))
    wires=set(data+syndrome+fqubits)
    prev={};flag_det=[]; regular_det=[];det_count=0
    requested={(s,r,d):pauli for s,r,d,pauli in local_faults}
    used=[];tot=0
    def prep(q,b):
        if q:
            c.append("RX" if b=="X" else "R",q)
            if p:
                c.append("Z_ERROR" if b=="X" else "X_ERROR",q,p)
    def idle(q):
        if p and q:
            c.append("DEPOLARIZE1",q,p)
    def det(indices,sink):
        nonlocal det_count
        sink.append(det_count)
        det_count+=1
        c.append("DETECTOR",[stim.target_rec(i-tot) for i in indices])
    prep(data,basis)
    c.append("TICK")
    for round_id in range(rounds):
        for side in ("X","Z"):
            opposite="Z" if side=="X" else "X"
            prep(syndrome,side)
            prep(fqubits,opposite)
            idle(data)
            c.append("TICK")
            for label,gates in gate_layers(side,nflags,geom[side]):
                ends=[q for pair in gates for q in pair]
                c.append("CX",ends)
                if p:
                    c.append("DEPOLARIZE2",ends,p)
                if requested and round_id==rounds-1 and label[0]=="D":
                    for a,b in gates:
                        anc,d=(a,b) if side=="X" else (b,a)
                        key=(side,anc-n,d)
                        if key in requested:
                            pat=requested[key]
                            assert len(pat)==2
                            for q,pauli in zip((a,b),pat):
                                if pauli!="I":
                                    c.append(pauli,[q])
                            used.append(key)
                idle(sorted(wires-set(ends)))
                c.append("TICK")
            c.append("MX" if side=="X" else "M",syndrome,p)
            synd_indices=list(range(tot,tot+checks));tot+=checks
            if fqubits:
                c.append("M" if side=="X" else "MX",fqubits,p)
                flags=list(range(tot,tot+len(fqubits)));tot+=len(flags)
                for v in flags:
                    det([v],flag_det)
            if round_id:
                for old,new in zip(prev[side],synd_indices):
                    det([new,old],regular_det)
            elif side==basis:
                for new in synd_indices:
                    det([new],regular_det)
            prev[side]=synd_indices
            idle(data)
            c.append("TICK")
    if terminal:
        c.append("Z" if basis=="X" else "X",terminal)
    c.append("MX" if basis=="X" else "M",data,p)
    first=tot;tot+=n
    for r,row in enumerate(rows[basis]):
        det([first+q for q in positions(row)]+[prev[basis][r]],regular_det)
    for j,row in enumerate(observables):
        c.append("OBSERVABLE_INCLUDE",[stim.target_rec(q-n) for q in positions(row)],j)
    assert set(used)==set(requested) and len(used)==len(requested)
    assert tot==c.num_measurements and len(regular_det)==2*rounds*checks
    assert len(flag_det)==(2*rounds*checks*nflags) and c.num_observables==len(observables)
    return c,np.array(flag_det,dtype=np.int64),np.array(regular_det,dtype=np.int64)


def read_witness(clean,damaged,flags,regular,seed):
    # A Pauli insertion has deterministic binary signature. The ideal converter
    # reads every physical flag as well as all temporal and terminal syndromes.
    converter=clean.compile_m2d_converter()
    raw=damaged.compile_sampler(seed=seed).sample(4)
    raw=np.concatenate((damaged.reference_sample()[None,:],raw))
    ds,ls=converter.convert(measurements=raw,separate_observables=True)
    assert np.all(ds==ds[0]) and np.all(ls==ls[0])
    return {"flag_detectors_flipped":np.flatnonzero(ds[0,flags]).tolist(),
            "other_detector_flips":int(ds[0,regular].sum()),
            "observable_flips":np.flatnonzero(ls[0]).tolist(),"independent_samples":4,"seed":seed}


def count_locations(c):
    counts=Counter()
    for op in c:
        n=len(op.targets_copy())
        if op.name=="DEPOLARIZE2":
            counts["two_qubit_channels"]+=n//2
        elif op.name=="DEPOLARIZE1":
            counts["idle_channels"]+=n
        elif op.name in ("X_ERROR","Z_ERROR"):
            counts["preparations"]+=n
        elif op.name in ("MX","M"):
            counts["readouts"]+=n
    counts["nonidentity_single_location_outcomes"]=(15*counts["two_qubit_channels"]+
             3*counts["idle_channels"]+counts["preparations"]+counts["readouts"])
    return dict(counts)


def run(out):
    rows,layers=build_checks()
    report={"code":"[[2750,554,10]]","rounds":ROUNDS,"versions":{p:version(p) for p in ("numpy","stim")},
            "native_ranks":[1098,1098],"experiments":{}}
    for nflags in (0,1,2):
        exact_transfer(rows,layers,nflags)
    for b,basis in enumerate(("X","Z")):
        other="Z" if basis=="X" else "X"
        logicals=logical_basis(rows[other],rows[basis])
        for nflags in (0,1,2):
            key=basis+str(nflags)
            c,flags,regular=build(rows,layers,logicals,basis,nflags,PROBABILITY)
            clean=c.without_noise()
            seed=975000+b*100+nflags*10
            dem=clean.detector_error_model()
            assert dem.num_detectors==c.num_detectors and dem.num_observables==554
            ideal,io=clean.compile_detector_sampler(seed=seed).sample(16,separate_observables=True)
            assert not ideal.any() and not io.any()
            t,_,_=build(rows,layers,logicals,basis,nflags,0,terminal=TERMINAL[basis])
            ten=read_witness(clean,t,flags,regular,seed+1)
            assert not ten["flag_detectors_flipped"] and not ten["other_detector_flips"] and ten["observable_flips"]
            term,events=HOOK8[basis]
            t,_,_=build(rows,layers,logicals,basis,nflags,0,terminal=term,local_faults=events)
            eight=read_witness(clean,t,flags,regular,seed+2)
            assert not eight["other_detector_flips"] and eight["observable_flips"]
            if nflags==2:
                assert eight["flag_detectors_flipped"]
            if not nflags:
                assert not eight["flag_detectors_flipped"]
            ds,ls=c.compile_detector_sampler(seed=seed+3).sample(32,separate_observables=True)
            noisy={"p":PROBABILITY,"shots":32,"flags_observed_across_all_shots":int(ds[:,flags].sum()),
                   "shots_with_any_flag":int(ds[:,flags].any(axis=1).sum()),"regular_detector_flips":int(ds[:,regular].sum()),
                   "unprocessed_logical_flips":int(ls.sum()),"postselected_shots":0,"seed":seed+3}
            entry={"width":c.num_qubits,"data_qubits":N,"ancilla_qubits":c.num_qubits-N,"entangling_layers_per_round":2*len(ORDERS[nflags]),
                   "CNOTs_per_round":2*len(ORDERS[nflags])*CHECKS,"regular_detectors":len(regular),
                   "flag_detectors":len(flags),"all_detectors":c.num_detectors,"measurements":c.num_measurements,"observables":c.num_observables,
                   "physical_locations":count_locations(c),"ideal_clean_shots":16,"ideal_seed":seed,
                   "Stim_ideal_determinism_pass":True,"complete_Clifford_transfer_pass":True,
                   "ten_terminal_readout_witness":ten,"eight_fault_bare_control":eight,"unpostselected_noisy_samples":noisy,
                   "circuit_sha256":sha256(str(c).encode()).hexdigest()}
            report["experiments"][key]=entry
            out.write_text(json.dumps(report,indent=2)+"\n")
            print(key,c.num_qubits,c.num_detectors,"eight-fault flag count",len(eight["flag_detectors_flipped"]),"ten-fault logicals",len(ten["observable_flips"]),flush=True)
    return report


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,required=True)
    a=ap.parse_args();run(a.out)
