"""Compare calibrated fault predictions with a DEM of the *original* physical circuit.

This audit gives the decoder no data bits. It appends measurement-parity
detectors only in an independent validation circuit. The appended parities span
the terminal frame modulo the relevant stabilizers at T1.
"""
import argparse
from collections import defaultdict
import json
import math

import numpy as np
import stim

from physical_dem import build_model


def indices(word):
    while word:
        low = word & -word
        yield low.bit_length() - 1
        word ^= low


def word_from_array(a):
    return int.from_bytes(np.packbits(a, bitorder="little").tobytes(), "little")


def independent_detector_order(circuit, n, checks, rounds, basis):
    """Classify each raw detector by the wire, basis and round of its measurements."""
    opposite = "XZ"[basis == "X"]
    records = []
    keys = {}
    ticks = {"X":-1,"Z":-1}
    number = 0
    for op in circuit:
        if op.name in ("M","MX"):
            wires = [t.value for t in op.targets_copy()]
            side_of_meter = "X" if op.name == "MX" else "Z"
            if wires[0] < n:
                assert all(q < n for q in wires)
                records.extend(("data",q) for q in wires)
            elif wires[0] < n + checks:
                assert all(n <= q < n+checks for q in wires)
                t = ticks[side_of_meter] = ticks[side_of_meter] + 1
                records.extend(("meter",side_of_meter,t,q-n) for q in wires)
            else:
                side = "XZ"[side_of_meter == "X"]
                for q in wires:
                    plane, r = divmod(q-n-checks,checks)
                    records.append(("flag",side,ticks[side],plane,r))
        if op.name != "DETECTOR":
            continue
        look = [records[t.value] for t in op.targets_copy()]
        if look[0][0] == "flag":
            kind, side, t, plane, r = look[0]
            assert len(look) == 1
            if side == opposite: keys[(1,t,plane,r)] = number
        else:
            meter = sorted(site for site in look if site[0] == "meter")
            side = meter[-1][1]
            if side == basis:
                r = meter[-1][-1]
                if any(site[0] == "data" for site in look):
                    assert len(meter) == 1 and meter[0][2] == rounds-1
                    t = rounds
                else:
                    t = meter[-1][2]
                    assert (len(meter) == 1 and t == 0) or (len(meter)==2 and meter[0][2]==t-1 and meter[0][-1]==r)
                keys[(0,t,r)] = number
        number += 1
    assert len(keys) == (3*rounds+1)*checks and ticks == {"X":rounds-1,"Z":rounds-1}
    return [value for key,value in sorted(keys.items())]


def kernel(checks, n):
    """Exact orthogonal complement, using full reduced elimination and free columns."""
    rows = list(checks)
    pivots = []
    for col in range(n):
        i = len(pivots)
        pick = next((r for r in range(i,len(rows)) if (rows[r]>>col)&1),None)
        if pick is None:
            continue
        rows[i],rows[pick]=rows[pick],rows[i]
        pivot = rows[i]
        for r in range(len(rows)):
            if r != i and ((rows[r]>>col)&1): rows[r]^=pivot
        pivots.append(col)
    free = sorted(set(range(n))-set(pivots))
    words = []
    for col in free:
        v = (1<<col) | sum(1<<j for j,r in zip(pivots,rows) if (r>>col)&1)
        assert all((v&r).bit_count()%2==0 for r in checks)
        words.append(v)
    return words


def projected_physical(circuit, chosen, forms, n):
    remap_source={v:i for i,v in enumerate(chosen)}
    out=stim.Circuit()
    remap=[]
    original_index=0
    for op in circuit:
        if op.name != "DETECTOR":
            assert op.name != "OBSERVABLE_INCLUDE"
            out.append(op)
            continue
        if original_index in remap_source:
            out.append(op)
            remap.append(remap_source[original_index])
        original_index+=1
    for f in forms:
        out.append("DETECTOR",[stim.target_rec(q-n) for q in indices(f)])
    assert len(remap) == len(chosen)
    return out,remap


def exact_dem_probabilities(circuit, remap, m):
    raw = circuit.detector_error_model(decompose_errors=False, approximate_disjoint_errors=False)
    totals = defaultdict(list)
    for op in raw.flattened():
        if op.type == "detector": continue
        assert op.type=="error"
        ds=[]
        q=0
        for item in op.targets_copy():
            assert item.is_relative_detector_id()
            i=item.val
            if i<m: ds.append(remap[i])
            else: q^=1<<(i-m)
        if ds or q:
            totals[(tuple(sorted(ds)),q)].append(op.args_copy()[0])
    return aggregate(totals)


def aggregate(groups):
    return {k: -math.expm1(math.fsum(math.log1p(-2*p) for p in ps))/2 for k,ps in groups.items()}


def project_wire_signatures(signatures, wire_functionals):
    groups = defaultdict(list)
    for ds,data,pr in signatures:
        code=0
        for q in data:
            code ^= wire_functionals[q]
        if ds or code:
            groups[(tuple(ds),code)].append(pr)
    return aggregate(groups)


def compare(left,right):
    common=left.keys() & right.keys()
    delta=max([abs(left[key]-right[key]) for key in common] or [0])
    return {"events":len(left),"extra":len(right.keys()-left.keys()),
            "missing":len(left.keys()-right.keys()),"max_probability_discrepancy":delta}


def audit(period,basis,p,rounds,cap,shots):
    model=build_model(period,basis,p,rounds)
    n,c=model.n,model.checks
    own = model.rows[basis]
    opposite = model.rows["Z" if basis=="X" else "X"]
    independent=independent_detector_order(model.circuit,n,c,rounds,basis)
    assert np.array_equal(model.order,independent)
    forms=kernel(opposite,n)
    full=len(forms)
    if cap and len(forms)>cap:
        forms = [forms[i] for i in np.linspace(0,len(forms)-1,cap,dtype=int)]
    at_wire=[sum(1<<j for j,f in enumerate(forms) if (f>>q)&1) for q in range(n)]
    physical,remap=projected_physical(model.circuit,independent,forms,n)
    direct=exact_dem_probabilities(physical,remap,len(independent))
    cal=project_wire_signatures(((d,f,pr) for (d,f),pr in model.signatures.items()),at_wire)
    h=model.H.tocsc()
    f=model.F.tocsc()
    gen=((tuple(h.indices[h.indptr[i]:h.indptr[i+1]]),tuple(f.indices[f.indptr[i]:f.indptr[i+1]]),pr)
         for i,pr in enumerate(model.priors))
    grouped=project_wire_signatures(gen,at_wire)
    original=model.circuit
    raw=original.compile_sampler(seed=397001+period*3+(basis=="X")).sample(shots)
    y=original.compile_m2d_converter(skip_reference_sample=True).convert(measurements=raw,separate_observables=True)[0][:,independent]
    clean=original.without_noise()
    clean_raw=clean.compile_sampler(seed=397922).sample(shots)
    quotient_zero=sum(all(((word_from_array(r[-n:])&v).bit_count()&1)==0 for v in forms) for r in clean_raw)
    telescope=0
    for row,bits in zip(y,raw[:,-n:]):
        wr=word_from_array(bits)
        check_parity=np.fromiter(((w&wr).bit_count()%2 for w in own),np.uint8,c)
        t=np.bitwise_xor.reduce(row[:(rounds+1)*c].reshape(rounds+1,c),axis=0)
        telescope+=int(np.array_equal(t,check_parity))
    result={"period":period,"basis":basis,"p":p,"rounds":rounds,"n":n,"all_quotient_parities":full,
            "audited_quotient_parities":len(forms),"matching_projected_detector_ids":len(independent),
            "stim_direct_versus_calibration":compare(direct,cal),"stim_direct_versus_quotient_columns":compare(direct,grouped),
            "clean_frames_passing":quotient_zero,"nonzero_clean_raw_frames":int(np.any(clean_raw[:,-n:],axis=1).sum()),
            "noisy_shots_passing_telescoping":telescope,"shot_count":shots,
            "physical_reference_ones":int(clean.reference_sample().sum())}
    for key in ("stim_direct_versus_calibration","stim_direct_versus_quotient_columns"):
        assert result[key]["missing"]==result[key]["extra"]==0 and result[key]["max_probability_discrepancy"]<1e-12, result
    assert quotient_zero==telescope==shots
    return result


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--period",type=int,default=1)
    parser.add_argument("--basis",choices=("X","Z"),required=True)
    parser.add_argument("--p",type=float,default=.001)
    parser.add_argument("--rounds",type=int,default=4)
    parser.add_argument("--cap",type=int,default=0,help="0 tests the full quotient")
    parser.add_argument("--shots",type=int,default=32)
    args=parser.parse_args()
    print(json.dumps(audit(args.period,args.basis,args.p,args.rounds,args.cap,args.shots),indent=2))
