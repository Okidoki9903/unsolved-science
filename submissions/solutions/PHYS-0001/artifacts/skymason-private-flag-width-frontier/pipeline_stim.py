"""Bind periodic private flags to six reusable physical banks and test literal Stim memories.

Example: python3 pipeline_stim.py --output pipeline_physical.json
Each calendar is p19.json or p20.json. Models contains family.py and block_readout.py.
Requires NumPy and Stim. No stochastic physical noise is applied in these controls.
"""
import argparse
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import sys

import numpy as np
import stim

NAMES = ("X0", "X1", "Z0", "Z1")


def read_basis(name, role):
    return name[0] if role == "S" else ("X" if name[0] == "Z" else "Z")


def physical_plan(spec, rounds):
    period, calendar = spec["period"], spec["calendar"]
    intervals, events = [], defaultdict(list)
    cnot_times = []
    for r in range(rounds):
        for name, row in calendar.items():
            values = [v for p in row.values() for v in p]
            assert len(set(values)) == 10
            shift = period * r
            for role, ts in (("S", values), ("F1", row["F1"]), ("F2", row["F2"])):
                a, b = shift + min(ts) - 1, shift + max(ts) + 1
                intervals.append((a, b, r, name, role))
                events[a].append(("reset", r, name, role, None))
                events[b].append(("read", r, name, role, None))
            for label, pair in row.items():
                for h, t in enumerate(pair):
                    events[shift+t].append(("gate", r, name, label, h))
                    cnot_times.append(shift+t)
    slots = []
    binding = {}
    bad = None
    cross_round_reuses = 0
    for a, b, r, name, role in sorted(intervals):
        bank = next((i for i, (end, _) in enumerate(slots) if end < a), len(slots))
        key = r, name, role
        if bank < len(slots):
            old_end, old = slots[bank]
            if r == old[0] + 1:
                cross_round_reuses += 1
                if bad is None and role != "S" and read_basis(*old[1:]) != read_basis(name, role):
                    bad = dict(omit=key, after=old, bank=bank, previous_read=old_end, reset_tick=a)
            slots[bank] = (b, key)
        else:
            slots.append((b, key))
        binding[key] = bank
    assert len(slots) == 6 and bad is not None
    phase = spec["check"]["auxiliary_banks_by_phase"]
    assert len(phase) == period
    for t in range(period, (rounds-1)*period):
        assert sum(a <= t <= b for a, b, *_ in intervals) == phase[t % period]
    # Every data clock has a strict X, Z, next-X temporal order on that block.
    for block in ("V", "Q00", "Q01", "Q10", "Q11"):
        xs = [v for row in NAMES[:2] for v in calendar[row].get(block, ())]
        zs = [v for row in NAMES[2:] for v in calendar[row].get(block, ())]
        assert max(xs) < min(zs) and max(zs) < min(xs) + period
    clock_count = max(events) + 1
    assert min(events) == 0 and clock_count == (rounds-1)*period + spec["check"]["full_latency"]
    summary = dict(rounds=rounds, period=period, cnot_span_single=spec["check"]["first_last_CNOT_span"],
                   full_clocks=clock_count, occupied_cnot_clocks=len(set(cnot_times)), max_ancilla_banks=len(slots),
                   lifetime_cross_round_rebindings=cross_round_reuses, example_mutation=bad)
    return events, binding, bad, summary


def data_neighbors(n, hx, hz):
    m = n // 5
    neighbors = {}
    for name in NAMES:
        j = int(name[1])
        checks = hx if name[0] == "X" else hz
        rows = checks[j*m:(j+1)*m]
        for label in ("V", *(f"Q{i}{j}" if name[0] == "X" else f"Q{j}{i}" for i in range(2))):
            block = 4 if label == "V" else 2*int(label[1])+int(label[2])
            anchors = list(range(block*m,(block+1)*m))
            shifted = []
            for g, row in enumerate(rows):
                pair = [q for q in row if q//m == block]
                assert len(pair) == 2 and anchors[g] in pair
                shifted.append(next(q for q in pair if q != anchors[g]))
            assert sorted(shifted) == anchors
            neighbors[name,label,0] = anchors
            neighbors[name,label,1] = shifted
    return neighbors


def build(n, checks, neighbors, scorer, basis, plan, support):
    events, binding, bad, summary = plan
    m = n//5
    banks = [list(range(n+i*m,n+(i+1)*m)) for i in range(6)]
    data = list(range(n))
    clean = stim.Circuit()
    clean.append("RX" if basis == "X" else "R", data)
    clean.append("TICK")
    altered = clean.copy()
    readouts = {}
    count = 0
    z = []
    def emit(op, targets):
        clean.append(op, targets)
        altered.append(op, targets)
    for t in range(summary["full_clocks"]):
        active = set()
        for kind, r, name, role, index in sorted(events[t]):
            key = r, name, role
            if kind == "gate":
                meter = banks[binding[r,name,"S"]]
                partner = banks[binding[key]] if role.startswith('F') else neighbors[name,role,index]
                controls, targets = (meter,partner) if name[0]=="X" else (partner,meter)
                endpoints = [v for pair in zip(controls,targets) for v in pair]
                assert not active.intersection(endpoints) and len(set(endpoints)) == 2*m
                active.update(endpoints)
                emit("CX", endpoints)
            else:
                wires = banks[binding[key]]
                assert not active.intersection(wires)
                active.update(wires)
                this_basis = read_basis(name,role)
                if kind == "reset":
                    op = "RX" if this_basis == "X" else "R"
                    clean.append(op,wires)
                    if key == bad["omit"]:
                        z.append(wires[0]);altered.append(op,wires[1:])
                    else:
                        altered.append(op,wires)
                else:
                    emit("MX" if this_basis == "X" else "M",wires)
                    readouts[key] = count
                    count += m
        emit("TICK",[])
    assert z == [n+bad['bank']*m] and count == 12*m*summary['rounds']
    final = count
    tail = stim.Circuit()
    tail.append("MX" if basis == "X" else "M",data)
    count += n
    def rec(i): return stim.target_rec(i-count)
    for r in range(summary['rounds']):
        for name in NAMES:
            for flag in ('F1','F2'):
                idx = readouts[r,name,flag]
                for g in range(m): tail.append('DETECTOR',[rec(idx+g)])
            if r or name[0] == basis:
                idx = readouts[r,name,'S']
                for g in range(m):
                    ref = [rec(idx+g)]
                    if r: ref.append(rec(readouts[r-1,name,'S']+g))
                    tail.append('DETECTOR',ref)
    for j in range(2):
        idx = readouts[summary['rounds']-1,basis+str(j),'S']
        for g in range(m): tail.append('DETECTOR',[rec(idx+g)]+[rec(final+q) for q in checks[j*m+g]])
    for i,word in enumerate(scorer.obs_masks()):
        bits = []
        while word:
            low=word & -word;bits.append(rec(final+low.bit_length()-1));word^=low
        tail.append('OBSERVABLE_INCLUDE',bits,i)
    damaged=clean.copy()
    damaged.append('Z' if basis=='X' else 'X',support)
    return clean+tail, damaged+tail, altered+tail


def run(spec, stat, rounds, shots, seed):
    from family import check_matrices
    from block_readout import BlockReadout
    n,hx,hz=check_matrices(stat['period']);m=n//5
    assert n==stat['n']
    plan=physical_plan(spec,rounds)
    neighbors=data_neighbors(n,hx,hz)
    results={}
    for basis in ('X','Z'):
        checks,stabs=(hx,hz) if basis=='X' else (hz,hx)
        scorer=BlockReadout(n,checks,stabs)
        sector='Z' if basis=='X' else 'X'
        support=stat[sector+'_witness'];word=sum(1<<q for q in support)
        assert scorer.k==stat['k'] and scorer.closed(word) and len(support)==stat['d_'+sector]
        expected=scorer.logical_mask(word);assert expected
        clean,bad_final,bad_reset=build(n,checks,neighbors,scorer,basis,plan,support)
        assert clean.num_qubits==11*m and clean.num_detectors==12*m*rounds and clean.num_observables==scorer.k
        assert clean.num_ticks==1+plan[3]['full_clocks']
        # With ideal operations every registered detector/observable is deterministic.
        clean.detector_error_model()
        converter=clean.compile_m2d_converter(skip_reference_sample=True)
        used_seed=seed+100*spec['period']+stat['period']+int(basis=='Z')
        for circuit, target in ((clean,0),(bad_final,expected)):
            raw=circuit.compile_sampler(seed=used_seed).sample(shots)
            events,obs=converter.convert(measurements=raw,separate_observables=True)
            observed=[int.from_bytes(row.tobytes(),'little') for row in np.packbits(obs,axis=1,bitorder='little')]
            assert not events.any() and observed==[target]*shots
        try: bad_reset.detector_error_model()
        except ValueError as err:
            assert 'non-deterministic detectors' in str(err).lower()
        else: raise AssertionError('one omitted cross-round qubit reset passed determinism')
        results[basis]=dict(logical_observables=scorer.k,ideal_every_detector_and_observable_deterministic=True,
                            observed_clean_signs_all_positive=True, terminal_flip=sector,witness_weight=len(support),
                            zero_detector_syndrome_for_terminal_witness=True,flipped_logical_parities=expected.bit_count(),
                            expected_full_parity_vector_sha256=hashlib.sha256(expected.to_bytes((scorer.k+7)//8,'little')).hexdigest(),
                            tested_shots_per_positive_or_terminal_control=shots,seed=used_seed,
                            missing_single_cross_round_reset_rejected_as_nondeterministic=True)
    return dict(data_period=stat['period'],n=n,k=stat['k'],physical_wires=11*m,physical_ancillas=6*m,
                detectors=12*m*rounds,measurements=12*m*rounds+n,CNOTs=40*m*rounds,
                absolute_plan=plan[3],memories=results)


if __name__=='__main__':
    p=Path(__file__).resolve().parent
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--calendars',type=Path,default=p);ap.add_argument('--models',type=Path,default=p)
    native=p/'static_native.json'
    ap.add_argument('--witnesses',type=Path,default=native if native.exists() else p/'static_witnesses.json')
    ap.add_argument('--data-periods',type=int,nargs='+',default=[10]);ap.add_argument('--periods',type=int,nargs='+',default=[19,20]);ap.add_argument('--rounds',type=int,default=4)
    ap.add_argument('--shots',type=int,default=4);ap.add_argument('--output',type=Path)
    args=ap.parse_args()
    if args.rounds<3 or args.shots<1:ap.error('use rounds>=3 and shots>=1')
    sys.path.insert(0,str(args.models.resolve()))
    native=json.loads(args.witnesses.read_text())
    stats={x['period']:x for x in (native['periods'] if isinstance(native,dict) else native)}
    receipts=[]
    for pp in args.periods:
        spec=json.loads((args.calendars/f'p{pp}.json').read_text())
        assert pp==spec['period']
        for size in args.data_periods:
            receipts.append(run(spec,stats[size],args.rounds,args.shots,953100))
            print(f'Checked period {pp}, {stats[size]["n"]} data, {args.rounds} rounds and both memory bases.',flush=True)
    if args.output:args.output.write_text(json.dumps(dict(stim=stim.__version__,checks=receipts),indent=2)+'\n')
