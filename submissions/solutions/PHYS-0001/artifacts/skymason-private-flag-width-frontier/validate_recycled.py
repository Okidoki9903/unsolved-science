"""Verify the full Bell-reference measurement instrument and physical wire reuse.

Prepare one data/reference Bell pair per data qubit, extract all checks, then
read data and references separately in X or Z. Each flag must have even parity.
Every matching reported syndrome must equal the reference check parity, and
the same data check parity at the output. For every independent logical, the
data/reference logical parities must agree. The two physical bases give enough
stabilizers to specify the complete conditional Choi state. Each subsystem has
n-k check stabilizers and the Bell correlations give 2k independent logical
stabilizers. The 2n independent conditional stabilizers specify a pure state.
The independent reference stays maximally mixed before conditioning, fixing
the syndrome probabilities as well. This tests the ideal instrument on
arbitrary input states, using actual mid-circuit measurements and resets.
"""

import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path

import numpy as np
import stim

from family import check_matrices
from recycled_stim import Fault, ROWS, ROLES, build_memory, compile_timeline, logical_masks


def mask_sites(word):
    return [int(i) for i in np.flatnonzero(word)]


def deterministic_signs(circuit):
    # Stim checks every claimed parity for determinism when it constructs the
    # model. A deterministic negative sign is invisible to a detector sampler,
    # so check the absolute reference parities separately.
    dem = circuit.detector_error_model(decompose_errors=False, allow_gauge_detectors=False)
    if dem.num_errors:
        raise ValueError("An ideal deterministic control contains a stochastic error")
    det, obs = circuit.reference_detector_and_observable_signs()
    return mask_sites(det), mask_sites(obs)


def one_sector(period, basis, plan, rounds, logicals):
    ordinary = build_memory(period, basis, plan, rounds=rounds, observables=logicals)
    bell = build_memory(period, basis, plan, rounds=rounds, observables=logicals, with_reference=True)
    expected = [r for ids in ordinary.records.values() for r in ids]
    if sorted(expected) != list(range(len(expected))):
        raise AssertionError("Distinct ancilla lifetimes do not own a partition of raw reads")
    for circuit in (ordinary.circuit, bell.circuit):
        signs = deterministic_signs(circuit)
        if any(signs):
            raise AssertionError(f"The ideal memory has nonzero absolute parities: {signs}")
    n = ordinary.resources["data_wires"]
    # Choose a data wire not orthogonal to every logical. An error after all
    # check outputs tests the full logical basis and the terminal boundary.
    probe = (logicals[0] & -logicals[0]).bit_length()-1
    flip = "Z" if basis == "X" else "X"
    fault = Fault(rounds-1,plan.stop,"after",flip,probe)
    dirty = build_memory(period,basis,plan,rounds=rounds,observables=logicals,faults=[fault])
    det,obs = deterministic_signs(dirty.circuit)
    matching = ordinary.hx if basis == "X" else ordinary.hz
    m = n//5
    expected_det = sorted(dirty.syndrome[rounds,basis+str(i//m)][i%m]
                          for i,row in enumerate(matching) if probe in row)
    expected_obs = [i for i,logical in enumerate(logicals) if logical & (1 << probe)]
    if det != expected_det or obs != expected_obs or not obs:
        raise AssertionError("Terminal controlled error disagrees with native check and logical labels")
    return {
        "period":period,"memory":basis,"logical_axes":len(logicals),
        "physical_detectors":ordinary.circuit.num_detectors,
        "selected_history_and_flag_detectors":len(ordinary.order),
        "raw_ancilla_records":len(expected),"reference_wires_added_in_Bell_test":n,
        "ideal_ordinary_and_Bell_absolute_parities":0,
        "terminal_probe_wire":probe,"terminal_probe_detector_flips":det,
        "terminal_probe_logical_flip_count":len(obs),
        "ordinary_stim_sha256":sha256(str(ordinary.circuit).encode()).hexdigest(),
        "bell_stim_sha256":sha256(str(bell.circuit).encode()).hexdigest(),
    }, ordinary.resources


def measurement_effect(circuit, wanted):
    """Expected detector labels when one absolute physical readout is toggled."""
    measured = 0
    ids = 0
    answer = []
    for op in circuit:
        if op.name in ("M","MX"):
            measured += len(op.targets_copy())
        elif op.name == "DETECTOR":
            hits = sum(measured + term.value == wanted for term in op.targets_copy())
            if hits % 2:
                answer.append(ids)
            ids += 1
    return answer


def omit_one_reset(circuit, plan, role, r, wire):
    """A mutation that leaves every operation except one recycled reset in place."""
    absolute = r * len(plan.clocks) + plan.intervals[role][0] - plan.start
    current = -1
    output = stim.Circuit()
    removed = 0
    for op in circuit:
        targets = op.targets_copy()
        if current == absolute and op.name in ("R","RX") and any(t.value == wire for t in targets):
            keep = [t for t in targets if t.value != wire]
            if keep:
                output.append(op.name,keep,op.gate_args_copy())
            removed += 1
        else:
            output.append(op)
        if op.name == "TICK":
            current += 1
    if removed != 1:
        raise ValueError("The reset-removal probe could not uniquely address its target")
    return output


def toggle_pauli(node):
    row,role = node.split(".")
    read_axis = row[0] if role == "S" else ("Z" if row[0] == "X" else "X")
    return "Z" if read_axis == "X" else "X"


def reuse_checks(plan):
    # Each pair within a bank is a real temporal handoff. An endpoint check on
    # one representative group index suffices to test the bank map, and all
    # physical sites are checked independently by the Bell test.
    m = 55
    n = 5*m
    leases = defaultdict(list)
    for node,slot in plan.slots.items():
        leases[slot].append(node)
    for nodes in leases.values():
        nodes.sort(key=lambda node:plan.intervals[node])
    pairs = [(s,0,a,0,b) for s,nodes in sorted(leases.items()) for a,b in zip(nodes,nodes[1:])]
    # Exercise each distinct bank also across the round boundary.
    pairs.extend((s,0,nodes[-1],1,nodes[0]) for s,nodes in sorted(leases.items()))
    examples = []
    reset_mutations = 0
    for slot,ro,old,rn,new in pairs:
        basis = new[0]
        g = (7*slot+3)%m
        wire = n + m*slot + g
        old_tick = plan.intervals[old][1]
        new_tick = plan.intervals[new][0]
        oldrow,oldrole = old.split(".")
        newrow,newrole = new.split(".")
        base = build_memory(1,basis,plan,rounds=2)
        old_record = base.records[ro,oldrow,oldrole][g]
        new_record = base.records[rn,newrow,newrole][g]
        if old_record == new_record:
            raise AssertionError("Two different lifetimes share a classical readout")
        expected_old = measurement_effect(base.circuit, old_record)
        expected_new = measurement_effect(base.circuit, new_record)
        # Any same-coordinate opposite-family meter is observed at the next
        # temporal difference, even when it is random at its first round.
        if not expected_old or not expected_new:
            raise AssertionError("A reuse control has no detector sensitivity")
        before_old_read = Fault(ro,old_tick,"before",toggle_pauli(old),wire)
        in_gap = Fault(rn,new_tick,"before",toggle_pauli(new),wire)
        new_after_reset = Fault(rn,new_tick,"after",toggle_pauli(new),wire)
        tests = [
            ([before_old_read],expected_old),
            ([in_gap],[]),
            ([Fault(rn,new_tick,"before","X" if in_gap.pauli=="Z" else "Z",wire)],[]),
            ([new_after_reset],expected_new),
            ([before_old_read,new_after_reset],sorted(set(expected_old)^set(expected_new))),
        ]
        for faults, expected_det in tests:
            sample = build_memory(1,basis,plan,rounds=2,faults=faults)
            det,obs = deterministic_signs(sample.circuit)
            if det != expected_det or obs:
                raise AssertionError(f"The real handoff {old}->{new} has unanticipated effects")
        # Demonstrate rejection of an omitted reset on actual collocated
        # wires. Different read/preparation axes can make a detector random.
        if ro == rn or reset_mutations == 0:
            dirty = build_memory(1,basis,plan,rounds=2,faults=[in_gap])
            mutant = omit_one_reset(dirty.circuit, plan, new, rn, wire)
            try:
                bad_det,bad_obs = deterministic_signs(mutant)
            except ValueError as exc:
                if "non-deterministic" not in str(exc):
                    raise
                outcome = "nondeterministic detector"
            else:
                if not bad_det and not bad_obs:
                    raise AssertionError("The missing-reset mutation escaped the planted control")
                outcome = "nonzero signed parity"
            reset_mutations += 1
        else:
            outcome = None
        examples.append({"slot":slot,"old":[ro,old,old_tick],"new":[rn,new,new_tick],
                         "probe_group_index":g,"distinct_raw_records":[old_record,new_record],
                         "passed_fault_patterns":len(tests),"missing_reset_control":outcome})
    return examples


def interference_control(calendar, plan):
    first = min(plan.intervals, key=lambda u:plan.intervals[u])
    a,b = plan.intervals[first]
    other = next(node for node,(c,d) in plan.intervals.items() if node != first and a <= d and c <= b)
    slots = dict(plan.slots)
    slots[other] = slots[first]
    try:
        compile_timeline(calendar, slots)
    except ValueError as exc:
        return {"overlapping_roles":[first,other],"rejected":str(exc)}
    raise AssertionError("Overlapping leases were accepted")


def spreading_faults(plan):
    """Independently predict flags and final logical parities for every meter cut."""
    n,hx,hz=check_matrices(1)
    m=n//5
    axes={"X":logical_masks(n,hx,hz),"Z":logical_masks(n,hz,hx)}
    result=[]
    for ri,row in enumerate(ROWS):
        side=row[0]
        basis="Z" if side=="X" else "X"
        g=3+ri
        meter=n+plan.slots[row+".S"]*m+g
        checks=hx if side=="X" else hz
        sites=checks[int(row[1])*m+g]
        contacts=[]
        for label,pair in plan.calendar[row].items():
            if label in ("F1","F2"):
                contacts.extend((tick,label,None) for tick in pair)
                continue
            block=4 if label=="V" else 2*int(label[1])+int(label[2])
            a=block*m+g
            b=next(q for q in sites if q//m==block and q!=a)
            contacts.extend([(pair[0],label,a),(pair[1],label,b)])
        cuts=[plan.intervals[row+".S"][0]]+sorted(t for t,_,_ in contacts)
        nonzero_flag_patterns=0
        logical_sensitive=0
        for tick in cuts:
            later=[(label,q) for t,label,q in contacts if t>tick]
            active_flags={flag for flag in ("F1","F2") if sum(label==flag for label,_ in later)%2}
            suffix=sum(1<<q for _,q in later if q is not None)
            if not active_flags and min(suffix.bit_count(),6-suffix.bit_count())>1:
                raise AssertionError("An undetected single-meter hook exceeds its stabilizer-reduced weight bound")
            fault=Fault(0,tick,"after",side,meter)
            run=build_memory(1,basis,plan,rounds=2,observables=axes[basis],faults=[fault])
            det,obs=deterministic_signs(run.circuit)
            all_flags={i for ids in run.flags.values() for i in ids}
            seen=sorted(set(det)&all_flags)
            want=sorted(run.flags[0,row,flag][g] for flag in active_flags)
            expected_obs=[j for j,w in enumerate(axes[basis]) if (w&suffix).bit_count()%2]
            if seen!=want or obs!=expected_obs:
                raise AssertionError(f"Spreading fault on {row} at {tick} violates flag or logical transfer")
            nonzero_flag_patterns+=bool(want)
            logical_sensitive+=bool(expected_obs)
        result.append({"row":row,"group_index":g,"checked_meter_cuts":len(cuts),
                       "nonzero_flag_signatures":nonzero_flag_patterns,
                       "nonzero_logical_signatures":logical_sensitive})
    return result


def missed_data_touch(plan):
    """Drop one X0 meter-data CNOT in an otherwise collision-free ideal circuit."""
    n,hx,hz = check_matrices(1)
    m=n//5
    meter=n+plan.slots["X0.S"]*m+3
    memory=build_memory(1,"X",plan,rounds=2,with_reference=True,
                        observables=logical_masks(n,hx,hz))
    faulty=stim.Circuit()
    removed=None
    for op in memory.circuit:
        if removed is None and op.name=="CX":
            targets=op.targets_copy()
            keep=[]
            for ctrl,targ in zip(targets[::2],targets[1::2]):
                if removed is None and ctrl.value==meter and targ.value<n:
                    removed=[ctrl.value,targ.value]
                else:
                    keep.extend([ctrl,targ])
            if keep:
                faulty.append("CX",keep)
        else:
            faulty.append(op)
    if removed is None:
        raise AssertionError("Could not address a meter-data CNOT")
    try:
        det,obs=deterministic_signs(faulty)
    except ValueError as exc:
        if "non-deterministic" not in str(exc):
            raise
        reason="nondeterministic detector or Bell observable"
    else:
        if not det and not obs:
            raise AssertionError("Removing one measured data contact escaped the Bell control")
        reason="nonzero signed parity"
    return {"removed_cnot":removed,"rejected":reason}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("schedule",type=Path,nargs="?",default=Path("calendar_family.json"))
    ap.add_argument("--periods",type=int,nargs="+",default=[1,5,6,10])
    ap.add_argument("--rounds",type=int,default=2)
    ap.add_argument("--lags",type=int,nargs="+")
    ap.add_argument("--output",type=Path,default=Path("recycled_controls.json"))
    args = ap.parse_args()
    descriptor = json.loads(args.schedule.read_text())
    if "base_calendar" in descriptor:
        lags = descriptor["measured_lags"] if args.lags is None else args.lags
        cases = {}
        for lag in lags:
            shift = descriptor["row_offsets"][str(lag)]
            calendar = {row:{label:[t + shift[row] for t in times] for label,times in d.items()}
                        for row,d in descriptor["base_calendar"].items()}
            cases[str(lag)] = compile_timeline(calendar)
    else:
        if args.lags:
            raise ValueError("Named lags require a calendar family")
        cases = {"explicit":compile_timeline(descriptor)}
    out = {"stim":stim.__version__,"rounds":args.rounds,"schedules":{},"passed":False}

    def save():
        args.output.write_text(json.dumps(out,indent=2)+"\n")

    # Logical axes come entirely from the native code and are common to every
    # scheduling option. Compute each basis once across the full comparison.
    axes = {}
    for t in args.periods:
        n,hx,hz = check_matrices(t)
        axes[t,"X"] = logical_masks(n,hx,hz)
        axes[t,"Z"] = logical_masks(n,hz,hx)
    for name,plan in cases.items():
        case = {"slots":dict(sorted(plan.slots.items())),
                "inclusive_lifetimes":dict(sorted(plan.intervals.items())),
                "physical_resource_counts":{},"ideal_instrument_checks":[],
                "overlap_control":interference_control(plan.calendar,plan),
                "missing_data_CNOT_control":missed_data_touch(plan),"handoff_fault_patterns":[]}
        out["schedules"][name] = case
        for period in args.periods:
            for basis in ("X","Z"):
                row,resources = one_sector(period,basis,plan,args.rounds,axes[period,basis])
                case["ideal_instrument_checks"].append(row)
                case["physical_resource_counts"][str(period)] = resources
                save()
                print(name,period,basis,row["logical_axes"],resources["physical_wires"],flush=True)
        case["handoff_fault_patterns"] = reuse_checks(plan)
        case["spreading_meter_controls"] = spreading_faults(plan)
        save()
    out["passed"] = True
    save()


if __name__ == "__main__":
    main()
