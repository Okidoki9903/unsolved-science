"""Verify the two fixed reusable-ancilla pipelines using only Python's standard library."""
import argparse
from itertools import combinations
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROWS = ("X0", "X1", "Z0", "Z1")
CONTACTS = (("Q00", "Q10"), ("Q01", "Q11"), ("Q00", "Q01"), ("Q10", "Q11"))


def admissible(word):
    """The local spreading Pauli component, with all two-qubit CNOT outcomes."""
    data_index = 0
    suffix = 63
    one = {0, suffix}
    for op in word:
        if op == "D":
            target = 1 << data_index
            data_index += 1
        else:
            target = 64 if op == "A" else 128
        suffix ^= target
        # A post-gate flip on meter, endpoint, or both; includes masked outcomes.
        one.update((suffix, target, suffix ^ target))
    assert data_index == 6 and suffix == 0
    # Single-wire idle/reset/read errors are suffixes or singleton signatures
    # already present. Repeated faults at one location compose to one allowed Pauli.
    def bad(mask, cost):
        return mask < 64 and min(mask.bit_count(), 6 - mask.bit_count()) > cost
    return not any(bad(x, 1) for x in one) and not any(
        bad(x ^ y, 2) for x in one for y in one
    )


def local_words():
    accepted = []
    evaluated = 0
    for flag_positions in combinations(range(10), 4):
        # Naming the first encountered flag A removes the global A/B exchange.
        for second_a in flag_positions[1:]:
            w = ["D"] * 10
            for i in flag_positions:
                w[i] = "A" if i in (flag_positions[0], second_a) else "B"
            word = "".join(w)
            evaluated += 1
            if admissible(word):
                accepted.append(word)
    assert evaluated == 630 and set(accepted) == {
        "ADDBDDADBD", "ADDBDDADDB", "DADBDDADBD", "DADBDDADDB"
    }
    return evaluated, sorted(accepted)


def pulse(intervals, start, stop):
    return tuple(sum(l <= t <= r for l, r in intervals) for t in range(start, stop+1))


def bounds():
    bare_intervals = ((1,10), (2,7), (4,9))
    physical_intervals = ((0,11), (1,8), (3,10))
    p = pulse(bare_intervals, 1, 10)
    q = pulse(physical_intervals, 0, 11)
    assert sum(q) == 28
    # Each entry is a uniform distribution on one or two clocks. The key is the
    # maximum span from the first CNOT through the last CNOT, counted inclusively.
    cnot_layers = ((4,), (5,), (6,), (7,), (6,9), (7,9), (8,), (9,),
                   (6,12), (7,13), (7,14))
    physical_clocks = ((3,), (4,), (5,), (6,), (7,), (8,), (8,10), (8,10),
                       (10,), (10,), (6,15))
    result = {"CNOT_only": {}, "physical": {}}
    for label, v, lo, certificates in (
        ("CNOT_only", p, 1, cnot_layers), ("physical", q, 0, physical_clocks)
    ):
        for h, clocks in enumerate(certificates, 10):
            occupancy = [
                sum(v[t - s - lo] for t in clocks if 0 <= t - s - lo < len(v))
                for s in range(h-9)
            ]
            result[label][h] = {
                "sampled_clocks": clocks,
                "lower_ancillas_per_group_size": 4*min(occupancy)//len(clocks),
            }
            assert 4*min(occupancy) % len(clocks) == 0
    periodic_duals = {}
    for period in (18,19):
        clocks = (1,10,11)
        costs = [
            sum(q[(t-s)%period] for t in clocks if (t-s)%period < len(q))
            for s in range(11)
        ]
        assert min(costs) == 5
        periodic_duals[period] = {"phases": clocks, "cost_by_shift_0_to_10": costs}
        for rounds in (1,2,4,10,101):
            last = (rounds-1)*period + 21
            hits = sum(t % period in clocks for t in range(last+1))
            assert hits == 3*rounds+1
    # Two successive nominal windows start at 0 and gap. Clocks can be repeated
    # to give an integer-weighted sampling proof. Other rounds only add demand.
    multiset = {
        16: (5,10,16,21,27,32),
        17: (7,11,19,27,31),
        18: (3,10,10,11,18,21,28,29,29,36),
        19: (10,10,20,30,30),
    }
    two_round_duals = {}
    for gap, clocks in multiset.items():
        costs = [
            [sum(q[t-start-s] for t in clocks if 0<=t-start-s<len(q))
             for s in range(11)]
            for start in (0,gap)
        ]
        demand = 4*sum(min(values) for values in costs)
        capacity = 6*len(clocks)
        assert demand > capacity
        two_round_duals[gap] = {
            "sampled_clocks_with_multiplicity":clocks,
            "first_round_cost_by_shift":costs[0],"second_round_cost_by_shift":costs[1],
            "minimum_demand_per_group_size":demand,"available_per_group_size":capacity,
        }
    assert 2*4*sum(q) == 224 > 6*(15+22)
    return result, periodic_duals, two_round_duals, q


def color_finite(intervals, period, rounds):
    jobs = sorted((a+r*period, b+r*period, row, role) for r in range(rounds)
                  for a,b,row,role in intervals)
    ends = []
    for a,b,_,_ in jobs:
        slot = next((i for i,e in enumerate(ends) if e<a), len(ends))
        if slot == len(ends):
            ends.append(b)
        else:
            ends[slot]=b
    assert len(ends) == 6
    return {"rounds": rounds, "ancilla_banks": len(ends), "register_intervals": len(jobs),
            "physical_clocks": max(b for _,b,_,_ in jobs)-min(a for a,_,_,_ in jobs)+1}


def check_pipeline(path, period, span):
    spec = json.loads(path.read_text())
    schedule = spec["calendar"]
    assert spec["period"] == period and set(schedule) == set(ROWS)
    blocks = {b: {"X": [], "Z": []} for b in ("V","Q00","Q01","Q10","Q11")}
    intervals = []
    for row, contacts in zip(ROWS,CONTACTS):
        cells = schedule[row]
        assert set(cells) == {"V","F1","F2",*contacts}
        assert all(len(pair)==2 and len(set(pair))==2 for pair in cells.values())
        operations = sorted((t,b) for b,ts in cells.items() for t in ts)
        times = [t for t,_ in operations]
        assert times == list(range(times[0],times[0]+10))
        word = "".join({"F1":"A","F2":"B"}.get(b,"D") for _,b in operations)
        assert word == "DADBDDADBD" and admissible(word)
        intervals.append((times[0]-1,times[-1]+1,row,"meter"))
        for b in ("F1","F2"):
            intervals.append((min(cells[b])-1,max(cells[b])+1,row,b))
        for b in ("V",*contacts):
            blocks[b][row[0]].extend(cells[b])
    by_block = {}
    for b, sides in blocks.items():
        x,z = sides["X"], sides["Z"]
        phases = [t%period for t in x+z]
        assert len(set(phases)) == len(phases)
        assert max(x) < min(z) and max(z) < min(x)+period
        by_block[b] = {"X_latest": max(x), "Z_earliest": min(z),
                       "Z_latest": max(z), "next_X_earliest": min(x)+period}
    assert min(a for a,_,_,_ in intervals) == 0
    assert max(b for _,b,_,_ in intervals) == span+1
    assert all(b-a+1 < period for a,b,_,_ in intervals)
    loads = [sum((t-a)%period <= b-a for a,b,_,_ in intervals) for t in range(period)]
    assert max(loads) == 6 and sum(loads) == 112
    finite = [color_finite(intervals,period,r) for r in (1,2,4,100)]
    for result in finite:
        r = result["rounds"]
        assert result["physical_clocks"] == (r-1)*period+span+2
        assert result["register_intervals"] == 12*r
    return {"input":path.name, "period":period, "CNOT_span":span, "full_latency":span+2,
            "block_order_bounds":by_block, "cycle_ancillas_per_group_size":loads,
            "finite_schedules": finite}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path)
    args=parser.parse_args()
    count, words=local_words()
    single, periods, pairs, q=bounds()
    report={"local_orders_tested":count, "admissible_orders":words,
            "minimum_physical_occupancy_pulse":q,
            "single_round_duals":single, "H20_periodic_duals":periods,
            "H20_two_round_duals":pairs,
            "calendars":[check_pipeline(HERE/"p20.json",20,20),
                         check_pipeline(HERE/"p19.json",19,21)]}
    encoded=json.dumps(report,indent=2)+"\n"
    if args.out:
        args.out.write_text(encoded)
    else:
        print(encoded,end="")


if __name__=="__main__":
    main()
