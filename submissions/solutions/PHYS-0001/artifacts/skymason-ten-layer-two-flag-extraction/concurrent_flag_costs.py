"""Check zero-flag Pauli costs for any row's time-ordered six distinct data interactions.

A space-separated word contains D1 through Dw once each and two occurrences of
every Fi. A following data permutation is immaterial. Only Python is required.
"""
import argparse
from collections import Counter, deque
import json
from pathlib import Path


def audit(order):
    order = list(order)
    data = sorted({s for s in order if s.startswith("D")})
    flags = sorted({s for s in order if s.startswith("F")})
    w, f = len(data), len(flags)
    if not 1 <= w <= 6 or sorted(Counter(order).items()) != sorted([(q,1) for q in data]+[(q,2) for q in flags]):
        raise ValueError("each data label must appear once, each flag twice, with weight 1 to 6")
    wires = {s:1+i for i,s in enumerate(data+flags)}
    all_data = (1<<w)-1
    meter = 1

    def transfer(cut, pattern):
        # Track only the spreading Pauli component. For an X-check all CNOTs
        # have the meter as control. A Z-check gives exactly the dual equations.
        for who in order[cut:]:
            if pattern & meter:
                pattern ^= 1<<wires[who]
        data_out=(pattern>>1)&all_data
        flags_out=(pattern>>(w+1))&((1<<f)-1)
        return data_out|(flags_out<<w)

    images=set()
    # Every idle, reset or readout component on an individual wire at every
    # cut is an allowed overcount. Direct readout-bit flips give the same flag
    # or terminal-data image as a component immediately before measurement.
    for cut in range(len(order)+1):
        for wire in range(1+w+f):
            images.add(transfer(cut,1<<wire))
    # After a CNOT its arbitrary two-qubit Pauli projects to any of the four
    # binary subsets of its operands. This includes correlated meter/target faults.
    for t,who in enumerate(order,1):
        bit=1<<wires[who]
        for pat in (meter,bit,meter|bit):
            images.add(transfer(t,pat))
    images.discard(0)
    # Distances in this graph allow repeated locations. This enlarges the set
    # of physical fault patterns and is sufficient for the lower bound.
    costs={0:0}
    frontier=deque([0])
    while frontier:
        state=frontier.popleft()
        for image in images:
            dest=state^image
            if dest not in costs:
                costs[dest]=costs[state]+1
                frontier.append(dest)
    max_weight_by_cost={}
    bad=[]
    for mask in range(1<<w):
        cost=costs[mask]
        weight=min(mask.bit_count(),w-mask.bit_count())
        max_weight_by_cost[cost]=max(max_weight_by_cost.get(cost,0),weight)
        if weight>cost:
            bad.append({"data":mask,"weight_mod_check":weight,"fault_cost":cost})
    return {"word":order,"distinct_spreading_single_fault_signatures":len(images),
            "states_checked":len(costs),"hidden_data_patterns_checked":1<<w,
            "max_hidden_reduced_weight_by_minimum_cost":dict(sorted(max_weight_by_cost.items())),
            "violations":len(bad),"minimal_counterexample":min(bad,key=lambda x:(x["fault_cost"],x["data"])) if bad else None}


def audit_calendar(calendar):
    cases={}
    for row,incidences in calendar.items():
        slots={}
        for label,ticks in incidences.items():
            for tick in ticks:
                if tick in slots:
                    raise ValueError("two CNOTs on one meter at a tick")
                slots[tick]=label
        numbered=[]
        count=0
        for tick in sorted(slots):
            label=slots[tick]
            if label.startswith("F"):
                numbered.append(label)
            else:
                count+=1
                numbered.append(f"D{count}")
        if count!=6:
            raise ValueError("expected six data CNOTs")
        cases[row]=audit(numbered)
    controls={"bare":audit("D1 D2 D3 D4 D5 D6".split()),
              "one_flag":audit("D1 F1 D2 D3 D4 D5 F1 D6".split())}
    if any(case["violations"] for case in cases.values()):
        raise ValueError("calendar row fails the hidden-weight bound")
    if any(not case["violations"] for case in controls.values()):
        raise ValueError("negative control unexpectedly passed")
    return {"calendar":cases,"negative_controls":controls}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word",help="probe one row with D1 .. Dw and Fi labels")
    parser.add_argument("--out",type=Path)
    here=Path(__file__).resolve().parent
    parser.add_argument("--calendar",type=Path,default=here/"calendar.json" if (here/"calendar.json").is_file() else here.parent/"core/calendar.json")
    args=parser.parse_args()
    if args.word:
        report=audit(args.word.split())
    else:
        report=audit_calendar(json.loads(args.calendar.read_text()))
    data=json.dumps(report,indent=2)+"\n"
    if args.out: args.out.write_text(data)
    else: print(data,end="")


if __name__=="__main__":
    main()
