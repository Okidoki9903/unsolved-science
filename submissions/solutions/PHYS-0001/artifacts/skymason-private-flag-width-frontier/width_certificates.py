"""Exact width certificates for finite five-block weight-six private-flag memories.

Runs with the Python standard library. Times in a data pair are the unshifted
and group-translated neighbor, in that order. Each reported bank has m wires.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

ROW_NAMES=("X0","X1","Z0","Z1")
WORDS={"ADDBDDADBD","ADDBDDADDB","DADBDDADBD","DADBDDADDB"}
CANONICAL="DADBDDADBD"
INTERVALS=((1,10),(2,7),(4,9))

# V, Q opposite-type 0, Q opposite-type 1, first and second flag pair.
# Prior ten-layer fully concurrent witness (Unsolved Science PR 3925).
TEN=(
    ((1,8),(6,3),(5,9),(2,7),(4,10)),
    ((3,9),(8,1),(5,6),(2,7),(4,10)),
    ((2,10),(8,5),(3,6),(1,7),(4,9)),
    ((5,6),(10,1),(8,3),(2,7),(4,9)),
)
# Common relative contact calendar for the three timed-preparation constructions.
BASE=(
    ((1,3),(5,6),(8,10),(2,7),(4,9)),
    ((5,6),(1,3),(8,10),(2,7),(4,9)),
    ((5,6),(1,3),(8,10),(2,7),(4,9)),
    ((1,3),(5,6),(8,10),(2,7),(4,9)),
)
# Four-tick displacement for the gate-endpoint comparison.
LAG4=(
    ((1,3),(5,10),(6,8),(2,7),(4,9)),
    ((5,10),(6,8),(1,3),(2,7),(4,9)),
    ((3,5),(8,10),(6,1),(2,7),(4,9)),
    ((8,10),(5,6),(1,3),(2,7),(4,9)),
)


def classify_local_words():
    """Classify all 630 words up to flag exchange by physical one-/two-fault tests."""
    def bad(v,k):
        w=(v&63).bit_count()
        return (v>>6)==0 and min(w,6-w)>k

    counts=Counter()
    valid=[]
    for flag_positions in combinations(range(10),4):
        for other_a in flag_positions[1:]:
            marks={p:("A" if p in (flag_positions[0],other_a) else "B") for p in flag_positions}
            word="".join(marks.get(p,"D") for p in range(10))
            d=0; targets=[]
            for ch in word:
                if ch=="D":
                    targets.append(d); d+=1
                else:
                    targets.append(6+int(ch=="B"))
            # Project a post-CNOT Pauli onto meter, target, or both. The
            # spreading meter component reaches the suffix of its data/flags.
            locations=[]
            future=0
            for q in reversed(targets):
                direct=1<<q
                locations.append({direct,future,direct^future})
                future^=direct
            locations.extend([{1<<q} for q in range(8)])
            locations.append({future})
            flat=set.union(*locations)
            if any(bad(a,1) for a in flat):
                counts["fail_at_one"]+=1
            elif any(bad(a^b,2) for i,g in enumerate(locations)
                     for h in locations[i+1:] for a in g for b in h):
                counts["fail_at_two"]+=1
            else:
                valid.append(word)
                counts["pass"]+=1
    assert set(valid)==WORDS
    return {"classes":sum(counts.values()),"outcomes":dict(counts),"valid_words":sorted(valid)}


def row_load(t,s,h):
    return sum(a+s-h<=t<=b+s+h for a,b in INTERVALS)


def positive_tests(D,h):
    """Return (clock, integer weight); normalized sum is one."""
    if h:
        if D<=15: return [(8,1)]
        if D<=17: return [(8,1),(10,1)]
        if D<=19: return [(10,1)]
        return [(4,3),(10,6),(16,5)]
    if D<=13: return [(7,1)]
    if D<=15: return [(7,1),(9,1)]
    if D<=17: return [(9,1)]
    if D<=19: return [(6,1),(13,1)]
    return [(7,1),(14,1)]


def shifted(calendar,lag):
    return [[tuple(t+(lag if j>=2 else 0) for t in pair) for pair in row] for j,row in enumerate(calendar)]


def attaining(D,h):
    if D < (16 if h else 14):
        return "prior_ten",TEN
    if not h and D<16:
        return "offset_4",shifted(LAG4,4)
    lag=6 if D<18 else (8 if D<20 else 10)
    return "offset_"+str(lag),shifted(BASE,lag)


def check_calendar(calendar,h):
    spans={}
    max_tick=0
    for name,row in zip(ROW_NAMES,calendar):
        all_ticks=sorted(t for pair in row for t in pair)
        assert len(set(all_ticks))==len(all_ticks)==10
        max_tick=max(max_tick,max(all_ticks))
        atoms={t:"A" for t in row[3]} | {t:"B" for t in row[4]}
        word="".join(atoms.get(t,"D") for t in all_ticks)
        if word.index("B")<word.index("A"): word=word.translate(str.maketrans("AB","BA"))
        assert word in WORDS
        for role,events in (("meter",all_ticks),("A",row[3]),("B",row[4])):
            spans[name+"."+role]=(min(events)-h,max(events)+h)
    assert len({t for row in calendar for t in row[0]})==8
    for j,x in enumerate(calendar[:2]):
        for i,z in enumerate(calendar[2:]):
            for s in (0,1):
                for t in (0,1):
                    u,v=x[1+i][s],z[1+j][t]
                    assert u!=v and ((u<v)==(x[0][t]<z[0][s]))
    # Color the closed intervals, immediately measuring/initializing a reused
    # slot at its next permitted clock, preserving the group-coordinate label.
    occupied_until=[]; colors={}
    for role,(a,b) in sorted(spans.items(),key=lambda v:(v[1][0],v[1][1],v[0])):
        reuse=next((i for i,end in enumerate(occupied_until) if end<a),len(occupied_until))
        if reuse==len(occupied_until): occupied_until.append(b)
        else: occupied_until[reuse]=b
        colors[role]=reuse
    profile=[sum(a<=t<=b for a,b in spans.values()) for t in range(1-h,max_tick+h+1)]
    assert max(profile)==len(occupied_until)
    return {"CNOT_clock_span":max_tick,"ancilla_banks":max(profile),"clock_of_first_load":1-h,
            "occupancy_by_clock":profile,"physical_bank_assignment":colors}


def verify(D,h):
    weights=positive_tests(D,h)
    shift_sums=[sum(w*row_load(t,s,h) for t,w in weights) for s in range(D-9)]
    per_row=Fraction(min(shift_sums),sum(w for t,w in weights))
    lower=4*per_row
    label,calendar=attaining(D,h)
    witness=check_calendar(calendar,h)
    assert witness["CNOT_clock_span"]<=D
    assert lower==witness["ancilla_banks"]
    return {"D":D,"weighted_layers":weights,"weighted_sum_for_each_shift":shift_sums,
            "minimum_weighted_mean_per_check":str(per_row),"minimum_ancilla_wires_over_m":int(lower),
            "minimum_total_wires_over_m":int(lower)+5,"attaining_calendar":label}


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path)
    args=ap.parse_args()
    result={"classification":classify_local_words(),"timed_reset_and_readout":[],
            "instantaneous_reset_and_readout":[],"upper_witnesses":{}}
    for h,key in ((1,"timed_reset_and_readout"),(0,"instantaneous_reset_and_readout")):
        result["upper_witnesses"][key]={}
        for D in range(10,21):
            row=verify(D,h)
            result[key].append(row)
            label,calendar=attaining(D,h)
            if label not in result["upper_witnesses"][key]:
                result["upper_witnesses"][key][label]={"ordered_tick_pairs":calendar,**check_calendar(calendar,h)}
    encoded=json.dumps(result,indent=2)+"\n"
    if args.out: args.out.write_text(encoded)
    else: print(encoded,end="")


if __name__=="__main__":
    main()
