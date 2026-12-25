"""Exact minimum-width schedules for two-flag five-block extraction.

python3 retimed_transfer.py --output retimed_transfer.json
python3 retimed_transfer.py --payload /path/to/solution.json.gz --output retimed_transfer.json

Requires Python 3.10+, the standard library, and the neighboring
calendar_family.json. No noise probabilities or Stim library are needed.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import gzip
from itertools import combinations
import json
from pathlib import Path


HERE = Path(__file__).resolve().parent
ROW_NAMES = ("X0", "X1", "Z0", "Z1")
ROLES = ("S", "F1", "F2")
BLOCKS = ("Q00", "Q01", "Q10", "Q11", "V")
WEIGHTS = (1, 2, 2, 3, 3, 3, 3, 3, 3, 2, 2, 1)
TEN = {
    "X0": {"V": (1,8), "Q00": (6,3), "Q10": (5,9), "F1": (2,7), "F2": (4,10)},
    "X1": {"V": (3,9), "Q01": (8,1), "Q11": (5,6), "F1": (2,7), "F2": (4,10)},
    "Z0": {"V": (2,10), "Q00": (8,5), "Q01": (3,6), "F1": (1,7), "F2": (4,9)},
    "Z1": {"V": (5,6), "Q10": (10,1), "Q11": (8,3), "F1": (2,7), "F2": (4,9)},
}


def require(test, msg):
    if not test:
        raise ValueError(msg)


def flagged_word_ok(order):
    """Check every single and double physical-fault projection in a weight-six star."""
    sites = []
    current = 0
    for name in order:
        if name == "D":
            sites.append(current)
            current += 1
        else:
            sites.append(6 if name == "F1" else 7)
    require(current == 6, "need six data sites")
    single = {0} | {1 << q for q in range(8)}
    suffix = 0
    for site in reversed(sites):
        single.add(suffix)
        suffix ^= 1 << site
        single.add(suffix)

    def pass_mask(mask, weight):
        support = (mask & 63).bit_count()
        return mask >= 64 or min(support, 6-support) <= weight

    return all(pass_mask(v, 1) for v in single) and all(pass_mask(a^b, 2) for a,b in combinations(single, 2))


def census():
    valid = set()
    tested = 0
    for pos in combinations(range(10), 4):
        for pattern in (("F1","F1","F2","F2"), ("F1","F2","F1","F2"), ("F1","F2","F2","F1")):
            order = ["D"]*10
            for k, f in zip(pos, pattern):
                order[k] = f
            tested += 1
            if flagged_word_ok(order):
                valid.add(tuple(order))
    require(tested == 630 and len(valid) == 4, "unexpected local census")
    for order in valid:
        require([i+1 for i,f in enumerate(order) if f == "F1"] in ([1,7],[2,7]), "first flag endpoints")
        require([i+1 for i,f in enumerate(order) if f == "F2"] in ([4,9],[4,10]), "second flag endpoints")
    return valid


def timing(base, offsets, valid):
    """Inclusive physical lifetimes and deterministic interval-graph coloring."""
    lifetimes = {}
    jobs = defaultdict(list)
    events = defaultdict(list)
    for r, name in enumerate(ROW_NAMES):
        locally = {}
        for target, pair in base[name].items():
            for end, local_tick in enumerate(pair):
                require(local_tick not in locally, "multiple CNOTs on a syndrome in one tick")
                locally[local_tick] = (target, end)
        require(set(locally) == set(range(1,11)), "incomplete row")
        word = tuple(target if target in ROLES else "D" for target,_ in map(locally.get, range(1,11)))
        require(word in valid, "uncertified local word")
        off = offsets[name]
        for tick, (target, end) in locally.items():
            jobs[off+tick].append((r, target, end))
        for f, role in enumerate(ROLES):
            gates = tuple(locally) if role == "S" else base[name][role]
            lo, hi = off+min(gates)-1, off+max(gates)+1
            lifetimes[r,f] = lo, hi
            events[lo].append(("prep",r,f))
            events[hi].append(("read",r,f))
    endtimes = []
    colors = {}
    for (r,f), (lo,hi) in sorted(lifetimes.items(),key=lambda item:(*item[1], *item[0])):
        color = next((c for c,t in enumerate(endtimes) if t < lo), len(endtimes))
        if color == len(endtimes):
            endtimes.append(hi)
        else:
            endtimes[color] = hi
        colors[r,f] = color
    start, stop = min(events), max(events)
    simultaneous = [sum(lo <= t <= hi for lo,hi in lifetimes.values()) for t in range(start,stop+1)]
    require(len(endtimes) == max(simultaneous), "interval coloring discrepancy")
    return dict(jobs=jobs, events=events, colors=colors, groups=len(endtimes), start=start, stop=stop,
                live=simultaneous, lifetimes=lifetimes)


def bound(D):
    """Rational discrete dual certificate per physical check, times 4m checks."""
    if D <= 15:
        tests = [8]
    elif D <= 17:
        tests = [8,10]
    elif D <= 19:
        tests = [10]
    else:
        require(D == 20, "range is 10 through 20")
        tests = [7,14]
    values = []
    for shift in range(D-9):
        sample = sum(WEIGHTS[t-shift] for t in tests if 0 <= t-shift < len(WEIGHTS))
        values.append(Fraction(sample, len(tests)))
    ancilla = 4*min(values)
    require(ancilla.denominator == 1, "unexpected rational optimum")
    return {"D": D, "averaged_slots": tests, "sum_minimum_per_row": str(min(values)),
            "ancilla_groups_lower_bound": int(ancilla), "physical_width_in_units_of_m": 5+int(ancilla)}


def geometry(label):
    if label == "C7":
        m, a, b = 7, (1,2), (3,5)
        def mul(g,h):
            return (g+h) % m
    elif label == "D8":
        m, a, b = 8, (2,1), (3,2)
        def mul(g,h):
            r,p = divmod(g,2)
            s,q = divmod(h,2)
            return 2*((r+(-s if p else s)) % 4)+(p^q)
    else:
        period = int(label[1:])
        require(label == f"T{period}" and period > 0, "invalid period")
        m = 55*period
        a = (11*period+(-1)%period, 24*period+(-1)%period)
        b = (11*period+(-5)%period, 24*period+(-3)%period)
        def mul(g,h):
            ge,gt = divmod(g, period)
            he,ht = divmod(h, period)
            u,x = divmod(ge,11)
            v,y = divmod(he,11)
            return period*(11*((u+v)%5)+(x+pow(3,u,11)*y)%11)+(gt+ht)%period
    inv = {v: next(h for h in range(m) if mul(h,v) == mul(v,h) == 0) for v in set(a)|set(b)}
    left = [[mul(v,g) for g in range(m)] for v in a]
    right = [[mul(g,v) for g in range(m)] for v in b]
    left_inv = [[mul(inv[v],g) for g in range(m)] for v in a]
    right_inv = [[mul(g,inv[v]) for g in range(m)] for v in b]
    hx, hz = [], []
    for k in range(2):
        for g in range(m):
            x = [4*m+g, 4*m+right_inv[k][g]]
            z = [4*m+g, 4*m+left_inv[k][g]]
            for h in range(2):
                x.extend((q+(2*h+k)*m for q in (g,left[h][g])))
                z.extend((q+(2*k+h)*m for q in (g,right[h][g])))
            require(len(set(x)) == len(set(z)) == 6, "repeated check neighbor")
            hx.append(sum(1 << q for q in x))
            hz.append(sum(1 << q for q in z))
    require(all((x&z).bit_count()%2 == 0 for x in hx for z in hz), "noncommuting rows")

    def site(r, label, translated, g):
        x = r < 2
        block = BLOCKS.index(label)
        if translated:
            if block == 4:
                g = right_inv[r%2][g] if x else left_inv[r%2][g]
            else:
                i,j = divmod(block, 2)
                require(r%2 == (j if x else i), "wrong block on check")
                g = left[i][g] if x else right[j][g]
        return block*m+g

    return m,hx,hz,site


def transfer(geo, plan):
    """Unfold measured roles on real, repeatedly recycled wires into fresh symbols."""
    m,hx,hz,site = geo
    n = 5*m
    width = n+m*plan["groups"]
    virtual_wires = n+12*m
    physical = [1 << q for q in range(n)] + [0]*(width-n)
    owner = [-1]*width
    measured = [None]*virtual_wires
    pins = [set() for _ in range(width)]
    total_gates = prep_reads = 0

    def physical_id(r, f, g):
        return n+plan["colors"][r,f]*m+g

    def virtual_id(r, f, g):
        return n+(r*3+f)*m+g

    for t in range(plan["start"],plan["stop"]+1):
        active = set()
        for action,r,f in plan["events"][t]:
            for g in range(m):
                wire = physical_id(r,f,g)
                v = virtual_id(r,f,g)
                require(wire not in active, "preparation/read collision")
                active.add(wire)
                if action == "prep":
                    require(owner[wire] == -1, "resetting an unread wire")
                    physical[wire] = 1 << v
                    owner[wire] = v
                else:
                    require(owner[wire] == v and measured[v] is None, "wrong measurement owner")
                    measured[v] = physical[wire]
                    owner[wire] = -1
                prep_reads += 1
        for r,label,end in plan["jobs"][t]:
            for g in range(m):
                s = physical_id(r,0,g)
                require(owner[s] == virtual_id(r,0,g), "wrong syndrome binding")
                if label in ROLES:
                    f = ROLES.index(label)
                    q = physical_id(r,f,g)
                    require(owner[q] == virtual_id(r,f,g), "wrong flag binding")
                else:
                    q = site(r,label,end,g)
                require(s != q and s not in active and q not in active, "overlapping physical operations")
                active.update((s,q))
                c,d = (s,q) if r < 2 else (q,s)
                physical[d] ^= physical[c]
                pins[c].add(d)
                pins[d].add(c)
                total_gates += 1
    require(all(v == -1 for v in owner) and all(x is not None for x in measured[n:]), "unread output")
    measured[:n] = physical[:n]
    expected = [1 << q for q in range(virtual_wires)]
    for r,row in enumerate(hx):
        bits = row
        while bits:
            lo = bits & -bits
            expected[lo.bit_length()-1] ^= 1 << virtual_id(r//m,0,r%m)
            bits ^= lo
    for r,row in enumerate(hz):
        expected[virtual_id(2+r//m,0,r%m)] ^= row
    residual = [a^b for a,b in zip(measured,expected)]
    require(total_gates == 40*m and prep_reads == 24*m, "wrong primitive counts")
    invalid = [(i,mask) for i,mask in enumerate(residual) if mask]
    xs = sum(1 << virtual_id(r,0,g) for r in (0,1) for g in range(m))
    zs = {virtual_id(r,0,g) for r in (2,3) for g in range(m)}
    require(all(i in zs and (mask&xs) == mask for i,mask in invalid), "unexpected type of transfer defect")
    duration = plan["stop"]-plan["start"]+1
    return {"data": n, "physical_width": width, "unfolded_input_output_registers": virtual_wires,
            "wrong_output_rows": len(invalid), "extra_X_to_Z_terms": sum(mask.bit_count() for _,mask in invalid),
            "round_ticks": duration, "entangling_ticks": len([k for k,jobs in plan["jobs"].items() if jobs]),
            "cnots": total_gates, "ancilla_initializations_or_readouts": prep_reads,
            "allocated_idle_wire_ticks": width*duration-2*total_gates-prep_reads,
            "data_idle_ticks": n*duration-24*m, "live_ancilla_idle_ticks": m*sum(plan["live"])-56*m-prep_reads,
            "max_data_hardware_degree": max(map(len,pins[:n])), "max_ancilla_hardware_degree": max(map(len,pins[n:]))}


def verify_payload(path, geo):
    m,hx,hz,_ = geo
    read = gzip.open if path.suffix == ".gz" else open
    with read(path,"rt") as f:
        obj = json.load(f)
    for key, expected in (("H_X",hx),("H_Z",hz)):
        require(all(len(row) == 5*m for row in obj[key]), "payload width")
        masks = [sum(1 << q for q,bit in enumerate(row) if bit) for row in obj[key]]
        require(masks == expected, "native coordinate mismatch")
    return {"n": 5*m, "matched_H_X": len(hx), "matched_H_Z": len(hz)}


def run(source, payload):
    schema = json.loads(source.read_text())
    require(schema["schema"] == "five-block-private-flag-retiming-v1", "unknown calendar schema")
    native = schema["base_calendar"]
    valid = census()
    zero = {r:0 for r in ROW_NAMES}
    plans = {"past_ten_layer_endpoint": timing(TEN, zero, valid)}
    for lag in range(6,11):
        off = {r:lag if r.startswith("Z") else 0 for r in ROW_NAMES}
        if lag in schema["measured_lags"]:
            require(schema["row_offsets"][str(lag)] == off, "incorrect declared offsets")
        plan = timing(native,off,valid)
        for (r,f), (lo,hi) in plan["lifetimes"].items():
            require([lo-off[ROW_NAMES[r]],hi-off[ROW_NAMES[r]]] == schema["inclusive_local_lifetimes"][ROLES[f]],
                    "logical lifetime differs from input")
        require(plan["groups"] == bound(10+lag)["ancilla_groups_lower_bound"], "width bound not attained")
        plans[f"lag{lag}"] = plan
    plans_summary = {}
    for name,plan in plans.items():
        plans_summary[name] = {"ancilla_groups": plan["groups"], "live_ancillas_in_units_of_m": plan["live"],
                                "color": {r: {f: plan["colors"][i,j] for j,f in enumerate(ROLES)}
                                          for i,r in enumerate(ROW_NAMES)}}
    report = {"local_passing_words": [" ".join(w) for w in sorted(valid)], "fixed_virtual_clock_weights": WEIGHTS,
              "deadline_lower_bounds": [bound(d) for d in range(10,21)], "plans": plans_summary, "groups": {}}
    for label in ("C7","D8","T5","T6","T10"):
        geo = geometry(label)
        group = {}
        for name,plan in plans.items():
            check = transfer(geo,plan)
            require(check["wrong_output_rows"] == 0, "incorrect positive schedule")
            group[name] = check
        # Swap two X0 data tick assignments from 6 and 10 without changing flags or physical conflicts.
        neg = {r: dict(row) for r,row in native.items()}
        neg["X0"]["Q00"] = (5,10)
        neg["X0"]["Q10"] = (8,6)
        bad = transfer(geo,timing(neg,schema["row_offsets"]["6"],valid))
        require(bad["wrong_output_rows"] > 0, "negative control unexpectedly passes")
        group["negative_lag6_X0_data_swap"] = bad
        report["groups"][label] = group
        if label == "T10" and payload:
            report["compare_payload"] = verify_payload(payload,geo)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--calendar",type=Path,default=HERE/"calendar_family.json")
    parser.add_argument("--payload",type=Path)
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    data = json.dumps(run(args.calendar,args.payload),indent=2)+"\n"
    if args.output:
        args.output.write_text(data)
    else:
        print(data,end="")


if __name__ == "__main__":
    main()
