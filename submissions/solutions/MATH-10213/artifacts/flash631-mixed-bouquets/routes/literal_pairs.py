"""Compare adjacent signatures with the actual unsigned, unordered cactus."""
from collections import defaultdict
from pathlib import Path
from random import Random
from runpy import run_path
import json

source = run_path(str(Path(__file__).with_name("pair_count.py")))
BASES, families, literal = (source[name] for name in ("BASES", "families", "literal"))


SOURCE = Path(__file__).resolve().parent
ROUTES = run_path(str(SOURCE/"routes.py"))
AUDIT = run_path(str(SOURCE/"replay.py"))


def routed(seed, base, shifts, cap):
    rows = ROUTES["orient"](seed)
    s = len(base)//2
    t = len(base)
    result = []
    for j, ((parent,a,b),z) in enumerate(zip(rows,shifts,strict=True)):
        if j+1 < len(rows):
            continuing = rows[j+1][0]
            if continuing == b:
                a,b = b,a
            if a != continuing:
                raise ValueError("seed does not continue as a pure snake")
        for i in range(t):
            result.append((t*parent+z[i],t*a+base[i]+z[i],t*b+base[i]+i-s+z[i]))
    extra, hook = ROUTES["cap_rows"](s,3*len(seed),cap)
    return result+extra,hook


def observed(rows, incident, depths, level):
    """Read child triangles and count their offspring, without vertex labels or column indices."""
    signature = []
    for parent, depth in depths.items():
        if depth != level:
            continue
        children = []
        for i in incident[parent]:
            tips = [v for v in rows[i] if depths[v] == depth+1]
            if tips:
                if len(tips) != 2:
                    raise ValueError("expected two new tips")
                children.append(sum(len(incident[v])-1 for v in tips))
        if children:
            signature.append(tuple(sorted(children)))
    return tuple(sorted(signature))


def intended(base, first, second):
    s = len(base)//2
    group = defaultdict(list)
    for i,a in enumerate(first):
        group[a].append(base[i]+a+s)
    return literal(group.values(),tuple(second.count(j) for j in range(-s,s+1)))


def main():
    rng = Random(10213)
    records = []
    for s,base in BASES.items():
        shifts, parts, occ = families(base)
        zero = (0,)*len(base)
        trial_rules = []
        if s == 4:
            seen = set()
            for p,z in parts.items():
                for m,w in occ.items():
                    sig = literal(p,m)
                    if sig not in seen:
                        seen.add(sig)
                        trial_rules.append([zero,z,w,zero])
        else:
            trial_rules = [[zero]+rng.choices(shifts,k=3) for _ in range(250)]
        cap = "split" if s == 6 else "high"
        initial, hook = routed(AUDIT["SEED4"],base,[zero]*4,cap)
        spectrum = AUDIT["signed"](initial)
        labels = {v for tri in initial for v in tri}
        identities, memo = set(), {}
        for rules in trial_rules:
            rows,h = routed(AUDIT["SEED4"],base,rules,cap)
            inc,depth = AUDIT["audit"](rows,h)
            if h != hook or set(inc) != labels or AUDIT["signed"](rows) != spectrum:
                raise AssertionError("label or indexed signed difference mismatch")
            for j in (1,2):
                if observed(rows,inc,depth,j) != intended(base,rules[j],rules[j+1]):
                    raise AssertionError("literal adjacent type mismatch")
            if [v for v,ids in inc.items() if len(ids) == max(map(len,inc.values()))] != [0]:
                raise AssertionError("ambiguous root")
            if len(inc[max(inc)]) != 1:
                raise AssertionError("maximum is not private")
            identities.add(AUDIT["unrooted"](rows,inc,memo))
        if s==4 and len(identities)!=1143:
            raise AssertionError("lost unrooted examples")
        records.append(dict(s=s,cap=cap,order=len(initial),literal_graphs=len(trial_rules),
                            observed_windows=2*len(trial_rules),unrooted_shapes=len(identities)))
    print(json.dumps(records,indent=2))


if __name__ == "__main__":
    main()
