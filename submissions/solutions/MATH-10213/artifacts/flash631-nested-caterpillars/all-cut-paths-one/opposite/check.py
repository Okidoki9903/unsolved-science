"""Read-only replay for the opposite-center reversed Bang construction."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random
from runpy import run_path
import json

HERE=Path(__file__).resolve().parent
R=run_path(str(HERE/"repair.py"))


def require(truth,message):
    if not truth:
        raise ValueError(message)


def exact_inventory(m, r):
    """Exhaust minority-position sets with an independently written donor test."""
    x_sets = list(combinations(range(2, m), r))
    y_sets = [(y, sum(1 << j for j in y)) for y in combinations(range(1, m-1), r)]
    failures = set()
    for x in x_sets:
        u = m-1+r
        low_stream = {
            5*m-2-2*i+sum(j < i-(m-1) for j in x)
            for i in range(m+1, 2*m-1)
        }
        options = []
        for d in range(1, min(2, m-2)+1):
            pool = [
                z for z in range(1, 2*m-1)
                if z % 2 == d % 2 and z <= m+d-1
                and u < d-1+2*z < u+2*m-1
                and d-1+2*z not in low_stream
            ]
            for rows in combinations(pool, d):
                positions = [z-s for s, z in enumerate(rows)]
                if all(0 <= j <= m for j in positions):
                    options.append(sum(1 << j for j in set(positions)))
        for y, mask in y_sets:
            if all(mask & needed for needed in options):
                failures.add((x, y))
    residual = []
    for x, y in sorted(failures):
        mirror = tuple(m-j for j in y[::-1]), tuple(m-j for j in x[::-1])
        if (x, y) <= mirror and mirror in failures:
            residual.append([list(x), list(y)])
    return residual, len(x_sets)*len(y_sets)


def finite():
    witnesses=json.loads((HERE/"witnesses.json").read_bytes())
    tiny=json.loads((HERE/"tiny-opposite.json").read_bytes())
    tiny_classes = set()
    for word in map("".join, product("LR", repeat=4)):
        if word[1] != word[2]:
            twin = word.translate(R["FLIP"])
            tiny_classes.add(min(word, word[::-1], twin, twin[::-1]))
    scored = set()
    for word in tiny:
        twin = word.translate(R["FLIP"])
        scored.add(min(word, word[::-1], twin, twin[::-1]))
    require(scored == tiny_classes and len(tiny) == len(scored),
            "incomplete order-five census")
    for w,rows in tiny.items():
        R["SOURCE"]["audit"](rows,w)
    stat=Counter()
    baseline=json.loads((HERE/"donor-residual.json").read_bytes())
    for m in range(1,32):
        expected=[]
        for r in range(min(2,max(0,m-2))+1):
            survivors, count = exact_inventory(m, r)
            expected.extend(survivors)
            stat["finite parameter classes"] += 1
            stat["minority profiles examined before mirror symmetry"] += count
            if m<=10:
                actual=[]
                for x in combinations(range(2,m),r):
                    for y in combinations(range(1,m-1),r):
                        other=R["mirror"](m,x,y)
                        if other<(x,y):
                            continue
                        stat["small literal profiles"]+=1
                        donor=R["donors"](m,x,y)
                        back=R["donors"](m,*other)
                        if donor:
                            R["place"](m,x,y,donor)
                        elif back:
                            R["place"](m,*other,back)
                        else:
                            actual.append([list(x),list(y)])
                require(sorted(actual)==sorted(survivors),("independent small census",m,r))
        require(sorted(expected) == baseline[str(m)], ("SMT inventory discrepancy",m))
        cases=witnesses.get(str(m),[])
        require(len(cases)==len(expected) and
                sorted([obj["x"],obj["y"]] for obj in cases)==sorted(expected),
                ("frozen literal list or coverage mismatch",m))
        for obj in cases:
            R["SOURCE"]["audit"](obj["triangles"],R["profile"](m,obj["x"],obj["y"]))
        stat["finite witnesses"]+=len(cases)
    require(stat["finite witnesses"]==47,"missing small literal witness")
    # Alter the first literal graph and verify that the edge/incidence check rejects it.
    key=next(iter(tiny))
    bad=[row[:] for row in tiny[key]]
    bad[0][0]=bad[0][1]
    try:
        R["SOURCE"]["audit"](bad,key)
    except ValueError:
        stat["corruption controls"]+=1
    else:
        raise ValueError("corrupt literal graph was accepted")
    stat["order-five opposite-center representatives"]=len(tiny)
    return stat


def original_controls():
    stat = Counter()
    for m in (2, 3):
        c = 2*m
        for padded in map("".join, product("LR", repeat=4*m-2)):
            word = padded[:c-1]+"RL"+padded[c-1:]
            twin = word[::-1].translate(R["FLIP"])
            solved = False
            for oriented, turn in product((word, twin), (False, True)):
                graph = R["SOURCE"]["original_frame"](m, oriented, turn)
                try:
                    R["SOURCE"]["audit"](graph, word)
                except ValueError:
                    stat["failing original frames"] += 1
                else:
                    stat["successful original frames"] += 1
                    solved = True
            if not solved:
                X, Y = word[m-1:2*m], word[2*m:3*m+1]
                x = tuple(i for i, a in enumerate(X) if a == "L")
                y = tuple(i for i, a in enumerate(Y) if a == "R")
                require(word == R["profile"](m, x, y) and len(x) == len(y) <= 2
                        and X.startswith("RR") and X.endswith("R")
                        and Y.startswith("L") and Y.endswith("LL"),
                        ("four failing layouts outside the reduced case",m,word))
                stat["four-failure reductions"] += 1
    return stat


def analytic_controls():
    rng=Random(579415)
    stat=Counter()
    for m in (*range(32,48),64,97,137,400,1022):
        for r in range(3):
            x_range=range(2,m)
            y_range=range(1,m-1)
            endpoint=lambda q,high:tuple(sorted(list(q)[-r:] if high and r else list(q)[:r]))
            extremes=[(endpoint(x_range,a),endpoint(y_range,b)) for a in (False,True) for b in (False,True)]
            interior=[(tuple(sorted(rng.sample(x_range,r))),tuple(sorted(rng.sample(y_range,r)))) for _ in range(16)]
            for x,y in [*extremes,*interior]:
                chosen=R["donors"](m,x,y)
                require(chosen,("analytic-graft hypothesis failure",m,x,y))
                R["place"](m,x,y,chosen)
                stat[f"{len(chosen)} donor cases"]+=1
    require(not list(R["candidates"](32,(),1)) and len(R["donors"](32,(),()))==2,
            "both one- and two-donor cases must be exercised")
    stat["one-donor obstruction controls"]=1
    return stat


if __name__=="__main__":
    counts={"finite":dict(finite()),"original_frames":dict(original_controls()),
            "analytic_controls":dict(analytic_controls())}
    print(json.dumps(counts,indent=2))
