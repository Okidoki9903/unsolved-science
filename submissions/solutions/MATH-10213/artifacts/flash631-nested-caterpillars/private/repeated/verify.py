"""Replay the all-order ordinary repeated-private proofs with exact integers."""

from itertools import product
import json
from pathlib import Path
from runpy import run_path

import z3


HERE = Path(__file__).resolve().parent
MODEL = run_path(str(HERE / "layout.py"))
LITERAL = MODEL["LITERAL"]


def solver(*clauses):
    result = z3.SolverFor("QF_LIA")
    result.set(threads=1, timeout=15000)
    result.add(*clauses)
    return result


def expect(query, status, context):
    result = query.check()
    if result != status:
        detail = query.model() if result == z3.sat else query.reason_unknown() if result == z3.unknown else None
        raise ValueError(context, str(result), detail)


def ranges(residue, m, i):
    if residue:
        return ((5 <= i, 3 * i <= 2 * m - 12),
                (3 * i >= 2 * m + 12, 3 * i <= 4 * m - 60, i != m),
                (3 * i >= 4 * m + 4, i <= 2 * m - 3))
    return ((5 <= i, 3 * i <= 2 * m - 10),
            (3 * i >= 2 * m + 4, 3 * i <= 4 * m - 56),
            (2 * m + 21 <= i, 3 * (i - 2 * m - 1) <= 2 * m - 4))


def regular_recipe(residue, r, mode, parity, after):
    if residue:
        if mode == 1:
            depth = (2 * r - 1 - (3 + r % 2 if after else 4) - parity) % 3
            other, side, shape = depth + 3, 1, 4
        else:
            depth, other, side, shape = 0, 1, int(mode == 2), 3 if mode == 0 else 2
        pins = (1 - r % 2, 0, 1)
    else:
        p, q = ((1, 1), (0, 1), (1, 0))[r]
        if mode == 0:
            depth = 1 if p else 2
            other, side, shape = depth + (1 if p != q else 2), 0, 3
        else:
            mod = (2 * r - 1 - parity) % 3 if mode == 1 else (2 + parity) % 3
            depth = next(k for k in range(1, 7) if k % 2 == p and k % 3 == mod)
            other = next(k for k in range(7, 13) if k % 2 == q and k % 3 == mod)
            side, shape = (1, 4) if mode == 1 else (0, 0)
        pins = (0, 0, 0)
    return (("tail", other), ("tail", depth), 0, side, (shape, shape), pins)


def regular(residue):
    period = 6 if residue else 3
    if residue:
        classes = [case for case in product(range(period), range(3), range(2), range(2))
                   if case[1] == 1 or case[2:] == (0, 0)]
    else:
        classes = [(r, mode, parity, 0) for r, mode, parity in product(range(period), range(3), range(2))
                   if mode or parity == 0]
    count = 0
    for r, mode, parity, after in classes:
        t, q = z3.Ints("t q")
        start = 64 + (r - 64) % period
        m = start + period * t
        use_parity = mode == 1 or (not residue and mode == 2)
        base = 2 * q + parity if use_parity else q
        late = not residue and mode == 2
        site = 2 * m + 1 + base if late else base
        recipe = regular_recipe(residue, r, mode, parity, after)
        side = () if not (residue and mode == 1) else (site > m if after else site < m,)
        failure = MODEL["counterexample"](m, residue, site, recipe, "regular")
        expect(solver(t >= 0, *ranges(residue, m, site)[mode], *side, failure), z3.unsat,
               ("regular", residue, r, mode, parity, after))
        for actual_m in (start, start + 60):
            eligible = [i for i in range(4 * actual_m + residue - 2) if all(ranges(residue, actual_m, i)[mode])
                        and (not use_parity or (i - (2 * actual_m + 1 if late else 0)) % 2 == parity)
                        and (not (residue and mode == 1) or (i > actual_m) == bool(after))]
            for i in {eligible[0], eligible[-1]} if eligible else ():
                LITERAL["build"](actual_m, residue, i, recipe)
                count += 1
    return {"queries": len(classes), "literalControls": count}


def central_zero():
    rows = json.loads((HERE / "zero-middle.json").read_text(encoding="utf-8"))
    for r in range(3):
        t, i = z3.Ints("t i")
        m = 64 + (r - 64) % 3 + 3 * t
        recipe = (("tail", 1), ("tail", 0), 0, 1, (2, 2), (0, int(r != 2), 0))
        failure = MODEL["counterexample"](m, 0, i, recipe, "middle")
        query = solver(t >= 0, 2 * m - 23 <= i, i <= 2 * m - 2, failure)
        for order, site, alternate in rows:
            if order % 3 != r:
                continue
            query.push()
            query.add(m == order, i == site)
            expect(query, z3.sat, ("failed regular middle recipe", order, site))
            query.pop()
            LITERAL["build"](order, 0, site, alternate)
            query.add(z3.Or(m != order, i != site))
        expect(query, z3.unsat, ("middle coverage", r))
    return {"queries": 3, "confirmedFailuresWithLiteralReplacements": len(rows)}


def gaps(residue):
    name = ("zero-gaps.json", "one-gaps.json")[residue]
    rows = json.loads((HERE / name).read_text(encoding="utf-8"))
    m, i, t = z3.Ints("order site progression")
    oldlast = 4 * m + residue - 3
    admissions = [z3.And(*bounds) for physical in (i, oldlast - i) for bounds in ranges(residue, m, physical)]
    if not residue:
        admissions.append(2 * m - 23 <= i)
    for start, site, step, period, recipe in rows:
        admissions.append(z3.And(m >= start, m % period == start % period,
                                 i == site + step * ((m - start) / period)))
        failure = MODEL["counterexample"](start + period * t, residue, site + step * t, recipe, "gap")
        expect(solver(t >= 0, failure), z3.unsat, ("gap", residue, start, site, step, period))
        for sample in (0, 1, 10):
            LITERAL["build"](start + period * sample, residue, site + step * sample, recipe)
    expect(solver(m >= 64, 0 <= i, 2 * i <= oldlast, z3.Not(z3.Or(*admissions))), z3.unsat,
           ("full site coverage", residue))
    return {"recipesUnsat": len(rows), "coverageUnsat": 1, "literalControls": 3 * len(rows)}


if __name__ == "__main__":
    result = {"z3": z3.get_version_string()}
    for r in (0, 1):
        result[str(r)] = {"regular": regular(r), "gaps": gaps(r)}
        if not r:
            result[str(r)]["central"] = central_zero()
        print(json.dumps({"residue": r, "result": result[str(r)]}), flush=True)
    print(json.dumps(result))
