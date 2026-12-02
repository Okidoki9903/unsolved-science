"""Check each unbounded graft case and the completeness of the case split."""

from itertools import product
import json
from pathlib import Path
from runpy import run_path

import z3


HERE = Path(__file__).resolve().parent
P = run_path(str(HERE / "arithmetic.py"))


def table():
    rows = json.loads((HERE / "cases.json").read_text(encoding="utf-8"))
    cases = {tuple(row[:4]): row[4] for row in rows}
    expected = set(product(["cross"], range(3), range(2), range(2)))
    expected.update(product(["end", "central"], range(3), range(2), [None]))
    if set(cases) != expected or len(cases) != len(rows):
        raise ValueError("incorrect case inventory")
    return cases


def domain(key, s, a, b):
    block, residue, p, q = key
    if block == "cross":
        location = z3.And(a <= 2 * s - 1, 2 * s <= b, b <= 4 * s - 4, a % 2 == p, b % 2 == q)
    elif block == "end":
        location = z3.And(a == 1, b <= 2 * s - 2, b % 2 == p)
    else:
        location = z3.And(b == 2 * s - 1, a % 2 == p)
    return z3.And(s % 3 == residue, location)


def main():
    cases = table()
    s, a, b = z3.Ints("s a b")
    base = (s >= 8, 1 <= a, a + 2 <= b, b <= 4 * s - 3, a + b <= 4 * s - 2)
    for key, recipe in cases.items():
        reverse, mode, flags, cap = recipe
        geo = P["LAYOUT"](s, a, b, reverse, "full" if mode == "O" else mode, flags)
        solver = z3.SolverFor("QF_LIA")
        solver.set(threads=1, timeout=15000)
        solver.add(*base, domain(key, s, a, b), P["fails"](geo, cap, "case"))
        status = solver.check()
        print(key, str(status), flush=True)
        if status != z3.unsat:
            raise ValueError(solver.model() if status == z3.sat else solver.reason_unknown())
    simple_families = (z3.And(a == 1, b == 4 * s - 3), z3.And(a >= 2, b <= 2 * s - 2))
    solver = z3.SolverFor("QF_LIA")
    solver.set(threads=1, timeout=15000)
    solver.add(*base, z3.Not(z3.Or(*simple_families, *(domain(key, s, a, b) for key in cases))))
    if solver.check() != z3.unsat:
        raise ValueError("an unassigned pair of sites remains")
    print(json.dumps({"z3": z3.get_version_string(), "graftCasesUnsat": len(cases), "coverageUnsat": 1}))


if __name__ == "__main__":
    main()
