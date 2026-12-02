"""Check the prescribed two-site theorem by unbounded integer arithmetic."""

import json
from pathlib import Path
from runpy import run_path

import z3


RECIPES = run_path(str(Path(__file__).with_name("recipes.py")))


class Geometry:
    def __init__(self, m, depths):
        self.m, self.n, self.depths = m, 4 * m, depths
        self.omissions = self.n - 1 - max(depths), self.n - 1 - min(depths)

    def contains(self, row):
        return z3.And(0 <= row, row < self.n - 2)

    def data(self, orig):
        m, n = self.m, self.n
        j = orig - 2 * m - 1
        width = z3.If(orig <= 2 * m, 12 * m - orig,
                      z3.If(orig == n - 1, 5 * m + 1, 8 * m - 1 - j))
        gap = z3.If(orig < 2 * m, 4 * m - 2 * orig,
                    z3.If(orig == 2 * m, 4 * m - 1,
                          z3.If(orig == 2 * m + 1, 2 * m - 1,
                                z3.If(orig == n - 1, 1, 4 * m - 1 - 2 * j - z3.If(j >= m, 2, 0)))))
        return width, gap

    def row(self, i):
        m, n = self.m, self.n
        first, second = self.omissions
        orig = i + z3.If(i >= first, 1, 0) + z3.If(i >= second - 1, 1, 0)
        left, right = i / 2, 3 * n - (i + 1) / 2
        events = ((2 * m + 1, 2 * m), (first, 1), (second - 1, 1), (n - 3, m))
        for index, extra in events:
            left += z3.If(z3.And(i >= index, index % 2 == 0), extra, 0)
            right -= z3.If(z3.And(i >= index, index % 2 == 1), extra, 0)
        width, gap = self.data(orig)
        flex = orig < 2 * m
        tip = z3.If(z3.Or(orig <= 2 * m + 1, orig == n - 1), left + gap, right - gap)
        return left, right, gap, width, flex, tip

    def checks(self, sites, shapes):
        a, b, c = z3.Ints("a b c")
        n = self.n
        lower, upper, g, w, flexible, fixed = self.row(a)
        lb, rb, gb, _, fb, pb = self.row(b)
        l0, r0, *_ = self.row(z3.IntVal(0))
        l1, r1, *_ = self.row(a + 1)
        w2, g2 = self.data(b)
        wa, ga = self.data(a)
        p, q, r, s = wa - ga - n, wa - n, w2 - g2 - n, w2 - n
        valid_a, valid_b = z3.And(0 <= a, a < n), z3.And(0 <= b, b < n)
        caps = []
        for site, depth, shape in zip(sites, self.depths, shapes, strict=True):
            left, _, gap, *_ = self.row(site)
            anchor = left + gap
            width, short = self.data(n - 1 - depth)
            delta = {0: (short, width), 1: (-short, width - short), 3: (width - short, width)}
            u, v = delta[shape]
            caps.extend((anchor, anchor + u, anchor + v))

        def taken(label, witness):
            l, r, _, _, flex, tip = self.row(witness)
            return z3.Or(*(label == v for v in caps),
                         z3.And(self.contains(witness), z3.Or(label == l, label == r,
                            z3.And(z3.Not(flex), label == tip))))

        host = z3.Or(*(a == site for site in sites))
        return {
            "pair bounds": z3.And(valid_a, z3.Or(p < 1, p >= q, q > 2 * n, ga <= 0, ga > n)),
            "pair uniqueness": z3.And(valid_a, valid_b, a != b,
                z3.Or(p == r, p == s, q == r, q == s, ga == g2)),
            "rail bounds": z3.Or(l0 != 0, r0 != 3 * n, z3.And(self.contains(a),
                z3.Or(lower < 0, upper > 3 * n, upper - lower != w, g <= 0, g >= w))),
            "alternation": z3.And(self.contains(a), self.contains(a + 1),
                z3.If(a % 2 == 0, z3.Or(l1 != lower, r1 >= upper), z3.Or(l1 <= lower, r1 != upper))),
            "fixed tips": z3.And(self.contains(a), self.contains(b), z3.Not(flexible),
                z3.Or(fixed == lb, fixed == rb, z3.And(a != b, z3.Not(fb), fixed == pb))),
            "flexible options": z3.And(self.contains(a), self.contains(b),
                a != b, flexible, fb, z3.Or(lower + g == lb + gb, lower + g == rb - gb,
                                            upper - g == lb + gb, upper - g == rb - gb)),
            "caps": z3.Or(*(z3.Not(self.contains(site)) for site in sites),
                z3.Not(z3.Distinct(*caps)), *(z3.Or(v < 0, v > 3 * n, z3.And(self.contains(a),
                    z3.Or(v == lower, v == upper, z3.And(z3.Not(flexible), v == fixed)))) for v in caps)),
            "availability": z3.And(self.contains(a), flexible, z3.Not(host),
                taken(lower + g, b), taken(upper - g, c)),
        }



def prove(adjacent):
    t, i, j = z3.Ints("t i j")
    logic = (z3.And, z3.Or, z3.Not)
    if adjacent:
        sites = (i, i + 1)
        menu = RECIPES["adjacent"](i, *logic)
    else:
        sites = (i, j)
        menu = RECIPES["separated"](i, j, *logic)
    tally = {"unsat": 0, "sat": 0, "unknown": 0}
    for residue, cases in enumerate(menu):
        m = 60 + residue + 3 * t
        domain = [t >= 0, i >= 1, 2 * sites[-1] <= m]
        if not adjacent:
            domain.append(j >= i + 2)
        coverage = z3.Not(z3.Or(*(condition for condition, _, _ in cases)))
        tests = [(z3.BoolVal(True), "coverage", coverage)]
        for index, (condition, depths, shapes) in enumerate(cases):
            for name, bad in Geometry(m, depths).checks(sites, shapes).items():
                tests.append((condition, f"{index} {name}", bad))
        for condition, name, bad in tests:
            solver = z3.SolverFor("QF_LIA")
            solver.set(threads=1, timeout=10000)
            solver.add(*domain, condition, bad)
            status = solver.check()
            tally[str(status)] += 1
            if status != z3.unsat:
                evidence = solver.model() if status == z3.sat else solver.reason_unknown()
                print(residue, name, status, evidence, flush=True)
    return tally


if __name__ == "__main__":
    results = {"adjacent": prove(True), "separated": prove(False)}
    print(json.dumps({"z3Version": z3.get_version_string(), **results}))
    if any(value["sat"] or value["unknown"] for value in results.values()):
        raise SystemExit("At least one two-site check failed")
