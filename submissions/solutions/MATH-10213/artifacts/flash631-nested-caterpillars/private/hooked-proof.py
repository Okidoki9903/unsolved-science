"""Verify affine covers of private pendant sites in hooked residue classes."""

import argparse
import json
from pathlib import Path
from time import perf_counter

import z3


HERE = Path(__file__).resolve().parent


class Layout:
    def __init__(self, residue, m, removal, sides):
        self.residue, self.m, self.removal, self.sides = residue, m, removal, sides
        self.n = 4 * m + (2 if residue == 2 else -1)
        self.top = 3 * self.n + 1
        self.alternative = residue == 2 and len(sides) == 5
        if self.alternative:
            self.events = ((1, 1), (m + 1, 1), (2 * m + 2, 2 * m))
        elif residue == 2:
            self.events = ((1, 1), (m, 1), (2 * m + 1, 2 * m - 1))
        else:
            self.events = ((1, 1), (2 * m, 2 * m - 1), (4 * m - 2, m))

    def contains(self, i):
        return z3.And(i >= 0, i < self.n - 1)

    def data(self, orig):
        m = self.m
        A = orig == 0
        if self.alternative:
            C, E, F, late = orig == m, orig == 2 * m, orig == 2 * m + 1, orig > 2 * m + 1
            specials = (A, C, E, F, late)
            j = orig - 2 * m - 1
            width = z3.If(A, self.top, z3.If(late, 8 * m + 4 - j,
                          12 * m + 6 - orig - z3.If(orig > m, 1, 0)))
            gap = z3.If(A, 4 * m + 2, z3.If(C, 1, z3.If(E, 2 * m + 1,
                        z3.If(F, 4 * m + 1, z3.If(late, 4 * m + 2 - 2 * j,
                                                  4 * m + 1 - 2 * orig)))))
        elif self.residue == 2:
            C, F, late = orig == m - 1, orig == 2 * m, orig > 2 * m
            specials = (A, C, F, late)
            j = orig - 2 * m - 1
            width = z3.If(A, self.top, z3.If(late, 8 * m + 5 - j,
                          12 * m + 6 - orig - z3.If(orig >= m, 1, 0)))
            gap = z3.If(A, 2 * m + 3, z3.If(C, 1, z3.If(F, 4 * m + 1,
                        z3.If(late, 4 * m + 2 - 2 * j, 4 * m + 1 - 2 * orig))))
        else:
            H, F, C = orig == 2 * m - 1, orig == 2 * m, orig == 4 * m - 2
            late = z3.And(orig > 2 * m, z3.Not(C))
            specials = (A, H, F, C, late)
            j = orig - 2 * m
            width = z3.If(A, self.top, z3.If(C, 5 * m, z3.If(orig < 2 * m,
                          12 * m - 3 - orig, 8 * m - 2 - j)))
            gap = z3.If(A, 4 * m - 1, z3.If(H, 4 * m - 2, z3.If(F, 2 * m - 1,
                        z3.If(C, 1, z3.If(late, 4 * m - 1 - 2 * j -
                              z3.If(j >= m, 2, 0), 4 * m - 2 - 2 * orig)))))
        return width, gap, specials

    def row(self, i):
        orig = i + z3.If(i >= self.removal, 1, 0)
        left, right = i / 2, self.top - (i + 1) / 2
        for idx, extra in (*self.events, (self.removal, 1)):
            event = idx - z3.If(idx > self.removal, 1, 0)
            left += z3.If(z3.And(i >= event, event % 2 == 0), extra, 0)
            right -= z3.If(z3.And(i >= event, event % 2 == 1), extra, 0)
        width, gap, specials = self.data(orig)
        flexible = z3.Not(z3.Or(*specials))
        from_left = z3.Or(*(condition for flag, condition in zip(self.sides, specials, strict=True) if flag))
        return left, right, gap, flexible, z3.If(from_left, left + gap, right - gap), width

    def geometry(self):
        a = z3.Int("a")
        l, r, g, _, _, width = self.row(a)
        ml, mr, *_ = self.row(a + 1)
        start_l, start_r, *_ = self.row(z3.IntVal(0))
        return {
            "rails": z3.And(self.contains(a), z3.Or(l < 0, r > self.top,
                l == self.top - 1, r == self.top - 1, r - l != width, g <= 0, g >= width)),
            "railAnchors": z3.Or(start_l != 0, start_r != self.top),
            "alternates": z3.And(self.contains(a), self.contains(a + 1),
                z3.If(a % 2 == 0, z3.Or(l != ml, mr >= r), z3.Or(ml <= l, mr != r))),
            "capRow": z3.Or(self.removal < 2, self.removal >= self.n),
        }

    def pairing(self):
        a, b = z3.Ints("a b")
        w, g, _ = self.data(a)
        w2, g2, _ = self.data(b)
        p, q = w - g - self.n, w - self.n
        r, s = w2 - g2 - self.n, w2 - self.n
        valid_a = z3.And(0 <= a, a < self.n)
        valid_b = z3.And(0 <= b, b < self.n)
        return {
            "pairingBounds": z3.And(valid_a, z3.Or(g < 1, g > self.n, p < 1,
                p >= q, q > 2 * self.n + 1, p == 2 * self.n, q == 2 * self.n)),
            "pairingInjectivity": z3.And(valid_a, valid_b, a != b,
                z3.Or(g == g2, p == r, p == s, q == r, q == s)),
        }

    def placement(self, site, reflected, placement):
        host = self.n - 2 - site if reflected else site
        l, r, g, _, _, _ = self.row(host)
        tip = l + g if placement < 6 else r - g
        w, d, _ = self.data(self.removal)
        shape = (0, d, w) if placement % 6 < 3 else (0, w - d, w)
        anchor = placement % 3
        pendant = [tip + offset - shape[anchor] for offset in shape]
        a, b, c = z3.Ints("a b c")
        ll, rr, gg, ff, pp, _ = self.row(a)
        lb, rb, gb, fb, pb, _ = self.row(b)

        def taken(label, witness):
            x, y, _, flex, fixed, _ = self.row(witness)
            return z3.Or(label == self.top - 1, *(label == z for z in pendant),
                z3.And(self.contains(witness), z3.Or(label == x, label == y,
                    z3.And(witness != host, z3.Not(flex), label == fixed))))

        return {
            "fixed": z3.And(self.contains(a), a != host, z3.Not(ff),
                z3.Or(pp == self.top - 1, z3.And(self.contains(b), z3.Or(pp == lb, pp == rb,
                    z3.And(a != b, b != host, z3.Not(fb), pp == pb))))),
            "flexible": z3.And(self.contains(a), self.contains(b), a != b,
                a != host, b != host, ff, fb, z3.Or(ll + gg == lb + gb, ll + gg == rb - gb,
                    rr - gg == lb + gb, rr - gg == rb - gb)),
            "pendant": z3.Or(z3.Not(self.contains(host)), d <= 0, d >= w,
                *(z3.Or(z < 0, z > self.top, z == self.top - 1,
                    z3.And(self.contains(a), z3.Or(z == ll, z == rr,
                    z3.And(a != host, z3.Not(ff), z == pp)))) for z in pendant)),
            "available": z3.And(self.contains(a), a != host, ff,
                taken(ll + gg, b), taken(rr - gg, c)),
        }


def solve(table, timeout):
    results = []
    for part in table:
        residue, first, period, holes = [part[k] for k in ("residue", "first", "period", "holes")]
        sections = part["sections"]
        t, site = z3.Ints("t site")
        m = first + period * t
        site_count = 2 * m + (1 if residue == 2 else -1)
        intervals = []
        checked = set()
        paired = set()

        def check(name, bad, *domain):
            solver = z3.SolverFor("QF_LIA")
            solver.set(timeout=timeout, threads=1)
            solver.add(t >= 0, *domain, bad)
            start = perf_counter()
            status = solver.check()
            info = [residue, first, name, str(status), round(perf_counter() - start, 6)]
            if status == z3.sat:
                info.append(str(solver.model()))
            elif status == z3.unknown:
                info.append(solver.reason_unknown())
            if status != z3.unsat:
                print(info, flush=True)
            results.append(info)

        for idx, (parity, lo, step_lo, hi, step_hi, removal0, removal_step, sides, reverse, placement) in enumerate(sections):
            if parity not in (0, 1) or not 0 <= placement < 12 or type(reverse) != bool:
                raise ValueError("invalid recipe")
            if len(sides) not in ((4, 5) if residue == 2 else (5,)) or any(x not in (0, 1) for x in sides):
                raise ValueError("invalid triangle side flags")
            a, b = lo + step_lo * t, hi + step_hi * t
            domain = z3.And(site % 2 == parity, a <= site, site <= b)
            intervals.append(domain)
            check(f"section-{idx}:domain", z3.Or(site < 0, site >= site_count), domain)
            layout = Layout(residue, m, removal0 + removal_step * t, sides)
            geometry_key = layout.alternative, removal0, removal_step
            if geometry_key not in checked:
                for name, query in layout.geometry().items():
                    check(f"section-{idx}:{name}", query)
                checked.add(geometry_key)
            if layout.alternative not in paired:
                for name, query in layout.pairing().items():
                    check(name, query)
                paired.add(layout.alternative)
            for name, query in layout.placement(site, reverse, placement).items():
                check(f"section-{idx}:{name}", query, domain)
        intentionally_excluded = [site == x + y * t for x, y in holes]
        check("coverage", z3.Not(z3.Or(*intervals, *intentionally_excluded)), site >= 0, site < site_count)
        print(residue, first, len(sections), flush=True)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path, nargs="?", default=HERE / "hooked-schedule.json")
    parser.add_argument("--timeout", type=int, default=10000)
    args = parser.parse_args()
    table = json.loads(args.table.read_text(encoding="utf-8"))
    expected = {(r, m, step) for r, step in ((2, 6), (3, 18)) for m in range(120, 120 + step)}
    actual = {(x["residue"], x["first"], x["period"]) for x in table}
    if actual != expected or len(table) != len(expected) or any(x["holes"] for x in table):
        raise ValueError("the table must cover every progression without exclusions")
    results = solve(table, args.timeout)
    if any(row[3] != "unsat" for row in results):
        raise SystemExit("At least one counterexample query failed")
    print(json.dumps({"unsat": len(results), "version": z3.get_version_string(),
                      "sections": sum(len(x["sections"]) for x in table),
                      "progressions": len(table), "parameterStart": 120}))


if __name__ == "__main__":
    main()
