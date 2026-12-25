"""Check an affine placement schedule for order 4m+1 using exact integer queries."""

from collections import Counter
from pathlib import Path
from time import perf_counter
import argparse
import json
import z3


ROOT = Path(__file__).resolve().parent


class Geometry:
    def __init__(self, m, e, d, flip_middle, override):
        self.m, self.e, self.d = m, e, d
        self.flip_middle, self.override = flip_middle, override

    def contains(self, row):
        return z3.And(row >= 0, row < 4 * self.m)

    def row(self, t):
        m, e, d = self.m, self.e, self.d
        orig = t + z3.If(t >= 4 * m - d, 1, 0)
        post = z3.If(orig > m, 1, 0)
        early_left = orig / 2 + e * post
        early_right = 12 * m + 3 - (orig + 1) / 2 - (1 - e) * post
        early_gap = z3.If(orig == m, 1, z3.If(orig == 2 * m - 1, 4 * m + 1,
                           z3.If(orig == 2 * m, 2 * m - 1, 4 * m - 1 - 2 * orig)))
        j = orig - (2 * m + 1)
        before = j < 2 * m - 1 - d
        late_left = m + e + z3.If(before, (j + 1) / 2, j / 2 + int(d % 2 == 0))
        late_right = 9 * m + 2 + e + z3.If(before, -(j / 2),
                                          int(d % 2 == 0) - (j + 1) / 2)
        left = z3.If(orig <= 2 * m, early_left, late_left)
        right = z3.If(orig <= 2 * m, early_right, late_right)
        gap = z3.If(orig <= 2 * m, early_gap, 4 * m - 2 * j)
        flexible = z3.And(orig < 2 * m - 1, orig != m)
        from_left = z3.Or(orig == 2 * m - 1, z3.And(orig == m, e == 1),
                          z3.And(orig == 2 * m, bool(e) == self.flip_middle))
        if self.override:
            from_left = z3.Or(from_left, orig == 2 * m + 1 + 2 * ((m - 2) / 6))
        fixed = z3.If(from_left, left + gap, right - gap)
        expected_width = z3.If(orig <= 2 * m, 12 * m + 3 - orig - post, 8 * m + 2 - j)
        return left, right, gap, flexible, fixed, expected_width

    def endpoints_or_fixed(self, label, witness_row, omit_fixed=None):
        left, right, _, flexible, fixed, _ = self.row(witness_row)
        use_fixed = z3.Not(flexible) if omit_fixed is None else z3.And(z3.Not(flexible),
                                                                     witness_row != omit_fixed)
        return z3.And(self.contains(witness_row), z3.Or(label == left, label == right,
                                                        z3.And(use_fixed, label == fixed)))

    def geometry_queries(self):
        m = self.m
        a, b = z3.Ints("row_a row_b")
        l, r, g, flexible, fixed, width = self.row(a)
        l2, r2, g2, flexible2, fixed2, _ = self.row(b)
        next_l, next_r, *_ = self.row(a + 1)
        return {
            "widthsAndBounds": z3.And(self.contains(a),
                z3.Or(l < 0, r > 12 * m + 3, r - l != width, g <= 0, g >= width)),
            "alternating": z3.And(self.contains(a), self.contains(a + 1),
                z3.If(a % 2 == 0, z3.Or(next_l != l, next_r >= r), z3.Or(next_l <= l, next_r != r))),
            "fixedCollision": z3.And(self.contains(a), self.contains(b), z3.Not(flexible),
                z3.Or(fixed == l2, fixed == r2,
                      z3.And(a != b, z3.Not(flexible2), fixed == fixed2))),
            "flexibleCollision": z3.And(self.contains(a), self.contains(b), a != b, flexible, flexible2,
                z3.Or(l + g == l2 + g2, r - g == r2 - g2, l + g == r2 - g2, r - g == l2 + g2)),
        }

    def placement_queries(self, site, reflected, placement):
        m, d = self.m, self.d
        host = 4 * m - 1 - site if reflected else site
        l, r, g, _, _, _ = self.row(host)
        anchor = l + g if placement < 6 else r - g
        width, short = 6 * m + 3 + d, 2 + 2 * d
        shape = (0, short, width) if placement % 6 < 3 else (0, width - short, width)
        pivot = placement % 3
        additions = [anchor + offset - shape[pivot] for i, offset in enumerate(shape) if i != pivot]
        use = (anchor, *additions)

        def blocked(value, witness):
            return z3.Or(*(value == v for v in use), self.endpoints_or_fixed(value, witness, host))

        row, a, b = z3.Ints("row_a blocker_a blocker_b")
        left, right, gap, flexible, _, _ = self.row(row)
        return {
            "pendantRangeAndCollision": z3.Or(z3.Not(self.contains(host)),
                *(z3.Or(v < 0, v > 12 * m + 3, self.endpoints_or_fixed(v, row, host)) for v in use)),
            "blockedFlexibleRow": z3.And(self.contains(row), row != host, flexible,
                blocked(left + gap, a), blocked(right - gap, b)),
        }


def check_table(table):
    """Check slope/intercept coverage as an identity for all t >= 0."""
    if set(table) != {str(m) for m in range(120, 126)}:
        raise ValueError("wrong modulus inventory")
    for key, entries in table.items():
        m0 = int(key)
        for parity in (0, 1):
            next_start, next_slope = parity, 0
            for p, lo, lo_step, hi, hi_step, d, _, _, position, override in entries:
                if p != parity:
                    continue
                if (lo, lo_step) != (next_start, next_slope) or hi < lo or hi_step < lo_step:
                    raise ValueError((key, parity, lo, "interval gap"))
                if any(x % 2 for x in (lo - parity, hi - parity, lo_step, hi_step)):
                    raise ValueError((key, parity, lo, "parity"))
                if not (0 <= d < 5 and 0 <= position < 12 and (not override or m0 % 6 == 2)):
                    raise ValueError((key, lo, "recipe"))
                next_start, next_slope = hi + 2, hi_step
            if (next_start, next_slope) != (2 * m0 + parity, 12):
                raise ValueError((key, parity, "last interval"))


def solve(table, timeout):
    results = []
    for key, entries in table.items():
        m0 = int(key)
        t, site = z3.Ints("t site")
        m = 6 * t + m0
        seen = set()
        for idx, row in enumerate(entries):
            parity, lo, a, hi, b, d, flip, reflected, placement, override = row
            config = (d, flip, override)
            geo = Geometry(m, m0 % 2, *config)
            opts = [(name, f"recipe-{idx}", condition, [site >= lo + a * t, site <= hi + b * t,
                                                          site % 2 == parity])
                    for name, condition in geo.placement_queries(site, reflected, placement).items()]
            if config not in seen:
                opts.extend((name, f"layout-{config}", condition, [])
                            for name, condition in geo.geometry_queries().items())
                seen.add(config)
            for name, scope, condition, extra in opts:
                solver = z3.SolverFor("QF_LIA")
                solver.set(timeout=timeout)
                solver.add(t >= 0, *extra, condition)
                start = perf_counter()
                answer = solver.check()
                record = [m0, scope, name, str(answer), round(perf_counter() - start, 6)]
                if answer == z3.sat:
                    record.append(str(solver.model()))
                elif answer == z3.unknown:
                    record.append(solver.reason_unknown())
                results.append(record)
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timeout", type=int, default=10000)
    args = parser.parse_args()
    table = json.loads((ROOT / "odd-schedule.json").read_text(encoding="utf-8"))
    check_table(table)
    results = solve(table, args.timeout)
    counts = Counter(row[3] for row in results)
    data = {"z3Version": z3.get_version_string(), "counts": counts, "results": results}
    print(json.dumps(data, indent=2))
    if any(row[3] != "unsat" for row in results):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
