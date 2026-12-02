"""Check all hooked three-joint recipe domains, graph labels and case coverage."""

from collections import Counter
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
from runpy import run_path

import z3


HERE = Path(__file__).resolve().parent
LAYOUT = run_path(str(HERE / "layouts.py"))


def domain(name, split, s, a, b, c):
    end = 4 * s - 6
    if name == "late":
        return (2 * s - 1 <= a, a <= b, b <= c, c <= end - 1)
    if name == "mixed":
        return (1 <= a, a <= 2 * s - 5, 2 * s - 1 <= b, b <= c, c <= end - 1)
    if name == "center-head":
        head = (2 * s - 4 <= a, a <= 2 * s - 2) if split is None else (a == 2 * s + split,)
        return (*head, a <= b, b <= c, c <= end - 1)
    if name == "center-middle":
        return (1 <= a, a <= 2 * s - 5, 2 * s - 4 <= b, b <= 2 * s - 3, 2 * s - 1 <= c, c <= end - 1)
    if name == "both-ends":
        return (a == 0, 2 * s - 3 <= b, b <= c, c == end)
    if name != "one-end":
        raise ValueError("unknown recipe domain", name)
    base = (a == 0, 0 <= b, b <= c, c <= end - 1)
    if split == "whole":
        return base
    if split == "EE":
        return (*base, c <= 2 * s - 3)
    if split == "EL":
        return (*base, b <= 2 * s - 3, 2 * s - 2 <= c)
    if split == "LL":
        return (*base, 2 * s - 2 <= b)
    raise ValueError("unknown one-end split", split)


def case_key(s, a, b, c):
    return s % 3, (a + 1) % 2, (b + 2) % 2, (c + 3) % 2


def verify_coverage(cases):
    s, a, b, c = z3.Ints("s a b c")
    end = 4 * s - 6
    admitted = []
    for oriented in ((a, b, c), (end - c, end - b, end - a)):
        values = case_key(s, *oriented)
        for name, key, split, _ in cases:
            admitted.append(z3.And(*domain(name, split, s, *oriented),
                                   *(x == y for x, y in zip(values, key, strict=True))))
    solver = z3.SolverFor("QF_LIA")
    solver.set(threads=1, timeout=25000)
    solver.add(s >= 8, 0 <= a, a <= b, b <= c, c <= end, z3.Not(z3.Or(*admitted)))
    if solver.check() != z3.unsat:
        raise ValueError("the case list did not establish complete coverage")


def solve(name, key, split, recipes, fixed=None):
    q, x, y, z = z3.Ints("q x y z")
    s = 3 * q + key[0]
    a, b, c = (2 * index + parity - i
               for i, (index, parity) in enumerate(zip((x, y, z), key[1:], strict=True), start=1))
    if name in ("one-end", "both-ends"):
        a = z3.IntVal(0)
    if name == "both-ends":
        c = 4 * s - 6
    if name == "center-middle":
        b = 2 * s - 4 + key[2]
    if name == "center-head" and split is not None:
        a = 2 * s + split
    repeats = a + 1, b + 2, c + 3
    solver = z3.SolverFor("QF_LIA")
    solver.set(threads=1, timeout=25000)
    solver.add(s >= 8, *domain(name, split, s, a, b, c),
               *(r % 2 == p for r, p in zip(repeats, key[1:], strict=True)))
    if fixed is not None:
        solver.add(*(v == n for v, n in zip((s, a, b, c), fixed, strict=True)))
    for i, recipe in enumerate(recipes):
        solver.add(z3.simplify(LAYOUT["failure"](s, repeats, recipe, str(i))))
    status = solver.check()
    if status == z3.sat:
        return "sat", tuple(solver.model().eval(v).as_long() for v in (s, a, b, c))
    return ("unsat", None) if status == z3.unsat else ("unknown", solver.reason_unknown())


def decode(raw):
    if raw[0] == 0:
        kind, mode, flags, cap, direction = raw
        return kind, mode, flags, None if cap is None else tuple(cap), direction
    kind, first, side, flags, cap, direction = raw
    if kind != 1:
        raise ValueError("unknown layout kind", kind)
    return kind, first, side, flags, tuple(cap), direction


def samples(name, key, split):
    for start in (8, 14):
        s = start + (key[0] - start) % 3
        choices = [sites for sites in combinations_with_replacement(range(4 * s - 5), 3)
                   if case_key(s, *sites) == key and all(domain(name, split, s, *sites))]
        if not choices:
            raise ValueError("no literal control", name, key, split, s)
        for sites in dict.fromkeys((choices[0], choices[len(choices) // 2], choices[-1])):
            yield s, sites


def main():
    raw = json.loads((HERE / "recipes.json").read_text(encoding="utf-8"))
    cases = [(name, tuple(key), split, tuple(map(decode, recipes))) for name, key, split, recipes in raw]
    expected_keys = set(product(range(3), range(2), range(2), range(2)))
    if len({(name, key, split) for name, key, split, _ in cases}) != len(cases) or any(
            key not in expected_keys or not choices for _, key, _, choices in cases):
        raise ValueError("duplicate, empty or invalid recipe row")
    verify_coverage(cases)
    counts = Counter()
    checked = repeated = 0
    for name, key, split, recipes in cases:
        status, failure = solve(name, key, split, recipes)
        if status != "unsat":
            raise ValueError("counterexample check failed", name, key, split, status, failure)
        counts[name] += 1
        for s, sites in samples(name, key, split):
            if not any(LAYOUT["supports"](s, sites, recipe) for recipe in recipes):
                raise ValueError("literal graph replay failed", name, key, split, s, sites)
            checked += 1
            repeated += len(set(sites)) < 3
    controls = (
        ("mixed", (0, 0, 0, 0), None, (9, 13, 18, 27), (0, "C", "00000", (1, 5), 1), False),
        ("both-ends", (0, 1, 1, 1), None, (9, 0, 15, 30), (1, 0, 1, "100", (0, 0), 0), True),
        ("both-ends", (0, 1, 1, 1), None, (9, 0, 15, 30), (1, 1, 0, "000", (0, 5), 0), False),
        ("one-end", (1, 1, 0, 0), "whole", (10, 0, 10, 11), (1, 1, 0, "100", (1, 4), 0), False),
    )
    for name, key, split, values, recipe, good in controls:
        s, *sites = values
        expected = ("unsat", None) if good else ("sat", values)
        if (LAYOUT["supports"](s, sites, recipe) != good or
                solve(name, key, split, (recipe,), fixed=values) != expected):
            raise ValueError("fixed symbolic and literal control failed", name, values, recipe)
    print(json.dumps({"z3": z3.get_version_string(), "unboundedRecipeCases": dict(counts), "coverageUnsat": 1,
                      "literalChecks": checked, "repeatedLiteralChecks": repeated,
                      "fixedSymbolicLiteralControls": len(controls)}))


if __name__ == "__main__":
    main()
