"""Certify f(8) <= 81. Requires C++20 and OR-Tools 9.14.6206. Run with assertions enabled."""
from fractions import Fraction
from itertools import product
from math import comb, lcm, prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from ortools.sat.python import cp_model
from check_upper import FIVE, enumerate_rows, lift, rank_profiles, satisfies


SIX = [
    (0, 0, 1, 1, 4, 18, 30),
    (0, 0, 3, 4, 8, 36, 72),
    (0, 0, 3, 4, 14, 66, 102),
    (0, 0, 4, 7, 15, 63, 121),
    (0, 0, 8, 15, 33, 137, 259),
    (0, 1, 1, 1, 3, 14, 28),
    (0, 1, 2, 2, 8, 38, 63),
    (0, 1, 3, 5, 10, 45, 87),
    (0, 1, 7, 14, 31, 130, 242),
    (0, 2, 3, 6, 18, 82, 132),
    (0, 2, 4, 8, 17, 75, 139),
    (0, 4, 3, 6, 12, 46, 108),
    (0, 8, 6, 7, 14, 55, 156),
    (1, 1, 1, 1, 1, 11, 24),
    (1, 1, 1, 2, 4, 16, 35),
    (2, 2, 2, 3, 6, 26, 58),
    (2, 6, 5, 10, 20, 80, 178),
    (3, 2, 2, 2, 2, 17, 48),
    (3, 2, 2, 2, 4, 15, 48),
    (3, 2, 4, 6, 12, 49, 110),
    (3, 2, 4, 7, 16, 65, 132),
    (3, 2, 5, 9, 19, 76, 159),
    (3, 3, 5, 7, 14, 0, 127),
    (4, 3, 4, 4, 4, 38, 90),
    (5, 4, 3, 3, 4, 22, 78),
    (5, 4, 6, 6, 10, 55, 132),
    (5, 4, 6, 6, 12, 53, 132),
    (6, 4, 10, 17, 35, 141, 301),
    (6, 10, 9, 10, 19, 92, 222),
    (7, 4, 11, 21, 45, 178, 369),
    (9, 8, 12, 12, 24, 111, 264),
    (10, 4, 14, 27, 57, 223, 471),
    (12, 12, 12, 13, 26, 116, 288),
    (14, 14, 13, 14, 14, 136, 318),
    (14, 14, 15, 16, 32, 147, 354),
    (20, 14, 13, 13, 14, 112, 318),
    (20, 14, 13, 13, 26, 100, 318),
    (23, 24, 24, 26, 52, 236, 576),
    (54, 58, 57, 62, 84, 600, 1374),
    (65, 64, 66, 71, 142, 640, 1572),
    (78, 82, 81, 88, 176, 794, 1950),
]


def check_local_inequalities():
    maxima = {}
    for n in range(1, 6):
        count, rows = rank_profiles(n)
        maxima[n] = max(map(sum, rows))
    assert count == 1385552 and len(rows) == 766
    assert all(satisfies(row, q) for q in FIVE for row in rows)
    tests = [lift(6, b, q) for q in FIVE for b in (0, 1)]
    for m, maximum in maxima.items():
        for b in range(7 - m):
            tests.append(lift(6, b, (1,) * m + (maximum,)))
    exceptions = []
    for row in enumerate_rows(6, tests):
        if row[-1] and sum(row) - 1 > maxima[5]:
            continue
        if any(row[i-1] > comb(6, i) - comb(row[0], i) for i in range(2, 7)):
            continue
        if any(not satisfies(row, q) for q in SIX):
            exceptions.append(row)

    # Test feasible and infeasible controls before all potentially offending profiles.
    controls = [(0, 0, 20, 0, 0, 0), (0, 6, 18, 0, 0, 0), (6, 1, 0, 0, 0, 0)]
    with TemporaryDirectory() as tmp:
        binary = str(Path(tmp) / "check_six")
        source = str(Path(__file__).with_name("check_six.cpp"))
        run(["c++", "-std=c++20", "-O2", source, "-o", binary], check=True)
        query = "".join(" ".join(map(str, v)) + "\n" for v in controls + exceptions)
        result = run([binary], input=query, capture_output=True, text=True, check=True)
        assert result.stdout.split() == ["1", "1", "0"] + ["0"] * len(exceptions)
    print(f"Checked {len(exceptions)} exceptional six-point profiles by exact subset search.")


def vectors(bounds):
    return product(*(range(x + 1) for x in bounds))


def exclude(largest_size, target=82, block_tests=()):
    # Blocks are the private point, the other points of its set, and the exterior.
    blocks = (1, largest_size - 1, 8 - largest_size)
    types = [u for u in vectors(blocks) if 0 < sum(u) <= largest_size
             and not (u[0] and u[1] < largest_size - 1 and u[2] == 0)]
    capacity = [prod(comb(g, t) for g, t in zip(blocks, u)) for u in types]
    model = cp_model.CpModel()
    counts = [model.new_int_var(int(u == (1, largest_size - 1, 0)), cap, str(u))
              for u, cap in zip(types, capacity)]
    model.add(sum(counts) == target)
    for m, inequalities in ((5, FIVE), (6, SIX)):
        for free in vectors(blocks):
            if sum(free) != m:
                continue
            for base in vectors([g - f for g, f in zip(blocks, free)]):
                terms = []
                for j, (u, cap) in enumerate(zip(types, capacity)):
                    offset = tuple(t - b for t, b in zip(u, base))
                    i = sum(offset)
                    if i > 0 and all(0 <= t <= f for t, f in zip(offset, free)):
                        ways = prod(comb(f, t) for f, t in zip(free, offset))
                        terms.append((j, i, Fraction(ways, cap)))
                for q in inequalities:
                    weighted = [(j, q[i - 1] * probability) for j, i, probability in terms
                                if q[i - 1]]
                    if sum(capacity[j] * w for j, w in weighted) <= q[-1]:
                        continue
                    scale = lcm(*(w.denominator for _, w in weighted))
                    model.add(sum(int(w * scale) * counts[j] for j, w in weighted)
                              <= q[-1] * scale)
    for free, weights, bound in block_tests:
        weight_by_type = dict(zip(list(vectors(free))[1:], weights, strict=True))
        for base in vectors([g - d for g, d in zip(blocks, free)]):
            weighted = []
            for j, (u, cap) in enumerate(zip(types, capacity)):
                offset = tuple(t - b for t, b in zip(u, base))
                weight = weight_by_type.get(offset, 0)
                if weight:
                    ways = prod(comb(d, t) for d, t in zip(free, offset))
                    weighted.append((j, Fraction(weight * ways, cap)))
            scale = lcm(*(w.denominator for _, w in weighted))
            model.add(sum(int(w * scale) * counts[j] for j, w in weighted) <= bound * scale)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 4
    status = solver.solve(model)
    if status != cp_model.INFEASIBLE:
        raise RuntimeError(f"largest size {largest_size}: {solver.status_name(status)}")
    print(f"Largest selected set of size {largest_size}: no integer solution at total {target}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that certificate assertions are checked.")
    check_local_inequalities()
    for k in range(1, 9):
        exclude(k)
