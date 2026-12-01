"""Exclude 81 sets on eight points. Run with Python 3.12, C++20 and OR-Tools 9.14.6206."""
import json
from itertools import combinations
from pathlib import Path
from subprocess import PIPE, run
from tempfile import TemporaryDirectory

from ortools.sat.python import cp_model
from check_81 import check_local_inequalities, exclude, vectors

HERE = Path(__file__).resolve().parent


def compile_checker(tmp, name):
    binary = Path(tmp) / name
    run(["c++", "-O2", "-std=c++20", HERE / (name + ".cpp"), "-o", binary], check=True)
    return binary


def check_weight_tables(binary):
    families = {}
    for n, count in ((4, 266), (5, 33363)):
        output = run([binary, str(n)], check=True, stdout=PIPE, text=True).stdout
        masks = list(map(int, output.splitlines()))
        assert len(set(masks)) == len(masks) == count
        families[n] = [tuple(mask >> shift & 255 for shift in (0, 8, 16, 24))
                       for mask in masks]

    cuts = json.loads((HERE / "five_block_weights.json").read_text())
    for free, weights, bound in cuts:
        n = sum(free)
        assert n in (4, 5) and len(free) == 3
        assert all(0 <= d <= g for d, g in zip(free, (1, 4, 3)))
        assert all(isinstance(w, int) and w >= 0 for w in weights)
        by_type = dict(zip(list(vectors(free))[1:], weights, strict=True))
        blocks = [((1 << d) - 1) << sum(free[:j]) for j, d in enumerate(free)]
        per_set = [0] * 32
        for t in range(1, 1 << n):
            per_set[t] = by_type[tuple((t & block).bit_count() for block in blocks)]
        # Four small lookup tables evaluate each weighted sum using exact integers.
        tables = []
        for start in (0, 8, 16, 24):
            table = [0] * 256
            for mask in range(1, 256):
                point = (mask & -mask).bit_length() - 1
                table[mask] = table[mask & (mask - 1)] + per_set[start + point]
            tables.append(table)
        a, b, c, d = tables
        assert max(a[i] + b[j] + c[k] + d[l] for i, j, k, l in families[n]) == bound
    print(f"Verified {len(cuts)} block-weighted inequalities on maximal small families.", flush=True)
    return cuts


def check_fixed_graph(graph, singles, bounds):
    lower = {1 << i for i in range(8) if singles & (1 << i)}
    lower.update((1 << i) | (1 << j) for j in range(1, 8) for i in range(j)
                 if graph & (1 << (j * (j - 1) // 2 + i)))

    def covered(t):
        result = 0
        for member in lower:
            if member & t == member:
                result |= member
        return result

    model = cp_model.CpModel()
    take = {t: model.new_bool_var(str(t)) for t in range(256)
            if t.bit_count() in (3, 4) and covered(t) != t}
    for q in take:
        if q.bit_count() != 4:
            continue
        compatible = []
        for point in range(8):
            t = q ^ (1 << point)
            if not q & (1 << point) or t not in take:
                continue
            if covered(q) & (1 << point):
                model.add(take[t] + take[q] <= 1)
            else:
                compatible.append(t)
        # With q selected, at most one contained triple can be selected.
        for size in range(2, len(compatible) + 1):
            for group in combinations(compatible, size):
                model.add(sum(take[t] for t in group) + (size - 1) * take[q] <= size)
    faces = [face for n in (5, 6) for face in range(256) if face.bit_count() == n]
    for face, limit in zip(faces, bounds, strict=True):
        triple_weight = 2 if face.bit_count() == 5 else 3
        model.add(sum((triple_weight if t.bit_count() == 3 else 5) * var
                      for t, var in take.items() if t & face == t) <= limit)
    model.add(sum(take.values()) + len(lower) == 81)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 4
    status = solver.solve(model)
    if status != cp_model.INFEASIBLE:
        raise RuntimeError(f"Graph {graph}, singletons {singles}: {solver.status_name(status)}")
    print(f"Graph {graph}, singletons {singles}: infeasible.", flush=True)


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable certificate assertions.")
    check_local_inequalities()
    with TemporaryDirectory() as tmp:
        cuts = check_weight_tables(compile_checker(tmp, "maximal_small"))
        for k in (1, 2, 3, 5, 6, 7, 8):
            exclude(k, target=81, block_tests=cuts if k == 5 else ())
        binary = compile_checker(tmp, "check_four")
        output = run([binary], check=True, stdout=PIPE, text=True).stdout
        rows = [list(map(int, line.split())) for line in output.splitlines()]
        assert len({tuple(row[:2]) for row in rows}) == len(rows) == 6
        for graph, singles, *bounds in rows:
            check_fixed_graph(graph, singles, bounds)
    print("All eight largest-member sizes excluded at 81.")


if __name__ == "__main__":
    main()
