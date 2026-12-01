"""Independent SAT cross-check for the fixed-base no-three-in-line problem."""
import argparse
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess


def aligned(a, b, c):
    x, y = a
    u, v = b
    i, j = c
    return (u-x)*(j-y) == (i-x)*(v-y)


def clauses_for(p, target):
    base = [(a, a*a % p) for a in range(p)]
    pairs = list(combinations(base, 2))
    pool = [q for q in product(range(p), repeat=2)
            if q not in base and not any(aligned(a, b, q) for a, b in pairs)]
    cells = list(enumerate(pool, 1))
    clauses = [(-i, -j) for (i, a), (j, b) in combinations(cells, 2)
               if any(aligned(a, b, q) for q in base)]
    clauses.extend((-i, -j, -k) for (i, a), (j, b), (k, c) in combinations(cells, 3)
                   if aligned(a, b, c))
    # s(i,j) means at least j cells among the first i must be included. Only
    # the forward implication is needed because s(n,target) is asserted below.
    count = len(cells)
    def s(i, j):
        return count + 1 + i*(target+1) + j
    for j in range(1, target+1):
        clauses.append((-s(0, j),))
    for i in range(count+1):
        clauses.append((s(i, 0),))
    for i in range(1, count+1):
        for j in range(1, target+1):
            clauses.append((-s(i, j), s(i-1, j), i))
            clauses.append((-s(i, j), s(i-1, j), s(i-1, j-1)))
    clauses.append((s(count, target),))
    return s(count, target), clauses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--solver", default="cadical", help="path to a CaDiCaL executable")
    solver = parser.parse_args().solver
    for width, maximum in [(23, 37), (29, 49), (31, 50)]:
        with TemporaryDirectory() as scratch:
            for total, expected in [(maximum, 10), (maximum + 1, 20)]:
                variables, clauses = clauses_for(width, total-width)
                path = Path(scratch)/'grid.cnf'
                with path.open('w') as stream:
                    print('p cnf', variables, len(clauses), file=stream)
                    for clause in clauses:
                        print(*clause, 0, file=stream)
                run = subprocess.run([solver, '-q', str(path)], capture_output=True, text=True)
                verdict = next((line for line in run.stdout.splitlines() if line.startswith('s ')),run.stderr[:100])
                print(width, total, verdict, flush=True)
                if run.returncode != expected:
                    raise SystemExit(f'Unexpected solver result {run.returncode}')


if __name__ == '__main__':
    main()
