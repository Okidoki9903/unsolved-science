#!/usr/bin/env python3
"""Independent checker for ordered non-nested matching Ramsey certificates.

Claim checked: every red/blue colouring of the edges of the ordered complete graph on
{0,...,m-1} contains a red non-nested matching with k edges or a blue non-nested matching
with l edges (so R*(k,l) <= m; with m = k + 2l - 1 this meets the Cockayne-Lorimer lower bound).

Certificate file: one line per clause, "R a,b c,d ..." or "B a,b ...", each a monochromatic
non-nested matching of the stated colour and size. The checker verifies every line is such a
matching, then asks an independent SAT solver (MiniSat 2.2 via PySAT, different from the
CaDiCaL solver used to generate the certificate) to confirm that the clauses
"not all edges of M have colour c" are jointly unsatisfiable. Unsatisfiability of a subset of the
full constraint set implies the claim. Edge variable true = red.

usage: verify.py CERT k l m [solver]   (solver: minisat22 default, or glucose4, lingeling, cadical153)
"""
import sys
from pysat.solvers import Solver

def main(path, k, l, m, solver='minisat22'):
    var = {}
    for i in range(m):
        for j in range(i + 1, m):
            var[(i, j)] = len(var) + 1
    cnf = []
    with open(path) as f:
        for ln, line in enumerate(f, 1):
            parts = line.split()
            c, edges = parts[0], [tuple(map(int, e.split(','))) for e in parts[1:]]
            size = k if c == 'R' else l
            assert c in ('R', 'B'), ln
            assert len(edges) == size, f"line {ln}: wrong size"
            verts = [v for e in edges for v in e]
            assert len(set(verts)) == 2 * size, f"line {ln}: not a matching"
            for (a, b) in edges:
                assert 0 <= a < b < m, f"line {ln}: bad edge"
            for (a, b) in edges:
                for (x, y) in edges:
                    assert not (a < x < y < b), f"line {ln}: nested pair"
            cnf.append([(-var[e] if c == 'R' else var[e]) for e in edges])
            if k == l:  # colour-swap image is an equally valid matching of the other colour
                cnf.append([(var[e] if c == 'R' else -var[e]) for e in edges])
    with Solver(name=solver, bootstrap_with=cnf) as s:
        sat = s.solve()
    print(f"{path}: {len(cnf)} clauses, all valid non-nested monochromatic matchings; "
          f"independent solver {solver} says {'SAT (claim NOT certified)' if sat else 'UNSAT'}")
    print("CERTIFIED: R*(%d,%d) <= %d" % (k, l, m) if not sat else "NOT CERTIFIED")
    return 0 if not sat else 1

if __name__ == '__main__':
    sys.exit(main(sys.argv[1], *map(int, sys.argv[2:5]), *sys.argv[5:6]))
