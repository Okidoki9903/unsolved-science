"""Monomial symmetries (coordinate permutations and sign flips) of FunSearch's 512 cap in F_3^8."""
import ast, itertools, sys
import numpy as np
sys.path.insert(0, 'src')
from capsym import monomial, closure, orbits, load_cap, is_cap, N
P = np.array([ast.literal_eval(l) for l in open(sys.argv[1]) if l.strip()])
S = set(map(tuple, P))
flips = [m for m in itertools.product([1, 2], repeat=8) if all(tuple((np.array(m) * r) % 3) in S for r in P)]
perms = [p for p in itertools.permutations(range(8)) if all(tuple(r) in S for r in P[:, p])]
print('sign flips preserving the cap:', len(flips))
print('coordinate permutations preserving the cap:', len(perms))
G = closure([monomial(range(8), s) for s in flips] + [monomial(p, [1] * 8) for p in perms])
cap = load_cap(sys.argv[1])
print('cap verified:', is_cap(cap), 'size', len(cap))
print('order of the group they generate:', len(G), '; orbits on F_3^8:', orbits(G)[1])
