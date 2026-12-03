"""CEGAR search for 2-colourings of the ordered K_m with no monochromatic non-nested n-matching.
Edges (i,j), 0<=i<j<m. var(i,j)=True means red, False means blue.
Non-nested matching = FIFO pairing: scanning left to right, each right endpoint closes the oldest open left endpoint."""
import sys, itertools, time, random
from pysat.solvers import Cadical195

def run(n, m, maxcl_per_color=50, seed=0, log=True, fix=True, nblue=None, save=None):
    nblue = n if nblue is None else nblue
    V = {}
    for i in range(m):
        for j in range(i+1, m):
            V[(i,j)] = len(V)+1
    s = Cadical195(with_proof=False)
    if fix and nblue == n:
        s.add_clause([V[(0, m-1)]])  # colour-swap symmetry: edge (0,m-1) red
    clauses = []
    nclauses = 0
    sf = open(save + '.partial', 'w') if save else None
    rng = random.Random(seed)
    it = 0
    t0 = time.time()
    while True:
        it += 1
        if not s.solve():
            if save:
                sf.close(); import os; os.replace(save + '.partial', save)
            if log: print(f"n={n} nblue={nblue} m={m}: UNSAT after {it} iters, {nclauses} clauses, {time.time()-t0:.1f}s", flush=True)
            return None, clauses
        model = s.get_model()
        pos = set(l for l in model if l > 0)
        col = {e: (v in pos) for e, v in V.items()}
        added = 0
        for c in (True, False):
            for M in find_matchings(n if c else nblue, m, col, c, maxcl_per_color, rng):
                cl = [(-V[e] if c else V[e]) for e in M]
                s.add_clause(cl); added += 1; nclauses += 1
                if sf: sf.write(('R ' if c else 'B ') + ' '.join(f'{a},{b}' for a, b in M) + '\n')
                else: clauses.append((c, M))
        if added == 0:
            if save:
                with open(save + '.colouring', 'w') as f:
                    for e, v in sorted(col.items()): f.write(f'{e[0]},{e[1]} {"R" if v else "B"}\n')
            if log: print(f"n={n} nblue={nblue} m={m}: FOUND colouring with no mono non-nested {n}-matching after {it} iters", flush=True)
            return col, clauses
        if log and it % 200 == 0:
            print(f"  it={it} clauses={nclauses} t={time.time()-t0:.0f}s", flush=True)

def find_matchings(n, m, col, c, limit, rng):
    """Find up to `limit` distinct non-nested c-coloured n-matchings (randomised DFS)."""
    out = []
    seen = set()
    # DFS over positions with queue of open left endpoints
    order_choices = [0, 1, 2]
    dead = set()
    def dfs(p, queue, edges, opens):
        """returns True if some completion exists from this state"""
        closes = len(edges)
        if closes == n:
            key = tuple(edges)
            if key not in seen:
                seen.add(key); out.append(list(edges))
            return True
        if p == m: return False
        if m - p < (n - opens) + (n - closes): return False
        key = (p, tuple(queue), closes)
        if key in dead: return False
        ch = order_choices[:]
        rng.shuffle(ch)
        found = False
        for a in ch:
            if a == 0:
                if queue and col[(queue[0], p)] == c:
                    edges.append((queue[0], p))
                    found |= dfs(p+1, queue[1:], edges, opens)
                    edges.pop()
            elif a == 1:
                if opens < n:
                    found |= dfs(p+1, queue+[p], edges, opens+1)
            else:
                found |= dfs(p+1, queue, edges, opens)
            if len(out) >= limit: return True
        if not found: dead.add(key)
        return found
    dfs(0, [], [], 0)
    return out

if __name__ == "__main__":
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('--blue', type=int); ap.add_argument('-m', type=int)
    ap.add_argument('--k', type=int, default=50); ap.add_argument('--save'); ap.add_argument('--seed', type=int, default=0)
    a = ap.parse_args()
    nb = a.blue if a.blue else a.n
    m = a.m if a.m else (min(a.n, nb) + 2*max(a.n, nb) - 1)
    run(a.n, m, maxcl_per_color=a.k, nblue=nb, save=a.save, seed=a.seed)
