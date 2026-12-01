"""Third independent formula: Billey-Jockusch-Stanley. Upsilon_w = number of compatible sequences
(a, i): a = a_1..a_l a reduced word of w (w = s_{a_1}...s_{a_l}), i_1 <= ... <= i_l, i_j <= a_j,
and i_j < i_{j+1} whenever a_j < a_{j+1}. Counted by memoised DP building w from the right."""
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
def ups(w):
    w = tuple(w)
    @lru_cache(None)
    def f(u, a_next, i_next):
        # u: remaining permutation to write as s_{a_1}..s_{a_j}; next letter (to the right) is a_next
        # with index i_next. Count ways to choose a_j (a right descent of u) and i_j.
        if all(u[k] == k+1 for k in range(len(u))): return 1
        tot = 0
        for a in range(1, len(u)):
            if u[a-1] > u[a]:                       # right descent: u = u' s_a with l(u') = l(u)-1
                v = list(u); v[a-1], v[a] = v[a], v[a-1]; v = tuple(v)
                hi = min(a, i_next - 1 if a < a_next else i_next)
                for i in range(1, hi+1):
                    tot += f(v, a, i)
        return tot
    INF = 10**9
    return f(w, INF, INF)
if __name__ == '__main__':
    for line in sys.stdin:
        print(ups([int(x) for x in line.split()]))
