# brute-force orbit counts for tiny cases, to validate check_counts.py (N, M, W from argv)
import sys, itertools
N, M, W = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
pts = [(b, x) for b in range(M) for x in range(N)]
def canon(w):  # shift orbit representative
    return min(frozenset_sorted(((b, (x + t) % N) for b, x in w)) for t in range(N))
def frozenset_sorted(it): return tuple(sorted(it))
words = set()
for k in range(1, W + 1):
    for c in itertools.combinations(pts, k):
        words.add(canon(c))
X = sorted(words)
idx = {w: i for i, w in enumerate(X)}
gens = []
for b0 in range(M):
    gens.append(lambda p, b0=b0: (p[0], (p[1] + 1) % N) if p[0] == b0 else p)
g = next(a for a in range(2, N) if len({pow(a, e, N) for e in range(N)}) == N - 1)
gens.append(lambda p: (p[0], p[1] * g % N))
if M > 1:
    gens.append(lambda p: ((1 if p[0] == 0 else 0 if p[0] == 1 else p[0]), p[1]))
    gens.append(lambda p: ((p[0] + 1) % M, p[1]))
perm = [[idx[canon([f(p) for p in w])] for w in X] for f in gens]
nb = [len({b for b, _ in w}) for w in X]
sup = [frozenset(b for b, _ in w) for w in X]
def count_orbits(nodes, step):
    seen = set(); n = 0
    for s in nodes:
        if s in seen: continue
        n += 1; st = [s]; seen.add(s)
        while st:
            v = st.pop()
            for u in step(v):
                if u not in seen: seen.add(u); st.append(u)
    return n
print("N,M,W", N, M, W, "|X|", len(X))
print("classes of X:", count_orbits(range(len(X)), lambda v: [p[v] for p in perm]))
pairs = [(i, j) for i in range(len(X)) for j in range(len(X)) if nb[j] >= nb[i]]
print("pairs:", len(pairs), "pair classes:", count_orbits(pairs, lambda v: [(p[v[0]], p[v[1]]) for p in perm]))
pairs1 = [(i, j) for (i, j) in pairs if len(sup[i] | sup[j]) >= M - 1]
print("pairs le1:", len(pairs1), "pair classes le1:", count_orbits(pairs1, lambda v: [(p[v[0]], p[v[1]]) for p in perm]))
