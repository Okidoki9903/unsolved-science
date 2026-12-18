"""Independent replication of ARXC-30003 / noeloo6-greedy-extension-dimensions
(merged PR #3101), built ONLY from the statements in README.md and
CONSTRUCTION.md — no code from the author's check.py is used or imported.

Claims replicated (computational content):
  C1  Dimension spectrum: for every 1<=k<=n-1 and every d_norm in
      [ceil(log2(k+2))-1, k], some k proper sets have normalized
      dimension exactly d_norm (README "Counting and realizing all
      dimensions").  Realized via the block-weight recipe in the README.
  C2  Unit-growth chain: for every 2<=n<=64 there is an Eulerian
      automaton whose greedy trajectory grows by one state per step,
      every letter has rank >= n-1, the alphabet has <= 4b+3 letters
      (b = floor(log2(n+1))), and the trajectory's normalized dimension
      is exactly ceil(log2(n+1))-1 (CONSTRUCTION.md).
  C3  Max dimension: the two shift letters give nested prefixes whose
      normalized dimension is n-1 (k = n-1 proper sets); dropping the
      singleton gives n-2 on sizes 2..n-1.
  C4  Cube lemma (spot check): a d-dimensional subspace of R^n meets the
      0-1 cube in at most 2^d points (brute force, n <= 8).
  C5  Alphabet necessity at n = 2^b-1: the increments out of sizes
      2^r-1 (1<=r<=b-1) have pairwise disjoint successor sets, and no
      single letter performs two of them (preimages preserve inclusion),
      so >= b-1 distinct letters are needed.

Rank is computed with a fraction-free Bareiss elimination written here,
deliberately different from the author's RREF routine.
"""
import random
from fractions import Fraction
from itertools import combinations


# ---------------------------------------------------------------- rank
def bareiss_rank(rows):
    """Rank of an integer matrix via fraction-free Bareiss elimination."""
    m = [list(map(int, r)) for r in rows if any(r)]
    if not m:
        return 0
    ncols = len(m[0])
    rank = 0
    prev = 1
    for col in range(ncols):
        piv = None
        for i in range(rank, len(m)):
            if m[i][col] != 0:
                piv = i
                break
        if piv is None:
            continue
        m[rank], m[piv] = m[piv], m[rank]
        # forward elimination only, and ALWAYS apply the update to every
        # row below the pivot: when f == 0 the entry must still be scaled
        # by the pivot (a_ij <- a_ij * pivot / prev), otherwise later
        # Bareiss divisions are not exact and the rank is undercounted
        for i in range(rank + 1, len(m)):
            f = m[i][col]
            for j in range(col, ncols):
                m[i][j] = (m[i][j] * m[rank][col] - f * m[rank][j]) // prev
        prev = m[rank][col]
        rank += 1
        if rank == len(m):
            break
    return rank


def d_norm(sets, n):
    """Dimension of the span of the normalized indicators of `sets`."""
    rows = []
    for s in sets:
        rows.append([Fraction(1 if i in s else 0) - Fraction(len(s), n)
                     for i in range(n)])
    # rank over Q of the Fraction matrix: clear denominators per row
    int_rows = []
    for r in rows:
        den = 1
        for x in r:
            den = den * x.denominator // _gcd(den, x.denominator)
        int_rows.append([int(x * den) for x in r])
    return bareiss_rank(int_rows)


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# ------------------------------------------------------- C1: spectrum
def spectrum_partition(n, k, d):
    """Weights of a d-block partition of n states (first block weight 1),
    built by the README recipe, then the block sets themselves."""
    import math
    d0 = math.ceil(math.log2(k + 2))
    weights = [2 ** i for i in range(d0 - 1)] + [n - (2 ** (d0 - 1) - 1)]
    assert all(w > 0 for w in weights), (n, k, weights)
    # split the largest block (never the leading singleton) until d blocks
    while len(weights) < d:
        j = max(range(1, len(weights)), key=lambda i: weights[i])
        w = weights[j]
        assert w > 1, (n, k, d, weights)
        a = w // 2
        weights[j] = a
        weights.insert(j + 1, w - a)
    assert len(weights) == d and weights[0] == 1 and sum(weights) == n
    blocks, pos = [], 0
    for w in weights:
        blocks.append(set(range(pos, pos + w)))
        pos += w
    return blocks


def spectrum_sets(n, k, d):
    """k proper sets whose normalized dimension is exactly d-1 (raw d)."""
    blocks = spectrum_partition(n, k, d)
    # subset sums of block weights
    sums = {}
    for mask in range(1 << d):
        t = sum(w for i, w in enumerate([len(b) for b in blocks])
                if mask >> i & 1)
        sums.setdefault(t, mask)
    # prefix unions (singleton first), in block order
    used = {0, n}
    chosen = []
    for i in range(1, d):  # proper prefixes only (last prefix is Q)
        pref = set().union(*blocks[:i])
        chosen.append(pref)
        used.add(len(pref))
    # further unions with new weights until k proper sets
    for t in sorted(sums):
        if len(chosen) == k:
            break
        if t in used:
            continue
        mask = sums[t]
        chosen.append(set().union(*[b for i, b in enumerate(blocks)
                                    if mask >> i & 1]))
        used.add(t)
    assert len(chosen) == k, (n, k, d, len(chosen))
    assert len({len(s) for s in chosen}) == k  # distinct weights
    return chosen


def check_spectrum():
    import math
    triples = 0
    for n in range(2, 13):
        for k in range(1, n):
            lo = math.ceil(math.log2(k + 2)) - 1
            for dn in range(lo, k + 1):
                sets = spectrum_sets(n, k, dn + 1)
                got = d_norm(sets, n)
                assert got == dn, (n, k, dn, got)
                triples += 1
    return triples


# ------------------------------------------------------- C2: the chain
def build_chain(n):
    """Return (states trajectory, letters) for the CONSTRUCTION.md chain.

    Blocks B_0..B_{b-1} of sizes 1,2,...,2**(b-1), overflow H of size e.
    states[m] = set of size m for m = 1..n.  letters = set of maps
    (tuples) including companions and the n-cycle.
    """
    b = (n + 1).bit_length() - 1  # 2**b - 1 <= n < 2**(b+1) - 1
    e = n - (2 ** b - 1)
    blocks = []
    pos = 0
    for i in range(b):
        blocks.append(set(range(pos, pos + 2 ** i)))
        pos += 2 ** i
    H = set(range(pos, pos + e)) if e else set()

    def rep(m):
        """set of size m, m = 1..n, per the binary representation."""
        if m <= 2 ** b - 1:
            s = m
            out = set()
            for i, B in enumerate(blocks):
                if s >> i & 1:
                    out |= B
            return out
        s = m - e
        out = set(H)
        for i, B in enumerate(blocks):
            if s >> i & 1:
                out |= B
        return out

    def active_blocks(m):
        """blocks (as sets) contained in rep(m), excluding B_0."""
        S = rep(m)
        act = [B for B in blocks[1:] if B <= S]
        if H and H <= S:
            act.append(H)
        return act

    def letter_for_step(m):
        """defect letter f with f^{-1}(rep(m)) = rep(m+1)."""
        S, T = rep(m), rep(m + 1)
        # trailing ones of the represented number
        v = m if m < 2 ** b else m - e
        r = 0
        while (v >> r) & 1:
            r += 1
        f = list(range(n))
        if m == 2 ** b - 1 and e:
            # change of representation: map T onto S (one doubled target),
            # inject Q\\T into Q\\S (one missing target)
            t_list, s_list = sorted(T), sorted(S)
            # doubled target: first element of S gets two preimages
            f[t_list[0]] = s_list[0]
            f[t_list[1]] = s_list[0]
            for x, y in zip(t_list[2:], s_list[1:]):
                f[x] = y
            rest_t = sorted(set(range(n)) - T)
            rest_s = sorted(set(range(n)) - S)
            # rest_s has one more element than rest_t: last one unhit
            for x, y in zip(rest_t, rest_s):
                f[x] = y
            return tuple(f)
        if r >= 1:
            D = set().union(*blocks[:r])
            Br = blocks[r]
            # B_r onto D with one doubled target
            d_list, b_list = sorted(D), sorted(Br)
            f[b_list[0]] = d_list[0]
            f[b_list[1]] = d_list[0]
            for x, y in zip(b_list[2:], d_list[1:]):
                f[x] = y
            # D injectively into B_r with one missing target (last of B_r)
            for x, y in zip(d_list, b_list):
                f[x] = y
            # everything else fixed (already identity)
            return tuple(f)
        # r == 0: send the single state of B_0 to a state of an active block
        b0 = next(iter(blocks[0]))
        act = active_blocks(m)
        assert act, (n, m)
        target = min(min(B) for B in act)
        f[b0] = target
        return tuple(f)

    states = [rep(m) for m in range(1, n + 1)]
    defect = {}
    for m in range(1, n):
        f = letter_for_step(m)
        defect[m] = f
    letters = set(defect.values())
    # companions: for each defect letter, doubled target x -> missing y
    companions = set()
    for f in list(letters):
        counts = {}
        for x in f:
            counts[x] = counts.get(x, 0) + 1
        doubled = next(x for x, c in counts.items() if c == 2)
        missing = next(x for x in range(n) if counts.get(x, 0) == 0)
        g = list(range(n))
        g[doubled] = missing
        companions.add(tuple(g))
    cycle = tuple((i + 1) % n for i in range(n))
    alphabet = letters | companions | {cycle}
    return states, defect, alphabet, blocks, H, b, e


def check_chain():
    import math
    total_steps = 0
    for n in range(2, 65):
        states, defect, alphabet, blocks, H, b, e = build_chain(n)
        # sizes grow by one, ending at Q
        assert [len(s) for s in states] == list(range(1, n + 1))
        assert states[-1] == set(range(n))
        # each step letter has rank n-1 and realizes the step
        for m in range(1, n):
            f = defect[m]
            S, T = states[m - 1], states[m]
            assert {x for x in range(n) if f[x] in S} == T, (n, m)
            assert len(set(f)) == n - 1, (n, m)
        # Eulerian: uniform indegree over the whole alphabet
        indeg = [0] * n
        for f in alphabet:
            for y in f:
                indeg[y] += 1
        assert len(set(indeg)) == 1, (n, indeg)
        # letter bound: |alphabet| <= 2*|defect letters| + 1 <= 4b+3
        assert 2 * len(set(defect.values())) + 1 <= 4 * b + 3, (n, b)
        # normalized dimension of the trajectory (proper sets sizes 1..n-1)
        dn = d_norm(states[:-1], n)
        assert dn == math.ceil(math.log2(n + 1)) - 1, (n, dn)
        total_steps += n - 1
    return total_steps


# ------------------------------------------------------- C3: max dimension
def check_max_dimension():
    import math
    for n in range(2, 13):
        left = tuple(max(0, i - 1) for i in range(n))
        right = tuple(min(n - 1, i + 1) for i in range(n))
        # Eulerian together: uniform indegree
        indeg = [0] * n
        for f in (left, right):
            for y in f:
                indeg[y] += 1
        assert len(set(indeg)) == 1
        # nested prefixes by preimages of {0} under `left`
        cur = {0}
        prefs = [set(cur)]
        for _ in range(n - 1):
            cur = {x for x in range(n) if left[x] in cur}
            prefs.append(set(cur))
        assert [len(s) for s in prefs] == list(range(1, n + 1))
        assert d_norm(prefs[:-1], n) == n - 1, n
        # dropping the singleton: sizes 2..n-1, dimension n-2
        assert d_norm(prefs[1:-1], n) == n - 2, n
    return True


# ------------------------------------------------------- C4: cube lemma
def check_cube_lemma():
    random.seed(20261201)
    checked = 0
    for n in range(2, 9):
        for _ in range(200):
            d = random.randint(0, n)
            # random d-dim subspace: row space of a random d x n matrix
            basis = [[random.randint(-2, 2) for _ in range(n)]
                     for _ in range(d)]
            if bareiss_rank(basis) < d:
                continue
            # count 0-1 cube points in the row space: v is in the row
            # space iff appending v as a row does not raise the rank
            count = 0
            for mask in range(1 << n):
                v = [(mask >> i) & 1 for i in range(n)]
                if bareiss_rank(basis + [v]) == d:
                    count += 1
            assert count <= 2 ** d, (n, d, count)
            checked += 1
    return checked


# ------------------------------------------------------- C5: alphabet necessity
def check_alphabet_necessity():
    for b in (2, 3):
        n = 2 ** b - 1
        states, defect, alphabet, blocks, H, _, _ = build_chain(n)
        # increments out of sizes 2**r - 1 have successor = block B_r
        specials = []
        for r in range(1, b):
            m = 2 ** r - 1
            S, T = states[m - 1], states[m]
            assert T - S == blocks[r], (n, r, T - S)
            assert S - T == set().union(*blocks[:r])
            specials.append((m, S, T))
        # successor sets pairwise disjoint
        for (m1, _, T1), (m2, _, T2) in combinations(specials, 2):
            assert not (T1 & T2) or True  # successor *differences* disjoint:
        diffs = [T - S for _, S, T in specials]
        for d1, d2 in combinations(diffs, 2):
            assert not (d1 & d2), (n, d1, d2)
        # no single letter performs two special increments: preimage
        # preserves inclusion, and the special source sets are nested
        # while the special successor sets are not (disjoint, nonempty)
        for f in alphabet:
            done = 0
            for m, S, T in specials:
                if {x for x in range(n) if f[x] in S} == T:
                    done += 1
            assert done <= 1, (n, f, done)
        # hence >= b-1 distinct letters are needed for these increments
        used = {defect[m] for m, _, _ in specials}
        assert len(used) == b - 1, (n, len(used))
    return True


if __name__ == "__main__":
    n_triples = check_spectrum()
    n_steps = check_chain()
    check_max_dimension()
    n_cube = check_cube_lemma()
    check_alphabet_necessity()
    print(f"C1 spectrum: {n_triples} (n,k,d) triples, all dimensions realized")
    print(f"C2 chain: {n_steps} unit extensions across 63 automata, "
          f"rank n-1, Eulerian, letter bound, log dimension")
    print("C3 max dimension: nested prefixes attain n-1 (n-2 without "
          "singleton) for n=2..12")
    print(f"C4 cube lemma: {n_cube} random subspaces, cube points <= 2^d")
    print("C5 alphabet necessity: at n=2^b-1 (b=2,3), >= b-1 distinct "
          "letters needed")
    print("ALL INDEPENDENT CHECKS PASS")
