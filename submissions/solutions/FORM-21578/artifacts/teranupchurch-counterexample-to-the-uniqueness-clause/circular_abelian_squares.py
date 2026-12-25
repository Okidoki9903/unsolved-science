"""Exhaustive check of Simpson's Conjecture (arXiv:1802.04481, conjecture on distinct abelian squares
in circular binary words). Standard library only.

Circular word x of length n (bit i = letter i, 1 = 'a'). A factor of the circular word of length L <= n
starting at i is x[i], x[i+1], ..., x[i+L-1] (indices mod n). It is an abelian square if L = 2j and both
halves contain the same number of a's. Distinct abelian squares are counted as distinct words.

For each n, enumerates all binary necklaces (FKM algorithm), computes the number of distinct abelian
squares, and reports the minimum and every necklace attaining it.
"""
import sys

def necklaces(n):
    # FKM algorithm: all binary necklaces of length n (lexicographically least rotation), as lists.
    a = [0] * (n + 1)
    def gen(t, p):
        if t > n:
            if n % p == 0:
                yield a[1:]
        else:
            a[t] = a[t - p]
            yield from gen(t + 1, p)
            if a[t - p] == 0:
                a[t] = 1
                yield from gen(t + 1, t)
    yield from gen(1, 1)

def distinct_abelian_squares(bits):
    n = len(bits)
    x = 0
    for i, b in enumerate(bits):
        x |= b << i
    full = (1 << n) - 1
    rots = [((x >> i) | (x << (n - i))) & full for i in range(n)]  # rots[i] bit k = letter i+k
    seen = set()
    for j in range(1, n // 2 + 1):
        hm = (1 << j) - 1
        L = 2 * j
        lm = (1 << L) - 1
        for r in rots:
            if (r & hm).bit_count() == ((r >> j) & hm).bit_count():
                seen.add((L, r & lm))
    return len(seen)

def word(bits):
    return ''.join('a' if b else 'b' for b in bits)

def is_block_word(bits):
    # conjugate of a^k b^(n-k) or its complement: exactly one run of each letter circularly
    n = len(bits)
    changes = sum(bits[i] != bits[(i + 1) % n] for i in range(n))
    return changes == 2

def conj_value(n):
    return (n - 1) // 2 if n % 2 else (n - 2) // 2

if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    for n in range(lo, hi + 1):
        best, arg, count = None, [], 0
        for nk in necklaces(n):
            count += 1
            c = distinct_abelian_squares(nk)
            if best is None or c < best:
                best, arg = c, [list(nk)]
            elif c == best:
                arg.append(list(nk))
        # classify extremal necklaces
        cls = []
        for b in arg:
            ones = sum(b)
            if ones in (0, n):
                cls.append('const')
            elif is_block_word(b):
                cls.append('a^%db^%d' % (ones, n - ones))
            elif all(b[i] != b[(i + 1) % n] for i in range(n)):
                cls.append('(ab)^%d' % (n // 2))
            else:
                cls.append('OTHER:' + word(b))
        print('n=%d necklaces=%d min=%d conjectured=%d %s extremal=%s' % (
            n, count, best, conj_value(n), 'OK' if best == conj_value(n) else 'MISMATCH', sorted(cls)), flush=True)
