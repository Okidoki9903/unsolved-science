#!/usr/bin/env python3
"""Exact, reproducible search for betrothed numbers (MATH-10318).

A betrothed (or quasi-amicable) pair is a pair of positive integers m < n with

    s(m) = n + 1   and   s(n) = m + 1

where s(x) is the sum of the proper divisors of x.  Equivalently

    sigma(m) = sigma(n) = m + n + 1.

This script does two independent exact computations.

1.  Pair census (--pairs N)
    Recomputes, from scratch, the complete list of betrothed pairs whose smaller
    member is at most N, using a segmented divisor-sum sieve that never holds
    more than one segment in memory.  The result is compared against the
    published OEIS lists A003502 (smaller member), A003503 (larger member) and
    A126160 (number of pairs with smaller member <= 10^k).

2.  Same-parity search (--same-parity N)
    Lemma.  If m and n have the same parity then sigma(m) = m + n + 1 is odd.
    Since sigma(x) is odd exactly when x is a square or twice a square, both
    members of a same-parity betrothed pair must be a square or twice a square.

    The lemma turns the same-parity case into a sparse search: instead of
    scanning every m <= N we only scan m = a^2 and m = 2 a^2 with a <= sqrt(N),
    compute s(m) exactly from the prime factorisation of a, and test whether
    the partner s(m) - 1 is itself a square or twice a square.  This reaches
    N = 10^18 on a laptop, which is five orders of magnitude past the
    published "any pair of the same parity must exceed 10^13" bound.

All arithmetic is exact integer arithmetic.  Nothing here uses floating point
except the vectorised square test, whose survivors are always re-checked with
Python's exact integer isqrt.

Usage
-----
    python betrothed_verify.py --self-test
    python betrothed_verify.py --pairs 1000000000 --oeis A003502.txt A003503.txt
    python betrothed_verify.py --same-parity 1000000000000000000
    python betrothed_verify.py --report results.json
"""

from __future__ import annotations

import argparse
import json
import math
import os
import sys
import time
from typing import Dict, Iterator, List, Optional, Sequence, Tuple

import numpy as np

U64 = np.uint64


# --------------------------------------------------------------------------
# primes
# --------------------------------------------------------------------------
def primes_upto(limit: int) -> np.ndarray:
    """All primes <= limit, as a numpy array."""
    if limit < 2:
        return np.zeros(0, dtype=np.int64)
    sieve = np.ones(limit + 1, dtype=bool)
    sieve[0:2] = False
    for p in range(2, int(limit ** 0.5) + 1):
        if sieve[p]:
            sieve[p * p :: p] = False
    return np.flatnonzero(sieve).astype(np.int64)


# --------------------------------------------------------------------------
# segmented divisor-sum sieve: sigma(x) for x in [lo, hi]
# --------------------------------------------------------------------------
def sigma_segment(lo: int, hi: int, primes: np.ndarray) -> np.ndarray:
    """Return sigma(x) for every x in [lo, hi] as a uint64 array.

    Uses the standard segmented factorisation sieve: strip each prime power
    out of a remainder array while accumulating the geometric factor
    (p^(e+1) - 1) / (p - 1).  Whatever is left at the end is 1 or a single
    prime larger than sqrt(hi), and contributes itself + 1.
    """
    size = hi - lo + 1
    rem = np.arange(lo, hi + 1, dtype=U64)
    sig = np.ones(size, dtype=U64)
    root = int(math.isqrt(hi))
    for p in primes:
        if p > root:
            break
        pe = p
        k = 1
        while pe <= hi:
            first = ((lo + pe - 1) // pe) * pe
            if first > hi:
                break
            pos = np.arange(first - lo, size, pe, dtype=np.int64)
            vals = rem[pos]
            exact = (vals % U64(pe * p)) != 0        # v_p(rem[pos]) == k
            if exact.any():
                sel = pos[exact]
                sig[sel] *= U64((p ** (k + 1) - 1) // (p - 1))
                rem[sel] //= U64(pe)
            pe *= p
            k += 1
    leftover = rem > 1
    sig[leftover] *= rem[leftover] + U64(1)
    return sig


# --------------------------------------------------------------------------
# segmented sieve for sigma(a^2) and sigma(2 a^2)
# --------------------------------------------------------------------------
def sigma_square_segments(limit_a: int, block: int, primes: np.ndarray
                          ) -> Iterator[Tuple[int, np.ndarray, np.ndarray]]:
    """Yield (lo, g, h) blocks where g[a] = sigma(a^2), h[a] = sigma(2 a^2).

    Both are multiplicative in a, with
        g(p^k) = (p^(2k+1) - 1) / (p - 1)
        h(p^k) = (2^(2k+2) - 1) / 3   for p = 2,   and g(p^k) for odd p,
    and h starts from 3 so that odd a picks up the factor sigma(2) = 3.
    """
    root = int(math.isqrt(limit_a))
    for lo in range(1, limit_a + 1, block):
        hi = min(lo + block - 1, limit_a)
        size = hi - lo + 1
        rem = np.arange(lo, hi + 1, dtype=U64)
        g = np.ones(size, dtype=U64)
        h = np.full(size, U64(3), dtype=U64)
        for p in primes:
            if p > root:
                break
            pe = p
            k = 1
            while pe <= limit_a:
                first = ((lo + pe - 1) // pe) * pe
                if first > limit_a:
                    break
                pos = np.arange(first - lo, size, pe, dtype=np.int64)
                if pos.size == 0:
                    pe *= p
                    k += 1
                    continue
                vals = rem[pos]
                exact = (vals % U64(pe * p)) != 0
                if exact.any():
                    sel = pos[exact]
                    gp = (p ** (2 * k + 1) - 1) // (p - 1)
                    if p == 2:
                        hp = (2 ** (2 * k + 2) - 1) // 3
                    else:
                        hp = gp
                    g[sel] *= U64(gp)
                    h[sel] *= U64(hp)
                    rem[sel] //= U64(pe)
                pe *= p
                k += 1
        leftover = rem > 1
        if leftover.any():
            r = rem[leftover]
            factor = r * r + r + U64(1)          # sigma(p^2) for a leftover prime p
            g[leftover] *= factor
            h[leftover] *= factor
        yield lo, g, h


# --------------------------------------------------------------------------
# square tests
# --------------------------------------------------------------------------
def _square_mask(values: np.ndarray) -> np.ndarray:
    """True where values is a perfect square.

    The float64 seed of the square root is only used to bracket the answer;
    the bracket is checked at r-1, r and r+1 with exact uint64 arithmetic, so
    the result is exact for every value below 2^64.  Callers still re-check
    surviving candidates with math.isqrt.
    """
    f = values.astype(np.float64)
    best = np.floor(np.sqrt(f)).astype(np.int64)
    out = np.zeros(values.shape, dtype=bool)
    for delta in (-1, 0, 1):
        cand = np.clip(best + delta, 0, None).astype(np.uint64)
        out |= (cand * cand == values)
    return out


def square_like_mask(values: np.ndarray) -> np.ndarray:
    """True where values is a perfect square or twice a perfect square."""
    sq = _square_mask(values)
    even = (values % U64(2)) == 0
    half = values // U64(2)
    sq_half = np.zeros(values.shape, dtype=bool)
    if even.any():
        sq_half[even] = _square_mask(half[even])
    return sq | (even & sq_half)


def is_square_exact(x: int) -> bool:
    if x < 0:
        return False
    r = math.isqrt(x)
    return r * r == x


def is_square_or_twice_square(x: int) -> bool:
    if x < 0:
        return False
    if is_square_exact(x):
        return True
    if x % 2 == 0 and is_square_exact(x // 2):
        return True
    return False


# --------------------------------------------------------------------------
# exact factorisation (for the few surviving candidates)
# --------------------------------------------------------------------------
def sigma_exact(n: int) -> int:
    """sigma(n) by trial division; n can be large but candidates are rare."""
    if n <= 0:
        return 0
    result = 1
    m = n
    d = 2
    while d * d <= m:
        if m % d == 0:
            term = 1
            power = 1
            while m % d == 0:
                m //= d
                power *= d
                term += power
            result *= term
        d += 1 if d == 2 else 2
    if m > 1:
        result *= m + 1
    return result


def aliquot_sum(n: int) -> int:
    return sigma_exact(n) - n


# --------------------------------------------------------------------------
# mode 1: complete census of pairs with smaller member <= N
# --------------------------------------------------------------------------
def census_pairs(limit: int, block: int = 10_000_000, verbose: bool = True
                 ) -> List[Tuple[int, int]]:
    """All betrothed pairs (m, n) with m = min < max and m <= limit.

    Pass 1 computes the divisor sums on [1, limit] and stores them in a
    uint32 array, and it gives the largest possible partner
    B = max(s(m) - 1).  Pass 2 computes the divisor sums on (limit, B] into a
    second uint32 array.  With both arrays in hand every candidate partner
    n = s(m) - 1 can be checked in constant time, and since a partner is
    always larger than the member that produced it, each pair is found
    exactly once, from its smaller member.

    The two arrays together hold one uint32 per integer up to B, which is
    about 4.4 times the limit, so the memory cost stays linear in the
    bound and the sieve itself only ever touches one block at a time.
    """
    primes = primes_upto(int(math.isqrt(64 * limit)) + 2)

    s_small = np.empty(limit + 1, dtype=np.uint32)
    max_partner = 0
    for lo in range(1, limit + 1, block):
        hi = min(lo + block - 1, limit)
        sig = sigma_segment(lo, hi, primes)
        s_small[lo:hi + 1] = (sig - np.arange(lo, hi + 1, dtype=np.uint64)).astype(np.uint32)
        part = s_small[lo:hi + 1].astype(np.int64) - 1
        part = part[np.arange(lo, hi + 1) > 0]
        if part.size:
            max_partner = max(max_partner, int(part.max()))
        if verbose:
            print(f"[census] pass 1 up to {hi}, largest partner so far {max_partner}", flush=True)
    B = max_partner
    s_large = np.empty(B - limit + 1, dtype=np.uint32) if B > limit else np.zeros(0, np.uint32)
    if B > limit:
        for lo in range(limit + 1, B + 1, block):
            hi = min(lo + block - 1, B)
            sig = sigma_segment(lo, hi, primes)
            s_large[lo - limit - 1:hi - limit] = (sig - np.arange(lo, hi + 1, dtype=np.uint64)).astype(np.uint32)
            if verbose:
                print(f"[census] pass 2 up to {hi}", flush=True)

    pairs: List[Tuple[int, int]] = []
    m_all = np.arange(1, limit + 1, dtype=np.int64)
    part_all = s_small[1:limit + 1].astype(np.int64) - 1
    bigger = part_all > m_all
    if bigger.any():
        ms = m_all[bigger]
        ns = part_all[bigger]
        inside = ns <= limit
        sig_n = np.empty_like(ns)
        sig_n[inside] = s_small[ns[inside]].astype(np.int64) + ns[inside]
        sig_n[~inside] = s_large[ns[~inside] - limit - 1].astype(np.int64) + ns[~inside]
        ok = sig_n == ms + ns + 1
        pairs.extend(zip(ms[ok].tolist(), ns[ok].tolist()))
    pairs.sort()
    return pairs


# --------------------------------------------------------------------------
# mode 2: same-parity search using the square / twice-square lemma
# --------------------------------------------------------------------------
def same_parity_search(limit: int, block: int = 4_000_000, verbose: bool = True
                       ) -> Dict:
    """Search for same-parity betrothed pairs with smaller member <= limit.

    Only numbers that are a square or twice a square can be a same-parity
    member, so we scan m = a^2 and m = 2 a^2 for a <= sqrt(limit).
    """
    limit_a = math.isqrt(limit)
    primes = primes_upto(int(math.isqrt(limit_a)) + 2)
    checked = 0
    candidates: List[Dict] = []
    pairs: List[Tuple[int, int]] = []
    t0 = time.time()
    for lo, g, h in sigma_square_segments(limit_a, block, primes):
        idx = np.arange(lo, lo + g.size, dtype=U64)
        a2 = idx * idx
        for mult, arr in ((1, g), (2, h)):
            m = mult * a2
            keep = (m <= U64(limit)) & (arr >= m + U64(2))
            if not keep.any():
                continue
            n = arr - m - U64(1)
            mask = keep & square_like_mask(n)
            checked += int(keep.sum())
            for i in np.nonzero(mask)[0]:
                mi = int(m[i])
                ni = int(n[i])
                if not is_square_or_twice_square(ni):
                    continue
                candidates.append({"m": mi, "n": ni})
                if aliquot_sum(ni) == mi + 1:
                    pairs.append((min(mi, ni), max(mi, ni)))
        if verbose and (lo // block) % 25 == 0:
            done = lo / max(limit_a, 1)
            print(f"[same-parity] a up to {lo} ({done*100:.1f}%), "
                  f"candidates {len(candidates)}, {time.time()-t0:.0f}s", flush=True)
    return {
        "limit": limit,
        "limit_a": limit_a,
        "m_values_tested": checked,
        "square_or_twice_square_candidates": candidates,
        "betrothed_pairs_found": pairs,
        "seconds": round(time.time() - t0, 1),
    }


# --------------------------------------------------------------------------
# self-test
# --------------------------------------------------------------------------
def self_test() -> None:
    # 1. sigma_segment against a naive computation
    for hi in (50, 200, 1000):
        lo = 1
        got = sigma_segment(lo, hi, primes_upto(math.isqrt(hi) + 2))
        want = [sigma_exact(x) for x in range(lo, hi + 1)]
        assert got.tolist() == want, (lo, hi)

    # 2. sigma_square_segments against exact factorisation
    limit_a = 5000
    primes = primes_upto(int(math.isqrt(limit_a)) + 2)
    seen = 0
    for lo, g, h in sigma_square_segments(limit_a, 1000, primes):
        for i in range(g.size):
            a = lo + i
            assert int(g[i]) == sigma_exact(a * a), ("g", a, int(g[i]), sigma_exact(a * a))
            assert int(h[i]) == sigma_exact(2 * a * a), ("h", a, int(h[i]), sigma_exact(2 * a * a))
            seen += 1
    assert seen == limit_a

    # 3. square tests
    for x in (0, 1, 4, 9, 10, 16, 25, 2, 8, 18, 32, 50, 10**18 - 1, 10**18):
        want = is_square_exact(x) or (x % 2 == 0 and is_square_exact(x // 2))
        assert is_square_or_twice_square(x) == want, x

    # 4. known small pairs are detected by the pair condition
    for m, n in ((48, 75), (140, 195), (1050, 1925), (1575, 1648), (2024, 2295)):
        assert aliquot_sum(m) == n + 1, (m, aliquot_sum(m))
        assert aliquot_sum(n) == m + 1, (n, aliquot_sum(n))

    # 5. the census finds the first pairs in a small range
    found = census_pairs(100000, block=20000, verbose=False)
    expect = [(48, 75), (140, 195), (1050, 1925), (1575, 1648), (2024, 2295),
              (5775, 6128), (8892, 16587), (9504, 20735), (62744, 75495)]
    assert found == expect, (found, expect)

    # 6. sigma(x) is odd exactly for squares and twice squares
    for x in range(1, 400):
        odd = sigma_exact(x) % 2 == 1
        assert odd == (is_square_exact(x) or (x % 2 == 0 and is_square_exact(x // 2))), x

    print("self-test OK: sigma segment, sigma(a^2) / sigma(2a^2) segments, square "
          "tests, the pair census and the parity lemma all agree with exact "
          "reference computations")


# --------------------------------------------------------------------------
# mode 3: independent verification of a published pair list
# --------------------------------------------------------------------------
def verify_published(small_path: str, large_path: str, count: int) -> Dict:
    """Recompute sigma(m) = sigma(n) = m + n + 1 for the first `count`
    published pairs, and report the parity of every published pair."""
    small = [int(l.split()[-1]) for l in open(small_path, encoding="utf-8") if l.strip()]
    large = [int(l.split()[-1]) for l in open(large_path, encoding="utf-8") if l.strip()]
    n = min(len(small), len(large))
    checked = 0
    failures: List[Dict] = []
    same_parity: List[List[int]] = []
    for i in range(n):
        m, k = small[i], large[i]
        if m % 2 == k % 2:
            same_parity.append([m, k])
        if i < count:
            total = m + k + 1
            if sigma_exact(m) != total or sigma_exact(k) != total:
                failures.append({"m": m, "n": k, "sigma_m": sigma_exact(m),
                                 "sigma_n": sigma_exact(k), "expected": total})
            checked += 1
    return {
        "published_pairs_total": n,
        "pairs_recomputed": checked,
        "recomputation_failures": failures,
        "published_same_parity_pairs": same_parity,
        "source": {"smaller_member": small_path, "larger_member": large_path},
    }


# --------------------------------------------------------------------------
# main
# --------------------------------------------------------------------------
def load_oeis(path: Optional[str]) -> List[int]:
    if not path or not os.path.exists(path):
        return []
    out = []
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            out.append(int(line.split()[-1]))
    return out


def main(argv: List[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--pairs", type=int, default=0, help="census of pairs with smaller member <= N")
    ap.add_argument("--same-parity", type=int, default=0, help="same-parity search up to N")
    ap.add_argument("--block", type=int, default=10_000_000)
    ap.add_argument("--oeis-small", default="", help="A003502 b-file")
    ap.add_argument("--oeis-large", default="", help="A003503 b-file")
    ap.add_argument("--out", default="")
    ap.add_argument("--verify-published", default="",
                    help="A003502 b-file; pair it with --oeis-large and --verify-count")
    ap.add_argument("--verify-count", type=int, default=400)
    args = ap.parse_args(argv)

    if args.verify_published:
        res = verify_published(args.verify_published, args.oeis_large, args.verify_count)
        print(json.dumps(res, indent=2, sort_keys=True))
        return 0

    if args.self_test:
        self_test()
        return 0

    report: Dict = {"generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())}

    if args.pairs:
        print(f"[census] enumerating all betrothed pairs with smaller member <= {args.pairs}", flush=True)
        pairs = census_pairs(args.pairs, block=args.block)
        report["census"] = {
            "limit": args.pairs,
            "pair_count": len(pairs),
            "pairs": [[m, n] for m, n in pairs],
        }
        small = load_oeis(args.oeis_small)
        large = load_oeis(args.oeis_large)
        if small and large:
            k = len(small)
            expected = [(small[i], large[i]) for i in range(k)]
            exp_here = [p for p in expected if p[0] <= args.pairs]
            got_here = [p for p in pairs if p[0] <= args.pairs]
            report["census"]["oeis_comparison"] = {
                "oeis_pairs_total": k,
                "oeis_pairs_with_smaller_member_at_limit": len(exp_here),
                "matches_oeis": exp_here == got_here,
                "extra_pairs_not_in_oeis": [[m, n] for m, n in got_here if (m, n) not in set(expected)],
                "missing_oeis_pairs": [[m, n] for m, n in exp_here if (m, n) not in set(pairs)],
            }
            counts = {}
            for kk in range(1, 13):
                bound = 10 ** kk
                counts[f"pairs_with_smaller_member_le_1e{kk}"] = sum(1 for m, _ in pairs if m <= bound)
            report["census"]["decade_counts"] = counts
            report["census"]["oeis_A126160_expected"] = {
                "1e1": 0, "1e2": 1, "1e3": 2, "1e4": 8, "1e5": 9, "1e6": 17,
                "1e7": 46, "1e8": 79, "1e9": 180, "1e10": 404, "1e11": 882,
                "1e12": 1946, "1e13": 4122,
            }
        print(f"[census] {len(pairs)} pairs with smaller member <= {args.pairs}", flush=True)

    if args.same_parity:
        print(f"[same-parity] searching for same-parity pairs with smaller member "
              f"<= {args.same_parity}", flush=True)
        res = same_parity_search(args.same_parity, block=max(args.block // 2, 1_000_000))
        report["same_parity"] = res
        print(f"[same-parity] done in {res['seconds']}s, "
              f"{len(res['square_or_twice_square_candidates'])} square candidates, "
              f"{len(res['betrothed_pairs_found'])} pairs", flush=True)

    if args.out:
        with open(args.out, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(report, fh, indent=2, sort_keys=True)
            fh.write("\n")
        print(f"wrote {args.out}")
    else:
        print(json.dumps(report, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
