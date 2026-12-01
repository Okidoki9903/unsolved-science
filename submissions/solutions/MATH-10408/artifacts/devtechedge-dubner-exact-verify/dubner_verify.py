"""
Exact computational audit of Dubner's conjecture (MATH-10408):

  "every even number greater than 4208 is the sum of two primes
   which both have a twin."

Definitions used here:
  * a prime p "has a twin" iff p-2 or p+2 is also prime
    (i.e. p is a member of a twin-prime pair {p, p+2}).
  * "sum of two primes which both have a twin" = p + q with p, q
    both in the twin-prime set (p == q allowed; each unordered pair
    counted twice except p == q, which does not affect existence).

Method:
  1. Prime sieve up to N (exact, numpy).
  2. Twin-prime mask T.
  3. Convolution C = T * T via FFT (counts of ordered pairs).
     Counts are small integers; rounding recovers them exactly.
     We still cross-check counts against a direct O(N*|T|) exact
     enumeration on a small range to confirm zero-error recovery.
  4. For every even n with 4208 < n <= N assert C[n] > 0.
  5. Report the exception list (even n with C[n] == 0) up to N.

Usage: python dubner_verify.py [N] [--keep]
Writes dubner_results.json next to the script.
"""
import json
import sys
import time

import numpy as np

TWIN_EXCLUSION = 4208  # statement: "greater than 4208"


def sieve(n):
    """Boolean array is_prime[0..n]."""
    if n < 2:
        return np.zeros(n + 1, dtype=bool)
    is_prime = np.ones(n + 1, dtype=bool)
    is_prime[0] = is_prime[1] = False
    is_prime[4::2] = False
    is_prime[2] = True
    m = int(n ** 0.5) + 1
    for p in range(3, m + 1, 2):
        if is_prime[p]:
            start = p * p
            is_prime[start::p] = False
    return is_prime


def convolution_counts(a):
    """a: bool ndarray length L+1. Returns counts of ordered pairs a[i]*a[j] with i+j <= L."""
    L = len(a) - 1
    fft_len = 1
    while fft_len < 2 * L + 1:
        fft_len <<= 1
    A = a.astype(np.float64)
    C = np.fft.rfft(A, fft_len)
    conv = np.fft.irfft(C * C, fft_len)
    conv = np.rint(conv[: L + 1]).astype(np.int64)
    return conv


def direct_counts(a, L):
    """Exact reference (ordered pairs): for each i with a[i], for each j with a[j]
    and i+j <= L, increment counts[i+j] by 1. This exactly matches the FFT
    convolution C[s] = sum_i a[i]*a[s-i] (ordered pairs, diagonal included once).
    """
    idx = np.nonzero(a)[0]
    idx = idx[idx <= L]
    counts = np.zeros(L + 1, dtype=np.int64)
    for i in idx:
        j = idx[idx <= L - i]
        if len(j):
            sums = i + j
            counts += np.bincount(sums, minlength=L + 1).astype(np.int64)
    return counts


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 100_000_000
    keep = "--keep" in sys.argv
    t0 = time.time()
    print(f"N = {N}", flush=True)

    is_prime = sieve(N)
    t1 = time.time()
    print(f"sieve done in {t1-t0:.1f}s", flush=True)

    # twin mask: p in [3, N], is_prime[p] and (is_prime[p-2] or is_prime[p+2])
    twin = np.zeros(N + 1, dtype=bool)
    # p = arange(3, N+1), length N-2
    # left: is_prime[p-2] -> indices 1..N-2 (length N-2)
    # right: is_prime[p+2] -> indices 5..N+2; valid only up to N (p <= N-2),
    #         so first N-4 entries get is_prime[5:N+1], last two are False
    left = is_prime[1:N - 1]                      # length N-2
    right = np.zeros(N - 2, dtype=bool)
    right[:-2] = is_prime[5:N + 1]                # length N-4
    twin[3:] = is_prime[3:] & (left | right)
    dark = np.count_nonzero(twin)
    t2 = time.time()
    print(f"twin primes <= {N}: {dark} ({t2-t1:.1f}s)", flush=True)

    conv = convolution_counts(twin)
    t3 = time.time()
    print(f"convolution done in {t3-t2:.1f}s", flush=True)

    # Cross-check for small L
    Lcheck = min(N, 200_000)
    conv_small = convolution_counts(twin[: Lcheck + 1])
    direct = direct_counts(twin[: Lcheck + 1], Lcheck)
    ok = np.array_equal(conv_small, direct)
    print(f"cross-check L={Lcheck}: FFT counts == direct counts: {ok}", flush=True)
    if not ok:
        bad = np.nonzero(conv_small != direct)[0]
        print("MISMATCH at", bad[:10], flush=True)
        sys.exit(2)

    evens = np.arange(2, N + 1, 2)
    counts_even = conv[evens]
    above = evens > TWIN_EXCLUSION
    bad_above = evens[above][counts_even[above] == 0]
    print(f"even n in ({TWIN_EXCLUSION}, {N}] with zero representations: {len(bad_above)}", flush=True)
    if len(bad_above):
        print("first few:", bad_above[:20], flush=True)
        sys.exit(1)

    exceptions = evens[counts_even == 0]
    print(f"all even exceptions <= {N}: {len(exceptions)}", flush=True)
    tail = exceptions[-20:]
    print("last 20 exceptions:", tail.tolist(), flush=True)
    print("largest exception:", int(exceptions[-1]) if len(exceptions) else None, flush=True)

    min_count_above = int(counts_even[above].min())
    argmin = evens[above][np.argmin(counts_even[above])]
    print(f"min representation count above {TWIN_EXCLUSION}: {min_count_above} at n={int(argmin)}", flush=True)

    result = {
        "problem_id": "MATH-10408",
        "conjecture": "every even number greater than 4208 is the sum of two primes which both have a twin",
        "N": int(N),
        "twin_prime_count": int(dark),
        "fft_crosscheck_L": int(Lcheck),
        "fft_crosscheck_matches_direct": bool(ok),
        "even_exceptions_count": int(len(exceptions)),
        "largest_even_exception": int(exceptions[-1]) if len(exceptions) else None,
        "last_even_exceptions": tail.tolist(),
        "min_representation_count_above_4208": min_count_above,
        "min_representation_count_n": int(argmin),
        "conjecture_holds_up_to_N": bool(len(bad_above) == 0),
        "runtime_seconds": round(time.time() - t0, 1),
        "engine": "numpy exact integer sieve + FFT convolution (rounded integer counts, cross-checked)",
    }
    out = r"C:\Users\Devayan Mandal\AppData\Local\Temp\dubner_results.json"
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        json.dump(result, f, indent=2)
    print(f"wrote {out}", flush=True)
    print(json.dumps(result, indent=2), flush=True)


if __name__ == "__main__":
    main()
