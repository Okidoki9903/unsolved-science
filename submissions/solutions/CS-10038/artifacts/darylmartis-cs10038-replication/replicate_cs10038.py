"""Independent replication of CS-10038 / siddsg7-two-digit-classification.

Written from the mathematical description in that contribution's README (the
verbatim re-run of the author's code is a separate step). Method differs
from the original in three ways:
  1. The frontier certification is coded independently (different function
     decomposition, different interval-test code path: a single generic
     interval scan instead of special-cased k=1/k=2 branches, solutions
     collected from the shorter frontier each round).
  2. Small-number controls use direct base-B digit-set extraction by repeated
     divmod, not bitmasks.
  3. The ternary join is re-implemented with its own frontier bookkeeping.
If this independent code reproduces the same complete solution sets (checked
via the same CSV fingerprint) and the same headline lists, the classification
is confirmed by a second implementation, not just a re-run.
"""
import argparse
import hashlib
import json
import time


def digit_set(n, base):
    """Set of base-`base` digits of n (n >= 0)."""
    s = set()
    if n == 0:
        return {0}
    while n:
        n, d = divmod(n, base)
        s.add(d)
    return s


def admissible(n, base):
    """n and n^2 together use at most two digit symbols in base `base`."""
    return len(digit_set(n, base) | digit_set(n * n, base)) <= 2


def zero_free_admissible(n, base):
    """Admissible with no zero digit in either expansion."""
    d = digit_set(n, base) | digit_set(n * n, base)
    return 0 not in d and len(d) <= 2


def units_alphabets(base):
    """Two-nonzero-digit alphabets passing the units-position filter.

    An alphabet {a, b} can only occur if some d in it has d^2 mod base in the
    alphabet. Per the README: a digit d that is idempotent mod base pairs
    with every other nonzero digit; otherwise d pairs only with its squared
    residue (when nonzero).
    """
    out = set()
    for d in range(1, base):
        r = (d * d) % base
        if r == d:
            for other in range(1, base):
                if other != d:
                    out.add((d, other) if d < other else (other, d))
        elif r:
            out.add((d, r) if d < r else (r, d))
    return out


def _prefix_can_start(prefix, length, base, dset):
    """README interval test: can any completion of this length-`length` prefix
    have a square whose leading digits lie in `dset`?

    x = n / base^m lies in [prefix/base^length, (prefix + b/(base-1))/base^length]
    where b is the largest allowed digit. The square's first `length` digits
    (or `length`+1, if the square is one digit longer) lie in the interval
    obtained by squaring the endpoints; the prefix survives if that interval
    contains a word over `dset` of the corresponding length.
    """
    b = max(dset)
    place = base ** length
    pmin = base ** (length - 1)
    pmax = place - 1
    upper_num = prefix * (base - 1) + b
    for scale in (1, base):
        lo = max(pmin, prefix * prefix * scale // place)
        hi = min(pmax, upper_num * upper_num * scale // ((base - 1) ** 2 * place))
        # Both scales give a `length`-digit value (first `length` digits of
        # the square); lo >= base^(length-1) already, so scan [lo, hi] for a
        # word over `dset`. The interval is narrow (width <= ~2*base).
        for v in range(lo, hi + 1):
            if digit_set(v, base) <= dset:
                return True
    return False


def certify_pair(base, digits, max_depth=25):
    """Frontier exhaustion for one alphabet, independently coded from the
    README's method description.

    Maintains a prefix frontier and a suffix frontier. A solution of length
    >= k must appear in BOTH frontiers at length k, so if EITHER frontier
    empties at some depth, no longer solution exists for this alphabet.
    Returns (solutions, exhaust_depth, direction). Solutions are collected
    from the shorter frontier at each length (every solution of that length
    is in both frontiers, so this is complete).
    """
    a, b = digits
    dset = {a, b}
    prefixes, suffixes = [0], [0]
    place = 1
    solutions = set()
    for length in range(1, max_depth + 1):
        # suffix step: prepend a digit, test the new square digit at position k
        nxt_s = []
        for s in suffixes:
            for dgt in (a, b):
                cand = s + dgt * place
                if (cand * cand) // place % base in dset:
                    nxt_s.append(cand)
        suffixes = nxt_s
        if not suffixes:
            return solutions, length, "suffix"
        # prefix step: append a digit, keep it only if the square's leading
        # digits can lie in the alphabet (interval test)
        nxt_p = []
        for p in prefixes:
            for dgt in (a, b):
                cand = p * base + dgt
                if _prefix_can_start(cand, length, base, dset):
                    nxt_p.append(cand)
        prefixes = nxt_p
        if not prefixes:
            return solutions, length, "prefix"
        shorter = prefixes if len(prefixes) <= len(suffixes) else suffixes
        for n in shorter:
            if digit_set(n * n, base) <= dset:
                solutions.add(n)
        place *= base
    raise RuntimeError(f"no exhaustion base {base} {digits}")


def part_bruteforce(limit_small=200_000):
    """Direct enumeration controls (divmod digit sets)."""
    t0 = time.time()
    out = {}
    # Bases 4..36: every n < limit_small, zero-free admissible with >= 3 digits.
    long_found = []
    for base in range(4, 37):
        for n in range(base * base, limit_small):
            if zero_free_admissible(n, base):
                long_found.append([base, n])
    out["brute_long_zero_free_bases4_36_below200k"] = long_found
    # Base 3 below 3^12: zero-free admissible list.
    b3 = [n for n in range(1, 3 ** 12) if zero_free_admissible(n, 3)]
    out["brute_base3_zero_free_below_3^12"] = b3
    # Decimal below 10^6: full admissible set (incl. powers of 10).
    dec = [n for n in range(1, 10 ** 6) if admissible(n, 10)]
    out["brute_decimal_admissible_below_1e6"] = dec
    # Base 4 below 4^10: full admissible set.
    b4 = [n for n in range(1, 4 ** 10) if admissible(n, 4)]
    out["brute_base4_admissible_below_4^10"] = b4
    out["seconds"] = round(time.time() - t0, 1)
    return out


def part_frontier_range(b0, b1):
    """Both-frontier exhaustion over bases b0..b1. Returns summary dict."""
    t0 = time.time()
    total_alphabets = 0
    exhaust_counts = {}
    long_solutions = []
    total_solutions = 0
    h = hashlib.sha256()
    h.update(b"base,n\n")
    nrows = 0
    for base in range(b0, b1 + 1):
        found = set()
        for digits in units_alphabets(base):
            total_alphabets += 1
            sols, depth, direction = certify_pair(base, digits)
            key = (depth, direction)
            exhaust_counts[key] = exhaust_counts.get(key, 0) + 1
            found |= sols
        total_solutions += len(found)
        for n in sorted(found):
            row = f"{base},{n}\n"
            h.update(row.encode("ascii"))
            nrows += 1
            if n >= base * base:
                long_solutions.append([base, n])
    return {
        "bases": [b0, b1],
        "alphabets": total_alphabets,
        "exhaust_counts": {f"{d}/{r}": c for (d, r), c in sorted(exhaust_counts.items())},
        "total_solutions": total_solutions,
        "long_zero_free": sorted(long_solutions),
        "csv_sha256": h.hexdigest(),
        "csv_rows": nrows,
        "seconds": round(time.time() - t0, 1),
    }


def ternary_frontiers(max_length):
    """Base-3 prefix/suffix frontiers for digits (1,2), built independently."""
    digits = (1, 2)
    dset = {1, 2}
    prefs = [[0]]
    suffs = [[0]]
    for length in range((max_length + 1) // 2):
        place = 3 ** length
        new_p = []
        for p in prefs[-1]:
            for dgt in digits:
                cand = p * 3 + dgt
                if _prefix_can_start(cand, length + 1, 3, dset):
                    new_p.append(cand)
        prefs.append(new_p)
        new_s = []
        for s in suffs[-1]:
            for dgt in digits:
                cand = s + dgt * place
                if (cand * cand) // place % 3 in dset:
                    new_s.append(cand)
        suffs.append(new_s)
    return prefs, suffs


def part_ternary(max_length=60):
    """Prefix/suffix join for base 3 up to max_length digits."""
    t0 = time.time()
    prefs, suffs = ternary_frontiers(max_length)
    solutions = []
    candidates = 0
    for length in range(1, max_length + 1):
        sl = length // 2
        place = 3 ** sl
        left, right = prefs[length - sl], suffs[sl]
        candidates += len(left) * len(right)
        for prefix in left:
            start = prefix * place
            for suffix in right:
                n = start + suffix
                if digit_set(n * n // place, 3) <= {1, 2}:
                    solutions.append(n)
    return {
        "max_length": max_length,
        "solutions": sorted(solutions),
        "frontier_candidate_squares": candidates,
        "seconds": round(time.time() - t0, 1),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--part", choices=["brute", "suffix", "ternary", "all"], default="all")
    ap.add_argument("--b0", type=int, default=4)
    ap.add_argument("--b1", type=int, default=4096)
    ap.add_argument("--ternary-length", type=int, default=60)
    ap.add_argument("--out", default="replication_results.json")
    args = ap.parse_args()

    result = {"method": "independent re-implementation of the README frontier method (own code) + divmod brute-force controls"}
    if args.part in ("brute", "all"):
        result["brute_force"] = part_bruteforce()
        print("brute done:", json.dumps(result["brute_force"], indent=1)[:2000], flush=True)
    if args.part in ("suffix", "all"):
        result["frontier_range"] = part_frontier_range(args.b0, args.b1)
        print("frontier done:", json.dumps(result["frontier_range"], indent=1), flush=True)
    if args.part in ("ternary", "all"):
        result["ternary"] = part_ternary(args.ternary_length)
        print("ternary done:", json.dumps(result["ternary"], indent=1), flush=True)
    with open(args.out, "w") as f:
        json.dump(result, f, indent=1, sort_keys=True)
    print("wrote", args.out)


if __name__ == "__main__":
    main()
