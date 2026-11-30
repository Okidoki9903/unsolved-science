#!/usr/bin/env python3
"""Independent exhaustive search for primitive Beal counterexamples.

Beal's conjecture: if A^x + B^y = C^z with positive integers A,B,C and
exponents x,y,z >= 3, then gcd(A,B,C) > 1.

This program searches every solution whose largest term C^z is at most a
declared height H. Each integer that is a perfect power with exponent >= 3
is stored once (multiple representations, e.g. 64 = 4^3 = 2^6, count once).
A primitive counterexample would be a solution with gcd of the three power
values equal to 1 (equivalently, the bases share no common prime).

Algorithm (complete for C^z <= H):
  1. Enumerate the set P of all such power values, split into cubes and
     non-cubes, using only integer roots and integer arithmetic.
  2. Three cubes: there are none, by Fermat's Last Theorem for exponent 3
     (Mathlib: NumberTheory.FLT.Three). Independently, every validation
     height is also checked by a direct all-pairs sweep of P.
  3. Exactly one non-cube v: recover every writing of v as a sum or
     difference of two positive cubes from the divisor identity
     (s-r)^2 = (4(v/d) - d^2)/3 or (s+r)^2 = (4(v/d) - d^2)/3.
  4. Two or three non-cubes: every pair of non-cubes u <= v is tested for
     u+v in P and for v-u in P, using modular hashing over several primes
     as a filter, then exact integer confirmation of every modular hit.

Self-tests (always run before a production height):
  * With gcd-filtering off, known non-primitive identities such as
    2^3 + 2^3 = 2^4 and 3^3 + 6^3 = 3^5 must appear.
  * With gcd-filtering on, the same run must report zero primitive hits.
  * At H = 10^6 and H = 10^9, the case-split search must produce exactly
    the same triple set as a direct all-pairs sweep of P.

The SHA-256 of the lexicographically sorted triples, each encoded as the
ASCII line "a,b,c\\n" with a <= b, is reported so an independent census
can be compared with the already-merged MATH-10390.M1 height-10^18 result
(NOELOO6, PR #653, digest 072213a06df36027ba498780c4a2eccefcfca9adda92cd090d46f1bf4b8741e0).
This program does not copy that implementation.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
import time
from math import gcd, isqrt
from typing import Iterable

# Filter primes for modular membership tests. Any modular hit is re-checked
# with exact Python integers (which are unbounded).
MODULI = (
    (1 << 61) - 1,   # 2^61 - 1, Mersenne
    (1 << 31) - 1,   # 2^31 - 1, Mersenne
    10**9 + 7,
    998244353,
    1_000_000_009,
)

# Already-merged MATH-10390.M1 census (NOELOO6 / PR #653), for comparison only.
MERGED_M1_HEIGHT = 10**18
MERGED_M1_SHA256 = "072213a06df36027ba498780c4a2eccefcfca9adda92cd090d46f1bf4b8741e0"
MERGED_M1_NPOWERS = 1_036_002
MERGED_M1_NTRIPLES = 1787

KNOWN_NONPRIMITIVE = (
    # value triples (a, b, c) with a <= b, a+b == c, all perfect powers, exp >= 3
    (8, 8, 16),          # 2^3 + 2^3 = 2^4
    (27, 216, 243),      # 3^3 + 6^3 = 3^5
    (1, 8, 9),           # 1^k + 2^3 = 3^2 is NOT valid (exp 2 on 9) — excluded
)


def iroot(n: int, k: int) -> int:
    """Largest integer r such that r^k <= n, by integer binary search."""
    if n < 0 or k < 1:
        raise ValueError(f"iroot({n}, {k})")
    if n < 2 or k == 1:
        return n
    lo = 1
    hi = 1
    while hi ** k <= n:
        hi <<= 1
        if hi > n:
            hi = n
            break
    if hi ** k > n:
        # lo is the last power-of-two base that worked, if we overflowed past it
        lo = max(1, hi >> 1)
    else:
        return hi
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** k <= n:
            lo = mid
        else:
            hi = mid
    return lo


def is_perfect_kth(n: int, k: int) -> bool:
    r = iroot(n, k)
    return r ** k == n


def enumerate_powers(height: int) -> tuple[set[int], dict[int, tuple[int, int]]]:
    """Return (cubes, noncubes).

    noncubes maps value -> one (base, exponent) generator with exponent >= 4.
    1 is a cube (1^3). Every higher power that is also a cube is stored only
    as a cube, so it is not double-counted.
    """
    if height < 1:
        return set(), {}
    cube_root = iroot(height, 3)
    cubes = {a ** 3 for a in range(1, cube_root + 1)}
    noncubes: dict[int, tuple[int, int]] = {}
    max_base = iroot(height, 4)
    for base in range(2, max_base + 1):
        value = base ** 4
        exp = 4
        while value <= height:
            if value not in cubes:
                noncubes.setdefault(value, (base, exp))
            exp += 1
            value *= base
    return cubes, noncubes


def divisors_from_generator(base: int, exp: int) -> list[int]:
    """All positive divisors of base^exp, from the prime factorization of base."""
    factors: list[tuple[int, int]] = []
    n = base
    p = 2
    while p * p <= n:
        m = 0
        while n % p == 0:
            n //= p
            m += 1
        if m:
            factors.append((p, m))
        p = 3 if p == 2 else p + 2
    if n > 1:
        factors.append((n, 1))
    divs = [1]
    for p, m in factors:
        prev = divs[:]
        power = 1
        for _ in range(m * exp):
            power *= p
            divs.extend(d * power for d in prev)
    return divs


class ModularPowerSet:
    """Membership in a set of integers, filtered by several modular hashes.

    Every reported hit is confirmed with exact integer membership in `exact`.
    The filter cannot produce a false negative: if n is in the set, n mod p
    is in every residue table.
    """

    def __init__(self, values: Iterable[int], moduli: tuple[int, ...] = MODULI):
        self.exact: set[int] = set(values)
        self.moduli = moduli
        self.residues: tuple[set[int], ...] = tuple(
            {v % p for v in self.exact} for p in moduli
        )
        self.lookups = 0
        self.modular_hits = 0
        self.false_positives = 0
        self.confirmed_hits = 0

    def __contains__(self, n: int) -> bool:
        self.lookups += 1
        for p, residues in zip(self.moduli, self.residues):
            if (n % p) not in residues:
                return False
        self.modular_hits += 1
        if n in self.exact:
            self.confirmed_hits += 1
            return True
        self.false_positives += 1
        return False

    def stats(self) -> dict:
        return {
            "moduli": list(self.moduli),
            "lookups": self.lookups,
            "modular_hits": self.modular_hits,
            "exact_confirmed": self.confirmed_hits,
            "false_positives": self.false_positives,
        }


def record_triple(out: set[tuple[int, int, int]], a: int, b: int, c: int, height: int, powers: set[int]) -> None:
    if not (0 < a and 0 < b and a + b == c <= height):
        raise ArithmeticError(f"bad identity {a}+{b}={c}")
    if a not in powers or b not in powers or c not in powers:
        raise ArithmeticError(f"term not a recorded power: {a}+{b}={c}")
    out.add((min(a, b), max(a, b), c))


def search_one_noncube(
    height: int,
    cubes: set[int],
    noncubes: dict[int, tuple[int, int]],
    all_powers: set[int],
    identities: set[tuple[int, int, int]],
) -> None:
    """Recover every identity with exactly one non-cube term."""
    for value, (base, exp) in noncubes.items():
        for d in divisors_from_generator(base, exp):
            if d == 0 or value % d != 0:
                continue
            v = value // d
            delta = 4 * v - d * d
            if delta < 0 or delta % 3 != 0:
                continue
            sq = delta // 3
            t = isqrt(sq)
            if t * t != sq:
                continue
            # Sum of cubes: d = s+r, t = s-r, requires d > t and same parity.
            if d > t and (d + t) % 2 == 0:
                s = (d + t) // 2
                r = (d - t) // 2
                if r > 0 and s > 0:
                    r3, s3 = r ** 3, s ** 3
                    if r3 + s3 == value and r3 in cubes and s3 in cubes:
                        record_triple(identities, r3, s3, value, height, all_powers)
            # Difference of cubes: d = s-r, t = s+r, requires t > d and same parity.
            if t > d and (t + d) % 2 == 0:
                s = (t + d) // 2
                r = (t - d) // 2
                if r > 0 and s > 0:
                    r3, s3 = r ** 3, s ** 3
                    if s3 - r3 == value and r3 in cubes and s3 in cubes and s3 <= height:
                        record_triple(identities, r3, value, s3, height, all_powers)


def search_two_or_more_noncubes(
    height: int,
    noncubes_sorted: list[int],
    power_set: ModularPowerSet,
    all_powers: set[int],
    identities: set[tuple[int, int, int]],
) -> None:
    """Every pair of non-cubes: test sum and positive difference against P."""
    n = len(noncubes_sorted)
    for i, u in enumerate(noncubes_sorted):
        for j in range(i, n):
            v = noncubes_sorted[j]
            s = u + v
            if s <= height and s in power_set:
                record_triple(identities, u, v, s, height, all_powers)
            if i != j:
                d = v - u
                if d > 0 and d <= height and d in power_set:
                    record_triple(identities, d, u, v, height, all_powers)


def brute_all_pairs(height: int, values: list[int], all_powers: set[int]) -> set[tuple[int, int, int]]:
    """Direct O(|P|^2) sweep. Used only for validation at modest heights."""
    identities: set[tuple[int, int, int]] = set()
    n = len(values)
    exact = set(all_powers)
    for i, u in enumerate(values):
        for j in range(i, n):
            v = values[j]
            s = u + v
            if s <= height and s in exact:
                record_triple(identities, u, v, s, height, all_powers)
    return identities


def classify_noncubes(
    triple: tuple[int, int, int], cubes: set[int]
) -> int:
    return sum(1 for t in triple if t not in cubes)


def digest_triples(triples: list[tuple[int, int, int]]) -> str:
    h = hashlib.sha256()
    for a, b, c in triples:
        h.update(f"{a},{b},{c}\n".encode("ascii"))
    return h.hexdigest()


def search(height: int, *, brute_check: bool = False) -> dict:
    t0 = time.perf_counter()
    cubes, noncubes = enumerate_powers(height)
    all_powers = cubes | set(noncubes)
    noncubes_sorted = sorted(noncubes)
    identities: set[tuple[int, int, int]] = set()

    t_enum = time.perf_counter()
    search_one_noncube(height, cubes, noncubes, all_powers, identities)
    t_one = time.perf_counter()
    power_set = ModularPowerSet(all_powers)
    search_two_or_more_noncubes(height, noncubes_sorted, power_set, all_powers, identities)
    t_two = time.perf_counter()

    triples = sorted(identities)
    primitive = [t for t in triples if gcd(gcd(t[0], t[1]), t[2]) == 1]
    by_nc = [0, 0, 0, 0]
    for t in triples:
        by_nc[classify_noncubes(t, cubes)] += 1

    brute_match = None
    brute_n = None
    if brute_check:
        brute = brute_all_pairs(height, sorted(all_powers), all_powers)
        brute_n = len(brute)
        brute_match = brute == identities

    elapsed = time.perf_counter() - t0
    return {
        "height_inclusive": height,
        "distinct_power_values": len(all_powers),
        "cube_values": len(cubes),
        "noncube_power_values": len(noncubes),
        "max_exponent_for_base_2": max(0, height.bit_length() - 1),
        "additive_triples": len(triples),
        "counts_with_0_1_2_3_noncubes": by_nc,
        "primitive_count": len(primitive),
        "primitive_triples": [{"a": a, "b": b, "c": c} for a, b, c in primitive],
        "sorted_triples_sha256": digest_triples(triples),
        "timing_seconds": {
            "enumerate_powers": round(t_enum - t0, 6),
            "one_noncube": round(t_one - t_enum, 6),
            "two_or_more_noncubes": round(t_two - t_one, 6),
            "total": round(elapsed, 6),
        },
        "modular_filter": power_set.stats(),
        "brute_force_check": None
        if not brute_check
        else {"ran": True, "triples": brute_n, "sets_equal": brute_match},
        "fermat_last_theorem_exp_3": (
            "Three-cube identities a^3+b^3=c^3 with abc != 0 are excluded by "
            "Fermat's Last Theorem for exponent 3. Validation heights also "
            "re-check this by a direct all-pairs sweep of every power, not "
            "only cubes."
        ),
    }, triples


def assert_known_identities(triples: set[tuple[int, int, int]], height: int) -> list[str]:
    problems = []
    if height >= 16 and (8, 8, 16) not in triples:
        problems.append("missing 2^3 + 2^3 = 2^4 (8+8=16)")
    if height >= 243 and (27, 216, 243) not in triples:
        problems.append("missing 3^3 + 6^3 = 3^5 (27+216=243)")
    # 9 = 3^2 is not a Beal power (exponent 2). Must NOT be recorded.
    if (1, 8, 9) in triples:
        problems.append("incorrectly recorded 1+8=9 (9 is a square, exponent 2)")
    return problems


def run_self_tests() -> None:
    print("=== self-tests ===", flush=True)
    failures = []

    # Small height: identities present, no primitives, gcd-filter off still sees 8+8=16.
    for H in (10**3, 10**6, 10**9):
        brute = H <= 10**9
        report, triples = search(H, brute_check=brute)
        tset = set(triples)
        problems = assert_known_identities(tset, H)
        if report["primitive_count"] != 0:
            problems.append(f"H={H}: primitive_count={report['primitive_count']}")
        if brute and not report["brute_force_check"]["sets_equal"]:
            problems.append(
                f"H={H}: case-split triples != brute all-pairs "
                f"({report['additive_triples']} vs {report['brute_force_check']['triples']})"
            )
        status = "PASS" if not problems else "FAIL"
        print(
            f"  H={H}: {status} powers={report['distinct_power_values']} "
            f"triples={report['additive_triples']} primitive={report['primitive_count']} "
            f"brute={report['brute_force_check']} "
            f"time={report['timing_seconds']['total']}s",
            flush=True,
        )
        if problems:
            failures.extend(problems)

    if failures:
        print("SELF-TEST FAILURES:", file=sys.stderr)
        for f in failures:
            print(" -", f, file=sys.stderr)
        sys.exit(1)
    print("=== self-tests passed ===", flush=True)


def write_outputs(
    report: dict,
    triples: list[tuple[int, int, int]],
    out_json: str,
    out_triples: str,
) -> None:
    # Keep the production JSON compact; triples live in their own file.
    slim = dict(report)
    # still include primitive list (should be empty)
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(slim, f, indent=2)
        f.write("\n")
    with open(out_triples, "w", encoding="utf-8") as f:
        for a, b, c in triples:
            f.write(f"{a},{b},{c}\n")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "height",
        nargs="?",
        type=int,
        default=10**18,
        help="inclusive bound on C^z (default: 10^18)",
    )
    parser.add_argument("--self-test-only", action="store_true")
    parser.add_argument("--no-self-test", action="store_true")
    parser.add_argument("--brute-check", action="store_true", help="also run all-pairs (small H only)")
    parser.add_argument("--result-json", default="result.json")
    parser.add_argument("--triples-out", default="triples.txt")
    args = parser.parse_args()

    if not args.no_self_test:
        run_self_tests()
        if args.self_test_only:
            return

    height = args.height
    brute = args.brute_check or height <= 10**9
    print(f"=== production search H={height} ===", flush=True)
    report, triples = search(height, brute_check=brute)
    write_outputs(report, triples, args.result_json, args.triples_out)

    print(json.dumps(report, indent=2), flush=True)
    problems = assert_known_identities(set(triples), height)
    if report["primitive_count"] != 0:
        problems.append("primitive hits were found (would be a Beal counterexample)")
    if height == MERGED_M1_HEIGHT:
        report["comparison_to_merged_M1"] = {
            "source": "NOELOO6 MATH-10390.M1 / PR #653",
            "expected_powers": MERGED_M1_NPOWERS,
            "expected_triples": MERGED_M1_NTRIPLES,
            "expected_sha256": MERGED_M1_SHA256,
            "powers_match": report["distinct_power_values"] == MERGED_M1_NPOWERS,
            "triples_match": report["additive_triples"] == MERGED_M1_NTRIPLES,
            "sha256_match": report["sorted_triples_sha256"] == MERGED_M1_SHA256,
        }
        # rewrite json now that comparison is filled
        write_outputs(report, triples, args.result_json, args.triples_out)
        print("comparison_to_merged_M1:", json.dumps(report["comparison_to_merged_M1"], indent=2), flush=True)
        if not report["comparison_to_merged_M1"]["sha256_match"]:
            problems.append("SHA-256 does not match the merged MATH-10390.M1 census")
    if problems:
        print("PRODUCTION CHECKS FAILED:", file=sys.stderr)
        for p in problems:
            print(" -", p, file=sys.stderr)
        sys.exit(1)
    print("=== production search complete, zero primitive hits ===", flush=True)


if __name__ == "__main__":
    main()
