"""Exact census of replacements in the integer-speed Lonely Runner problem."""
import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, gcd


def gap_at(p, q, speed):
    residue = p * speed % q
    return min(residue, q - residue)


def blockers(n, cap, changes):
    """Index times p/q by the baseline speeds failing the strict threshold."""
    groups = defaultdict(set)
    for q in range(2, 4 * n + 1):
        for p in range(1, q // 2 + 1):
            if gcd(p, q) != 1:
                continue
            low = []
            for v in range(1, n):
                if n * gap_at(p, q, v) <= q:
                    low.append(v)
                    if len(low) > changes:
                        break
            if len(low) > changes:
                continue
            high = sum(1 << (v - n) for v in range(n, cap + 1)
                       if n * gap_at(p, q, v) <= q)
            groups[tuple(low)].add(high)
    return {key: sorted(masks, key=lambda m: (m.bit_count(), m)) for key, masks in groups.items()}


def covers(constraints, choices, changes):
    """Return all sets of exactly the required size hitting every blocker mask."""
    matches = set()

    def visit(masks, selected):
        if not masks:
            available = (i for i in range(choices) if i not in selected)
            for other in combinations(available, changes - len(selected)):
                matches.add(tuple(sorted(selected + other)))
            return
        slots = changes - len(selected)
        if slots == 0:
            return

        occupied = 0
        count = 0
        for mask in masks:
            if not mask:
                return
            if mask & occupied == 0:
                count += 1
                if count > slots:
                    return
                occupied |= mask

        options = masks[0]
        while options:
            bit = options & -options
            options -= bit
            visit([mask for mask in masks if mask & bit == 0], selected + (bit.bit_length() - 1,))

    visit(constraints, ())
    return sorted(matches)


def exact_max(speeds):
    """All possible peak denominators, including the single-speed tent peaks."""
    best = Fraction(0)
    witness = Fraction(0)
    for q in sorted({a+b for a, b in combinations_with_replacement(speeds, 2)}):
        for p in range(1, q // 2 + 1):
            value = Fraction(min(gap_at(p, q, v) for v in speeds), q)
            if value > best:
                best, witness = value, Fraction(p, q)
    return best, witness


def scan(n, cap, changes):
    groups = blockers(n, cap, changes)
    baseline = range(1, n)
    candidates = []
    for deleted in combinations(baseline, changes):
        constraints = []
        for size in range(changes + 1):
            for key in combinations(deleted, size):
                constraints.extend(groups.get(key, ()))
        constraints.sort(key=int.bit_count)
        for selected in covers(constraints, cap - n + 1, changes):
            added = tuple(n + index for index in selected)
            speeds = sorted((set(baseline) - set(deleted)) | set(added))
            maximum, time = exact_max(speeds)
            candidates.append((deleted, added, maximum, time))
    return comb(n-1, changes) * comb(cap-n+1, changes), candidates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first', type=int, default=8)
    parser.add_argument('--last', type=int, default=140)
    args = parser.parse_args()
    if not (8 <= args.first <= args.last):
        parser.error('use 8 <= first <= last')
    # Positive controls are the two published tight examples in Zhang, Theorem 6.10.
    for n, removed, added in [(8, (2, 3), (11, 13)), (74, (70, 72), (140, 144))]:
        _, controls = scan(n, 8*n, 2)
        tight = [(r, a) for r, a, maximum, _ in controls if maximum == Fraction(1, n)]
        assert tight == [(removed, added)]
    total = 0
    for n in range(args.first, args.last+1):
        count, candidates = scan(n, 8*n, 3)
        total += count
        print(f'n={n} speed sets={count} survivors={len(candidates)}', flush=True)
        for removed, added, maximum, at in candidates:
            print(f'  remove {removed}, add {added}, maximum {maximum} at {at}')
    print(f'total speed sets={total}')


if __name__ == '__main__':
    main()
