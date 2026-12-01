"""Compute the exact zero-heap divisor obstruction through a chosen heap size.

Run: python3 grundy_zero_periods.py [max_heap] [--packed]
Normal play, unequal positive splits. The optional argument defaults to 1222.
"""
import argparse


def nimber_table(max_heap):
    values = [0] * (max_heap + 1)
    for n in range(1, max_heap + 1):
        options = {values[a] ^ values[n - a] for a in range(1, (n - 1) // 2 + 1)}
        mex = 0
        while mex in options:
            mex += 1
        values[n] = mex
    return values


def zero_witnesses(values):
    zeros = [n for n in range(1, len(values)) if values[n] == 0]
    witnesses = {}
    for n in zeros:
        for period in range(1, n + 1):
            if n % period == 0:
                witnesses.setdefault(period, n)
    return zeros, witnesses


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('max_heap', type=int, nargs='?', default=1222)
    parser.add_argument('--packed', action='store_true',
                        help='print the six-bit hexadecimal certificate used by the Lean proof')
    args = parser.parse_args()
    if args.max_heap < 0:
        parser.error('max_heap must be nonnegative')
    values = nimber_table(args.max_heap)
    if args.packed:
        if max(values) >= 64:
            parser.error('the computed prefix requires more than six bits per value')
        print(hex(sum(value << (6 * n) for n, value in enumerate(values))))
        return
    zeros, witnesses = zero_witnesses(values)
    first = 1
    while first in witnesses:
        first += 1
    print(f'{len(zeros)} positive zero heaps through {args.max_heap}:')
    print(*zeros)
    print(f'{len(witnesses)} excluded periods, listed as period:smallest zero witness:')
    print(' '.join(f'{p}:{witnesses[p]}' for p in sorted(witnesses)))
    print(f'First positive integer without a witness in this prefix: {first}')


if __name__ == '__main__':
    main()
