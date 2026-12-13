"""Evaluate a small rational-height minimum exactly by complete enumeration."""

from argparse import ArgumentParser
from fractions import Fraction
from math import comb


def grid_minimum(n, q):
    if n < 1 or q < 1:
        raise ValueError("Order and denominator must be positive")
    m = 2*n
    target = n*q
    best, witness, count = None, None, 0
    heights = [0]*m

    def visit(i, remaining):
        nonlocal best, witness, count
        if i == m:
            count += 1
            peak = max(sum(heights[j]*(q-heights[j+k]) for j in range(max(0,-k), min(m,m-k)))
                       for k in range(1-m,m))
            if best is None or peak < best:
                best, witness = peak, heights.copy()
            return
        for h in range(max(0, remaining-q*(m-i-1)), min(q,remaining)+1):
            heights[i] = h
            visit(i+1, remaining-h)

    visit(0, target)
    # Coefficient of z^(nq) in (1+...+z^q)^(2n).
    expected = sum((-1)**j * comb(m,j) * comb(target-j*(q+1)+m-1,m-1)
                   for j in range(target//(q+1)+1))
    if count != expected:
        raise ArithmeticError("Balanced profile count disagrees with inclusion-exclusion")
    return Fraction(best, n*q*q), witness, count


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("q", type=int)
    args = parser.parse_args()
    value, witness, count = grid_minimum(args.n,args.q)
    print(f"F({args.n},{args.q}) = {value}, checked {count} balanced profiles.")
    print("Integer heights:", witness, "with common denominator",args.q)
