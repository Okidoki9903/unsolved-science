"""Independent check: Upsilon_w via Macdonald's identity
Upsilon_w = (1/l!) * sum over reduced words (a_1..a_l) of a_1*...*a_l, computed exactly
with a DP over w (sum over reduced words = recursion on right descents)."""
import sys, itertools
from fractions import Fraction
from functools import lru_cache
from math import factorial
@lru_cache(None)
def S(w):  # sum over reduced words of w of product of letters
    l = sum(1 for i in range(len(w)) for j in range(i+1, len(w)) if w[i] > w[j])
    if l == 0: return 1
    tot = 0
    for i in range(len(w)-1):           # last letter a_l = i+1 is a right descent of w
        if w[i] > w[i+1]:
            u = list(w); u[i], u[i+1] = u[i+1], u[i]
            tot += (i+1) * S(tuple(u))
    return tot
def ups(w):
    l = sum(1 for i in range(len(w)) for j in range(i+1, len(w)) if w[i] > w[j])
    v = Fraction(S(tuple(w)), factorial(l)); assert v.denominator == 1; return v.numerator
if __name__ == '__main__':
    for line in sys.stdin:
        print(ups([int(x) for x in line.split()]))
