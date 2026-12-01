"""Reduce the same-parity betrothed-number search to a sparse complete list of square and double-square candidates

For a betrothed pair m<n the divisor sums satisfy σ(m)=σ(n)=m+n+1. If m and n have the same parity this common value is odd. In the prime factorization of any x, the 2-primary divisor sum is odd while the divisor sum of an odd prime power is odd precisely when its exponent is even. Thus x is a square or twice a square. Conversely, enumerate all such x up to B, compute y=σ(x)−x−1, and retain precisely the y>x of the same parity with σ(y)=x+y+1. Every same-parity pair with smaller member ≤B occurs, even if the larger member exceeds B.

The checker uses multiplicative integer factorization for both values, validates σ against direct divisor enumeration on small inputs, and proves absence within the printed smaller-member bound by this exact search. The ordinary mixed-parity pair (48,75) is a positive regression fixture.

Run with Python 3.10 or later.
"""

from math import isqrt,prod
def sigma(n):
    result=1;p=2
    while p*p<=n:
        v=1
        while n%p==0:n//=p;v=v*p+1
        result*=v;p=3 if p==2 else p+2
    return result*(n+1 if n>1 else 1)
for n in range(1,512):assert sigma(n)==sum(d for d in range(1,n+1) if n%d==0)
assert sigma(48)==sigma(75)==124
B=1_000_000
xs={k*t*t for k in (1,2) for t in range(1,isqrt(B//k)+1)}
found=[]
for x in sorted(xs):
    y=sigma(x)-x-1
    if y>x and (x-y)%2==0 and sigma(y)==x+y+1:found.append((x,y))
assert not found
print(len(xs),"candidate smaller members through",B,"and no same-parity pair.")
