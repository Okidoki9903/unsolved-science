"""Classify all idoneal numbers through 2,000 using explicit inverse pairs of reduced binary quadratic forms

Use Euler's idoneal-number criterion in its classical form-theoretic formulation: n is idoneal iff the class group of primitive positive definite forms of discriminant −4n has exponent dividing two (Kani). Enumerate canonical reduced triples (a,b,c) with b²−4ac=−4n, |b|≤a≤c, and b≥0 whenever |b|=a or a=c. The inequalities imply 3a²≤4n. The inverse class has middle coefficient −b. If b=0 it equals itself; on the boundaries |b|=a or a=c, shear or swap returns the same class. Otherwise both signs give distinct canonical triples. Thus n fails the criterion exactly when a primitive reduced form exists with 0<|b|<a<c.

The checker builds the full list through 2,000, records the first witnessing non-self-inverse form at each failure and verifies its inverse is a second reduced form. It recovers the 65 classical cases in this interval, headed by 1848 as the largest. No conclusion about larger n is inferred.

Run with Python 3.10 or later.
"""

from math import gcd,isqrt
def reduced(n):
    for a in range(1,isqrt(4*n//3)+1):
        for b in range(-a,a+1):
            z=b*b+4*n
            if z%(4*a):continue
            c=z//(4*a)
            if a>c or gcd(gcd(a,b),c)>1 or ((abs(b)==a or a==c) and b<0):continue
            yield a,b,c
good=[]
for n in range(1,2001):
    forms=set(reduced(n));assert forms
    witness=next(((a,b,c) for a,b,c in forms if 0<abs(b)<a<c),None)
    if witness is None:good.append(n)
    else:
        a,b,c=witness
        assert (a,-b,c) in forms and b*b-4*a*c==-4*n
assert len(good)==65 and good[-4:]==[840,1320,1365,1848]
print("Idoneal numbers through 2,000:",good)
