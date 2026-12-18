"""Certify 509203 for every exponent with six small primes and test lower candidates by witnessed prime terms

For odd k=509203 and exponents n≥1, choose q among 3,5,7,13,17,241. All six divide 2²⁴−1, so q|(k·2^n−1) depends only on n modulo 24. Checking 24 residues gives an explicit prime divisor for every exponent, and k·2^n−1 exceeds 241, proving compositeness. This recovers Riesel's known covering set and verifies the upper-bound side of the minimality question.

For lower candidates, the checker searches each odd k≤1001 for an exponent n≤27 for which k·2^n−1 is prime, verified by exact trial division. A found exponent excludes that k from being Riesel. Any candidate surviving this bounded search is printed as unresolved by the test; a failure to produce a prime term is not itself evidence of a covering set.

Lean verifies all 24 residue certificates, the six primes, and the general monoid periodicity identity that lifts the finite check to arbitrary exponents.

Run with Python 3.10 or later.
"""

from math import isqrt
K=509203;cover=(3,5,7,13,17,241)
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
assert all(prime(q) and pow(2,24,q)==1 for q in cover)
certificate=[next(q for q in cover if (K*pow(2,n,q)-1)%q==0) for n in range(24)]
assert set(certificate)==set(cover)
assert 2*K-1>max(cover)
witness={};unresolved=[]
for k in range(1,1002,2):
    for n in range(1,28):
        v=k*(1<<n)-1
        if prime(v):witness[k]=(n,v);break
    else:unresolved.append(k)
assert len(witness)+len(unresolved)==501 and witness[1]==(2,3)
print("Divisors for exponent residues 0..23:",certificate)
print("Excluded smaller candidates:",len(witness),"; unresolved in this window:",unresolved)
