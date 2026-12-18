"""Restrict every prime divisor of a prime-index Wagstaff candidate to one residue class

For prime p≥5 put W_p=(2^p+1)/3. Write p=6k±1 and use the period-six cycle of 2 modulo 9: 2^p+1 is 3 or 6 modulo 9, so 3 does not divide W_p. Any prime q dividing W_p is odd and has 2^p≡−1 modulo q. The multiplicative order of 2 divides 2p and does not divide p. The remaining choices are 2 and 2p; order 2 would give q|3. Therefore ord_q(2)=2p and q≡1 modulo 2p. Conversely a prime of order 2p divides W_p. This gives an exact factor test for prime indices.

Since W_p is composite precisely when it has a prime factor up to its square root, the search can restrict trial factors to 2pj+1. The checker compares complete prime factorizations and the congruence/order test for prime indices through 43, and verifies the exceptional small indices directly. Infinitude is left open by this criterion.

Run with Python 3.10 or later.
"""

from math import isqrt
def prime(n):return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def factors(n):
    d=2;out=[]
    while d*d<=n:
        while n%d==0:out.append(d);n//=d
        d+=1
    return out+([n] if n>1 else [])
assert (2**3+1)//3==3
for p in range(5,44):
    if not prime(p):continue
    W=(2**p+1)//3;fs=factors(W)
    assert all((q-1)%(2*p)==0 and pow(2,p,q)==q-1 for q in fs)
    sieve_factors=[q for q in range(2*p+1,isqrt(W)+1,2*p) if W%q==0 and prime(q)]
    assert set(sieve_factors)=={q for q in fs if q*q<=W}
    print(p,fs)
