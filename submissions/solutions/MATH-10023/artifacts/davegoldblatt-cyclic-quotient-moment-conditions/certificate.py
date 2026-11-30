"""Derive a family of modular binomial-moment constraints for the fibers of an abelian difference set

Let D be a (v,k,λ) difference set in an abelian group and n=k−λ. For a prime p dividing both v and n, k(k−1)=λ(v−1) and k≡λ modulo p imply k²≡0, so p divides k and λ. Choose a quotient onto Z/p and write b_j for the number of points of D in fiber j. Counting ordered differences gives Σ_j b_j b_(j+t)=λ(v/p)+n·1_(t=0). Consequently P(X)P(X⁻¹)=0 in F_p[X]/(X^p−1), where P(X)=Σ b_j X^j. Here X^p−1=(X−1)^p. Substitution X↦X⁻¹ preserves order of vanishing at 1, since X⁻¹−1=−(X−1)/X with X a unit. Thus P=0 or ord_1(P)≥ceil(p/2).

In particular Σ_j binom(j,i)b_j≡0 (mod p) for each 0≤i<ceil(p/2), by expanding P(1+T). This restricts every proposed difference-distribution on the cyclic quotient, including a putative cyclic Sylow example. It does not rule out every such example. The checker independently exhausts all residue vectors for p=2,3,5 and compares the full cyclic autocorrelation condition with the shorter list of moments.

Lean verifies the parameter-vanishing implication in every field, including all prime residue fields. The group-ring argument appears above.

Run with Python 3.10 or later.
"""

from itertools import product
from math import comb
for p in (2,3,5):
    passing=0
    for b in product(range(p),repeat=p):
        autocorr=all(sum(b[j]*b[(j+t)%p] for j in range(p))%p==0 for t in range(p))
        moments=all(sum(comb(j,i)*b[j] for j in range(i,p))%p==0 for i in range((p+1)//2))
        assert autocorr==moments
        passing+=moments
    assert passing==p**(p//2)
    print(p,passing,"vectors satisfy all moment conditions.")
