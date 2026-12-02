# Explicit constants for the small-order inverse-binomial moments

Davis's version 4 Open Problems item 3 asks for an explicit constant in Theorem 7 when n is at most 3, and separately asks where the maximum of the bound B(n,m)m²/n⁴ occurs. For every integer n from 1 through 3 and m ≥ n², the source moments satisfy

    |A_m(n)/h_m(n) − 1 − π²n²/(16m)| ≤ 30 n⁴/m².

When n=0 the ratio is identically 1 for m≥1, so its error vanishes. This proves the explicit-constant part of item 3. [Davis, version 4, pp. 19 and 27](https://doi.org/10.5281/zenodo.24431735)

Let c=n²/4 and set q(t)=exp(−2πt) for t>0. By the Gamma recurrence and Euler's reflection formula, the three half-line densities |Γ((n+2)/2+it)|²/(2π) are respectively

    (t²+1/4) exp(−πt)/(1+q(t)),
    (t³+t) exp(−πt)/(1−q(t)),
    (t⁴+(5/2)t²+9/16) exp(−πt)/(1+q(t)).

Write I_j for the integral of t^(2j) against this density and L_j=(2j+n+1)!/π^(2j+n+2) for the integral against the leading Gamma weight t^(n+1)exp(−πt). All moments are finite, as also follows from the following bounds. Normalizing the density and passing from the whole real line to the positive half-line have no effect on A_m/h_m, since all its terms are even and the normalizing factor cancels.

## Moment comparison

For all j≥0, put δ_j=I_j/L_j. Then

    1/2 ≤ δ_j,       |δ_j−1| ≤ 5/(j+1).

For odd n, 1/(1+q)≥1/2 and 1/(1+q)≥1−q. Consequently δ_j≥1/2 and δ_j≥1−3^(−2j−n−2), using the same Gamma integral at rate 3π. Since 3^(2j+n+2)≥j+1, the latter gives 1−δ_j≤1/(j+1). For the upper bound drop the denominator 1+q. The excess over 1 is bounded by π²/[4(2j+2)(2j+1)] when n=1 and by

    (5/2)π²/[(2j+4)(2j+3)] + (9/16)π⁴/[(2j+4)(2j+3)(2j+2)(2j+1)]

when n=3. Each denominator is at least its value at j=0 times j+1, because one of its factors is either 2j+1 or 2j+2. Now π²<10 bounds the two excesses by (5/4)/(j+1) and (425/96)/(j+1), respectively.

For n=2 use 1/(1−q)≤1+1/(2πt), a consequence of exp(x)≥1+x for x>0. This yields δ_j≥1 and

    δ_j−1 ≤ π²/[(2j+3)(2j+2)] + 1/[2(2j+3)] + π²/[2(2j+3)(2j+2)(2j+1)].

The denominator in the middle summand is at least 4(j+1). In each other summand it is at least the value at j=0 times j+1. Using π²<10 therefore bounds the excess by (11/4)/(j+1).

## Binomial sum

Define T_i = binom(m,i)c^i L_(m−i)/L_m for 0≤i≤m and b=π²n²/16. Positivity and the exact finite binomial expansion give

    A_m/h_m = 1 + T_1 δ_(m−1)/δ_m + ∑_(i=2)^m T_i δ_(m−i)/δ_m.

The factorial formula gives T_0=1 and, for i<m,

    T_(i+1)/T_i = cπ²(m−i)/[(i+1)(2(m−i)+n)(2(m−i)+n+1)] ≤ b/m.

The inequality uses (i+1)(m−i) ≥ m, equivalent to i(m−i−1)≥0. Thus T_i≤(b/m)^i. Since b/m≤π²/16<5/8 and δ_(m−i)/δ_m≤12, the binomial tail is at most 32b²/m² by the geometric sum.

For T_1 the exact formula gives

    0 ≤ b/m−T_1 ≤ (b/m)[(2n+1)/(2m) + n(n+1)/(4m²)] ≤ (13/2)b/m².

The moment bounds imply |δ_(m−1)/δ_m−1|≤20/m. Therefore the first term contributes at most (53/2)b/m² to the absolute error relative to b/m. Adding the two bounds and using b≤(5/8)n², n≥1, gives

    |A_m/h_m−1−b/m| ≤ [(53/2)b+32b²]/m² ≤ (465/16)n⁴/m² < 30 n⁴/m².

## Reproduction

`InverseBinomial.davis_small_order` proves the bound directly for the normalized whole-line Gamma moments and every positive order in the stated range. The proof calculates the half-line densities using the Gamma reflection and recurrence identities, verifies the moment bounds by exact real inequalities and integrals, and proves the binomial estimate. Run the pinned checker from the repository root with `python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21863/artifacts/aghilliotti-inverse-binomial-small-order/DavisMoments.lean`.
