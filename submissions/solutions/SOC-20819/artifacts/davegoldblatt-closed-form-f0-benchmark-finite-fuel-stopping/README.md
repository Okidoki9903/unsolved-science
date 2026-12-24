# Closed-form no-fuel stopping boundary f0 and an exact rational test case

The abstract describes the unresolved finite-fuel case and the paper’s use of an associated optimal stopping problem. Figure 2 places the stopping region of the associated no-fuel problem at [0,f0] on the natural scale. The figure’s proof refers to equation (5) for f0. The supplied extract omits the formula itself.

For unit-volatility Brownian motion on the nonnegative side, the no-fuel continuation equation is ½V″−αV+λx²=0. Set γ=√(2α) and k=δ−λ/α>0. The continuation solution with no growing exponential is V(x)=(λ/α)x²+λ/α²+Ae^(−γx). Value matching and smooth fit at f give Ae^(−γf)=−2kf/γ and kf²+(2k/γ)f−λ/α²=0. The unique positive root is f0=(√((αδ+λ)/(αδ−λ))−1)/γ. Since the quadratic is strictly increasing for f>0, f0>1/(2δ) exactly when k(1/(4δ²)+1/(γδ))<λ/α². At α=1/2 and δ=1, this reduces to λ>5/26 within 0<λ<1/2. With λ=3/10, k=2/5 and f0=1. The continuation value is (3/5)x²+6/5−(4/5)e^(1−x). At x=1 it matches the stopping cost 1 and its derivative 2. A no-fuel solver for this case should place the boundary at x=1 and return 18/5−4/(5e) at x=2.

The derivation assumes unit-volatility Brownian motion and applies to the positive-side no-fuel boundary. The calculation verifies the stated inequality for f0. Classification under the paper’s finite-fuel parameter cutoff and any limits of the moving boundaries require additional source text.

### Arithmetic replay

Each row compares two exact rational expressions.

| Calculation | Comparison | Common value |
|---|---|---|
| `(2/5)*1*1 + 2*(2/5)*1/1 - (3/10)/((1/2)*(1/2))` | `0` | `0` |
| `(3/5)*1 + (3/10)/((1/2)*(1/2)) - 2*(2/5)*1` | `1` | `1` |
| `(1-3/5)*(1/4+1)` | `1/2` | `1/2` |
| `(5/4)*(1-2*(5/26))` | `4*(5/26)` | `10/13` |

### Evidence locations

- Article search phrase “suggested as an interesting open problem by Karatzas”.
- Article search phrase “the stopping region in the natural scale is”.

[Catalog source](https://doi.org/10.48550/arxiv.1509.08224) · [Full text](https://arxiv.org/pdf/1509.08224)
