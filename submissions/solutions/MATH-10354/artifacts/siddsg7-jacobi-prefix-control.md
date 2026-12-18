# MATH-10354 · Matching the first 1,000 zeta zeros leaves the operator’s spectral tail undetermined

Milestone M1 asks for an explicit operator whose numerical spectrum matches at least 1,000 Riemann zeta zero ordinates to a stated precision. These two negative controls meet the numerical condition with irreducible tridiagonal self-adjoint operators, yet both miss the first held-out ordinate by more than 580.58. The comparison is a test of what the finite prefix can establish. [Odlyzko’s source table](https://www-users.cse.umn.edu/~odlyzko/zeta_tables/)

## Construction and exact bound

Work on ℓ² over the positive integers. Let D be diagonal, with dₙ equal to the first 1,000 published decimal ordinates for n ≤ 1,000. Thereafter choose one of the following tails, starting at j = 1.

- Linear tail with d₁₀₀₀₊ⱼ = 2000 + j.
- Quadratic tail with d₁₀₀₀₊ⱼ = 2000 + j².

With S the unilateral shift, define T = D + 10⁻⁹(S + S*). The maximal diagonal domain of D consists of the vectors for which Dψ is square summable. D is self-adjoint there and has compact resolvent because its diagonal diverges. The shift term is bounded and self-adjoint with norm at most 2 × 10⁻⁹. Bounded perturbation gives self-adjointness on the same domain and preserves compact resolvent by the resolvent identity. All consecutive coordinates are coupled with a nonzero coefficient.

Both diagonals are increasing. By the min–max principle each ordered eigenvalue of T differs from the corresponding dₙ by at most 2 × 10⁻⁹. The table’s stated error is 3 × 10⁻⁹, giving an absolute error at most **5 × 10⁻⁹** for every matched ordinate. At rank 1001, both dₙ are 2001 and the held-out table ordinate is 1420.416526324. Including both error bounds, each operator misses rank 1001 by at least **580.583473671**. The eigenvalue counts grow as T for the linear tail and √T for the quadratic tail, respectively, when the spectral height is T. Neither has the leading Riemann–von Mangoldt growth. [Explicit zeta zero counting](https://arxiv.org/abs/2107.06506)

Even requiring the leading counting law would leave a similar ambiguity. One could use either of the two increasing tails 2000 + 2π(j+3)/log(j+3) and 2100 + 2π(j+3)/log(j+3). Both have the leading counting term (T/2π) log T and both miss the first held-out ordinate. The same finite-prefix error proof applies.

## Reproduction and scoring implication

The script pins the Odlyzko table and checks the arithmetic with integers in units of 10⁻⁹. It also evaluates exact signed leading-minor recurrences at bracket endpoints for six ranks of each finite tridiagonal truncation. The min–max argument, independently of the truncations, covers every eigenvalue in the fitted prefix of the infinite operators.

This construction imports the target ordinates into the operator coefficients. A credible benchmark should declare coefficient provenance, limit the number of fitted parameters, freeze the operator before scoring disjoint holdout blocks, and ask for structural or spectral evidence beyond numerical prefix agreement.

```bash
curl -fsSLo zeros1.txt https://www-users.cse.umn.edu/~odlyzko/zeta_tables/zeros1
python3 siddsg7-jacobi-prefix-control.py zeros1.txt > zeta-replayed.json
diff -u siddsg7-jacobi-prefix-control-results.json zeta-replayed.json
```
