# ARXM-30063: Affirmative Resolution of Brenti's Problem 2.10 (Kubitzke–Welker Question 4.4)

## Problem Statement

Problem 2.10 of Francesco Brenti, *"Some open problems on Coxeter groups and unimodality"* (arXiv:2410.09897v1), originally posed as Question 4.4 by M. Kubitzke and V. Welker (*Adv. in Appl. Math.* 49 (2012), 307–325), asks:

> Let $H(t) = \sum_{i=0}^{d} h_i t^i \in \mathbb{N}[t]$ be a polynomial with only real roots such that $h_0 = 1$ and $h_0 < h_1 < \dots < h_k$ for some $0 \le k \le d$. Does there exist a finite simplicial complex $\Delta$ whose $f$-vector is $(h_0, h_1 - h_0, \dots, h_k - h_{k-1})$?

In [`Solution.lean`](./Solution.lean#L16675-L16726), this is formalized without weakening as:

```lean
theorem brenti_problem_2_10 (P : Polynomial ℕ) (hP : IsRealRooted P) (hP0 : P.coeff 0 = 1)
    (k : ℕ) (hinc : ∀ i < k, P.coeff i < P.coeff (i + 1)) :
    HasRealizablePrefix P k
```

where:
- `IsRealRooted P` ([`Solution.lean#L38-L39`](./Solution.lean#L38-L39)) states `(P.map (Nat.castRingHom ℝ)).Splits`.
- `HasRealizablePrefix P k` ([`Solution.lean#L1254-L1257`](./Solution.lean#L1254-L1257)) states that there exists a finite simplicial complex `Δ : Finset (Finset ℕ)` with `faceCount Δ i = if i = 0 then P.coeff 0 else P.coeff i - P.coeff (i - 1)` for all `i ≤ k` and `faceCount Δ i = 0` for all `i > k`.

## Proof Architecture

[`Solution.lean`](./Solution.lean) (16,728 lines, 995,411 bytes) is organized into seven self-contained sections using only Lean 4's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

1. **Section 1 — Simplicial Complexes and Kruskal–Katona Sufficiency** ([`Solution.lean#L25-L600`](./Solution.lean#L25-L600)):
   Defines finite simplicial complexes (`IsSimplicialComplex`), the Kruskal–Katona shadow operator (`kkShadow` via `kkMaxA`), and the colex complex `colexComplex`, proving `kruskal_katona_sufficiency` (line 522): if `f 0 = 1` and `kkShadow r (f r) ≤ f (r - 1)` for all `1 ≤ r ≤ k`, then `(f 0, …, f k)` is the $f$-vector of a $k$-dimensional simplicial complex.

2. **Section 2 — Real-Rooted Polynomials, Rolle's Theorem, and Newton's Inequalities** ([`Solution.lean#L601-L1248`](./Solution.lean#L601-L1248)):
   Proves `splits_derivative` (line 624), `splits_reverse` (line 787), and `newton_inequality` (line 916), establishing ultra-log-concavity of the sequence $u_i = h_i / \binom{d}{i}$.

3. **Section 3 — Factor Peeling via Simplicial Joins** ([`Solution.lean#L1249-L2441`](./Solution.lean#L1249-L2441)):
   Proves `peel_one_add_X`, `peel_one_add_two_X`, and `peel_quadratic_31` together with divisibility criteria `dvd_one_add_X_of_eval_neg_one`, `dvd_one_add_two_X_of_reverse_eval_neg_two`, and `dvd_quadratic_31_of_mod_zero`, reducing the theorem by strong induction on `P.natDegree` whenever $(1 + t)$, $(1 + 2t)$, or $(1 + 3t + t^2)$ divides $P(t)$.

4. **Section 4 — Smyth Trace Bound** ([`Solution.lean#L2442-L3288`](./Solution.lean#L2442-L3288)):
   Proves `trace_bound_164` (line 2910): once the small cyclotomic/quadratic factors above are absent, $h_1 \ge 1.64\, d$ where $d = \deg P$.

5. **Section 5 — Quantitative Kruskal–Katona (`kruskal_katona_quant`, Theorem A)** ([`Solution.lean#L3289-L10314`](./Solution.lean#L3289-L10314)):
   Establishes the continuous shadow envelope `gFn r x` via generalized binomial coefficients `genBinom` and proves `kruskal_katona_quant` (line 10039) by strong induction on $r \ge 2$ (`r = 2`, `r = 3`, and `r ≥ 4` split over $u$ and $v$).

6. **Section 6 — Log-Concavity & Smyth Trace Bridge (`brenti_theorem_B`, Theorem B)** ([`Solution.lean#L10315-L16666`](./Solution.lean#L10315-L16666)):
   Combines `trace_bound_164`, Newton's inequalities, and `kruskal_katona_quant` to prove `brenti_theorem_B` (line 16623): for all $1 \le r \le d$ with $h_0 < \dots < h_r$, $\partial_r(h_r - h_{r-1}) \le \Delta h_{r-1}$. Small cases ($r = 1, 2$ and $3 \le r \le 9$) and large cases ($r \ge 10$) are discharged via analytic estimates and 44 machine-checked multivariate nonnegativity certificates verified in the kernel via a formally proved Kronecker-substitution evaluator (`PolyExpr.checkKron` and `PolyExpr.eval_nonneg_of_checkKron`, lines 10319–10900).

7. **Section 7 — Main Theorem** ([`Solution.lean#L16667-L16728`](./Solution.lean#L16667-L16728)):
   Combines Sections 1, 3, 4, and 6 inside strong induction on `P.natDegree` to prove `brenti_problem_2_10`.

## Verification

Full official check (`423.64 s`, exit code `0`):

```powershell
python -X utf8 tools/lean_check.py Solution.lean
```

Output:

```text
[PASS] Solution.lean
   - axiom audit passed on 2577 declarations: only propext, Classical.choice, Quot.sound

1/1 Lean file(s) passed.
```

Additional static, theorem-signature, and numerical Kruskal–Katona prefix checks (`python -X utf8 verify.py --fast`) also pass with exit code `0`.
