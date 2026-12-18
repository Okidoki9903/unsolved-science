# PHYS-20234: Hildebrand's Conjecture S and Problem 1 are proved, Conjecture G is refuted

Source: R. Hildebrand, *An open problem of optimal control theory*, J. Math. Sci. (N.Y.) 121 (2004) 2178-2220, doi:10.1023/B:JOTH.0000023086.45164.f9. Russian text: Itogi Nauki i Tekhniki, Ser. Sovrem. Mat. Pril. Temat. Obz. 110 (2006) 197-264, https://www.mathnet.ru/eng/into143. Only the Russian text was available in full. All quotations and page numbers are from it. The English text is behind a paywall and was not compared word by word.

## Why this is filed as a reduction and not as a solution

The introduction (p. 200) describes the motivating open question informally: there is no algorithm that decides whether all periodic orbits of the Fuller-type system (2) have been found, and the paper looks for "an approach to this open question". That question is **not** settled here. The paper states three precise questions on the way: Conjecture G, Conjecture S and Problem 1. All three are settled here. S and Problem 1 have the expected answer. G is false.

## The questions, verbatim

Conjecture G, p. 224:

> Гипотеза G. Производная d^n/dx^n (Σ_{i=0}^{s-1} f_i(x)) имеет в точности n − 1 вещественных корней для произвольного фиксированного набора переменных h_j ∈ (0, 1), j = 1, ..., s. Знак производной d^{n−1}/dx^{n−1} (Σ f_i(x)) чередуется на этих корнях. В точности [(n−1)/2] нулей лежат на положительной полуоси. Для n = 2d и σ = (−1)^{d−1} имеется в точности [d/2] положительных корней d^n/dx^n (Σ f_i(x)), в которых d^{n−1}/dx^{n−1} (Σ f_i(x)) отрицательна.

Conjecture S, p. 225:

> Гипотеза S. Для любого фиксированного λ ∈ (0, 1) производная d^n/dx^n ((1−e^{λx})/(1−e^{−x}) + (1−e^{(1−λ)x})/(1−e^{−x}) − 1) имеет в точности n − 1 вещественных нулей. Знак производной d^{n−1}/dx^{n−1} (...) чередуется в этих нулях. В точности [(n−1)/2] нулей лежат на положительной полуоси. Для n = 2d и σ = (−1)^{d−1} существует в точности [d/2] положительных нулей, в которых σ d^{n−1}/dx^{n−1} (...) < 0.

Problem 1, p. 233:

> Задача 1. Показать, что функция Σ_{k=0}^n C_n^k t p_k(t)(1−t)^{n−k}(t^λ λ^{n−k} + t^{1−λ}(1−λ)^{n−k}) − 2t p_n(t) для любых фиксированных λ ∈ (0, 1) и n ≥ 1 имеет в точности [(n−1)/2] нулей на интервале (0, 1).

**Misprint in the printed S.** The exponents e^{λx}, e^{(1−λ)x} must read e^{−λx}, e^{−(1−λ)x}. Section 7 says the functions w_s(x;λ) = w_λ(x) + w_{1−λ}(x) − 1 are the subject of Conjecture S, p. 214 defines w_λ(x) = (1−e^{−λx})/(1−e^{−x}), and p. 233 restates the first assertion of S for w_s. The printed formula is false for λ = 1/2, n = 2, although λ = 1/2 is Borisov's theorem (Proposition 4). `printed_formula_fails` proves that its second derivative has no zero at all.

## Theorems (file `FullerConjectures.lean`, namespace `Fuller`)

| Lean name | Content |
|---|---|
| `conjectureS : ConjectureS` | All four assertions of Conjecture S, for every λ ∈ (0,1) and every n ≥ 1 |
| `problem1 : Problem1` | Problem 1 in the form printed on p. 233, for every λ ∈ (0,1) and n ≥ 1 |
| `not_conjectureG : ¬ ConjectureG` | Conjecture G is false |
| `fsum_zeros` | For the control sequence 1,2,1,2 and h = (7/10, 1/10, 1/10, 1/10), **all** positive weights m_1, m_2, all σ and all n ≥ 4: at least n + 3 real zeros |
| `conjectureG_fails_on_24` | Same failure for parameters that satisfy the affine conditions S_j = m_j/(m_1+m_2) of system (24) (weights 8 and 2), for n = 2d, σ = (−1)^{d−1}, every d ≥ 2 |
| `conjectureG_two_chains` | Conjecture G is true for every 2-chain: any number of controls, any weights, any n ≥ 1 |
| `printed_formula_fails` | The misprint, see above |

## Definitions, compared with the paper

| Lean | Paper |
|---|---|
| `w lam x` | w_λ(x), p. 214, with w_λ(0) = λ from (17) |
| `ws lam x` | w_s(x;λ) = w_λ(x) + w_{1−λ}(x) − 1, p. 230 |
| `u m σ k i` | entry u_k of the control u^i: σ off the diagonal, −σ(m−m_i)/m_i on it, p. 207 |
| `f m σ ctl h i x` | f_i(x) = Σ_{j=1}^s v_i u^{ι_{i+j}} e^{−(h_{i+1}+…+h_{i+j−1})x} (1−e^{−h_{i+j}x})/(1−e^{−x}), p. 212, where v_i picks the difference of the entries ι_i and ι_{i+1}. Indices are in `ZMod s`. Lean's summation index is j − 1 |
| `v_u` | check that v_i u^{ι_j} has the three values displayed on p. 213 |
| `fsum` | Σ_{i=0}^{s−1} f_i |
| `ZerosClaim f n` | the first three sentences of G and S: the zeros of the n-th derivative are exactly x_0 < … < x_{n−2}, the (n−1)-st derivative has opposite signs at neighbouring zeros, exactly [(n−1)/2] zeros are positive (`encard`, so an infinite set cannot pass) |
| `ConjectureG` | all l, weights m_i > 0, σ = ±1, s > 1, cyclic sequences with ι_i ≠ ι_{i+1} (switching points), h_i ∈ (0,1) with Σ h_i = 1 (p. 212), n ≥ 1 |
| `pE`, `tp` | p_n from (31), t·p_n(t) with p_0 = 1/t (p. 232) |

`dataG` proves that the counterexample satisfies every hypothesis of `ConjectureG`. Example 2 of section 5 is reproved as `fsum_two`.

## Proof

*S, upper bound.* Put t = e^{−x}. Then (−1)^n (1−t)^{n+1} w_s^{(n)} = 2T_n^1 − T_n^λ − T_n^{1−λ}, where T_n^β = Σ_k c_n(k) t^{β+k} with c_{n+1}(k) = (β+k) c_n(k) + (n+2−β−k) c_n(k−1). For β ∈ (0,1) all c_n(0..n) are positive. For β = 1, n ≥ 1 exactly c_n(0..n−1) are positive. Ordered by exponent, the coefficients are negative at λ+k and 1−λ+k, positive at 1, …, n: 2n sign changes. Descartes' rule for real exponents (proved from Rolle's theorem with the twisted derivative F' + βF) bounds the zeros with multiplicity by 2n. The factor (1−t)^{n+1} uses n+1 of them, so n−1 remain. A zero of w_s^{(n)} at x = 0 is counted correctly because the argument follows the order of vanishing at 0.

*S, lower bound and signs.* Rolle's theorem with the limits 0 at ±∞ gives one zero of w_s^{(n+1)} in each interval between neighbouring zeros of w_s^{(n)} and in both unbounded ones. The sign pattern is carried along in the induction (`pattern_step`). The counts on the positive half-axis come from oddness.

*Problem 1.* Identity (30) is proved and t = e^{−x} maps (0,∞) onto (0,1).

*G.* For 1,2,1,2 one has Σ f_i = σ(c_1+c_2)(m/m') [Σ_i w_s(h_i) − w_s(h_1+h_2) − w_s(h_2+h_3)], so the coefficients of the w_s have mixed signs and Descartes' rule allows more zeros. With h = (7/10,1/10,1/10,1/10) the numerator of the 4th derivative is a polynomial in v = e^{−x/10}. Its exact rational values at v = 4/5, 1/2, 1/5, 1/10 have signs +, −, +, −. That gives three positive zeros instead of one, hence seven real zeros instead of three. Rolle's theorem raises the count by one with every derivative.

## Attack on the result

`check_numeric.py` evaluates Σ f_i from formula (16) directly (Cauchy integrals in floating point, no code shared with the proof). It finds the three positive zeros 4.717, 15.256, 18.569 of the 4th derivative for both weight choices, and the predicted counts for S at λ = 0.5, 0.3, 0.05, 0.9, n ≤ 4.

## Prior art and searches (30 November 2026)

* λ = 1/2 of S (equal weights) is Borisov's theorem, Proposition 4 of the paper (Mat. Sb. 187 (1996) no. 12).
* OpenAlex and Semantic Scholar list one citing paper: Hildebrand, *Self-similar trajectories in multi-input systems*, 2006, hal-00397668. Its full text was searched (conjecture, open problem, zeros, number of); it cites the paper once and does not mention the conjectures. Hildebrand, Lokutsievskiy and Zelikin, arXiv:1506.02320, was searched for "conjecture" and for this paper's title, with no match on these conjectures.
* Searches: "Hildebrand open problem of optimal control theory conjecture Fuller proof counterexample", "Fuller problem limit cycles unequal weights Hildebrand conjecture S", "zeros of n-th derivative 1/(coth ax + coth bx)", "bell-shaped function sinh(ax) sinh(bx)/sinh((a+b)x)", "Fuller problem multidimensional control self-similar trajectories" on the web, OpenAlex and arXiv. No proof or counterexample was found.
* **Related later theory.** M. Kwaśnicki, *A new class of bell-shaped functions* (arXiv:1710.11023), and M. Kwaśnicki and T. Simon, *Characterisation of the class of bell-shaped functions* (arXiv:1910.07752), state that they characterise the functions whose n-th derivative changes sign exactly n times. The first assertion of S says that w_s' is of this kind, and it appears to follow from their criterion: a formal computation gives the two-sided Laplace transform of w_s' as a multiple of z cot(πz)/(cos 2πz − cos 2πλ). No source was found that makes this application. The proof here does not use it. The novelty claimed for S is the elementary proof, the remaining assertions and the link to the open question, not the general method.
* Not claimed: that Conjecture G fails for n ≤ 3. A limited numerical scan (chains 1,2,1,2,… of length 4, 6 and 8, denominators up to 10) found no failure below n = 4.

## Scope and what stays open

Open: the description of all periodic orbits of (2), the link between the solutions of (24) and (15) beyond Borisov's case, a correct replacement for Conjecture G for longer chains, and the orders n ≤ 3 of G.
