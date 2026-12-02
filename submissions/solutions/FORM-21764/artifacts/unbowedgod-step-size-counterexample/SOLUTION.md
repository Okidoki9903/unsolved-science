# FORM-21764: the strong convergence theorems of the source are false as stated

**Claim type: reduction.** This refutes the published statements on which the source bases its answer to Moudafi's open question.
It does not settle Moudafi's question, which is open-ended and lives in a paper the source cites.

## The text, verbatim

Source: S. Chang, L. Wang, Y. K. Tang, G. Wang, *Moudafi's open question and simultaneous iterative algorithm for general split
equality variational inclusion problems and general split equality optimization problems*, Fixed Point Theory Appl. 2014:215
(doi:10.1186/1687-1812-2014-215, open access).

p. 2:

> Moudafi's Open Question 1.1. Is there any strong convergence theorem of an alternating algorithm for the split equality
> feasibility problem (1.3) in real Hilbert spaces?

Theorem 3.3 (pp. 9–10), for the iteration (3.1)′

> x_{n+1} = α_n x_n + β_n f₁(x_n) + Σ_i γ_{n,i} J_{μ_i}^{U_i}(x_n − λ_{n,i} A*(Ax_n − By_n)),
> y_{n+1} = α_n y_n + β_n f₂(y_n) + Σ_i γ_{n,i} J_{μ_i}^{K_i}(y_n + λ_{n,i} B*(Ax_n − By_n)):

> If the solution set Ω of (GSEVIP) (1.5) is nonempty and the following conditions are satisfied: (i) α_n + β_n + Σ γ_{n,i} = 1,
> for each n ≥ 0; (ii) lim β_n = 0, and Σ β_n = ∞; (iii) lim inf α_n γ_{n,i} > 0 for each i ≥ 1; (iv) {λ_{n,i}} ⊂ (0, 2/L) for
> each i ≥ 1, where L = ‖G‖², then the sequence {w_n} converges strongly to w* = P_Ω f(w*), which is a solution of (GSEVIP) (1.5).

Corollary 4.2 (pp. 14–15) is the case of one pair of metric projections P_C, P_Q, with (iv) {λ_n} ⊂ (0, 2/L). Remark 4.3 (p. 15):

> Since the simultaneous iterative sequence {(x_n, y_n)} (4.4) converges strongly to a solution of (SEFP) (1.3). Therefore it
> provides an affirmative answer to Moudafi's open question 1.1 [11].

Condition (iv) has no positive lower bound on the step sizes.

## What is proved (Lean, `StepSizeCounterexample.lean`)

1. `theorem33_false`: the statement of Theorem 3.3 is false for H₁ = H₂ = H₃ = H, for **every** nontrivial real Hilbert space H
   (finite- or infinite-dimensional).
2. `corollary42_false`: the same for Corollary 4.2, the statement used for Moudafi's question.
3. `iteration_fails`: the failure is not caused by special parameters. For all α_n, β_n, γ_n ≥ 0 with α_n + β_n + γ_n = 1 and
   Σβ_n = ∞, all 0 ≤ λ_n ≤ Mβ_n, every u ≠ 0 and every starting point, the iteration (4.4) with A = B = I, C = Q = H, f₁ ≡ u,
   f₂ ≡ 0 does not converge to a solution. So no strengthening of (i)–(iii) alone repairs the statement as long as λ_n = O(β_n)
   is allowed.

The counterexample for 1 and 2: A = B = I, U_i = K_i = {0} (resp. C = Q = H), f₁ ≡ u ≠ 0, f₂ ≡ 0, β_n = 1/(n+2),
α_n = (1 − β_n)/2, γ_{n,i} = (1 − β_n)/2 · 2^{−i} (i ≥ 1), λ_{n,i} = β_n, start (0, 0). Here ‖G‖² ≤ 2, so 0 < λ_n < 1 ≤ 2/L.

## Proof idea

The solutions are the pairs with x = y. The gap d_n = x_n − y_n satisfies d_{n+1} = (1 − β_n − 2γ_nλ_n) d_n + β_n u. If d_n → 0, then
s_n = ⟨d_n, u⟩ → 0 and s_{n+1} − s_n ≥ β_n‖u‖²/2 for large n because γ_nλ_n ≤ Mβ_n; summing contradicts Σβ_n = ∞.
Numerically, for H = ℝ, u = 1, λ_n = β_n/2 and 10⁶ steps from (3, −2): x_n − y_n ≈ 0.6667.

## Where the printed proof fails

Page 12 passes to a subsequence with "λ_{n_k,i} → λ_i ∈ (0, 2/L)". Condition (iv) only gives a limit in [0, 2/L]. If the limit is 0,
then (3.11), ‖w_n − J(I − λ_{n,i}G*G)w_n‖ → 0, carries no information about Gw_n.

## Correspondence of definitions

| Lean | source |
|---|---|
| `IsMaxMonotone`, `IsResolvent` | set-valued maximal monotone mapping; J = (I + μU)^{-1} |
| `IsMetricProj`, `IsContr k` | metric projection; k-contractive with k ∈ (0, 1) |
| `G A B` | G = [A, −B] on the Hilbert-space product (`WithLp 2`), so `‖G A B‖ ^ 2` is L |
| `A.adjoint` | A* |
| `HasSum (γ n) (1 - α n - β n)` | condition (i) |
| `¬ Summable β` with β ≥ 0 | Σβ_n = ∞ |
| `∃ c > 0, ∀ᶠ n, c ≤ α n * γ n i` | condition (iii), lim inf α_nγ_{n,i} > 0 |
| `Theorem33`, `Corollary42` | the two statements, with all hypotheses |

Both statements are formalized with a **weaker conclusion** than printed (convergence to some solution instead of to P_Ω f(w*)), so
refuting them refutes the printed ones. The index i starts at 0 in Lean and at 1 in the source.

Not formalized: Theorem 4.1 and the later corollaries. Theorem 4.1 has the same condition (iv) and is refuted by the same example
with h_i = g_i = 0, whose subdifferentials are {0}.

## Prior art

Searches (2026-12-01): Crossref record of the DOI (no update or correction listed) and a Crossref query for a corrigendum; web
searches for a corrigendum, counterexample, gap or remark concerning this theorem. Nothing was found. Two later papers that cite
it were opened: J. Inequal. Appl. 2024 (doi:10.1186/s13660-024-03118-0) says "Chang et al. [37] proved a strong convergence theorem
for GSEMVIP", and J. Inequal. Appl. 2025 (doi:10.1186/s13660-025-03419-y) mentions the work without restating the theorem. Step sizes bounded
away from 0 and 2/L are the usual assumption in this literature. Other citing papers were not read, so an earlier remark may exist.

## Scope and what stays open

Nothing is proved here about the repaired statement with 0 < lim inf λ_n ≤ lim sup λ_n < 2/L, nor about Moudafi's question.
