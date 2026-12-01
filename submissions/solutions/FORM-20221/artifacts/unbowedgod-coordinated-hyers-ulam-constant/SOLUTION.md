# The best Hyers-Ulam constant for two-dimensional convexity is infinite

## Target

W. Afzal, D. Breaz, M. Abbas, L.-I. Cotîrlă, Z. A. Khan, E. Rapeanu, Mathematics 12 (2024), 1238, the source
of FORM-20221, Section 6 ("Open Problem and Future Recommendations"). After recalling that an ε-convex
function on a convex subset of ℝⁿ is within K_n·ε of a convex one (Hyers-Ulam, K_n = min(P_n, Q_n)), the paper
defines two-dimensional approximate convexity and asks:

> what are the best optimal constants P_n and Q_n for this two-dimensional approximate convexity?

## Reading of the definition

In the paper's displays (Definition 4, and Section 6 with "+ ε") the letters of the weights and of the points
are interchanged on the right-hand side. Remark 2 identifies the notion as Dragomir's inequality (2.1), that is

    F(r x + (1-r) x', s y + (1-s) y')
      ≤ r s F(x, y) + r(1-s) F(x, y') + (1-r) s F(x', y) + (1-r)(1-s) F(x', y') + ε

for x, x' ∈ I, y, y' ∈ J, r, s ∈ [0, 1]. This is the inequality formalised (`ApproxCoordConvex`). With ε = 0
it says exactly that all partial functions are convex (`coordConvex_iff`).

## Prior art

For ordinary ε-convexity in ℝⁿ: Hyers-Ulam 1952, Green 1952, Cholewa 1984, Laczkovich 1999; sharp constants by
Dilworth, Howard and Roberts. In infinite dimensions no constant exists (Casini and Papini). None of these treats
separate (coordinated) convexity. Searches on 2026-11-30 found no answer; the 17 works that OpenAlex lists as citing
the source were checked by title only. The configuration used is the classical "T4" (Tartar square) of the theory of separately convex and
rank-one convex functions; its use here for stability constants appears to be new.

## Result

**There is no constant: the best constant is +∞**, for every non-degenerate rectangle and more generally for
every product Ω₁ × Ω₂ of convex sets with at least two points each, in arbitrary real vector spaces (so also for
ℝⁿ × ℝᵐ, n, m ≥ 1, whichever way the index n is meant).

| declaration (`CoordinatedHyersUlam.lean`, namespace `CoordHU`) | content |
|---|---|
| `no_approximant` | for every ε > 0 and every K some ε-approximately coordinated convex F on Ω₁ × Ω₂ is not within K of any coordinated convex G |
| `no_hyersUlamConst` | no real K is a Hyers-Ulam constant |
| `bestConst_eq_top` | the infimum of the admissible constants is `⊤` |
| `bestConst_rectangle` | the case of the paper: [a, b] × [c, d] with a < b, c < d |
| `bestConst_Rn` | the case ℝⁿ × ℝᵐ |
| `Phi_approx`, `Phi_continuous`, `plane_no_approximant` | on ℝ² one continuous, 2-approximately coordinated convex function is at infinite distance from every coordinated convex function |
| `coordConvex_iff` | sanity check of the definition |

## Proof

Write t⁺ = max(t, 0) and put

    Φ(x, y) = 4[(1-x)⁺(-y)⁺ + (x-1)⁺(1-y)⁺ + x⁺(y-1)⁺ + (-x)⁺y⁺] - dist(x, [0,1]) - dist(y, [0,1]).

1. *Φ is 2-approximately coordinated convex on ℝ².* Fix y. If y ≤ 1/2 then (1-y)⁺ ≥ 1/2, and
   -(-x)⁺ = x - (x-1)⁺ - (x⁺ - (x-1)⁺) with 0 ≤ x⁺ - (x-1)⁺ ≤ 1 turns Φ(·, y) into a convex function minus a
   function with values in [0, 1]. If y ≥ 1/2, reflect x ↦ 1-x. The same works for the columns (`core`, `core'`).
   So every partial function satisfies Jensen's inequality up to 1, and the four-point inequality holds up to 2.
2. *Lower bound.* Φ vanishes at J₁ = (0,0), J₂ = (1,0), J₃ = (1,1), J₄ = (0,1), and Φ = -N at A₁ = (-N, 0),
   A₂ = (1, -N), A₃ = (1+N, 1), A₄ = (0, 1+N). With t = N/(N+1), J_i = t J_{i+1} + (1-t) A_i, each time along a
   line parallel to an axis. If G is coordinated convex, G(J_i) ≤ t G(J_{i+1}) + (1-t) G(A_i); summing over the
   cycle, Σ G(J_i) ≤ Σ G(A_i). If |Φ - G| ≤ K this gives -4K ≤ -4N + 4K, so K ≥ N/2 (`gap`).
3. *Transfer.* Only the square [-N, 1+N]² is used. An affine change of variables in each factor carries it into
   any product of non-degenerate convex sets, and multiplying by ε/2 gives any ε > 0.

## Scope

The answer is to the question as posed, for real-valued functions: no finite optimal constant exists. The paper's
Proposition 2, which assumes a two-sided inequality |...| ≤ ε, is a different statement and is not used or
contradicted here.

## Check

    python tools/lean_check.py submissions/solutions/FORM-20221/artifacts/unbowedgod-coordinated-hyers-ulam-constant/CoordinatedHyersUlam.lean
