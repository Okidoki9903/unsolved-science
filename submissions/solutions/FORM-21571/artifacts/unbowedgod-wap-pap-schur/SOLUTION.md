# WAP(ℝ, X) ⊂ PAP(ℝ, X) exactly when X has the Schur property

**FORM-21571.** C. Zhang, J. Liu, *Two unsolved problems on almost periodic type functions*, Appl. Math. Lett. 23 (2010) 1133-1136, [doi:10.1016/j.aml.2010.05.001](https://www.sciencedirect.com/science/article/pii/S0893965910001680) (open archive, full text read). Type claimed: `reduction`.

## What the source asks, verbatim

The paper states that it solves the two problems of its title affirmatively. Theorem 2.4 is Parseval's equality for `WAP(ℝ, H)`, and Corollary 2.5 is "WAP(ℝ,H) ⊂ PAP(ℝ,H). The inclusion is proper", for every complex Hilbert space `H`. It leaves one question open, Remark 2.7(3), page 1136:

> Let X be a Banach space. The following problem still opens: If WAP(ℝ,X) ⊂ PAP(ℝ,X)?

## Status of these questions before this submission

B. Basit and H. Günzler, *Eberlein almost periodic functions that are not pseudo almost periodic*, Int. J. Pure Appl. Math. 71 (2011), [arXiv:1104.1827](https://arxiv.org/abs/1104.1827), give counterexamples in every infinite-dimensional Hilbert space. So Theorem 2.4 and Corollary 2.5 are false as stated, and the answer to Remark 2.7(3) for general `X` is no. They add that the counterexample works for `X = ℓ^p` (1 < p ≤ ∞) and `c₀`, and that the inclusion holds for `X = ℓ¹(M)`. They do not say for which `X` it holds. The yes/no question is therefore already settled, and this submission does not claim it.

The gap in the source is in the proof of Lemma 2.1, which treats `T(f, g) = (f(·), g(·))` as a linear map on the product space ("It is clear that T is bounded linear"). It is sesquilinear. Example 2.6 also contradicts Theorem 2.4: its `f` interpolates an orthonormal sequence linearly, so `‖f(t)‖² ≥ 1/2` for all `t`, while the paper concludes `M(‖f‖²) = 0`.

## Result

**Theorem.** Let `X` be a real or complex Banach space. Every weakly almost periodic `f : ℝ → X` is pseudo almost periodic if and only if `X` has the Schur property (weakly convergent sequences converge in norm).

```lean
theorem wap_subset_pap_iff_schur [CompleteSpace X] :
    (∀ f : ℝ →ᵇ X, IsWAP 𝕜 f → IsPAP f) ↔ Schur 𝕜 X

theorem corollary_2_5_fails {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {e : ℕ → H} (he : Orthonormal ℂ e) :
    ∃ f : ℝ →ᵇ H, IsWAP ℂ f ∧ ¬ IsPAP f
```

So Remark 2.7(3) gets a complete answer, space by space, and all the cases listed by Basit and Günzler are instances of it. The second theorem is the machine-checked refutation of the published Corollary 2.5 for every infinite-dimensional Hilbert space. Nothing is assumed: the proof in Lean includes the decomposition `f = g + φ`, the dichotomy for weakly null sequences and the weak compactness arguments.

## Proof

*Not Schur implies a counterexample* (`exists_wap_not_pap`; `X` need not be complete).

1. Take a bounded weakly null sequence `x_n` with `‖x_n‖ ≥ δ`. Fix a free ultrafilter and let `Big_η(S)` say that some `y` in the dual ball has `Re y(x_k) ≥ η` for all `k ∈ S`. Either for every `η` the set `S` cannot be large for generic choices, and then generic blocks of the `x_k` themselves have at most `N(η)` members that are `≥ η` on any functional (`hasBlocks_of_small`). Or for some `η` generic sets of every size are big. Then iterated weak\* limits realize every sign pattern (`exists_patterns`), and the Rademacher averages `v_l = 2^{-L} Σ_b r_l(b) x_{k_b}` satisfy `‖v_l‖ ≥ η/4` and `‖Σ_{l∈S} v_l‖ ≤ K √|S|` (`hasBlocks_of_big`). Both cases give blocks of any length that are bounded below, uniformly weakly null along the blocks, and have few members large on any one functional.
2. Concatenate dyadic blocks to a sequence `w_n` and let `f` be the sum of tents of height `w_n` at `n` (`tentB`).
3. `R_s f → 0` weakly as `|s| → ∞` (`tr_weakly_null`). If `|Φ(R_{s_m} f)| ≥ ε`, consider `u_m(t, y) = |y(f(t + s_m))|` on `ℝ × ball(X*)`. Along any ultrafilter on that set only finitely many `u_m` stay `≥ ε'`: if `t` stays bounded this is weak nullness of `f` at infinity, and if `|t| → ∞` a window meets at most two blocks and step 1 bounds the number. A Mazur-type lemma (`exists_small_convex`: Hahn-Banach, Riesz-Markov on the space of ultrafilters, dominated convergence) gives convex combinations of the `u_m` that are uniformly small, which contradicts `|Φ(R_{s_m} f)| ≥ ε`. Since the translates are norm continuous, the orbit together with `0` is weakly compact, so `f ∈ WAP`.
4. `f ∉ PAP` (`tentB_not_pap`): `‖f(t)‖ + ‖f(t + 1/2)‖ ≥ δ` for `t ≥ 1`, so `M(‖f‖) = 0` fails. If `f = g + φ` then `M(|y∘g|) = 0` for every functional `y`, so `g = 0`.

*Schur implies the inclusion* (`pap_of_schur`).

5. Decomposition (`exists_ap_part`, a one-vector Jacobs-de Leeuw-Glicksberg theorem). In the weak closure of the rational translates of `f` take a minimal closed invariant set `M` (Zorn). Ultrafilter limits of translations act on `M` as commuting, weakly continuous, invertible norm isometries, transitively. Pick `g ∈ M` with `R_q f − R_q g → 0` weakly along an ultrafilter. By the Baire category theorem `M` has a nonempty weakly open subset of small norm diameter, and its translates cover `M`. So the orbit of `g` is norm totally bounded, and `g ∈ AP`.
6. The range of `φ = f − g` is totally bounded: the range of `f` lies in a weakly compact set and `X` is Schur (`schur_totallyBounded`). An Eberlein-Šmulian argument (`exists_weak_seq`) gives a sequence with `R_{s_m} φ → 0` weakly. The Mazur-type lemma then gives `M(|y∘φ|) = 0` for each functional, and finitely many functionals control `‖φ‖` up to `ε`.

## Definitions, compared with the paper (Section 1)

| Paper | Lean |
|---|---|
| `C(ℝ,X)`: bounded continuous functions, supremum norm | `ℝ →ᵇ X` |
| `R_s f(t) = f(t + s)` | `tr s f` |
| almost periodic: `{R_s f}` relatively compact in `C(ℝ,X)` | `IsAP f`: `IsCompact (closure (range fun s => tr s f))` |
| weakly almost periodic: `{R_s f}` weakly relatively compact | `IsWAP 𝕜 f`: the same in Mathlib's `WeakSpace 𝕜 (ℝ →ᵇ X)` |
| `M(h) = lim (1/2T) ∫_{-T}^{T} h` | `MeanZero h`: that limit is `0` |
| `PAP₀ = {φ : M(‖φ‖) = 0}`, `PAP = AP + PAP₀` | `IsPAP0`, `IsPAP` |
| Schur property | `Schur 𝕜 X`: if `y(x_n) → y(a)` for all `y ∈ X*` then `x_n → a` in norm |

`𝕜` is any `RCLike` field, so real and complex spaces are covered. Non-vacuity: `scalar_case` (`WAP(ℝ) ⊂ PAP(ℝ)`, through `schur_scalar`) and `corollary_2_5_fails_l2` (a concrete space where the inclusion fails).

## Prior art and searches

- OpenAlex counts 6 citations of Zhang-Liu and lists four; the one on this question is Basit-Günzler (read in full). Works citing Basit-Günzler: *Stepanov Eberlein almost periodic functions and applications* (2023) and *Almost Periodic Functions and Integro-Differential-Difference Equations in Locally Convex Spaces* (2026); the full text of neither could be read.
- Full text searched for "Schur" and "pseudo almost": arXiv 1104.1827, 1206.4749, 1808.04833, 2005.13006, and Kreulich, Semigroup Forum 2024 (doi 10.1007/s00233-024-10415-z). None treats the characterization.
- Queries (web and OpenAlex): "weakly almost periodic functions pseudo almost periodic Banach space Schur", "Eberlein weakly almost periodic vector-valued Schur property", "weakly almost periodic flight vectors Schur property pseudo almost periodic inclusion". No earlier statement of the equivalence was found.
- Known ingredients, reproved here: Goldberg-Irwin (1979) for functions with relatively compact range, the de Leeuw-Glicksberg/Ruess-Summers splitting, the Rosenthal/Erdős-Magidor dichotomy for weakly null sequences, Eberlein-Šmulian.

## Scope

A `reduction`, not a `solution`: the source's literal question was answered in the negative by Basit and Günzler in 2011. What is added is the exact class of spaces, and a formal refutation of the published Corollary 2.5. The theorem is for functions on `ℝ`. Parseval's equality (Theorem 2.4) is not formalized; its failure follows from that of Corollary 2.5, which the paper derives from it, and from Basit-Günzler's Example 3.3.
