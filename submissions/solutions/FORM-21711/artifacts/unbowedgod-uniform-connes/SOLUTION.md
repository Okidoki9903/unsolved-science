# Uniform approximate Connes amenability equals Connes amenability

**FORM-21711, Question 3.3.** Type claimed: `reduction` (one of the survey's numbered questions, answered in full; the other questions stay open here).

## The question, verbatim

A. Mahmoodi Kebriya, *Solved and unsolved problems in generalized notions of Connes amenability*, J. Linear Topol. Algebra 2 (2013), no. 1, 1-7. Section 3, page 4:

> So, regarding our field, there are two major open questions.
>
> Question 3.2 Are approximate Connes amenability and w\*-approximate Connes amenability the same notion?
>
> Question 3.3 Is the notion of uniform approximate Connes amenability equivalent to Connes amenability?

Text read: Internet Archive copy of the publisher PDF, <http://web.archive.org/web/20220527131042/http://jlta.iauctb.ac.ir/article_514234_4c8d9fa9aaccb6576d0fc86566973078.pdf>.

## Result

**Yes.** For every dual Banach algebra `A`, `A` is uniformly approximately Connes amenable if and only if it is Connes amenable. Lean: `ConnesUniform.uniformlyApprox_iff`.

```lean
theorem uniformlyApprox_iff [CompleteSpace V] (S : DualBanachAlgebra 𝕜 A V) :
    UniformlyApproxConnesAmenable.{u, v, w} S ↔ ConnesAmenable.{u, v, w} S
```

No unit, approximate identity, separability or Arens regularity is assumed. The scalar field is any `RCLike` field, so it covers ℂ.

## Proof

Only one direction needs work. Let `A = (A_*)*` be uniformly approximately Connes amenable, `E = W*` a normal dual bimodule with predual `W`.

1. *Amplify.* `ℓ¹(ℕ, W)` with coordinatewise actions is a Banach bimodule whose dual is `ℓ^∞(ℕ, E)`. It is again normal: a functional `a ↦ x(w·a)` is a norm-convergent series of functionals from `A_*`, and `A_*` is complete (`normal_l1`, `exists_eval_tsum`).
2. *Uniform constant.* There is `K` such that every weak\*-continuous derivation `D : A → E` with `‖D‖ ≤ 1` satisfies `‖D − ad_x‖ ≤ 1/2` for some `x` with `‖x‖ ≤ K`. If not, choose `D_n` failing for `K = n`. Then `(D_n)` is a weak\*-continuous derivation into `ℓ^∞(ℕ, E)`, so it is within `1/2` of some `ad_{(x_n)}` with `(x_n)` bounded. Coordinate `n ≥ sup‖x_k‖` contradicts the choice of `D_n` (`exists_const`).
3. *Iterate.* Apply step 2 (scaled) to `D`, then to `D − ad_{x_0}`, and so on. The remainders are weak\*-continuous derivations (normality) with norms at most `2^{-n}‖D‖`, and `‖x_n‖ ≤ K 2^{-n}‖D‖`. So `D = ad_x` with `x = Σ x_n`.

## Definitions, compared with the paper

| Paper (Section 1 and Definitions 1.1, 2.1) | Lean |
|---|---|
| "A Banach algebra is dual if it is dual as a Banach A-bimodule", `A = (A_*)*` | `DualBanachAlgebra 𝕜 A V`: `A ≃L V*` with `V` complete, multiplication separately weak\*-continuous (equivalent to `V ⊆ A*` being a submodule) |
| dual Banach A-bimodule: "there is a closed submodule E_* of E\* such that E = (E_*)\*" | `Bimodule 𝕜 A W` on the predual `W` (bounded commuting actions), `E = StrongDual 𝕜 W`, actions `dl`, `dr` the adjoints |
| normal: "the module actions of A on E are w\*-continuous" | `Normal S M`: `a ↦ a·x` and `a ↦ x·a` are continuous from the weak\* topology of `A` to `WeakDual 𝕜 W`, for every `x` |
| derivation `D(ab) = D(a)·b + a·D(b)`, bounded | `IsDerivation M D`, `D : A →L[𝕜] E` |
| `ad_x(a) = a·x − x·a` | `Bimodule.ad` |
| Connes amenable: every w\*-continuous derivation into a normal dual Banach A-bimodule is inner | `ConnesAmenable S` |
| uniformly approximately inner: a net with `ad_{x_α} → D` "uniform in a on the unit ball of A" | `∀ ε > 0, ∃ x, ∀ ‖a‖ ≤ 1, ‖D a − ad_x a‖ ≤ ε`; `uniformly_inner_iff_net` proves this equals the net formulation |

Weak\* continuity is stated with real topologies (`TopologicalSpace.induced` from Mathlib's `WeakDual`), not with a hand-made predicate. `wstarCont_iff` derives the predual-vector description from it.

Non-vacuity: `scalar_connesAmenable` (the scalars are Connes amenable) and `null_not_uniformly` (the scalars with zero product are not uniformly approximately Connes amenable), so neither side of the equivalence is trivially true or false.

## Prior art and searches

- The Banach-algebra analogue "uniformly approximately amenable implies amenable" is known (Ghahramani, Loy and Zhang, J. Funct. Anal. 254 (2008); Pirkovskii, Math. Proc. Camb. Phil. Soc. 143 (2007)); the survey cites both and asks for the Connes version.
- Read for an answer, none found (full text searched for "uniform"): arXiv 0908.3566, 1307.6287, 1501.06028, 1706.07088, 1801.03369, 1805.03996, 1807.11556, 2109.00054, 1207.4511, math/0610199, and Mahmoodi, *Connes amenability-like properties*, Studia Math. 220 (2014), and *Bounded approximate Connes amenability of dual Banach algebras*, Bull. Iranian Math. Soc. (2015).
- Web and OpenAlex queries: "uniformly approximately Connes amenable", "uniform approximate Connes amenability", "Connes amenability dual Banach algebras approximate", "pseudo-Connes amenability". OpenAlex lists no work citing the survey.
- Not obtainable in full text: Mahmoodi, *Approximate injectivity of dual Banach algebras* (Bull. Belgian Math. Soc. 20 (2013)). The survey cites it as reference [18] and still lists Question 3.3 as open.

## Scope

Settled: Question 3.3, completely. Not addressed: Questions 3.1, 3.2, 3.4, 4.1-4.3, 5.3, 6.1. The argument is short and uses only completeness and an amplification; it does not touch weak\*-approximate or pointwise (non-uniform) approximation, because there the remainders need not shrink in norm.
