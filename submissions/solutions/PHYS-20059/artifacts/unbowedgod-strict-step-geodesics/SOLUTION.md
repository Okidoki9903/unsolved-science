# PHYS-20059: three-step (or more) homogeneous geodesics do not reduce to two-step ones

Claim type: **reduction** (refutes one of several open problems of the source, in the source's own
setting of a fixed group `G`; the main open problem, classification of g.o. spaces, is untouched).

## The question

A. Arvanitoyeorgos, *Homogeneous manifolds whose geodesics are orbits. Recent results and some open
problems*, Irish Math. Soc. Bulletin 79 (2017), 5-29, doi:10.33232/bims.0079.5.29, Section 10
"Some open problems", p. 25 (Section 9, p. 14 of arXiv:1706.09618):

> Concerning generalizations of the g.o. property, we have introduced the concept of a two-step
> homogeneous geodesic and two-step g.o. space. We conjecture that a search for three-step (or more)
> homogeneous geodesics reduces to two-step homogeneous geodesics.

The definition it refers to (Section 9, formula (7)):

> geodesics of the form γ(t) = exp(tX) exp(tY) · o, X, Y ∈ g, (7) which we named two-step homogeneous
> geodesics.

Here `M = G/K` is a homogeneous Riemannian manifold and `g` is the Lie algebra of `G`. The same
section lists other problems (complete classification of g.o. spaces in dimension 7 and above,
explicit description of homogeneous geodesics, independence of the coset representation,
pseudo-Riemannian versions). They are not addressed.

## The result

Reading: "reduces" means that every k-step homogeneous geodesic of `G/K`, k ≥ 3, is also a two-step
homogeneous geodesic of `G/K`. This is false for every k ≥ 3. More is true.

Let `G = SU(2)^n = (S³)^n` act on `M = (S³)^n ⊂ H^n` (product of unit 3-spheres with the product
round metric) by

    (p · x)_i = p_i x_i p_{i-1}^{-1},   p_{-1} = 1.

`G` is compact, connected and semisimple and acts by isometries, transitively, with trivial
stabilizer. Its geodesics through `o = (1,…,1)` are `t ↦ (exp(t w_0), …, exp(t w_{n-1}))` with pure
quaternions `w_i`.

* Every one of them is an n-step homogeneous geodesic. The j-th factor is the one-parameter subgroup
  with `p_i = exp(t w_j)` for `i ≥ j` and `p_i = 1` for `i < j`.
* For `w_k = 2^k i` (k even), `w_k = 2^k j` (k odd) the geodesic is not m-step for any `m < n`.

So for n = 3 there is a three-step homogeneous geodesic that is not two-step, and `G/{e}` is a
space all of whose geodesics through `o` are three-step while not all are two-step. Over all compact
connected groups, "k-step reduces to m-step" holds only in the trivial case `k ≤ m`.

Why it cannot be shortened. The product `x_{n-1} ⋯ x_1 x_0` of the components of a point of the
orbit changes under `p ∈ G` by left multiplication by `p_{n-1}`. Along an m-step curve it is
therefore a product of m factors `exp(t u_j)` with pure `u_j`, a trigonometric polynomial with at most
`2^m` frequencies. Along the geodesic above it is
`exp(t w_{n-1}) ⋯ exp(t w_0)`, whose frequencies are all odd integers in `(-2^n, 2^n)`, each with a
nonzero coefficient because consecutive generators anticommute. That is `2^n` frequencies, and
distinct characters are linearly independent.

## Lean

`StepGeodesics.lean` (Lean 4.36.0, Mathlib; axioms only propext, Classical.choice, Quot.sound):

```lean
theorem exists_strict_step_geodesic (n : ℕ) : IsCompactConnected (GG n) ∧
    (∀ v ∈ tangent (GG n) (oo n), ∃ γ, IsGeodesic (GG n) (oo n) γ ∧ γ 0 = oo n ∧ deriv γ 0 = v ∧
      IsStepCurve (GG n) (oo n) n γ) ∧
    ∃ γ, IsGeodesic (GG n) (oo n) γ ∧ IsStepCurve (GG n) (oo n) n γ ∧
      ∀ m < n, ¬ IsStepCurve (GG n) (oo n) m γ

theorem stepReduces_iff (k m : ℕ) : StepReduces k m ↔ k ≤ m

theorem conjecture_false (k : ℕ) (hk : 3 ≤ k) : ¬ StepReduces k 2
```

Correspondence, definition by definition:

| Source | Lean |
| --- | --- |
| homogeneous Riemannian manifold `M = G/K`, `G` compact connected | orbit of `o` under a compact connected group `G` of linear isometries of a Euclidean space `E`, induced metric. This is a subclass of all homogeneous spaces, which makes a counterexample stronger |
| one-parameter subgroup `exp(tX)`, `X ∈ g` | `IsOneParam G φ`: a continuous homomorphism `φ : ℝ → G` (every such homomorphism into a Lie group is `t ↦ exp(tX)`) |
| `γ(t) = exp(tX₁)⋯exp(tX_k)·o` | `IsStepCurve G o k γ` |
| tangent space of the orbit at `x` | `tangent G x`: velocities at 0 of `φ_t x`, `φ` a one-parameter subgroup |
| geodesic | `IsGeodesic`: smooth curve in the orbit with acceleration in `E` normal to the orbit at every time (Gauss formula for a submanifold of Euclidean space) |
| "k-step reduces to m-step" | `StepReduces k m`: for all such `E`, `G`, `o`, every geodesic that is k-step is m-step |

Checks that the statement is not vacuous: `orbit_eq` (the orbit of `o` is exactly the set of vectors
with unit components), `rho_injective` (the action of `(S³)^n` is effective), `tangent_oo` (the
tangent space at `o` consists of all vectors with pure components, so it has dimension 3n),
`isCompactConnected_GG`, `every_geodesic_nstep`.

A small Python check (exact sampling, discrete Fourier transform) of
`exp(t w_{n-1}) ⋯ exp(t w_0)` for n = 2, 3, 4 gave 4, 8, 16 frequencies, the odd integers in
`(-2^n, 2^n)`.

## Prior art and searches

* A. Arvanitoyeorgos, N. P. Souris, *Two-step homogeneous geodesics in homogeneous spaces*,
  arXiv:1611.04325: Definition 2.1 of two-step homogeneous geodesics. Its own open problem (when a
  two-step geodesic is one-step) is a different question.
* N. P. Souris, *Geodesics as deformations of one-parameter subgroups in homogeneous manifolds*,
  arXiv:1811.07876, states that it proves that many metrics have all geodesics of the form
  `exp(tX₁)⋯exp(tX_N)H`. So the existence of N-step geodesics is known. I read its abstract,
  introduction and Section 2 and searched the rest of the text for "fewer", "reduce", "minimal",
  "cannot", "strict", "step": I found no statement that N cannot be lowered and no mention of the
  conjecture. The journal paper (Math. Nachr. 296 (2023), doi:10.1002/mana.202000282) is closed; I saw
  only its abstract, which does not mention the question.
* Follow-ups: arXiv:2109.05915 (two-step geodesics, Finsler), arXiv:2512.05553 (chains of
  subgroups, sub-Riemannian), arXiv:2502.20397: keyword search only, nothing on irreducibility or on
  the conjecture.
* Semantic Scholar lists of papers citing arXiv:1706.09618 (45 entries), arXiv:1611.04325 (13) and the
  2023 paper (7): titles read, none on this question. arXiv API search "homogeneous geodesics" and
  "step" (5 results). Web searches: "three-step homogeneous geodesics", "n-step homogeneous
  geodesics", "conjecture reduces to two-step", "product of three one-parameter subgroups not product
  of two".

No earlier answer was found.

## Scope and what stays open

* The result is relative to the given group `G`, as in formula (7) and as in the source's "G-g.o."
  convention. `M = (S³)^n` is a symmetric space, so with respect to its full isometry group all its
  geodesics are one-step homogeneous. Whether a k-step geodesic with respect to the full connected
  isometry group is always two-step is **not** settled here.
* "Reduces" is informal in the source. Lean refutes the reading "every k-step geodesic is a two-step
  geodesic", and also "a space all of whose geodesics through `o` are three-step has all of them
  two-step" (existence of an n-step geodesic for each initial velocity is in Lean; uniqueness of a
  geodesic with given initial velocity is the classical fact).
* Semisimplicity of `SU(2)^n` is used only as a remark and is not formalized.
* No pseudo-Riemannian statement, no classification result.
