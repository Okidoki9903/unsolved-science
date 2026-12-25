# Ignat's Open Question 2 on recognizing constant functions: yes

## Target

R. Ignat, *On an open problem about how to recognize constant functions*, Houston J. Math. 31 (2005), 285–304
(the source of FORM-20279). Let W be the class of continuous ω : [0,∞) → [0,∞) with ω(0) = 0 and ω(t) > 0 for
t > 0. For a domain Ω ⊆ R^N consider

    (2)   ∬_{Ω×Ω} ω(|f(x)−f(y)| / |x−y|) dx dy / |x−y|^N < ∞.

Ignat proved that ∫_1^∞ ω(t)/t² dt = +∞ is necessary if (2) is to force every measurable f to be constant, and
asked two open questions. Open question 1 (is it sufficient for all measurable f?) was answered in the negative by
Gobbino and Picenni (arXiv:2004.00608; Commun. Contemp. Math. 2022). The other one is

> **Open question 2.** Let ω ∈ W be such that ∫_1^∞ ω(t)/t² dt = +∞. Suppose f is continuous (or even C^{0,α}_loc
> for some 0 < α < 1) and satisfies (2). Is f constant?

Gobbino and Picenni proved "yes" for bounded f that are approximately differentiable a.e. (and for BV), and list the
rest as open: Table 1 has "???" for L^∞ and L¹ under the integral condition, and Section 6 says of the bounded case
that one may "reinforce it by asking also continuity or Hölder continuity (as already suggested in [Ignat])".

## Result

**Theorem.** Let Ω ⊆ R^N be open and connected, ω ∈ W with ∫_1^∞ ω(t)/t² dt = +∞, and f ∈ L¹_loc(Ω). If (2) holds,
then f is constant a.e. in Ω. In particular every continuous f satisfying (2) is constant.

So Open question 2 has a positive answer, without any differentiability or Hölder assumption, and the L^∞ and L¹
rows of Table 1 of Gobbino–Picenni become "yes". (Their counterexample lies in no L^α, α > 0, so some summability is
needed.)

## Proof

**One dimension.** Let f ∈ L¹(0,1) be measurable and not a.e. constant, and suppose (2) holds on (0,1). Put
dΦ = dx dy/|x−y| on (0,1)², q(x,y) = (f(y)−f(x))/(y−x), and let λ = q_#Φ. For 0 < a < b, ω is bounded below on [a,b],
so (2) gives λ([a,b]) < ∞. We show that λ has density at least d/(8μ²) at a.e. large μ. Then
∫ω dλ ≥ (d/8) ∫^∞ ω(μ)/μ² dμ = ∞, against (2).

*Base points.* There are α < β and c₁ < c₂ such that (after replacing f by −f if necessary) S₁ = {x < c₁ : f < α} and
S₂ = {x > c₂ : f > β} have positive measure. Let d = β − α. Almost every x with f(x) > α is a point of density 0 of
S₁, so by dominated convergence (dominating function 2|f − α|)
μ ∫ |S₁ ∩ B(x, (f(x)−α)/μ)| dx → 0 as μ → ∞. By Tonelli there is, for all large μ, a point x₁ ∈ S₁ with
|{x : |x−x₁| < (f(x)−α)/μ}| ≤ d/(8μ). Similarly one finds x₂ ∈ S₂ with |{x : |x−x₂| < (β−f(x))/μ}| ≤ d/(8μ).
Let g(x) = μx − f(x), J = [μx₁−α, μx₂−β] and A = {x ∈ (x₁,x₂) : g(x) ∈ J}. Then |J| = μ(x₂−x₁) − d and
|A| ≥ (x₂−x₁) − d/(4μ), so **μ|A| ≥ |J| + 3d/4**.

*Level sets.* For s ≥ 0 and ε > 0, integrating 2s h ≤ h² + s² for h(t) = |A ∩ g^{-1}[t, t+ε)| gives

    ∬_{A×A} (ε − |g(x)−g(y)|)_+ dx dy ≥ 2sε|A| − s²(|J| + ε).

Take s = ε/μ. With η = d/8, the pairs with |g(x)−g(y)| ≥ (μ−η)|x−y| contribute at most |A| ε²/(μ−η). The other pairs
have η < q < 2μ. Fix δ > 0. Those among them with |q−μ| > δ and |g(x)−g(y)| < ε satisfy |x−y| < ε/δ and contribute at
most (ε²/δ) Φ{η ≤ q ≤ 2μ, |x−y| < ε/δ} = o(ε²). Altogether, for all ε ≤ ε₀(μ,δ),

    (*)   ∬_{|q−μ| ≤ δ} (ε − |g(x)−g(y)|)_+ dx dy ≥ κ ε²,      κ = d/(4μ²).

*Averaging over the scale.* Suppose λ([μ−r, μ+r]) ≤ D r for all r ≤ δ. Write τ = |q−μ|, ρ = |x−y| ≤ 1, so
|g(x)−g(y)| = τρ and dx dy = ρ dΦ. Multiply (*) by ε^{-3} and integrate over ε ∈ (ε₁, ε₀). Since
ρ ∫_{ε₁}^{ε₀} ε^{-3}(ε − τρ)_+ dε ≤ ρ/max(ε₁, τρ) ≤ 1/max(ε₁, τ),

    κ log(ε₀/ε₁) ≤ ∫_{τ ≤ δ} dλ / max(τ, ε₁) ≤ D (1 + log(δ/ε₁)).

Letting ε₁ → 0 gives **D ≥ κ = d/(4μ²)**. By the differentiation theorem for measures, the density of λ exists a.e.;
it is therefore at least d/(8μ²) at a.e. large μ.

**R^N.** Let B(p,2r) ⊆ Ω. With K(h) = ∫ ω(|f(y+h)−f(y)|/|h|) dy over y, y+h ∈ B(p,2r), (2) gives ∫K(h)|h|^{-N}dh < ∞.
For x ∈ B(p,r) and |v| < r put φ_{x,v}(t) = f(x+tv). A translation and a dilation give

    ∫_{|v|<r} ∫_{B(p,r)} [∬_{(0,1)²} ω(|φ(s)−φ(t)|/(|v||s−t|)) ds dt/|s−t|] dx dv ≤ 2 r^N ∫ K(h)|h|^{-N} dh < ∞.

So for a.e. (x,v) the one-dimensional theorem applies to φ_{x,v} with ω(·/|v|), and φ_{x,v} is a.e. constant. Hence
for some s ≠ t, f(x+sv) = f(x+tv) for a.e. (x,v), which makes f a.e. constant near p. Connectedness finishes the proof. ∎

The decisive difference from earlier work is the logarithmic average: it replaces the area formula, so no approximate
differentiability is needed. (Remark 6.1 of Gobbino–Picenni notes that a "limsup" version of their local
expansion/global contraction inequality would suffice for L^∞; the argument above supplies such a version.)

## Lean

`RecognizeConstant.lean` (Lean 4.36.0, Mathlib v4.36.0). The functional is a lower Lebesgue integral with values in
[0,∞] on `EuclideanSpace ℝ (Fin N)`, the divergence condition is `∫⁻ t in Ioi 1, ofReal (ω t / t²) = ∞`.

| Statement | Theorem |
|---|---|
| Open question 2: yes, every N, every open connected Ω | `IgnatConstant.ignat_open_question_two` |
| f ∈ L¹_loc(Ω) | `IgnatConstant.constant_of_locallyIntegrable` |
| f essentially bounded | `IgnatConstant.constant_of_essBounded` |
| One-dimensional theorem | `IgnatConstant.oneD` |
| Estimate (*) / logarithmic averaging | `key_eps` / `key_log` |
| Density of slopes | `slope_density` |
| Reduction to lines | `J_total`, `local_const`, `global_const` |

Check: `python tools/lean_check.py submissions/solutions/FORM-20279/artifacts/unbowedgod-recognize-constant-functions-lean4/RecognizeConstant.lean`
(passes; axioms propext, Classical.choice, Quot.sound only).

## Prior art and scope

* Checked on 2026-11-30: all works listed by OpenAlex as citing Ignat (12) or Gobbino–Picenni (2), and web searches.
  None settles the continuous, L^∞ or L¹ case. We cannot exclude an unindexed note.
* Not addressed: f with only ∫|f|^α < ∞ for some α < 1 (part of Open problem 2 of Gobbino–Picenni), their Open
  problems 1, 4 and 5, and a full necessary and sufficient condition for all measurable f (Ignat's Problem 1).
