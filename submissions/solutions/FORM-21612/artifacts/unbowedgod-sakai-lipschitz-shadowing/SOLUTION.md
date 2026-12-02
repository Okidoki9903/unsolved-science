# Sakai's problem on Lipschitz shadowing: the answer is yes

Problem ID: FORM-21612. Lean file: `LipschitzShadowing.lean` (Lean 4.36.0, Mathlib).

## The question

K. Sakai, *Shadowing properties of hyperbolic homeomorphisms*, RIMS Kokyuroku 1107 (1999), 16-23
(in Japanese), <https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1107-4.pdf>.

The paper poses exactly one problem, on p. 18 (the line that begins with 問題):

> **問題.** (X, d) をコンパクト距離空間とする. 位相同相写像 f : X → X が擬軌道尾行性をもてば, ある同値な距離 D が
> 存在して f : (X, D) → (X, D) はリプシッツ擬軌道尾行性をもつか？
>
> 我々の定理はこの問題に対する部分的な結果である.

Translation: "Problem. Let (X, d) be a compact metric space. If a homeomorphism f : X → X has the
shadowing property, is there an equivalent metric D such that f : (X, D) → (X, D) has the Lipschitz
shadowing property? Our theorem is a partial result towards this problem."

The theorem of the paper (p. 16, credited to [11]) answers the question when f is expansive.

The definitions are on p. 16. A δ-pseudo-orbit is a sequence {x_i}, i ∈ Z, with
d(f(x_i), x_{i+1}) < δ for all i. The map f has the shadowing property when for every ε > 0 there is
δ > 0 such that every δ-pseudo-orbit has a point y with d(f^i(y), x_i) < ε for all i ∈ Z. The map f has
the Lipschitz shadowing property when there are L > 0 and ε₀ > 0 such that every ε-pseudo-orbit with
0 < ε ≤ ε₀ has a point y with d(f^i(y), x_i) < Lε for all i ∈ Z.

"Equivalent" means "induces the same topology". Two places in the paper fix this reading. Page 16
says that shadowing is a topological property: it stays true for a metric d' equivalent to d, although
the constants may change. Example 2 (p. 17) takes D(x, y) = d(h(x), h(y)) for a homeomorphism h of the
circle, calls it equivalent to d, and uses it to give Lipschitz shadowing to a map that does not have it
for d. Bi-Lipschitz equivalence would make that impossible.

## The answer

**Yes, for every homeomorphism with the shadowing property. Expansiveness is not needed.**

```lean
theorem sakai_problem [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X)
    (hf : HasShadowing (dist : X → X → ℝ) f.toEquiv) :
    ∃ D : X → X → ℝ, IsCompatibleMetric D ∧ HasLipschitzShadowing D f.toEquiv
```

`strong_answer` gives more. For every L > 1 the metric D can be chosen so that the Lipschitz
shadowing constant is L, so that f and f⁻¹ are L-Lipschitz for D, and so that D = φ(d) for one
nondecreasing subadditive function φ.

`hasShadowing_iff` adds the converse: f has the shadowing property if and only if it has the Lipschitz
shadowing property for some equivalent metric. This is Sakai's theorem of p. 16 with the word
"expansive" removed.

## Proof

Fix q with 0 < q < 1. By the shadowing property and the uniform continuity of f and f⁻¹, choose
radii r₀ = 1, r₁, r₂, ... with r_{n+1} ≤ q r_n such that

* every r_{n+1}-pseudo-orbit is traced within r_n, and
* points at distance < r_{n+1} have images under f and under f⁻¹ at distance < r_n.

Put φ(t) = sup_n qⁿ min(1, t / r_n) and D(x, y) = φ(d(x, y)). Each min(1, d / r_n) is a metric, so D
is a metric. The radii give two estimates:

* t ≥ r_n implies φ(t) ≥ qⁿ (look at the n-th term);
* t ≤ r_n implies φ(t) ≤ qⁿ (a term with k ≥ n is at most q^k ≤ qⁿ; a term with k < n is at most
  q^k r_n / r_k ≤ q^k q^{n-k} = qⁿ).

So D and d have the same topology. Let 0 < ε ≤ q and take n ≥ 0 with q^{n+2} < ε ≤ q^{n+1}. If {x_i} is
an ε-pseudo-orbit for D, then it is an r_{n+1}-pseudo-orbit for d, so some y traces it within r_n for d,
hence within qⁿ < q⁻² ε for D. This is Lipschitz shadowing with L = q⁻², and q⁻² can be any number > 1.
The same computation shows that f and f⁻¹ are L-Lipschitz for D.

## Lean definitions against the paper

| Paper, p. 16 | Lean |
| --- | --- |
| homeomorphism f of a compact metric space (X, d) | `[MetricSpace X] [CompactSpace X] (f : X ≃ₜ X)` |
| δ-pseudo-orbit, indexed by Z, strict inequality | `IsPseudoOrbit` |
| d(f^i(y), x_i) < ε for all i ∈ Z | `IsTracedBy`, with `f ^ i` the integer power in the permutation group |
| shadowing property | `HasShadowing` |
| Lipschitz shadowing property (L > 0, ε₀ > 0, 0 < ε ≤ ε₀) | `HasLipschitzShadowing`; `HasLipschitzShadowingWith` for a given L |
| equivalent metric D | `IsCompatibleMetric D`: D is the distance of a `MetricSpace` structure whose topology equals the given one |
| expansive | `IsExpansive` (used only in the example) |

Checks inside the file:

* The hypothesis is not vacuous and is not limited to the case already known.
  `odometer_shadowing_not_expansive` proves that the odometer x ↦ x + 1 on the 2-adic integers has the
  shadowing property and is not expansive.
* By `hasShadowing_iff`, the conclusion holds only for maps that have the shadowing property, so it is
  not trivially true.
* All theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Prior art and searches (1 December 2026)

* The question is restated, with no answer cited, by N. Kawaguchi, *Contractive shadowing property of dynamical
  systems*, arXiv:2311.02882 (2023; Qual. Theory Dyn. Syst. 2024), p. 1: "Moreover, it is questioned in
  [10] whether every homeomorphism f : X → X with the shadowing property satisfies the Lipschitz shadowing
  property with respect to an equivalent metric D to d." There [10] is the RIMS paper.
* Known special cases. Expansive homeomorphisms: Sakai, Topology Appl. 112 (2001) 229-243, as reported
  by the RIMS paper and the zbMATH review; Lee and Sakai, DCDS 13 (2005) 533-539, as reported by
  arXiv:2311.02882. Positively expansive maps: Sakai, Topology Appl. 131 (2003) 15-31, as reported by
  arXiv:2311.02882 and arXiv:2603.03200. Equicontinuous homeomorphisms of totally disconnected compact
  spaces: arXiv:2311.02882, Example 5.6. The full texts of the 2001, 2003 and 2005 papers were not
  available to us. The 2023 paper cites all three and still presents the general case as a question.
* Constants. Theorem 1.4 of arXiv:2311.02882 states that a homeomorphism with Lipschitz shadowing
  constant L < 1 forces X to be finite (its convention uses non-strict inequalities and indices i ≥ 0).
  We did not check that proof and do not use it.
* The papers that Semantic Scholar lists as citing the 2001 paper (27), the 2003 paper (91) and the 2005
  paper (80) were screened by title. The texts of arXiv 2603.03200, 2609.14276, 2606.14435, 2006.11224,
  1701.00337, 1606.07401, 1405.7401, 1902.07578, 1510.03074, 2502.08315, 2507.04744, 2504.00171, 1801.08775,
  2309.13290, 2503.18624 and 2611.24716 were searched by keyword ("Lipschitz shadowing", with "equivalent
  metric" or "compatible metric"). The arXiv listing for "Lipschitz shadowing", the arXiv list of
  Kawaguchi's papers, zbMATH and several web searches were also checked. No answer to the question was found.
* Remetrization along a fast sequence of neighbourhoods is a standard idea (Frink 1937 is reference [2] of
  the RIMS paper). The proof is short, and we cannot exclude that the remark exists in a place the searches
  did not reach.

## Scope

The theorem answers the one problem that the paper poses, for all compact metric spaces and all
homeomorphisms. It does not say that the given metric d has Lipschitz shadowing: Example 1 of the paper
shows that this can fail. The borderline constant L = 1 is not treated.

Reading note: pages 16-18 of the scan were read line by line. Pages 19-23 (the proof of the theorem in
the expansive case and the references) were read for further questions, and they contain none.
