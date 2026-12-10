# FORM-21731: two geometric sequences in one group topology

Claimed type: **reduction**. The general question is answered without hypotheses. The second question
is answered only conditionally on a published theorem that is not in Mathlib.

## Source and verbatim questions

N. Murase and H. Ohta, *Group topologies on the complex numbers which make certain geometric sequences
converge*, RIMS Kokyuroku 1107 (1999), 4-9.
https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1107-2.pdf

The question behind the title (one sequence z^n, |z| > 1) is settled by the paper itself (Theorem 1). What
it leaves open is Remark 2, page 8:

> Remark 2. It is open whether, for every two z_1, z_2 in C with |z_i| > 1 and z_1 ≠ z_2 (i = 1, 2), there is
> a metrizable group topology τ on (C, +) such that τ is coarser than the Euclidean topology and both
> {z_1^n : n ∈ N} and {z_2^n : n ∈ N} converge to 0 in (C, +, τ). In particular, the following question
> asked by Hattori [2] still remains open: Does there exist a metrizable group topology τ on (R, +) such
> that τ is coarser than the Euclidean topology and both {2^n : n ∈ N} and {3^n : n ∈ N} converge to 0 in
> the topological group (R, +, τ)?

(The text layer of the scan is out of order; symbols are transcribed in reading order.)

## Results

**Question 1 (general pairs): no.** Lean theorem, no hypotheses:

    theorem remark2_answer :
        ¬ ∀ z₁ z₂ : ℂ, 1 < ‖z₁‖ → 1 < ‖z₂‖ → z₁ ≠ z₂ → Joint z₁ z₂

In fact, for every z₁ with |z₁| > 1 the set of z₂ for which not even a Hausdorff group topology coarser than
the Euclidean one works is comeager in {|z₂| > 1} (`residual_bad_complex`), and the same holds over R
(`residual_bad_real`). `exists_bad_near` gives such z₂ ≠ z₁ in every ball around every w with |w| > 1.

**Question 2 (2^n and 3^n on R): yes, conditional on the S-unit theorem.**

    theorem hattori_two_three (h : SUnitEquationTheorem) : Joint (2 : ℝ) (3 : ℝ)

More generally `joint_int_of_sUnit` covers all integers a, b with |a|, |b| ≥ 2, over R and C.
`SUnitEquationTheorem` is the statement that for a finite set S of primes and M ≠ 0 the equation
x_1 + ... + x_n = M has finitely many solutions in S-units of Q without vanishing subsums. Skresanov quotes
it from Evertse and Győry, *Unit Equations in Diophantine Number Theory*, Corollary 6.1.2. It is not proved
here, and I read the corollary only as quoted by Skresanov.

**Unconditional positive examples.** `joint_of_common_factor`: integers a, b with a common divisor d ≥ 2.
`joint_two_four` is the pair 2, 4 over C, so the property is satisfiable.

## Proof in words

*Question 1.* If z₂^(l_j) − z₁^(k_j) → 1 in the Euclidean sense with k_j, l_j → ∞, then in any coarser group
topology in which both sequences tend to 0 the same differences tend to 0 and to 1, which contradicts
Hausdorffness. For fixed N the set of z such that |z^l − z₁^k − 1| < 1/(N+1) for some k, l ≥ N is open. It is
dense in {|z| ≥ 1}: given w, choose k so that u = (z₁^k + 1)/w^l stays between two positive bounds as l → ∞;
then z = w exp(log(u)/l) satisfies z^l = z₁^k + 1 and z → w. Apply Baire.

*Question 2.* Write integers as sums of terms ±a^n, ±b^n, give each term a weight that tends to 0 so slowly
that, by the S-unit theorem, a sum of s terms without vanishing subsums and with value at most s in absolute
value has all its weights at least 1/(s+1). Let I_k be the set of sums of total weight at most 2^(-k). Then
I_(k+1) + I_(k+1) ⊆ I_k and nonzero elements of I_k have absolute value tending to infinity with k. Lemma 1 of
the paper (`exists_topology`) gives the topology.

## Definitions against the paper

| Paper | Lean |
|---|---|
| Euclidean topology | `usual E`, the norm topology, named explicitly. `usual_le_iff` spells out `usual E ≤ τ`: every τ-open set is norm-open, i.e. τ is coarser |
| group topology on (C, +) | `@IsTopologicalAddGroup E τ _` |
| metrizable | `@TopologicalSpace.MetrizableSpace E τ` (in `Joint`) |
| z_i^n converges to 0 in τ | `Tendsto (fun n : ℕ => z ^ n) atTop (@nhds E τ 0)` |
| the property asked for | `Joint z₁ z₂` |
| stronger failure proved | `Bad z₁ z₂`: no such topology even among Hausdorff ones; `Bad.not_joint` |
| Lemma 1 of the paper | `exists_topology` (condition (3) there is not needed, since neighbourhood bases at 0 are used) |

`E` is any normed field; the theorems are stated for C and R. The topology variable is always passed
explicitly, so that no comparison can silently become τ ≤ τ.

## Prior art and searches

* S. V. Skresanov, *Group topologies on integers and S-unit equations*, arXiv:1911.11963, Sib. Math. J. 61
  (2020): for a finite set S of primes there is a Hausdorff group topology on Z in which every sequence of
  S-integers tending to infinity in absolute value converges to 0. This already makes 2^n and 3^n converge
  together on Z. It states that the topology built there is not metrizable and does not treat R or Hattori's
  question. The conditional result here uses the same number-theoretic input and is a small step from it
  together with Lemma 1 of Murase and Ohta. It is not claimed as a new idea.
* M. Higasikawa, RIMS Kokyuroku 1248 (2002), 75-79 and 1319 (2003), 61-65: unit equations applied to the
  topologies determined by 2^n and by 3^n separately (the intersection of the two convergences).
* Y. Hattori, Math. Slovaca 48 (1998), 373-376 (2^n on R); J. W. Short, arXiv:math/0606137 (weakened
  topologies on R^n, read in part); E. Martín-Peinador and T. C. Stevens, Topology Appl. 192 (2015), 169-175
  (abstract only). In what I read of these, neither the general two-sequence question nor an answer appears.
* Not read: Murase and Ohta, Math. Japonica 50 (1999) 421-425 (zbMATH summary read: the one-sequence theorem) and
  Sci. Math. 2 (1999) 129-132. Both are cited by the Kokyuroku paper, whose Remark 2 calls the questions open.
  T. C. Stevens, Trans. AMS 276 (1983) was not read either. The monograph of Protasov and Zelenyuk (1999) was not available.
* Searches: OpenAlex citations of the Kokyuroku paper (0), of the Math. Japonica paper (1, the Kokyuroku paper),
  of Hattori's paper (0); OpenAlex title and text searches for "group topologies on the complex numbers",
  "metrizable group topology real line", "weakened topologies Lie groups", "unit equations group topologies";
  zbMATH records and author lists of Ohta and Hattori; arXiv searches for "T-sequence" with "group topology",
  "geometric progressions" with "group topology"; web searches for the two-sequence question and for a negative
  answer. No earlier answer to Question 1 was found.

## Scope and what stays open

* Question 1 is answered in full. The exceptional z₂ are found by Baire category and are not explicit.
* Question 2 is answered modulo the S-unit theorem, which is not formalized here.
* Not covered: which pairs (z₁, z₂) work. Nothing is claimed for algebraic pairs other than integers.
