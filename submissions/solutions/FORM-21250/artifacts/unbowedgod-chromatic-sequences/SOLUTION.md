# The Frick–Henning conditions do not characterize Δ-chromatic sequences

**FORM-21250.** A. P. Burger, P. J. P. Grobler, I. Nieuwoudt, J. H. van Vuuren, *On an open problem in
defective graph colourings*, Utilitas Mathematica 76 (2008) 65–77.
[Author manuscript](https://www.researchgate.net/publication/260050183_On_an_Open_Problem_in_Defective_Graph_Colourings)
· [Volume listing](https://combinatorialpress.com/um/vol76/)

The text used here is the authors' manuscript dated July 18, 2007 (the journal typesetting was not
available, so section numbers refer to the manuscript).

## The question, verbatim

Theorem 1, §1 (credited to Frick and Henning, 1994):

> If x = (x_i)_{i=0}^∞ is the ∆-chromatic sequence of a graph, then
> (a) x_ℓ = 1 for some ℓ ∈ N, and
> (b) x_j ≤ x_i ≤ x_j ⌈(j + 1)/(i + 1)⌉ if 0 ≤ i < j.

§5, Further work:

> **Question 1** Are the conditions in Theorem 1 sufficient conditions for a sequence of integers to
> be the ∆-chromatic sequence of some graph?

> **Question 2** Is the (4, 4)-basic sequence Ξ the ∆-chromatic sequence of some graph?

> If Question 2 may be answered in the negative, then the answer to Question 1 is of course also “no.”

## Answer

**Question 1: no.** Question 2 is *not* answered here.

Let the (n,r)-basic sequence be x_i = ⌈n / ⌈(i+1)/r⌉⌉ (Definition 1(b) of the paper). For every n ≥ 4
there is an r₀ such that for all r ≥ r₀ the (n,r)-basic sequence satisfies (a) and (b) but is not the
∆-chromatic sequence of any finite graph. For n = 4 one may take r₀ = 276, so

    4 (276 times), 2 (552 times), 1, 1, 1, …

is an explicit counterexample. For comparison, the paper's Theorem 5 realizes every basic sequence with
n ≤ 3, so n = 4 is the first value of n for which large r can fail.

Main Lean statements:

```lean
theorem question1_negative :
    ¬ ∀ x : ℕ → ℕ, (∀ i, 0 < x i) → Conditions x → IsDeltaChromatic x

theorem basic_not_deltaChromatic (n : ℕ) (hn : 4 ≤ n) :
    ∃ r₀, 0 < r₀ ∧ ∀ r ≥ r₀, Conditions (basic n r) ∧
      ∀ (V : Type u) [Fintype V] (G : SimpleGraph V), ¬ IsSequenceOf G (basic n r)

theorem basic_four_not_sequence {r : ℕ} (hr : 276 ≤ r) (V : Type u) [Fintype V]
    (G : SimpleGraph V) : ¬ IsSequenceOf G (basic 4 r)
```

## Proof

Write t = n − 1. Suppose G has the (n,r)-basic sequence. Its term at index tr is 1, so ∆(G) ≤ tr. Its
term at index r is ⌈n/2⌉ ≤ t − 1, so G has a ∆(r, t−1)-colouring c. The claim is that G then has a
∆(r−1, t)-colouring when r is large. Its term at index r − 1 is n = t + 1, which is a contradiction.

Give every vertex a value f(v) in a set of q = 2^(t+1) values. Vertices with f(v) = 0 move to one new
class; all others keep their colour. The new colouring has defect at most r − 1 unless one of these
bad events occurs, each on exactly r + 1 vertices:

1. v has exactly r neighbours in its own class and none of these r + 1 vertices moves;
2. v and some r of its neighbours all move.

A fixed vertex lies in at most r + 1 events of type 1, each with (q−1)^(r+1) bad patterns, and in at most
(tr+1)·2^(tr) events of type 2, each with one bad pattern. Counting partial assignments in the style of
Rosenfeld, with β = q − 1/2, shows by induction that adding a vertex multiplies the number of good
assignments by at least β, provided

    (r+1)(q−1)^(r+1) + (tr+1)·2^(tr) ≤ (1/2)·β^r.

This holds for all large r, since (q−1)/β < 1 and 2^t/β < 1; for t = 3 it holds for all r ≥ 276. So a
good assignment exists for the whole graph, for any number of vertices.

## Correspondence of definitions

| Paper (manuscript) | Lean |
|---|---|
| ∆(d,x)-colouring: x ∈ N colours, the subgraph induced by each colour class has maximum degree at most d (§1) | `IsDeltaColouring`: `∀ i, (G.induce {v \| c v = i}).maxDegree ≤ d`, literally |
| χ∆_d(G): smallest x ∈ N with a ∆(d,x)-colouring (§1) | `deltaChromatic`: `sInf {x \| 0 < x ∧ ∃ c, …}` |
| ∆-chromatic sequence of G (§1) | `IsSequenceOf G x`: equality at every d ≥ 0 |
| sequence of positive integers | the hypothesis `∀ i, 0 < x i` |
| conditions (a), (b) of Theorem 1 | `Conditions`, with the ceiling taken over ℚ |
| (n,r)-basic sequence (Definition 1(b)) | `basic n r` |
| "some graph" (finite simple graph) | `IsDeltaChromatic`: some `SimpleGraph (Fin m)`. The refutations are proved for every finite vertex type in every universe. |

Checks on the definitions:

* `conditions_necessary` proves the paper's Theorem 1 for these definitions, including Lovász's
  partition argument. Hence every ∆-chromatic sequence satisfies `Conditions`, and the inclusion is
  strict by `question1_negative`. This part is known (Lovász 1966; Frick and Henning 1994).
* `basic_conditions` proves that every (n,r)-basic sequence satisfies `Conditions`.
* `basic_four_values` gives the terms of the (4,r)-basic sequence explicitly.
* A separate brute-force computation of the definition reproduced the values in the paper's
  Theorem 6 for K_{3×2}, K_{3×3}, K_{4×2}, K_{4×3}, K_{5×2}, K_{5×3}, the paper's remarks that
  χ∆_3(K_{4×4}) = 3 and χ∆_2(K_{6×3}) = 5, and Theorem 1 on 300 random graphs with at most 8 vertices.

## Prior art and searches (30 November 2026)

The question goes back to M. Frick and M. A. Henning,
[Extremal results on defective colorings of graphs](https://doi.org/10.1016/0012-365X(94)90260-7) (1994),
whose abstract calls sufficiency "an open question". Nieuwoudt's 2007 dissertation
([record](https://scholar.sun.ac.za/handle/10019.1/46214), read in an archived copy), §3.2 and
Chapter 6, states it as unknown and lists (4,4) as the smallest unclassified basic sequence.

No answer was found in: OpenAlex citation lists of Frick–Henning (37 works, checked by title),
of the dissertation (4), of the ORiON paper doi:10.5784/23-1-45 (1) and of this paper (0); OpenAlex,
arXiv and web searches for "defective/improper chromatic sequence", "Δ-chromatic sequence", "Frick
Henning" with "necessary sufficient", "Brooks-type theorem improper colouring". These full texts were
searched by keyword, not read in full: Wood's survey (EJC DS23, 2018 version), which cites
Frick–Henning only for uniquely defectively colourable graphs; Kang's thesis *Improper colourings of
graphs* (Oxford 2008); Corrêa–Havet–Sereni *About a Brooks-type theorem for improper colouring* (2009);
and arXiv:2611.11280. The last three do not cite Frick–Henning, and no answer was found in any of them.
Not read: Frick's 1993 survey, the full text of Frick–Henning 1994, and the paywalled citing papers.

The tools are standard: Lovász's partition theorem, and a local-lemma type argument in Rosenfeld's
counting form. What is claimed as new is their combination to answer Question 1.

## Scope and what stays open

* Question 1 is answered in full. Nothing is claimed for infinite graphs.
* Question 2 (whether 4 4 4 4 2 2 2 2 2 2 2 2 1 … is realizable) stays open, as does every basic sequence
  with n ≥ 4 and r between the realized cases of the paper's Theorem 5 and the bound r₀. The bound 276 is
  not optimized.
* A characterization of ∆-chromatic sequences stays open.
