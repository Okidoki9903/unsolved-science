# FORM-20444: no transfer from bounded degree to bounded arboricity (reduction)

Source: O. Goldreich, *Open Problems in Property Testing of Graphs*, ECCC TR21-088, revision 1 (26 June 2021), https://eccc.weizmann.ac.il/report/2021/088/ (read in full).

## The question, verbatim (Section 3.2, p. 10)

> **Open Problem 3.2** (from bounded degree to bounded arboricity): Suppose that property Π is testable within complexity Q(n, ε) > 0 in the bounded-degree graph model.[12] Provide an upper bound on the complexity of testing Π in the general graph model under the promise that the tested graph has constant arboricity. For example, can the latter complexity be linear in Q(n, ε), while permitting extra poly(log n) or 1/ε factors?
>
> [12] The lower-bound on Q is aimed to prevent trivial counterexamples (i.e., properties that always or never hold in a bounded-degree graph).

And below it (p. 11): "Valuable partial answers may refer to all natural graph properties for which sub-linear testing results are known in the bounded-degree graph model. A counterexample may also be valuable, alas less pleasing."

The memo lists further open problems (1.2, 1.3, 1.4, 2.2, 2.3, 2.4, 2.5). This file says nothing about them.

## Prior art

* T. Eden, R. Levi, D. Ron, *Testing C_k-freeness in bounded-arboricity graphs*, ICALP 2024, arXiv:2404.18126. Their Section 1.1 quotes Open Problem 3.2 and states that their Theorem 1 "answers negatively" the question: C4-freeness needs Ω(n^{1/4}) queries in constant-arboricity graphs (Theorem 8, two-sided error included), against poly(d, 1/ε) in the bounded-degree model. I read the statements; I did not check the proofs. **So the "for example" part (linear in Q) was settled before this submission, and for a natural property.** That is why this is filed as a reduction and not as a solution.
* The ingredients (k-wise independent codewords against uniform words, and counting isomorphic copies of dense graphs) are standard for property-testing lower bounds. The memo's reference [20] (Goldreich, Krivelevich, Newman, Rozenberg, *Hierarchy theorems for property testing*) is the natural place to compare; I did not consult it.

Searches (30 Nov 2026): OpenAlex list of works citing TR21-088 (5 works) and works citing the ICALP 2024 paper (8 counted, 6 listed); full text of arXiv:2404.18126, 2608.01523, 2610.20813, 2511.03650, 2105.04809, 2604.04466, 2511.19027 searched for "open problem", "Goldreich", "bounded arboricity", "general graph model"; web queries for "Open Problem 3.2 from bounded degree to bounded arboricity", "bounded arboricity lower bound general graph model bounded-degree separation", "no general transformation ... Ω(n)". I found no statement that Q gives no bound at all, and no Ω(n) bound of this kind. That is a search result, not a proof of novelty. The argument is short and an expert may regard it as folklore.

## Result

`PT.no_transfer` (Lean). For every graph property P₀ and every degree bound d there is a graph property P such that

1. P and P₀ agree on every graph of maximum degree at most d. Hence a tester tests P in the bounded-degree model if and only if it tests P₀, with the same ε and the same queries, in the standard and the size-oblivious version. So Q_P = Q_{P₀}.
2. For every d′, P and P₀ agree on all sufficiently large graphs of maximum degree at most d′.
3. In the general graph model under the promise of arboricity at most 2, for all large n, every tester of P with proximity parameter 1/400 makes at least n/189 queries on some n-vertex graph of arboricity at most 2. This holds for two-sided error, adaptive testers, with vertex samples free of charge, with n and the vertex set known, and with degree queries allowed in addition to the queries of the model.

`PT.counterexample` takes P₀ = "no edges": P has a size-oblivious bounded-degree tester with at most 2⌈2/ε⌉ queries (samples counted), every bounded-degree tester on n ≥ 2 vertices needs at least one query when ε = 1/(3d) (so footnote 12 is respected: the property is neither always nor never true there), testers in the general model exist (so the lower bound is not vacuous), and the n/189 lower bound holds.

Consequence for Open Problem 3.2: for arbitrary graph properties, no upper bound on the general-model complexity that is sublinear in n can be given in terms of Q(n, ε), n and ε. Reading the whole graph costs O(n log n) queries for constant arboricity (coupon collecting; not formalized), so the statement is tight up to a logarithm.

## Proof in short

Take m = 8ℓ, N = m². The graph G_x of a word x ∈ F₂^N has 2m hubs L_i, R_j, for each pair (i, j) a vertex w_ij adjacent to L_i and R_j, a vertex p_ij adjacent to w_ij if and only if x_ij = 1, and isolated padding. Arboricity is at most 2. Every incidence list depends on at most one bit of x, and lists are ordered so that no other bit shifts positions. Let C be a family of at most 2^{16ℓ²} codewords such that a uniform codeword is ℓ²-wise independent (a counting argument gives it; note that N = 64ℓ²). Then a tester that makes at most ℓ² queries has the same average acceptance probability on G_c, c uniform in C, as on G_x, x uniform. P contains all G_c up to isomorphism, so the first average is at least 2/3. If G_x is within distance 1/400 of P then either it is close to a graph of maximum degree at most m/2, impossible because all hubs have degree m, or it is close to an isomorphic copy of some G_c. In the second case the isomorphism maps almost all hubs to hubs, and x is within Hamming distance 6ℓ² of one of the |C|·(2m)^{2m} decodings. There are at most 2^N/3 such words. So the second average is less than 2/3, a contradiction.

## Lean definitions against the paper

| Paper | Lean |
|---|---|
| graph, vertex set V, incidence function g₁(v, j) in arbitrary order, adjacency predicate g₂ | `Rep`: finite nonempty `V ⊂ ℕ`, `nbr v` a duplicate-free list of neighbours; g₁(v, j) = `(nbr v)[j]?`, ⊥ = `none`; g₂(u, v) = `v ∈ nbr u` |
| graph property = set of graphs closed under isomorphism | `Invariant P`; `Iso` ignores the order of the lists |
| probabilistic oracle machine with Samp(V) | `Tester`: decision trees with biased coins, uniform samples, neighbour, adjacency and degree queries |
| accepts with probability ≥ 2/3 / rejects with probability ≥ 2/3 | `2/3 ≤ acc R T` / `acc R T ≤ 1/3` |
| ε-far, general model (Def. 3.1): the symmetric difference exceeds ε·(max(\|E\|, \|E′\|) + \|V\|) for every graph in Π on V | `FarGen` |
| ε-far, bounded-degree model (Def. 2.1): more than ε·d·\|V\| entries of the incidence function differ | `FarB` |
| standard / size-oblivious tester | `TestsB d ε P {n}` / `TestsB d ε P univ`: one tree for all graphs of the size class |
| the tester does not know V | `Tester.Local ∅`: only vertices already seen are queried (used for the upper bound only; the lower bound does not need it) |
| queries of the bounded-degree model | `Tester.InBounded d`: only g(v, j) with j < d (0-indexed) |
| query complexity on worst-case n-vertex graphs | `cost s R T`, the worst case over coins and samples, a sample costs s; upper bound with s = 1, lower bound with s = 0 |
| constant arboricity | `ArbLE a R`: the edges are covered by a forests; the result uses a = 2 |

Decision trees are finite-depth on every run and all coins have probability in (0, 1), so no query is hidden in a probability-zero branch.

## Scope and what stays open

* The property P is artificial. The natural-property version of Open Problem 3.2 stays open; the result above does not touch it beyond the C4-freeness bound of Eden, Levi and Ron.
* P depends on d in clause 1. Clause 2 gives one P for all d′, up to finitely many n.
* All other open problems of the memo are untouched. The catalog entry should stay open.

## Check

`python tools/lean_check.py submissions/solutions/FORM-20444/artifacts/unbowedgod-no-transfer-bounded-arboricity/NoTransfer.lean` passes (352 declarations; only propext, Classical.choice, Quot.sound). The decoding inequality and the definitions of G_x were also tested numerically on 300 random instances (bad coordinates at most 6 times the edit distance; largest ratio seen 1.0).
