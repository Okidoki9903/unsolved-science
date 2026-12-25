> Note on file layout: in this note, "the preprint" refers to `../preprint/main.tex` / `../preprint/main.pdf` in this artifacts folder, and `verify.py` refers to `verify77.py` in this folder (output: `verify77_output.txt`).

# The case (k, Δ) = (7, 7) of total domination critical graphs

## 0. Summary

Terminology (as in Sohn–Kim–Kwon–Lee, arXiv:1001.0797, "SKKL", and in the preprint
`../preprint/main.tex`, "the preprint"): a graph G without isolated vertices is
*k-γt-critical* if γt(G) = k and γt(G − u) < k for every vertex u that is not adjacent to a leaf.

| # | Statement | Status |
|---|-----------|--------|
| Thm 1 | For k ∈ {3, 5, 7} there is **no** k-γt-critical graph G of order 2k with Δ(G) = k and δ(G) ≥ 2. In particular **there is no 7-γt-critical graph of order 14 = Δ + 7 with Δ = 7 and δ ≥ 2**: the case (7,7) is settled. | **PROVED** (short hand proof, §4; it uses only the structure lemma of SKKL, re-proved in §2) |
| Thm 2 | For every odd k ≥ 9 there **is** a k-γt-critical graph of order 2k with Δ = k and δ = 2. | **PROVED** here (§5), but the result is **known**: SKKL Theorem 14 and Corollary 15 (numbering as in arXiv:1001.0797v1, see §7). We give a complete proof because SKKL leave part of the verification to the reader ("one can similarly show"). |
| Cor 3 | For odd k ≥ 3, a k-γt-critical graph of order 2k with Δ = k and δ ≥ 2 exists **if and only if k ≥ 9**. | **PROVED** (Thm 1 + Thm 2). The "if" direction is SKKL's (Corollary 15: for odd m ≥ 9 such a graph exists iff Δ ≥ m − 1). The "only if" direction is Mojdeh–Rad for k = 3, the preprint's Theorem 5.3 for k = 5, and Theorem 1 for k = 7. That the general theorem suggested in the task ("for all odd k ≥ 3") is false follows directly from SKKL; it is **not** a new observation. |
| Comp | Exhaustive exact checks, all on the graphs that have the SKKL structure of Lemma 2.2 (all class-size compositions, all edge sets inside N(v)): no solution for (3,3), (5,5), (7,7) under the definition. For k = 7, the reformulation used in the proof agrees with the definition on all 2^21 graphs: Lemmas 3.1 and 3.2 as exact equalities of sets of graphs, and Lemma 3.3 as γt(G − u) ≤ 6 for every graph and every u ∉ {x_1, x_2}. The individual proof steps (Fact F, Steps 1–5) hold as stand-alone lemmas on all 2^21 graphs and all admissible pairs (A_1, A_2), 1,825,528 triples (H, A_1, A_2) in all, and the proof's chain always yields a good set. Controls reproduce the preprint's counts per composition, e.g. 8 labelled solutions in each of the four compositions of type (2,2),(2,1) for (5,7), 32 in total. G_9, G_11, G_13 of Thm 2 are verified. | **COMPUTED** (exact integer bitset arithmetic and exact search, `verify.py`; the theorems do not depend on it) |

**Priority caveat.** Y. Wang and C. Wang, Graphs Combin. 32 (2016) 377–402, could not be read. Its
abstract, as quoted in the preprint, says it treats Δ = 7, 9 for k = 7, so **it may already
contain the non-existence for (7,7)**. Our claim of novelty is relative to the literature we could
access: SKKL and the preprint (§7).

With the preprint (which settles (5,5), (5,7), (5,9), (7,9), (7,11)), Theorem 1 closes the last of
the six cases left open by SKKL, subject to the priority caveat above: **all six cases (5,5), (5,7), (5,9), (7,7), (7,9), (7,11) are now
settled; graphs exist exactly for (5,7), (5,9), (7,9), (7,11)** (the positive cases are the
preprint's results, not re-proved here).

The key new idea (compared with the preprint's proof of (5,5)) is to work with the *whole* trace
A_i = T_i ∩ N(v) of a minimum total dominating set T_i of G − x_i, and to observe that the
relevant "closure" property is preserved under unions (Step 1 below). This replaces the preprint's
single vertices c_1, c_2, whose analysis breaks down for (7,7).

---

## 1. Definitions and conventions

All graphs are finite and simple. N(u) is the open neighbourhood, N[u] = N(u) ∪ {u}. A set D is a
*total dominating set* (TDS) of G if every vertex of G (including those of D) has a neighbour in D;
γt(G) is the minimum size of a TDS. For u ∈ V(G), "D totally dominates G − u" means D ⊆ V − u and
every vertex of G − u has a neighbour (in G − u) in D. If δ(G) ≥ 2 then no vertex is adjacent to a
leaf and no G − u has an isolated vertex, so k-γt-criticality means γt(G) = k and γt(G − u) ≤ k − 1
for **every** vertex u.

## 2. Preliminaries (known results, proofs included for completeness)

**Lemma 2.1** (folklore; preprint Lemma 2.1). Let G be k-γt-critical with δ(G) ≥ 2 and u ∈ V(G).
Then γt(G − u) = k − 1, no TDS of G − u with at most k − 1 vertices contains a neighbour of u, and
|V(G)| ≥ deg(u) + k.

*Proof.* If D is a TDS of G − u and x ∈ N(u), then D ∪ {x} is a TDS of G; hence
γt(G − u) ≥ k − 1, and = k − 1 by criticality. If a TDS T of G − u with |T| ≤ k − 1 contained a
neighbour of u, T would be a TDS of G (u is dominated, every other vertex already is), contradicting
γt(G) = k. Hence such a T lies in V − N[u], so k − 1 ≤ |V| − deg(u) − 1. ∎

**Lemma 2.2** (SKKL Lemmas 5, 8, 9; (a) from Goddard–Haynes–Henning–van der Merwe as cited in SKKL;
the proof below follows the preprint's Lemma 2.2, which we checked line by line). Let k ≥ 3 be odd
and G a k-γt-critical graph of order Δ(G) + k with δ(G) ≥ 2. Let deg v = Δ(G) and S = V − N[v]. Then
|S| = k − 1 and
(a) S is the unique TDS of G − v of size k − 1;
(b) G[S] is a perfect matching;
(c) every vertex of N(v) has exactly one neighbour in S, and every vertex of S has a neighbour in N(v).

*Proof.* |S| = |V| − Δ − 1 = k − 1. By Lemma 2.1, γt(G − v) = k − 1 and every TDS of G − v of size
k − 1 lies in V − N[v] = S, so it equals S: (a). In particular every vertex of S has a neighbour in
S and every vertex of N(v) has a neighbour in S.

(∗) *There are no X ⊆ S and nonempty Y ⊆ N(v) with |Y| < |X| such that every vertex of S has a
neighbour in (S − X) ∪ Y.* Otherwise (S − X) ∪ Y ∪ {v} is a TDS of G (v and Y dominate each other,
v dominates N(v)) with at most k − 1 vertices.

(b) Let K be a component of G[S] with at least 3 vertices and x ∈ N(v). Vertices of S outside K
have their S-neighbours outside K, so for X ⊆ K, (∗) only needs to be checked inside K.
If some vertex of K has degree ≥ 3 in K, take a spanning tree of K containing all edges at that
vertex; it has ≥ 3 leaves; with X = two leaves and Y = {x}, every vertex of K keeps a tree
neighbour outside X (a vertex all of whose tree neighbours lie in X would force the tree to be K_2
or a path P_3, impossible), contradicting (∗). So K is a path or a cycle. A path u_1…u_m with
m ≥ 4: X = {u_1, u_m}, Y = {x}. A cycle u_1…u_m with m ≥ 4: X = {u_1, u_2}, Y = {x}. A triangle
u_1u_2u_3: if no vertex of K has a neighbour outside K, then S − {u_1} is a TDS of G − v of size
k − 2 (vertices of N(v) are not adjacent to K), contradicting γt(G − v) = k − 1; otherwise some
u_1 has a neighbour x' ∈ N(v) (v has no neighbour in S) and X = {u_2, u_3}, Y = {x'} contradicts
(∗). A path u_1u_2u_3: as |S| is even there is another component K', which by the above is a path
with 2 or 3 vertices; if K' = w_1w_2w_3 use X = {u_3, w_3}, Y = {x}; if K' = w_1w_2, then w_1
(degree ≥ 2, one neighbour in S) has a neighbour x' ∈ N(v), use X = {u_3, w_2}, Y = {x'}. Hence
every component of G[S] is K_2.

(c) A vertex s ∈ S has degree ≥ 2, exactly one neighbour in S and s ≁ v, so it has a neighbour in
N(v). Each x ∈ N(v) has a neighbour in S by (a). If x had two neighbours s_1, s_2 ∈ S: if
s_1 ∼ s_2 use X = {s_1, s_2}, Y = {x}; otherwise let s_i' be the partner of s_i, choose
y_i ∈ N(s_i') ∩ N(v) and use X = {s_1, s_1', s_2, s_2'}, Y = {x, y_1, y_2}; both contradict (∗). ∎

## 3. Normal form for Δ = k and the good-set reformulation

Let k ≥ 3 be odd and p = (k − 1)/2.

**Normal form.** We say a graph G is *in normal form (of order 2k)* if its vertex set is
{v} ∪ N(v) ∪ S with |N(v)| = k, S = {a, a'} ∪ {b_t, b_t' : 1 ≤ t ≤ p − 1},
N(v) = {x_1, x_2, y} ∪ Q with Q = {z_t, w_t : 1 ≤ t ≤ p − 1}, and

* N(a) = {a', x_1, x_2}, N(a') = {a, y}, N(b_t) = {b_t', z_t}, N(b_t') = {b_t, w_t};
* v is adjacent to all of N(v); all remaining edges lie inside N(v) and are arbitrary.

We write H = G[N(v)], N_H(u) = N(u) ∩ N(v), and for u ∈ N(v) we let σ(u) ∈ S be its unique
neighbour in S, so N(u) = {v, σ(u)} ∪ N_H(u). For s ∈ S let s̄ be its partner in the matching
(ā = a', \bar{b_t} = b_t') and C(s) = N(s) ∩ N(v) (so C(a) = {x_1, x_2}, C(a') = {y},
C(b_t) = {z_t}, C(b_t') = {w_t}). For q ∈ Q let q̄ be the other vertex of its pair {z_t, w_t}.

(★) The k − 1 sets N(s), s ∈ S, are pairwise disjoint and their union is V − {v}.

For u ∈ N(v) define π(u) = C(\overline{σ(u)}) — the class of the partner of u's S-neighbour:

  π(x_1) = π(x_2) = {y},  π(y) = {x_1, x_2},  π(q) = {q̄} (q ∈ Q).

Hence: *the only vertex u with q ∈ π(u) is u = q̄ (for q ∈ Q); the only u with x_i ∈ π(u) is u = y.*

**Lemma 3.0.** Let k ≥ 3 be odd and G a k-γt-critical graph of order 2k with Δ(G) = k and
δ(G) ≥ 2. Then G is isomorphic to a graph in normal form.

*Proof.* Take v with deg v = k = Δ and S = V − N[v]. By Lemma 2.2, |S| = k − 1, G[S] is a perfect
matching, every vertex of N(v) has exactly one neighbour in S, and the classes C(s) = N(s) ∩ N(v)
(s ∈ S) are nonempty. They partition N(v), so their sizes are k − 1 positive integers with sum k:
exactly one class has size 2 and all others size 1. Call a ∈ S the vertex with |C(a)| = 2 and name
everything as above (the remaining matching edges in any order and orientation). Vertices of S are
not adjacent to v, have exactly one neighbour in S, and their other neighbours are their classes;
all other edges lie inside N(v). ∎

**Definition.** A ⊆ N(v) is *closed at* u ∈ N(v) if A ∩ π(u) = ∅ or N_H(u) ∩ A ≠ ∅.
A is *good* if A ≠ ∅, {x_1, x_2} ⊄ A, and A is closed at every u ∈ N(v).

Closedness at a fixed u is preserved under unions in the following sense, used repeatedly:
*if π(u) ∩ (A ∪ A') ≠ ∅, then π(u) meets A or A', and if that set is closed at u, then u has an
H-neighbour in it, hence in A ∪ A'.*

For A ⊆ N(v) with {x_1, x_2} ⊄ A put X(A) = A ∪ {s ∈ S : A ∩ C(s̄) = ∅}.

**Lemma 3.1.** Let G be in normal form.
(a) If A is good, X(A) is a TDS of G with exactly k − 1 vertices.
(b) If D is a TDS of G with |D| ≤ k − 1, then |D| = k − 1, D = X(A) for A = D ∩ N(v), and A is good.
Consequently γt(G) ≥ k if and only if no good set exists; and always γt(G) ≤ k (S ∪ {x_1} is a TDS).

*Proof.* (a) Since {x_1, x_2} ⊄ A and the other classes are singletons, |A ∩ C(s)| ≤ 1 for all s,
so |X(A)| = Σ_{s∈S} (|A ∩ C(s̄)| + [A ∩ C(s̄) = ∅]) = |S| = k − 1. Domination: v has a neighbour in
A ≠ ∅. For s ∈ S, N(s) = {s̄} ∪ C(s): if A ∩ C(s) = ∅ then s̄ ∈ X(A) by definition. For u ∈ N(v):
if A ∩ π(u) = ∅ then σ(u) ∈ X(A) (because A ∩ C(\overline{σ(u)}) = A ∩ π(u) = ∅) and σ(u) ∼ u;
otherwise u has an H-neighbour in A since A is closed at u.
(b) D meets each of the k − 1 pairwise disjoint sets N(s) (s ∈ S), so |D| = k − 1, D has exactly
one vertex in each N(s), and v ∉ D by (★). For s ∈ S, D ∩ N(s̄) = D ∩ ({s} ∪ C(s̄)) is one vertex, so
s ∈ D ⇔ A ∩ C(s̄) = ∅; thus D = X(A) and |A ∩ C(a)| ≤ 1. A ≠ ∅ since v is dominated. For u ∈ N(v),
N(u) ∩ D = ({σ(u)} ∩ D) ∪ (N_H(u) ∩ A); if A ∩ π(u) ≠ ∅ then σ(u) ∉ D, so u has an H-neighbour in A.
The upper bound: S dominates S and N(v), x_1 dominates v. ∎

**Lemma 3.2.** Let G be in normal form, i ∈ {1, 2}.
(a) If T is a TDS of G − x_i with |T| ≤ k − 1 and T ∩ N(x_i) = ∅, then A_i := T ∩ N(v) satisfies
  (i) y ∈ A_i, x_i ∉ A_i, A_i ∩ N_H(x_i) = ∅, and
  (ii) A_i is closed at every u ∈ N(v) − {x_i}.
(b) Conversely, if A_i satisfies (i) and (ii), then X(A_i) is a TDS of G − x_i with k − 1 vertices
(and it contains no neighbour of x_i).

*Proof.* (a) In G − x_i the sets N(s) − {x_i}, s ∈ S, are nonempty (N(a) − {x_i} = {a', x_j}) and
pairwise disjoint, so T has exactly one vertex in each, |T| = k − 1 and v ∉ T. As x_i ∉ T, for
s ∈ S we get s ∈ T ⇔ T ∩ C(s̄) = ∅. Since a ∼ x_i, a ∉ T, so T ∩ C(a') ≠ ∅, i.e. y ∈ A_i. Clearly
x_i ∉ A_i and A_i ∩ N_H(x_i) ⊆ T ∩ N(x_i) = ∅. For u ∈ N(v) − {x_i}: u has a neighbour in T, and
N(u) ∩ T = ({σ(u)} ∩ T) ∪ (N_H(u) ∩ A_i); if A_i ∩ π(u) ≠ ∅ then σ(u) ∉ T, so N_H(u) ∩ A_i ≠ ∅.
(b) x_i ∉ A_i, so X(A_i) ⊆ V − {x_i} has k − 1 vertices (count as in 3.1(a)). In G − x_i: v is
dominated by y; s ∈ S by its vertex of A_i ∩ C(s) or by s̄ ∈ X(A_i) (as in 3.1(a)); u ∈ N(v) − {x_i}
by σ(u) if A_i ∩ π(u) = ∅ and by an H-neighbour in A_i otherwise. (a ∉ X(A_i) because y ∈ A_i.) ∎

**Lemma 3.3** (needed only for Theorem 2). Let G be in normal form. For every u ∉ {x_1, x_2},
G − u has a TDS with k − 1 vertices: u = v: S. u ∈ S: (S − {u, ū}) ∪ {v, c} with c ∈ C(ū).
u = y: (S − {a'}) ∪ {x_1}. u = z_t: (S − {b_t}) ∪ {w_t}. u = w_t: (S − {b_t'}) ∪ {z_t}.

*Proof.* Each set has k − 1 vertices and avoids u. For u = v: every vertex of S is dominated by its
partner, every vertex of N(v) by its S-neighbour. For u ∈ S: c and v dominate each other, c
dominates ū, v dominates N(v), the other S-vertices are dominated by their partners. For u = y:
x_1 dominates v and a, a dominates x_1, x_2 and a', the vertices of Q are dominated by their
S-neighbours b_t, b_t' and these by their partners. For u = z_t: w_t dominates v and b_t', b_t'
dominates w_t and b_t; every other vertex of N(v) − {z_t, w_t} has its S-neighbour in
S − {b_t, b_t'}, and those S-vertices are dominated by their partners. u = w_t is symmetric. ∎

**Fact F.** If G is in normal form and γt(G) ≥ k, then y ≁ x_1 and y ≁ x_2.
*Proof.* If y ∼ x_i, then A = {x_i} is good: A ≠ ∅, {x_1, x_2} ⊄ A, and the only u with
π(u) ∩ A ≠ ∅ is u = y, which has the H-neighbour x_i ∈ A. Contradiction with Lemma 3.1(a). ∎

## 4. Theorem 1: no graph for (3,3), (5,5), (7,7)

**Theorem 1.** Let k ∈ {3, 5, 7}. There is no k-γt-critical graph G of order 2k with Δ(G) = k
and δ(G) ≥ 2. In particular, there is no 7-γt-critical graph of order 14 with Δ(G) = 7 and δ(G) ≥ 2.

*Proof.* Suppose G is one. By Lemma 3.0 we may assume G is in normal form. By Lemma 3.1, γt(G) = k
means

  (C0) *no subset of N(v) is good.*

Fix i ∈ {1, 2}. By criticality (δ ≥ 2) and Lemma 2.1, G − x_i has a TDS T_i with k − 1 vertices
and T_i ∩ N(x_i) = ∅. Let A_i = T_i ∩ N(v); by Lemma 3.2(a),

  (C_i) *y ∈ A_i, x_i ∉ A_i, A_i ∩ N_H(x_i) = ∅, and A_i is closed at every u ∈ N(v) − {x_i}.*

Put R_i = A_i ∩ Q. By Fact F, y ≁ x_1, y ≁ x_2.

**Step 1: x_2 ∈ A_1 and x_1 ∈ A_2.** The set A_1 ∪ A_2 is nonempty and closed at every u ∈ N(v):
for u ∉ {x_1, x_2} by the union remark (both A_1, A_2 are closed at u); for u = x_1, π(x_1) = {y} ⊆ A_2
and A_2 is closed at x_1, so x_1 has an H-neighbour in A_2; symmetrically for x_2 using A_1. By (C0),
A_1 ∪ A_2 is not good, so {x_1, x_2} ⊆ A_1 ∪ A_2. As x_i ∉ A_i, x_2 ∈ A_1 and x_1 ∈ A_2. Hence

  A_1 = {y, x_2} ∪ R_1,  A_2 = {y, x_1} ∪ R_2,  R_1 ∩ N_H(x_1) = ∅,  R_2 ∩ N_H(x_2) = ∅.

**Step 2: there are q, q' ∈ Q with**
  q̄ ∈ R_2 − R_1, q ∼ x_1, and q has no H-neighbour in B := A_1 ∪ R_2 = {y, x_2} ∪ R_1 ∪ R_2;
  q̄' ∈ R_1 − R_2, q' ∼ x_2, and q' has no H-neighbour in B' := A_2 ∪ R_1 = {y, x_1} ∪ R_1 ∪ R_2.

B is nonempty and B ∩ {x_1, x_2} = {x_2}, so by (C0) B is not closed at some u ∈ N(v) (so
π(u) ∩ B ≠ ∅ and u has no H-neighbour in B). We locate u.
* u ≠ x_1: π(x_1) = {y} ⊆ A_2 and A_2 is closed at x_1, so x_1 has an H-neighbour in
  A_2 − {x_1} = {y} ∪ R_2 ⊆ B.
* If π(u) ∩ A_1 ≠ ∅, then (u ≠ x_1) A_1 is closed at u and u has an H-neighbour in A_1 ⊆ B. So
  π(u) ∩ A_1 = ∅ and π(u) ∩ R_2 ≠ ∅. Since R_2 ⊆ Q, this forces u ∈ Q and π(u) = {ū}, with
  ū ∈ R_2 − R_1.
* Since ū ∈ A_2 and A_2 is closed at u (u ≠ x_2), u has an H-neighbour in A_2 = {y, x_1} ∪ R_2;
  it is not in {y} ∪ R_2 ⊆ B, so u ∼ x_1.
Take q = u. The statement for q' follows by the symmetric argument (exchange the indices 1 and 2).

*If k = 3, then Q = ∅ and Step 2 is already a contradiction.*

**Step 3: q and q' lie in different pairs {z_t, w_t}.** q' has no H-neighbour in B' ∋ x_1, so
q' ≁ x_1, whereas q ∼ x_1; hence q' ≠ q. If q' = q̄, then q = q̄' ∈ R_1 ⊆ A_1, but q ∼ x_1,
contradicting A_1 ∩ N_H(x_1) = ∅.

*If k = 5, then Q is a single pair and Step 3 is a contradiction.*

**Step 4 (k = 7): y ∼ q̄.** Now Q consists of exactly two pairs, so by Step 3,
Q = {q, q̄, q', q̄'}. We have q' ∉ R_2 (as q' ∼ x_2 and R_2 ∩ N_H(x_2) = ∅) and q̄' ∉ R_2 (Step 2), so
R_2 ⊆ {q, q̄}. Since x_1 ∈ A_2 ∩ π(y) and A_2 is closed at y, y has an H-neighbour in
A_2 − {y} = {x_1} ∪ R_2 ⊆ {x_1, q, q̄}. But y ≁ x_1 (Fact F) and y ≁ q (q has no H-neighbour in
B ∋ y). Hence y ∼ q̄.

**Step 5: A := A_1 ∪ {q} is good — a contradiction.** q ∉ A_1 (because q ∼ x_1), A ≠ ∅ and
A ∩ {x_1, x_2} = {x_2}. Let u ∈ N(v) with π(u) ∩ A ≠ ∅.
* u = x_1: x_1 ∼ q ∈ A.
* u ≠ x_1 and π(u) ∩ A_1 ≠ ∅: A_1 is closed at u, so u has an H-neighbour in A_1 ⊆ A.
* Otherwise q ∈ π(u), i.e. u = q̄; and q̄ ∼ y ∈ A by Step 4.
So A is good, contradicting (C0). This proves Theorem 1. ∎

**Remarks.**
1. For k = 3 this is the theorem of Mojdeh and Rad (as reported by SKKL), and for k = 5 it is the
   preprint's Theorem 5.3; the proof above treats all three cases uniformly.
2. Only the criticality at the two vertices x_1, x_2 of the double class is used. (For all other
   vertices criticality holds automatically, Lemma 3.3.)
3. Where k ≤ 7 enters: Steps 1–3 hold for every odd k ≥ 3 (they give structural information on
   all such graphs); Step 4 uses that Q has only two pairs. For k ≥ 9 the neighbour of y in R_2 can
   lie in a third pair — this is exactly what happens in the graph G_9 of §5, where y's
   H-neighbours z_3, w_3 form a third pair.
4. Fact F and Steps 1–5 are also checked by computer as stand-alone lemmas (without assuming (C0))
   in `verify.py` §[4]. For k = 3, 5, 7 the check is exhaustive over all graphs H and all
   admissible pairs (A_1, A_2). It is a sanity check only; the proof does not use it.

## 5. Theorem 2: existence for every odd k ≥ 9

**Theorem 2** (SKKL, Theorem 14 and Corollary 15). For every odd k ≥ 9 there is a k-γt-critical
graph of order 2k with Δ = k and δ = 2.

This is a known result. SKKL's Theorem 14 gives such graphs for every odd Δ ≥ m (their m is our
k), and we only need Δ = m. We include a complete proof of the case Δ = k because part of
SKKL's verification is left to the reader, and because the graph explains why Step 4 of
Theorem 1 cannot extend to k ≥ 9.

*Construction.* Let p = (k − 1)/2 ≥ 4. G_k is the graph in normal form whose edges inside N(v) are

  x_1z_1, x_1w_1, x_2z_2, x_2w_2, yz_3, yw_3

(no other edges inside N(v); the pairs {z_t, w_t} with t ≥ 4 have no H-edges, i.e. they form
pentagons v z_t b_t b_t' w_t v). For k = 9 this is the graph of SKKL's Figure 3 with
x_{31}, x_{32}, y_3, (x_1, y_1), (x_2, y_2), (x_{41}, y_{41}) renamed x_1, x_2, y, (z_1, w_1),
(z_2, w_2), (z_3, w_3); for k ≥ 11 it is that graph with (k − 9)/2 pentagons amalgamated at v,
as in SKKL's proof.

*Proof.* Order 1 + k + (k − 1) = 2k; deg v = k; every other vertex has degree between 2 and 4
(e.g. deg a' = 2), so Δ = k (k ≥ 9) and δ = 2. Here N_H(x_1) = {z_1, w_1}, N_H(x_2) = {z_2, w_2},
N_H(y) = {z_3, w_3}, N_H(z_1) = N_H(w_1) = {x_1}, N_H(z_2) = N_H(w_2) = {x_2},
N_H(z_3) = N_H(w_3) = {y}, and N_H(z_t) = N_H(w_t) = ∅ for t ≥ 4.

*γt(G_k) = k.* By Lemma 3.1 it suffices to show that no good set exists. Let A be good.
(1) If q ∈ A ∩ {z_t, w_t}, then q̄ (with π(q̄) = {q}) needs an H-neighbour in A. Hence
A ∩ {z_t, w_t} = ∅ for t ≥ 4, and A ∩ {z_1, w_1} ≠ ∅ ⇒ x_1 ∈ A, A ∩ {z_2, w_2} ≠ ∅ ⇒ x_2 ∈ A,
A ∩ {z_3, w_3} ≠ ∅ ⇒ y ∈ A.
(2) If y ∈ A, then x_1 and x_2 (π = {y}) need H-neighbours in A, so A meets {z_1, w_1} and
{z_2, w_2}, and by (1) x_1, x_2 ∈ A, which is not allowed. So y ∉ A and, by (1), z_3, w_3 ∉ A.
(3) If x_i ∈ A, then y (π(y) ∋ x_i) needs an H-neighbour in A ∩ {z_3, w_3} = ∅. So x_1, x_2 ∉ A,
and by (1) A ∩ Q = ∅. Thus A = ∅, a contradiction.

*Criticality.* A_1 = {y, x_2, z_2, w_2, z_3, w_3} satisfies Lemma 3.2(i),(ii) for i = 1: it avoids
N_H[x_1] = {x_1, z_1, w_1}; the vertices u ≠ x_1 with π(u) ∩ A_1 ≠ ∅ are x_2, y, z_2, w_2, z_3, w_3,
with H-neighbours z_2, z_3, x_2, x_2, y, y ∈ A_1 respectively. So X(A_1) =
{y, x_2, z_2, w_2, z_3, w_3, b_1, b_1'} ∪ {b_t, b_t' : t ≥ 4} is a TDS of G_k − x_1 with k − 1
vertices. Symmetrically A_2 = {y, x_1, z_1, w_1, z_3, w_3} gives G_k − x_2. Lemma 3.3 covers all
other vertices. Hence γt(G_k − u) ≤ k − 1 for every u, and G_k is k-γt-critical. ∎

**Corollary 3.** For odd k ≥ 3, a k-γt-critical graph of order 2k with Δ = k and δ ≥ 2 exists if
and only if k ≥ 9.

*Proof.* For k ≥ 9 use Theorem 2. For k ∈ {3, 5, 7} use Theorem 1. ∎ (Attribution: the "if"
part is SKKL Corollary 15. The "only if" part is Mojdeh–Rad for k = 3, the preprint's Theorem 5.3
for k = 5, and Theorem 1 for k = 7. That the task's suggested statement for all odd k ≥ 3 fails
can be read off SKKL Corollary 15 directly.)

## 6. Computational corroboration (`verify.py`, output in `verify_output.txt`)

Run `python3 verify.py` (Python ≥ 3.10, standard library only; about 25 s; it also runs with
`python3 -I`). All arithmetic is exact: sets of graphs are Python integers used as bitsets, and
γt is found by exact branching search. No floating-point value is used.

**Scope.** Every graph tested in items 1–4 already has the SKKL structure of Lemma 2.2: v is
adjacent to all of N(v), G[S] is a perfect matching, every vertex of N(v) has exactly one
neighbour in S, and all other edges lie inside N(v). So these checks cover the *reduced* search
space and depend on Lemma 2.2, as the preprint's searches do. (Lemma 2.2 is proved by hand in §2.)
"Tested against the definition" below means: within this structured family, γt(G) and every
γt(G − u) are decided by brute force over all (k−1)-subsets.

1. **Reduced model, exhaustive.** For k = 3, 5, 7 and every graph H on N(v) (2^3, 2^10, 2^21
   graphs), let C0 = {H : no good set} and let C_1, C_2 record the existence of A_i as in
   Lemma 3.2. Then C0 ∩ C_1 ∩ C_2 = ∅. Counts for k = 7: |C0| = 8298, |C_1| = |C_2| = 841450,
   |C_1 ∩ C_2| = 168904, |C0 ∩ C_1| = 2, |C0 ∩ C_1 ∩ C_2| = 0.
2. **Direct model on the structured graphs, exhaustive.** We take k = 3, 5, 7, every composition
   of k into k − 1 positive class sizes (2, 4 and 6 compositions) and every edge set inside N(v).
   Each resulting 2k-vertex graph is tested against the definition, using all (k−1)-subsets as
   candidate TDSs of G and of each G − u. There is no k-γt-critical graph, with or without the
   degree filter Δ ≤ k. The numbers of graphs passing the degree filter (8, 3072 and 11,323,704
   for k = 3, 5, 7) agree with the preprint's `ss.out`. For the normalised composition and all
   2^{k(k−1)/2} graphs H, the direct bitsets coincide with the reduced ones:
   {γt(G) ≥ k} = C0 (Lemma 3.1);
   {G − x_i has a (k−1)-TDS avoiding N(x_i)} = C_i (Lemma 3.2);
   C0 ∩ {γt(G − x_i) ≤ k − 1} = C0 ∩ C_i (Lemma 2.1);
   {γt(G − u) ≤ k − 1} = all graphs, for every u ∉ {x_1, x_2} (Lemma 3.3, checked on all graphs,
   not only on C0).
   This confirms Lemmas 3.1–3.3 exhaustively for k ≤ 7. Within the structured family it also
   independently confirms the preprint's uncertified Computer result 5.4.
3. **Controls, per composition**, against the preprint's counts. `structsearch.out` gives counts
   per composition type, i.e. up to permuting the pairs of S and swapping inside a pair; `ss.out`
   gives totals over all compositions. Labelled solutions:
   * (5,7): 8 in each of the four compositions of type (2,2),(2,1), and 0 in the 16 compositions
     of the other three types. Total 32, as in `ss.out`. The "8 labelled solutions" of
     `structsearch.py` is the count for one composition of type (2,2),(2,1).
   * (5,6): 562 in each of the two compositions of type (2,2),(1,1); 30 in each of the four of
     type (2,1),(2,1); 0 for type (3,1),(1,1). Total 1244.
   * (7,6): 543 (one composition).
   * (3,4): 6 for type (2,2) and 0 for type (3,1). (5,4): 9.
   * (3,3), (3,5), (3,7), (5,5): 0 for every composition.
   The degree-filter counts 8, 123, 3072, 11,323,704, 41, 3072 and 37,745,680 for (3,3), (3,4),
   (3,5), (3,7), (5,4), (5,5) and (5,7) also agree with `ss.out`.
4. **Proof steps as stand-alone lemmas** (not assuming (C0)). Checked: Fact F; Step 1 (the union
   is closed everywhere); Step 2 (location of the failure points of B and B'); Step 3 (different
   pairs); Step 4 (for k = 7, y ∼ q̄ when y ≁ x_1); and the Step 5 lemma (A_1 ∪ {q} is good
   whenever q ∼ x_1 and q̄ has a neighbour in A_1 ∪ {q}).
   (a) An explicit per-graph implementation checks all 1024 graphs for k = 5.
   (b) A bitset implementation checks **all** graphs H and **all** admissible pairs (A_1, A_2)
   for k = 3, 5, 7. Its admissible families reproduce C_1 and C_2 of item 1, and its k = 5
   counters equal those of (a). For k = 7 it covers 1,825,528 pairs (H, A_1, A_2), of which
   257,952 have x_2 ∈ A_1 and x_1 ∈ A_2; 5,224 failure points of B; 160 instances of Steps 3–4,
   all with y ≁ x_1, so Step 4 is exercised 160 times; and 5,239,984 instances of the Step 5
   lemma. There are 0 violations.
   (b) also checks that the chain of the proof always produces a good set. That set is one of
   A_1 ∪ A_2, B, B', {x_1}, and (k = 7) A_1 ∪ {q}. Missing cases: 0.
   Negative control: without the sets A_1 ∪ {q} of Step 5, exactly 160 cases remain uncovered.
   Referee 2's independent C program reports the same counts of pairs, failure points and
   Step 3/4/5 instances. Referee 1 also reports 0 chain failures and 160 non-vacuous Step 4 cases.
5. **G_9, G_11, G_13**: we check order 2k, Δ = k, δ = 2, the structure at v, γt = k, and
   γt(G − u) = k − 1 for every u (exact branching search). We also check all explicit witness sets
   of §5 and Lemma 3.3.

The script ends with `ALL CHECKS PASSED`. No claim of §§2–5 depends on these computations. We did
not produce the task's fallback, a DRAT-certified SAT proof, because a complete hand proof is
available. See §9 for an independent DRAT certificate reported by a referee.

## 7. Literature status

* **Read in full:** the preprint `../preprint/main.tex` (all sections) and its ancillary
  `README.txt`, `structsearch.py`, `ss.c` and their outputs.
* **Read (relevant parts of the LaTeX source, arXiv:1001.0797v1):** from SKKL we read the
  abstract; the introduction with Theorem 2 (label `mainthm0`); the section on m = 4 and odd
  m ≥ 9, with Theorem 14 (label `mainthm5`: the construction of Figures 3–4) and Corollary 15; and
  the closing remark that lists the open cases Δ = 5, 7, 9 for m = 5 and Δ = 7, 9, 11 for m = 7.
  *Numbering:* all theorem-like environments of SKKL share one counter. In order they are
  Problem 1, Theorem 2, Proposition 3, Lemmas 4–9, Theorem 10, Lemma 11, Theorem 12,
  Corollary 13, Theorem 14 and Corollary 15. An earlier version of this note wrongly called
  Theorem 14 "Theorem 5", after its LaTeX label. The published version (Discrete Appl. Math.) was
  not consulted and may number differently.
  SKKL's Theorem 14 (odd m ≥ 9, odd Δ ≥ m) and Corollary 15 (for odd m ≥ 9 a graph exists iff
  Δ ≥ m − 1) contain the existence part of Corollary 3. Part of their verification is left to
  the reader ("one can similarly show"). Our Theorem 2 gives a complete proof for the same
  construction with Δ = k, and `verify.py` checks it for k = 9, 11, 13.
* **Not accessible:** Y. Wang and C. Wang, *The existence problem of k-γt-critical graphs*,
  Graphs Combin. 32 (2016) 377–402, doi 10.1007/s00373-015-1554-1. We queried the OpenAlex record
  on 30 Nov 2026: it has no abstract, is closed access, and lists no citing works. Referee 2 also
  could not reach the publisher's page. We know only the abstract excerpts quoted (unverified) in
  the preprint. They say that "the existence of Δ(G) = 7, 9 for k = 7 are presented". So the
  paper very likely treats (7,7), and **it may already contain the non-existence for (7,7)**. If
  it claims existence for (7,7), Theorem 1 contradicts it.
* **Known only through SKKL's summary:** Mojdeh–Rad (k = 3, Δ ∈ {3, 5}), Chen–Sohn (k = 3, Δ = 7
  and odd Δ ≥ 9), Goddard–Haynes–Henning–van der Merwe.
* Searches of arXiv (export API) and OpenAlex found no other work on these cases. Two other works
  cite SKKL, a 2015 University of Victoria dissertation and a 2016 Trans. Comb. paper. We could not
  read them. Judging from their titles and available abstracts (as reported in the preprint and by
  referee 2), they do not treat the order-(Δ + k) problem.

**What is new.** This is relative to the literature we could access, SKKL and the preprint.
Wang–Wang 2016, whose abstract indicates that it treats (7,7), could not be checked.
(i) A short, human-checkable proof that (7,7) is impossible. In the literature we could access,
the only treatment of (7,7) was the preprint's uncertified computer search, Computer result 5.4.
(ii) One argument that covers k = 3, 5 and 7. It differs from the preprint's c_1/c_2 argument
for (5,5).
(iii) A complete write-up of the verification of SKKL's construction for Δ = k (Theorem 2).
*Not new:* that the case Δ = k has graphs for every odd k ≥ 9, so that the suggested general
theorem is false. This follows directly from SKKL Theorem 14 and Corollary 15. Corollary 3 only
combines that with Theorem 1 and the known cases k = 3, 5.

## 8. Caveats

* **Priority:** Wang–Wang (2016) could not be read and may already settle (7,7) (§7).
* Theorem 1 relies on Lemma 2.2 (SKKL's structure lemma), whose full proof is reproduced in §2.
  The exhaustive computations of §6 also rely on it: they search only graphs with this structure.
* "Order Δ(G) + k" with Δ = k means order 2k; the hypothesis δ(G) ≥ 2 is essential (without it,
  the corona cor(K_7) is a connected 7-γt-critical graph of order 14 = Δ + 7, as noted in the
  preprint's Remark 2.3).
* The status of the other five cases quoted in §0 is taken from the preprint and was not re-proved
  here.

## 9. Response to referees

Both referees re-derived §§2–5 line by line and found no gap in the mathematics. Their exhaustive
computations, in their own C code, agree with ours. None of the issues raised affects a proof, so
the mathematical content of §§2–5 is unchanged. We changed the following.

**Referee 1 (proof).**
1. *SKKL numbering.* Correct. SKKL's environments share one counter, so the existence result for
   odd m ≥ 9 is **Theorem 14**; "Theorem 5" came from its LaTeX label `mainthm5`. We recounted the
   environments in `dl/skkl.tex`, changed every occurrence, and recorded the counting in §7.
2. *Novelty overstated.* Correct. §0 now has a prominent priority caveat about Wang–Wang 2016.
   §7 now says the proof is new relative to the accessible literature (SKKL and the preprint),
   and that Wang–Wang 2016, whose abstract indicates it treats (7,7), could not be checked. We
   keep, explicitly qualified ("in the literature we could access"), the statement that the only
   treatment of (7,7) there was the preprint's computer search. That is a factual description of
   the sources we read.
3. *Typo "For U ⊆ V(G)".* Fixed in §1 ("For u ∈ V(G)").
4. *Lemma 3.3 was checked only on C0.* Correct for the previous version of `verify.py`. We
   strengthened the check rather than weakening the claim. `verify.py` §[2] now checks
   γt(G − u) ≤ k − 1 on **all** graphs H, for every u ∉ {x_1, x_2}, which is what Lemma 3.3 asserts.
   It passes for k = 3, 5, 7. The wording in §0 and §6 now separates the exact equalities
   (Lemmas 3.1, 3.2) from the universal statement (Lemma 3.3).
5. *Sampled step checks.* Replaced. `verify.py` §[4](b) now checks Fact F and Steps 1–5 as
   stand-alone lemmas over all 2^21 graphs and all admissible pairs, using bitsets over graphs in
   pure Python (a few seconds). It also checks that the chain of the proof always produces a good
   set (0 failures), with a negative control: without Step 5, 160 cases are missed. Our counters
   (1,825,528 pairs; 257,952 with x_2 ∈ A_1, x_1 ∈ A_2; 5,224 failure points; 160 Step-3/4
   instances; 5,239,984 Step-5 instances) coincide with the referees' independent counts. For
   k = 5 the bitset counters are cross-checked against the explicit per-graph implementation.

**Referee 2 (computation).**
1. *Novelty item (iii).* Correct. That non-existence for Δ = k fails from k = 9 on, so that the
   suggested general theorem is false, follows directly from SKKL Theorem 14 and Corollary 15. It is
   now described as recalled from SKKL (§0, §5, §7). The new content is the hand proof for
   k ≤ 7, together with a complete write-up of the verification of SKKL's construction for Δ = k.
2. *Wang–Wang 2016 unresolved.* Agreed. The caveat now appears in §0 (Priority caveat), §7
   and §8. We add the information that the paper is closed access and that the publisher page was
   not reachable for the referee either. We also mention the two other works that cite SKKL and
   could not be read (§7).
3. *Exhaustive step check.* Done; see Referee 1, item 5.
4. *Per-composition controls.* Done. `verify.py` §[3] now prints the count for every composition
   and compares it with `structsearch.out` (per composition type) and `ss.out` (totals and the
   number of graphs passing the degree filter). In particular, for (5,7) there are 8 labelled
   solutions in each of the four compositions of type (2,2),(2,1) and 0 elsewhere, 32 in total.
   This also explains the preprint's two numbers, 8 for program (A) and 32 for program (B). We
   added the controls (3,7): 0, (5,6): 562/30 per composition (1244 in total, matching the
   referee's count), and (7,6): 543.
5. *"Tested directly against the definition".* Correct. All exhaustive checks, ours and the
   preprint's, search only graphs with the SKKL structure, so they depend on Lemma 2.2. §6 now
   opens with a scope paragraph, the header of `verify.py` says the same, and §8 lists it as a
   caveat. The hand proof is not affected, since it proves Lemma 2.2 (§2).
   The referee also reports a SAT encoding of the full problem that does **not** use Lemma 2.2:
   only vertex 0 has degree Δ, all degrees lie in [2, Δ], and lex-leader symmetry breaking is
   applied. For (7,7) the referee reports UNSAT with a DRAT proof verified by drat-trim. We have
   not re-run or inspected this encoding, so we cite it only as the referee's independent report.
   No claim of this note depends on it.
6. *Typo in §1.* Fixed (same as Referee 1, item 3).

We found no point on which a referee is wrong. One small precision: referee 2 calls SKKL's existence
theorem "Theorem 5", after its LaTeX label. In arXiv:1001.0797v1 it is printed as Theorem 14
(Referee 1, item 1), and this note uses that number.
