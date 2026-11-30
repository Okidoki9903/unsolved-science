# FORM-20295: Lean 4 formalization of the published Nordhaus-Gaddum bound for quorum colorings

**This formalizes a published result; nothing here is new.** All mathematical credit belongs to
Rafik Sahbi and Mustapha Chellali.

## Problem

The problem comes from S. M. Hedetniemi, S. T. Hedetniemi, R. Laskar and H. M. Mulder, *Quorum
colorings of graphs*, AKCE Int. J. Graphs Comb. 10 (2013) 97-109. It is Problem 10 and
Conjecture 26 in the preprint EI 2012-20, p. 12. [SC] restates it on p. 295 as Problem 2 and
Conjecture 1:

- find good Gaddum-Nordhaus bounds for ψq(G) + ψq(Ḡ) and ψq(G) × ψq(Ḡ);
- conjecturally, `4 <= ψq(G) + ψq(Ḡ) <= n + 2` for every graph G of order n >= 4.

**Definitions** ([SC] p. 294).

- A partition {V_1, ..., V_k} of V(G) is a **quorum coloring** if, for every vertex v, at least half
  of the closed neighbourhood N[v] = N(v) ∪ {v} has the color of v.
- Its **order** is k, the number of classes.
- **ψq(G)** is the largest order of a quorum coloring.
- Ḡ is the complement of G.

## Answer (published)

[SC] R. Sahbi and M. Chellali, *On some open problems concerning quorum colorings of graphs*,
Discrete Applied Mathematics 247 (2018) 294-299, https://doi.org/10.1016/j.dam.2018.03.060.

- **Theorem 10** (p. 296): for every graph G of order n, `ψq(G) + ψq(Ḡ) <= n + 2`, and the bound is
  sharp for even n. The proof (p. 297) names P_4 and the complete graphs of even order as the sharp
  examples.
- **Corollary 11** (p. 297): `ψq(G) ψq(Ḡ) <= ((n + 2)/2)^2`, which P_4 attains.

So the upper half of the conjecture is true. The paper says the lower half is still open
(pp. 297-298), and this package does not touch it.

## What `QuorumNordhausGaddum.lean` proves (namespace `FORM20295`)

**Definitions.**

- `closedNbhd G v` is N[v].
- A coloring is a map `c : V → ℕ`; its classes are its nonempty fibres.
- `IsQuorumColoring G c` says `|N[v]| ≤ 2·|{u ∈ N[v] | c u = c v}|` for every v.
- `order c` is the number of colors used.
- `quorumColoringNumber G` is the `sSup` of the orders of quorum colorings. It is attained
  (`exists_order_eq_quorumColoringNumber`) and is at most |V|.

**Main results.**

- **`theorem10`**: for every finite simple graph G,
  `quorumColoringNumber G + quorumColoringNumber Gᶜ ≤ Fintype.card V + 2`.
- **`order_add_order_le`**: the same bound for any quorum coloring of G together with any quorum
  coloring of Ḡ.
- **`theorem10_sharp_even`**: for every even n ≥ 2, `ψq(K_n) + ψq(K̄_n) = n + 2` on `Fin n`.
  - For K_n, the two halves give a quorum coloring of order 2.
  - For K̄_n, every coloring is a quorum coloring.
- **`corollary11`**: `(ψq G : ℝ) * ψq Gᶜ ≤ ((n + 2) / 2) ^ 2`. `corollary11_nat` states
  `4·ψq(G)·ψq(Ḡ) ≤ (n + 2)^2`.
- **`P4_sharp`**: for `P4 = pathGraph 4`, `ψq(P4) = ψq(P4ᶜ) = 3`. So P_4 attains both bounds:
  6 = 4 + 2, and 9 = ((4 + 2)/2)^2.

**Supporting result.** `quorumColoringNumber_eq_card_iff`: `ψq(G) = n ↔ ∀ v, deg v ≤ 1`. This is
[SC] Theorem 2, recalled from Hedetniemi et al.

All declarations use only `propext`, `Classical.choice` and `Quot.sound`.

## How the proof works

The Lean proof is **not the paper's case analysis**. It is a short double count.

1. Let a and b be the sizes of v's classes in quorum colorings of G and of Ḡ. Then
   |N_G[v]| ≤ 2a and |N_Ḡ[v]| ≤ 2b. Since |N_G[v]| + |N_Ḡ[v]| = n + 1, this gives a + b ≥ ⌊n/2⌋ + 1.
2. A coloring has Σ_v 1/|class(v)| classes.
3. For each vertex, 1/a + 1/b ≤ 1 + 1/⌊n/2⌋.
4. Summing over the vertices gives order + order' ≤ n + n/⌊n/2⌋. This is n + 2 for even n, and
   less than n + 3 for odd n ≥ 5.
5. n ≤ 2 is immediate. For n = 3 the sum could only reach 6 if every vertex had degree 1, which the
   handshake lemma rules out.

The theorem proved is the one the paper states. Only the route differs.

## Not formalized

- **Theorem 9** (QUORUM-K is NP-complete). Mathlib has no framework for polynomial-time
  reductions.
- **Section 5**: Theorem 15 and Corollaries 14 and 16-18, the paper's answer to Question 3 on
  ψq(G ∘ K_1). Corollary 14 needs Stiebitz's degree-constrained decomposition theorem, which is not
  in Mathlib.
- **The Section 2 bounds** as separate statements: Propositions 4, 5 and 7, Theorem 6 and
  Corollary 8.
- **Open questions**: Question 12 and the lower bound of the conjecture, which the paper leaves
  open.

## Reading choices

1. A partition is encoded as a coloring `c : V → ℕ`, the same thing up to renaming colors. Its
   order is the number of colors used. Natural-number colors never cap that count.
2. "At least half" is written as `|N[v]| ≤ 2·|same color in N[v]|`, with no division.
3. Graphs are Mathlib `SimpleGraph`s on a finite vertex type, and Ḡ is Mathlib's `Gᶜ`.
4. "Sharp for even n" is read as n ≥ 2. With no vertices both numbers are 0.
5. The paper claims nothing about sharpness for odd n, and no odd-n claim is formalized. A brute-force
   check outside the package finds that n + 2 is attained at n = 3 and n = 5, for example by P_3.

## Limits

- Checked with Lean 4.33.1 and Mathlib v4.33.1, not the site's 4.36.0. The proofs use `omega`,
  `linarith`, `nlinarith`, `linear_combination`, `norm_num`, short `rw` chains, and `decide` on
  `Fin 4` for the P_4 colorings.
- [SC] was read in full in the publisher's open-archive viewer; no copy is kept.
- The problem source was read in its EI 2012-20 preprint form; the AKCE journal version was not
  read.
