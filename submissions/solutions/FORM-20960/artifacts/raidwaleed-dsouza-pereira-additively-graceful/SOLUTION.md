# FORM-20960: Lean 4 formalization of D'Souza and Pereira's answers to four open problems on graceful labelings

**This is a formalization of a published result, not a new one.** All mathematical credit belongs
to Brian D'Souza and Jessica Pereira.

[DP] B. D'Souza and J. Pereira, *Additively graceful signed graphs on complete graphs and some open
problems resolved*, Ars Combinatoria 167 (2026) 29-43, https://doi.org/10.61091/ars167-02
(open access, CC BY 4.0).

## Problems (quoted from [DP], p. 33)

- **1.17** (from Chartrand-Lesniak-Zhang): "By definition, a vertex labeling f of G which realizes
  grac(G) must have f(v) = grac(G) for some vertex v, but it is not known whether an edge of G must
  then be labeled grac(G)."
- **1.18:** "If G is graceful, then ecg(G) = q, but it is not known if the converse is true."
- **1.19** (from Pereira-Singh-Arumugam, DAM 2020): "Is it true that grac(G) − q = q − ecg(G) for
  all graphs?"
- **1.21:** "If an all positive signed graph is additively graceful, then is it graceful as a graph?"

The definitions (graceful labeling, Def. 1.2; additively graceful signed graph, Def. 1.9;
gracefulness grac, Def. 1.15; r(f) and ecg, Def. 1.16) are quoted in `STATEMENT.md`.

## Answer (published): no, to all four

The witness is the connected graph `G = K̄₂ + (K₂ ∪ K₂)`: two non-adjacent vertices joined to two
disjoint edges, with 6 vertices and q = 10 edges. Theorem 3.2 of [DP] says `G` is not graceful, but
the all-positive signed graph on `G` is additively graceful. The witness labeling is Figure 3(a):
11 and 0 on `K̄₂`, 2 and 6 on one `K₂`, 1 and 8 on the other. Its edge labels are exactly 1, ..., 10.
Corollary 3.3 gives grac(G) = 11. On p. 42, [DP] reads off ecg(G) = 10 = q from the same labeling,
which settles 1.17, 1.18 and 1.19. Theorem 3.2 itself settles 1.21.

## What `DSouzaPereiraAdditivelyGraceful.lean` proves (namespace `FORM20960`)

- **Definitions:** `IsGracefulLabeling` and `IsGraceful` (Def. 1.2). `IsAddGracefulLabeling` and
  `IsAddGraceful` (Def. 1.9, in general, with sums on negative edges, absolute differences on
  positive edges, and labels up to m + ⌈(n+1)/2⌉). `grac` (Def. 1.15). `rOf` and `ecg` (Def. 1.16).
- **`G`**, on `Fin 6`. `G_adj_iff` states its join structure, and `G_card_edges` gives q = 10.
  It also has `G_connected` and `G_no_isolated`.
- **`G_not_graceful`:** `G` has no graceful labeling.
- **`G_addGraceful`:** the labeling `f₀` of Figure 3(a) is an additively graceful labeling of the
  signed graph `(G, ⊥)` (all edges positive, m = 10, n = 0). `allPositive_spec` shows that `(G, ⊥)`
  is the all-positive signed graph on `G`. **`theorem_3_2`** combines the two.
- **`corollary_3_3`:** `grac G = 11`.
- **`ecg_G`:** `ecg G = 10`. It uses `rOf_le_card`, which says r(f) ≤ q for every labeling f of
  every finite graph, and `rOf_f₀ : rOf G f₀ = 10`.
- **`problem_1_17`:** the negation of "for every finite connected graph H without isolated vertices
  and every labeling realizing grac(H), some edge is labeled grac(H)". The instance `problem_1_17_G`
  says that `f₀` realizes grac(G) = 11 and has f₀(0) = 11, but no edge of `G` is labeled 11.
- **`problem_1_18`:** the negation of "ecg(H) = q implies H graceful", for finite connected H.
- **`problem_1_19`:** the negation of "grac(H) − q = q − ecg(H)" in ℤ, for finite connected H without
  isolated vertices. `problem_1_19_G` gives the values 1 and 0 for `G`.
- **`problem_1_21`:** the negation of "if the all-positive signed graph (H, ⊥) is additively
  graceful, then H is graceful", for finite connected H.

**How non-gracefulness is checked.** This part is not the paper's proof: Lemma 3.1 and the case
analysis of pp. 39-42 are replaced by an exhaustive search. The Boolean function `search` tries every
label in {0, ..., 10} for the vertices in the order 0, 2, 3, 1, 4, 5. After each choice it rejects
the partial labeling if the new vertex label repeats, or if a new edge label repeats. In total these
are the 15 vertex pairs and the 45 pairs of distinct edges. `search_eq : search = true` (no full
labeling survives) is proved by `decide +kernel`, so Lean's kernel evaluates the search itself. That
adds no axiom, unlike `native_decide`. `search_sound` and `G_not_graceful` then show that a graceful
labeling would pass every check. All other finite facts (about `f₀`, edge counts, adjacency) are
`decide` on `Fin 6`.

All theorems use only `propext`, `Classical.choice` and `Quot.sound`. `search_eq` uses no axiom at
all.

**Independent sanity check, not part of the proof.** `check_bruteforce.py` (Python, standard library
only) is a brute force over all injective labelings. It found 0 with labels in {0..10} and distinct
edge labels. It found 768 with labels in {0..11}, of which 64 have edge labels exactly {1..10}. This
agrees with Theorem 3.2 and Corollary 3.3.

## Reading choices

- Labels are natural numbers, matching {0, ..., q} and ℕ ∪ {0}. Edges are unordered pairs `s(u, v)`,
  and "distinct edges receive distinct labels" is injectivity of the label on them.
  `absDiff_eq_natAbs` checks that the label `absDiff x y` equals |x − y|.
- A signed graph is a pair of edge-disjoint simple graphs: positive edges and negative edges. The
  all-positive signed graph on `G` is `(G, ⊥)`. ⌈(n+1)/2⌉ is written `(n + 2) / 2`, and
  `ceilHalf_le_iff` characterizes it as that ceiling.
- In Def. 1.16, "{1, ..., r(f)} ⊂ f*(E)" is read as ⊆. The paper's own uses force this: ecg(G) = 10
  for f*(E) = {1, ..., 10}, and "if G is graceful then ecg(G) = q". The f in ecg are injective,
  following the convention on p. 30 that a vertex labeling is an injective map.
  r(f) = sup{r : {1..r} ⊆ f*(E)} and ecg = sup over f of r(f).
- `grac` is defined for every graph. The paper restricts it to graphs without isolated vertices,
  and `G` has none.
- The join `+` is not defined in [DP]. We use the standard meaning, which Figure 3(a) draws. `G` is
  given concretely on `Fin 6`, not through a general join construction.

## Not formalized

Section 2 of [DP]: Theorem 2.2 (all-positive `K_p`), Theorem 2.3 (necessary conditions for signed
graphs on `K_p`), Theorem 2.5 and Table 1. Also not formalized: Lemma 3.1 and the paper's own case
analysis, the disconnected examples of Figure 5, and the remark that `G` is pseudo graceful. The
background facts "graceful ⇒ ecg = q" and "graceful ⇔ grac = q" are not needed and not proved. The
sources of the problems and definitions ([1], [8], [9] of [DP]) were not read; we use them as [DP]
restates them.

## Limits

Compiled with Lean 4.33.1 and the local Mathlib, not with the site's 4.36. The final compile through
the shared wrapper took 18.8 s of CPU (29.9 s wall-clock), Mathlib import included; most of that is
the kernel evaluation of `search`. A test run also passed with `maxHeartbeats 50000`, because kernel
evaluation is not charged to the elaborator's heartbeats. The proofs avoid long `simp` chains, but
`decide` on `Fin 6`, `Sym2` and `SimpleGraph.edgeFinset` does depend on those instances still
reducing in later Mathlib versions.
