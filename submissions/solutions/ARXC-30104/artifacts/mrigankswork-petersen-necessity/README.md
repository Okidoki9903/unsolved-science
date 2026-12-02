# ARXC-30104, partial result: the three conditions of section 3.A are necessary (Petersen graph, and every Moore graph of diameter 2 and degree at least 7)

**Scope.** This entry bundles several questions of C. E. Frasser, arXiv 2202.10663. This submission settles the following and nothing else (items 1 and 2: 30 November 2026; item 3 added on 1 December 2026):

1. **Section 3.A, first statement (necessity).** Let G be a graph homeomorphic to the Petersen graph. If G is geodetic, then (1) each path composed of two successive segments is a geodesic, (2) each cycle
   containing five segments has odd length, (3) all cycles containing six segments have equal length. The conditions were known to be sufficient; the paper conjectures that they are necessary.
   **Proved in Lean 4** (`Necessity.lean`, theorem `GeodeticPetersen.necessity`) and by a human-readable proof without computation.
2. **Question 3.B.1 (labelled count).** The number of labelled geodetic subdivisions of the Petersen graph of diameter d is C(d+3,5). Human-readable proof without computation; **not in Lean**.

3. **Section 3.A, second statement (necessity), every Moore graph of diameter 2 and degree k >= 7.** If a graph homeomorphic to such a graph (Hoffman-Singleton; degree 57 if it exists) is geodetic, then all its segments have one common odd length; in particular the
   three conditions hold. **Two-page human proof without computation, and Lean 4** (`GeodeticMoore.uniform`, `GeodeticMoore.necessity`, axioms `propext`, `Classical.choice`, `Quot.sound`; built and replayed by GitHub Actions):
   <https://github.com/mrigankswork/geodetic-petersen-necessity/tree/main/moore-diameter-two>
   For Hoffman-Singleton there is also an independent computer-assisted proof (28 LRAT certificates, `lrat-check` and `cake_lpr`): <https://github.com/mrigankswork/geodetic-petersen-necessity/tree/main/hoffman-singleton>.
   That the Hoffman-Singleton lengths *satisfying the conditions* are uniform and odd was shown earlier in pull request #2124 (NOELOO6); new is that the conditions are necessary. No code for this item is added to this repository.

With K4 (Theorem 2 of Frasser and Vostrov, after Stemple; not re-proved) and the known non-existence of other Moore graphs of degree at least 3 except K_n, n >= 5 (Hoffman and Singleton; Damerell; Bannai and Ito; cited), items 1 and 3 settle the necessity conjecture of section 3.A as stated there (k >= 3).

**Not settled here:** whether a Moore graph of degree 57 exists (item 3 is conditional there), isomorphism classes, and every other question of the paper.

Full texts, modular Lean files, independent Python checks and a continuous-integration run with a kernel replay: <https://github.com/mrigankswork/geodetic-petersen-necessity>
([necessity](https://github.com/mrigankswork/geodetic-petersen-necessity/blob/main/proofs/necessity.md), [count](https://github.com/mrigankswork/geodetic-petersen-necessity/blob/main/proofs/count.md)).

## The Lean statement
`Sub x` is the Petersen graph in which edge e receives x e new vertices. `Geodetic G` says that every two vertices are joined by exactly one walk whose length is their distance.
`Necessity : ∀ x, Geodetic (Sub x) → Cond1 x ∧ Cond2 x ∧ Cond3 x`, with the three conditions written out in `Cond1`, `Cond2`, `Cond3`. Axioms: `propext`, `Classical.choice`, `Quot.sound`. The edge list is
proved to be the Kneser graph K(5,2) (`petersen_eq_kneser`). That every subdivision of the Petersen graph is isomorphic to some `Sub x`, and that `IsCyc` describes exactly the cycles with five or six segments, is
not part of this file.

## Idea of the proof
For a branch vertex s let T_s be the set of segments on geodesics from s, a spanning tree. If f = wz is not in T_s then x_f + d(s,w) + d(s,z) is odd; this gives the parity rule that T_s omits an odd
number of the edges of a 5-cycle if and only if the cycle has odd length. A second lemma compares two segments that are not on each other's geodesics. These show that every segment is a geodesic, that no geodesic has four segments, that all 5-cycles
are odd, and that a non-geodesic path of two segments forces a 5-cycle all of whose turns are non-geodesic, which is impossible.

## Credit
- Frasser and Vostrov, arXiv 1611.01873: the conditions, their sufficiency, and the belief that they are necessary.
- NOELOO6, pull request #2124: the labelled count and the isomorphism-class count *inside the sufficient family*, the counterexample to Remark 4 of Frasser and Vostrov, and the Hoffman-Singleton cycle system.
  That submission leaves necessity open; this one adds it. The two are complementary.
- unbowedgod, pull request #1333: the specification audit asking which subdivisions count as equal. Here "labelled" means length vectors on the fixed Petersen graph.

The proofs were found and checked with AI assistance (Claude; reviewed by Google Gemini). They have not been peer reviewed, and no human expert has read them yet.

Licence of the files in this folder: MIT (Lean), CC BY 4.0 (text), as in the linked repository.
