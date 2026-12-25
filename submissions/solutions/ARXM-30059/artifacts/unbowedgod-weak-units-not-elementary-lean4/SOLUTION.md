# Complete representability on weak units is not an elementary property (every infinite dimension)

Problem: ARXM-30059, T. Sayed Ahmed, *On some open problems in algebraic logic*, arXiv:1304.1149
(the PDF is titled *On completions, neat atom structures, and omitting types*).

## The question in the source

Main result (5) characterizes the countable algebras of infinite dimension that have a complete
representation on weak units, and adds:

> (the question remains whether this class is elementary, the Hirsch Hodkinson example depending on a
> cardinality argument does not works when our units are weak spaces.)

It comes back in the section on omitting types:

> This is a new theorem, giving a characterization of completely representable algebras on weak unit,
> and raises a natural question, namely, is the class of infinite dimensional representable on weak
> units elementary.

## Answer

No, in every infinite dimension α. `WeakUnits.lean` proves:

* `elementary_pair`: an algebra `B` that is not completely representable on weak units and an
  elementary substructure of `B` that is completely representable on weak units.
* `not_elementary`: no first-order theory in the language of cylindric algebras of dimension α has
  exactly the algebras that are completely representable on weak units as its models.
* `not_closed_under_elementary_equivalence`: the class is not closed under elementary equivalence.

Definitions used (they follow Henkin-Monk-Tarski 3.1.2 and Definition 4.1 of arXiv:1408.3282, where the
author later fixed the notion):

* weak space `^αW^(p)`: all `α`-sequences in `W` that differ from `p` at finitely many places;
* generalized weak space: a union of pairwise disjoint weak spaces (`IsGws`);
* complete representation: an injective homomorphism into the full set algebra of a generalized weak
  space that carries every existing meet to the intersection (`IsRep`, `CompletelyRepresentable`).

## Proof

Atoms. An atom (`Net`) is a finite complete graph whose vertices carry labels from `α` (every label is
used once, a vertex may carry many), a type from a set `I`, and whose edges are coloured by natural
numbers with no monochromatic triangle. `c_i` forgets the vertex of label `i` and puts it back in any
way; `d_ij` says that `i` and `j` label the same vertex. The algebra `Alg α I` consists of the sets of
atoms that are invariant under all permutations of `I` fixing some finite set of types.

1. Elementary substructure. Let `I₀` be an infinite subset of `I`. The sets supported in `I₀` form a
   subalgebra. If a formula with parameters supported in a finite `F ⊆ I₀` has a solution with support
   `G`, a permutation of `I` that fixes `F` and moves `G` into `I₀` is an automorphism that fixes the
   parameters and moves the solution into the subalgebra. So the Tarski-Vaught test holds
   (`sub_elementary`).
2. Positive part. If `I₀` is countably infinite there is a countable set with types in `I₀` and a
   colouring without monochromatic triangles that realizes every consistent one-point extension of a
   finite subset (`gcol_ext`; infinitely many colours leave a fresh one at every step). The sequences of
   finite range in it form a generalized weak space, and sending an element to the sequences whose net
   lies in it is a complete representation (`sub_completelyRepresentable`).
3. Negative part. In a representation on weak units that preserves the meet of the coatoms, every point
   lies in the image of a singleton `{a}`. Moving finitely many coordinates shows that the base of a weak
   space is coloured by natural numbers without a monochromatic triangle and realizes all types of `I`.
   By Erdős-Rado (proved directly: a point is determined by the ordered set of colours on its branch of
   the Erdős-Rado tree, `code_injective`), the base has at most `2^ℵ₀` points. So there is no such
   representation when `I` has more than `2^ℵ₀` elements (`not_completelyRepresentable`).

Take `I` with more than `2^ℵ₀` elements and `I₀ ⊆ I` countably infinite.

## Prior art

* The method (infinitely many colours without monochromatic triangles, Erdős-Rado) is that of Hirsch
  (J. Symb. Logic 72, 2007, Remark 31) and Hirsch-Hodkinson.
* For ordinary (square) units in infinite dimension, non-elementarity is the Hirsch-Hodkinson
  cardinality argument the source quotes. It does not apply to weak units; the author repeats it for
  square units in arXiv:1307.1016 (Example 2.36) and in Bull. Sect. Logic 50 (2021).
* Closest statements. arXiv:1307.1016 (July 2013) claims, in Theorem 2.34, that countable atomic
  algebras in S_c Nr_ω CA_{ω+ω} are completely representable on weak units, and, in Example 2.35, that
  for every infinite α some uncountable atomic `B` in Nr_α CA_{α+ω} is not completely representable "even
  on weak units". The same two statements are Theorems 4.2 and 5.1(5) of arXiv:1408.3282, and the second
  is repeated in arXiv:1308.6165. If both are accepted, a Löwenheim-Skolem argument answers the question
  for countable α. We found no statement of that conclusion in them. The proof of Example 2.35 takes `B` to
  be an ultraproduct of algebras `C(k)` and uses `Nr_n B = C(n)`; by the computation given there `Nr_n B`
  is an ultrapower of `C(n)`, which is a proper extension because the ultrafilter is countably
  incomplete. In arXiv:1408.3282 the same step is the claim that the diagonal embedding of `C(m)` is
  complete. We could not justify this step and do not use it.
* We found no paper that states whether the class is elementary for weak units in infinite dimension.
  The 2022 paper in Period. Math. Hungar. (doi 10.1007/s10998-022-00477-3) treats weak set algebras in
  infinite dimension and was not accessible to us in full.

## Scope

* Dimension: every infinite index set `α`. Algebras are structures on a `Type` (universe 0).
* The answer is about the class of all algebras that are completely representable on weak units. Read
  literally, a class of countable algebras only is never elementary (Löwenheim-Skolem). Whether the
  countable members are the countable models of some theory is not settled here: the algebra `B` is
  uncountable.
* The related question in arXiv:1408.3282, whether some countable atomic RCA_ω is not completely
  representable by generalized weak set algebras, is not addressed.
* `B` is elementarily equivalent to a representable algebra, so it satisfies all equations of RCA_α.

## Check

```
python tools/lean_check.py submissions/solutions/ARXM-30059/artifacts/unbowedgod-weak-units-not-elementary-lean4/WeakUnits.lean
```
