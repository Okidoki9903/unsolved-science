# FORM-21890: Lean 4 reduction for a question settled by its own source

**Type: reduction (formalization of a known answer, with a different ring). Nothing here is claimed as a new solution.**

## The question and its answer in print

Source: Đặng Võ Phúc, *On an open question concerning idempotent matrices over GCD domains*, J. Algebra Appl. (2028) 2850106, published online 24 November 2026, DOI 10.1142/S021949882850106X. The abstract (Crossref record):

> We give a negative answer to Călugăreanu and Lee's question of whether every idempotent matrix over a commutative GCD domain is similar to a standard diagonal idempotent. For the real two-sphere coordinate ring A = ℝ[x,y,z]/(x² + y² + z² − 1), we prove that A is a UFD using Nagata's criterion. The idempotent E = I₃ − vvᵗ, where v = (x,y,z)ᵗ, has the rank-two algebraic tangent module as its image. This module is not free, by the Hairy Ball Theorem. Adjoining zero blocks yields counterexamples in every size n ≥ 3, answering the open question and disproving the stated 3 × 3 diagonalization theorem. Over commutative domains, diagonal similarity to standard diagonal idempotents in every finite matrix size is equivalent to projective-freeness.

(In the Crossref record the formulas are placeholders. They are taken from the publisher preview on ResearchGate, publication 417567566.) The question is attributed to Călugăreanu and Lee. The preview's reference list contains their *Rickart matrices over commutative rings* (2026), which was not read. So the question in the title is settled by the paper itself. Only the abstract and the first page could be read, so whether the paper leaves other questions open is not known to us.

## What is proved in Lean

```lean
/-- The ring `ℝ[a, b, c]` localized at `a² + b² + c²`. -/
abbrev R : Type := Localization.Away N

theorem counterexample :
    IsDomain R ∧ UniqueFactorizationMonoid R ∧ Nonempty (GCDMonoid R) ∧
      ∀ n : ℕ, 3 ≤ n → ∃ F : Matrix (Fin n) (Fin n) R, F * F = F ∧
        ∀ (P : GL (Fin n) R) (d : Fin n → R),
          (P⁻¹ : GL (Fin n) R).val * F * P.val ≠ diagonal d

theorem question_false :
    ¬ ∀ (A : Type) [CommRing A] [IsDomain A], Nonempty (GCDMonoid A) →
      ∀ (n : ℕ) (F : Matrix (Fin n) (Fin n) A), F * F = F →
        ∃ (P : GL (Fin n) A) (r : ℕ),
          (P⁻¹ : GL (Fin n) A).val * F * P.val = diagonal fun i => if i.val < r then 1 else 0
```

The second theorem is the negative answer to the question as quoted. The first is the statement for all sizes n ≥ 3, with "similar to no diagonal matrix" instead of "to no standard diagonal idempotent".

| Paper | Lean |
|---|---|
| commutative GCD domain | `CommRing`, `IsDomain`, `Nonempty (GCDMonoid A)` |
| idempotent matrix | `F * F = F` |
| similar | conjugate by `P : GL (Fin n) A` |
| standard diagonal idempotent | `diag(1,…,1,0,…,0)` with `r` ones |

## What differs from the paper

The paper uses the coordinate ring of the sphere and proves that it is a UFD with Nagata's criterion. The ring here is ℝ[a,b,c] with 1/(a² + b² + c²) adjoined, and the idempotent is I₃ − v vᵗ/|v|². Unique factorization is then immediate, being a localization of a polynomial ring. Restricting to the unit sphere gives the same topological obstruction. The idea (the tangent bundle of the sphere as a projective module that is not free) is the idea of the paper, whose reference list includes Swan's *Vector bundles, projective modules and the K-theory of spheres*. Only the choice of ring is different.

Proof. If P⁻¹(E ⊕ 0)P is diagonal, its entries are idempotents of a domain, so 0 or 1, and some entry is 1 because E ≠ 0. The corresponding column of P is fixed by E ⊕ 0, so it is (c, 0) with v·c = 0, and it is unimodular because P is invertible. Restricting c to the unit sphere gives a continuous tangent vector field without zeros. `no_tangent_field` refutes this: in the frame (e_θ, e_φ) the field becomes a nowhere zero complex function u(θ, φ) with a continuous logarithm on ℝ². The winding number of φ ↦ u(θ, φ) does not depend on θ, but it is −1 at the north pole and 1 at the south pole.

## Searches (2026-11-30)

OpenAlex and Crossref records of the paper, arXiv API (title phrase and author, no hit), web searches for the title and for Călugăreanu and Lee's question, Călugăreanu's preprints page. The local `submissions/` folder had nothing on this ID. Open pull request 2746 named it in its title when the list was first made, but its files and current title cover FORM-21823 only.
