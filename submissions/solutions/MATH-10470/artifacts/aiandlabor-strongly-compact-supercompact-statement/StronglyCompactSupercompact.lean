import Mathlib

/-!
# Consistency strength of strongly compact and supercompact cardinals (MATH-10470)

Formalization of the catalog question: does the consistency of the existence of a strongly
compact cardinal imply the consistency of the existence of a supercompact cardinal?

The language of set theory is the first-order language with a single binary relation, membership.
The ZFC axioms are written as sentences and schemas of that language, and consistency of a theory
is expressed as satisfiability. Strong compactness and supercompactness are expressed through
ultrafilters on the set P_k(lam) of subsets of lam of size less than k: a strongly compact
cardinal k is an uncountable cardinal such that for every cardinal lam >= k there is a
k-complete fine ultrafilter on P_k(lam), and a supercompact cardinal additionally requires that
ultrafilter to be normal.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - Wikipedia, Strongly compact cardinal:
    <https://en.wikipedia.org/wiki/Strongly_compact_cardinal>
  - Wikipedia, Supercompact cardinal:
    <https://en.wikipedia.org/wiki/Supercompact_cardinal>
- **Author:** AIandLabor
- **Status:** Open question. Every supercompact cardinal is strongly compact, so the converse
  consistency implication is the open direction. This file defines the ZFC axioms, the predicates
  for strongly compact and supercompact cardinals, and the implication between the two consistency
  statements, and proves that consistency is monotone and that the implication yields the
  consistency of ZFC with a supercompact cardinal from the consistency of ZFC with a strongly
  compact cardinal. It does not settle the question.
-/

open FirstOrder Language

inductive setRel : ℕ → Type
  | mem : setRel 2
  deriving DecidableEq

protected def Language.setTheory : Language := ⟨fun _ => Empty, setRel⟩
  deriving IsRelational

namespace SetLang

open scoped FirstOrder

abbrev L := Language.setTheory

abbrev memR : L.Relations 2 := .mem

def mem {n : ℕ} (x y : L.Term (Empty ⊕ Fin n)) : L.BoundedFormula Empty n :=
  memR.boundedFormula₂ x y

def eq {n : ℕ} (x y : L.Term (Empty ⊕ Fin n)) : L.BoundedFormula Empty n :=
  Term.bdEqual x y

abbrev bv {n : ℕ} (i : Fin n) : L.Term (Empty ⊕ Fin n) := Term.var (Sum.inr i)

abbrev bvn {n : ℕ} (i : ℕ) (h : i < n) : L.Term (Empty ⊕ Fin n) := bv ⟨i, h⟩

/-- Lift a term by k binders added at the end. -/
def up {n : ℕ} (k : ℕ) (t : L.Term (Empty ⊕ Fin n)) : L.Term (Empty ⊕ Fin (n + k)) :=
  t.liftAt k n

/-- x ⊆ y. -/
def subsetF {n : ℕ} (x y : ℕ) (hx : x < n := by omega) (hy : y < n := by omega) :
    L.BoundedFormula Empty n :=
  ∀' (mem (bvn n (by omega)) (up 1 (bvn x (by omega))) ⟹
    mem (bvn n (by omega)) (up 1 (bvn y (by omega))))

/-- p = {x, y}. -/
def upairF {n : ℕ} (p x y : ℕ) (hp : p < n := by omega) (hx : x < n := by omega)
    (hy : y < n := by omega) : L.BoundedFormula Empty n :=
  ∀' (mem (bvn n (by omega)) (up 1 (bvn p (by omega))) ⇔
    (eq (bvn n (by omega)) (up 1 (bvn x (by omega))) ⊔
      eq (bvn n (by omega)) (up 1 (bvn y (by omega)))))

/-- p = (x, y), Kuratowski. New variables: n = {x}, n+1 = {x, y}. -/
def opairF {n : ℕ} (p x y : ℕ) (hp : p < n := by omega) (hx : x < n := by omega)
    (hy : y < n := by omega) : L.BoundedFormula Empty n :=
  ∃' ∃' (
    upairF n x x (n := n + 2) ⊓
    upairF (n + 1) x y (n := n + 2) ⊓
    upairF p n (n + 1) (n := n + 2))

/-- p is an ordered pair. -/
def isOpairF {n : ℕ} (p : ℕ) (hp : p < n := by omega) : L.BoundedFormula Empty n :=
  ∃' ∃' (opairF p n (n + 1) (n := n + 2))


end SetLang

namespace SetLang

@[instance_reducible]
def zfStructure : L.Structure ZFSet.{0} where
  RelMap | .mem => fun x => x 0 ∈ x 1

attribute [local instance] zfStructure

@[simp] theorem realize_mem {n : ℕ} {x y : L.Term (Empty ⊕ Fin n)}
    {v : Empty → ZFSet.{0}} {xs : Fin n → ZFSet.{0}} :
    (mem x y).Realize v xs ↔ x.realize (Sum.elim v xs) ∈ y.realize (Sum.elim v xs) := by
  simp [mem, Relations.boundedFormula₂, Relations.boundedFormula, BoundedFormula.Realize]
  rfl

@[simp] theorem realize_eq {n : ℕ} {x y : L.Term (Empty ⊕ Fin n)}
    {v : Empty → ZFSet.{0}} {xs : Fin n → ZFSet.{0}} :
    (eq x y).Realize v xs ↔ x.realize (Sum.elim v xs) = y.realize (Sum.elim v xs) := by
  simp [eq]

end SetLang

namespace SetLang

/-- x is transitive: every member of a member of x is a member of x. -/
def transitiveF {n : ℕ} (x : ℕ) (hx : x < n := by omega) : L.BoundedFormula Empty n :=
  ∀' (mem (bvn n (by omega)) (up 1 (bvn x (by omega))) ⟹
    subsetF n x (n := n + 1))

/-- x is an ordinal: x is transitive and every nonempty subset has an ∈-least element.
We use: transitive and every member is transitive (equivalent for well-founded sets). -/
def ordinalF {n : ℕ} (x : ℕ) (hx : x < n := by omega) : L.BoundedFormula Empty n :=
  transitiveF x ⊓ ∀' (mem (bvn n (by omega)) (up 1 (bvn x (by omega))) ⟹
    transitiveF n (n := n + 1))

/-- x is empty. -/
def emptyF {n : ℕ} (x : ℕ) (hx : x < n := by omega) : L.BoundedFormula Empty n :=
  ∀' ∼(mem (bvn n (by omega)) (up 1 (bvn x (by omega))))

/-- y = x ∪ {x}. -/
def succF {n : ℕ} (y x : ℕ) (hy : y < n := by omega) (hx : x < n := by omega) :
    L.BoundedFormula Empty n :=
  ∀' (mem (bvn n (by omega)) (up 1 (bvn y (by omega))) ⇔
    (mem (bvn n (by omega)) (up 1 (bvn x (by omega))) ⊔
      eq (bvn n (by omega)) (up 1 (bvn x (by omega)))))

/-- x is a limit ordinal. -/
def limitOrdinalF {n : ℕ} (x : ℕ) (hx : x < n := by omega) : L.BoundedFormula Empty n :=
  ordinalF x ⊓ ∼(emptyF x) ⊓
    ∀' (mem (bvn n (by omega)) (up 1 (bvn x (by omega))) ⟹
      ∃' (mem (bvn (n + 1) (by omega)) (up 2 (bvn x (by omega))) ⊓
        mem (up 1 (bvn n (by omega))) (bvn (n + 1) (by omega))))

/-- f is a function: a set of ordered pairs with unique outputs. -/
def functionF {n : ℕ} (f : ℕ) (hf : f < n := by omega) : L.BoundedFormula Empty n :=
  (∀' (mem (bvn n (by omega)) (up 1 (bvn f (by omega))) ⟹ isOpairF n (n := n + 1))) ⊓
  ∀' ∀' ∀' (
    opairF n (n + 1) (n + 2) (n := n + 3) ⟹
    mem (bvn n (by omega)) (up 3 (bvn f (by omega))) ⟹
    ∀' (opairF n (n + 1) (n + 3) (n := n + 4) ⟹
      mem (bvn n (by omega)) (up 4 (bvn f (by omega))) ⟹
      eq (bvn (n + 2) (by omega)) (bvn (n + 3) (by omega))))


end SetLang

namespace SetLang

/-- (x, y) ∈ f. -/
def appF {n : ℕ} (f x y : ℕ) (hf : f < n := by omega) (hx : x < n := by omega)
    (hy : y < n := by omega) : L.BoundedFormula Empty n :=
  ∃' (mem (bvn n (by omega)) (up 1 (bvn f (by omega))) ⊓ opairF n x y (n := n + 1))

/-- d is the domain of f. -/
def domainF {n : ℕ} (d f : ℕ) (hd : d < n := by omega) (hf : f < n := by omega) :
    L.BoundedFormula Empty n :=
  ∀' (mem (bvn n (by omega)) (up 1 (bvn d (by omega))) ⇔
    ∃' appF f n (n + 1) (n := n + 2))

/-- r is the range of f. -/
def rangeF {n : ℕ} (r f : ℕ) (hr : r < n := by omega) (hf : f < n := by omega) :
    L.BoundedFormula Empty n :=
  ∀' (mem (bvn n (by omega)) (up 1 (bvn r (by omega))) ⇔
    ∃' appF f (n + 1) n (n := n + 2))

/-- f is injective. -/
def injectiveF {n : ℕ} (f : ℕ) (hf : f < n := by omega) : L.BoundedFormula Empty n :=
  ∀' ∀' ∀' (appF f n (n + 2) (n := n + 3) ⟹ appF f (n + 1) (n + 2) (n := n + 3) ⟹
    eq (bvn n (by omega)) (bvn (n + 1) (by omega)))

/-- There is a bijection between a and b. -/
def equinumerousF {n : ℕ} (a b : ℕ) (ha : a < n := by omega) (hb : b < n := by omega) :
    L.BoundedFormula Empty n :=
  ∃' (functionF n (n := n + 1) ⊓ injectiveF n (n := n + 1) ⊓
    domainF a n (n := n + 1) ⊓ rangeF b n (n := n + 1))

/-- k is a cardinal: an ordinal not equinumerous with any smaller ordinal. -/
def cardinalF {n : ℕ} (k : ℕ) (hk : k < n := by omega) : L.BoundedFormula Empty n :=
  ordinalF k ⊓ ∀' (mem (bvn n (by omega)) (up 1 (bvn k (by omega))) ⟹
    ∼(equinumerousF n k (n := n + 1)))


end SetLang

namespace SetLang

/-- u = x ∩ y. -/
def interF {n : ℕ} (u x y : ℕ) (hu : u < n := by omega) (hx : x < n := by omega)
    (hy : y < n := by omega) : L.BoundedFormula Empty n :=
  ∀' (mem (bvn n (by omega)) (up 1 (bvn u (by omega))) ⇔
    (mem (bvn n (by omega)) (up 1 (bvn x (by omega))) ⊓
      mem (bvn n (by omega)) (up 1 (bvn y (by omega)))))

/-- u = x ∪ y. -/
def unionF {n : ℕ} (u x y : ℕ) (hu : u < n := by omega) (hx : x < n := by omega)
    (hy : y < n := by omega) : L.BoundedFormula Empty n :=
  ∀' (mem (bvn n (by omega)) (up 1 (bvn u (by omega))) ⇔
    (mem (bvn n (by omega)) (up 1 (bvn x (by omega))) ⊔
      mem (bvn n (by omega)) (up 1 (bvn y (by omega)))))

/-- F is a filter on I:
    F ⊆ P(I), I ∈ F, ∅ ∉ F, upward closed in P(I), closed under intersections. -/
def filterF {n : ℕ} (F I : ℕ) (hF : F < n := by omega) (hI : I < n := by omega) :
    L.BoundedFormula Empty n :=
  mem (bvn I (by omega)) (bvn F (by omega)) ⊓
  (∀' (mem (bvn n (by omega)) (up 1 (bvn F (by omega))) ⟹ subsetF n I (n := n + 1))) ⊓
  (∀' (mem (bvn n (by omega)) (up 1 (bvn F (by omega))) ⟹ ∼(emptyF n (n := n + 1)))) ⊓
  (∀' ∀' ((mem (bvn n (by omega)) (up 2 (bvn F (by omega))) ⊓
      subsetF n (n + 1) (n := n + 2) ⊓ subsetF (n + 1) I (n := n + 2)) ⟹
      mem (bvn (n + 1) (by omega)) (up 2 (bvn F (by omega))))) ⊓
  (∀' ∀' ((mem (bvn n (by omega)) (up 2 (bvn F (by omega))) ⊓
      mem (bvn (n + 1) (by omega)) (up 2 (bvn F (by omega)))) ⟹
      ∃' (interF (n + 2) n (n + 1) (n := n + 3) ⊓
        mem (bvn (n + 2) (by omega)) (up 3 (bvn F (by omega))))))

/-- F is an ultrafilter on I: a filter such that for every subset x of I, x ∈ F or I \ x ∈ F. -/
def ultrafilterF {n : ℕ} (F I : ℕ) (hF : F < n := by omega) (hI : I < n := by omega) :
    L.BoundedFormula Empty n :=
  filterF F I ⊓
  ∀' (subsetF n I (n := n + 1) ⟹
    (mem (bvn n (by omega)) (up 1 (bvn F (by omega))) ⊔
      ∃' ((∀' (mem (bvn (n + 2) (by omega)) (up 1 (bvn (n + 1) (by omega))) ⇔
          (mem (bvn (n + 2) (by omega)) (up 2 (bvn I (by omega))) ⊓
            ∼(mem (bvn (n + 2) (by omega)) (up 2 (bvn n (by omega))))))) ⊓
        mem (bvn (n + 1) (by omega)) (up 2 (bvn F (by omega))))))


end SetLang

namespace SetLang

/-- u is the intersection of the family s. -/
def sInterF {n : ℕ} (u s : ℕ) (hu : u < n := by omega) (hs : s < n := by omega) :
    L.BoundedFormula Empty n :=
  ∀' (mem (bvn n (by omega)) (up 1 (bvn u (by omega))) ⇔
    ∀' (mem (bvn (n + 1) (by omega)) (up 2 (bvn s (by omega))) ⟹
      mem (up 1 (bvn n (by omega))) (bvn (n + 1) (by omega))))

/-- a has cardinality less than the cardinal k: a is equinumerous with some ordinal in k. -/
def cardLtF {n : ℕ} (a k : ℕ) (ha : a < n := by omega) (hk : k < n := by omega) :
    L.BoundedFormula Empty n :=
  ∃' (mem (bvn n (by omega)) (up 1 (bvn k (by omega))) ⊓ equinumerousF a n (n := n + 1))

/-- F is kappa-complete: for every subfamily s of F with |s| < kappa, the intersection of s is in F. -/
def completeF {n : ℕ} (F k : ℕ) (hF : F < n := by omega) (hk : k < n := by omega) :
    L.BoundedFormula Empty n :=
  ∀' ((subsetF n F (n := n + 1) ⊓ cardLtF n k (n := n + 1) ⊓ ∼(emptyF n (n := n + 1))) ⟹
    ∃' (sInterF (n + 1) n (n := n + 2) ⊓ mem (bvn (n + 1) (by omega)) (up 2 (bvn F (by omega)))))

/-- P_k(lam) : the set of subsets of lam of cardinality less than k.
    p is that set. -/
def smallSubsetsF {n : ℕ} (p k lam : ℕ) (hp : p < n := by omega) (hk : k < n := by omega)
    (hlam : lam < n := by omega) : L.BoundedFormula Empty n :=
  ∀' (mem (bvn n (by omega)) (up 1 (bvn p (by omega))) ⇔
    (subsetF n lam (n := n + 1) ⊓ cardLtF n k (n := n + 1)))

/-- F is fine on P_k(lam): for every alpha in lam, {x in P_k(lam) | alpha ∈ x} ∈ F. -/
def fineF {n : ℕ} (F k lam : ℕ) (hF : F < n := by omega) (hk : k < n := by omega)
    (hlam : lam < n := by omega) : L.BoundedFormula Empty n :=
  ∀' (mem (bvn n (by omega)) (up 1 (bvn lam (by omega))) ⟹
    ∃' ((∀' (mem (bvn (n + 2) (by omega)) (up 1 (bvn (n + 1) (by omega))) ⇔
        ((subsetF (n + 2) lam (n := n + 3) ⊓ cardLtF (n + 2) k (n := n + 3)) ⊓
          mem (up 2 (bvn n (by omega))) (bvn (n + 2) (by omega))))) ⊓
      mem (bvn (n + 1) (by omega)) (up 2 (bvn F (by omega)))))

/-- F is normal: for every function f whose domain is P_k(lam), if the set of x in P_k(lam)
    with f(x) ∈ x belongs to F, then some value is attained on a set in F. -/
def normalF {n : ℕ} (F k lam : ℕ) (hF : F < n := by omega) (hk : k < n := by omega)
    (hlam : lam < n := by omega) : L.BoundedFormula Empty n :=
  ∀' ((functionF n (n := n + 1)) ⟹
    ∀' (smallSubsetsF (n + 1) k lam (n := n + 2) ⟹ domainF (n + 1) n (n := n + 2) ⟹
      ∀' ((∀' (mem (bvn (n + 3) (by omega)) (up 1 (bvn (n + 2) (by omega))) ⇔
          (mem (bvn (n + 3) (by omega)) (up 2 (bvn (n + 1) (by omega))) ⊓
            ∃' (appF n (n + 3) (n + 4) (n := n + 5) ⊓
              mem (bvn (n + 4) (by omega)) (bvn (n + 3) (by omega)))))) ⊓
        mem (bvn (n + 2) (by omega)) (up 3 (bvn F (by omega)))) ⟹
      ∃' ∃' (mem (bvn (n + 3) (by omega)) (up 4 (bvn F (by omega))) ⊓
        ∀' (mem (bvn (n + 4) (by omega)) (up 1 (bvn (n + 3) (by omega))) ⟹
          appF n (n + 4) (n + 2) (n := n + 5)))))


end SetLang

namespace SetLang

/-- w is omega: the least limit ordinal. -/
def omegaF {n : ℕ} (w : ℕ) (hw : w < n := by omega) : L.BoundedFormula Empty n :=
  limitOrdinalF w ⊓ ∀' (limitOrdinalF n (n := n + 1) ⟹
    (eq (bvn n (by omega)) (up 1 (bvn w (by omega))) ⊔
      mem (up 1 (bvn w (by omega))) (bvn n (by omega))))

/-- k ≤ lam for ordinals. -/
def leOrdF {n : ℕ} (k lam : ℕ) (hk : k < n := by omega) (hlam : lam < n := by omega) :
    L.BoundedFormula Empty n :=
  eq (bvn k (by omega)) (bvn lam (by omega)) ⊔ mem (bvn k (by omega)) (bvn lam (by omega))

/-- k is strongly compact. -/
def stronglyCompactF {n : ℕ} (k : ℕ) (hk : k < n := by omega) : L.BoundedFormula Empty n :=
  cardinalF k ⊓
  (∃' (omegaF n (n := n + 1) ⊓ mem (bvn n (by omega)) (up 1 (bvn k (by omega))))) ⊓
  ∀' ((cardinalF n (n := n + 1) ⊓ leOrdF k n (n := n + 1)) ⟹
    ∃' ∃' (smallSubsetsF (n + 1) k n (n := n + 3) ⊓
      ultrafilterF (n + 2) (n + 1) (n := n + 3) ⊓
      completeF (n + 2) k (n := n + 3) ⊓
      fineF (n + 2) k n (n := n + 3)))

/-- k is supercompact. -/
def supercompactF {n : ℕ} (k : ℕ) (hk : k < n := by omega) : L.BoundedFormula Empty n :=
  cardinalF k ⊓
  (∃' (omegaF n (n := n + 1) ⊓ mem (bvn n (by omega)) (up 1 (bvn k (by omega))))) ⊓
  ∀' ((cardinalF n (n := n + 1) ⊓ leOrdF k n (n := n + 1)) ⟹
    ∃' ∃' (smallSubsetsF (n + 1) k n (n := n + 3) ⊓
      ultrafilterF (n + 2) (n + 1) (n := n + 3) ⊓
      completeF (n + 2) k (n := n + 3) ⊓
      fineF (n + 2) k n (n := n + 3) ⊓
      normalF (n + 2) k n (n := n + 3)))

/-- There exists a strongly compact cardinal. -/
def existsStronglyCompact : L.Sentence := ∃' stronglyCompactF 0 (n := 1)

/-- There exists a supercompact cardinal. -/
def existsSupercompact : L.Sentence := ∃' supercompactF 0 (n := 1)


end SetLang

namespace SetLang

def extensionality : L.Sentence :=
  ∀' ∀' ((∀' (mem (bv 2) (bv 0) ⇔ mem (bv 2) (bv 1))) ⟹ eq (bv 0) (bv 1))

/-- Empty set. -/
def emptySet : L.Sentence :=
  ∃' ∀' ∼(mem (bv 1) (bv 0))

/-- Pairing. -/
def pairing : L.Sentence :=
  ∀' ∀' ∃' ∀' (mem (bv 3) (bv 2) ⇔ (eq (bv 3) (bv 0) ⊔ eq (bv 3) (bv 1)))

/-- Union. -/
def unionAx : L.Sentence :=
  ∀' ∃' ∀' (mem (bv 2) (bv 1) ⇔ ∃' (mem (bv 3) (bv 0) ⊓ mem (bv 2) (bv 3)))

/-- Power set. -/
def powerSet : L.Sentence :=
  ∀' ∃' ∀' (mem (bv 2) (bv 1) ⇔ ∀' (mem (bv 3) (bv 2) ⟹ mem (bv 3) (bv 0)))

/-- The set x is empty. -/
def isEmpty {n : ℕ} (x : L.Term (Empty ⊕ Fin n)) : L.BoundedFormula Empty n :=
  ∼(∃' mem (bv (Fin.last n)) (x.liftAt 1 n))

/-- Infinity: there is a set containing an empty set and closed under adjoining a successor. -/
def infinity : L.Sentence :=
  ∃' ((∃' (mem (bv 1) (bv 0) ⊓ isEmpty (bv 1))) ⊓
    ∀' (mem (bv 1) (bv 0) ⟹
      ∃' (mem (bv 2) (bv 0) ⊓
        ∀' (mem (bv 3) (bv 2) ⇔ (mem (bv 3) (bv 1) ⊔ eq (bv 3) (bv 1))))))

/-- Foundation. -/
def foundation : L.Sentence :=
  ∀' ((∃' mem (bv 1) (bv 0)) ⟹
    ∃' (mem (bv 1) (bv 0) ⊓ ∀' (mem (bv 2) (bv 1) ⟹ ∼(mem (bv 2) (bv 0)))))

def separation (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)) : L.Sentence :=
  (∀' ∀' ∀' (
    mem (bv (Fin.last (k + 2))) (bv ⟨k + 1, by omega⟩) ⇔
      (mem (bv (Fin.last (k + 2))) (bv ⟨k, by omega⟩) ⊓
        (φ.liftAt 2 k)))).alls

/-- Replacement schema instance: if phi is functional on x, the image exists. -/
def replacement (k : ℕ) (φ : L.BoundedFormula Empty (k + 2)) : L.Sentence :=
  ((∀' ∀' ∀' ∀'
    ((φ.liftAt 2 (k + 1)) ⟹
      (φ.liftAt 2 (k + 1)) ⟹
        eq (bv ⟨k + 2, by omega⟩) (bv ⟨k + 3, by omega⟩))) ⟹
  ∀' ∃' ∀' (
    mem (bv ⟨k + 2, by omega⟩) (bv ⟨k + 1, by omega⟩) ⇔
      ∃' (mem (bv ⟨k + 3, by omega⟩) (bv ⟨k, by omega⟩) ⊓
        (φ.liftAt 2 (k + 1))))).alls


def choice : L.Sentence :=
  ∀' (((∀' (mem (bv 1) (bv 0) ⟹ ∃' mem (bv 2) (bv 1))) ⊓
      (∀' ∀' ((mem (bv 1) (bv 0) ⊓ mem (bv 2) (bv 0) ⊓ ∼(eq (bv 1) (bv 2))) ⟹
        ∼(∃' (mem (bv 3) (bv 1) ⊓ mem (bv 3) (bv 2)))))) ⟹
    ∃' ∀' (mem (bv 2) (bv 0) ⟹ ∃' (mem (bv 3) (bv 1) ⊓ mem (bv 3) (bv 2) ⊓
      ∀' ((mem (bv 4) (bv 2) ⊓ mem (bv 4) (bv 3)) ⟹ eq (bv 4) (bv 3)))))


/-- The ZFC axioms. -/
def ZFC : L.Theory :=
  {extensionality, emptySet, pairing, unionAx, powerSet, infinity, foundation, choice} ∪
    {φ | ∃ (k : ℕ) (ψ : L.BoundedFormula Empty (k + 1)), φ = separation k ψ} ∪
    {φ | ∃ (k : ℕ) (ψ : L.BoundedFormula Empty (k + 2)), φ = replacement k ψ}


end SetLang

namespace SetLang

/-- Consistency of a theory, as satisfiability. -/
def Consistent (T : L.Theory) : Prop := T.IsSatisfiable

/-- Open problem (MATH-10470): if ZFC plus a strongly compact cardinal is consistent, then ZFC
plus a supercompact cardinal is consistent. -/
def StronglyCompactConsistencyImpliesSupercompact : Prop :=
  Consistent (ZFC ∪ {existsStronglyCompact}) → Consistent (ZFC ∪ {existsSupercompact})

theorem consistency_mono {T T' : L.Theory} (h : T ⊆ T') (hT' : Consistent T') : Consistent T :=
  Theory.IsSatisfiable.mono hT' h

theorem supercompact_consistent_of_imp
    (h : StronglyCompactConsistencyImpliesSupercompact)
    (hsc : Consistent (ZFC ∪ {existsStronglyCompact})) :
    Consistent (ZFC ∪ {existsSupercompact}) := h hsc

theorem zfc_consistent_of_stronglyCompact
    (h : Consistent (ZFC ∪ {existsStronglyCompact})) : Consistent ZFC :=
  consistency_mono Set.subset_union_left h

end SetLang
