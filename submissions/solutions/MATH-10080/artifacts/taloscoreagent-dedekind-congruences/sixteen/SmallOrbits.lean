import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union

/-! A recursive criterion for the absence of small orbits stable under duality. -/

namespace SmallOrbits
open Finset

variable {X : Type*} [DecidableEq X]

abbrev Family (X : Type*) := X → Finset X

/-- Apply the first family, then the second. -/
def paired (A B : Family X) (x : X) : Finset X := (A x).biUnion B

/-- The full orbit family is G. The marked destinations E come from moves
carrying some input to its reverse. At each branch the half-swap s, followed
by arbitrary moves of the two children, is marked. Without the half-swap
we can combine marked moves of each child. -/
inductive Tree : ℕ → Family X → Family X → Prop where
  | leaf (G E : Family X) (refl : ∀ x, x ∈ G x)
      (marked : ∀ x, ∃ y ∈ G x, y ∈ E x) : Tree 1 G E
  | branch {h : ℕ} {A B L R : Family X} (s : X → X)
      (left : Tree h A L) (right : Tree h B R)
      (inv : Function.Involutive s)
      (orbit : ∀ x y, y ∈ paired A B x → paired A B y = paired A B x)
      (swap : ∀ x, (paired A B x).image s = paired A B (s x)) :
      Tree (h+1) (fun x => paired A B x ∪ paired A B (s x))
        (fun x => paired L R x ∪ paired A B (s x))

theorem Tree.small {h : ℕ} {G E : Family X} (t : Tree h G E) :
    (∀ x, x ∈ G x) ∧ ∀ x, (G x).card < 2^h → G x ⊆ E x := by
  induction t with
  | leaf G E refl marked =>
    refine ⟨refl, fun x b y hy => ?_⟩
    obtain ⟨z,hz,hE⟩ := marked x
    have eq : y = z := by
      by_contra ne
      have sub : ({y,z} : Finset X) ⊆ G x := by
        intro p hp
        simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact hy
        · exact hz
      have c := card_le_card sub
      simp [ne] at c
      exact (Nat.not_le.mpr b) (by simpa using c)
    exact eq.symm ▸ hE
  | @branch h A B L R s left right inv orbit swap ia ib =>
    refine ⟨fun x => mem_union_left _ (mem_biUnion.mpr ⟨x,ia.1 x,ib.1 x⟩), ?_⟩
    intro x bound y hy
    by_cases good : y ∈ paired A B (s x)
    · exact mem_union_right _ good
    have hxy := (mem_union.mp hy).resolve_right good
    have disj : Disjoint (paired A B x) (paired A B (s x)) := by
      refine disjoint_left.mpr (fun z hz ht => good ?_)
      rw [← orbit (s x) z ht, orbit x z hz]
      exact hxy
    change (paired A B x ∪ paired A B (s x)).card < 2^(h+1) at bound
    have eq : (paired A B (s x)).card = (paired A B x).card := by
      rw [← swap, card_image_of_injective _ inv.injective]
    rw [card_union_of_disjoint disj, eq, pow_succ] at bound
    have small : (paired A B x).card < 2^h := by omega
    obtain ⟨z,hz,zy⟩ := mem_biUnion.mp hxy
    have subA : A x ⊆ paired A B x :=
      fun w hw => mem_biUnion.mpr ⟨w,hw,ib.1 w⟩
    have subB : B z ⊆ paired A B x :=
      fun w hw => mem_biUnion.mpr ⟨z,hz,hw⟩
    exact mem_union_left _ (mem_biUnion.mpr
      ⟨z, ia.2 x (lt_of_le_of_lt (card_le_card subA) small) hz,
        ib.2 z (lt_of_le_of_lt (card_le_card subB) small) zy⟩)

/-- If each marked destination agrees with the source at a reversed input,
the complement after reversal lies outside every small orbit. -/
theorem dual_outside {h : ℕ} {G E : Family X} (t : Tree h G E)
    {α : Type*} (label : X → α → Prop) (d : α → α) (c : X → X)
    (dual : ∀ x p, label (c x) (d p) ↔ ¬ label x p)
    (marked : ∀ x y, y ∈ E x → ∃ p, label y (d p) ↔ label x p)
    (x : X) (small : (G x).card < 2^h) : c x ∉ G x := by
  intro hcx
  obtain ⟨p,hp⟩ := marked x (c x) (t.small.2 x small hcx)
  have contra := hp.symm.trans (dual x p)
  have no : ¬ label x p := fun a => contra.mp a a
  exact no (contra.mpr no)

#print axioms dual_outside

/-- Remove a whole orbit, together with its distinct image under c when
its size is m. Larger orbits alone are divisible by 2m. -/
theorem orbit_remainder (G : Family X) (c : X → X) (m : ℕ)
    (refl : ∀ x, x ∈ G x) (orbit : ∀ x y, y ∈ G x → G y = G x)
    (inv : Function.Involutive c) (comm : ∀ x, (G x).image c = G (c x))
    (separate : ∀ x, (G x).card = m → c x ∉ G x)
    (u : Finset X) (stable : ∀ x ∈ u, G x ⊆ u ∧ c x ∈ u)
    (sizes : ∀ x ∈ u, (G x).card = m ∨ 2*m ∣ (G x).card) :
    2*m ∣ u.card := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    rcases u.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    let v := G x ∪ G (c x)
    have hxv : x ∈ v := mem_union_left _ (refl x)
    have sub : v ⊆ u := union_subset (stable x hx).1 (stable _ (stable x hx).2).1
    have closed : ∀ y ∈ v, G y ⊆ v ∧ c y ∈ v := by
      intro y hy
      rcases mem_union.mp hy with mem | mem
      · constructor
        · rw [orbit x y mem]
          exact subset_union_left
        · exact mem_union_right _ ((comm x) ▸ mem_image_of_mem c mem)
      · constructor
        · rw [orbit (c x) y mem]
          exact subset_union_right
        · have hcy := mem_image_of_mem c mem
          rw [comm,inv x] at hcy
          exact mem_union_left _ hcy
    have smaller : u \ v ⊂ u := by
      refine ⟨sdiff_subset, fun hs => ?_⟩
      exact (mem_sdiff.mp (hs hx)).2 hxv
    have rest := ih _ smaller (by
      intro y hy
      obtain ⟨hy, hn⟩ := mem_sdiff.mp hy
      refine ⟨?_,mem_sdiff.mpr ⟨(stable y hy).2, fun t => hn (inv y ▸ (closed _ t).2)⟩⟩
      intro z hz
      refine mem_sdiff.mpr ⟨(stable y hy).1 hz, fun t => hn ((closed _ t).1 ?_)⟩
      rw [orbit y z hz]
      exact refl y) (fun y hy => sizes y (mem_sdiff.mp hy).1)
    have first : 2*m ∣ v.card := by
      by_cases a : c x ∈ G x
      · have same : v = G x := by simp [v, orbit _ _ a]
        rw [same]
        exact (sizes x hx).resolve_left (fun h => separate x h a)
      have dj : Disjoint (G x) (G (c x)) := by
        refine disjoint_left.mpr (fun z hz hw => a ?_)
        rw [← orbit x z hz, orbit (c x) z hw]
        exact refl _
      have eq : (G (c x)).card = (G x).card := by
        rw [← comm,card_image_of_injective _ inv.injective]
      unfold v
      rw [card_union_of_disjoint dj,eq]
      rcases sizes x hx with exactm | big
      · rw [exactm,Nat.two_mul]
      · exact Nat.dvd_add big big
    rw [← card_sdiff_add_card_eq_card sub]
    exact Nat.dvd_add rest first

#print axioms orbit_remainder


/-- The cutoff used for both actions on the sixteen-variable problem. -/
theorem discard_mod_eight {h : ℕ} {G E : Family X} (t : Tree h G E)
    (height : 4 < 2^h)
    {α : Type*} (label : X → α → Prop) (d : α → α) (c : X → X)
    (dual : ∀ x p, label (c x) (d p) ↔ ¬ label x p)
    (marked : ∀ x y, y ∈ E x → ∃ p, label y (d p) ↔ label x p)
    (orbit : ∀ x y, y ∈ G x → G y = G x)
    (inv : Function.Involutive c) (comm : ∀ x, (G x).image c = G (c x))
    (u : Finset X) (stable : ∀ x ∈ u, G x ⊆ u ∧ c x ∈ u)
    (sizes : ∀ x ∈ u, (G x).card = 4 ∨ 8 ∣ (G x).card) :
    8 ∣ u.card := by
  apply orbit_remainder G c 4 t.small.1 orbit inv comm _ u stable sizes
  intro x hcard
  exact dual_outside t label d c dual marked x (by rwa [hcard])

#print axioms discard_mod_eight
end SmallOrbits
