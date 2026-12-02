import Mathlib

/-!
# Audit of FORM-21060

Source: J. Smith and D. Mills, one-page abstract, Proc. West Virginia Acad. Sci. 95 (2), 2023. The abstract
reports on a reading project and closes with the sentence "open problems in hash function security include
collision resistance, preimage resistance, and resistant to length extension attacks". It contains no
definition and no formal question. This file shows that the three names alone do not determine one.

1. Collision resistance of a fixed function: every compressing function has an attacker that outputs a
   collision without any work (`keyless_collision`).
2. Preimage resistance: it is not independent of collision resistance for compressing functions. An inverter
   that succeeds on `s` inputs yields collisions on at least `s - |Y|` inputs (`inverter_gives_collisions`).
3. Preservation of preimage resistance by a domain extender, listed as an open problem in the survey literature
   (Andreeva, Mennink, Preneel, Sect. 3): "extender" without further conditions admits the answer
   "hash the first block and ignore the rest". It preserves preimage resistance with no loss
   (`truncate_preserves`) and is never collision resistant (`truncate_collides`). Allowing a longer output gives
   an extender that preserves collision and preimage resistance at the same time (`pair_collision`,
   `pair_preserves`).
4. Length extension: for the iterated construction the extension identity holds for every compression function
   (`length_extension`, `extension_attack`), so "resistance" is a property of the mode and not of the compression
   function. The name also covers two different requirements. "The chaining value cannot be recovered from the
   output" is met by a constant finalization (`constant_final`), while "the hash of an extended message cannot be
   computed from the hash of the message" is violated by it (`constant_predictable`).
-/

namespace HashAudit

/-! ## Collision resistance needs a key -/

/-- For a compressing function there is a constant attacker that outputs a collision. -/
theorem keyless_collision {X Y : Type*} [Fintype X] [Fintype Y]
    (h : Fintype.card Y < Fintype.card X) (H : X → Y) :
    ∃ attacker : Unit → X × X,
      (attacker ()).1 ≠ (attacker ()).2 ∧ H (attacker ()).1 = H (attacker ()).2 := by
  obtain ⟨x, x', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt H h
  exact ⟨fun _ => (x, x'), hne, heq⟩

/-- For a keyed family, a single attacker that wins for every key exists as well, but it must depend on
the key: it is a table with one collision per key. -/
theorem keyed_table {K X Y : Type*} [Fintype X] [Fintype Y]
    (h : Fintype.card Y < Fintype.card X) (H : K → X → Y) :
    ∃ attacker : K → X × X, ∀ k,
      (attacker k).1 ≠ (attacker k).2 ∧ H k (attacker k).1 = H k (attacker k).2 := by
  choose f hf using fun k => keyless_collision h (H k)
  exact ⟨fun k => f k (), hf⟩

/-! ## Preimage resistance and collisions -/

/-- If `inv` finds a preimage of `H x` for `s` inputs `x`, then for at least `s - |Y|` inputs it returns a
preimage different from `x`, that is, a collision. -/
theorem inverter_gives_collisions {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (H : X → Y) (inv : Y → X) :
    (Finset.univ.filter fun x => H (inv (H x)) = H x).card ≤
      (Finset.univ.filter fun x => inv (H x) ≠ x ∧ H (inv (H x)) = H x).card + Fintype.card Y := by
  have h1 : (Finset.univ.filter fun x => inv (H x) = x).card ≤ Fintype.card Y := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn H (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro x hx x' hx' he
    have h := (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2
    have h' := (Finset.mem_filter.1 (Finset.mem_coe.1 hx')).2
    rw [← h, ← h', he]
  refine le_trans (Finset.card_le_card ?_) (le_trans (Finset.card_union_le _ _)
    (Nat.add_le_add_left h1 _))
  intro x hx
  have hx' := (Finset.mem_filter.1 hx).2
  by_cases he : inv (H x) = x
  · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩)
  · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, he, hx'⟩)

/-! ## Degenerate domain extenders -/

section Extender

variable {K B Y R : Type*}

/-- Number of pairs (key, message) on which a preimage attacker succeeds. -/
def preWins [Fintype K] [Fintype B] [DecidableEq Y] (F : K → B → Y) (A : K → Y → B) : ℕ :=
  (Finset.univ.filter fun p : K × B => F p.1 (A p.1 (F p.1 p.2)) = F p.1 p.2).card

/-- "Hash the first block and ignore the rest." -/
def truncate (F : K → B → Y) : K → B × R → Y := fun k M => F k M.1

/-- A preimage attacker on the truncating extender is a preimage attacker on `F` with the same success
probability: the counts differ exactly by the number `|R|` of ignored parts. -/
theorem truncate_preserves [Fintype K] [Fintype B] [Fintype R] [DecidableEq Y] (F : K → B → Y)
    (A : K → Y → B × R) :
    preWins (truncate (R := R) F) A = preWins F (fun k y => (A k y).1) * Fintype.card R := by
  classical
  unfold preWins truncate
  rw [← Finset.card_univ (α := R), ← Finset.card_product]
  refine Finset.card_bij (fun p _ => ((p.1, p.2.1), p.2.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp ⊢
    exact hp
  · rintro ⟨k, b, r⟩ _ ⟨k', b', r'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  · rintro ⟨⟨k, b⟩, r⟩ h
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at h
    exact ⟨(k, b, r), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩

/-- It collides for every key, with the same two messages. -/
theorem truncate_collides [Nontrivial R] [Nonempty B] (F : K → B → Y) :
    ∃ M M' : B × R, M ≠ M' ∧ ∀ k, truncate F k M = truncate F k M' := by
  obtain ⟨r, r', hne⟩ := exists_pair_ne R
  obtain ⟨b⟩ := ‹Nonempty B›
  exact ⟨(b, r), (b, r'), fun h => hne (Prod.ext_iff.1 h).2, fun _ => rfl⟩

/-- Pair the truncating extender with any other hash `G` of the whole message (longer output). -/
def pair {Z : Type*} (F : K → B → Y) (G : K → B × R → Z) : K → B × R → Z × Y :=
  fun k M => (G k M, F k M.1)

/-- A collision of the pair is a collision of `G`. -/
theorem pair_collision {Z : Type*} (F : K → B → Y) (G : K → B × R → Z) (k : K) (M M' : B × R)
    (h : pair F G k M = pair F G k M') : G k M = G k M' := (Prod.ext_iff.1 h).1

/-- A preimage of the pair gives a preimage of `F` on the first block. -/
theorem pair_preserves {Z : Type*} (F : K → B → Y) (G : K → B × R → Z) (k : K) (M M' : B × R)
    (h : pair F G k M' = pair F G k M) : F k M'.1 = F k M.1 := (Prod.ext_iff.1 h).2

end Extender

/-! ## Length extension -/

/-- Iterated (plain Merkle–Damgård) hashing. -/
def iter {C B : Type*} (f : C → B → C) (iv : C) (M : List B) : C := M.foldl f iv

/-- From `H(M)` alone anyone computes `H(M ‖ S)`, for every compression function. -/
theorem length_extension {C B : Type*} (f : C → B → C) (iv : C) (M S : List B) :
    iter f iv (M ++ S) = iter f (iter f iv M) S := by
  simp [iter, List.foldl_append]

/-- A fixed extender attack succeeds for every compression function, every `iv` and every secret prefix. -/
theorem extension_attack {C B : Type*} :
    ∃ attack : (C → B → C) → C → List B → C, ∀ (f : C → B → C) (iv : C) (secret S : List B),
      attack f (iter f iv secret) S = iter f iv (secret ++ S) :=
  ⟨fun f h S => iter f h S, fun f iv secret S => (length_extension f iv secret S).symm⟩

/-- With a constant finalization no function of the output recovers the chaining value. -/
theorem constant_final {C B O : Type*} [Nontrivial C] (f : C → B → C) (o : O) :
    ¬ ∃ recover : O → C, ∀ (iv : C) (M : List B),
      recover ((fun _ : C => o) (iter f iv M)) = iter f iv M := by
  rintro ⟨recover, h⟩
  obtain ⟨c, c', hne⟩ := exists_pair_ne C
  exact hne ((h c []).symm.trans (h c' []))

/-- With the same finalization the hash of every extension is computable from the hash alone. -/
theorem constant_predictable {C B O : Type*} (f : C → B → C) (o : O) (iv : C) (M S : List B) :
    (fun _ : C => o) (iter f iv (M ++ S)) = id ((fun _ : C => o) (iter f iv M)) := rfl

end HashAudit
