import Mathlib

/-!
# Smallest `n`-uniform families without Property B (MATH-10079)

A finite family `C` of sets has Property B if its ground set can be split into two
parts so that every member of `C` meets both parts (equivalently, the hypergraph is
2-colourable). `m(n)` is the smallest number of sets in an `n`-uniform family without
Property B. It is known that `m(1) = 1`, `m(2) = 3`, `m(3) = 7`, `m(4) = 23`, and the
values of `m(n)` for `n ≥ 5` are open.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the definition of `m(n)` and does not
  determine its values for `n ≥ 5`.
-/

/-- A finite family `C` of finite sets has Property B if there is a 2-colouring of the
ground set such that no member of `C` is monochromatic. -/
def HasPropertyB {α : Type*} (C : Finset (Finset α)) : Prop :=
  ∃ f : α → Bool, ∀ s ∈ C, (∃ x ∈ s, f x = true) ∧ (∃ x ∈ s, f x = false)

/-- The sizes of `n`-uniform families without Property B. -/
def noPropertyBSizes (n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ (α : Type) (_ : DecidableEq α) (C : Finset (Finset α)),
    C.card = k ∧ (∀ s ∈ C, s.card = n) ∧ ¬ HasPropertyB C}

/-- `m(n)`, the smallest number of sets in an `n`-uniform family without Property B. -/
noncomputable def m (n : ℕ) : ℕ := sInf (noPropertyBSizes n)

/-- The one-element family `{{0}}` is 1-uniform and has no Property B. -/
theorem singleton_no_propertyB : ¬ HasPropertyB ({{0}} : Finset (Finset ℕ)) := by
  rintro ⟨f, hf⟩
  obtain ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyf⟩⟩ := hf {0} (by simp)
  simp only [Finset.mem_singleton] at hx hy
  subst hx; subst hy
  rw [hxt] at hyf
  exact Bool.noConfusion hyf

/-- `m(1) = 1`. -/
theorem m_one : m 1 = 1 := by
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨ℕ, inferInstance, {{0}}, by simp, by simp, singleton_no_propertyB⟩
  · apply le_csInf
    · exact ⟨1, ℕ, inferInstance, {{0}}, by simp, by simp, singleton_no_propertyB⟩
    · rintro k ⟨α, _, C, rfl, huni, hno⟩
      by_contra hlt
      push Not at hlt
      have hC : C = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hC
      exact hno ⟨fun _ => true, by simp⟩

/-- The triangle family `{{0,1},{0,2},{1,2}}` has no Property B. -/
theorem triangle_no_propertyB :
    ¬ HasPropertyB ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset ℕ)) := by
  rintro ⟨f, hf⟩
  have h01 := hf {0, 1} (by decide)
  have h02 := hf {0, 2} (by decide)
  have h12 := hf {1, 2} (by decide)
  cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;>
    simp_all

/-- A 2-uniform family with at most two members has Property B. -/
theorem two_uniform_small_has_propertyB (C : Finset (Finset ℕ)) (huni : ∀ s ∈ C, s.card = 2)
    (hcard : C.card ≤ 2) : HasPropertyB C := by
  classical
  -- Case analysis on `C.card ≤ 2`.
  rcases Nat.lt_or_ge C.card 1 with h0 | h1
  · have : C = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    exact ⟨fun _ => true, by simp⟩
  · interval_cases hc : C.card
    · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hc
      have hs : s.card = 2 := huni s (by simp)
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
      refine ⟨fun x => decide (x = a), ?_⟩
      intro t ht
      simp only [Finset.mem_singleton] at ht
      subst ht
      exact ⟨⟨a, by simp, by simp⟩, ⟨b, by simp, by simp [hab.symm]⟩⟩
    · obtain ⟨s, t, hst, rfl⟩ := Finset.card_eq_two.mp hc
      have hs : s.card = 2 := huni s (by simp)
      have ht : t.card = 2 := huni t (by simp)
      by_cases hinter : (s ∩ t).Nonempty
      · obtain ⟨x, hx⟩ := hinter
        rw [Finset.mem_inter] at hx
        -- colour x true; each of s, t has another point, coloured false if it differs from x
        obtain ⟨a, ha, hax⟩ : ∃ a ∈ s, a ≠ x := by
          by_contra hcon
          push Not at hcon
          have : s ⊆ {x} := fun y hy => by simp [hcon y hy]
          have := Finset.card_le_card this
          simp at this
          omega
        obtain ⟨b, hb, hbx⟩ : ∃ b ∈ t, b ≠ x := by
          by_contra hcon
          push Not at hcon
          have : t ⊆ {x} := fun y hy => by simp [hcon y hy]
          have := Finset.card_le_card this
          simp at this
          omega
        refine ⟨fun y => decide (y = x), ?_⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ⟨⟨x, hx.1, by simp⟩, ⟨a, ha, by simp [hax]⟩⟩
        · exact ⟨⟨x, hx.2, by simp⟩, ⟨b, hb, by simp [hbx]⟩⟩
      · -- Disjoint sets: colour one point from `s` and one from `t` as `true`, rest `false`.
        obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
        obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp ht
        rw [Finset.not_nonempty_iff_eq_empty, Finset.disjoint_iff_inter_eq_empty.symm] at hinter
        have hac : a ≠ c := fun h => (Finset.disjoint_left.mp hinter (by simp : a ∈ ({a, b} : Finset ℕ))) (by simp [h])
        have had : a ≠ d := fun h => (Finset.disjoint_left.mp hinter (by simp : a ∈ ({a, b} : Finset ℕ))) (by simp [h])
        refine ⟨fun y => decide (y = a ∨ y = c), ?_⟩
        intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl
        · exact ⟨⟨a, by simp, by simp⟩, ⟨b, by simp, by simp [Ne.symm hab, show b ≠ c from fun h => (Finset.disjoint_left.mp hinter (by simp : b ∈ ({a, b} : Finset ℕ))) (by simp [h])]⟩⟩
        · exact ⟨⟨c, by simp, by simp⟩, ⟨d, by simp, by simp [Ne.symm hcd, Ne.symm had]⟩⟩

theorem m_two : m 2 = 3 := by
  have htri : 3 ∈ noPropertyBSizes 2 :=
    ⟨ℕ, inferInstance, {{0, 1}, {0, 2}, {1, 2}}, by decide, by decide, triangle_no_propertyB⟩
  apply le_antisymm
  · exact Nat.sInf_le htri
  · apply le_csInf ⟨3, htri⟩
    rintro k ⟨α, _, C, rfl, huni, hno⟩
    by_contra hlt
    push Not at hlt
    -- transfer C to ℕ via an injection
    classical
    let U : Finset α := C.biUnion id
    let e : {x // x ∈ U} ↪ ℕ := ⟨fun x => ((U.equivFin x : Fin U.card) : ℕ),
      fun x y h => U.equivFin.injective (Fin.val_injective h)⟩
    let lift : Finset α → Finset {x // x ∈ U} := fun s => s.subtype (· ∈ U)
    have hlift_card : ∀ s ∈ C, (lift s).card = s.card := by
      intro s hs
      rw [Finset.card_subtype]
      congr 1
      apply Finset.filter_true_of_mem
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨s, hs, hx⟩
    have hlift_inj : ∀ s ∈ C, ∀ t ∈ C, lift s = lift t → s = t := by
      intro s hs t ht hst
      ext x
      have hsU : ∀ y ∈ s, y ∈ U := fun y hy => Finset.mem_biUnion.mpr ⟨s, hs, hy⟩
      have htU : ∀ y ∈ t, y ∈ U := fun y hy => Finset.mem_biUnion.mpr ⟨t, ht, hy⟩
      constructor
      · intro hx
        have : (⟨x, hsU x hx⟩ : {x // x ∈ U}) ∈ lift t := hst ▸ Finset.mem_subtype.mpr hx
        exact Finset.mem_subtype.mp this
      · intro hx
        have : (⟨x, htU x hx⟩ : {x // x ∈ U}) ∈ lift s := hst ▸ Finset.mem_subtype.mpr hx
        exact Finset.mem_subtype.mp this
    let g : Finset α → Finset ℕ := fun s => (lift s).map e
    let C' : Finset (Finset ℕ) := C.image g
    have hcard : C'.card = C.card := by
      apply Finset.card_image_of_injOn
      intro s hs t ht hst
      apply hlift_inj s hs t ht
      exact Finset.map_injective e hst
    have huni' : ∀ s ∈ C', s.card = 2 := by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
      simp only [g, Finset.card_map]
      rw [hlift_card t ht]
      exact huni t ht
    have hB := two_uniform_small_has_propertyB C' huni' (by omega)
    apply hno
    obtain ⟨f, hf⟩ := hB
    refine ⟨fun x => if h : x ∈ U then f (e ⟨x, h⟩) else false, ?_⟩
    intro s hs
    have hmem : g s ∈ C' := Finset.mem_image_of_mem g hs
    obtain ⟨⟨x, hx, hxt⟩, ⟨y, hy, hyf⟩⟩ := hf _ hmem
    simp only [g] at hx hy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hy
    have hx's : x'.1 ∈ s := Finset.mem_subtype.mp hx'
    have hy's : y'.1 ∈ s := Finset.mem_subtype.mp hy'
    refine ⟨⟨x'.1, hx's, ?_⟩, ⟨y'.1, hy's, ?_⟩⟩
    · simpa [x'.2] using hxt
    · simpa [y'.2] using hyf
