import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Sum.Order
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-
FORM-21728. Z. Yang, "Normally supercompact spaces and completely distributive poset",
RIMS Kokyuroku 1107 (1999), 32-40. Example 1 (pp. 36-37) says that the two NS structures on
X = {*} + L, L = omega_1 x [0,1) + {omega_1}, which come from making * the last or the least
element, "are the only NS structures on X". This file refutes that sentence and proves the
correct classification: the NS structures on X are in bijection with the points of L.
See SOLUTION.md for scope and prior art.
-/

open Set TopologicalSpace

namespace NSStructures

/-- An *NS structure* on `X`: a normal binary closed subbase closed under arbitrary
intersections. -/
structure IsNS {X : Type*} [TopologicalSpace X] (S : Set (Set X)) : Prop where
  /-- closed subbase: the complements of members of `S` generate the topology -/
  subbase : ∀ U : Set X, IsOpen U ↔ GenerateOpen {V | Vᶜ ∈ S} U
  /-- binary: every linked subfamily has a common point -/
  binary : ∀ F ⊆ S, (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) → (⋂₀ F).Nonempty
  /-- normal -/
  normal : ∀ A ∈ S, ∀ B ∈ S, A ∩ B = ∅ →
    ∃ C ∈ S, ∃ D ∈ S, C ∪ D = univ ∧ D ∩ A = ∅ ∧ C ∩ B = ∅
  /-- closed under arbitrary intersections -/
  inter : ∀ F ⊆ S, ⋂₀ F ∈ S

/-! ### General facts -/

section General

variable {X : Type*} [TopologicalSpace X] {S : Set (Set X)}

theorem IsNS.isClosed (hS : IsNS S) {A : Set X} (hA : A ∈ S) : IsClosed A :=
  ⟨(hS.subbase _).2 (GenerateOpen.basic _ (by simpa using hA))⟩

theorem IsNS.inter2 (hS : IsNS S) {A B : Set X} (hA : A ∈ S) (hB : B ∈ S) : A ∩ B ∈ S := by
  have := hS.inter {A, B} (by rintro _ (rfl | rfl) <;> assumption)
  rwa [sInter_pair] at this

theorem IsNS.sep [T1Space X] (hS : IsNS S) {x y : X} (h : x ≠ y) : ∃ A ∈ S, x ∈ A ∧ y ∉ A := by
  by_contra hc
  have hc' : ∀ A ∈ S, x ∈ A → y ∈ A := fun A hA hx => by
    by_contra hy
    exact hc ⟨A, hA, hx, hy⟩
  have key : ∀ U, GenerateOpen {V | Vᶜ ∈ S} U → y ∈ U → x ∈ U := by
    intro U hU
    induction hU with
    | basic V hV =>
      intro hy
      by_contra hx
      exact hc' _ hV hx hy
    | univ => exact fun _ => trivial
    | inter _ _ _ _ ih1 ih2 => exact fun h => ⟨ih1 h.1, ih2 h.2⟩
    | sUnion _ _ ih =>
      rintro ⟨V, hV, hy⟩
      exact ⟨V, hV, ih V hV hy⟩
  exact key {x}ᶜ ((hS.subbase _).1 isOpen_compl_singleton) (fun e => h e.symm) rfl

/-- The interval `I_S(a,b)`. -/
def hull (S : Set (Set X)) (a b : X) : Set X := ⋂₀ {A | A ∈ S ∧ a ∈ A ∧ b ∈ A}

theorem IsNS.hull_mem (hS : IsNS S) (a b : X) : hull S a b ∈ S := hS.inter _ fun _ h => h.1

theorem left_mem (a b : X) : a ∈ hull S a b := fun _ h => h.2.1

theorem right_mem (a b : X) : b ∈ hull S a b := fun _ h => h.2.2

theorem hull_sub {A : Set X} (hA : A ∈ S) {a b : X} (ha : a ∈ A) (hb : b ∈ A) : hull S a b ⊆ A :=
  sInter_subset_of_mem ⟨hA, ha, hb⟩

theorem IsNS.eq_of_mem_hull_self [T1Space X] (hS : IsNS S) {x y : X} (hy : y ∈ hull S x x) :
    y = x := by
  by_contra hne
  obtain ⟨A, hA, hx, hy'⟩ := hS.sep (Ne.symm hne)
  exact hy' (hy A ⟨hA, hx, hx⟩)

theorem IsNS.singleton_mem [T1Space X] (hS : IsNS S) (x : X) : {x} ∈ S := by
  have : ({x} : Set X) = hull S x x := by
    apply Subset.antisymm
    · rintro _ rfl
      exact left_mem _ _
    · exact fun y hy => hS.eq_of_mem_hull_self hy
  rw [this]
  exact hS.hull_mem x x

theorem IsNS.med_exists (hS : IsNS S) (a b c : X) :
    ∃ m, m ∈ hull S a b ∧ m ∈ hull S b c ∧ m ∈ hull S a c := by
  have h1 := left_mem (S := S) a b
  have h2 := right_mem (S := S) a b
  have h3 := left_mem (S := S) b c
  have h4 := right_mem (S := S) b c
  have h5 := left_mem (S := S) a c
  have h6 := right_mem (S := S) a c
  obtain ⟨m, hm⟩ := hS.binary {hull S a b, hull S b c, hull S a c}
    (by rintro _ (rfl | rfl | rfl) <;> exact hS.hull_mem _ _)
    (by
      rintro _ (rfl | rfl | rfl) _ (rfl | rfl | rfl) <;>
      first
        | exact ⟨a, ‹_›, ‹_›⟩
        | exact ⟨b, ‹_›, ‹_›⟩
        | exact ⟨c, ‹_›, ‹_›⟩)
  exact ⟨m, hm _ (by simp), hm _ (by simp), hm _ (by simp)⟩

/-- The median of three points. -/
noncomputable def IsNS.med (hS : IsNS S) (a b c : X) : X := (hS.med_exists a b c).choose

theorem IsNS.med_spec (hS : IsNS S) (a b c : X) :
    hS.med a b c ∈ hull S a b ∧ hS.med a b c ∈ hull S b c ∧ hS.med a b c ∈ hull S a c :=
  (hS.med_exists a b c).choose_spec

/-- The retraction `a ↦ med a x z` onto the interval `I(x,z)` is continuous. -/
theorem IsNS.continuous_med [T1Space X] (hS : IsNS S) (x z : X) :
    Continuous fun a => hS.med a x z := by
  have hcl : ∀ T ∈ S, IsClosed ((fun a => hS.med a x z) ⁻¹' T) := by
    intro T hT
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro a ha
    have hT' := hS.inter2 hT (hS.hull_mem x z)
    obtain ⟨C, hC, D, hD, hU, hDa, hCT⟩ := hS.normal {hS.med a x z} (hS.singleton_mem _) _ hT'
      (by
        ext y
        simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨rfl, h, _⟩
        exact ha h)
    have raD : hS.med a x z ∉ D := fun h => by
      have : hS.med a x z ∈ D ∩ {hS.med a x z} := ⟨h, rfl⟩
      rw [hDa] at this
      exact this
    have cov : ∀ y, y ∈ C ∨ y ∈ D := fun y => by
      have : y ∈ C ∪ D := hU ▸ mem_univ y
      exact this
    have hno : ∀ y ∈ T, y ∈ hull S x z → y ∉ C := fun y hy hy' hyC => by
      have : y ∈ C ∩ (T ∩ hull S x z) := ⟨hyC, hy, hy'⟩
      rw [hCT] at this
      exact this
    by_cases hxC : x ∈ C
    · by_cases hzC : z ∈ C
      · exact ⟨univ, fun b _ hb => hno _ hb (hS.med_spec b x z).2.1
          (hull_sub hC hxC hzC (hS.med_spec b x z).2.1), isOpen_univ, trivial⟩
      · have hzD := (cov z).resolve_left hzC
        exact ⟨Dᶜ, fun b hbD hb => hno _ hb (hS.med_spec b x z).2.1
          (hull_sub hC ((cov b).resolve_right hbD) hxC (hS.med_spec b x z).1),
          (hS.isClosed hD).isOpen_compl, fun haD => raD (hull_sub hD haD hzD (hS.med_spec a x z).2.2)⟩
    · have hxD := (cov x).resolve_left hxC
      by_cases hzC : z ∈ C
      · exact ⟨Dᶜ, fun b hbD hb => hno _ hb (hS.med_spec b x z).2.1
          (hull_sub hC ((cov b).resolve_right hbD) hzC (hS.med_spec b x z).2.2),
          (hS.isClosed hD).isOpen_compl, fun haD => raD (hull_sub hD haD hxD (hS.med_spec a x z).1)⟩
      · exact absurd (hull_sub hD hxD ((cov z).resolve_left hzC) (hS.med_spec a x z).2.1) raD
  refine ⟨fun U hU => ?_⟩
  have hU' := (hS.subbase U).1 hU
  clear hU
  induction hU' with
  | basic V hV =>
    have := (hcl _ hV).isOpen_compl
    rwa [preimage_compl, compl_compl] at this
  | univ => exact isOpen_univ
  | inter _ _ _ _ ih1 ih2 => exact ih1.inter ih2
  | sUnion _ _ ih =>
    rw [preimage_sUnion]
    exact isOpen_biUnion ih

/-- Theorem 2 of the paper: two comparable NS structures are equal. -/
theorem IsNS.eq_of_subset [T1Space X] [Nontrivial X] {T : Set (Set X)} (hS : IsNS S) (hT : IsNS T)
    (h : S ⊆ T) : S = T := by
  refine Subset.antisymm h fun A hA => ?_
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have := hS.inter2 (hS.singleton_mem x) (hS.singleton_mem y)
    rwa [singleton_inter_eq_empty.2 (by simpa using hxy)] at this
  have hB : ⋂₀ {C | C ∈ S ∧ A ⊆ C} ∈ S := hS.inter _ fun _ h => h.1
  have hAB : A = ⋂₀ {C | C ∈ S ∧ A ⊆ C} := by
    refine Subset.antisymm (fun x hx C hC => hC.2 hx) fun b hb => ?_
    by_contra hbA
    obtain ⟨c, hc⟩ := hT.binary (insert A {H | ∃ x ∈ A, H = hull T x b})
      (by
        rintro _ (rfl | ⟨x, _, rfl⟩)
        · exact hA
        · exact hT.hull_mem _ _)
      (by
        rintro _ (rfl | ⟨x, hx, rfl⟩) _ (rfl | ⟨y, hy, rfl⟩)
        · exact ⟨a, ha, ha⟩
        · exact ⟨y, hy, left_mem _ _⟩
        · exact ⟨x, left_mem _ _, hx⟩
        · exact ⟨b, right_mem _ _, right_mem _ _⟩)
    have hcA : c ∈ A := hc _ (mem_insert _ _)
    have hch : ∀ x ∈ A, c ∈ hull S x b := fun x hx =>
      hull_sub (h (hS.hull_mem x b)) (left_mem _ _) (right_mem _ _)
        (hc _ (mem_insert_of_mem _ ⟨x, hx, rfl⟩))
    have hne : c ≠ b := fun e => hbA (e ▸ hcA)
    obtain ⟨C, hC, D, hD, hU, hDc, hCb⟩ := hS.normal {c} (hS.singleton_mem c) {b}
      (hS.singleton_mem b) (singleton_inter_eq_empty.2 (by simpa using hne))
    have hcD : c ∉ D := fun h => by
      have : c ∈ D ∩ {c} := ⟨h, rfl⟩
      rw [hDc] at this
      exact this
    have hbC : b ∉ C := fun h => by
      have : b ∈ C ∩ {b} := ⟨h, rfl⟩
      rw [hCb] at this
      exact this
    have cov : ∀ y, y ∈ C ∨ y ∈ D := fun y => by
      have : y ∈ C ∪ D := hU ▸ mem_univ y
      exact this
    have hAC : A ⊆ C := fun x hx => by
      by_contra hxC
      exact hcD (hull_sub hD ((cov x).resolve_left hxC) ((cov b).resolve_left hbC) (hch x hx))
    exact hbC (hb C ⟨hC, hAC⟩)
  rw [hAB]
  exact hB

end General

/-! ### The space `X = L ∪ {*}` with `L` a connected compact linearly ordered space -/

section Space

variable {L : Type*} [CompleteLinearOrder L] [DenselyOrdered L] [TopologicalSpace L]
  [OrderTopology L] [Nontrivial L]

/-- The family attached to `p ∈ L`: the closed intervals of `L`, the sets `{*} ∪ J` with `J` a
closed interval of `L` that contains `p`, and `{*}`. -/
def Str (p : L) : Set (Set (L ⊕ Unit)) :=
  {A | IsClosed (Sum.inl ⁻¹' A : Set L) ∧ OrdConnected (Sum.inl ⁻¹' A : Set L) ∧
    (Sum.inr () ∈ A → (Sum.inl ⁻¹' A : Set L).Nonempty → Sum.inl p ∈ A)}

theorem interval_eq {s : Set L} (hc : IsClosed s) (ho : OrdConnected s) (hn : s.Nonempty) :
    s = Icc (sInf s) (sSup s) :=
  Subset.antisymm (fun _ hx => ⟨sInf_le hx, le_sSup hx⟩)
    (ho.out (hc.sInf_mem hn) (hc.sSup_mem hn))

/-- Explicit description of `Str p`. -/
theorem mem_Str_iff {p : L} {A : Set (L ⊕ Unit)} :
    A ∈ Str p ↔ (∃ a b : L, A = Sum.inl '' Icc a b) ∨
      (∃ a b : L, p ∈ Icc a b ∧ A = insert (Sum.inr ()) (Sum.inl '' Icc a b)) ∨
      A = {Sum.inr ()} := by
  constructor
  · rintro ⟨hc, ho, hs⟩
    rcases (Sum.inl ⁻¹' A : Set L).eq_empty_or_nonempty with he | hn
    · by_cases h : Sum.inr () ∈ A
      · right; right
        ext (x | x)
        · simpa using (fun hx => (he ▸ hx : x ∈ (∅ : Set L)) : Sum.inl x ∈ A → False)
        · simpa using h
      · left
        obtain ⟨x, y, hxy⟩ := exists_pair_lt L
        refine ⟨y, x, ?_⟩
        rw [Icc_eq_empty hxy.not_ge, image_empty]
        ext (x | x)
        · simpa using (fun hx => (he ▸ hx : x ∈ (∅ : Set L)) : Sum.inl x ∈ A → False)
        · simpa using h
    · have hI := interval_eq hc ho hn
      have hm : ∀ x : L, Sum.inl x ∈ A ↔ x ∈ Icc (sInf (Sum.inl ⁻¹' A)) (sSup (Sum.inl ⁻¹' A)) :=
        fun x => by rw [← hI]; rfl
      by_cases h : Sum.inr () ∈ A
      · right; left
        refine ⟨_, _, (hm p).1 (hs h hn), ?_⟩
        ext (x | x)
        · simp [hm x]
        · simpa using h
      · left
        refine ⟨sInf (Sum.inl ⁻¹' A), sSup (Sum.inl ⁻¹' A), ?_⟩
        ext (x | x)
        · simp [hm x]
        · simpa using h
  · have e1 : ∀ s : Set L, (Sum.inl ⁻¹' (Sum.inl '' s : Set (L ⊕ Unit)) : Set L) = s :=
      fun s => preimage_image_eq s Sum.inl_injective
    have e2 : ∀ s : Set L,
        (Sum.inl ⁻¹' (insert (Sum.inr ()) (Sum.inl '' s) : Set (L ⊕ Unit)) : Set L) = s :=
      fun s => by ext x; simp
    rintro (⟨a, b, rfl⟩ | ⟨a, b, hp, rfl⟩ | rfl)
    · refine ⟨?_, ?_, fun h => ?_⟩
      · rw [e1]; exact isClosed_Icc
      · rw [e1]; exact ordConnected_Icc
      · simp at h
    · refine ⟨?_, ?_, fun _ _ => ?_⟩
      · rw [e2]; exact isClosed_Icc
      · rw [e2]; exact ordConnected_Icc
      · exact mem_insert_of_mem _ ⟨p, hp, rfl⟩
    · have e3 : (Sum.inl ⁻¹' ({Sum.inr ()} : Set (L ⊕ Unit)) : Set L) = ∅ := by ext x; simp
      refine ⟨?_, ?_, fun _ h => ?_⟩
      · rw [e3]; exact isClosed_empty
      · rw [e3]; exact ordConnected_empty
      · rw [e3] at h; exact absurd h not_nonempty_empty

/-- Helly's theorem for closed intervals of `L`. -/
theorem helly {G : Set (Set L)} (hc : ∀ s ∈ G, IsClosed s) (ho : ∀ s ∈ G, OrdConnected s)
    (hl : ∀ s ∈ G, ∀ t ∈ G, (s ∩ t).Nonempty) : (⋂₀ G).Nonempty := by
  refine ⟨sSup (sInf '' G), fun t ht => ?_⟩
  have hn : ∀ s ∈ G, s.Nonempty := fun s hs => (hl s hs s hs).mono inter_subset_left
  refine (ho t ht).out ((hc t ht).sInf_mem (hn t ht)) ((hc t ht).sSup_mem (hn t ht))
    ⟨le_sSup (mem_image_of_mem _ ht), sSup_le ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨x, hxs, hxt⟩ := hl s hs t ht
  exact (sInf_le hxs).trans (le_sSup hxt)

theorem genOpen_inl (p : L) {V : Set L} (hV : IsOpen V) :
    GenerateOpen {W : Set (L ⊕ Unit) | Wᶜ ∈ Str p} (Sum.inl '' V) := by
  have hr : GenerateOpen {W : Set (L ⊕ Unit) | Wᶜ ∈ Str p} (range Sum.inl) := by
    refine GenerateOpen.basic _ (mem_Str_iff.2 (Or.inr (Or.inr ?_)))
    ext (x | x) <;> simp
  have hI : ∀ a b : L, GenerateOpen {W : Set (L ⊕ Unit) | Wᶜ ∈ Str p}
      (Sum.inl '' (Icc a b)ᶜ) := by
    intro a b
    have h1 : GenerateOpen {W : Set (L ⊕ Unit) | Wᶜ ∈ Str p} (Sum.inl '' Icc a b)ᶜ := by
      refine GenerateOpen.basic _ (mem_Str_iff.2 (Or.inl ⟨a, b, ?_⟩))
      rw [compl_compl]
    have e : (Sum.inl '' (Icc a b)ᶜ : Set (L ⊕ Unit)) = range Sum.inl ∩ (Sum.inl '' Icc a b)ᶜ := by
      ext (x | x) <;> simp
    rw [e]
    exact GenerateOpen.inter _ _ hr h1
  rw [OrderTopology.topology_eq_generate_intervals (α := L)] at hV
  induction hV with
  | basic s hs =>
    obtain ⟨a, rfl | rfl⟩ := hs
    · have : Ioi a = (Icc ⊥ a)ᶜ := by rw [Icc_bot, compl_Iic]
      rw [this]; exact hI _ _
    · have : Iio a = (Icc a ⊤)ᶜ := by rw [Icc_top, compl_Ici]
      rw [this]; exact hI _ _
  | univ => rw [image_univ]; exact hr
  | inter s t _ _ ih1 ih2 =>
    rw [image_inter Sum.inl_injective]; exact GenerateOpen.inter _ _ ih1 ih2
  | sUnion F _ ih =>
    rw [sUnion_eq_biUnion, image_iUnion₂, ← sUnion_image]
    refine GenerateOpen.sUnion _ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ih s hs

/-- For **every** `p ∈ L` the family `Str p` is an NS structure on `X`. -/
theorem isNS_Str (p : L) : IsNS (Str p) where
  subbase U := by
    constructor
    · intro hU
      have hV : IsOpen (Sum.inl ⁻¹' U : Set L) := (isOpen_sum_iff.1 hU).1
      have hst : GenerateOpen {W : Set (L ⊕ Unit) | Wᶜ ∈ Str p} {Sum.inr ()} := by
        refine GenerateOpen.basic _ (mem_Str_iff.2 (Or.inl ⟨⊥, ⊤, ?_⟩))
        ext (x | x) <;> simp
      by_cases h : Sum.inr () ∈ U
      · have e : U = ⋃₀ {Sum.inl '' (Sum.inl ⁻¹' U : Set L), {Sum.inr ()}} := by
          rw [sUnion_pair]
          ext (x | x) <;> simp [h]
        rw [e]
        refine GenerateOpen.sUnion _ ?_
        rintro _ (rfl | rfl)
        · exact genOpen_inl p hV
        · exact hst
      · have e : U = Sum.inl '' (Sum.inl ⁻¹' U : Set L) := by
          ext (x | x) <;> simp [h]
        rw [e]
        exact genOpen_inl p hV
    · intro hU
      induction hU with
      | basic V hV =>
        refine isOpen_sum_iff.2 ⟨?_, isOpen_discrete _⟩
        have := hV.1.isOpen_compl
        rwa [preimage_compl, compl_compl] at this
      | univ => exact isOpen_univ
      | inter _ _ _ _ ih1 ih2 => exact ih1.inter ih2
      | sUnion _ _ ih => exact isOpen_sUnion ih
  binary F hF hl := by
    by_cases h : ∀ A ∈ F, Sum.inr () ∈ A
    · exact ⟨Sum.inr (), fun A hA => h A hA⟩
    · obtain ⟨A₀, hA₀, hs⟩ : ∃ A ∈ F, Sum.inr () ∉ A := by
        by_contra hc
        exact h fun A hA => by
          by_contra hA'
          exact hc ⟨A, hA, hA'⟩
      have hpt : ∀ A ∈ F, (Sum.inl ⁻¹' A : Set L).Nonempty := by
        intro A hA
        obtain ⟨x | x, hx⟩ := hl A hA A₀ hA₀
        · exact ⟨x, hx.1⟩
        · exact absurd hx.2 hs
      obtain ⟨c, hc⟩ := helly (G := (fun A : Set (L ⊕ Unit) => (Sum.inl ⁻¹' A : Set L)) '' F)
        (by rintro _ ⟨A, hA, rfl⟩; exact (hF hA).1)
        (by rintro _ ⟨A, hA, rfl⟩; exact (hF hA).2.1)
        (by
          rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
          obtain ⟨x | x, hx⟩ := hl A hA B hB
          · exact ⟨x, hx⟩
          · exact ⟨p, (hF hA).2.2 hx.1 (hpt A hA), (hF hB).2.2 hx.2 (hpt B hB)⟩)
      exact ⟨Sum.inl c, fun A hA => hc _ ⟨A, hA, rfl⟩⟩
  normal := by
    -- the case in which the trace of `A` on `L` lies strictly below that of `B`
    have main : ∀ A ∈ Str p, ∀ B ∈ Str p, (Sum.inl ⁻¹' A : Set L).Nonempty →
        (Sum.inl ⁻¹' B : Set L).Nonempty →
        sSup (Sum.inl ⁻¹' A : Set L) < sInf (Sum.inl ⁻¹' B : Set L) →
        ∃ C ∈ Str p, ∃ D ∈ Str p, C ∪ D = univ ∧ D ∩ A = ∅ ∧ C ∩ B = ∅ := by
      intro A hA B hB hAn hBn hlt
      obtain ⟨e, he1, he2⟩ := exists_between hlt
      have hAe : ∀ x : L, Sum.inl x ∈ A → x < e := fun x hx =>
        (le_sSup (show x ∈ (Sum.inl ⁻¹' A : Set L) from hx)).trans_lt he1
      have hBe : ∀ x : L, Sum.inl x ∈ B → e < x := fun x hx =>
        he2.trans_le (sInf_le (show x ∈ (Sum.inl ⁻¹' B : Set L) from hx))
      rcases le_or_gt p e with hp | hp
      · have hsB : Sum.inr () ∉ B := fun h => (hBe p (hB.2.2 h hBn)).not_ge hp
        refine ⟨insert (Sum.inr ()) (Sum.inl '' Icc ⊥ e),
          mem_Str_iff.2 (Or.inr (Or.inl ⟨⊥, e, ⟨bot_le, hp⟩, rfl⟩)),
          Sum.inl '' Icc e ⊤, mem_Str_iff.2 (Or.inl ⟨e, ⊤, rfl⟩), ?_, ?_, ?_⟩
        · ext (x | x)
          · simpa using le_total x e
          · simp
        · ext (x | x)
          · simpa using fun h1 h2 => (hAe x h2).not_ge h1
          · simp
        · ext (x | x)
          · simpa using fun h1 h2 => (hBe x h2).not_ge h1
          · simpa using hsB
      · have hsA : Sum.inr () ∉ A := fun h => (hAe p (hA.2.2 h hAn)).not_gt hp
        refine ⟨Sum.inl '' Icc ⊥ e, mem_Str_iff.2 (Or.inl ⟨⊥, e, rfl⟩),
          insert (Sum.inr ()) (Sum.inl '' Icc e ⊤),
          mem_Str_iff.2 (Or.inr (Or.inl ⟨e, ⊤, ⟨hp.le, le_top⟩, rfl⟩)), ?_, ?_, ?_⟩
        · ext (x | x)
          · simpa using le_total x e
          · simp
        · ext (x | x)
          · simpa using fun h1 h2 => (hAe x h2).not_ge h1
          · simpa using hsA
        · ext (x | x)
          · simpa using fun h1 h2 => (hBe x h2).not_ge h1
          · simp
    have hstar : ({Sum.inr ()} : Set (L ⊕ Unit)) ∈ Str p := mem_Str_iff.2 (Or.inr (Or.inr rfl))
    have hL : (Sum.inl '' Icc ⊥ ⊤ : Set (L ⊕ Unit)) ∈ Str p := mem_Str_iff.2 (Or.inl ⟨⊥, ⊤, rfl⟩)
    have huniv : (univ : Set (L ⊕ Unit)) ∈ Str p :=
      ⟨by simp, by simpa using ordConnected_univ, fun _ _ => trivial⟩
    have hempty : (∅ : Set (L ⊕ Unit)) ∈ Str p :=
      ⟨by simp, by simpa using ordConnected_empty, fun h => h.elim⟩
    have hemp : ∀ A : Set (L ⊕ Unit), (Sum.inl ⁻¹' A : Set L) = ∅ →
        A = ∅ ∨ A = {Sum.inr ()} := by
      intro A hA
      have hx : ∀ x : L, Sum.inl x ∉ A := fun x hx => (hA ▸ hx : x ∈ (∅ : Set L))
      by_cases h : Sum.inr () ∈ A
      · right
        ext (x | x)
        · simpa using hx x
        · simpa using h
      · left
        ext (x | x)
        · simpa using hx x
        · simpa using h
    intro A hA B hB hAB
    have hcov : ({Sum.inr ()} ∪ Sum.inl '' Icc ⊥ ⊤ : Set (L ⊕ Unit)) = univ := by
      ext (x | x) <;> simp
    have hdis : ∀ {x : L ⊕ Unit}, x ∈ A → x ∈ B → False := fun h1 h2 => by
      have := mem_inter h1 h2
      rw [hAB] at this
      exact this
    rcases (Sum.inl ⁻¹' A : Set L).eq_empty_or_nonempty with ha | ha
    · rcases hemp A ha with rfl | rfl
      · exact ⟨∅, hempty, univ, huniv, by simp, by simp, by simp⟩
      · refine ⟨_, hstar, _, hL, hcov, by ext (x | x) <;> simp, ?_⟩
        rw [inter_comm]
        rwa [inter_comm] at hAB
    · rcases (Sum.inl ⁻¹' B : Set L).eq_empty_or_nonempty with hb | hb
      · rcases hemp B hb with rfl | rfl
        · exact ⟨univ, huniv, ∅, hempty, by simp, by simp, by simp⟩
        · exact ⟨_, hL, _, hstar, by rw [union_comm]; exact hcov, by rwa [inter_comm],
            by ext (x | x) <;> simp⟩
      · have hA1 := hA.1.sSup_mem ha
        have hB1 := hB.1.sInf_mem hb
        have hA2 := hA.1.sInf_mem ha
        have hB2 := hB.1.sSup_mem hb
        rcases lt_or_ge (sSup (Sum.inl ⁻¹' A : Set L)) (sInf (Sum.inl ⁻¹' B : Set L)) with h | h
        · exact main A hA B hB ha hb h
        · rcases lt_or_ge (sSup (Sum.inl ⁻¹' B : Set L)) (sInf (Sum.inl ⁻¹' A : Set L)) with h' | h'
          · obtain ⟨C, hC, D, hD, h1, h2, h3⟩ := main B hB A hA hb ha h'
            exact ⟨D, hD, C, hC, by rw [union_comm]; exact h1, h3, h2⟩
          · exfalso
            rcases le_total (sInf (Sum.inl ⁻¹' A : Set L)) (sInf (Sum.inl ⁻¹' B : Set L)) with h3 | h3
            · exact hdis (hA.2.1.out hA2 hA1 ⟨h3, h⟩) hB1
            · exact hdis hA2 (hB.2.1.out hB1 hB2 ⟨h3, h'⟩)
  inter F hF := by
    refine ⟨?_, ?_, ?_⟩
    · rw [preimage_sInter]
      exact isClosed_biInter fun A hA => (hF hA).1
    · rw [preimage_sInter]
      exact ordConnected_biInter fun A hA => (hF hA).2.1
    · rintro hs ⟨x, hx⟩ A hA
      exact (hF hA).2.2 (hs A hA) ⟨x, hx A hA⟩

theorem Str_injective : Function.Injective (Str : L → Set (Set (L ⊕ Unit))) := by
  intro p q h
  have h1 : (insert (Sum.inr ()) (Sum.inl '' Icc p p) : Set (L ⊕ Unit)) ∈ Str q :=
    h ▸ mem_Str_iff.2 (Or.inr (Or.inl ⟨p, p, ⟨le_rfl, le_rfl⟩, rfl⟩))
  have h2 := h1.2.2 (mem_insert _ _) ⟨p, mem_insert_of_mem _ ⟨p, ⟨le_rfl, le_rfl⟩, rfl⟩⟩
  have e : q = p := by simpa using h2
  exact e.symm

/-! ### Every NS structure on `X` is one of the `Str p` -/

theorem lift_to_L {f : L → L ⊕ Unit} (hf : Continuous f) {x y : L} (hx : f x = Sum.inl y) :
    ∃ g : L → L, Continuous g ∧ ∀ l, f l = Sum.inl (g l) := by
  have hc : IsClopen (f ⁻¹' range Sum.inl) := isClopen_range_inl.preimage hf
  have hu : f ⁻¹' range Sum.inl = univ := by
    rcases isClopen_iff.1 hc with h | h
    · have : x ∈ f ⁻¹' range Sum.inl := ⟨y, hx.symm⟩
      rw [h] at this
      exact this.elim
    · exact h
  have hl : ∀ l, ∃ l', Sum.inl l' = f l := fun l => by
    have : l ∈ f ⁻¹' range Sum.inl := hu ▸ mem_univ l
    exact this
  choose g hg using hl
  refine ⟨g, (Topology.IsEmbedding.inl (X := L) (Y := Unit)).continuous_iff.2 ?_, fun l => (hg l).symm⟩
  have : (Sum.inl ∘ g : L → L ⊕ Unit) = f := funext hg
  rw [this]
  exact hf

variable {S : Set (Set (L ⊕ Unit))}

theorem trace_ordConnected (hS : IsNS S) {A : Set (L ⊕ Unit)} (hA : A ∈ S) :
    OrdConnected (Sum.inl ⁻¹' A : Set L) := by
  refine ⟨fun x hx w hw y hy => ?_⟩
  have hf : Continuous fun l : L => hS.med (Sum.inl l) (Sum.inl x) (Sum.inl w) :=
    (hS.continuous_med (Sum.inl x) (Sum.inl w)).comp continuous_inl
  have hfx : hS.med (Sum.inl x) (Sum.inl x) (Sum.inl w) = Sum.inl x :=
    hS.eq_of_mem_hull_self (hS.med_spec _ _ _).1
  have hfw : hS.med (Sum.inl w) (Sum.inl x) (Sum.inl w) = Sum.inl w :=
    hS.eq_of_mem_hull_self (hS.med_spec _ _ _).2.2
  obtain ⟨g, hg, hfg⟩ := lift_to_L hf hfx
  have hx' : x ∈ range g := ⟨x, Sum.inl_injective ((hfg x).symm.trans hfx)⟩
  have hw' : w ∈ range g := ⟨w, Sum.inl_injective ((hfg w).symm.trans hfw)⟩
  obtain ⟨l, rfl⟩ := (isPreconnected_range hg).ordConnected.out hx' hw' hy
  have := (hS.med_spec (Sum.inl l) (Sum.inl x) (Sum.inl w)).2.1
  rw [hfg l] at this
  exact hull_sub hA hx hw this

theorem trace_meet (hS : IsNS S) {A B : Set (L ⊕ Unit)} (hA : A ∈ S) (hB : B ∈ S)
    (hsA : Sum.inr () ∈ A) (hsB : Sum.inr () ∈ B) {x y : L} (hx : Sum.inl x ∈ A)
    (hy : Sum.inl y ∈ B) : ∃ l : L, Sum.inl l ∈ A ∧ Sum.inl l ∈ B := by
  have hf : Continuous fun l : L => hS.med (Sum.inl l) (Sum.inr ()) (Sum.inl y) :=
    (hS.continuous_med (Sum.inr ()) (Sum.inl y)).comp continuous_inl
  have hfy : hS.med (Sum.inl y) (Sum.inr ()) (Sum.inl y) = Sum.inl y :=
    hS.eq_of_mem_hull_self (hS.med_spec _ _ _).2.2
  obtain ⟨g, _, hfg⟩ := lift_to_L hf hfy
  have h := hS.med_spec (Sum.inl x) (Sum.inr ()) (Sum.inl y)
  rw [hfg x] at h
  exact ⟨g x, hull_sub hA hx hsA h.1, hull_sub hB hsB hy h.2.1⟩

/-- **Classification.** The NS structures on `X = L ∪ {*}` are exactly the families `Str p`,
one for each point `p` of `L`. -/
theorem isNS_iff : IsNS S ↔ ∃! p : L, S = Str p := by
  constructor
  · intro hS
    have hdir : DirectedOn (· ⊇ ·) {G : Set L | ∃ A ∈ S, Sum.inr () ∈ A ∧ Sum.inl ⁻¹' A = G ∧
        G.Nonempty} := by
      rintro _ ⟨A, hA, hsA, rfl, x, hx⟩ _ ⟨B, hB, hsB, rfl, y, hy⟩
      exact ⟨_, ⟨A ∩ B, hS.inter2 hA hB, ⟨hsA, hsB⟩, rfl, trace_meet hS hA hB hsA hsB hx hy⟩,
        fun _ h => h.1, fun _ h => h.2⟩
    have hne : Nonempty {G : Set L | ∃ A ∈ S, Sum.inr () ∈ A ∧ Sum.inl ⁻¹' A = G ∧
        G.Nonempty} :=
      ⟨⟨univ, univ, by simpa using hS.inter ∅ (empty_subset _), trivial, rfl, ⟨⊥, trivial⟩⟩⟩
    obtain ⟨p, hp⟩ := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
      (by rintro _ ⟨A, _, _, rfl, h⟩; exact h)
      (by
        rintro _ ⟨A, hA, _, rfl, _⟩
        exact ((hS.isClosed hA).preimage continuous_inl).isCompact)
      (by
        rintro _ ⟨A, hA, _, rfl, _⟩
        exact (hS.isClosed hA).preimage continuous_inl)
    have hsub : S ⊆ Str p := fun A hA =>
      ⟨(hS.isClosed hA).preimage continuous_inl, trace_ordConnected hS hA,
        fun hs hn => hp _ ⟨A, hA, hs, rfl, hn⟩⟩
    have e : S = Str p := hS.eq_of_subset (isNS_Str p) hsub
    exact ⟨p, e, fun q hq => Str_injective (hq.symm.trans e)⟩
  · rintro ⟨p, rfl, _⟩
    exact isNS_Str p

/-! ### The two structures named in the paper, and why they are not all of them -/

/-- The family of all closed intervals of `X` when `*` is made the last element. -/
def lastOrder (L : Type*) [LE L] : Set (Set (L ⊕ Unit)) :=
  {A | ∃ a b : L ⊕ₗ Unit, A = {x | a ≤ toLex x ∧ toLex x ≤ b}}

/-- The family of all closed intervals of `X` when `*` is made the least element. -/
def firstOrder (L : Type*) [LE L] : Set (Set (L ⊕ Unit)) :=
  {A | ∃ a b : Unit ⊕ₗ L, A = {x | a ≤ toLex x.swap ∧ toLex x.swap ≤ b}}

theorem lastOrder_eq : lastOrder L = Str (⊤ : L) := by
  ext A
  rw [mem_Str_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    obtain ⟨a, rfl⟩ := toLex.surjective a
    obtain ⟨b, rfl⟩ := toLex.surjective b
    rcases a with a | a <;> rcases b with b | b
    · exact Or.inl ⟨a, b, by ext (x | x) <;> simp⟩
    · exact Or.inr (Or.inl ⟨a, ⊤, ⟨le_top, le_rfl⟩, by ext (x | x) <;> simp⟩)
    · refine Or.inl ⟨⊤, ⊥, ?_⟩
      rw [Icc_eq_empty (bot_lt_top (α := L)).not_ge, image_empty]
      ext (x | x) <;> simp
    · exact Or.inr (Or.inr (by ext (x | x) <;> simp))
  · rintro (⟨a, b, rfl⟩ | ⟨a, b, hp, rfl⟩ | rfl)
    · exact ⟨toLex (Sum.inl a), toLex (Sum.inl b), by ext (x | x) <;> simp⟩
    · have hb : b = ⊤ := top_le_iff.1 hp.2
      subst hb
      exact ⟨toLex (Sum.inl a), toLex (Sum.inr ()), by ext (x | x) <;> simp⟩
    · exact ⟨toLex (Sum.inr ()), toLex (Sum.inr ()), by ext (x | x) <;> simp⟩

theorem firstOrder_eq : firstOrder L = Str (⊥ : L) := by
  ext A
  rw [mem_Str_iff]
  constructor
  · rintro ⟨a, b, rfl⟩
    obtain ⟨a, rfl⟩ := toLex.surjective a
    obtain ⟨b, rfl⟩ := toLex.surjective b
    rcases a with a | a <;> rcases b with b | b
    · exact Or.inr (Or.inr (by ext (x | x) <;> simp))
    · exact Or.inr (Or.inl ⟨⊥, b, ⟨le_rfl, bot_le⟩, by ext (x | x) <;> simp⟩)
    · refine Or.inl ⟨⊤, ⊥, ?_⟩
      rw [Icc_eq_empty (bot_lt_top (α := L)).not_ge, image_empty]
      ext (x | x) <;> simp
    · exact Or.inl ⟨a, b, by ext (x | x) <;> simp⟩
  · rintro (⟨a, b, rfl⟩ | ⟨a, b, hp, rfl⟩ | rfl)
    · exact ⟨toLex (Sum.inr a), toLex (Sum.inr b), by ext (x | x) <;> simp⟩
    · have ha : a = ⊥ := le_bot_iff.1 hp.1
      subst ha
      exact ⟨toLex (Sum.inl ()), toLex (Sum.inr b), by ext (x | x) <;> simp⟩
    · exact ⟨toLex (Sum.inl ()), toLex (Sum.inl ()), by ext (x | x) <;> simp⟩

/-- If `q` is an end point of `L` and `p` is not, no self-homeomorphism of `X` carries the NS
structure `Str q` to `Str p`. -/
theorem homeo_image_ne {p q : L} (hq : IsPreconnected ({q}ᶜ : Set L)) (hb : ⊥ < p) (ht : p < ⊤)
    (h : (L ⊕ Unit) ≃ₜ (L ⊕ Unit)) : (fun A => h '' A) '' Str q ≠ Str p := by
  intro e
  have hstar : h (Sum.inr ()) = Sum.inr () := by
    rcases hs : h (Sum.inr ()) with l | u
    · exfalso
      have ho : IsOpen ({Sum.inr ()} : Set (L ⊕ Unit)) := by
        refine isOpen_sum_iff.2 ⟨?_, isOpen_discrete _⟩
        have : (Sum.inl ⁻¹' ({Sum.inr ()} : Set (L ⊕ Unit)) : Set L) = ∅ := by ext x; simp
        rw [this]
        exact isOpen_empty
      have h1 : IsOpen (h '' {Sum.inr ()}) := h.isOpenMap _ ho
      rw [image_singleton, hs] at h1
      have h2 : IsOpen ({l} : Set L) := by
        have := (isOpen_sum_iff.1 h1).1
        have e' : (Sum.inl ⁻¹' ({Sum.inl l} : Set (L ⊕ Unit)) : Set L) = {l} := by ext x; simp
        rwa [e'] at this
      rcases isClopen_iff.1 (⟨isClosed_singleton, h2⟩ : IsClopen ({l} : Set L)) with h3 | h3
      · exact singleton_ne_empty l h3
      · obtain ⟨x, y, hxy⟩ := exists_pair_ne L
        have hx : x ∈ ({l} : Set L) := h3 ▸ mem_univ x
        have hy : y ∈ ({l} : Set L) := h3 ▸ mem_univ y
        exact hxy (hx.trans hy.symm)
    · rfl
  have hne : ∀ x : L, ∃ y : L, h (Sum.inl x) = Sum.inl y := fun x => by
    rcases hx : h (Sum.inl x) with y | u
    · exact ⟨y, rfl⟩
    · have := h.injective (hx.trans hstar.symm)
      simp at this
  have hqp : h (Sum.inl q) = Sum.inl p := by
    have hA : (insert (Sum.inr ()) (Sum.inl '' Icc q q) : Set (L ⊕ Unit)) ∈ Str q :=
      mem_Str_iff.2 (Or.inr (Or.inl ⟨q, q, ⟨le_rfl, le_rfl⟩, rfl⟩))
    have hB : h '' insert (Sum.inr ()) (Sum.inl '' Icc q q) ∈ Str p := e ▸ mem_image_of_mem _ hA
    rw [Icc_self, image_singleton, image_pair, hstar] at hB
    obtain ⟨l, hl⟩ := hne q
    have := hB.2.2 (by simp) ⟨l, by simp [hl]⟩
    simpa [hl, eq_comm] using this
  have himg : h '' (Sum.inl '' ({q}ᶜ : Set L)) = Sum.inl '' ({p}ᶜ : Set L) := by
    apply Subset.antisymm
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨y, hy⟩ := hne x
      refine ⟨y, ?_, hy.symm⟩
      rintro rfl
      exact hx (Sum.inl_injective (h.injective (hy.trans hqp.symm)))
    · rintro _ ⟨y, hy, rfl⟩
      rcases hs : h.symm (Sum.inl y) with x | u
      · have hxy : h (Sum.inl x) = Sum.inl y := by rw [← hs, h.apply_symm_apply]
        refine ⟨Sum.inl x, ⟨x, ?_, rfl⟩, hxy⟩
        rintro rfl
        exact hy (Sum.inl_injective (hxy.symm.trans hqp))
      · have : h (Sum.inr u) = Sum.inl y := by rw [← hs, h.apply_symm_apply]
        rw [show u = () from rfl, hstar] at this
        simp at this
  have hpre : IsPreconnected (Sum.inl '' ({p}ᶜ : Set L) : Set (L ⊕ Unit)) := by
    rw [← himg]
    exact (hq.image _ continuous_inl.continuousOn).image _ h.continuous.continuousOn
  have hp := ((Topology.IsEmbedding.inl (X := L) (Y := Unit)).isInducing.isPreconnected_image.1
    hpre).ordConnected.out (x := ⊥) (y := ⊤) hb.ne ht.ne'
  exact hp ⟨hb.le, ht.le⟩ rfl

/-- For every interior point `p` of `L`, `Str p` is an NS structure on `X` that is not a
homeomorphic image of either of the two structures in Example 1. -/
theorem third_structure {p : L} (hb : ⊥ < p) (ht : p < ⊤) :
    IsNS (Str p) ∧ (∀ h : (L ⊕ Unit) ≃ₜ (L ⊕ Unit), (fun A => h '' A) '' lastOrder L ≠ Str p) ∧
      ∀ h : (L ⊕ Unit) ≃ₜ (L ⊕ Unit), (fun A => h '' A) '' firstOrder L ≠ Str p := by
  refine ⟨isNS_Str p, fun h => ?_, fun h => ?_⟩
  · rw [lastOrder_eq]
    refine homeo_image_ne ?_ hb ht h
    have : ({⊤}ᶜ : Set L) = Iio ⊤ := by ext x; simp [lt_top_iff_ne_top]
    rw [this]
    exact ordConnected_Iio.isPreconnected
  · rw [firstOrder_eq]
    refine homeo_image_ne ?_ hb ht h
    have : ({⊥}ᶜ : Set L) = Ioi ⊥ := by ext x; simp [bot_lt_iff_ne_bot]
    rw [this]
    exact ordConnected_Ioi.isPreconnected

end Space

/-! ### The space of Example 1: `L = ω₁ × [0,1) ∪ {ω₁}` in the lexicographic order -/

section LongRay

variable (W : Type) [LinearOrder W] [WellFoundedLT W]

/-- `W × [0,1)` in the lexicographic order, with a last element added. -/
def Ray : Type := WithTop (W ×ₗ Ico (0 : ℝ) 1)

/-- The lexicographic order. -/
noncomputable abbrev rayOrder : LinearOrder (Ray W) :=
  inferInstanceAs (LinearOrder (WithTop (W ×ₗ Ico (0 : ℝ) 1)))

theorem exists_glb (s : Set (WithTop (W ×ₗ Ico (0 : ℝ) 1))) : ∃ x, IsGLB s x := by
  by_cases hs : ∃ w : W, ∃ r : Ico (0 : ℝ) 1, (toLex (w, r) : W ×ₗ Ico (0 : ℝ) 1) ∈
      (fun y : W ×ₗ Ico (0 : ℝ) 1 => (y : WithTop (W ×ₗ Ico (0 : ℝ) 1))) ⁻¹' s
  · obtain ⟨i, ⟨r₀, hr₀⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := W))
      {w | ∃ r : Ico (0 : ℝ) 1, ((toLex (w, r) : W ×ₗ Ico (0 : ℝ) 1) :
        WithTop (W ×ₗ Ico (0 : ℝ) 1)) ∈ s} hs
    let t : Set ℝ := {r | ∃ hr : r ∈ Ico (0 : ℝ) 1,
      ((toLex (i, (⟨r, hr⟩ : Ico (0 : ℝ) 1)) : W ×ₗ Ico (0 : ℝ) 1) :
        WithTop (W ×ₗ Ico (0 : ℝ) 1)) ∈ s}
    have hrt : (r₀ : ℝ) ∈ t := ⟨r₀.2, hr₀⟩
    have hbd : BddBelow t := ⟨0, fun r hr => hr.1.1⟩
    have hc0 : 0 ≤ sInf t := le_csInf ⟨_, hrt⟩ fun r hr => hr.1.1
    have hc1 : sInf t < 1 := (csInf_le hbd hrt).trans_lt r₀.2.2
    refine ⟨((toLex (i, (⟨sInf t, hc0, hc1⟩ : Ico (0 : ℝ) 1)) : W ×ₗ Ico (0 : ℝ) 1) :
      WithTop (W ×ₗ Ico (0 : ℝ) 1)), fun y hy => ?_, fun z hz => ?_⟩
    · induction y with
      | top => exact le_top
      | coe y =>
        obtain ⟨⟨w, r⟩, rfl⟩ := toLex.surjective y
        rw [WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex]
        rcases (not_lt.1 (hmin w ⟨r, hy⟩)).lt_or_eq with h | h
        · exact Or.inl h
        · subst h
          exact Or.inr ⟨rfl, csInf_le hbd ⟨r.2, hy⟩⟩
    · induction z with
      | top => exact absurd (hz hr₀) (by simp)
      | coe z =>
        obtain ⟨⟨w, r⟩, rfl⟩ := toLex.surjective z
        rw [WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex]
        have h0 := hz hr₀
        rw [WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex] at h0
        rcases h0 with h | ⟨h, -⟩
        · exact Or.inl h
        · refine Or.inr ⟨h, ?_⟩
          change (r : ℝ) ≤ sInf t
          refine le_csInf ⟨_, hrt⟩ fun r' hr' => ?_
          obtain ⟨hr1, hr2⟩ := hr'
          have h1 := hz hr2
          rw [WithTop.coe_le_coe, Prod.Lex.toLex_le_toLex] at h1
          rcases h1 with h1 | ⟨-, h1⟩
          · exact absurd h1 (by rw [show w = i from h]; exact lt_irrefl _)
          · exact h1
  · refine ⟨⊤, fun y hy => ?_, fun _ _ => le_top⟩
    induction y with
    | top => exact le_rfl
    | coe y =>
      obtain ⟨⟨w, r⟩, rfl⟩ := toLex.surjective y
      exact absurd ⟨w, r, hy⟩ hs

noncomputable instance : CompleteLinearOrder (Ray W) :=
  letI lo : LinearOrder (Ray W) := rayOrder W
  letI : OrderTop (Ray W) := inferInstanceAs (OrderTop (WithTop (W ×ₗ Ico (0 : ℝ) 1)))
  letI : OrderBot (Ray W) :=
    { bot := (exists_glb W univ).choose
      bot_le := fun _ => (exists_glb W univ).choose_spec.1 trivial }
  letI : BoundedOrder (Ray W) := { }
  { LinearOrder.toBiheytingAlgebra (Ray W), lo with
    sInf := fun s => (exists_glb W s).choose
    sSup := fun s => (exists_glb W (upperBounds s)).choose
    isGLB_sInf := fun s => (exists_glb W s).choose_spec
    isLUB_sSup := fun s => isGLB_upperBounds.1 (exists_glb W (upperBounds s)).choose_spec }

/-- The order used is the lexicographic one. -/
theorem ray_order : (CompleteLinearOrder.toLinearOrder : LinearOrder (Ray W)).toPartialOrder =
    (rayOrder W).toPartialOrder := rfl

noncomputable instance : TopologicalSpace (Ray W) := Preorder.topology (Ray W)

instance : OrderTopology (Ray W) := ⟨rfl⟩

instance : DenselyOrdered (Ray W) := by
  have : NoMaxOrder (Ico (0 : ℝ) 1) :=
    ⟨fun x => ⟨⟨((x : ℝ) + 1) / 2, by have := x.2.1; linarith, by have := x.2.2; linarith⟩,
      show (x : ℝ) < ((x : ℝ) + 1) / 2 by have := x.2.2; linarith⟩⟩
  exact inferInstanceAs (DenselyOrdered (WithTop (W ×ₗ Ico (0 : ℝ) 1)))

instance [Nonempty W] : Nontrivial (Ray W) :=
  ⟨⟨(⊤ : WithTop (W ×ₗ Ico (0 : ℝ) 1)),
    ((toLex (Classical.arbitrary W, ⟨0, le_rfl, one_pos⟩) : W ×ₗ Ico (0 : ℝ) 1) :
      WithTop (W ×ₗ Ico (0 : ℝ) 1)), WithTop.top_ne_coe⟩⟩

/-- The index set `ω₁`. -/
abbrev Omega1 : Type := (Ordinal.omega 1).ToType

instance : Nonempty Omega1 :=
  Ordinal.nonempty_toType_iff.2 (Ordinal.omega_pos 1).ne'

/-- `L = ω₁ × [0,1) ∪ {ω₁}`. -/
abbrev LongRay : Type := Ray Omega1

/-- **Example 1 of the paper is wrong where it says that the two structures coming from linear
orders are the only NS structures on `X`.** On `X = {*} ∪ L` there is an NS structure that is
neither of them, and is not a homeomorphic image of either of them. -/
theorem example1_claim_false : ∃ S : Set (Set (LongRay ⊕ Unit)), IsNS S ∧
    S ≠ lastOrder LongRay ∧ S ≠ firstOrder LongRay ∧
    (∀ h : (LongRay ⊕ Unit) ≃ₜ (LongRay ⊕ Unit), (fun A => h '' A) '' lastOrder LongRay ≠ S) ∧
    ∀ h : (LongRay ⊕ Unit) ≃ₜ (LongRay ⊕ Unit), (fun A => h '' A) '' firstOrder LongRay ≠ S := by
  obtain ⟨x, y, hxy⟩ := exists_pair_lt LongRay
  obtain ⟨p, h1, h2⟩ := exists_between hxy
  obtain ⟨hS, hl, hf⟩ := third_structure (bot_le.trans_lt h1) (h2.trans_le le_top)
  exact ⟨Str p, hS, fun e => hl (Homeomorph.refl _) (by simp [e]),
    fun e => hf (Homeomorph.refl _) (by simp [e]), hl, hf⟩

/-- The correct statement for the space of Example 1: its NS structures are exactly the families
`Str p`, one for each point `p` of `L`. -/
theorem example1_corrected (S : Set (Set (LongRay ⊕ Unit))) :
    IsNS S ↔ ∃! p : LongRay, S = Str p := isNS_iff

end LongRay

end NSStructures
