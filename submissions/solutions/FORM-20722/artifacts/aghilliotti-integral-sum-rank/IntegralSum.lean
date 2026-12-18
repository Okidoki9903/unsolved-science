import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

namespace IntegralSum

open Set Submodule

theorem avoid_forms {E : Type*} [AddCommGroup E] [Module ℚ E]
    (s : Finset (E →ₗ[ℚ] ℚ)) (h : ∀ f ∈ s, ∃ y, f y ≠ 0) :
    ∃ x, ∀ f ∈ s, f x ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert f s hn ih =>
    obtain ⟨x, hx⟩ := ih (fun g hg => h g (Finset.mem_insert_of_mem hg))
    obtain ⟨y, hy⟩ := h f (Finset.mem_insert_self _ _)
    let roots : Finset ℚ := (insert f s).image (fun g => -(g x) / g y)
    obtain ⟨t, ht⟩ := Finset.exists_notMem roots
    refine ⟨x + t • y, ?_⟩
    intro g hg hzero
    have heq : g x + t * g y = 0 := by simpa using hzero
    by_cases hz : g y = 0
    · have hne : g ≠ f := by rintro rfl; exact hy hz
      have hgs : g ∈ s := (Finset.mem_insert.mp hg).resolve_left hne
      exact hx g hgs (by simpa [hz] using heq)
    · apply ht
      apply Finset.mem_image.mpr
      refine ⟨g, hg, ?_⟩
      apply (div_eq_iff hz).2
      linarith

theorem linear_certificate {E ι η : Type*} [AddCommGroup E] [Module ℚ E]
    [Finite ι] [Fintype η] (L : ι → E →ₗ[ℚ] ℚ) (F : η → E →ₗ[ℚ] ℚ) :
    (∀ j, F j ∉ Submodule.span ℚ (Set.range L)) ↔
      ∃ x, (∀ i, L i x = 0) ∧ (∀ j, F j x ≠ 0) := by
  classical
  let K := ⨅ i, LinearMap.ker (L i)
  constructor
  · intro h
    let R (j : η) : K →ₗ[ℚ] ℚ := (F j).comp K.subtype
    have hR (j : η) : ∃ y : K, R j y ≠ 0 := by
      by_contra! hzero
      apply h j
      apply mem_span_of_iInf_ker_le_ker
      intro x hx
      exact hzero ⟨x, hx⟩
    obtain ⟨x, hx⟩ := avoid_forms (Finset.univ.image R) (by
      intro f hf
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hf
      exact hR j)
    exact ⟨x, by
      intro i
      exact (Submodule.mem_iInf _).mp x.property i,
      fun j => hx (R j) (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩
  · rintro ⟨x, hL, hF⟩ j hj
    apply hF j
    apply Submodule.span_induction (p := fun f _ => f x = 0) _ _ _ _ hj
    · rintro _ ⟨i, rfl⟩
      exact hL i
    · simp
    · intro f g _ _ hf hg
      simp [hf, hg]
    · intro a f _ hf
      simp [hf]


noncomputable def coord {V : Type*} (u : V) : (V → ℚ) →ₗ[ℚ] ℚ where
  toFun x := x u
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Edge {V : Type*} (adj : V → V → Prop) := {p : V × V // adj p.1 p.2}
def Nonedge {V : Type*} (adj : V → V → Prop) :=
  {p : V × V // p.1 ≠ p.2 ∧ ¬ adj p.1 p.2}
def Distinct (V : Type*) := {p : V × V // p.1 ≠ p.2}

noncomputable def sumForm {V : Type*} (u v w : V) : (V → ℚ) →ₗ[ℚ] ℚ :=
  coord u + coord v - coord w

noncomputable def forbidden {V : Type*} (adj : V → V → Prop) :
    Distinct V ⊕ (Nonedge adj × V) → (V → ℚ) →ₗ[ℚ] ℚ
  | .inl p => coord p.1.1 - coord p.1.2
  | .inr (p, w) => sumForm p.1.1 p.1.2 w

noncomputable def chosen {V : Type*} {adj : V → V → Prop}
    (w : Edge adj → V) (e : Edge adj) : (V → ℚ) →ₗ[ℚ] ℚ :=
  sumForm e.1.1 e.1.2 (w e)

def Represents {V A : Type*} [Add A] (adj : V → V → Prop) (x : V → A) : Prop :=
  Function.Injective x ∧
    ∀ u v, u ≠ v → (adj u v ↔ ∃ w, x u + x v = x w)

theorem rational_iff_certificate {V : Type*} [Fintype V] (adj : V → V → Prop)
    (loopless : ∀ u, ¬ adj u u) :
    (∃ x : V → ℚ, Represents adj x) ↔
    ∃ w : Edge adj → V, ∀ j, forbidden adj j ∉ Submodule.span ℚ (Set.range (chosen w)) := by
  classical
  let _ : Fintype (Distinct V) := by unfold Distinct; infer_instance
  let _ : Fintype (Nonedge adj) := by unfold Nonedge; infer_instance
  have _ : Finite (Edge adj) := Subtype.finite
  constructor
  · rintro ⟨x, inj, valid⟩
    have hex (e : Edge adj) : ∃ w, x e.1.1 + x e.1.2 = x w := by
      apply (valid _ _ ?_).mp e.2
      intro he
      exact loopless e.1.2 (he ▸ e.2)
    choose w hw using hex
    refine ⟨w, (linear_certificate (chosen w) (forbidden adj)).2 ⟨x, ?_, ?_⟩⟩
    · intro e
      simpa [chosen, sumForm, coord, sub_eq_zero] using hw e
    · intro j
      cases j with
      | inl p =>
        have hn := inj.ne p.2
        simpa [forbidden, coord, sub_ne_zero] using hn
      | inr p =>
        obtain ⟨pair, w⟩ := p
        have hn (he : x pair.1.1 + x pair.1.2 = x w) : False :=
          pair.2.2 ((valid _ _ pair.2.1).mpr ⟨w, he⟩)
        simpa [forbidden, sumForm, coord, sub_ne_zero] using hn
  · rintro ⟨w, cert⟩
    obtain ⟨x, hL, hF⟩ := (linear_certificate (chosen w) (forbidden adj)).1 cert
    refine ⟨x, ?_, ?_⟩
    · intro u v he
      by_contra hn
      exact hF (.inl ⟨(u, v), hn⟩) (by simp [forbidden, coord, he])
    · intro u v hne
      constructor
      · intro adj_uv
        let e : Edge adj := ⟨(u, v), adj_uv⟩
        exact ⟨w e, by simpa [e, chosen, sumForm, coord, sub_eq_zero] using hL e⟩
      · rintro ⟨j, hj⟩
        by_contra hn
        exact hF (.inr (⟨(u, v), hne, hn⟩, j))
          (by simp [forbidden, sumForm, coord, hj])


theorem clear_denominators {V : Type*} [Fintype V] (x : V → ℚ) :
    ∃ (D : ℚ) (a : V → ℤ), D ≠ 0 ∧ ∀ v, (a v : ℚ) = D * x v := by
  classical
  let N : ℕ := ∏ v : V, (x v).den
  let a (v : V) : ℤ := (x v).num * (↑(N / (x v).den) : ℤ)
  have hdvd (v : V) : (x v).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ v)
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => Rat.den_nz _
  refine ⟨N, a, Nat.cast_ne_zero.mpr hN, ?_⟩
  intro v
  have hden : ((x v).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
  have hdiv : ((N / (x v).den : ℕ) : ℚ) * ((x v).den : ℚ) = (N : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel (hdvd v)
  have hrat := Rat.num_div_den (x v)
  simp only [a, Int.cast_mul, Int.cast_natCast]
  calc
    ((x v).num : ℚ) * (↑(N / (x v).den) : ℚ) =
        (N : ℚ) * (((x v).num : ℚ) / ((x v).den : ℚ)) := by
      rw [← mul_div_assoc]
      apply (eq_div_iff hden).2
      calc
        ((x v).num : ℚ) * (↑(N / (x v).den) : ℚ) * ((x v).den : ℚ) =
            ((x v).num : ℚ) * (N : ℚ) := by rw [mul_assoc, hdiv]
        _ = _ := mul_comm _ _
    _ = (N : ℚ) * x v := by rw [hrat]

theorem integer_iff_rational {V : Type*} [Fintype V] (adj : V → V → Prop) :
    (∃ a : V → ℤ, Represents adj a) ↔ (∃ x : V → ℚ, Represents adj x) := by
  constructor
  · rintro ⟨a, inj, prop⟩
    refine ⟨fun v => a v, ?_, ?_⟩
    · intro u v h
      apply inj
      change (a u : ℚ) = (a v : ℚ) at h
      exact_mod_cast h
    · intro u v hne
      rw [prop u v hne]
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        change ((a u : ℚ) + (a v : ℚ)) = (a w : ℚ)
        exact_mod_cast hw
      · rintro ⟨w, hw⟩
        change ((a u : ℚ) + (a v : ℚ)) = (a w : ℚ) at hw
        exact ⟨w, by exact_mod_cast hw⟩
  · rintro ⟨x, inj, prop⟩
    obtain ⟨D, a, hD, hax⟩ := clear_denominators x
    refine ⟨a, ?_, ?_⟩
    · intro u v he
      apply inj
      apply mul_left_cancel₀ hD
      rw [← hax u, ← hax v, he]
    · intro u v hne
      rw [prop u v hne]
      have sums (w : V) : (x u + x v = x w) ↔ (a u + a v = a w) := by
        have h : ((a u + a v : ℤ) : ℚ) = D * (x u + x v) := by
          rw [Int.cast_add, hax u, hax v, mul_add]
        constructor
        · intro hx
          have he : ((a u + a v : ℤ) : ℚ) = (a w : ℚ) := by rw [h, hax w, hx]
          exact_mod_cast he
        · intro ha
          apply mul_left_cancel₀ hD
          rw [← h, ← hax w, ha]
      exact exists_congr sums

/-- A finite loopless graph has an integral sum labeling exactly when an edge-witness
choice leaves every collision and nonedge form outside the rational edge-row span. -/
theorem integer_iff_certificate {V : Type*} [Fintype V] (adj : V → V → Prop)
    (loopless : ∀ u, ¬ adj u u) :
    (∃ a : V → ℤ, Represents adj a) ↔
      ∃ w : Edge adj → V, ∀ j, forbidden adj j ∉ Submodule.span ℚ (Set.range (chosen w)) :=
  (integer_iff_rational adj).trans (rational_iff_certificate adj loopless)

end IntegralSum
