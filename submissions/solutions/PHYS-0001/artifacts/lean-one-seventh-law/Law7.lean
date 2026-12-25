import Mathlib

/-! # Theorem T2 for CSS codes. Part 1: cleaning lemmas (copied from clean/CssCleaning.lean). -/

open Module

set_option linter.unusedSectionVars false

namespace CssCleaning

variable {K Q : Type*} [Field K] [Fintype Q] [DecidableEq Q]

/-- `v ↦ (w ↦ v ⬝ᵥ w)`. -/
def dotDual : (Q → K) →ₗ[K] Module.Dual K (Q → K) :=
  LinearMap.mk₂ K (fun v w => v ⬝ᵥ w) (fun _ _ _ => add_dotProduct _ _ _)
    (fun _ _ _ => smul_dotProduct _ _ _) (fun _ _ _ => dotProduct_add _ _ _)
    (fun _ _ _ => dotProduct_smul _ _ _)

lemma dotDual_injective : Function.Injective (dotDual (K := K) (Q := Q)) := by
  intro v w h
  funext i
  have := congrArg (fun φ => φ (Pi.single i 1)) h
  simpa [dotDual] using this

/-- Orthogonal complement for the dot product. -/
def perp (S : Submodule K (Q → K)) : Submodule K (Q → K) :=
  (S.map dotDual).dualCoannihilator

lemma mem_perp {S : Submodule K (Q → K)} {x : Q → K} :
    x ∈ perp S ↔ ∀ s ∈ S, s ⬝ᵥ x = 0 := by
  simp [perp, Submodule.mem_dualCoannihilator, dotDual]

lemma finrank_perp_add (S : Submodule K (Q → K)) :
    finrank K (perp S) + finrank K S = Fintype.card Q := by
  have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq (S.map (dotDual (K := K)))
  have h2 : finrank K (S.map (dotDual (K := K))) = finrank K S :=
    (Submodule.equivMapOfInjective _ dotDual_injective S).finrank_eq.symm
  rw [Module.finrank_fintype_fun_eq_card] at h1
  unfold perp; omega

lemma le_perp_comm {S T : Submodule K (Q → K)} (h : S ≤ perp T) : T ≤ perp S := by
  intro t ht
  rw [mem_perp]
  intro s hs
  rw [dotProduct_comm]
  exact mem_perp.mp (h hs) t ht

lemma perp_inf_perp (S T : Submodule K (Q → K)) : perp S ⊓ perp T = perp (S ⊔ T) := by
  ext x
  simp only [Submodule.mem_inf, mem_perp]
  constructor
  · rintro ⟨hS, hT⟩ y hy
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hy
    rw [add_dotProduct, hS s hs, hT t ht, add_zero]
  · intro h
    exact ⟨fun s hs => h s (Submodule.mem_sup_left hs),
      fun t ht => h t (Submodule.mem_sup_right ht)⟩

/-- Vectors supported in `R`. -/
def supp (R : Finset Q) : Submodule K (Q → K) where
  carrier := {x | ∀ i, i ∉ R → x i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by intro i _; rfl
  smul_mem' := by
    intro c x hx i hi
    simp [hx i hi]

lemma mem_supp {R : Finset Q} {x : Q → K} : x ∈ supp R ↔ ∀ i, i ∉ R → x i = 0 := Iff.rfl

lemma supp_mono {R R' : Finset Q} (h : R ⊆ R') : supp (K := K) R ≤ supp R' :=
  fun _ hx i hi => hx i (fun h' => hi (h h'))

/-- `supp R ≃ (R → K)`. -/
def suppEquiv (R : Finset Q) : supp (K := K) R ≃ₗ[K] (R → K) where
  toFun x i := x.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨fun i => if h : i ∈ R then y ⟨i, h⟩ else 0, by
    intro i hi; simp [hi]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    by_cases h : i ∈ R
    · simp [h]
    · simp [h, x.2 i h]
  right_inv y := by
    funext ⟨i, h⟩
    simp [h]

lemma finrank_supp (R : Finset Q) : finrank K (supp (K := K) R) = R.card := by
  rw [(suppEquiv R).finrank_eq]
  simp

lemma supp_eq_perp (A : Finset Q) : supp (K := K) A = perp (supp Aᶜ) := by
  ext x
  rw [mem_perp, mem_supp]
  constructor
  · intro hx y hy
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ∈ A
    · rw [hy i (by simpa using hi), zero_mul]
    · rw [hx i hi, mul_zero]
  · intro h i hi
    have := h (Pi.single i 1) (by
      intro j hj
      have : j ≠ i := by rintro rfl; exact hj (by simpa using hi)
      simp [this])
    simpa using this

/-- Key count: `dim (perp S ∩ V_A) + dim S = |A| + dim (S ∩ V_{Aᶜ})`. -/
lemma finrank_perp_inf_supp (S : Submodule K (Q → K)) (A : Finset Q) :
    finrank K (perp S ⊓ supp A : Submodule K (Q → K)) + finrank K S =
      A.card + finrank K (S ⊓ supp Aᶜ : Submodule K (Q → K)) := by
  rw [supp_eq_perp A, perp_inf_perp]
  have h1 := finrank_perp_add (S ⊔ supp (K := K) Aᶜ)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S (supp (K := K) Aᶜ)
  have h3 := finrank_supp (K := K) Aᶜ
  have h4 := Finset.card_compl A
  have h5 := Finset.card_le_univ A
  omega

/-- Restriction argument: `dim (L ∩ V_{R1 ∪ R2}) ≤ dim (L ∩ V_{R1}) + |R2|`. -/
lemma finrank_inf_supp_union_le (L : Submodule K (Q → K)) (R1 R2 : Finset Q) :
    finrank K (L ⊓ supp (R1 ∪ R2) : Submodule K (Q → K)) ≤
      finrank K (L ⊓ supp R1 : Submodule K (Q → K)) + R2.card := by
  set A : Submodule K (Q → K) := L ⊓ supp (R1 ∪ R2)
  set B : Submodule K (Q → K) := supp R2ᶜ
  have hle : A ⊓ B ≤ L ⊓ supp R1 := by
    rintro x ⟨⟨hL, h12⟩, h2⟩
    refine ⟨hL, fun i hi => ?_⟩
    by_cases hi2 : i ∈ R2
    · exact h2 i (by simpa using hi2)
    · exact h12 i (by simp [hi, hi2])
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq A B
  have h2 := Submodule.finrank_mono hle
  have h3 : finrank K (A ⊔ B : Submodule K (Q → K)) ≤ Fintype.card Q := by
    have := Submodule.finrank_le (A ⊔ B)
    rwa [Module.finrank_fintype_fun_eq_card] at this
  have h4 : finrank K B = R2ᶜ.card := finrank_supp _
  have h5 := Finset.card_compl R2
  have h6 := Finset.card_le_univ R2
  omega

/-- X-logical classes supported on `R`: `dim (LX ∩ V_R) - dim (SX ∩ V_R)`. -/
noncomputable def gX (SX SZ : Submodule K (Q → K)) (R : Finset Q) : ℕ :=
  finrank K (perp SZ ⊓ supp R : Submodule K (Q → K)) -
    finrank K (SX ⊓ supp R : Submodule K (Q → K))

/-- Z-logical classes supported on `R`: `dim (LZ ∩ V_R) - dim (SZ ∩ V_R)`. -/
noncomputable def gZ (SX SZ : Submodule K (Q → K)) (R : Finset Q) : ℕ :=
  finrank K (perp SX ⊓ supp R : Submodule K (Q → K)) -
    finrank K (SZ ⊓ supp R : Submodule K (Q → K))

lemma gZ_eq_gX (SX SZ : Submodule K (Q → K)) (R : Finset Q) : gZ SX SZ R = gX SZ SX R := rfl

variable {SX SZ : Submodule K (Q → K)}

/-- `gX R` is the dimension of `((LX ∩ V_R) + SX) / SX`, the logical classes with a
representative supported on `R`. -/
theorem gX_eq_finrank_sup_sub (h : SX ≤ perp SZ) (R : Finset Q) :
    gX SX SZ R = finrank K ((perp SZ ⊓ supp R) ⊔ SX : Submodule K (Q → K)) - finrank K SX := by
  have he : (perp SZ ⊓ supp R) ⊓ SX = SX ⊓ supp (K := K) R := by
    apply le_antisymm
    · rintro x ⟨⟨_, hR⟩, hS⟩; exact ⟨hS, hR⟩
    · rintro x ⟨hS, hR⟩; exact ⟨⟨h hS, hR⟩, hS⟩
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (perp SZ ⊓ supp (K := K) R) SX
  rw [he] at h1
  unfold gX; omega

/-- (1) `k` is well defined: `dim LX - dim SX = dim LZ - dim SZ = |Q| - dim SX - dim SZ`. -/
theorem k_eq (h : SX ≤ perp SZ) :
    finrank K (perp SZ) - finrank K SX = finrank K (perp SX) - finrank K SZ ∧
    finrank K (perp SZ) - finrank K SX = Fintype.card Q - finrank K SX - finrank K SZ ∧
    finrank K SX + finrank K SZ ≤ Fintype.card Q := by
  have h1 := finrank_perp_add SZ
  have h2 := finrank_perp_add SX
  have h3 := Submodule.finrank_mono h
  omega

/-- (2) Subadditivity for X-logicals. -/
theorem gX_union_le (h : SX ≤ perp SZ) (R1 R2 : Finset Q) :
    gX SX SZ (R1 ∪ R2) ≤ gX SX SZ R1 + R2.card := by
  have h1 := finrank_inf_supp_union_le (perp SZ) R1 R2
  have h2 : finrank K (SX ⊓ supp R1 : Submodule K (Q → K)) ≤
      finrank K (SX ⊓ supp (R1 ∪ R2) : Submodule K (Q → K)) :=
    Submodule.finrank_mono (inf_le_inf_left _ (supp_mono Finset.subset_union_left))
  have h3 : finrank K (SX ⊓ supp R1 : Submodule K (Q → K)) ≤
      finrank K (perp SZ ⊓ supp R1 : Submodule K (Q → K)) :=
    Submodule.finrank_mono (inf_le_inf_right _ h)
  unfold gX; omega

/-- (2) Subadditivity for Z-logicals. -/
theorem gZ_union_le (h : SX ≤ perp SZ) (R1 R2 : Finset Q) :
    gZ SX SZ (R1 ∪ R2) ≤ gZ SX SZ R1 + R2.card :=
  gX_union_le (le_perp_comm h) R1 R2

/-- (3) Cleaning lemma (equality): `gZ A + gX Aᶜ = k`. -/
theorem cleaning_eq (h : SX ≤ perp SZ) (A : Finset Q) :
    gZ SX SZ A + gX SX SZ Aᶜ = finrank K (perp SZ) - finrank K SX := by
  have e1 := finrank_perp_inf_supp SX A
  have e2 := finrank_perp_inf_supp SZ Aᶜ
  rw [compl_compl] at e2
  have e3 := Finset.card_compl A
  have e4 := Finset.card_le_univ A
  have l1 : finrank K (SZ ⊓ supp A : Submodule K (Q → K)) ≤
      finrank K (perp SX ⊓ supp A : Submodule K (Q → K)) :=
    Submodule.finrank_mono (inf_le_inf_right _ (le_perp_comm h))
  have l2 : finrank K (SX ⊓ supp Aᶜ : Submodule K (Q → K)) ≤
      finrank K (perp SZ ⊓ supp Aᶜ : Submodule K (Q → K)) :=
    Submodule.finrank_mono (inf_le_inf_right _ h)
  have k1 := finrank_perp_add SZ
  have k2 := Submodule.finrank_mono h
  unfold gX gZ; omega

/-- (3) Cleaning inequality: `k ≤ gZ A + gX Aᶜ`. -/
theorem cleaning_le (h : SX ≤ perp SZ) (A : Finset Q) :
    finrank K (perp SZ) - finrank K SX ≤ gZ SX SZ A + gX SX SZ Aᶜ :=
  (cleaning_eq h A).ge

end CssCleaning

/-! Part 2: graph systole bound (copied from graphsys2/GraphSystole2.lean). -/

namespace GraphSys2

set_option linter.unusedSectionVars false

open Finset

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- GF(2) boundary map of the multigraph with endpoint maps `s t`. -/
def bd (s t : E → V) : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun f v := ∑ e, f e * ((if s e = v then 1 else 0) + (if t e = v then 1 else 0))
  map_add' f g := by
    funext v; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    funext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem bd_apply (s t : E → V) (f : E → ZMod 2) (v : V) :
    bd s t f v = ∑ e, f e * ((if s e = v then 1 else 0) + (if t e = v then 1 else 0)) := rfl

/-- The cycle space: kernel of the boundary map. -/
def cycles (s t : E → V) : Submodule (ZMod 2) (E → ZMod 2) := LinearMap.ker (bd s t)

theorem mem_cycles (s t : E → V) (f : E → ZMod 2) : f ∈ cycles s t ↔ bd s t f = 0 :=
  LinearMap.mem_ker

/-- Hamming weight. -/
def wt (f : E → ZMod 2) : ℕ := (univ.filter (fun e => f e ≠ 0)).card

/-- Cut edges: endpoints in different clusters. -/
def cut (s t : E → V) {C : Type*} [DecidableEq C] (cl : V → C) : Finset E :=
  univ.filter (fun e => cl (s e) ≠ cl (t e))

theorem wt_add_le (f g : E → ZMod 2) : wt (f + g) ≤ wt f + wt g := by
  unfold wt
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro e he
  simp only [mem_filter, mem_univ, true_and, mem_union, Pi.add_apply] at he ⊢
  by_contra h
  push Not at h
  exact he (by rw [h.1, h.2, add_zero])

theorem wt_single_le (e : E) : wt (Pi.single e (1 : ZMod 2)) ≤ 1 := by
  unfold wt
  refine le_trans (card_le_card (t := {e}) ?_) (by simp)
  intro a ha
  simp only [mem_filter, mem_univ, true_and] at ha
  by_contra h
  have hae : a ≠ e := by simpa using h
  exact ha (by simp [hae])

theorem bd_single (s t : E → V) (e : E) :
    bd s t (Pi.single e 1) = Pi.single (s e) 1 + Pi.single (t e) 1 := by
  funext v
  simp only [bd_apply, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Pi.add_apply]
  simp only [eq_comm]

/-- Key identity (swap of the double sum). -/
theorem sum_endpoint_paths (s t : E → V) (p : V → E → ZMod 2) (f : E → ZMod 2) :
    ∑ e, f e • (p (s e) + p (t e)) = ∑ x, bd s t f x • p x := by
  funext a
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, bd_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp only [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem sum_smul_single (f : E → ZMod 2) : ∑ e, f e • Pi.single e (1 : ZMod 2) = f := by
  funext a
  simp [Finset.sum_apply, Pi.single_apply]

private theorem char2_aux : ∀ x y z : ZMod 2, x + y + (x + z + (y + z)) = 0 := by decide

/-- **G1.** Cycles vanishing on the cut edges are in `W`. -/
theorem mem_W_of_vanish_on_cut
    (s t : E → V) (W : Submodule (ZMod 2) (E → ZMod 2))
    {C : Type*} (cl : V → C) (center : C → V) (p : V → E → ZMod 2) (R : ℕ)
    (hp_bd : ∀ x, bd s t (p x) = Pi.single x 1 + Pi.single (center (cl x)) 1)
    (hp_wt : ∀ x, wt (p x) ≤ R)
    (hW : ∀ g ∈ cycles s t, wt g ≤ 2 * R + 1 → g ∈ W)
    (f : E → ZMod 2) (hf : f ∈ cycles s t)
    (hD : ∀ e, cl (s e) ≠ cl (t e) → f e = 0) : f ∈ W := by
  have hf0 : bd s t f = 0 := (mem_cycles s t f).1 hf
  have key : ∑ e, f e • (Pi.single e (1 : ZMod 2) + (p (s e) + p (t e))) = f := by
    have h := sum_endpoint_paths s t p f
    rw [hf0] at h
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h
    rw [Finset.sum_congr rfl (fun e _ => smul_add (f e) _ _), Finset.sum_add_distrib,
      sum_smul_single, h, add_zero]
  rw [← key]
  refine Submodule.sum_mem _ (fun e _ => ?_)
  by_cases he : cl (s e) = cl (t e)
  · refine Submodule.smul_mem _ _ (hW _ ?_ ?_)
    · rw [mem_cycles, map_add, map_add, bd_single, hp_bd, hp_bd, he]
      funext v
      simp only [Pi.add_apply, Pi.zero_apply]
      exact char2_aux _ _ _
    · have h1 := wt_add_le (Pi.single e (1 : ZMod 2)) (p (s e) + p (t e))
      have h2 := wt_add_le (p (s e)) (p (t e))
      have h3 := wt_single_le e
      have h4 := hp_wt (s e)
      have h5 := hp_wt (t e)
      omega
  · rw [hD e he, zero_smul]
    exact W.zero_mem

/-- **G1, dimension form.** `dim (Z ⧸ (W ∩ Z)) ≤ #(cut edges)`. -/
theorem finrank_quot_le_card_cut
    (s t : E → V) (W : Submodule (ZMod 2) (E → ZMod 2))
    {C : Type*} [DecidableEq C] (cl : V → C) (center : C → V) (p : V → E → ZMod 2) (R : ℕ)
    (hp_bd : ∀ x, bd s t (p x) = Pi.single x 1 + Pi.single (center (cl x)) 1)
    (hp_wt : ∀ x, wt (p x) ≤ R)
    (hW : ∀ g ∈ cycles s t, wt g ≤ 2 * R + 1 → g ∈ W) :
    Module.finrank (ZMod 2) (↥(cycles s t) ⧸ W.comap (cycles s t).subtype)
      ≤ (cut s t cl).card := by
  let ρ : ↥(cycles s t) →ₗ[ZMod 2] (↥(cut s t cl) → ZMod 2) :=
    { toFun := fun f d => (f : E → ZMod 2) d
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker ρ ≤ W.comap (cycles s t).subtype := by
    intro f hf
    rw [Submodule.mem_comap, Submodule.coe_subtype]
    refine mem_W_of_vanish_on_cut s t W cl center p R hp_bd hp_wt hW f f.2 (fun e he => ?_)
    have h0 : ρ f = 0 := hf
    exact congr_fun h0 ⟨e, by simp [cut, he]⟩
  have h1 := Submodule.finrank_quotient_add_finrank (W.comap (cycles s t).subtype)
  have h2 := LinearMap.finrank_range_add_finrank_ker ρ
  have h3 := Submodule.finrank_mono hker
  have h4 : Module.finrank (ZMod 2) (LinearMap.range ρ) ≤ (cut s t cl).card := by
    refine (Submodule.finrank_le _).trans ?_
    simp
  omega


/-! ## G2: ball growing -/

/-- Edges with both endpoints in `U`. -/
def inE (s t : E → V) (U : Finset V) : Finset E := univ.filter (fun e => s e ∈ U ∧ t e ∈ U)

/-- Edges between `B` and `U \ B`. -/
def bdry (s t : E → V) (U B : Finset V) : Finset E :=
  univ.filter (fun e => (s e ∈ B ∧ t e ∈ U ∧ t e ∉ B) ∨ (t e ∈ B ∧ s e ∈ U ∧ s e ∉ B))

/-- Cut edges with both endpoints in `U`. -/
def cutIn (s t : E → V) {C : Type*} [DecidableEq C] (U : Finset V) (cl : V → C) : Finset E :=
  univ.filter (fun e => s e ∈ U ∧ t e ∈ U ∧ cl (s e) ≠ cl (t e))

/-- Ball of radius `r` around `v` in the graph induced on `U`. -/
def ball (s t : E → V) (U : Finset V) (v : V) : ℕ → Finset V
  | 0 => {v}
  | r + 1 => ball s t U v r ∪
      U.filter (fun x => ∃ e, (s e = x ∧ t e ∈ ball s t U v r) ∨ (t e = x ∧ s e ∈ ball s t U v r))

theorem ball_subset (s t : E → V) (U : Finset V) (v : V) (hv : v ∈ U) :
    ∀ r, ball s t U v r ⊆ U
  | 0 => by simpa [ball] using hv
  | r + 1 => by
    simp only [ball]
    exact union_subset (ball_subset s t U v hv r) (filter_subset _ _)

theorem ball_succ_sup (s t : E → V) (U : Finset V) (v : V) (r : ℕ) :
    ball s t U v r ⊆ ball s t U v (r + 1) := by
  intro x hx
  simp only [ball, mem_union]
  exact Or.inl hx

theorem mem_ball (s t : E → V) (U : Finset V) (v : V) : ∀ r, v ∈ ball s t U v r
  | 0 => by simp [ball]
  | r + 1 => ball_succ_sup s t U v r (mem_ball s t U v r)

private theorem char2_a : ∀ a b c : ZMod 2, a + b + (b + c) = a + c := by decide
private theorem char2_b : ∀ a b c : ZMod 2, a + b + (a + c) = b + c := by decide
private theorem char2_c : ∀ a : ZMod 2, (0 : ZMod 2) = a + a := by decide

theorem wt_zero : wt (0 : E → ZMod 2) = 0 := by simp [wt]

/-- Every vertex of the radius-`r` ball is joined to the center by a path vector of weight `≤ r`. -/
theorem ball_path (s t : E → V) (U : Finset V) (v : V) :
    ∀ r, ∀ x ∈ ball s t U v r, ∃ q : E → ZMod 2,
      bd s t q = Pi.single x 1 + Pi.single v 1 ∧ wt q ≤ r
  | 0 => by
    intro x hx
    have hxv : x = v := by simpa [ball] using hx
    subst hxv
    refine ⟨0, ?_, by rw [wt_zero]⟩
    funext a
    simp only [map_zero, Pi.zero_apply, Pi.add_apply]
    exact char2_c _
  | r + 1 => by
    intro x hx
    simp only [ball, mem_union, mem_filter] at hx
    rcases hx with hx | ⟨_, e, ⟨hs, ht⟩ | ⟨ht, hs⟩⟩
    · obtain ⟨q, hq, hw⟩ := ball_path s t U v r x hx
      exact ⟨q, hq, by omega⟩
    · obtain ⟨q, hq, hw⟩ := ball_path s t U v r (t e) ht
      refine ⟨Pi.single e 1 + q, ?_, ?_⟩
      · rw [map_add, bd_single, hq, hs]
        funext a
        simp only [Pi.add_apply]
        exact char2_a _ _ _
      · have h1 := wt_add_le (Pi.single e (1 : ZMod 2)) q
        have h2 := wt_single_le e
        omega
    · obtain ⟨q, hq, hw⟩ := ball_path s t U v r (s e) hs
      refine ⟨Pi.single e 1 + q, ?_, ?_⟩
      · rw [map_add, bd_single, hq, ht]
        funext a
        simp only [Pi.add_apply]
        exact char2_b _ _ _
      · have h1 := wt_add_le (Pi.single e (1 : ZMod 2)) q
        have h2 := wt_single_le e
        omega

/-- Growth: the boundary edges of `B_r` lie inside `B_{r+1}`. -/
theorem ball_growth (s t : E → V) (U : Finset V) (v : V) (r : ℕ) :
    (inE s t (ball s t U v r)).card + (bdry s t U (ball s t U v r)).card
      ≤ (inE s t (ball s t U v (r + 1))).card := by
  rw [← card_union_of_disjoint]
  · refine card_le_card ?_
    intro e he
    simp only [mem_union, inE, bdry, mem_filter, mem_univ, true_and] at he ⊢
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact ⟨ball_succ_sup s t U v r h1, ball_succ_sup s t U v r h2⟩
    · refine ⟨ball_succ_sup s t U v r h1, ?_⟩
      simp only [ball, mem_union, mem_filter]
      exact Or.inr ⟨h2, e, Or.inr ⟨rfl, h1⟩⟩
    · refine ⟨?_, ball_succ_sup s t U v r h1⟩
      simp only [ball, mem_union, mem_filter]
      exact Or.inr ⟨h2, e, Or.inl ⟨rfl, h1⟩⟩
  · refine disjoint_left.2 (fun e h1 h2 => ?_)
    simp only [inE, bdry, mem_filter, mem_univ, true_and] at h1 h2
    rcases h2 with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact h h1.2
    · exact h h1.1

/-- One block of `k` failing steps doubles `a`. -/
theorem block_growth (a b : ℕ → ℕ) (k : ℕ) (hab : ∀ r, a r + b r ≤ a (r + 1)) (m : ℕ) :
    ∀ j, (∀ i < j, a (m + i) < k * b (m + i)) → (k + j) * a m ≤ k * a (m + j) := by
  have hmono : Monotone a :=
    monotone_nat_of_le_succ (fun r => le_trans (Nat.le_add_right _ _) (hab r))
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro h
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h j (by omega)
    have h3 : k * a (m + j) + k * b (m + j) ≤ k * a (m + (j + 1)) := by
      rw [← mul_add, ← add_assoc]; exact Nat.mul_le_mul_left _ (hab _)
    have h4 : a m ≤ a (m + j) := hmono (by omega)
    have h5 : (k + (j + 1)) * a m = (k + j) * a m + a m := by ring
    omega

theorem doubling (a b : ℕ → ℕ) (k : ℕ) (hk : 1 ≤ k) (hab : ∀ r, a r + b r ≤ a (r + 1)) :
    ∀ n, (∀ r < n * k, a r < k * b r) → 2 ^ n * a 0 ≤ a (n * k) := by
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    have h1 := ih (fun r hr => h r (by nlinarith))
    have h2 := block_growth a b k hab (n * k) k (fun i hi => h _ (by nlinarith))
    have h3 : 2 * a (n * k) ≤ a (n * k + k) := by
      have : k * (2 * a (n * k)) ≤ k * a (n * k + k) := by nlinarith
      exact Nat.le_of_mul_le_mul_left this (by omega)
    rw [show (n + 1) * k = n * k + k by ring, pow_succ]
    nlinarith

/-- Ball existence: a ball of radius `≤ L*k` whose boundary is small relative to its inside. -/
theorem ball_exists (s t : E → V) (U : Finset V) (v : V) (hv : v ∈ U) (R k L : ℕ)
    (hkL : L * k ≤ R) (hL : Fintype.card E + 1 < 2 ^ L) :
    ∃ B ⊆ U, v ∈ B ∧
      (∀ x ∈ B, ∃ q : E → ZMod 2, bd s t q = Pi.single x 1 + Pi.single v 1 ∧ wt q ≤ R) ∧
      k * (bdry s t U B).card ≤ (inE s t B).card + 1 := by
  suffices h : ∃ r ≤ L * k, k * (bdry s t U (ball s t U v r)).card
      ≤ (inE s t (ball s t U v r)).card + 1 by
    obtain ⟨r, hr, hb⟩ := h
    refine ⟨ball s t U v r, ball_subset s t U v hv r, mem_ball s t U v r, ?_, hb⟩
    intro x hx
    obtain ⟨q, hq, hw⟩ := ball_path s t U v r x hx
    exact ⟨q, hq, by omega⟩
  by_cases hk : k = 0
  · exact ⟨0, by omega, by simp [hk]⟩
  by_contra hcon
  push Not at hcon
  have hd := doubling (fun r => (inE s t (ball s t U v r)).card + 1)
    (fun r => (bdry s t U (ball s t U v r)).card) k (by omega)
    (fun r => by have := ball_growth s t U v r; omega) L
    (fun r hr => hcon r (by omega))
  have hle : (inE s t (ball s t U v (L * k))).card ≤ Fintype.card E := card_le_univ _
  nlinarith

/-- Main induction: every vertex set `U` can be clustered with few cut edges inside `U`. -/
theorem cluster_exists (s t : E → V) (R k L : ℕ)
    (hkL : L * k ≤ R) (hL : Fintype.card E + 1 < 2 ^ L) (U : Finset V) :
    ∃ cl : V → V, ∃ p : V → E → ZMod 2,
      (∀ x ∈ U, bd s t (p x) = Pi.single x 1 + Pi.single (cl x) 1 ∧ wt (p x) ≤ R) ∧
      k * (cutIn s t U cl).card ≤ (inE s t U).card + U.card := by
  induction U using Finset.strongInduction with
  | H U ih =>
  rcases U.eq_empty_or_nonempty with hU | ⟨v, hv⟩
  · subst hU
    refine ⟨id, fun _ => 0, by simp, ?_⟩
    simp [cutIn]
  obtain ⟨B, hBU, hvB, hpath, hb⟩ := ball_exists s t U v hv R k L hkL hL
  choose! pB hpB using hpath
  obtain ⟨cl', p', hp', hcut'⟩ := ih (U \ B) (sdiff_ssubset hBU ⟨v, hvB⟩)
  refine ⟨fun x => if x ∈ B then v else cl' x, fun x => if x ∈ B then pB x else p' x, ?_, ?_⟩
  · intro x hx
    by_cases hxB : x ∈ B
    · simp only [hxB, ↓reduceIte]; exact hpB x hxB
    · simp only [hxB, ↓reduceIte]; exact hp' x (mem_sdiff.2 ⟨hx, hxB⟩)
  · have hsub : cutIn s t U (fun x => if x ∈ B then v else cl' x)
        ⊆ cutIn s t (U \ B) cl' ∪ bdry s t U B := by
      intro e he
      simp only [cutIn, bdry, mem_union, mem_filter, mem_univ, true_and, mem_sdiff] at he ⊢
      obtain ⟨h1, h2, h3⟩ := he
      by_cases hs : s e ∈ B <;> by_cases ht : t e ∈ B
      · simp [hs, ht] at h3
      · exact Or.inr (Or.inl ⟨hs, h2, ht⟩)
      · exact Or.inr (Or.inr ⟨ht, h1, hs⟩)
      · simp only [hs, ht, ↓reduceIte] at h3
        exact Or.inl ⟨⟨h1, hs⟩, ⟨h2, ht⟩, h3⟩
    have hc1 := card_le_card hsub
    have hc2 := card_union_le (cutIn s t (U \ B) cl') (bdry s t U B)
    have hin : (inE s t (U \ B)).card + (inE s t B).card ≤ (inE s t U).card := by
      rw [← card_union_of_disjoint]
      · refine card_le_card ?_
        intro e he
        simp only [inE, mem_union, mem_filter, mem_univ, true_and, mem_sdiff] at he ⊢
        rcases he with ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ | ⟨h1, h2⟩
        · exact ⟨h1, h2⟩
        · exact ⟨hBU h1, hBU h2⟩
      · refine disjoint_left.2 (fun e h1 h2 => ?_)
        simp only [inE, mem_filter, mem_univ, true_and, mem_sdiff] at h1 h2
        exact h1.1.2 h2.1
    have hcard := card_sdiff_add_card_eq_card hBU
    have hBpos : 0 < B.card := card_pos.2 ⟨v, hvB⟩
    have hk1 := Nat.mul_le_mul_left k (hc1.trans hc2)
    rw [mul_add] at hk1
    omega

/-- **G2.** Ball-growing clustering with `#cut * R ≤ 2 (|E|+|V|) (log₂(|E|+1) + 1)`. -/
theorem exists_clustering (s t : E → V) (R : ℕ) :
    ∃ cl : V → V, ∃ p : V → E → ZMod 2,
      (∀ x, bd s t (p x) = Pi.single x 1 + Pi.single (cl x) 1 ∧ wt (p x) ≤ R) ∧
      (cut s t cl).card * R
        ≤ 2 * (Fintype.card E + Fintype.card V) * (Nat.log 2 (Fintype.card E + 1) + 1) := by
  set L := Nat.log 2 (Fintype.card E + 1) + 1 with hLdef
  have hL : Fintype.card E + 1 < 2 ^ L := Nat.lt_pow_succ_log_self (by norm_num) _
  have hL0 : 0 < L := by omega
  set k := R / L with hkdef
  have hkL : L * k ≤ R := Nat.mul_div_le R L
  obtain ⟨cl, p, hp, hcut⟩ := cluster_exists s t R k L hkL hL univ
  have hinE : (inE s t (univ : Finset V)).card = Fintype.card E := by simp [inE]
  have hcutEq : cutIn s t (univ : Finset V) cl = cut s t cl := by simp [cutIn, cut]
  rw [hinE, hcutEq, card_univ] at hcut
  refine ⟨cl, p, fun x => hp x (mem_univ x), ?_⟩
  have hRlt : R < L * (k + 1) := Nat.lt_mul_div_succ R hL0
  have hcE : (cut s t cl).card ≤ Fintype.card E := card_le_univ _
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk] at hRlt
    have h1 : (cut s t cl).card * R ≤ Fintype.card E * L :=
      Nat.mul_le_mul hcE (by omega)
    nlinarith
  · have hR2 : R ≤ 2 * L * k := by nlinarith
    calc (cut s t cl).card * R ≤ (cut s t cl).card * (2 * L * k) := Nat.mul_le_mul_left _ hR2
      _ = 2 * L * (k * (cut s t cl).card) := by ring
      _ ≤ 2 * L * (Fintype.card E + Fintype.card V) := Nat.mul_le_mul_left _ hcut
      _ = 2 * (Fintype.card E + Fintype.card V) * L := by ring

theorem log_le_log_card (s : E → V) :
    Nat.log 2 (Fintype.card E + 1) ≤ Nat.log 2 (Fintype.card E + Fintype.card V) := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with hV | hV
  · have : IsEmpty V := Fintype.card_eq_zero_iff.1 hV
    have : IsEmpty E := ⟨fun e => isEmptyElim (s e)⟩
    simp
  · exact Nat.log_mono_right (by omega)

/-- **Main theorem (G1 + G2).** If `W` contains every cycle of weight `≤ 2R+1`, then
`dim (Z ⧸ (W ∩ Z)) * R ≤ 2 (|E|+|V|) (log₂(|E|+|V|) + 1)`. -/
theorem finrank_quot_mul_le (s t : E → V) (W : Submodule (ZMod 2) (E → ZMod 2)) (R : ℕ)
    (hW : ∀ g ∈ cycles s t, wt g ≤ 2 * R + 1 → g ∈ W) :
    Module.finrank (ZMod 2) (↥(cycles s t) ⧸ W.comap (cycles s t).subtype) * R
      ≤ 2 * (Fintype.card E + Fintype.card V)
          * (Nat.log 2 (Fintype.card E + Fintype.card V) + 1) := by
  obtain ⟨cl, p, hp, hcut⟩ := exists_clustering s t R
  have h1 := finrank_quot_le_card_cut s t W cl id p R (fun x => (hp x).1) (fun x => (hp x).2) hW
  have h2 := log_le_log_card (E := E) s
  calc _ ≤ (cut s t cl).card * R := Nat.mul_le_mul_right _ h1
    _ ≤ _ := hcut
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

end GraphSys2

/-! ## Part 3: Theorem T2

* `T2_counting` : `4 |Q| + 2 |C| ≤ 6 (|mX| + |mZ|)` (double counting of nonzero entries).
* `T2_main` : if no `Z`-logical (resp. `X`-logical) has weight `≤ 2R+1`, then
  `k * R ≤ |C| * R + 2 * (2 N (log₂ N + 1))` with `N = |Q| + |mX| + |mZ|`.

Proof of `T2_main`: the qubits `A` of `X`-degree `2` form the edges of a multigraph on the
`X`-checks; its cycle space is `ker H_X ∩ V_A`, so the graph systole bound gives
`gZ(A) * R ≤ ...`; symmetrically `gX(B) * R ≤ ...`; and the cleaning lemma gives
`k = gZ(A) + gX(Aᶜ) ≤ gZ(A) + gX(B) + |C|` since `Aᶜ ⊆ B ∪ C`.
-/

namespace T2

open CssCleaning GraphSys2 Module Finset
open scoped Matrix

set_option linter.unusedSectionVars false

variable {Q m : Type*} [Fintype Q] [DecidableEq Q] [Fintype m] [DecidableEq m]

/-- Row space of a parity-check matrix. -/
def rowSpace (H : Matrix m Q (ZMod 2)) : Submodule (ZMod 2) (Q → ZMod 2) :=
  Submodule.span (ZMod 2) (Set.range (fun i => H i))

/-- Column degree: number of checks acting on qubit `q`. -/
def deg (H : Matrix m Q (ZMod 2)) (q : Q) : ℕ := (univ.filter (fun i => H i q ≠ 0)).card

/-- Row weight. -/
def rowWt (H : Matrix m Q (ZMod 2)) (i : m) : ℕ := (univ.filter (fun q => H i q ≠ 0)).card

/-- Step 1: `perp (rowSpace H) = ker H`. -/
theorem mem_perp_rowSpace (H : Matrix m Q (ZMod 2)) (v : Q → ZMod 2) :
    v ∈ perp (rowSpace H) ↔ H *ᵥ v = 0 := by
  rw [mem_perp]
  constructor
  · intro h
    funext i
    exact h (H i) (Submodule.subset_span ⟨i, rfl⟩)
  · intro h s hs
    have hle : rowSpace H ≤ LinearMap.ker ((dotDual (K := ZMod 2) (Q := Q)).flip v) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.flip_apply]
      have := congr_fun h i
      simpa [dotDual, Matrix.mulVec] using this
    have := hle hs
    simpa [dotDual] using this

/-- Step 1: `SX ≤ perp SZ` from `HX * HZᵀ = 0`. -/
theorem rowSpace_le_perp {mX mZ : Type*} [Fintype mX] [Fintype mZ] [DecidableEq mZ]
    (HX : Matrix mX Q (ZMod 2)) (HZ : Matrix mZ Q (ZMod 2)) (hcomm : HX * HZᵀ = 0) :
    rowSpace HX ≤ perp (rowSpace HZ) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, mem_perp_rowSpace]
  funext j
  have := congr_fun (congr_fun hcomm i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at this
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  rw [← this]
  exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

/-- Extension by zero from `A` to `Q`. -/
def extL (A : Finset Q) : (A → ZMod 2) →ₗ[ZMod 2] (Q → ZMod 2) where
  toFun f q := if h : q ∈ A then f ⟨q, h⟩ else 0
  map_add' f g := by
    funext q
    by_cases h : q ∈ A <;> simp [h]
  map_smul' c f := by
    funext q
    by_cases h : q ∈ A <;> simp [h]

theorem extL_apply_mem (A : Finset Q) (f : A → ZMod 2) (e : A) : extL A f e = f e := by
  simp [extL, e.2]

theorem extL_injective (A : Finset Q) : Function.Injective (extL A) := fun f g h =>
  funext fun e => by
    have := congr_fun h e
    rwa [extL_apply_mem, extL_apply_mem] at this

theorem range_extL (A : Finset Q) : LinearMap.range (extL A) = supp (K := ZMod 2) A := by
  ext x
  constructor
  · rintro ⟨f, rfl⟩ i hi
    simp [extL, hi]
  · intro hx
    refine ⟨fun e => x e, ?_⟩
    funext q
    by_cases h : q ∈ A
    · simp [extL, h]
    · simp [extL, h, hx q h]

theorem wt_extL_le (A : Finset Q) (f : A → ZMod 2) : wt (extL A f) ≤ wt f := by
  unfold wt
  calc (univ.filter fun q => extL A f q ≠ 0).card
      ≤ ((univ.filter fun e => f e ≠ 0).map (Function.Embedding.subtype _)).card := by
        apply card_le_card
        intro q hq
        simp only [mem_filter, mem_univ, true_and] at hq
        by_cases h : q ∈ A
        · simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
          exact ⟨⟨q, h⟩, by simpa [extL, h] using hq, rfl⟩
        · exact absurd (by simp [extL, h]) hq
    _ = _ := card_map _

private theorem zmod2_ne_zero : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide

/-- Step 3: the graph boundary map is `H` restricted to the degree-2 columns. -/
theorem bd_eq (H : Matrix m Q (ZMod 2)) (A : Finset Q) (s t : A → m)
    (hst : ∀ e : A, s e ≠ t e ∧ univ.filter (fun i => H i e ≠ 0) = {s e, t e})
    (f : A → ZMod 2) : bd s t f = H *ᵥ extL A f := by
  funext i
  rw [bd_apply]
  have hsum : (H *ᵥ extL A f) i = ∑ e : A, H i e * f e := by
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.sum_subset (subset_univ A) ?_]
    · rw [← Finset.sum_coe_sort A]
      refine sum_congr rfl (fun e _ => ?_)
      rw [extL_apply_mem]
    · intro q _ hq
      simp [extL, hq]
  rw [hsum]
  refine sum_congr rfl (fun e _ => ?_)
  rw [mul_comm]
  congr 1
  obtain ⟨hne, hN⟩ := hst e
  have hmem : ∀ j, H j e ≠ 0 ↔ j = s e ∨ j = t e := fun j => by
    have := congr_arg (j ∈ ·) hN
    simpa using this
  by_cases h1 : s e = i
  · subst h1
    have : t e ≠ s e := Ne.symm hne
    simp only [ite_true, this, ite_false, add_zero]
    exact (zmod2_ne_zero _ ((hmem _).2 (Or.inl rfl))).symm
  · by_cases h2 : t e = i
    · subst h2
      simp only [h1, ite_true, ite_false, zero_add]
      exact (zmod2_ne_zero _ ((hmem _).2 (Or.inr rfl))).symm
    · simp only [h1, h2, ite_false, add_zero]
      by_contra hc
      rcases (hmem i).1 (Ne.symm hc) with h | h
      · exact h1 h.symm
      · exact h2 h.symm

/-- Steps 2-5: graph systole bound for the qubits of degree 2.
With `L = perp (rowSpace H) = ker H` and `S ≤ L`, if every `v ∈ ker H` of weight `≤ 2R+1`
lies in `S`, then `(dim (L ∩ V_A) - dim (S ∩ V_A)) * R ≤ 2 (|A|+|m|) (log₂(|A|+|m|)+1)`. -/
theorem graph_bound (H : Matrix m Q (ZMod 2)) (S : Submodule (ZMod 2) (Q → ZMod 2))
    (hS : S ≤ perp (rowSpace H)) (A : Finset Q) (hA : ∀ q ∈ A, deg H q = 2) (R : ℕ)
    (hR : ∀ v, H *ᵥ v = 0 → wt v ≤ 2 * R + 1 → v ∈ S) :
    (finrank (ZMod 2) (perp (rowSpace H) ⊓ supp A : Submodule (ZMod 2) (Q → ZMod 2)) -
        finrank (ZMod 2) (S ⊓ supp A : Submodule (ZMod 2) (Q → ZMod 2))) * R
      ≤ 2 * (A.card + Fintype.card m) * (Nat.log 2 (A.card + Fintype.card m) + 1) := by
  have hcard : ∀ e : A, (univ.filter (fun i => H i e ≠ 0)).card = 2 := fun e => hA e e.2
  choose s t hst using fun e : A => Finset.card_eq_two.mp (hcard e)
  have hcyc : cycles s t = Submodule.comap (extL A) (perp (rowSpace H)) := by
    ext f
    rw [mem_cycles, Submodule.mem_comap, mem_perp_rowSpace, bd_eq H A s t hst]
  obtain ⟨W, hWdef⟩ : ∃ W, W = Submodule.comap (extL A) S ⊓ cycles s t := ⟨_, rfl⟩
  have hW : ∀ g ∈ cycles s t, wt g ≤ 2 * R + 1 → g ∈ W := by
    intro g hg hwt
    rw [hWdef]
    refine ⟨?_, hg⟩
    rw [hcyc, Submodule.mem_comap, mem_perp_rowSpace] at hg
    exact hR _ hg (le_trans (wt_extL_le A g) hwt)
  have hmain := finrank_quot_mul_le s t W R hW
  rw [Fintype.card_coe] at hmain
  have hWle : W ≤ cycles s t := by rw [hWdef]; exact inf_le_right
  have h1 := Submodule.finrank_quotient_add_finrank (W.comap (cycles s t).subtype)
  have h2 := (Submodule.comapSubtypeEquivOfLe hWle).finrank_eq
  have h3 : finrank (ZMod 2) (cycles s t) =
      finrank (ZMod 2) (perp (rowSpace H) ⊓ supp A : Submodule (ZMod 2) (Q → ZMod 2)) := by
    rw [(Submodule.equivMapOfInjective _ (extL_injective A) (cycles s t)).finrank_eq, hcyc,
      Submodule.map_comap_eq, range_extL, inf_comm]
  have h4 : finrank (ZMod 2) W =
      finrank (ZMod 2) (S ⊓ supp A : Submodule (ZMod 2) (Q → ZMod 2)) := by
    have hWe : W = Submodule.comap (extL A) S := by
      rw [hWdef, hcyc, ← Submodule.comap_inf, inf_eq_left.mpr hS]
    rw [(Submodule.equivMapOfInjective _ (extL_injective A) W).finrank_eq, hWe,
      Submodule.map_comap_eq, range_extL, inf_comm]
  rw [h2, h4, h3] at h1
  have heq : finrank (ZMod 2) (perp (rowSpace H) ⊓ supp A : Submodule (ZMod 2) (Q → ZMod 2)) -
        finrank (ZMod 2) (S ⊓ supp A : Submodule (ZMod 2) (Q → ZMod 2)) =
      finrank (ZMod 2) (↥(cycles s t) ⧸ W.comap (cycles s t).subtype) := by omega
  rw [heq]
  exact hmain

/-- Double counting: sum of column degrees = sum of row weights. -/
theorem sum_deg_eq (H : Matrix m Q (ZMod 2)) : ∑ q, deg H q = ∑ i, rowWt H i := by
  simp only [deg, rowWt, card_filter]
  exact Finset.sum_comm

theorem sum_deg_le (H : Matrix m Q (ZMod 2)) (hw : ∀ i, rowWt H i ≤ 6) :
    ∑ q, deg H q ≤ 6 * Fintype.card m := by
  rw [sum_deg_eq]
  calc ∑ i, rowWt H i ≤ ∑ _i : m, 6 := Finset.sum_le_sum (fun i _ => hw i)
    _ = 6 * Fintype.card m := by simp [mul_comm]

variable {mX mZ : Type*} [Fintype mX] [DecidableEq mX] [Fintype mZ] [DecidableEq mZ]

/-- **T2, counting part.** With row weights `≤ 6` and all column degrees `≥ 2`,
`4 |Q| + 2 |C| ≤ 6 (|mX| + |mZ|)`, where `C` = qubits with both degrees `≥ 3`. -/
theorem T2_counting (HX : Matrix mX Q (ZMod 2)) (HZ : Matrix mZ Q (ZMod 2))
    (hwX : ∀ i, rowWt HX i ≤ 6) (hwZ : ∀ j, rowWt HZ j ≤ 6)
    (hdeg : ∀ q, 2 ≤ deg HX q ∧ 2 ≤ deg HZ q) :
    4 * Fintype.card Q + 2 * (univ.filter (fun q => 3 ≤ deg HX q ∧ 3 ≤ deg HZ q)).card
      ≤ 6 * (Fintype.card mX + Fintype.card mZ) := by
  have h1 : 4 * Fintype.card Q + 2 * (univ.filter (fun q => 3 ≤ deg HX q ∧ 3 ≤ deg HZ q)).card
      = ∑ q, (4 + 2 * (if 3 ≤ deg HX q ∧ 3 ≤ deg HZ q then 1 else 0)) := by
    rw [card_filter, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [mul_comm]
  have h2 : ∑ q, (4 + 2 * (if 3 ≤ deg HX q ∧ 3 ≤ deg HZ q then 1 else 0))
      ≤ ∑ q, deg HX q + ∑ q, deg HZ q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun q _ => ?_)
    have := hdeg q
    split_ifs with h <;> omega
  have h3 := sum_deg_le HX hwX
  have h4 := sum_deg_le HZ hwZ
  omega

/-- **T2, main part.** Let `SX, SZ` be the row spaces, `k = dim (perp SZ) - dim SX`,
`A = {q | degX q ≤ 2}`, `B = {q | degZ q ≤ 2}`, `C = {q | degX q ≥ 3 ∧ degZ q ≥ 3}`.
If every `Z`-cycle (`HX v = 0`) and every `X`-cycle (`HZ v = 0`) of weight `≤ 2R+1` is a
stabilizer, then `k * R ≤ |C| * R + 2 * (2 N (log₂ N + 1))`, `N = |Q| + |mX| + |mZ|`. -/
theorem T2_main (HX : Matrix mX Q (ZMod 2)) (HZ : Matrix mZ Q (ZMod 2)) (hcomm : HX * HZᵀ = 0)
    (hdeg : ∀ q, 2 ≤ deg HX q ∧ 2 ≤ deg HZ q) (R : ℕ)
    (hZ : ∀ v, HX *ᵥ v = 0 → wt v ≤ 2 * R + 1 → v ∈ rowSpace HZ)
    (hX : ∀ v, HZ *ᵥ v = 0 → wt v ≤ 2 * R + 1 → v ∈ rowSpace HX) :
    (finrank (ZMod 2) (perp (rowSpace HZ)) - finrank (ZMod 2) (rowSpace HX)) * R
      ≤ (univ.filter (fun q => 3 ≤ deg HX q ∧ 3 ≤ deg HZ q)).card * R
        + 2 * (2 * (Fintype.card Q + Fintype.card mX + Fintype.card mZ)
          * (Nat.log 2 (Fintype.card Q + Fintype.card mX + Fintype.card mZ) + 1)) := by
  set SX := rowSpace HX with hSX
  set SZ := rowSpace HZ with hSZ
  set N := Fintype.card Q + Fintype.card mX + Fintype.card mZ with hN
  set A := univ.filter (fun q => deg HX q ≤ 2) with hA
  set B := univ.filter (fun q => deg HZ q ≤ 2) with hB
  set C := univ.filter (fun q => 3 ≤ deg HX q ∧ 3 ≤ deg HZ q) with hC
  have h : SX ≤ perp SZ := rowSpace_le_perp HX HZ hcomm
  have hZX : SZ ≤ perp SX := le_perp_comm h
  -- graph bounds
  have gA := graph_bound HX SZ hZX A
    (fun q hq => by have := hdeg q; simp [hA] at hq; omega) R hZ
  have gB := graph_bound HZ SX h B
    (fun q hq => by have := hdeg q; simp [hB] at hq; omega) R hX
  change gZ SX SZ A * R ≤ _ at gA
  change gX SX SZ B * R ≤ _ at gB
  -- cleaning
  have hclean := cleaning_eq h A
  have hsub : Aᶜ ⊆ B ∪ C := by
    intro q hq
    simp only [hA, hB, hC, mem_compl, mem_filter, mem_univ, true_and, mem_union] at hq ⊢
    omega
  have hmono : gX SX SZ Aᶜ ≤ gX SX SZ (B ∪ C) := by
    rw [gX_eq_finrank_sup_sub h, gX_eq_finrank_sup_sub h]
    have := Submodule.finrank_mono
      (sup_le_sup_right (inf_le_inf_left (perp SZ) (supp_mono (K := ZMod 2) hsub)) SX)
    omega
  have hunion := gX_union_le h B C
  have hk : finrank (ZMod 2) (perp SZ) - finrank (ZMod 2) SX
      ≤ gZ SX SZ A + gX SX SZ B + C.card := by omega
  -- size bounds
  have hlog : ∀ a b : ℕ, a ≤ Fintype.card Q → b ≤ Fintype.card mX + Fintype.card mZ →
      2 * (a + b) * (Nat.log 2 (a + b) + 1) ≤ 2 * N * (Nat.log 2 N + 1) := by
    intro a b ha hb
    have hab : a + b ≤ N := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hab)
      (Nat.add_le_add_right (Nat.log_mono_right hab) _)
  have fA := hlog A.card (Fintype.card mX) (card_le_univ _) (by omega)
  have fB := hlog B.card (Fintype.card mZ) (card_le_univ _) (by omega)
  calc (finrank (ZMod 2) (perp SZ) - finrank (ZMod 2) SX) * R
      ≤ (gZ SX SZ A + gX SX SZ B + C.card) * R := Nat.mul_le_mul_right _ hk
    _ = gZ SX SZ A * R + gX SX SZ B * R + C.card * R := by ring
    _ ≤ _ := by omega

end T2

/-! ## Part 4: the 1/7 law

With row weights `≤ 6` and all column degrees `≥ 2`,
`7 k ≤ |Q| + (gZ(A) + sA) + (gX(B) + sB) + 7 (redX + redZ)`, where
`A = {q | degX q ≤ 2}`, `B = {q | degZ q ≤ 2}`, `sA = dim (SZ ∩ V_A)`, `sB = dim (SX ∩ V_B)`,
and `redX = |mX| - rank HX`, `redZ = |mZ| - rank HZ` are the numbers of redundant checks.
-/

namespace Law7

open CssCleaning GraphSys2 T2 Module Finset
open scoped Matrix

set_option linter.unusedSectionVars false

variable {Q m : Type*} [Fintype Q] [DecidableEq Q] [Fintype m] [DecidableEq m]

/-- `rank H ≤ #rows`. -/
theorem finrank_rowSpace_le (H : Matrix m Q (ZMod 2)) :
    finrank (ZMod 2) (rowSpace H) ≤ Fintype.card m :=
  finrank_range_le_card (R := ZMod 2) (b := fun i => H i)

/-- (a) Cycle-space dimension: `|A| ≤ dim (ker H ∩ V_A) + rank H` (rank–nullity). -/
theorem card_le_cycles (H : Matrix m Q (ZMod 2)) (A : Finset Q) :
    A.card ≤ finrank (ZMod 2) (perp (rowSpace H) ⊓ supp A : Submodule (ZMod 2) (Q → ZMod 2))
      + finrank (ZMod 2) (rowSpace H) := by
  have := finrank_perp_inf_supp (rowSpace H) A
  omega

/-- (c) Double counting: `3 |Q| ≤ 6 |m| + |A|`, `A = {q | deg q ≤ 2}`. -/
theorem counting (H : Matrix m Q (ZMod 2)) (hw : ∀ i, rowWt H i ≤ 6)
    (hdeg : ∀ q, 2 ≤ deg H q) :
    3 * Fintype.card Q ≤ 6 * Fintype.card m + (univ.filter (fun q => deg H q ≤ 2)).card := by
  have h1 : 3 * Fintype.card Q = ∑ _q : Q, 3 := by simp [mul_comm]
  have h2 : ∑ _q : Q, 3 ≤ ∑ q, (deg H q + if deg H q ≤ 2 then 1 else 0) := by
    refine Finset.sum_le_sum (fun q _ => ?_)
    have := hdeg q
    split_ifs with h <;> omega
  rw [Finset.sum_add_distrib, ← card_filter] at h2
  have h3 := sum_deg_le H hw
  omega

variable {mX mZ : Type*} [Fintype mX] [DecidableEq mX] [Fintype mZ] [DecidableEq mZ]

/-- (b)+(c)+(d), Z side: `3 |Q| ≤ 6 |mX| + rank HX + gZ(A) + sA`. -/
theorem side_Z (HX : Matrix mX Q (ZMod 2)) (HZ : Matrix mZ Q (ZMod 2)) (hcomm : HX * HZᵀ = 0)
    (hwX : ∀ i, rowWt HX i ≤ 6) (hdeg : ∀ q, 2 ≤ deg HX q) :
    3 * Fintype.card Q ≤ 6 * Fintype.card mX + finrank (ZMod 2) (rowSpace HX)
      + (gZ (rowSpace HX) (rowSpace HZ) (univ.filter (fun q => deg HX q ≤ 2))
        + finrank (ZMod 2) (rowSpace HZ ⊓ supp (univ.filter (fun q => deg HX q ≤ 2)) :
            Submodule (ZMod 2) (Q → ZMod 2))) := by
  set A := univ.filter (fun q => deg HX q ≤ 2)
  have hZX : rowSpace HZ ≤ perp (rowSpace HX) := le_perp_comm (rowSpace_le_perp HX HZ hcomm)
  have l1 : finrank (ZMod 2) (rowSpace HZ ⊓ supp A : Submodule (ZMod 2) (Q → ZMod 2)) ≤
      finrank (ZMod 2) (perp (rowSpace HX) ⊓ supp A : Submodule (ZMod 2) (Q → ZMod 2)) :=
    Submodule.finrank_mono (inf_le_inf_right _ hZX)
  have h1 := card_le_cycles HX A
  have h2 : 3 * Fintype.card Q ≤ 6 * Fintype.card mX + A.card := counting HX hwX hdeg
  unfold gZ; omega

/-- (e) X side: `3 |Q| ≤ 6 |mZ| + rank HZ + gX(B) + sB`. -/
theorem side_X (HX : Matrix mX Q (ZMod 2)) (HZ : Matrix mZ Q (ZMod 2)) (hcomm : HX * HZᵀ = 0)
    (hwZ : ∀ j, rowWt HZ j ≤ 6) (hdeg : ∀ q, 2 ≤ deg HZ q) :
    3 * Fintype.card Q ≤ 6 * Fintype.card mZ + finrank (ZMod 2) (rowSpace HZ)
      + (gX (rowSpace HX) (rowSpace HZ) (univ.filter (fun q => deg HZ q ≤ 2))
        + finrank (ZMod 2) (rowSpace HX ⊓ supp (univ.filter (fun q => deg HZ q ≤ 2)) :
            Submodule (ZMod 2) (Q → ZMod 2))) := by
  set B := univ.filter (fun q => deg HZ q ≤ 2)
  have hXZ : rowSpace HX ≤ perp (rowSpace HZ) := rowSpace_le_perp HX HZ hcomm
  have l1 : finrank (ZMod 2) (rowSpace HX ⊓ supp B : Submodule (ZMod 2) (Q → ZMod 2)) ≤
      finrank (ZMod 2) (perp (rowSpace HZ) ⊓ supp B : Submodule (ZMod 2) (Q → ZMod 2)) :=
    Submodule.finrank_mono (inf_le_inf_right _ hXZ)
  have h1 := card_le_cycles HZ B
  have h2 : 3 * Fintype.card Q ≤ 6 * Fintype.card mZ + B.card := counting HZ hwZ hdeg
  unfold gX; omega

/-- **The 1/7 law.** -/
theorem law7 (HX : Matrix mX Q (ZMod 2)) (HZ : Matrix mZ Q (ZMod 2)) (hcomm : HX * HZᵀ = 0)
    (hwX : ∀ i, rowWt HX i ≤ 6) (hwZ : ∀ j, rowWt HZ j ≤ 6)
    (hdeg : ∀ q, 2 ≤ deg HX q ∧ 2 ≤ deg HZ q) :
    7 * (finrank (ZMod 2) (perp (rowSpace HZ)) - finrank (ZMod 2) (rowSpace HX))
      ≤ Fintype.card Q
        + (gZ (rowSpace HX) (rowSpace HZ) (univ.filter (fun q => deg HX q ≤ 2))
          + finrank (ZMod 2) (rowSpace HZ ⊓ supp (univ.filter (fun q => deg HX q ≤ 2)) :
              Submodule (ZMod 2) (Q → ZMod 2)))
        + (gX (rowSpace HX) (rowSpace HZ) (univ.filter (fun q => deg HZ q ≤ 2))
          + finrank (ZMod 2) (rowSpace HX ⊓ supp (univ.filter (fun q => deg HZ q ≤ 2)) :
              Submodule (ZMod 2) (Q → ZMod 2)))
        + 7 * ((Fintype.card mX - finrank (ZMod 2) (rowSpace HX))
          + (Fintype.card mZ - finrank (ZMod 2) (rowSpace HZ))) := by
  have hZ := side_Z HX HZ hcomm hwX (fun q => (hdeg q).1)
  have hX := side_X HX HZ hcomm hwZ (fun q => (hdeg q).2)
  have hk := k_eq (rowSpace_le_perp HX HZ hcomm)
  have r1 := finrank_rowSpace_le HX
  have r2 := finrank_rowSpace_le HZ
  omega

end Law7
