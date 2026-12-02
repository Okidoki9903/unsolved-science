import Mathlib

/-!
# ARXM-30164 — Zălinescu, "On three open problems related to quasi relative interior"
(arXiv:1406.2533v1)

Lean 4 / Mathlib formalization of the paper's answers to the three problems:

* **Borwein–Goebel (2003), question 1**: "Can `qri C + qri D` be a proper subset of `qri (C + D)`?"
  Answer: yes. `borwein_goebel_question_one` (via Example 2 in `ℓ²`, together with the general
  inclusion `qri_add_subset`, Proposition 1 (6)).
* **Grad–Pop (2014) conjecture**: "for convex `A, B` with `qi B ≠ ∅`, `A + qi B = qi (A + B)`".
  Answer: false. `grad_pop_conjecture_false` (Example 2).
* **Borwein–Goebel (2003), question 2**: "Can `qri (C ∩ D) ⊆ qri C ∩ qri D` fail when
  `qri C ∩ qri D ≠ ∅`?" Answer: no. `qri_inter_subset` (Proposition 3 (ii)), proved in every real
  locally convex topological vector space.

Definitions follow the paper: `cone A = [0,∞)·A` (it contains `0` whenever `A ≠ ∅`, which is always
the case below since `x ∈ C`), `qi C = {x ∈ C | cl cone (C - x) = X}`,
`qri C = {x ∈ C | cl cone (C - x) is a linear subspace}`.
The results are Zălinescu's; this file only machine-checks them.
-/

open Set
open scoped Pointwise

set_option linter.unusedSectionVars false

namespace QuasiRelativeInterior

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Conic hull `cone A = [0,∞) • A`. -/
def cone (A : Set E) : Set E := {y | ∃ t : ℝ, 0 ≤ t ∧ ∃ a ∈ A, t • a = y}

/-- `C - x`. -/
def shift (C : Set E) (x : E) : Set E := (fun c => c - x) '' C

/-- Quasi interior (Borwein–Goebel): `qi C = {x ∈ C | cl cone (C - x) = X}`. -/
def qi (C : Set E) : Set E := {x | x ∈ C ∧ closure (cone (shift C x)) = univ}

/-- Quasi relative interior (Borwein–Lewis): `qri C = {x ∈ C | cl cone (C - x) is a linear space}`. -/
def qri (C : Set E) : Set E :=
  {x | x ∈ C ∧ ∃ V : Submodule ℝ E, closure (cone (shift C x)) = (V : Set E)}

lemma qri_subset (C : Set E) : qri C ⊆ C := fun _ h => h.1
lemma qi_subset (C : Set E) : qi C ⊆ C := fun _ h => h.1

lemma sub_mem_cone {C : Set E} {x c : E} (hc : c ∈ C) : c - x ∈ cone (shift C x) :=
  ⟨1, zero_le_one, c - x, ⟨c, hc, rfl⟩, one_smul _ _⟩

lemma zero_mem_cone {C : Set E} {x : E} (hx : x ∈ C) : (0 : E) ∈ cone (shift C x) :=
  ⟨0, le_rfl, x - x, ⟨x, hx, rfl⟩, zero_smul _ _⟩

lemma cone_smul {A : Set E} {a : E} (ha : a ∈ cone A) {t : ℝ} (ht : 0 ≤ t) : t • a ∈ cone A := by
  obtain ⟨s, hs, b, hb, rfl⟩ := ha
  exact ⟨t * s, mul_nonneg ht hs, b, hb, by rw [mul_smul]⟩

lemma cone_add {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ C) {a b : E}
    (ha : a ∈ cone (shift C x)) (hb : b ∈ cone (shift C x)) : a + b ∈ cone (shift C x) := by
  obtain ⟨s, hs, _, ⟨c₁, hc₁, rfl⟩, rfl⟩ := ha
  obtain ⟨t, ht, _, ⟨c₂, hc₂, rfl⟩, rfl⟩ := hb
  rcases eq_or_lt_of_le (add_nonneg hs ht) with h0 | hpos
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    subst hs0; subst ht0
    simpa using zero_mem_cone (C := C) hx
  · refine ⟨s + t, hpos.le, (s / (s + t)) • c₁ + (t / (s + t)) • c₂ - x,
      ⟨_, hC hc₁ hc₂ (div_nonneg hs hpos.le) (div_nonneg ht hpos.le) ?_, rfl⟩, ?_⟩
    · rw [← add_div, div_self hpos.ne']
    · rw [smul_sub, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hpos.ne',
        mul_div_cancel₀ _ hpos.ne', smul_sub, smul_sub, add_smul]
      abel

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

lemma closure_cone_add {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ C) {a b : E}
    (ha : a ∈ closure (cone (shift C x))) (hb : b ∈ closure (cone (shift C x))) :
    a + b ∈ closure (cone (shift C x)) :=
  map_mem_closure₂ continuous_add ha hb (fun _ h₁ _ h₂ => cone_add hC hx h₁ h₂)

lemma closure_cone_smul {A : Set E} {a : E} (ha : a ∈ closure (cone A)) {t : ℝ} (ht : 0 ≤ t) :
    t • a ∈ closure (cone A) :=
  map_mem_closure (continuous_const_smul t) ha (fun _ h => cone_smul h ht)

lemma convex_closure_cone {C : Set E} (hC : Convex ℝ C) {x : E} (hx : x ∈ C) :
    Convex ℝ (closure (cone (shift C x))) := by
  intro a ha b hb s t hs ht _
  exact closure_cone_add hC hx (closure_cone_smul ha hs) (closure_cone_smul hb ht)

/-- Easy half of the support-functional characterization (8): at a point of `qri C`,
a continuous linear functional minimized over `C` is constant on `C`. -/
lemma const_of_mem_qri {C : Set E} {x : E} (hx : x ∈ qri C) (f : E →L[ℝ] ℝ)
    (hmin : ∀ c ∈ C, f x ≤ f c) : ∀ c ∈ C, f c = f x := by
  obtain ⟨hxC, V, hV⟩ := hx
  have hcone : cone (shift C x) ⊆ {y | 0 ≤ f y} := by
    rintro _ ⟨t, ht, _, ⟨c, hc, rfl⟩, rfl⟩
    simp only [mem_ofPred_eq, map_smul, map_sub, smul_eq_mul]
    exact mul_nonneg ht (sub_nonneg.mpr (hmin c hc))
  have hcl : closure (cone (shift C x)) ⊆ {y | 0 ≤ f y} :=
    closure_minimal hcone (isClosed_le continuous_const f.continuous)
  intro c hc
  have h1 : c - x ∈ (V : Set E) := hV ▸ subset_closure (sub_mem_cone hc)
  have h2 : -(c - x) ∈ (V : Set E) := V.neg_mem h1
  have e1 := hcl (hV ▸ h1 : c - x ∈ closure (cone (shift C x)))
  have e2 := hcl (hV ▸ h2 : -(c - x) ∈ closure (cone (shift C x)))
  simp only [mem_ofPred_eq, map_neg, map_sub] at e1 e2
  linarith


/-- Key step of Zălinescu, Proposition 1 (6). -/
lemma cone_add_cone {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) {x y : E} (hx : x ∈ C)
    (hy : y ∈ D) {a b : E} (ha : a ∈ cone (shift C x)) (hb : b ∈ cone (shift D y)) :
    a + b ∈ cone (shift (C + D) (x + y)) := by
  obtain ⟨s, hs, _, ⟨c, hc, rfl⟩, rfl⟩ := ha
  obtain ⟨t, ht, _, ⟨d, hd, rfl⟩, rfl⟩ := hb
  rcases eq_or_lt_of_le (add_nonneg hs ht) with h0 | hpos
  · have hs0 : s = 0 := by linarith
    have ht0 : t = 0 := by linarith
    subst hs0; subst ht0
    simpa using zero_mem_cone (C := C + D) (add_mem_add hx hy)
  · have hc' : (s / (s + t)) • c + (t / (s + t)) • x ∈ C :=
      hC hc hx (div_nonneg hs hpos.le) (div_nonneg ht hpos.le) (by rw [← add_div, div_self hpos.ne'])
    have hd' : (t / (s + t)) • d + (s / (s + t)) • y ∈ D :=
      hD hd hy (div_nonneg ht hpos.le) (div_nonneg hs hpos.le) (by rw [← add_div, add_comm, div_self hpos.ne'])
    refine ⟨s + t, hpos.le, _, ⟨_, add_mem_add hc' hd', rfl⟩, ?_⟩
    simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ hpos.ne', add_smul]
    abel

/-- Zălinescu, Proposition 1 (6), inclusion part (Borwein–Goebel, Lemma 3.6 (b)):
`qri C + qri D ⊆ qri (C + D)` for convex `C, D`. -/
theorem qri_add_subset {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D) :
    qri C + qri D ⊆ qri (C + D) := by
  rintro _ ⟨x, ⟨hxC, V₁, hV₁⟩, y, ⟨hyD, V₂, hV₂⟩, rfl⟩
  refine ⟨add_mem_add hxC hyD, (V₁ ⊔ V₂).topologicalClosure, ?_⟩
  rw [Submodule.topologicalClosure_coe]
  apply Subset.antisymm
  · apply closure_mono
    rintro _ ⟨t, ht, _, ⟨_, ⟨c, hc, d, hd, rfl⟩, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_sup]
    refine ⟨t • (c - x), ?_, t • (d - y), ?_, ?_⟩
    · rw [← SetLike.mem_coe, ← hV₁]; exact subset_closure ⟨t, ht, _, ⟨c, hc, rfl⟩, rfl⟩
    · rw [← SetLike.mem_coe, ← hV₂]; exact subset_closure ⟨t, ht, _, ⟨d, hd, rfl⟩, rfl⟩
    · simp only; rw [← smul_add]; congr 1; abel
  · refine closure_minimal ?_ isClosed_closure
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    rw [← SetLike.mem_coe, ← hV₁] at ha
    rw [← SetLike.mem_coe, ← hV₂] at hb
    exact map_mem_closure₂ continuous_add ha hb
      (fun a' ha' b' hb' => cone_add_cone hC hD hxC hyD ha' hb')

variable [LocallyConvexSpace ℝ E]

/-- Hard half of (8): if `x ∈ C \ qri C` there is a continuous linear functional attaining its
infimum over `C` at `x` that is not constant on `C`. -/
lemma exists_support_of_not_mem_qri {C : Set E} (hC : Convex ℝ C) {x : E} (hxC : x ∈ C)
    (hx : x ∉ qri C) : ∃ g : E →L[ℝ] ℝ, (∀ c ∈ C, g x ≤ g c) ∧ ∃ c ∈ C, g x < g c := by
  set K := closure (cone (shift C x)) with hKdef
  have h0K : (0 : E) ∈ K := subset_closure (zero_mem_cone hxC)
  have hk : ∃ k ∈ K, -k ∉ K := by
    by_contra hne
    push Not at hne
    apply hx
    have hsmul : ∀ (r : ℝ) (a : E), a ∈ K → r • a ∈ K := by
      intro r a ha
      rcases le_total 0 r with hr | hr
      · exact closure_cone_smul ha hr
      · have : r • a = (-r) • (-a) := by rw [smul_neg, neg_smul, neg_neg]
        rw [this]
        exact closure_cone_smul (hne a ha) (neg_nonneg.mpr hr)
    let V : Submodule ℝ E :=
      { carrier := K
        add_mem' := fun ha hb => closure_cone_add hC hxC ha hb
        zero_mem' := h0K
        smul_mem' := fun r a ha => hsmul r a ha }
    exact ⟨hxC, V, rfl⟩
  obtain ⟨k, hkK, hnk⟩ := hk
  obtain ⟨f, u, hfK, hfu⟩ :=
    geometric_hahn_banach_closed_point (convex_closure_cone hC hxC) isClosed_closure hnk
  have hu : 0 < u := by simpa using hfK 0 h0K
  have hfle : ∀ a ∈ K, f a ≤ 0 := by
    intro a ha
    by_contra hpos
    push Not at hpos
    have hmem := closure_cone_smul ha (le_of_lt (add_pos (div_pos hu hpos) one_pos))
    have := hfK _ hmem
    rw [map_smul, smul_eq_mul, add_mul, div_mul_cancel₀ _ hpos.ne', one_mul] at this
    linarith
  refine ⟨-f, ?_, ?_⟩
  · intro c hc
    have := hfle _ (subset_closure (sub_mem_cone (x := x) hc))
    simp only [map_sub] at this
    show -f x ≤ -f c
    linarith
  · by_contra hall
    push Not at hall
    have hcone : cone (shift C x) ⊆ {y | 0 ≤ f y} := by
      rintro _ ⟨t, ht, _, ⟨c, hc, rfl⟩, rfl⟩
      have := hall c hc
      change -f c ≤ -f x at this
      simp only [mem_ofPred_eq, map_smul, map_sub, smul_eq_mul]
      exact mul_nonneg ht (by linarith)
    have := closure_minimal hcone (isClosed_le continuous_const f.continuous) hkK
    simp only [mem_ofPred_eq] at this
    have h2 : u < -f k := by simpa using hfu
    linarith

/-- Zălinescu, Proposition 3 (i). -/
theorem qri_inter_subset_left {C D : Set E} (hD : Convex ℝ D)
    (h : (C ∩ qri D).Nonempty) : qri (C ∩ D) ⊆ C ∩ qri D := by
  obtain ⟨x₀, hx₀C, hx₀D⟩ := h
  intro x hx
  have hxCD : x ∈ C ∩ D := hx.1
  refine ⟨hxCD.1, ?_⟩
  by_contra hxD
  obtain ⟨g, hmin, d, hd, hlt⟩ := exists_support_of_not_mem_qri hD hxCD.2 hxD
  have hconst := const_of_mem_qri hx g (fun y hy => hmin y hy.2)
  have hx₀ : g x₀ = g x := hconst x₀ ⟨hx₀C, qri_subset D hx₀D⟩
  have hconstD := const_of_mem_qri hx₀D g (fun y hy => hx₀ ▸ hmin y hy)
  have := hconstD d hd
  linarith

/-- Zălinescu, Proposition 3 (ii): answers Borwein–Goebel's second question negatively —
`qri (C ∩ D) ⊆ qri C ∩ qri D` cannot fail when `qri C ∩ qri D ≠ ∅`. -/
theorem qri_inter_subset {C D : Set E} (hC : Convex ℝ C) (hD : Convex ℝ D)
    (h : (qri C ∩ qri D).Nonempty) : qri (C ∩ D) ⊆ qri C ∩ qri D := by
  obtain ⟨x₀, h₁, h₂⟩ := h
  have hA := qri_inter_subset_left hD ⟨x₀, qri_subset C h₁, h₂⟩
  have hB := qri_inter_subset_left hC ⟨x₀, qri_subset D h₂, h₁⟩
  intro x hx
  refine ⟨?_, (hA hx).2⟩
  have : x ∈ qri (D ∩ C) := by rwa [inter_comm]
  exact (hB this).2


/-! ## Zălinescu, Example 2, in `ℓ²` -/

section Example2

open Filter Topology

/-- The real Hilbert space `ℓ² = ℓ²(ℕ)`. -/
abbrev L2 := lp (fun _ : ℕ => ℝ) 2

lemma continuous_coord (n : ℕ) : Continuous fun f : L2 => f n :=
  (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 2 n).continuous

/-- The closed cone of coordinatewise nonnegative vectors. -/
def posCone : Set L2 := {f | ∀ n, 0 ≤ f n}

lemma isClosed_posCone : IsClosed posCone := by
  have : posCone = ⋂ n, {f : L2 | 0 ≤ f n} := by ext f; simp [posCone]
  rw [this]
  exact isClosed_iInter fun n => isClosed_le continuous_const (continuous_coord n)

lemma coe_sum_single (z : L2) (s : Finset ℕ) (n : ℕ) :
    (∑ i ∈ s, lp.single 2 i (z i) : L2) n = if n ∈ s then z n else 0 := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  simp only [lp.single_apply]
  exact Finset.sum_pi_single n (fun i => z i) s

/-- Density lemma: a closed convex cone in `ℓ²` containing every nonnegative summable vector and
`-v` for some strictly positive `v` is the whole space. -/
lemma eq_univ_of_cone (K : Set L2) (hK : IsClosed K)
    (hadd : ∀ a ∈ K, ∀ b ∈ K, a + b ∈ K) (hsmul : ∀ a ∈ K, ∀ t : ℝ, 0 ≤ t → t • a ∈ K)
    (hpos : ∀ f : L2, (∀ n, 0 ≤ f n) → Summable (fun n => f n) → f ∈ K)
    (v : L2) (hv : ∀ n, 0 < v n) (hnv : -v ∈ K) : K = univ := by
  -- every nonnegative vector lies in `K`
  have hpos' : ∀ f : L2, (∀ n, 0 ≤ f n) → f ∈ K := by
    intro f hf
    refine hK.mem_of_tendsto (lp.hasSum_single (by norm_num) f) (Eventually.of_forall ?_)
    intro s
    apply hpos
    · intro n; rw [coe_sum_single]; split_ifs <;> simp [hf n]
    · refine summable_of_ne_finset_zero (s := s) (fun n hn => ?_)
      rw [coe_sum_single]; simp [hn]
  refine eq_univ_of_forall fun z => ?_
  refine hK.mem_of_tendsto (lp.hasSum_single (by norm_num) z) (Eventually.of_forall ?_)
  intro s
  set w : L2 := ∑ i ∈ s, lp.single 2 i (z i)
  set lam : ℝ := ∑ i ∈ s, |z i| / v i
  have hlam : 0 ≤ lam := Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (hv i).le
  have hwv : w + lam • v ∈ K := by
    apply hpos'
    intro n
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, w]
    rw [coe_sum_single]
    split_ifs with hn
    · have h1 : |z n| / v n ≤ lam :=
        Finset.single_le_sum (f := fun i => |z i| / v i)
          (fun i _ => div_nonneg (abs_nonneg _) (hv i).le) hn
      have h2 : |z n| ≤ lam * v n := by rwa [div_le_iff₀ (hv n)] at h1
      have h3 := neg_abs_le (z n)
      linarith
    · simpa using mul_nonneg hlam (hv n).le
  have := hadd _ hwv _ (hsmul _ hnv lam hlam)
  rwa [smul_neg, add_neg_cancel_right] at this

/-- `x = (1/n)_{n ≥ 1}` (indexed from `0` as `1/(n+1)`). -/
noncomputable def xH : L2 :=
  ⟨fun n => 1 / ((n : ℝ) + 1), by
    apply memℓp_gen
    have h : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2 := by
      have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
      exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; ring_nf
    refine h.congr fun n => ?_
    have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), ENNReal.toReal_ofNat, Real.rpow_two,
      div_pow, one_pow]⟩

lemma xH_apply (n : ℕ) : xH n = 1 / ((n : ℝ) + 1) := rfl

lemma xH_pos (n : ℕ) : 0 < xH n := by rw [xH_apply]; positivity

lemma not_summable_xH (c : ℝ) (hc : c ≠ 0) : ¬ Summable fun n => c * xH n := by
  intro h
  apply Real.not_summable_one_div_natCast
  have h1 : Summable fun n : ℕ => 1 / ((n : ℝ) + 1) := by
    simpa [xH_apply, mul_comm] using (h.mul_left c⁻¹).congr fun n => by
      simp only [xH_apply]; field_simp
  exact (summable_nat_add_iff 1).mp (by simpa using h1)

/-- `C = [0,1] x`. -/
noncomputable def CH : Set L2 := segment ℝ 0 xH

/-- `D = ℓ₁⁺`, the nonnegative summable sequences, viewed inside `ℓ²`. -/
def DH : Set L2 := {d | (∀ n, 0 ≤ d n) ∧ Summable fun n => d n}

lemma mem_CH {y : L2} : y ∈ CH ↔ ∃ t ∈ Icc (0 : ℝ) 1, t • xH = y := by
  simp [CH, segment_eq_image]

lemma convex_CH : Convex ℝ CH := convex_segment _ _

lemma convex_DH : Convex ℝ DH := by
  intro a ha b hb s t hs ht _
  refine ⟨fun n => ?_, ?_⟩
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hs (ha.1 n)) (mul_nonneg ht (hb.1 n))
  · simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (ha.2.mul_left s).add (hb.2.mul_left t)

lemma zero_mem_CH : (0 : L2) ∈ CH := left_mem_segment _ _ _
lemma xH_mem_CH : xH ∈ CH := right_mem_segment _ _ _
lemma zero_mem_DH : (0 : L2) ∈ DH := ⟨fun _ => le_rfl, by simp⟩

lemma DH_subset_posCone : DH ⊆ posCone := fun _ h => h.1

lemma single_mem_DH : (lp.single 2 0 (1 : ℝ) : L2) ∈ DH := by
  refine ⟨fun n => ?_, summable_of_ne_finset_zero (s := {0}) fun n hn => ?_⟩
  · rw [lp.single_apply]; by_cases h : n = 0 <;> simp [h]
  · rw [lp.single_apply]; simp [Finset.mem_singleton.not.mp hn]

/-- `0 ∉ qri D`. -/
lemma zero_not_mem_qri_DH : (0 : L2) ∉ qri DH := by
  rintro ⟨-, V, hV⟩
  have hcone : cone (shift DH 0) ⊆ posCone := by
    rintro _ ⟨t, ht, _, ⟨d, hd, rfl⟩, rfl⟩ n
    simp only [sub_zero, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_nonneg ht (hd.1 n)
  have hcl : (V : Set L2) ⊆ posCone := hV ▸ closure_minimal hcone isClosed_posCone
  have h1 : (lp.single 2 0 (1 : ℝ) : L2) ∈ V := by
    rw [← SetLike.mem_coe, ← hV]
    exact subset_closure (by simpa using sub_mem_cone (x := (0 : L2)) single_mem_DH)
  have := hcl (V.neg_mem h1) 0
  simp [lp.single_apply] at this
  linarith

/-- `x ∉ C + qri D` (hence `x ∉ C + qi D` and `x ∉ qri C + qri D`). -/
lemma xH_not_mem_CH_add_qri_DH : xH ∉ CH + qri DH := by
  rintro ⟨c, hc, d, hd, hcd⟩
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_CH.mp hc
  have hdx : ∀ n, d n = (1 - t) * xH n := by
    intro n
    have := congrArg (fun f : L2 => f n) hcd
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  have hsum := (qri_subset DH hd).2
  by_cases h1 : 1 - t = 0
  · have hd0 : d = 0 := by
      ext n; rw [hdx n, h1, zero_mul]; rfl
    exact zero_not_mem_qri_DH (hd0 ▸ hd)
  · exact not_summable_xH (1 - t) h1 (hsum.congr hdx)

lemma qi_subset_qri (C : Set L2) : qi C ⊆ qri C :=
  fun _ h => ⟨h.1, ⊤, by rw [h.2]; rfl⟩

/-- `x ∈ qi (C + D)`. -/
lemma xH_mem_qi : xH ∈ qi (CH + DH) := by
  have hxCD : xH ∈ CH + DH := by simpa using add_mem_add xH_mem_CH zero_mem_DH
  have hconv : Convex ℝ (CH + DH) := convex_CH.add convex_DH
  refine ⟨hxCD, eq_univ_of_cone _ isClosed_closure
    (fun a ha b hb => closure_cone_add hconv hxCD ha hb)
    (fun a ha t ht => closure_cone_smul ha ht) ?_ xH xH_pos ?_⟩
  · intro f hf hfs
    have hmem : xH + f ∈ CH + DH := add_mem_add xH_mem_CH ⟨hf, hfs⟩
    simpa using subset_closure (sub_mem_cone (x := xH) hmem)
  · have hmem : (0 : L2) ∈ CH + DH := by simpa using add_mem_add zero_mem_CH zero_mem_DH
    simpa using subset_closure (sub_mem_cone (x := xH) hmem)

/-- A strictly positive point of `ℓ₁⁺`: `y = (2^{-n})`. -/
noncomputable def yH : L2 :=
  ⟨fun n => (1 / 2 : ℝ) ^ n, by
    apply memℓp_gen
    refine (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).congr
      fun n => ?_
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), ENNReal.toReal_ofNat, Real.rpow_two,
      ← pow_mul, mul_comm, pow_mul]
    norm_num⟩

lemma yH_apply (n : ℕ) : yH n = (1 / 2 : ℝ) ^ n := rfl

lemma yH_mem_qi_DH : yH ∈ qi DH := by
  have hyD : yH ∈ DH := ⟨fun n => by rw [yH_apply]; positivity,
    summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩
  refine ⟨hyD, eq_univ_of_cone _ isClosed_closure
    (fun a ha b hb => closure_cone_add convex_DH hyD ha hb)
    (fun a ha t ht => closure_cone_smul ha ht) ?_ yH (fun n => by rw [yH_apply]; positivity) ?_⟩
  · intro f hf hfs
    have hmem : yH + f ∈ DH := by
      refine ⟨fun n => ?_, ?_⟩
      · simp only [lp.coeFn_add, Pi.add_apply]; exact add_nonneg (hyD.1 n) (hf n)
      · simp only [lp.coeFn_add, Pi.add_apply]; exact hyD.2.add hfs
    simpa using subset_closure (sub_mem_cone (x := yH) hmem)
  · simpa using subset_closure (sub_mem_cone (x := yH) zero_mem_DH)

/-- **Borwein–Goebel, first question** (answered affirmatively by Zălinescu, Example 2):
there are convex sets `C, D` in a Hilbert space with `qri C + qri D` a *proper* subset of
`qri (C + D)`. -/
theorem borwein_goebel_question_one :
    ∃ C D : Set L2, Convex ℝ C ∧ Convex ℝ D ∧ qri C + qri D ⊂ qri (C + D) :=
  ⟨CH, DH, convex_CH, convex_DH, ssubset_iff_subset_ne.mpr ⟨qri_add_subset convex_CH convex_DH,
    fun h => xH_not_mem_CH_add_qri_DH
      (add_subset_add_right (qri_subset CH) (h ▸ qi_subset_qri _ xH_mem_qi))⟩⟩

/-- **Grad–Pop conjecture is false** (Zălinescu, Example 2): it is not true that
`A + qi B = qi (A + B)` for all convex `A, B` with `qi B ≠ ∅`. -/
theorem grad_pop_conjecture_false :
    ¬ ∀ A B : Set L2, Convex ℝ A → Convex ℝ B → (qi B).Nonempty → A + qi B = qi (A + B) := by
  intro h
  have := h CH DH convex_CH convex_DH ⟨yH, yH_mem_qi_DH⟩
  apply xH_not_mem_CH_add_qri_DH
  exact add_subset_add_left (qi_subset_qri DH) (this ▸ xH_mem_qi)

/-- The concrete content of Example 2: `x ∈ qi (C + D)` but `x ∉ C + qi D ⊇ qri C + qri D`. -/
theorem zalinescu_example_two :
    xH ∈ qi (CH + DH) ∧ xH ∉ CH + qi DH ∧ xH ∉ qri CH + qri DH ∧ (qi DH).Nonempty :=
  ⟨xH_mem_qi, fun h => xH_not_mem_CH_add_qri_DH (add_subset_add_left (qi_subset_qri DH) h),
    fun h => xH_not_mem_CH_add_qri_DH (add_subset_add_right (qri_subset CH) h),
    ⟨yH, yH_mem_qi_DH⟩⟩

end Example2

end QuasiRelativeInterior
