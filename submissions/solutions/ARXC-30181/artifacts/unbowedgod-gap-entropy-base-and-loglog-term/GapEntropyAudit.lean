import Mathlib

/-!
# Spec audit of the gap-entropy open problem (arXiv:1605.08481)

1. **Remark 3.4 is false.**  Chen and Li partition the arms by powers of 2 and say that replacing 2 by any
   other constant "only changes `Ent(I)` by a constant factor".  On the three-arm instance with gaps
   `1/2, 9/10` the gap entropy is `0` in base 2 and positive in base 3/2; on the instance with gaps
   `1/2, 3/10` it is positive in base 2 and `0` in base 4 (`remark_3_4_false`).  What is true is an
   additive bound: if every cell of one partition meets at most `m` cells of the other, the two entropies
   differ by at most `log m` (`ent_le_add_log`, `abs_ent_sub_le`).

2. **Conjecture 3.2 as printed cannot hold.**  It asks for sample complexity
   `O(L(I,δ) + Δ⁻² ln ln Δ⁻¹)`, `Δ` the gap between the two best arms, for **any** instance. The gaps
   range over `(0, 1]`. The additive term is negative for `1/e < Δ < 1`, tends to `-∞` as `Δ → 1⁻`,
   and is undefined at `Δ = 1`. Hence the literal statement is false for a reason that has nothing to do
   with bandits (`literal_false`): on two-arm instances `L` stays bounded for `Δ` near 1.
   `g` is the standard positive repair; it agrees with the source for `Δ ≤ e^(-e)`.

3. `allocation_ge` / `allocation_eq` prove the source's remark (Section 4) that explains the entropy
   term: minimising `Σ H_r ln δ_r⁻¹` subject to `Σ δ_r ≤ δ` gives exactly `H (ln δ⁻¹ + Ent)`.

These facts are not a resolution of the conjectures; those are claimed in arXiv:2609.10529 and
arXiv:2609.13703 (the latter with its own Lean development; both point out defect 2).
-/

open Filter Topology Finset

namespace GapEntropyAudit

/-- The additive term of Conjecture 3.2, as printed. -/
noncomputable def term (Δ : ℝ) : ℝ := Δ⁻¹ ^ 2 * Real.log (Real.log Δ⁻¹)

theorem term_neg {Δ : ℝ} (h1 : Real.exp (-1) < Δ) (h2 : Δ < 1) : term Δ < 0 := by
  have h0 : 0 < Δ := (Real.exp_pos _).trans h1
  have hl : Real.log Δ⁻¹ < 1 := by
    rw [Real.log_inv]
    have := (Real.lt_log_iff_exp_lt h0).2 h1
    linarith
  have hp : 0 < Real.log Δ⁻¹ := by
    rw [Real.log_inv]
    have := Real.log_neg h0 h2
    linarith
  exact mul_neg_of_pos_of_neg (by positivity) (Real.log_neg hp hl)

theorem term_tendsto : Tendsto term (𝓝[<] 1) atBot := by
  have hinv : Tendsto (fun Δ : ℝ => Δ⁻¹) (𝓝[<] 1) (𝓝 1) := by
    have : ContinuousAt (fun Δ : ℝ => Δ⁻¹) 1 := continuousAt_inv₀ one_ne_zero
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun Δ : ℝ => Real.log Δ⁻¹) (𝓝[<] 1) (𝓝 0) := by
    have := (Real.continuousAt_log (one_ne_zero)).tendsto.comp hinv
    simpa [Function.comp_def] using this
  have hpos : ∀ᶠ Δ : ℝ in 𝓝[<] 1, Real.log Δ⁻¹ ∈ Set.Ioi (0 : ℝ) := by
    have h0 : ∀ᶠ Δ : ℝ in 𝓝[<] 1, Δ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    filter_upwards [h0] with Δ hΔ
    rw [Set.mem_Ioi, Real.log_inv]
    have := Real.log_neg hΔ.1 hΔ.2
    linarith
  have hll : Tendsto (fun Δ : ℝ => Real.log (Real.log Δ⁻¹)) (𝓝[<] 1) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hlog, hpos⟩)
  have hsq : Tendsto (fun Δ : ℝ => Δ⁻¹ ^ 2) (𝓝[<] 1) (𝓝 1) := by
    simpa using hinv.pow 2
  exact hsq.pos_mul_atBot one_pos hll

/-- **The literal bound is impossible.** `L Δ` stands for the instance-wise lower bound and `T Δ` for
the expected number of samples on the two-arm instance with gap `Δ` (fixed `δ`). If `L` is bounded for
gaps in `(1/2, 1)` (as it is, by any of the upper bounds quoted in the source) and `T ≥ 0`, then no
constants make `T ≤ C₁ L + C₂ Δ⁻² ln ln Δ⁻¹` true, even only for `1/2 < Δ < 1`. -/
theorem literal_false (L T : ℝ → ℝ) (M : ℝ) (hL : ∀ Δ, 1 / 2 < Δ → Δ < 1 → L Δ ≤ M)
    (hT : ∀ Δ, 0 ≤ T Δ) :
    ¬ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      ∀ Δ, 1 / 2 < Δ → Δ < 1 → T Δ ≤ C₁ * L Δ + C₂ * term Δ := by
  rintro ⟨C₁, C₂, h1, h2, h⟩
  have hev : ∀ᶠ Δ : ℝ in 𝓝[<] 1, term Δ < -(C₁ * M) / C₂ := term_tendsto.eventually_lt_atBot _
  have hIoo : ∀ᶠ Δ : ℝ in 𝓝[<] 1, Δ ∈ Set.Ioo (1 / 2 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨Δ, hΔ, hI⟩ := (hev.and hIoo).exists
  have h3 := h Δ hI.1 hI.2
  have h4 : C₂ * term Δ < -(C₁ * M) := by
    rw [lt_div_iff₀ h2] at hΔ
    linarith
  have h5 : C₁ * L Δ ≤ C₁ * M := mul_le_mul_of_nonneg_left (hL Δ hI.1 hI.2) h1.le
  linarith [hT Δ]

/-- Positive repair of the iterated logarithm. -/
noncomputable def g (Δ : ℝ) : ℝ := max 1 (Real.log (Real.log Δ⁻¹))

theorem one_le_g (Δ : ℝ) : 1 ≤ g Δ := le_max_left _ _

/-- The repaired additive term dominates the printed one and is positive for every gap. -/
theorem term_le_repaired {Δ : ℝ} (h : 0 < Δ) : term Δ ≤ Δ⁻¹ ^ 2 * g Δ ∧ 0 < Δ⁻¹ ^ 2 * g Δ :=
  ⟨mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity),
    mul_pos (by positivity) (lt_of_lt_of_le one_pos (one_le_g Δ))⟩

/-- For gaps up to `e^(-e)` the repaired term is exactly the printed one. -/
theorem repaired_eq {Δ : ℝ} (h0 : 0 < Δ) (h : Δ ≤ Real.exp (-Real.exp 1)) :
    Δ⁻¹ ^ 2 * g Δ = term Δ := by
  have h1 : Real.exp 1 ≤ Real.log Δ⁻¹ := by
    rw [Real.log_inv]
    have := (Real.log_le_iff_le_exp h0).2 h
    linarith
  have h2 : 1 ≤ Real.log (Real.log Δ⁻¹) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le h1)).2 h1
  rw [g, max_eq_right h2, term]

section Allocation

variable {ι : Type*} [Fintype ι]

/-- Gap entropy of the group complexities `H_r`. -/
noncomputable def ent (H : ι → ℝ) : ℝ := ∑ r, H r / (∑ s, H s) * Real.log ((∑ s, H s) / H r)

/-- Every assignment of failure probabilities costs at least `H (ln δ⁻¹ + Ent)`. -/
theorem allocation_ge [Nonempty ι] (H δr : ι → ℝ) (δ : ℝ) (hH : ∀ r, 0 < H r)
    (hδr : ∀ r, 0 < δr r) (hδ : 0 < δ) (hsum : ∑ r, δr r ≤ δ) :
    (∑ r, H r) * (Real.log δ⁻¹ + ent H) ≤ ∑ r, H r * Real.log (δr r)⁻¹ := by
  set Z := ∑ r, H r with hZ
  have hZ0 : 0 < Z := sum_pos (fun r _ => hH r) univ_nonempty
  have hent : Z * ent H = ∑ r, H r * Real.log (Z / H r) := by
    rw [ent, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hZ0.ne']
  have key : ∀ r, H r * (Real.log δ⁻¹ + Real.log (Z / H r)) - (δr r * Z / δ - H r)
      ≤ H r * Real.log (δr r)⁻¹ := by
    intro r
    have hx : 0 < δr r * Z / (δ * H r) := by
      have := hH r
      have := hδr r
      positivity
    have h1 := Real.log_le_sub_one_of_pos hx
    have h2 : Real.log (δr r * Z / (δ * H r))
        = Real.log (δr r) + Real.log Z - (Real.log δ + Real.log (H r)) := by
      rw [Real.log_div (mul_pos (hδr r) hZ0).ne' (mul_pos hδ (hH r)).ne',
        Real.log_mul (hδr r).ne' hZ0.ne', Real.log_mul hδ.ne' (hH r).ne']
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (hH r).le
    have h4 : H r * (δr r * Z / (δ * H r) - 1) = δr r * Z / δ - H r := by
      have := (hH r).ne'
      field_simp
    rw [h4] at h3
    rw [Real.log_inv, Real.log_inv, Real.log_div hZ0.ne' (hH r).ne']
    linarith
  have h5 := sum_le_sum fun r (_ : r ∈ (univ : Finset ι)) => key r
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_div, ← sum_mul] at h5
  have h6 : (∑ r, δr r) * Z / δ ≤ Z := by
    rw [div_le_iff₀ hδ, mul_comm Z]
    exact mul_le_mul_of_nonneg_right hsum hZ0.le
  have h7 : ∑ r, H r * (Real.log δ⁻¹ + Real.log (Z / H r)) = Z * (Real.log δ⁻¹ + ent H) := by
    rw [mul_add, hent, hZ, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => mul_add _ _ _
  rw [h7, ← hZ] at h5
  linarith

/-- The assignment `δ_r = δ H_r / H` attains the bound. -/
theorem allocation_eq [Nonempty ι] (H : ι → ℝ) (δ : ℝ) (hH : ∀ r, 0 < H r) (hδ : 0 < δ) :
    ∑ r, H r * Real.log (δ * H r / ∑ s, H s)⁻¹ = (∑ r, H r) * (Real.log δ⁻¹ + ent H) := by
  set Z := ∑ r, H r with hZ
  have hZ0 : 0 < Z := sum_pos (fun r _ => hH r) univ_nonempty
  have hent : Z * ent H = ∑ r, H r * Real.log (Z / H r) := by
    rw [ent, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hZ0.ne']
  rw [mul_add, hent, hZ, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← hZ, Real.log_inv, Real.log_inv, Real.log_div (mul_pos hδ (hH r)).ne' hZ0.ne',
    Real.log_mul hδ.ne' (hH r).ne', Real.log_div hZ0.ne' (hH r).ne']
  ring

end Allocation

section Bases

/-- The group index of a gap `Δ` in base `b`: the `k` with `b⁻ᵏ ≤ Δ < b⁻ᵏ⁺¹` (see `grp_eq`). -/
noncomputable def grp (b Δ : ℝ) : ℤ := ⌈Real.logb b Δ⁻¹⌉

theorem grp_eq {b Δ : ℝ} (hb : 1 < b) (hΔ : 0 < Δ) {k : ℤ} (h1 : b ^ (-k) ≤ Δ)
    (h2 : Δ < b ^ (-k + 1)) : grp b Δ = k := by
  have hb0 : 0 < b := one_pos.trans hb
  have hl : 0 < Real.log b := Real.log_pos hb
  have e1 : -(k : ℝ) * Real.log b ≤ Real.log Δ := by
    have := Real.log_le_log (zpow_pos hb0 _) h1
    rw [Real.log_zpow] at this
    push_cast at this
    exact this
  have e2 : Real.log Δ < (-(k : ℝ) + 1) * Real.log b := by
    have := Real.log_lt_log hΔ h2
    rw [Real.log_zpow] at this
    push_cast at this
    exact this
  rw [grp, Int.ceil_eq_iff, Real.logb, Real.log_inv, lt_div_iff₀ hl, div_le_iff₀ hl]
  constructor <;> linarith

variable {ι κ ν : Type*} [Fintype ι] [DecidableEq κ] [DecidableEq ν]

/-- Total weight of the group with index `k`. -/
def weight (h : ι → ℝ) (R : ι → κ) (k : κ) : ℝ := ∑ i with R i = k, h i

/-- Entropy of the partition given by the index function `R`, in the form of Definition 3.3:
`∑ p_k log p_k⁻¹` over the nonempty groups, `p_k = H_k / ∑ H_j`. -/
noncomputable def entOf (h : ι → ℝ) (R : ι → κ) : ℝ :=
  ∑ k ∈ univ.image R, weight h R k / (∑ i, h i) * Real.log (weight h R k / (∑ i, h i))⁻¹

/-- Gap entropy with groups by powers of `b` (the source takes `b = 2`); `Δ` lists the gaps of the
suboptimal arms. -/
noncomputable def gapEnt (b : ℝ) (Δ : ι → ℝ) : ℝ :=
  entOf (fun i => (Δ i)⁻¹ ^ 2) fun i => grp b (Δ i)

theorem weight_pos {h : ι → ℝ} (hh : ∀ i, 0 < h i) (R : ι → κ) (i : ι) : 0 < weight h R (R i) :=
  sum_pos (fun j _ => hh j) ⟨i, by simp⟩

/-- The entropy as a sum over arms. -/
theorem entOf_eq (h : ι → ℝ) (R : ι → κ) :
    entOf h R = ∑ i, h i / (∑ j, h j) * Real.log (weight h R (R i) / (∑ j, h j))⁻¹ := by
  rw [entOf]
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (s := univ) (t := univ.image R) (g := R)
    (fun i _ => mem_image_of_mem R (mem_univ i))
    fun i => h i / (∑ j, h j) * Real.log (weight h R (R i) / (∑ j, h j))⁻¹)
  refine sum_congr rfl fun k _ => ?_
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (weight h R k / ∑ i, h i)⁻¹ := ⟨_, rfl⟩
  rw [← hL, weight, sum_div, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [(mem_filter.1 hi).2, ← hL]

/-- **The correct form of Remark 3.4.**  If every cell of `S` meets at most `m` cells of `R`, then
`Ent(R) ≤ Ent(S) + log m`. -/
theorem ent_le_add_log [Nonempty ι] {h : ι → ℝ} (hh : ∀ i, 0 < h i) (R : ι → κ) (S : ι → ν) {m : ℕ}
    (hm : ∀ s, (univ.image R |>.filter fun r => ∃ i, R i = r ∧ S i = s).card ≤ m) :
    entOf h R ≤ entOf h S + Real.log m := by
  classical
  set Z := ∑ j, h j with hZ
  have hZ0 : 0 < Z := sum_pos (fun i _ => hh i) univ_nonempty
  have hm0 : 0 < m := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (card_pos.2 ⟨R i, mem_filter.2 ⟨mem_image_of_mem R (mem_univ i), i, rfl, rfl⟩⟩).trans_le
      (hm (S i))
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  let P : ι → κ × ν := fun i => (R i, S i)
  have hJ : ∀ i, 0 < weight h P (P i) := weight_pos hh P
  have hJR : ∀ i, weight h P (P i) ≤ weight h R (R i) := fun i =>
    sum_le_sum_of_subset_of_nonneg
      (fun j hj => by
        simp only [P, mem_filter, mem_univ, true_and, Prod.mk.injEq] at hj ⊢
        exact hj.1)
      fun j _ _ => (hh j).le
  -- the total of `h i * W_S / W_{R,S}` is at most `m Z`
  have htot : ∑ i, h i * (weight h S (S i) / weight h P (P i)) ≤ m * Z := by
    have h1 : ∑ i, h i * (weight h S (S i) / weight h P (P i))
        = ∑ p ∈ univ.image P, weight h S p.2 := by
      refine (sum_fiberwise_of_maps_to (s := univ) (t := univ.image P) (g := P)
        (fun i _ => mem_image_of_mem P (mem_univ i))
        fun i => h i * (weight h S (S i) / weight h P (P i))).symm.trans ?_
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨i, -, rfl⟩ := mem_image.1 hp
      have h2 : ∀ j ∈ univ.filter (fun j => P j = P i),
          h j * (weight h S (S j) / weight h P (P j))
            = h j * (weight h S (S i) / weight h P (P i)) := by
        intro j hj
        have hj' := (mem_filter.1 hj).2
        have hS : S j = S i := congrArg Prod.snd hj'
        rw [hj', hS]
      rw [sum_congr rfl h2, ← sum_mul]
      exact mul_div_cancel₀ _ (hJ i).ne'
    have h3 : ∑ p ∈ univ.image P, weight h S p.2
        = ∑ s ∈ univ.image S, ∑ p ∈ univ.image P with p.2 = s, weight h S p.2 := by
      refine (sum_fiberwise_of_maps_to (fun p hp => ?_) _).symm
      obtain ⟨i, -, rfl⟩ := mem_image.1 hp
      exact mem_image_of_mem S (mem_univ i)
    have h4 : ∀ s ∈ univ.image S, ∑ p ∈ univ.image P with p.2 = s, weight h S p.2
        ≤ m * weight h S s := by
      intro s _
      have h5 : ∑ p ∈ univ.image P with p.2 = s, weight h S p.2
          = ∑ p ∈ univ.image P with p.2 = s, weight h S s :=
        sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2]
      rw [h5, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun j _ => (hh j).le)
      refine Nat.cast_le.2 (le_trans ?_ (hm s))
      refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq hpq => ?_)
      · obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
        obtain ⟨i, -, rfl⟩ := mem_image.1 hp1
        exact mem_filter.2 ⟨mem_image_of_mem R (mem_univ i), i, rfl, hp2⟩
      · exact Prod.ext hpq ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm)
    have h6 : ∑ s ∈ univ.image S, weight h S s = Z :=
      sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem S (mem_univ i)) _
    rw [h1, h3]
    refine (sum_le_sum h4).trans ?_
    rw [← mul_sum, h6]
  rw [entOf_eq, entOf_eq, ← hZ, ← sub_le_iff_le_add', ← sum_sub_distrib]
  have hterm : ∀ i, h i / Z * Real.log (weight h R (R i) / Z)⁻¹
      - h i / Z * Real.log (weight h S (S i) / Z)⁻¹
      ≤ h i / Z * Real.log m
        + (h i * (weight h S (S i) / weight h P (P i)) / (m * Z) - h i / Z) := by
    intro i
    have hR := weight_pos hh R i
    have hS := weight_pos hh S i
    have hq : 0 < h i / Z := div_pos (hh i) hZ0
    have hx : 0 < weight h S (S i) / weight h P (P i) / m := div_pos (div_pos hS (hJ i)) hmR
    have l1 := Real.log_le_sub_one_of_pos hx
    rw [Real.log_div (div_pos hS (hJ i)).ne' hmR.ne', Real.log_div hS.ne' (hJ i).ne'] at l1
    have l2 := Real.log_le_log (hJ i) (hJR i)
    have l3 : Real.log (weight h R (R i) / Z)⁻¹ - Real.log (weight h S (S i) / Z)⁻¹
        ≤ Real.log m + (weight h S (S i) / weight h P (P i) / m - 1) := by
      rw [Real.log_inv, Real.log_inv, Real.log_div hR.ne' hZ0.ne', Real.log_div hS.ne' hZ0.ne']
      linarith
    have l4 := mul_le_mul_of_nonneg_left l3 hq.le
    have l5 : h i / Z * (Real.log m + (weight h S (S i) / weight h P (P i) / m - 1))
        = h i / Z * Real.log m
          + (h i * (weight h S (S i) / weight h P (P i)) / (m * Z) - h i / Z) := by
      field_simp
    rw [← l5, ← mul_sub]
    exact l4
  refine (sum_le_sum fun i _ => hterm i).trans ?_
  rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← sum_div, ← sum_div, ← hZ, div_self hZ0.ne',
    one_mul]
  have : (∑ i, h i * (weight h S (S i) / weight h P (P i))) / (m * Z) ≤ 1 :=
    (div_le_one (mul_pos hmR hZ0)).2 htot
  linarith

/-- Two-sided version. -/
theorem abs_ent_sub_le [Nonempty ι] {h : ι → ℝ} (hh : ∀ i, 0 < h i) (R : ι → κ) (S : ι → ν) {m : ℕ}
    (hm : ∀ s, (univ.image R |>.filter fun r => ∃ i, R i = r ∧ S i = s).card ≤ m)
    (hm' : ∀ r, (univ.image S |>.filter fun s => ∃ i, S i = s ∧ R i = r).card ≤ m) :
    |entOf h R - entOf h S| ≤ Real.log m := by
  rw [abs_le]
  constructor <;> linarith [ent_le_add_log hh R S hm, ent_le_add_log hh S R hm']

/-- One group: entropy zero. -/
theorem entOf_const (h : ι → ℝ) (R : ι → κ) (k : κ) (hR : ∀ i, R i = k) : entOf h R = 0 := by
  have h1 : ∀ i, weight h R (R i) = ∑ j, h j := fun i => by
    rw [weight]
    exact sum_congr (filter_true_of_mem fun j _ => (hR j).trans (hR i).symm) fun _ _ => rfl
  rw [entOf_eq]
  refine sum_eq_zero fun i _ => ?_
  rw [h1]
  rcases eq_or_ne (∑ j, h j) 0 with h0 | h0
  · simp [h0]
  · simp [div_self h0]

/-- Two arms in different groups: positive entropy. -/
theorem entOf_two_pos {h : Fin 2 → ℝ} (hh : ∀ i, 0 < h i) {R : Fin 2 → κ} (hR : R 0 ≠ R 1) :
    0 < entOf h R := by
  have w0 : weight h R (R 0) = h 0 := by
    simp [weight, Finset.sum_filter, Fin.sum_univ_two, hR.symm]
  have w1 : weight h R (R 1) = h 1 := by
    simp [weight, Finset.sum_filter, Fin.sum_univ_two, hR]
  have hp : ∀ x y : ℝ, 0 < x → 0 < y → 0 < x / (x + y) * Real.log (x / (x + y))⁻¹ := by
    intro x y hx hy
    have hxy : 0 < x + y := by linarith
    refine mul_pos (div_pos hx hxy) ?_
    rw [Real.log_inv, neg_pos]
    exact Real.log_neg (div_pos hx hxy) ((div_lt_one hxy).2 (by linarith))
  rw [entOf_eq, Fin.sum_univ_two, Fin.sum_univ_two, w0, w1]
  have h1 := hp (h 0) (h 1) (hh 0) (hh 1)
  have h2 := hp (h 1) (h 0) (hh 1) (hh 0)
  rw [add_comm (h 1)] at h2
  exact add_pos h1 h2

/-- **Remark 3.4 is false**, in both directions: changing the base can turn gap entropy zero into a
positive number and vice versa, so no constant factor works. -/
theorem remark_3_4_false :
    (∃ Δ : Fin 2 → ℝ, (∀ i, 0 < Δ i ∧ Δ i ≤ 1) ∧ gapEnt 2 Δ = 0 ∧ 0 < gapEnt (3 / 2) Δ) ∧
    (∃ Δ : Fin 2 → ℝ, (∀ i, 0 < Δ i ∧ Δ i ≤ 1) ∧ 0 < gapEnt 2 Δ ∧ gapEnt 4 Δ = 0) := by
  refine ⟨⟨![1 / 2, 9 / 10], ?_, ?_, ?_⟩, ⟨![1 / 2, 3 / 10], ?_, ?_, ?_⟩⟩
  · intro i; fin_cases i <;> norm_num
  · refine entOf_const _ _ 1 fun i => ?_
    fin_cases i <;> exact grp_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine entOf_two_pos (fun i => ?_) ?_
    · fin_cases i <;> norm_num
    · have e1 : grp (3 / 2) (1 / 2) = 2 :=
        grp_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have e2 : grp (3 / 2) (9 / 10) = 1 :=
        grp_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e1, e2]
      norm_num
  · intro i; fin_cases i <;> norm_num
  · refine entOf_two_pos (fun i => ?_) ?_
    · fin_cases i <;> norm_num
    · have e1 : grp 2 (1 / 2) = 1 :=
        grp_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have e2 : grp 2 (3 / 10) = 2 :=
        grp_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e1, e2]
      norm_num
  · refine entOf_const _ _ 1 fun i => ?_
    fin_cases i <;> exact grp_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- No constant factor relates the gap entropies in bases 2 and 3/2. -/
theorem no_constant_factor :
    ¬ ∃ C : ℝ, ∀ Δ : Fin 2 → ℝ, (∀ i, 0 < Δ i ∧ Δ i ≤ 1) → gapEnt (3 / 2) Δ ≤ C * gapEnt 2 Δ := by
  rintro ⟨C, hC⟩
  obtain ⟨Δ, hΔ, h0, h1⟩ := remark_3_4_false.1
  have := hC Δ hΔ
  rw [h0, mul_zero] at this
  linarith

end Bases

end GapEntropyAudit
