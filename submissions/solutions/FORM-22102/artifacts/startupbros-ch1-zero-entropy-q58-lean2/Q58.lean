/-
FORM-22102. Source: H. El Abdalaoui, J. Kułaga-Przymus, M. Lemańczyk, T. de la Rue, "The Chowla
and the Sarnak conjectures from ergodic theory point of view", arXiv:1410.1673, Question 5.8.
Theorems: `FORM22102.question_5_8`, `FORM22102.ch_of_zero_entropy`, `FORM22102.entropy_ge`,
`FORM22102.blockCount_ge`, `FORM22102.entropy_exists`.
-/

import Mathlib

open Filter Topology

namespace FORM22102

/-- `z ∈ {-1,0,1}^{ℕ*}`: `z n ∈ {-1, 0, 1}` for every `n ≥ 1` (the value `z 0` is never used). -/
def IsTernary (z : ℕ → ℤ) : Prop := ∀ n : ℕ, 1 ≤ n → z n = -1 ∨ z n = 0 ∨ z n = 1

/-- Condition (Ch1): `(1/N) ∑_{n ≤ N} z(n) z(n+a_1) ⋯ z(n+a_r) → 0` for each choice of
`1 ≤ a_1 < ⋯ < a_r`, `r ≥ 0`. -/
def Ch1 (z : ℕ → ℤ) : Prop :=
  ∀ (r : ℕ) (a : Fin r → ℕ), StrictMono a → (∀ s, 1 ≤ a s) →
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ n ∈ Finset.Icc 1 N, ((z n * ∏ s : Fin r, z (n + a s) : ℤ) : ℝ)) atTop (𝓝 0)

/-- Condition (Ch): `(1/N) ∑_{n ≤ N} z^{i_0}(n) z^{i_1}(n+a_1) ⋯ z^{i_r}(n+a_r) → 0` for each
choice of `1 ≤ a_1 < ⋯ < a_r`, `r ≥ 0`, `i_s ∈ {1, 2}` not all equal to `2`. -/
def Ch (z : ℕ → ℤ) : Prop :=
  ∀ (r : ℕ) (a : Fin r → ℕ) (i : Fin (r + 1) → ℕ), StrictMono a → (∀ s, 1 ≤ a s) →
    (∀ s, i s = 1 ∨ i s = 2) → ¬ (∀ s, i s = 2) →
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ n ∈ Finset.Icc 1 N, ((z n ^ i 0 * ∏ s : Fin r, z (n + a s) ^ i s.succ : ℤ) : ℝ))
      atTop (𝓝 0)

/-- The blocks of length `k` that appear in `z`: `B` appears in `z` if `z (t + j) = B j` for all
`j < k`, for some position `t ≥ 1`. -/
def blocks (z : ℕ → ℤ) (k : ℕ) : Set (Fin k → ℤ) :=
  {B | ∃ t : ℕ, 1 ≤ t ∧ ∀ j : Fin k, z (t + j) = B j}

/-- `p_k(z)`: the number of blocks of length `k` that appear in `z`. -/
noncomputable def p (z : ℕ → ℤ) (k : ℕ) : ℕ := (blocks z k).ncard

/-- `h_top(z) = h`, where `h_top(z) := lim_{n → ∞} (1/n) log₂ p_n(z)`, with the logarithm to
base 2. -/
def HasEntropy (z : ℕ → ℤ) (h : ℝ) : Prop :=
  Tendsto (fun n : ℕ => Real.logb 2 (p z n) / n) atTop (𝓝 h)

/-- The upper density of the support of `z`: `limsup_N (1/N) #{n ≤ N : z n ≠ 0}`. -/
noncomputable def upperDensity (z : ℕ → ℤ) : ℝ :=
  limsup (fun N : ℕ => (1 / (N : ℝ)) * (((Finset.Icc 1 N).filter (fun n => z n ≠ 0)).card : ℝ))
    atTop

/-! ## Basic facts about `z`, blocks and the block count -/

lemma mem_blocks_iff {z : ℕ → ℤ} {k : ℕ} {B : Fin k → ℤ} :
    B ∈ blocks z k ↔ ∃ t : ℕ, 1 ≤ t ∧ ∀ j : Fin k, z (t + j) = B j := Iff.rfl

lemma z_abs_le_one {z : ℕ → ℤ} (hz : IsTernary z) {n : ℕ} (hn : 1 ≤ n) : |z n| ≤ 1 := by
  rcases hz n hn with h | h | h <;> rw [h] <;> norm_num

lemma ternary_of_mem_blocks {z : ℕ → ℤ} (hz : IsTernary z) {k : ℕ} {B : Fin k → ℤ}
    (hB : B ∈ blocks z k) (j : Fin k) : B j = -1 ∨ B j = 0 ∨ B j = 1 := by
  obtain ⟨t, ht, hBt⟩ := mem_blocks_iff.mp hB
  rw [← hBt j]
  exact hz _ (by omega)

lemma blocks_finite {z : ℕ → ℤ} (hz : IsTernary z) (k : ℕ) : (blocks z k).Finite := by
  refine (Set.Finite.pi' (t := fun _ : Fin k => ({-1, 0, 1} : Set ℤ))
    (fun _ => Set.toFinite _)).subset ?_
  intro B hB
  simp only [Set.mem_setOf_eq]
  intro j
  rcases ternary_of_mem_blocks hz hB j with h | h | h <;> simp [h]

/-- The block of length `l` of `z` at position `n`. -/
def blockAt (z : ℕ → ℤ) (l n : ℕ) : Fin l → ℤ := fun j => z (n + j)

lemma blockAt_mem (z : ℕ → ℤ) (l : ℕ) {n : ℕ} (hn : 1 ≤ n) : blockAt z l n ∈ blocks z l :=
  mem_blocks_iff.mpr ⟨n, hn, fun _ => rfl⟩

lemma one_le_p {z : ℕ → ℤ} (hz : IsTernary z) (k : ℕ) : 1 ≤ p z k :=
  Nat.succ_le_of_lt ((Set.ncard_pos (blocks_finite hz k)).mpr ⟨_, blockAt_mem z k (le_refl 1)⟩)

lemma p_add_le {z : ℕ → ℤ} (hz : IsTernary z) (m n : ℕ) : p z (m + n) ≤ p z m * p z n := by
  unfold p
  rw [← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn
    (fun B => ((fun j : Fin m => B (Fin.castAdd n j)), (fun j : Fin n => B (Fin.natAdd m j))))
    ?_ ?_ ((blocks_finite hz m).prod (blocks_finite hz n))
  · intro B hB
    obtain ⟨t, ht, hBt⟩ := mem_blocks_iff.mp hB
    refine Set.mk_mem_prod (mem_blocks_iff.mpr ⟨t, ht, fun j => ?_⟩)
      (mem_blocks_iff.mpr ⟨t + m, by omega, fun j => ?_⟩)
    · rw [← hBt (Fin.castAdd n j)]
      rfl
    · rw [← hBt (Fin.natAdd m j)]
      show z (t + m + (j : ℕ)) = z (t + (m + (j : ℕ)))
      rw [add_assoc]
  · intro B _ B' _ h
    simp only [Prod.mk.injEq] at h
    funext j
    induction j using Fin.addCases with
    | left i => exact congrFun h.1 i
    | right i => exact congrFun h.2 i

/-! ## The upper density of the support -/

lemma dens_nonneg (z : ℕ → ℤ) (N : ℕ) :
    0 ≤ (1 / (N : ℝ)) * (((Finset.Icc 1 N).filter (fun n => z n ≠ 0)).card : ℝ) := by
  positivity

lemma dens_le_one (z : ℕ → ℤ) (N : ℕ) :
    (1 / (N : ℝ)) * (((Finset.Icc 1 N).filter (fun n => z n ≠ 0)).card : ℝ) ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · have hc : (((Finset.Icc 1 N).filter (fun n => z n ≠ 0)).card : ℝ) ≤ N := by
      have h := Finset.card_filter_le (Finset.Icc 1 N) (fun n => z n ≠ 0)
      rw [Nat.card_Icc, Nat.add_sub_cancel] at h
      exact_mod_cast h
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [one_div_mul_eq_div, div_le_one hNpos]
    exact hc

lemma upperDensity_nonneg (z : ℕ → ℤ) : 0 ≤ upperDensity z := by
  unfold upperDensity
  exact le_limsup_of_frequently_le (Frequently.of_forall fun N => dens_nonneg z N)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall fun N => dens_le_one z N))

/-! ## Cesàro averages and shifts -/

lemma sum_Icc_shift (g : ℕ → ℝ) (b N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, g (n + b) =
      ∑ n ∈ Finset.Icc 1 (N + b), g n - ∑ n ∈ Finset.Icc 1 b, g n := by
  induction N with
  | zero =>
    rw [Finset.Icc_eq_empty (show ¬ (1 ≤ 0) by norm_num), Finset.sum_empty, zero_add, sub_self]
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ N + 1 by omega), ih,
      show N + 1 + b = N + b + 1 by ring,
      Finset.sum_Icc_succ_top (show 1 ≤ N + b + 1 by omega)]
    ring

lemma cesaro_shift (g : ℕ → ℝ) (b : ℕ)
    (hg : Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, g n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, g (n + b)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => (1 / ((N + b : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 (N + b), g n)
      atTop (𝓝 0) := hg.comp (tendsto_add_atTop_nat b)
  have h2 : Tendsto (fun N : ℕ => 1 + (b : ℝ) / N) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (b : ℝ))
  have h3 : Tendsto (fun N : ℕ => (∑ n ∈ Finset.Icc 1 b, g n) / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h4 := (h2.mul h1).sub h3
  rw [mul_zero, sub_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [sum_Icc_shift g b N]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hN0 : (N : ℝ) ≠ 0 := (show (0 : ℝ) < N by linarith).ne'
  have hNb : ((N + b : ℕ) : ℝ) = (N : ℝ) + b := by push_cast; ring
  have hNb0 : (N : ℝ) + b ≠ 0 := (show (0 : ℝ) < N + b by linarith).ne'
  rw [hNb]
  generalize (∑ n ∈ Finset.Icc 1 (N + b), g n) = A
  generalize (∑ n ∈ Finset.Icc 1 b, g n) = C
  field_simp

/-- (Ch1) for an arbitrary finite set of shifts `1 ≤ x`, `x ∈ B`. -/
lemma ch1_pos {z : ℕ → ℤ} (h1 : Ch1 z) (B : Finset ℕ) (hB : ∀ x ∈ B, 1 ≤ x) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ n ∈ Finset.Icc 1 N, ((z n * ∏ x ∈ B, z (n + x) : ℤ) : ℝ)) atTop (𝓝 0) := by
  have hc := h1 B.card (B.orderEmbOfFin rfl) (B.orderEmbOfFin rfl).strictMono
    (fun s => hB _ (B.orderEmbOfFin_mem rfl s))
  have hprod : ∀ m : ℕ, ∏ s : Fin B.card, z (m + B.orderEmbOfFin rfl s) = ∏ x ∈ B, z (m + x) := by
    intro m
    have himg : (Finset.univ : Finset (Fin B.card)).image (B.orderEmbOfFin rfl) = B :=
      B.image_orderEmbOfFin_univ rfl
    have hpi := Finset.prod_image (f := fun x => z (m + x))
      (s := (Finset.univ : Finset (Fin B.card))) (g := B.orderEmbOfFin rfl)
      (B.orderEmbOfFin rfl).injective.injOn
    rw [himg] at hpi
    exact hpi.symm
  simpa only [hprod] using hc

/-- (Ch1) for an arbitrary nonempty finite set of shifts (the smallest one may be `> 0`). -/
lemma ch1_finset {z : ℕ → ℤ} (h1 : Ch1 z) (A : Finset ℕ) (hA : A.Nonempty) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ∑ n ∈ Finset.Icc 1 N, ((∏ j ∈ A, z (n + j) : ℤ) : ℝ)) atTop (𝓝 0) := by
  obtain ⟨b, hbA, hbmin⟩ : ∃ b ∈ A, ∀ j ∈ A, b ≤ j :=
    ⟨A.min' hA, A.min'_mem hA, fun j hj => A.min'_le j hj⟩
  have hB : ∀ x ∈ (A.erase b).image (fun j => j - b), 1 ≤ x := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    have h1' := hbmin j (Finset.mem_of_mem_erase hj)
    have h2' := Finset.ne_of_mem_erase hj
    omega
  have hmain := cesaro_shift
    (fun m => ((z m * ∏ x ∈ (A.erase b).image (fun j => j - b), z (m + x) : ℤ) : ℝ)) b
    (ch1_pos h1 _ hB)
  refine hmain.congr' (Eventually.of_forall fun N => ?_)
  show (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
      ((z (n + b) * ∏ x ∈ (A.erase b).image (fun j => j - b), z (n + b + x) : ℤ) : ℝ) =
    (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ((∏ j ∈ A, z (n + j) : ℤ) : ℝ)
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  congr 1
  have hsplit : z (n + b) * ∏ j ∈ A.erase b, z (n + j) = ∏ j ∈ A, z (n + j) :=
    Finset.mul_prod_erase A (fun j => z (n + j)) hbA
  rw [← hsplit, Finset.prod_image]
  · congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hbj := hbmin j (Finset.mem_of_mem_erase hj)
    show z (n + b + (j - b)) = z (n + j)
    congr 1
    omega
  · intro x hx y hy hxy
    have hx' := hbmin x (Finset.mem_of_mem_erase hx)
    have hy' := hbmin y (Finset.mem_of_mem_erase hy)
    have hxy' : x - b = y - b := hxy
    omega

/-! ## The weight `Φ_v(n) = ∏_{j < l} (1 + v_j z(n+j))` -/

/-- `Φ_v(n) = ∏_{j < l} (1 + v_j z(n+j))`. -/
noncomputable def phiW (z : ℕ → ℤ) {l : ℕ} (v : Fin l → ℤ) (n : ℕ) : ℝ :=
  ∏ j : Fin l, (1 + (v j : ℝ) * (z (n + j) : ℝ))

/-- By (Ch1), the Cesàro means of `Φ_v` tend to `1`. -/
lemma phiW_avg {z : ℕ → ℤ} (h1 : Ch1 z) {l : ℕ} (v : Fin l → ℤ) :
    Tendsto (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, phiW z v n) atTop (𝓝 1) := by
  classical
  have hexp : ∀ n : ℕ, phiW z v n = ∑ T ∈ (Finset.univ : Finset (Fin l)).powerset,
      (∏ j ∈ T, (v j : ℝ)) * ((∏ j ∈ T.map Fin.valEmbedding, z (n + j) : ℤ) : ℝ) := by
    intro n
    unfold phiW
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_map, Int.cast_prod]
    rfl
  have hT : ∀ T ∈ (Finset.univ : Finset (Fin l)).powerset,
      Tendsto (fun N : ℕ => (∏ j ∈ T, (v j : ℝ)) * ((1 / (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, ((∏ j ∈ T.map Fin.valEmbedding, z (n + j) : ℤ) : ℝ)))
        atTop (𝓝 (if T = ∅ then 1 else 0)) := by
    intro T _
    by_cases hT : T = ∅
    · subst hT
      rw [if_pos rfl]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [Finset.prod_empty, Finset.map_empty, Int.cast_one, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, nsmul_eq_mul, mul_one, one_mul]
      rw [one_div_mul_cancel hN0]
    · rw [if_neg hT]
      have hne : (T.map Fin.valEmbedding).Nonempty :=
        Finset.map_nonempty.mpr (Finset.nonempty_iff_ne_empty.mpr hT)
      have h := (ch1_finset h1 (T.map Fin.valEmbedding) hne).const_mul (∏ j ∈ T, (v j : ℝ))
      rw [mul_zero] at h
      exact h
  have hsum := tendsto_finsetSum _ hT
  have hval : ∑ T ∈ (Finset.univ : Finset (Fin l)).powerset,
      (if T = ∅ then (1 : ℝ) else 0) = 1 := by
    rw [Finset.sum_ite_eq']
    simp
  rw [hval] at hsum
  refine hsum.congr' (Eventually.of_forall fun N => ?_)
  try dsimp only
  simp only [hexp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-! ## Counting -/

/-- The number of nonzero letters of a word. -/
def nzCount {l : ℕ} (v : Fin l → ℤ) : ℕ := ∑ j : Fin l, if v j ≠ 0 then 1 else 0

lemma nzCount_le {l : ℕ} (v : Fin l → ℤ) : nzCount v ≤ l := by
  unfold nzCount
  calc ∑ j : Fin l, (if v j ≠ 0 then 1 else 0) ≤ ∑ _j : Fin l, 1 :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> omega
    _ = l := by simp

lemma phiW_nonneg {z : ℕ → ℤ} (hz : IsTernary z) {l : ℕ} {v : Fin l → ℤ}
    (hv : v ∈ blocks z l) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ phiW z v n := by
  unfold phiW
  refine Finset.prod_nonneg fun j _ => ?_
  rcases ternary_of_mem_blocks hz hv j with h | h | h <;>
    rcases hz (n + j) (by omega) with h' | h' | h' <;> rw [h, h'] <;> norm_num

lemma phiW_blockAt {z : ℕ → ℤ} (hz : IsTernary z) {l n : ℕ} (hn : 1 ≤ n) :
    phiW z (blockAt z l n) n = (2 : ℝ) ^ nzCount (blockAt z l n) := by
  unfold phiW nzCount blockAt
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rcases hz (n + j) (by omega) with h | h | h <;> simp [h] <;> norm_num

lemma nzCount_le_bound {z : ℕ → ℤ} (hz : IsTernary z) {l : ℕ} (t : ℝ) (ht : 0 ≤ t)
    (V : Finset (Fin l → ℤ)) (hV : ∀ v ∈ V, v ∈ blocks z l)
    (hmem : ∀ n, 1 ≤ n → t ≤ (nzCount (blockAt z l n) : ℝ) → blockAt z l n ∈ V)
    {n : ℕ} (hn : 1 ≤ n) :
    (nzCount (blockAt z l n) : ℝ) ≤ t + l * (((2 : ℝ) ^ t)⁻¹ * ∑ v ∈ V, phiW z v n) := by
  have hsum0 : 0 ≤ ∑ v ∈ V, phiW z v n :=
    Finset.sum_nonneg fun v hv => phiW_nonneg hz (hV v hv) hn
  have h2t : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
  have hX0 : 0 ≤ ((2 : ℝ) ^ t)⁻¹ * ∑ v ∈ V, phiW z v n :=
    mul_nonneg (inv_nonneg.mpr h2t.le) hsum0
  by_cases h : t ≤ (nzCount (blockAt z l n) : ℝ)
  · have hin := hmem n hn h
    have h1 : phiW z (blockAt z l n) n ≤ ∑ v ∈ V, phiW z v n :=
      Finset.single_le_sum (fun v hv => phiW_nonneg hz (hV v hv) hn) hin
    rw [phiW_blockAt hz hn] at h1
    have h3 : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ nzCount (blockAt z l n) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h
    have h4 : 1 ≤ ((2 : ℝ) ^ t)⁻¹ * ∑ v ∈ V, phiW z v n := by
      calc (1 : ℝ) = ((2 : ℝ) ^ t)⁻¹ * (2 : ℝ) ^ t := (inv_mul_cancel₀ h2t.ne').symm
        _ ≤ ((2 : ℝ) ^ t)⁻¹ * ∑ v ∈ V, phiW z v n :=
          mul_le_mul_of_nonneg_left (h3.trans h1) (inv_nonneg.mpr h2t.le)
    have hsw : (nzCount (blockAt z l n) : ℝ) ≤ l := by exact_mod_cast nzCount_le (blockAt z l n)
    have h5 : (l : ℝ) ≤ l * (((2 : ℝ) ^ t)⁻¹ * ∑ v ∈ V, phiW z v n) :=
      le_mul_of_one_le_right (Nat.cast_nonneg l) h4
    linarith
  · push_neg at h
    have h6 : 0 ≤ (l : ℝ) * (((2 : ℝ) ^ t)⁻¹ * ∑ v ∈ V, phiW z v n) :=
      mul_nonneg (Nat.cast_nonneg l) hX0
    linarith

/-- The indicator of the support of `z`. -/
noncomputable def suppInd (z : ℕ → ℤ) (m : ℕ) : ℝ := if z m ≠ 0 then 1 else 0

lemma suppInd_nonneg (z : ℕ → ℤ) (m : ℕ) : 0 ≤ suppInd z m := by
  unfold suppInd
  split_ifs <;> norm_num

lemma suppInd_le_one (z : ℕ → ℤ) (m : ℕ) : suppInd z m ≤ 1 := by
  unfold suppInd
  split_ifs <;> norm_num

lemma sum_suppInd (z : ℕ → ℤ) (M : ℕ) :
    ∑ m ∈ Finset.Icc 1 M, suppInd z m =
      (((Finset.Icc 1 M).filter (fun n => z n ≠ 0)).card : ℝ) := by
  unfold suppInd
  exact Finset.sum_boole _ _

lemma sum_nzCount_ge (z : ℕ → ℤ) (l N : ℕ) :
    (l : ℝ) * (((Finset.Icc 1 N).filter (fun n => z n ≠ 0)).card : ℝ) - (l : ℝ) * l ≤
      ∑ n ∈ Finset.Icc 1 N, (nzCount (blockAt z l n) : ℝ) := by
  have hsw : ∀ n, (nzCount (blockAt z l n) : ℝ) = ∑ j : Fin l, suppInd z (n + j) := by
    intro n
    unfold nzCount
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show ((if z (n + j) ≠ 0 then 1 else 0 : ℕ) : ℝ) = if z (n + j) ≠ 0 then 1 else 0
    split_ifs <;> simp
  simp only [hsw]
  rw [Finset.sum_comm]
  have hj : ∀ j : Fin l, (((Finset.Icc 1 N).filter (fun n => z n ≠ 0)).card : ℝ) - l ≤
      ∑ n ∈ Finset.Icc 1 N, suppInd z (n + j) := by
    intro j
    rw [sum_Icc_shift (suppInd z) j N, ← sum_suppInd z N]
    have hmono : ∑ m ∈ Finset.Icc 1 N, suppInd z m ≤ ∑ m ∈ Finset.Icc 1 (N + j), suppInd z m :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
        (fun m _ _ => suppInd_nonneg z m)
    have hsmall : ∑ m ∈ Finset.Icc 1 (j : ℕ), suppInd z m ≤ l := by
      calc ∑ m ∈ Finset.Icc 1 (j : ℕ), suppInd z m ≤ ∑ _m ∈ Finset.Icc 1 (j : ℕ), (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => suppInd_le_one z m
        _ = (j : ℕ) := by simp
        _ ≤ l := by exact_mod_cast j.isLt.le
    linarith
  calc (l : ℝ) * (((Finset.Icc 1 N).filter (fun n => z n ≠ 0)).card : ℝ) - (l : ℝ) * l
      = ∑ _j : Fin l, ((((Finset.Icc 1 N).filter (fun n => z n ≠ 0)).card : ℝ) - l) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ ∑ j : Fin l, ∑ n ∈ Finset.Icc 1 N, suppInd z (n + j) :=
        Finset.sum_le_sum fun j _ => hj j

lemma alg_bound {l N t a D Φ : ℝ} (hl : 0 < l) (hN : 0 < N)
    (key : l * D - l * l ≤ t * N + l * a * Φ) :
    1 / N * D ≤ t / l + l / N + a * (1 / N * Φ) := by
  have hl0 : l ≠ 0 := hl.ne'
  have hN0 : N ≠ 0 := hN.ne'
  have e : t / l + l / N + a * (1 / N * Φ) - 1 / N * D =
      (t * N + l * l + l * a * Φ - l * D) / (l * N) := by
    field_simp
  have hpos : 0 ≤ (t * N + l * l + l * a * Φ - l * D) / (l * N) :=
    div_nonneg (by linarith) (by positivity)
  linarith

theorem entropy_exists (z : ℕ → ℤ) (hz : IsTernary z) : ∃ h : ℝ, HasEntropy z h := by
  have hsub : Subadditive (fun n => Real.logb 2 (p z n)) := by
    intro m n
    show Real.logb 2 (p z (m + n)) ≤ Real.logb 2 (p z m) + Real.logb 2 (p z n)
    have hm : (1 : ℝ) ≤ p z m := by exact_mod_cast one_le_p hz m
    have hn : (1 : ℝ) ≤ p z n := by exact_mod_cast one_le_p hz n
    have hmn : (0 : ℝ) < p z (m + n) := by
      have := one_le_p hz (m + n)
      exact_mod_cast this
    have hle : (p z (m + n) : ℝ) ≤ (p z m : ℝ) * p z n := by exact_mod_cast p_add_le hz m n
    rw [← Real.logb_mul (show (0 : ℝ) < p z m by linarith).ne' (show (0 : ℝ) < p z n by linarith).ne']
    exact Real.logb_le_logb_of_le (b := 2) (by norm_num) hmn hle
  refine ⟨hsub.lim, hsub.tendsto_lim ?_⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (Real.logb_nonneg (b := 2) (by norm_num) (by exact_mod_cast one_le_p hz n))
    (Nat.cast_nonneg n)

theorem blockCount_ge (z : ℕ → ℤ) (hz : IsTernary z) (h1 : Ch1 z) (l : ℕ) (hl : 1 ≤ l) :
    upperDensity z / 2 * (2 : ℝ) ^ (upperDensity z * l / 2) ≤ p z l := by
  classical
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = upperDensity z * l / 2 := ⟨_, rfl⟩
  rw [← ht]
  have hd0 := upperDensity_nonneg z
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  have hl0 : (l : ℝ) ≠ 0 := hlpos.ne'
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have h2t : 0 < (2 : ℝ) ^ t := Real.rpow_pos_of_pos (by norm_num) t
  have hfin := blocks_finite hz l
  obtain ⟨V, hV, hmem, hVcard⟩ : ∃ V : Finset (Fin l → ℤ), (∀ v ∈ V, v ∈ blocks z l) ∧
      (∀ n, 1 ≤ n → t ≤ (nzCount (blockAt z l n) : ℝ) → blockAt z l n ∈ V) ∧
      (V.card : ℝ) ≤ p z l := by
    refine ⟨hfin.toFinset.filter (fun v => t ≤ (nzCount v : ℝ)), ?_, ?_, ?_⟩
    · intro v hv
      exact hfin.mem_toFinset.mp (Finset.mem_filter.mp hv).1
    · intro n hn h
      exact Finset.mem_filter.mpr ⟨hfin.mem_toFinset.mpr (blockAt_mem z l hn), h⟩
    · have h' := Finset.card_filter_le hfin.toFinset (fun v => t ≤ (nzCount v : ℝ))
      have h'' : p z l = hfin.toFinset.card := Set.ncard_eq_toFinset_card _ hfin
      rw [h'']
      exact_mod_cast h'
  have hbound : ∀ᶠ N : ℕ in atTop,
      (1 / (N : ℝ)) * (((Finset.Icc 1 N).filter (fun n => z n ≠ 0)).card : ℝ) ≤
        t / l + l / (N : ℝ) + ((2 : ℝ) ^ t)⁻¹ *
          ∑ v ∈ V, (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, phiW z v n := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    have hlow := sum_nzCount_ge z l N
    have hup : ∑ n ∈ Finset.Icc 1 N, (nzCount (blockAt z l n) : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 N, (t + l * (((2 : ℝ) ^ t)⁻¹ * ∑ v ∈ V, phiW z v n)) :=
      Finset.sum_le_sum fun n hn => nzCount_le_bound hz t ht0 V hV hmem (Finset.mem_Icc.mp hn).1
    have hsum_eq : ∑ n ∈ Finset.Icc 1 N, (t + l * (((2 : ℝ) ^ t)⁻¹ * ∑ v ∈ V, phiW z v n)) =
        t * N + l * ((2 : ℝ) ^ t)⁻¹ * ∑ v ∈ V, ∑ n ∈ Finset.Icc 1 N, phiW z v n := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
      ring
    rw [← Finset.mul_sum]
    exact alg_bound hlpos hNpos ((hlow.trans hup).trans_eq hsum_eq)
  have hg : Tendsto (fun N : ℕ => t / l + l / (N : ℝ) + ((2 : ℝ) ^ t)⁻¹ *
      ∑ v ∈ V, (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, phiW z v n) atTop
      (𝓝 (t / l + 0 + ((2 : ℝ) ^ t)⁻¹ * ∑ v ∈ V, (1 : ℝ))) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (l : ℝ))).add
      (tendsto_const_nhds.mul (tendsto_finsetSum _ fun v _ => phiW_avg h1 v))
  have hle : upperDensity z ≤ t / l + 0 + ((2 : ℝ) ^ t)⁻¹ * ∑ v ∈ V, (1 : ℝ) := by
    unfold upperDensity
    exact (limsup_le_limsup hbound (isCoboundedUnder_le_of_le atTop fun N => dens_nonneg z N)
      hg.isBoundedUnder_le).trans_eq hg.limsup_eq
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, add_zero] at hle
  have htl : t / l = upperDensity z / 2 := by
    rw [ht]
    field_simp
  rw [htl] at hle
  have hkey : upperDensity z / 2 ≤ ((2 : ℝ) ^ t)⁻¹ * V.card := by linarith
  calc upperDensity z / 2 * (2 : ℝ) ^ t ≤ ((2 : ℝ) ^ t)⁻¹ * V.card * (2 : ℝ) ^ t :=
        mul_le_mul_of_nonneg_right hkey h2t.le
    _ = V.card := by
        rw [mul_comm (((2 : ℝ) ^ t)⁻¹ * (V.card : ℝ)) ((2 : ℝ) ^ t), ← mul_assoc,
          mul_inv_cancel₀ h2t.ne', one_mul]
    _ ≤ p z l := hVcard

theorem entropy_ge (z : ℕ → ℤ) (hz : IsTernary z) (h1 : Ch1 z) (h : ℝ) (hh : HasEntropy z h) :
    upperDensity z / 2 ≤ h := by
  have hd0 := upperDensity_nonneg z
  rcases hd0.eq_or_lt with hd | hd
  · rw [← hd, zero_div]
    exact ge_of_tendsto hh (Eventually.of_forall fun n =>
      div_nonneg (Real.logb_nonneg (b := 2) (by norm_num) (by exact_mod_cast one_le_p hz n))
        (Nat.cast_nonneg n))
  · have hlow : ∀ l : ℕ, 1 ≤ l → Real.logb 2 (upperDensity z / 2) / l +
        upperDensity z / 2 ≤ Real.logb 2 (p z l) / l := by
      intro l hl
      have hc := blockCount_ge z hz h1 l hl
      have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
      have hl0 : (l : ℝ) ≠ 0 := hlpos.ne'
      have hA : 0 < upperDensity z / 2 := by linarith
      have hB : 0 < (2 : ℝ) ^ (upperDensity z * l / 2) := Real.rpow_pos_of_pos (by norm_num) _
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (mul_pos hA hB) hc
      rw [Real.logb_mul hA.ne' hB.ne',
        Real.logb_rpow (b := 2) (x := upperDensity z * l / 2) (by norm_num) (by norm_num)] at hlog
      have e : Real.logb 2 (upperDensity z / 2) / l + upperDensity z / 2 =
          (Real.logb 2 (upperDensity z / 2) + upperDensity z * l / 2) / l := by
        field_simp
        try ring
      rw [e]
      exact div_le_div_of_nonneg_right hlog hlpos.le
    have hlim : Tendsto (fun l : ℕ => Real.logb 2 (upperDensity z / 2) / l +
        upperDensity z / 2) atTop (𝓝 (0 + upperDensity z / 2)) :=
      (tendsto_const_div_atTop_nhds_zero_nat _).add tendsto_const_nhds
    rw [zero_add] at hlim
    exact le_of_tendsto_of_tendsto hlim hh (eventually_atTop.mpr ⟨1, hlow⟩)

theorem ch_of_zero_entropy (z : ℕ → ℤ) (hz : IsTernary z) (h0 : HasEntropy z 0) (h1 : Ch1 z) :
    Ch z := by
  have hd : upperDensity z = 0 := by
    have h := entropy_ge z hz h1 0 h0
    have hd0 := upperDensity_nonneg z
    linarith
  have hD : Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      (((Finset.Icc 1 N).filter (fun n => z n ≠ 0)).card : ℝ)) atTop (𝓝 0) := by
    refine tendsto_of_le_liminf_of_limsup_le ?_ ?_ ?_ ?_
    · exact le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun N => dens_le_one z N)
        (Eventually.of_forall fun N => dens_nonneg z N)
    · exact hd.le
    · exact isBoundedUnder_of_eventually_le (Eventually.of_forall fun N => dens_le_one z N)
    · exact isBoundedUnder_of_eventually_ge (Eventually.of_forall fun N => dens_nonneg z N)
  intro r a i _ _ hi _
  refine squeeze_zero_norm' ?_ hD
  refine Eventually.of_forall fun N => ?_
  try dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.card_filter, Nat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [← Int.cast_abs]
  by_cases hzn : z n = 0
  · have hi0 : i 0 ≠ 0 := by rcases hi 0 with h | h <;> omega
    rw [hzn, zero_pow hi0, zero_mul, abs_zero, Int.cast_zero]
    positivity
  · rw [if_pos hzn, Nat.cast_one]
    have hb : |z n ^ i 0 * ∏ s : Fin r, z (n + a s) ^ i s.succ| ≤ 1 := by
      rw [abs_mul, abs_pow, Finset.abs_prod]
      refine mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (z_abs_le_one hz hn1)) (by positivity) ?_
      refine Finset.prod_le_one₀ (fun s _ => by positivity) (fun s _ => ?_)
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (z_abs_le_one hz (by omega))
    exact_mod_cast hb

theorem question_5_8 :
    ¬ ∃ z : ℕ → ℤ, IsTernary z ∧ HasEntropy z 0 ∧ ¬ Ch z ∧ Ch1 z := by
  rintro ⟨z, hz, h0, hnot, h1⟩
  exact hnot (ch_of_zero_entropy z hz h0 h1)

end FORM22102
