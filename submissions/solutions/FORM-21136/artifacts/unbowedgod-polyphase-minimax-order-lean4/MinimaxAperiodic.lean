import Mathlib

/-!
# McEliece's problem on minimax aperiodic correlation: the polyphase case

McEliece (1980) asked, for a fixed number `K` of sequences, for the order in the length `L` of the
smallest possible maximum aperiodic correlation.  This file determines it for polyphase (and for
arbitrary unimodular) sequences, for every `K ≥ 2` and every length `L ≥ 1`:

  `√L / 2 ≤ minimax K L ≤ 110 K² √L`            (`minimax_order`),

so the order is exactly `√L` (`minimax_isTheta_polyphase`, `minimax_isTheta_unimodular`).

The families are explicit: `a^(q)_t = exp(2πi (L+1) t² / (2qL))` for `q = 1, …, K`
(`explicit_family`).  Autocorrelations are geometric sums.  Cross-correlations split over residue
classes modulo `2pq` into quadratic sums with second derivative `≍ 1/L`, which a Kusmin-Landau
estimate bounds.  The lower bound is the Welch argument for a pair.

Binary sequences (and any fixed finite alphabet) are not covered.
-/

open Finset

namespace MinimaxAperiodic

/-- `e x = exp (2 π i x)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_zero : e 0 = 1 := by simp [e]

lemma e_int (n : ℤ) : e n = 1 := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  exact ⟨n, by push_cast; ring⟩

lemma e_add_int (x : ℝ) (n : ℤ) : e (x + n) = e x := by rw [e_add, e_int, mul_one]

lemma conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma e_pow (x : ℝ) (n : ℕ) : e x ^ n = e (n * x) := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma e_eq (x : ℝ) : e x = (Real.cos (Real.pi * x) + Real.sin (Real.pi * x) * Complex.I) ^ 2 := by
  unfold e
  rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma e_sub_one (x : ℝ) : e x - 1 = 2 * Complex.I * Real.sin (Real.pi * x) *
    (Real.cos (Real.pi * x) + Real.sin (Real.pi * x) * Complex.I) := by
  rw [e_eq]
  have h : (Real.cos (Real.pi * x) : ℂ) ^ 2 + (Real.sin (Real.pi * x) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * x)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination h + ((Real.sin (Real.pi * x) : ℂ) ^ 2) * hI
    - 2 * ((Real.sin (Real.pi * x) : ℂ) ^ 2) * hI

lemma norm_e_sub_one (x : ℝ) : ‖e x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  rw [e_sub_one]
  have : ‖(Real.cos (Real.pi * x) + Real.sin (Real.pi * x) * Complex.I : ℂ)‖ = 1 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_mul, this, mul_one, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real]
  simp

/-- Geometric sums. -/
lemma norm_geom (θ κ : ℝ) (N : ℕ) :
    ‖∑ t ∈ range N, e (θ * t + κ)‖ * |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * (N * θ))| := by
  have h : (∑ t ∈ range N, e (θ * t + κ)) * (e θ - 1) = e κ * (e (N * θ) - 1) := by
    induction N with
    | zero => simp [e_zero]
    | succ N ih =>
      rw [sum_range_succ, add_mul, ih, e_add]
      have : e (((N + 1 : ℕ) : ℝ) * θ) = e (N * θ) * e θ := by
        rw [← e_add]; congr 1; push_cast; ring
      rw [this, mul_comm θ]
      ring
  have h2 := congrArg norm h
  rw [norm_mul, norm_mul, norm_e, one_mul, norm_e_sub_one, norm_e_sub_one] at h2
  linarith

/-! ### Kusmin-Landau -/

lemma cot_sub_nonneg {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < Real.pi) :
    Real.cos v / Real.sin v ≤ Real.cos u / Real.sin u := by
  have h1 : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu (by linarith)
  have h2 : 0 < Real.sin v := Real.sin_pos_of_pos_of_lt_pi (by linarith) hv
  rw [div_le_div_iff₀ h2 h1]
  have h3 : 0 ≤ Real.sin (v - u) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [Real.sin_sub] at h3
  linarith

lemma abs_cot_le {δ x : ℝ} (hδ : 0 < δ) (h1 : δ ≤ x) (h2 : x ≤ 1 - δ) :
    |Real.cos (Real.pi * x) / Real.sin (Real.pi * x)| ≤ 1 / (2 * δ) := by
  have hpi := Real.pi_pos
  have hsin : 2 * δ ≤ Real.sin (Real.pi * x) := by
    rcases le_total x (1 / 2) with h | h
    · have := Real.mul_le_sin (x := Real.pi * x) (mul_nonneg hpi.le (by linarith)) (by nlinarith)
      have e1 : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
      linarith
    · have := Real.mul_le_sin (x := Real.pi * (1 - x)) (by nlinarith) (by nlinarith)
      have e1 : 2 / Real.pi * (Real.pi * (1 - x)) = 2 * (1 - x) := by field_simp
      have e2 : Real.sin (Real.pi * (1 - x)) = Real.sin (Real.pi * x) := by
        rw [mul_sub, mul_one, Real.sin_pi_sub]
      rw [e1, e2] at this
      linarith
  rw [abs_div, abs_of_pos (by linarith : 0 < Real.sin (Real.pi * x))]
  exact div_le_div₀ (by norm_num) (Real.abs_cos_le_one _) (by linarith) hsin

theorem kusmin_landau (f : ℕ → ℝ) (k : ℤ) (δ : ℝ) (hδ : 0 < δ) (n : ℕ)
    (h1 : ∀ s < n, δ ≤ f (s + 1) - f s - k) (h2 : ∀ s < n, f (s + 1) - f s - k ≤ 1 - δ)
    (hm : ∀ s, s + 1 < n → f (s + 1) - f s ≤ f (s + 2) - f (s + 1)) :
    ‖∑ s ∈ range n, e (f s)‖ ≤ 2 / δ := by
  set d : ℕ → ℝ := fun s => f (s + 1) - f s - k with hd
  set c : ℕ → ℝ := fun s => Real.cos (Real.pi * d s) / Real.sin (Real.pi * d s) with hc
  have hpi := Real.pi_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  have hcb : ∀ s < n, |c s| ≤ 1 / (2 * δ) := fun s hs => abs_cot_le hδ (h1 s hs) (h2 s hs)
  have hanti : ∀ s, s + 1 < n → c (s + 1) ≤ c s := by
    intro s hs
    have a1 := h1 s (by omega)
    have a2 := h2 (s + 1) hs
    have a3 := hm s hs
    have hds : d s ≤ d (s + 1) := by
      simp only [hd]; linarith
    refine cot_sub_nonneg ?_ ?_ ?_
    · exact mul_pos hpi (by simp only [hd]; linarith)
    · exact mul_le_mul_of_nonneg_left hds hpi.le
    · have : d (s + 1) < 1 := by simp only [hd]; linarith
      nlinarith
  have hid : ∀ s < n, e (f s) = -(1 / 2) * (e (f (s + 1)) - e (f s))
      - Complex.I / 2 * ((c s : ℂ) * (e (f (s + 1)) - e (f s))) := by
    intro s hs
    have e1 : e (f (s + 1)) = e (f s) * e (d s) := by
      rw [← e_add, ← e_add_int (f s + d s) k]
      congr 1
      simp only [hd]; ring
    have hsin : Real.sin (Real.pi * d s) ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi ?_) ?_).ne'
      · have := h1 s hs; simp only [hd]; linarith
      · have := h2 s hs
        have : d s < 1 := by simp only [hd]; linarith
        nlinarith
    have hsinC : (Real.sin (Real.pi * d s) : ℂ) ≠ 0 := by exact_mod_cast hsin
    have hfac : e (f (s + 1)) - e (f s) = e (f s) * (e (d s) - 1) := by rw [e1]; ring
    rw [hfac, e_sub_one]
    simp only [hc]
    push_cast
    have hq : (Complex.cos (Real.pi * d s)) ^ 2 + (Complex.sin (Real.pi * d s)) ^ 2 = 1 :=
      Complex.cos_sq_add_sin_sq _
    have hsinC' : Complex.sin (Real.pi * d s) ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]; exact hsinC
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp
    set C := Complex.cos (Real.pi * d s)
    set T := Complex.sin (Real.pi * d s)
    linear_combination (e (f s) * C * T * Complex.I + e (f s)) * hI + e (f s) * Complex.I ^ 2 * hq
  -- Abel summation
  have habel : ∀ N, N < n →
      ‖∑ s ∈ range (N + 1), ((c s : ℂ) * (e (f (s + 1)) - e (f s))) - c N * e (f (N + 1))‖
        ≤ |c 0| + (c 0 - c N) := by
    intro N
    induction N with
    | zero =>
      intro _
      rw [sum_range_one]
      have : (c 0 : ℂ) * (e (f (0 + 1)) - e (f 0)) - c 0 * e (f (0 + 1)) = -(c 0 * e (f 0)) := by
        ring
      rw [this, norm_neg, norm_mul, norm_e, Complex.norm_real]
      simp
    | succ N ih =>
      intro hN
      have h := ih (by omega)
      rw [sum_range_succ]
      have e1 : ∑ s ∈ range (N + 1), ((c s : ℂ) * (e (f (s + 1)) - e (f s)))
          + c (N + 1) * (e (f (N + 1 + 1)) - e (f (N + 1))) - c (N + 1) * e (f (N + 1 + 1))
          = (∑ s ∈ range (N + 1), ((c s : ℂ) * (e (f (s + 1)) - e (f s))) - c N * e (f (N + 1)))
            + ((c N - c (N + 1) : ℝ) : ℂ) * e (f (N + 1)) := by
        push_cast; ring
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hanti N hN])]
      linarith
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have hA := habel N (by omega)
  have hsum : ∑ s ∈ range (N + 1), e (f s) = -(1 / 2) * (e (f (N + 1)) - e (f 0))
      - Complex.I / 2 * ∑ s ∈ range (N + 1), ((c s : ℂ) * (e (f (s + 1)) - e (f s))) := by
    rw [sum_congr rfl fun s hs => hid s (mem_range.1 hs), sum_sub_distrib, ← mul_sum, ← mul_sum,
      sum_range_sub (fun s => e (f s))]
  have hB : ‖∑ s ∈ range (N + 1), ((c s : ℂ) * (e (f (s + 1)) - e (f s)))‖ ≤ 2 / δ := by
    have e1 : ∑ s ∈ range (N + 1), ((c s : ℂ) * (e (f (s + 1)) - e (f s)))
        = (∑ s ∈ range (N + 1), ((c s : ℂ) * (e (f (s + 1)) - e (f s))) - c N * e (f (N + 1)))
          + c N * e (f (N + 1)) := by ring
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have b0 := hcb 0 (by omega)
    have bN := hcb N (by omega)
    have := le_abs_self (c 0)
    have := neg_abs_le (c N)
    have e2 : 2 / δ = 4 * (1 / (2 * δ)) := by field_simp; norm_num
    rw [e2]; linarith
  have hδ2 : δ ≤ 1 / 2 := by
    have := h1 0 (by omega); have := h2 0 (by omega); linarith
  rw [hsum]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_div, Complex.norm_I]
  have n1 : ‖e (f (N + 1)) - e (f 0)‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_e, norm_e]; norm_num
  have n2 : ‖(-(1 / 2) : ℂ)‖ = 1 / 2 := by norm_num
  have n3 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [n2, n3]
  have : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have e3 : 2 / δ = 1 / δ + 1 / δ := by ring
  rw [e3] at hB ⊢
  linarith

/-! ### Quadratic exponential sums -/

lemma exists_cut (P : ℕ → Prop) (hP : ∀ s, P s → P (s + 1)) (N : ℕ) :
    ∃ c ≤ N, (∀ s < c, ¬ P s) ∧ (∀ s, c ≤ s → s < N → P s) := by
  classical
  induction N with
  | zero => exact ⟨0, le_rfl, fun s hs => absurd hs (by omega), fun s _ hs => absurd hs (by omega)⟩
  | succ N ih =>
    obtain ⟨c, hc, h1, h2⟩ := ih
    by_cases hN : P N
    · exact ⟨c, by omega, h1, fun s hs hs' => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hs' with h | h
        · exact h2 s hs h
        · exact h ▸ hN⟩
    · refine ⟨N + 1, le_rfl, fun s hs hPs => ?_, fun s hs hs' => absurd hs' (by omega)⟩
      have : ∀ j, P (s + j) := fun j => by
        induction j with
        | zero => exact hPs
        | succ j ih => exact hP _ ih
      have := this (N - s)
      rw [Nat.add_sub_cancel' (by omega)] at this
      exact hN this

lemma norm_sum_e_le (f : ℕ → ℝ) (S : Finset ℕ) : ‖∑ s ∈ S, e (f s)‖ ≤ S.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

lemma block (μ : ℝ) (hμ : 0 < μ) (N : ℕ) (hN : 4 * μ * N ≤ 1) (β κ : ℝ) :
    ‖∑ s ∈ range N, e (μ * (s : ℝ) ^ 2 + β * s + κ)‖ ≤ 6 / √μ := by
  set δ := √μ with hδdef
  have hδ : 0 < δ := Real.sqrt_pos.2 hμ
  have hδ2 : δ ^ 2 = μ := Real.sq_sqrt hμ.le
  rcases le_or_gt δ (1 / 4) with hsmall | hbig
  swap
  · refine (norm_sum_e_le _ _).trans ?_
    rw [card_range, le_div_iff₀ hδ]
    rw [← hδ2] at hN
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  set f : ℕ → ℝ := fun s => μ * (s : ℝ) ^ 2 + β * s + κ with hf
  set n : ℤ := round (β + μ * N) with hn
  have hround : |β + μ * N - n| ≤ 1 / 2 := abs_sub_round _
  rw [abs_le] at hround
  have hdiff : ∀ s : ℕ, f (s + 1) - f s = μ * (2 * s + 1) + β := fun s => by
    simp only [hf]; push_cast; ring
  have hmono : ∀ s : ℕ, f (s + 1) - f s ≤ f (s + 2) - f (s + 1) := fun s => by
    rw [hdiff s, hdiff (s + 1)]; push_cast; nlinarith
  have hrange : ∀ s < N, -(3 / 4) ≤ f (s + 1) - f s - n ∧ f (s + 1) - f s - n ≤ 3 / 4 := by
    intro s hs
    rw [hdiff s]
    have hs' : (s : ℝ) + 1 ≤ N := by exact_mod_cast hs
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    constructor <;> nlinarith
  obtain ⟨c₁, hc₁N, hc₁a, hc₁b⟩ := exists_cut (fun s => -δ < f (s + 1) - f s - n)
    (fun s hs => lt_of_lt_of_le hs (by linarith [hmono s])) N
  obtain ⟨c₂, hc₂N, hc₂a, hc₂b⟩ := exists_cut (fun s => δ ≤ f (s + 1) - f s - n)
    (fun s hs => le_trans hs (by linarith [hmono s])) N
  have hc12 : c₁ ≤ c₂ := by
    by_contra hlt
    push Not at hlt
    have a1 := hc₁a c₂ hlt
    have a2 := hc₂b c₂ le_rfl (by omega)
    push Not at a1
    linarith
  have hsplit : ∑ s ∈ range N, e (f s) = ∑ s ∈ range c₁, e (f s) + ∑ s ∈ Ico c₁ c₂, e (f s)
      + ∑ s ∈ range (N - c₂), e (f (c₂ + s)) := by
    have h3 : ∑ s ∈ Ico c₂ N, e (f s) = ∑ s ∈ range (N - c₂), e (f (c₂ + s)) :=
      sum_Ico_eq_sum_range _ _ _
    rw [sum_range_add_sum_Ico _ hc12, ← h3, sum_range_add_sum_Ico _ hc₂N]
  have p1 : ‖∑ s ∈ range c₁, e (f s)‖ ≤ 2 / δ := by
    refine kusmin_landau f (n - 1) δ hδ c₁ (fun s hs => ?_) (fun s hs => ?_) (fun s _ => hmono s)
    · have := (hrange s (by omega)).1; push_cast; linarith
    · have := hc₁a s hs; push Not at this; push_cast; linarith
  have p3 : ‖∑ s ∈ range (N - c₂), e (f (c₂ + s))‖ ≤ 2 / δ := by
    refine kusmin_landau (fun s => f (c₂ + s)) n δ hδ (N - c₂) (fun s hs => ?_) (fun s hs => ?_)
      (fun s _ => hmono (c₂ + s))
    · exact hc₂b (c₂ + s) (by omega) (by omega)
    · have := (hrange (c₂ + s) (by omega)).2
      have h' : f (c₂ + (s + 1)) - f (c₂ + s) - n ≤ 3 / 4 := this
      linarith
  have p2 : ‖∑ s ∈ Ico c₁ c₂, e (f s)‖ ≤ 1 / δ + 1 := by
    refine (norm_sum_e_le _ _).trans ?_
    rw [Nat.card_Ico]
    rcases Nat.eq_or_lt_of_le hc12 with h | h
    · rw [h, Nat.sub_self]; push_cast; positivity
    · have a1 := hc₁b c₁ le_rfl (by omega)
      have a2 := hc₂a (c₂ - 1) (by omega)
      push Not at a2
      rw [hdiff] at a1 a2
      rw [Nat.cast_sub hc12]
      rw [Nat.cast_sub (by omega : 1 ≤ c₂)] at a2
      push_cast at a2
      have a3 : μ * ((c₂ : ℝ) - c₁ - 1) ≤ δ := by nlinarith
      rw [← hδ2] at a3
      have a4 : δ * ((c₂ : ℝ) - c₁ - 1) ≤ 1 := by
        have : δ * (δ * ((c₂ : ℝ) - c₁ - 1)) ≤ δ * 1 := by nlinarith
        exact le_of_mul_le_mul_left this hδ
      have : (c₂ : ℝ) - c₁ - 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
      linarith
  rw [hsplit]
  refine (norm_add₃_le).trans ?_
  have h1 : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
  have e2 : 6 / δ = 2 / δ + (1 / δ + 1 / δ) + 2 / δ := by ring
  rw [e2]; linarith

theorem quad_sum (μ : ℝ) (hμ : 0 < μ) (hμ4 : μ ≤ 1 / 4) (N : ℕ) : ∀ β κ : ℝ,
    ‖∑ s ∈ range N, e (μ * (s : ℝ) ^ 2 + β * s + κ)‖ ≤ (8 * μ * N + 1) * (6 / √μ) := by
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, n₀ = ⌊1 / (4 * μ)⌋₊ := ⟨_, rfl⟩
  have hx1 : 1 ≤ 1 / (4 * μ) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hle : (n₀ : ℝ) ≤ 1 / (4 * μ) := hn₀ ▸ Nat.floor_le (by positivity)
  have hn1 : 1 ≤ n₀ := hn₀ ▸ Nat.le_floor (by exact_mod_cast hx1)
  have hge : 1 ≤ 8 * μ * n₀ := by
    have h1 : 1 / (4 * μ) < n₀ + 1 := hn₀ ▸ Nat.lt_floor_add_one _
    have h2 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn1
    rw [div_lt_iff₀ (by positivity)] at h1
    have h3 : 4 * μ * 1 ≤ 4 * μ * n₀ := mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have hpos : 0 < 6 / √μ := div_pos (by norm_num) (Real.sqrt_pos.2 hμ)
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro β κ
    rcases le_or_gt N n₀ with h | h
    · refine (block μ hμ N ?_ β κ).trans ?_
      · have : (N : ℝ) ≤ 1 / (4 * μ) := le_trans (by exact_mod_cast h) hle
        rw [le_div_iff₀ (by positivity)] at this
        linarith
      · have h5 : 0 ≤ (8 * μ * N) * (6 / √μ) := by positivity
        calc 6 / √μ ≤ (8 * μ * N) * (6 / √μ) + 6 / √μ := by linarith
          _ = _ := by ring
    · have hs : ∑ s ∈ range N, e (μ * (s : ℝ) ^ 2 + β * s + κ)
          = ∑ s ∈ range n₀, e (μ * (s : ℝ) ^ 2 + β * s + κ)
            + ∑ s ∈ range (N - n₀), e (μ * (s : ℝ) ^ 2 + (β + 2 * μ * n₀) * s
              + (μ * (n₀ : ℝ) ^ 2 + β * n₀ + κ)) := by
        rw [← sum_range_add_sum_Ico _ h.le, sum_Ico_eq_sum_range]
        refine congrArg₂ (· + ·) rfl (sum_congr rfl fun s _ => congrArg e ?_)
        push_cast
        ring
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      have b1 := block μ hμ n₀ (by
        rw [le_div_iff₀ (by positivity)] at hle; linarith) β κ
      have b2 := ih (N - n₀) (by omega) (β + 2 * μ * n₀) (μ * (n₀ : ℝ) ^ 2 + β * n₀ + κ)
      rw [Nat.cast_sub h.le] at b2
      have h5 : 0 ≤ (8 * μ * n₀ - 1) * (6 / √μ) := mul_nonneg (by linarith) hpos.le
      calc _ ≤ 6 / √μ + (8 * μ * ((N : ℝ) - n₀) + 1) * (6 / √μ) := add_le_add b1 b2
        _ = (8 * μ * N + 1) * (6 / √μ) - (8 * μ * n₀ - 1) * (6 / √μ) := by ring
        _ ≤ _ := by linarith

/-! ### The sequences and their correlations -/

/-- Aperiodic correlation of two sequences of length `L` at shift `τ`. -/
noncomputable def acorr (L : ℕ) (a b : ℕ → ℂ) (τ : ℕ) : ℂ :=
  ∑ t ∈ range (L - τ), a t * (starRingEnd ℂ) (b (t + τ))

/-- The `q`-th polyphase sequence of length `L`: `a_t = exp (2πi (L+1) t² / (2 q L))`. -/
noncomputable def chirp (L q : ℕ) (t : ℕ) : ℂ := e (((L : ℝ) + 1) * (t : ℝ) ^ 2 / (2 * q * L))

lemma norm_chirp (L q t : ℕ) : ‖chirp L q t‖ = 1 := norm_e _

/-- `chirp L q` takes values in the `2qL`-th roots of unity. -/
lemma chirp_pow (L q : ℕ) (hL : 1 ≤ L) (hq : 1 ≤ q) (t : ℕ) : chirp L q t ^ (2 * q * L) = 1 := by
  unfold chirp
  rw [e_pow]
  have hL' : (L : ℝ) ≠ 0 := by positivity
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have : ((2 * q * L : ℕ) : ℝ) * (((L : ℝ) + 1) * (t : ℝ) ^ 2 / (2 * q * L))
      = (((L + 1) * t ^ 2 : ℤ) : ℝ) := by
    push_cast; field_simp
  rw [this, e_int]

lemma sin_lower {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : 2 * x ≤ Real.sin (Real.pi * x) := by
  have hpi := Real.pi_pos
  have := Real.mul_le_sin (x := Real.pi * x) (mul_nonneg hpi.le h0) (by nlinarith)
  have e1 : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
  linarith

theorem auto_bound (L q τ : ℕ) (hq : 1 ≤ q) (hτ : 1 ≤ τ) (hτL : τ < L) :
    ‖acorr L (chirp L q) (chirp L q) τ‖ ≤ √((q : ℝ) * L) := by
  have hpi := Real.pi_pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hτ0 : (0 : ℝ) < τ := by exact_mod_cast hτ
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = L - τ := ⟨_, rfl⟩
  have hNr : (N : ℝ) = L - τ := by rw [hN, Nat.cast_sub hτL.le]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨s, hs⟩ : ∃ s : ℕ, s = τ / q := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = τ % q := ⟨_, rfl⟩
  have hτsr : τ = q * s + r := by rw [hs, hr, Nat.div_add_mod]
  have hτsr' : (τ : ℝ) = q * s + r := by exact_mod_cast hτsr
  have hrq : (r : ℝ) + 1 ≤ q := by exact_mod_cast (hr ▸ Nat.mod_lt τ hq : r < q)
  set θ : ℝ := (r : ℝ) / q + τ / (q * L) with hθ
  set κ : ℝ := -(((L : ℝ) + 1) * (τ : ℝ) ^ 2 / (2 * q * L)) with hκ
  have hsum : acorr L (chirp L q) (chirp L q) τ = ∑ t ∈ range N, e (-θ * t + κ) := by
    unfold acorr chirp
    rw [← hN]
    refine sum_congr rfl fun t _ => ?_
    rw [conj_e, ← e_add, ← e_add_int (-θ * t + κ) (-(s * t : ℤ))]
    congr 1
    rw [hθ, hκ]
    push_cast
    have : (s : ℝ) = (τ - r) / q := by rw [hτsr']; field_simp; ring
    rw [this]
    field_simp
    ring
  set x : ℝ := ‖acorr L (chirp L q) (chirp L q) τ‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have hxN : x ≤ N := by
    rw [hx, hsum]
    refine (norm_sum_e_le _ _).trans ?_
    rw [card_range]
  have hgeom : x * |Real.sin (Real.pi * θ)| = |Real.sin (Real.pi * (N * θ))| := by
    have h := norm_geom (-θ) κ N
    rw [← hsum, ← hx] at h
    have e1 : Real.pi * -θ = -(Real.pi * θ) := by ring
    have e2 : Real.pi * (N * -θ) = -(Real.pi * (N * θ)) := by ring
    rw [e1, e2, Real.sin_neg, Real.sin_neg, abs_neg, abs_neg] at h
    exact h
  have hNL : (N : ℝ) ≤ L := by linarith
  have hτ1 : (τ : ℝ) / L < 1 := by rw [div_lt_one hL0]; exact_mod_cast hτL
  have hθ' : θ = ((r : ℝ) + τ / L) / q := by rw [hθ]; field_simp
  have hθ0 : 0 < θ := by rw [hθ']; positivity
  have hθ1 : 1 - θ ≥ N / (q * L) := by
    have : (N : ℝ) / (q * L) = (1 - τ / L) / q := by rw [hNr]; field_simp
    rw [this, hθ', ge_iff_le, div_le_iff₀ hq0, sub_mul, div_mul_cancel₀ _ hq0.ne']
    linarith
  refine Real.le_sqrt_of_sq_le ?_
  rcases le_or_gt θ (1 / 2) with h | h
  · have hsin := sin_lower hθ0.le h
    have hxθ : x * (2 * θ) ≤ |Real.sin (Real.pi * (N * θ))| := by
      rw [← hgeom, abs_of_nonneg (by linarith : 0 ≤ Real.sin (Real.pi * θ))]
      exact mul_le_mul_of_nonneg_left hsin hx0
    have hxθ1 : x * (2 * θ) ≤ 1 := hxθ.trans (Real.abs_sin_le_one _)
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · -- `τ = q s`
      have hθs : θ = s / L := by
        rw [hθ', hτsr', h0]; push_cast; field_simp; ring
      have hs0 : (0 : ℝ) < s := by
        rw [h0] at hτsr'
        push_cast at hτsr'
        by_contra hneg
        push Not at hneg
        have := mul_nonpos_of_nonneg_of_nonpos hq0.le hneg
        linarith
      have b1 : x * (2 * τ) ≤ q * L := by
        rw [hθs] at hxθ1
        have : x * (2 * (s / L)) * (q * L) ≤ 1 * (q * L) :=
          mul_le_mul_of_nonneg_right hxθ1 (by positivity)
        have e1 : x * (2 * ((s : ℝ) / L)) * (q * L) = x * (2 * τ) := by
          rw [hτsr', h0]; push_cast; field_simp; ring
        linarith
      have b2 : x ≤ 2 * τ := by
        have e1 : Real.pi * (N * θ) = -(Real.pi * (τ * s / L)) + (s : ℕ) * Real.pi := by
          rw [hθs, hNr]; field_simp; ring
        rw [e1, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          Real.sin_neg, abs_neg] at hxθ
        have h1 : |Real.sin (Real.pi * (τ * s / L))| ≤ Real.pi * (τ * s / L) := by
          refine (Real.abs_sin_le_abs).trans ?_
          rw [abs_of_nonneg (by positivity)]
        have h2 : x * (2 * (s / L)) ≤ Real.pi * (τ * s / L) := by
          rw [hθs] at hxθ; exact hxθ.trans h1
        have h3 : (s / L : ℝ) * (2 * x) ≤ (s / L : ℝ) * (Real.pi * τ) := by
          have e2 : (s / L : ℝ) * (2 * x) = x * (2 * (s / L)) := by ring
          have e3 : (s / L : ℝ) * (Real.pi * τ) = Real.pi * (τ * s / L) := by ring
          linarith
        have h4 := le_of_mul_le_mul_left h3 (by positivity)
        have h5 : Real.pi * τ ≤ 4 * τ := mul_le_mul_of_nonneg_right Real.pi_le_four hτ0.le
        linarith
      have h6 : x * x ≤ x * (2 * τ) := mul_le_mul_of_nonneg_left b2 hx0
      rw [sq]; linarith
    · have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h0
      have hθq : 1 / q ≤ θ := by
        rw [hθ', div_le_div_iff_of_pos_right hq0]
        have : 0 < (τ : ℝ) / L := by positivity
        linarith
      have : x * 2 ≤ q := by
        have h1 : x * (2 * (1 / q)) ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_left (by linarith) hx0) hxθ1
        have e1 : x * (2 * (1 / (q : ℝ))) = x * 2 / q := by ring
        rw [e1, div_le_one hq0] at h1
        exact h1
      have h6 : x * x ≤ (q / 2) * L := mul_le_mul (by linarith) (hxN.trans hNL) hx0 (by positivity)
      have h7 : 0 ≤ (q : ℝ) * L := by positivity
      rw [sq]; linarith
  · have hsin : 2 * (1 - θ) ≤ Real.sin (Real.pi * θ) := by
      have hpos : 0 < (N : ℝ) / (q * L) := by positivity
      have := sin_lower (x := 1 - θ) (by linarith) (by linarith)
      have e2 : Real.sin (Real.pi * (1 - θ)) = Real.sin (Real.pi * θ) := by
        rw [mul_sub, mul_one, Real.sin_pi_sub]
      rwa [e2] at this
    have hpos : 0 < (N : ℝ) / (q * L) := by positivity
    have h1 : x * (2 * (N / (q * L))) ≤ 1 := by
      refine le_trans ?_ (Real.abs_sin_le_one (Real.pi * (N * θ)))
      rw [← hgeom, abs_of_nonneg (by linarith : 0 ≤ Real.sin (Real.pi * θ))]
      exact mul_le_mul_of_nonneg_left (by linarith) hx0
    have e1 : x * (2 * ((N : ℝ) / (q * L))) = 2 * x * N / (q * L) := by ring
    rw [e1, div_le_one (by positivity)] at h1
    have h6 : x * x ≤ x * N := mul_le_mul_of_nonneg_left hxN hx0
    have h7 : 0 ≤ (q : ℝ) * L := by positivity
    rw [sq]; linarith

/-! ### Cross-correlations -/

lemma sum_range_mul' (f : ℕ → ℂ) (m N : ℕ) :
    ∑ t ∈ range (m * N), f t = ∑ r ∈ range m, ∑ s ∈ range N, f (m * s + r) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, ← sum_add_distrib]
    exact sum_congr rfl fun r _ => by rw [sum_range_succ]

theorem cross_sum (K L p q N : ℕ) (hL : 1 ≤ L) (hp : 1 ≤ p) (hpq : p < q) (hqK : q ≤ K)
    (hN : N ≤ L) (β κ : ℝ) :
    ‖∑ t ∈ range N, e ((((L : ℝ) + 1) / (2 * L) * (1 / p - 1 / q)) * (t : ℝ) ^ 2 + β * t + κ)‖
      ≤ 110 * (K : ℝ) ^ 2 * √L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqK' : (q : ℝ) ≤ K := by exact_mod_cast hqK
  have hpK' : (p : ℝ) ≤ K := by exact_mod_cast (by omega : p ≤ K)
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hs1 : 1 ≤ √(L : ℝ) := Real.one_le_sqrt.2 hL1
  have hsL : √(L : ℝ) * √L = L := Real.mul_self_sqrt hL0.le
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = q - p := ⟨_, rfl⟩
  have hDr : (D : ℝ) = q - p := by rw [hD, Nat.cast_sub hpq.le]
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have hDK : (D : ℝ) ≤ K := by exact_mod_cast (by omega : D ≤ K)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = 2 * p * q := ⟨_, rfl⟩
  have hmr : (m : ℝ) = 2 * p * q := by rw [hm]; push_cast; ring
  have hm0 : 0 < m := by rw [hm]; exact Nat.mul_pos (by omega) (by omega)
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hmK : (m : ℝ) ≤ 2 * (K : ℝ) ^ 2 := by
    have : (p : ℝ) * q ≤ K * K := mul_le_mul hpK' hqK' hq0.le (by linarith)
    rw [hmr]; nlinarith
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = D * m := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  have hP4 : P ≤ 4 * (K : ℝ) ^ 4 := by
    have h1 : P ≤ K * (2 * (K : ℝ) ^ 2) := by
      rw [hP]; exact mul_le_mul hDK hmK hm0'.le (by linarith)
    have h2 : (K : ℝ) ^ 3 ≤ (K : ℝ) ^ 4 := pow_le_pow_right₀ hK1 (by norm_num)
    have h3 : 0 ≤ (K : ℝ) ^ 3 := by positivity
    nlinarith
  set f : ℕ → ℂ := fun t =>
    e ((((L : ℝ) + 1) / (2 * L) * (1 / p - 1 / q)) * (t : ℝ) ^ 2 + β * t + κ) with hf
  have hfn : ∀ t, ‖f t‖ = 1 := fun t => norm_e _
  have htriv : ‖∑ t ∈ range N, f t‖ ≤ N := by
    refine (norm_sum_le _ _).trans ?_
    simp [hfn]
  have hNL : (N : ℝ) ≤ L := by exact_mod_cast hN
  obtain ⟨μ, hμ⟩ : ∃ μ : ℝ, μ = P / L := ⟨_, rfl⟩
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  rcases lt_or_ge (1 / 4) μ with hbig | hsmall
  · -- short sequences: the trivial bound suffices
    have h1 : (L : ℝ) ≤ 16 * (K : ℝ) ^ 4 := by
      rw [hμ, lt_div_iff₀ hL0] at hbig
      linarith
    have h2 : √(L : ℝ) ≤ 4 * (K : ℝ) ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc (L : ℝ) ≤ 16 * (K : ℝ) ^ 4 := h1
        _ = (4 * (K : ℝ) ^ 2) ^ 2 := by ring
    calc ‖∑ t ∈ range N, f t‖ ≤ L := htriv.trans hNL
      _ = √L * √L := hsL.symm
      _ ≤ 4 * (K : ℝ) ^ 2 * √L := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ 110 * (K : ℝ) ^ 2 * √L := by
        have : 0 ≤ (K : ℝ) ^ 2 * √L := by positivity
        linarith
  · obtain ⟨N', hN'⟩ : ∃ N' : ℕ, N' = N / m := ⟨_, rfl⟩
    obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, r₀ = N % m := ⟨_, rfl⟩
    have hNd : N = m * N' + r₀ := by rw [hN', hr₀, Nat.div_add_mod]
    have hr₀m : r₀ < m := hr₀ ▸ Nat.mod_lt _ hm0
    have hμN : μ * N' ≤ D := by
      have h1 : (m : ℝ) * N' ≤ L := by
        have : m * N' ≤ L := by omega
        exact_mod_cast this
      rw [hμ, hP, div_mul_eq_mul_div, div_le_iff₀ hL0]
      nlinarith
    have hinner : ∀ r : ℕ, ‖∑ s ∈ range N', f (m * s + r)‖ ≤ 54 * D / √μ := by
      intro r
      have hrw : ∀ s : ℕ, f (m * s + r) = e (μ * (s : ℝ) ^ 2 + (2 * D * r / L + β * m) * s
          + (((L : ℝ) + 1) / (2 * L) * (1 / p - 1 / q) * (r : ℝ) ^ 2 + β * r + κ)) := by
        intro s
        rw [← e_add_int _ ((D * m * s ^ 2 + 2 * D * s * r : ℕ) : ℤ)]
        simp only [hf]
        congr 1
        push_cast
        rw [hμ, hP, hmr, hDr]
        field_simp
        ring
      rw [sum_congr rfl fun s _ => hrw s]
      refine (quad_sum μ hμ0 hsmall N' _ _).trans ?_
      have hpos : 0 < 6 / √μ := div_pos (by norm_num) (Real.sqrt_pos.2 hμ0)
      have h1 : 8 * μ * N' + 1 ≤ 9 * D := by
        have : 8 * μ * N' = 8 * (μ * N') := by ring
        rw [this]; linarith
      calc (8 * μ * N' + 1) * (6 / √μ) ≤ (9 * D) * (6 / √μ) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = 54 * D / √μ := by ring
    have hsplit : ∑ t ∈ range N, f t
        = ∑ r ∈ range m, ∑ s ∈ range N', f (m * s + r) + ∑ t ∈ range r₀, f (m * N' + t) := by
      rw [hNd, sum_range_add, sum_range_mul']
    have h1 : ‖∑ r ∈ range m, ∑ s ∈ range N', f (m * s + r)‖ ≤ m * (54 * D / √μ) := by
      refine (norm_sum_le _ _).trans ?_
      refine (sum_le_sum fun r _ => hinner r).trans ?_
      simp
    have h2 : ‖∑ t ∈ range r₀, f (m * N' + t)‖ ≤ m := by
      refine (norm_sum_le _ _).trans ?_
      simp only [hfn, sum_const, card_range, nsmul_eq_mul, mul_one]
      exact_mod_cast hr₀m.le
    have hsq : (m : ℝ) * (54 * D / √μ) = 54 * √P * √L := by
      rw [hμ, Real.sqrt_div hP0.le]
      have e1 : (m : ℝ) * (54 * D / (√P / √L)) = 54 * (P / √P) * √L := by
        rw [hP]
        have : √(L : ℝ) ≠ 0 := by positivity
        field_simp
      rw [e1, Real.div_sqrt]
    have hsP : √P ≤ 2 * (K : ℝ) ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      calc P ≤ 4 * (K : ℝ) ^ 4 := hP4
        _ = (2 * (K : ℝ) ^ 2) ^ 2 := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [hsq] at h1
    have h3 : √P * √L ≤ 2 * (K : ℝ) ^ 2 * √L := mul_le_mul_of_nonneg_right hsP (by positivity)
    have h4 : 2 * (K : ℝ) ^ 2 * 1 ≤ 2 * (K : ℝ) ^ 2 * √L :=
      mul_le_mul_of_nonneg_left hs1 (by positivity)
    nlinarith

theorem cross_bound (K L p q τ : ℕ) (hL : 1 ≤ L) (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p ≠ q)
    (hpK : p ≤ K) (hqK : q ≤ K) :
    ‖acorr L (chirp L p) (chirp L q) τ‖ ≤ 110 * (K : ℝ) ^ 2 * √L := by
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hterm : ∀ t : ℕ, chirp L p t * (starRingEnd ℂ) (chirp L q (t + τ))
      = e (((L : ℝ) + 1) * (t : ℝ) ^ 2 / (2 * p * L)
        + -(((L : ℝ) + 1) * ((t + τ : ℕ) : ℝ) ^ 2 / (2 * q * L))) := by
    intro t
    unfold chirp
    rw [conj_e, ← e_add]
  rcases lt_or_gt_of_ne hpq with h | h
  · have := cross_sum K L p q (L - τ) hL hp h hqK (Nat.sub_le _ _)
      (-(((L : ℝ) + 1) * τ / (q * L))) (-(((L : ℝ) + 1) * (τ : ℝ) ^ 2 / (2 * q * L)))
    refine le_trans (le_of_eq ?_) this
    unfold acorr
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [hterm]
    congr 1
    push_cast
    field_simp
    ring
  · have := cross_sum K L q p (L - τ) hL hq h hpK (Nat.sub_le _ _)
      (((L : ℝ) + 1) * τ / (q * L)) (((L : ℝ) + 1) * (τ : ℝ) ^ 2 / (2 * q * L))
    refine le_trans (le_of_eq ?_) this
    rw [← Complex.norm_conj]
    unfold acorr
    rw [map_sum]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    rw [hterm, conj_e]
    congr 1
    push_cast
    field_simp
    ring

/-! ### The lower bound (Welch) -/

/-- All correlations of the pair `a, b` are bounded by `δ`. -/
def pairBounded (L : ℕ) (a b : ℕ → ℂ) (δ : ℝ) : Prop :=
  (∀ τ, 1 ≤ τ → τ < L → ‖acorr L a a τ‖ ≤ δ) ∧ (∀ τ, 1 ≤ τ → τ < L → ‖acorr L b b τ‖ ≤ δ) ∧
  (∀ τ, τ < L → ‖acorr L a b τ‖ ≤ δ) ∧ (∀ τ, τ < L → ‖acorr L b a τ‖ ≤ δ)

/-- Two-sided correlation as a double sum, at the integer shift `z`. -/
noncomputable def full (L : ℕ) (a b : ℕ → ℂ) (z : ℤ) : ℂ :=
  ∑ i ∈ range L, ∑ j ∈ range L, if (j : ℤ) - i = z then a i * (starRingEnd ℂ) (b j) else 0

lemma full_nat (L : ℕ) (a b : ℕ → ℂ) (τ : ℕ) : full L a b τ = acorr L a b τ := by
  unfold full acorr
  have h : ∀ i ∈ range L, (∑ j ∈ range L, if (j : ℤ) - i = τ then a i * (starRingEnd ℂ) (b j) else 0)
      = if i < L - τ then a i * (starRingEnd ℂ) (b (i + τ)) else 0 := by
    intro i _
    have h1 : ∀ j : ℕ, ((j : ℤ) - i = τ) ↔ j = i + τ := fun j => by omega
    simp_rw [h1]
    rw [sum_ite_eq' (range L) (i + τ)]
    have h2 : (i + τ ∈ range L) ↔ i < L - τ := by rw [mem_range]; omega
    simp only [h2]
  rw [sum_congr rfl h, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_range]
  omega

lemma full_neg (L : ℕ) (a b : ℕ → ℂ) (z : ℤ) :
    full L a b (-z) = (starRingEnd ℂ) (full L b a z) := by
  unfold full
  rw [map_sum, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun j _ => ?_
  have : ((i : ℤ) - j = -z) ↔ ((j : ℤ) - i = z) := by omega
  simp only [this]
  split_ifs
  · rw [map_mul, Complex.conj_conj, mul_comm]
  · simp

lemma sum_full_mul (L : ℕ) (a b c d : ℕ → ℂ) :
    ∑ z ∈ Ioo (-(L : ℤ)) L, full L a b z * (starRingEnd ℂ) (full L c d z)
      = ∑ i ∈ range L, ∑ j ∈ range L, ∑ i' ∈ range L, ∑ j' ∈ range L,
        if (j : ℤ) - i = (j' : ℤ) - i' then
          a i * (starRingEnd ℂ) (b j) * ((starRingEnd ℂ) (c i') * d j') else 0 := by
  have hexp : ∀ z : ℤ, full L a b z * (starRingEnd ℂ) (full L c d z)
      = ∑ i ∈ range L, ∑ j ∈ range L, ∑ i' ∈ range L, ∑ j' ∈ range L,
        if (j : ℤ) - i = z then (if (j' : ℤ) - i' = z then
          a i * (starRingEnd ℂ) (b j) * ((starRingEnd ℂ) (c i') * d j') else 0) else 0 := by
    intro z
    unfold full
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun i' _ => ?_
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun j' _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl fun z _ => hexp z, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i' _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j' _ => ?_
  rw [sum_ite_eq]
  have hmem : (j : ℤ) - i ∈ Ioo (-(L : ℤ)) L := by
    rw [mem_range] at hi hj
    rw [mem_Ioo]; omega
  rw [ite_eq_left hmem]
  simp only [eq_comm]

/-- The energy of the cross-correlation equals the inner product of the autocorrelations. -/
lemma energy (L : ℕ) (a b : ℕ → ℂ) :
    ∑ z ∈ Ioo (-(L : ℤ)) L, full L a b z * (starRingEnd ℂ) (full L a b z)
      = ∑ z ∈ Ioo (-(L : ℤ)) L, full L a a z * (starRingEnd ℂ) (full L b b z) := by
  rw [sum_full_mul, sum_full_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i' _ => sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_
  have : ((j : ℤ) - i = j' - i') ↔ ((i' : ℤ) - i = j' - j) := by omega
  simp only [this]
  split_ifs
  · ring
  · rfl

lemma full_zero (L : ℕ) (a : ℕ → ℂ) (ha : ∀ t, ‖a t‖ = 1) : full L a a 0 = L := by
  have := full_nat L a a 0
  rw [Nat.cast_zero] at this
  rw [this]
  unfold acorr
  have h : ∀ t, a t * (starRingEnd ℂ) (a (t + 0)) = 1 := fun t => by
    rw [add_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
  rw [sum_congr rfl fun t _ => h t]
  simp

lemma norm_full_le (L : ℕ) (a b : ℕ → ℂ) (δ : ℝ) (z : ℤ) (P : ℕ → Prop)
    (hab : ∀ τ, P τ → τ < L → ‖acorr L a b τ‖ ≤ δ) (hba : ∀ τ, P τ → τ < L → ‖acorr L b a τ‖ ≤ δ)
    (hz : z.natAbs < L) (hP : P z.natAbs) : ‖full L a b z‖ ≤ δ := by
  rcases Int.natAbs_eq z with h | h
  · rw [h, full_nat]; exact hab _ hP hz
  · rw [h, full_neg, Complex.norm_conj, full_nat]; exact hba _ hP hz

/-- Welch's bound for a pair, in the form `√L / 2 ≤ δ`. -/
theorem welch_pair (L : ℕ) (hL : 1 ≤ L) (a b : ℕ → ℂ) (ha : ∀ t, ‖a t‖ = 1)
    (hb : ∀ t, ‖b t‖ = 1) (δ : ℝ) (h : pairBounded L a b δ) :
    (L : ℝ) ^ 2 ≤ δ ^ 2 * (4 * L - 3) := by
  obtain ⟨haa, hbb, hab, hba⟩ := h
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hab 0 (by omega))
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set I := Ioo (-(L : ℤ)) (L : ℤ) with hI
  have hcard : (I.card : ℝ) = 2 * L - 1 := by
    rw [hI, Int.card_Ioo]
    have : ((L : ℤ) - -(L : ℤ) - 1).toNat = 2 * L - 1 := by omega
    rw [this, Nat.cast_sub (by omega)]; push_cast; ring
  have hmem0 : (0 : ℤ) ∈ I := by rw [hI, mem_Ioo]; omega
  have hcard' : ((I.erase 0).card : ℝ) = 2 * L - 2 := by
    rw [card_erase_of_mem hmem0, Nat.cast_sub (card_pos.2 ⟨0, hmem0⟩), hcard]; push_cast; ring
  have habs : ∀ z ∈ I, z.natAbs < L := fun z hz => by rw [hI, mem_Ioo] at hz; omega
  have hleft : ‖∑ z ∈ I, full L a b z * (starRingEnd ℂ) (full L a b z)‖ ≤ (2 * L - 1) * δ ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ z ∈ I, ‖full L a b z * (starRingEnd ℂ) (full L a b z)‖ ≤ δ ^ 2 := fun z hz => by
      have h1 := norm_full_le L a b δ z (fun _ => True) (fun τ _ h => hab τ h)
        (fun τ _ h => hba τ h) (habs z hz) trivial
      rw [norm_mul, Complex.norm_conj, sq]
      exact mul_le_mul h1 h1 (norm_nonneg _) hδ
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul, hcard]
  rw [energy, ← add_sum_erase I _ hmem0, full_zero L a ha, full_zero L b hb] at hleft
  have hrest : ‖∑ z ∈ I.erase 0, full L a a z * (starRingEnd ℂ) (full L b b z)‖
      ≤ (2 * L - 2) * δ ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ z ∈ I.erase 0, ‖full L a a z * (starRingEnd ℂ) (full L b b z)‖ ≤ δ ^ 2 := by
      intro z hz
      have hz0 : 1 ≤ z.natAbs := by have := ne_of_mem_erase hz; omega
      have h1 := norm_full_le L a a δ z (fun τ => 1 ≤ τ) haa haa (habs z (mem_of_mem_erase hz)) hz0
      have h2 := norm_full_le L b b δ z (fun τ => 1 ≤ τ) hbb hbb (habs z (mem_of_mem_erase hz)) hz0
      rw [norm_mul, Complex.norm_conj, sq]
      exact mul_le_mul h1 h2 (norm_nonneg _) hδ
    refine (sum_le_sum this).trans ?_
    rw [sum_const, nsmul_eq_mul, hcard']
  have hLL : ‖(L : ℂ) * (starRingEnd ℂ) (L : ℂ)‖ = (L : ℝ) ^ 2 := by
    rw [norm_mul, Complex.norm_conj, Complex.norm_natCast, sq]
  have htri : (L : ℝ) ^ 2 ≤ (2 * L - 1) * δ ^ 2 + (2 * L - 2) * δ ^ 2 := by
    have h1 := norm_sub_le ((L : ℂ) * (starRingEnd ℂ) (L : ℂ)
      + ∑ z ∈ I.erase 0, full L a a z * (starRingEnd ℂ) (full L b b z))
      (∑ z ∈ I.erase 0, full L a a z * (starRingEnd ℂ) (full L b b z))
    rw [add_sub_cancel_right, hLL] at h1
    linarith
  linarith

theorem welch_sqrt (L : ℕ) (hL : 1 ≤ L) (a b : ℕ → ℂ) (ha : ∀ t, ‖a t‖ = 1)
    (hb : ∀ t, ‖b t‖ = 1) (δ : ℝ) (h : pairBounded L a b δ) : √(L : ℝ) / 2 ≤ δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (h.2.2.1 0 (by omega))
  have h1 := welch_pair L hL a b ha hb δ h
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h2 : (L : ℝ) ≤ (2 * δ) ^ 2 := by
    have : (L : ℝ) * L ≤ (2 * δ) ^ 2 * L := by nlinarith [sq_nonneg δ]
    exact le_of_mul_le_mul_right this hL0
  have := Real.sqrt_le_sqrt h2
  rw [Real.sqrt_sq (by linarith)] at this
  linarith

/-! ### McEliece's problem for polyphase sequences -/

/-- `S` is a set of `K` unimodular sequences of length `L` all of whose nontrivial aperiodic auto-
and cross-correlations have magnitude at most `δ`.  Negative shifts are covered by exchanging
`i` and `j`. -/
structure IsFamily (K L : ℕ) (S : Fin K → ℕ → ℂ) (δ : ℝ) : Prop where
  unimodular : ∀ i t, ‖S i t‖ = 1
  auto : ∀ i τ, 1 ≤ τ → τ < L → ‖acorr L (S i) (S i) τ‖ ≤ δ
  cross : ∀ i j, i ≠ j → ∀ τ, τ < L → ‖acorr L (S i) (S j) τ‖ ≤ δ

/-- The minimax aperiodic correlation of `K` sequences of length `L` over the alphabet `Q`. -/
noncomputable def minimax (Q : Set ℂ) (K L : ℕ) : ℝ :=
  sInf {δ | ∃ S : Fin K → ℕ → ℂ, (∀ i t, S i t ∈ Q) ∧ IsFamily K L S δ}

/-- The polyphase alphabet: all complex roots of unity. -/
def roots : Set ℂ := {z | ∃ n : ℕ, 1 ≤ n ∧ z ^ n = 1}

/-- The unit circle. -/
def circle : Set ℂ := {z | ‖z‖ = 1}

/-- Explicit families for every number `K` of sequences and every length `L`. -/
theorem explicit_family (K L : ℕ) (hL : 1 ≤ L) :
    (∀ (i : Fin K) t, chirp L (i + 1) t ^ (2 * (i + 1) * L) = 1) ∧
    (∀ (i : Fin K) τ, 1 ≤ τ → τ < L →
      ‖acorr L (chirp L (i + 1)) (chirp L (i + 1)) τ‖ ≤ √((K : ℝ) * L)) ∧
    (∀ i j : Fin K, i ≠ j → ∀ τ,
      ‖acorr L (chirp L (i + 1)) (chirp L (j + 1)) τ‖ ≤ 110 * (K : ℝ) ^ 2 * √L) := by
  refine ⟨fun i t => chirp_pow L (i + 1) hL (by omega) t, fun i τ h1 h2 => ?_, fun i j hij τ => ?_⟩
  · refine (auto_bound L (i + 1) τ (by omega) h1 h2).trans (Real.sqrt_le_sqrt ?_)
    have : ((i + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast i.isLt
    exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
  · have hne : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    exact cross_bound K L (i + 1) (j + 1) τ hL (by omega) (by omega) (by omega) i.isLt j.isLt

theorem isFamily_chirp (K L : ℕ) (hL : 1 ≤ L) :
    IsFamily K L (fun i => chirp L (i + 1)) (110 * (K : ℝ) ^ 2 * √L) := by
  obtain ⟨-, h2, h3⟩ := explicit_family K L hL
  refine ⟨fun i t => norm_chirp _ _ _, fun i τ ha hb => (h2 i τ ha hb).trans ?_,
    fun i j hij τ _ => h3 i j hij τ⟩
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt : 0 < K)
  rw [Real.sqrt_mul (by linarith)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by positivity)]
  have h1 : (K : ℝ) ≤ (K : ℝ) ^ 4 := le_self_pow₀ hK (by norm_num)
  have h4 : (110 * (K : ℝ) ^ 2) ^ 2 = 12100 * (K : ℝ) ^ 4 := by ring
  have h5 : 0 ≤ (K : ℝ) ^ 4 := by positivity
  linarith

theorem family_lower (K L : ℕ) (hK : 2 ≤ K) (hL : 1 ≤ L) (S : Fin K → ℕ → ℂ) (δ : ℝ)
    (h : IsFamily K L S δ) : √(L : ℝ) / 2 ≤ δ := by
  have hne : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ := by simp
  exact welch_sqrt L hL _ _ (h.unimodular ⟨0, by omega⟩) (h.unimodular ⟨1, by omega⟩) δ
    ⟨h.auto _, h.auto _, h.cross _ _ hne, h.cross _ _ hne.symm⟩

/-- The order of the minimax aperiodic correlation, for every `K ≥ 2` and every length `L ≥ 1`,
over any alphabet that contains the roots of unity. -/
theorem minimax_order (Q : Set ℂ) (hQ : roots ⊆ Q) (K L : ℕ) (hK : 2 ≤ K) (hL : 1 ≤ L) :
    √(L : ℝ) / 2 ≤ minimax Q K L ∧ minimax Q K L ≤ 110 * (K : ℝ) ^ 2 * √L := by
  have hmem : 110 * (K : ℝ) ^ 2 * √L ∈
      {δ | ∃ S : Fin K → ℕ → ℂ, (∀ i t, S i t ∈ Q) ∧ IsFamily K L S δ} := by
    refine ⟨fun i => chirp L (i + 1), fun i t => hQ ⟨2 * (i + 1) * L, ?_, ?_⟩,
      isFamily_chirp K L hL⟩
    · exact Nat.mul_pos (by omega) (by omega)
    · exact (explicit_family K L hL).1 i t
  constructor
  · refine le_csInf ⟨_, hmem⟩ ?_
    rintro δ ⟨S, -, hS⟩
    exact family_lower K L hK hL S δ hS
  · refine csInf_le ⟨√(L : ℝ) / 2, ?_⟩ hmem
    rintro δ ⟨S, -, hS⟩
    exact family_lower K L hK hL S δ hS

/-- For every fixed `K ≥ 2`, the minimax aperiodic correlation of `K` polyphase sequences of
length `L` has order exactly `√L` as `L → ∞` through all integers. -/
theorem minimax_isTheta_polyphase (K : ℕ) (hK : 2 ≤ K) :
    (fun L : ℕ => minimax roots K L) =Θ[Filter.atTop] (fun L : ℕ => √(L : ℝ)) := by
  constructor
  · refine Asymptotics.IsBigO.of_bound (110 * (K : ℝ) ^ 2) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    obtain ⟨h1, h2⟩ := minimax_order roots subset_rfl K L hK hL
    rw [Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ √L / 2).trans h1),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact h2
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    obtain ⟨h1, h2⟩ := minimax_order roots subset_rfl K L hK hL
    rw [Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ √L / 2).trans h1),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    linarith

/-- The same for arbitrary unimodular complex sequences. -/
theorem minimax_isTheta_unimodular (K : ℕ) (hK : 2 ≤ K) :
    (fun L : ℕ => minimax circle K L) =Θ[Filter.atTop] (fun L : ℕ => √(L : ℝ)) := by
  have hQ : roots ⊆ circle := by
    rintro z ⟨n, hn, hz⟩
    have h : ‖z‖ ^ n = 1 := by rw [← norm_pow, hz, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by omega)).1 h
  constructor
  · refine Asymptotics.IsBigO.of_bound (110 * (K : ℝ) ^ 2) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    obtain ⟨h1, h2⟩ := minimax_order circle hQ K L hK hL
    rw [Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ √L / 2).trans h1),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact h2
  · refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    obtain ⟨h1, h2⟩ := minimax_order circle hQ K L hK hL
    rw [Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ √L / 2).trans h1),
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    linarith

end MinimaxAperiodic
