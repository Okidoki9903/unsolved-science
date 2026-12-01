import Mathlib

/-!
# FORM-20707: two inequalities of Bagul and Chesneau (open problems), proved by Shinde, Chesneau, Darkunde

Source: R. Shinde, C. Chesneau, N. Darkunde, "Solutions of two open problems on inequalities involving
trigonometric and hyperbolic functions", CUBO 26(3) (2024), 431-442, Theorems 3.1 and 3.2.
-/

open Real

namespace Form20707

/-- Generic step: if `g 0 = 0` and `g' > 0` on `(0, b)`, then `g > 0` on `(0, b]`. -/
lemma pos_of_deriv_pos (g g' : ℝ → ℝ) (b : ℝ) (hg : ∀ x, HasDerivAt g (g' x) x)
    (h0 : g 0 = 0) (h : ∀ x, 0 < x → x < b → 0 < g' x) :
    ∀ x, 0 < x → x ≤ b → 0 < g x := by
  intro x hx hxb
  have hcont : ContinuousOn g (Set.Icc 0 b) := fun y _ => (hg y).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn g (Set.Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 b) hcont
    intro y hy
    rw [interior_Icc] at hy
    rw [(hg y).deriv]
    exact h y hy.1 hy.2
  have := hmono (Set.mem_Icc.2 ⟨le_refl 0, by linarith⟩) (Set.mem_Icc.2 ⟨hx.le, hxb⟩) hx
  rw [h0] at this
  exact this

/-! ### Hyperbolic inequality (open problem (4) of Bagul-Chesneau, Theorem 3.1) -/

/-- `f(x) = sinh (p x) + p² sinh x - p x - p² x cosh x`. -/
noncomputable def fH (p x : ℝ) : ℝ :=
  sinh (p * x) + p ^ 2 * sinh x - p * x - p ^ 2 * x * cosh x

/-- `f'(x) = p cosh (p x) - p - p² x sinh x`. -/
noncomputable def fH1 (p x : ℝ) : ℝ := p * cosh (p * x) - p - p ^ 2 * x * sinh x

/-- `f''(x) = p² (sinh (p x) - sinh x - x cosh x)`. -/
noncomputable def fH2 (p x : ℝ) : ℝ := p ^ 2 * (sinh (p * x) - sinh x - x * cosh x)

lemma hasDerivAt_fH (p x : ℝ) : HasDerivAt (fH p) (fH1 p x) x := by
  have hl : HasDerivAt (fun y : ℝ => p * y) p x := by
    simpa using (hasDerivAt_id x).const_mul p
  have hq : HasDerivAt (fun y : ℝ => p ^ 2 * y) (p ^ 2) x := by
    simpa using (hasDerivAt_id x).const_mul (p ^ 2)
  have h1 : HasDerivAt (fun y : ℝ => sinh (p * y)) (cosh (p * x) * p) x := hl.sinh
  have h2 : HasDerivAt (fun y : ℝ => p ^ 2 * sinh y) (p ^ 2 * cosh x) x :=
    (Real.hasDerivAt_sinh x).const_mul (p ^ 2)
  have h4 : HasDerivAt (fun y : ℝ => p ^ 2 * y * cosh y)
      (p ^ 2 * cosh x + p ^ 2 * sinh x * x) x := by
    have := hq.mul (Real.hasDerivAt_cosh x)
    exact this.congr_deriv (by ring)
  have := ((h1.add h2).sub hl).sub h4
  exact this.congr_deriv (by unfold fH1; ring)

lemma hasDerivAt_fH1 (p x : ℝ) : HasDerivAt (fH1 p) (fH2 p x) x := by
  have hl : HasDerivAt (fun y : ℝ => p * y) p x := by
    simpa using (hasDerivAt_id x).const_mul p
  have hq : HasDerivAt (fun y : ℝ => p ^ 2 * y) (p ^ 2) x := by
    simpa using (hasDerivAt_id x).const_mul (p ^ 2)
  have h1 : HasDerivAt (fun y : ℝ => p * cosh (p * y)) (p * (sinh (p * x) * p)) x :=
    hl.cosh.const_mul p
  have h3 : HasDerivAt (fun _ : ℝ => p) 0 x := hasDerivAt_const x p
  have h4 : HasDerivAt (fun y : ℝ => p ^ 2 * y * sinh y)
      (p ^ 2 * sinh x + p ^ 2 * cosh x * x) x := by
    have := hq.mul (Real.hasDerivAt_sinh x)
    exact this.congr_deriv (by ring)
  have := (h1.sub h3).sub h4
  exact this.congr_deriv (by unfold fH2; ring)

lemma fH2_pos (p x : ℝ) (hp : 2 ≤ p) (hx : 0 < x) : 0 < fH2 p x := by
  unfold fH2
  have hsinh : sinh (2 * x) ≤ sinh (p * x) := by
    rw [Real.sinh_le_sinh]
    nlinarith
  have h2x : sinh (2 * x) = 2 * sinh x * cosh x := Real.sinh_two_mul x
  have hs : x < sinh x := Real.self_lt_sinh_iff.2 hx
  have hc : 1 < cosh x := Real.one_lt_cosh.2 hx.ne'
  have hs0 : 0 < sinh x := by linarith
  have hc0 : 0 < cosh x := by linarith
  have key : 0 < sinh (p * x) - sinh x - x * cosh x := by
    have e : 2 * sinh x * cosh x - sinh x - x * cosh x
        = sinh x * (cosh x - 1) + cosh x * (sinh x - x) := by ring
    have : 0 < sinh x * (cosh x - 1) + cosh x * (sinh x - x) := by
      have a1 : 0 < sinh x * (cosh x - 1) := mul_pos hs0 (by linarith)
      have a2 : 0 < cosh x * (sinh x - x) := mul_pos hc0 (by linarith)
      linarith
    linarith
  have hp2 : 0 < p ^ 2 := by positivity
  exact mul_pos hp2 key

lemma fH_zero (p : ℝ) : fH p 0 = 0 := by
  simp [fH]

lemma fH1_zero (p : ℝ) : fH1 p 0 = 0 := by
  simp [fH1]

lemma fH_pos (p x : ℝ) (hp : 2 ≤ p) (hx : 0 < x) : 0 < fH p x := by
  -- first `f'` is positive on `(0, ∞)`, then `f`
  have h1 : ∀ y, 0 < y → 0 < fH1 p y := by
    intro y hy
    exact pos_of_deriv_pos (fH1 p) (fH2 p) y (hasDerivAt_fH1 p) (fH1_zero p)
      (fun z hz _ => fH2_pos p z hp hz) y hy le_rfl
  exact pos_of_deriv_pos (fH p) (fH1 p) x (hasDerivAt_fH p) (fH_zero p)
    (fun z hz _ => h1 z hz) x hx le_rfl

/-- Shinde-Chesneau-Darkunde, Theorem 3.1 (for `x > 0`), extended to `x ≠ 0` by evenness:
for `x ≠ 0` and `p ≥ 2`, `sinh (p x) / (p x) + p * (sinh x / x) > 1 + p * cosh x`. -/
theorem hyperbolic_inequality (p x : ℝ) (hp : 2 ≤ p) (hx : x ≠ 0) :
    1 + p * cosh x < sinh (p * x) / (p * x) + p * (sinh x / x) := by
  have hp0 : 0 < p := by linarith
  have hpos : ∀ y : ℝ, 0 < y →
      1 + p * cosh y < sinh (p * y) / (p * y) + p * (sinh y / y) := by
    intro y hy
    have hf := fH_pos p y hp hy
    have hpy : 0 < p * y := mul_pos hp0 hy
    have e : sinh (p * y) / (p * y) + p * (sinh y / y)
        = (sinh (p * y) + p ^ 2 * sinh y) / (p * y) := by
      field_simp
    rw [e, lt_div_iff₀ hpy]
    unfold fH at hf
    nlinarith
  rcases lt_or_gt_of_ne hx with hneg | hposx
  · have h := hpos (-x) (by linarith)
    have e1 : sinh (p * -x) / (p * -x) = sinh (p * x) / (p * x) := by
      rw [mul_neg, Real.sinh_neg, neg_div_neg_eq]
    have e2 : sinh (-x) / (-x) = sinh x / x := by
      rw [Real.sinh_neg, neg_div_neg_eq]
    rw [e1, e2, Real.cosh_neg] at h
    exact h
  · exact hpos x hposx

/-! ### Trigonometric inequality (open problem (2) of Bagul-Chesneau, Theorem 3.2) -/

/-- `g(x) = sin (p x) + p² sin x - p x - p² x cos x`. -/
noncomputable def fT (p x : ℝ) : ℝ :=
  sin (p * x) + p ^ 2 * sin x - p * x - p ^ 2 * x * cos x

/-- `g'(x) = p cos (p x) - p + p² x sin x`. -/
noncomputable def fT1 (p x : ℝ) : ℝ := p * cos (p * x) - p + p ^ 2 * x * sin x

/-- `g''(x) = p² (sin x + x cos x - sin (p x))`. -/
noncomputable def fT2 (p x : ℝ) : ℝ := p ^ 2 * (sin x + x * cos x - sin (p * x))

lemma hasDerivAt_fT (p x : ℝ) : HasDerivAt (fT p) (fT1 p x) x := by
  have hl : HasDerivAt (fun y : ℝ => p * y) p x := by
    simpa using (hasDerivAt_id x).const_mul p
  have hq : HasDerivAt (fun y : ℝ => p ^ 2 * y) (p ^ 2) x := by
    simpa using (hasDerivAt_id x).const_mul (p ^ 2)
  have h1 : HasDerivAt (fun y : ℝ => sin (p * y)) (cos (p * x) * p) x := hl.sin
  have h2 : HasDerivAt (fun y : ℝ => p ^ 2 * sin y) (p ^ 2 * cos x) x :=
    (Real.hasDerivAt_sin x).const_mul (p ^ 2)
  have h4 : HasDerivAt (fun y : ℝ => p ^ 2 * y * cos y)
      (p ^ 2 * cos x + p ^ 2 * (-sin x) * x) x := by
    have := hq.mul (Real.hasDerivAt_cos x)
    exact this.congr_deriv (by ring)
  have := ((h1.add h2).sub hl).sub h4
  exact this.congr_deriv (by unfold fT1; ring)

lemma hasDerivAt_fT1 (p x : ℝ) : HasDerivAt (fT1 p) (fT2 p x) x := by
  have hl : HasDerivAt (fun y : ℝ => p * y) p x := by
    simpa using (hasDerivAt_id x).const_mul p
  have hq : HasDerivAt (fun y : ℝ => p ^ 2 * y) (p ^ 2) x := by
    simpa using (hasDerivAt_id x).const_mul (p ^ 2)
  have h1 : HasDerivAt (fun y : ℝ => p * cos (p * y)) (p * (-sin (p * x) * p)) x :=
    hl.cos.const_mul p
  have h3 : HasDerivAt (fun _ : ℝ => p) 0 x := hasDerivAt_const x p
  have h4 : HasDerivAt (fun y : ℝ => p ^ 2 * y * sin y)
      (p ^ 2 * sin x + p ^ 2 * cos x * x) x := by
    have := hq.mul (Real.hasDerivAt_sin x)
    exact this.congr_deriv (by ring)
  have := (h1.sub h3).add h4
  exact this.congr_deriv (by unfold fT2; ring)

lemma fT2_pos (p x : ℝ) (hp0 : 0 < p) (hp : p ≤ 2) (hx : 0 < x) (hx2 : x < π / 2) :
    0 < fT2 p x := by
  unfold fT2
  have hsin : 0 < sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hcos : 0 < cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx2⟩
  have hsplit : sin (p * x) = cos ((p - 1) * x) * sin x + sin ((p - 1) * x) * cos x := by
    have : p * x = (p - 1) * x + x := by ring
    rw [this, Real.sin_add]
    ring
  have hA : 0 ≤ 1 - cos ((p - 1) * x) := by linarith [Real.cos_le_one ((p - 1) * x)]
  have hB : 0 < x - sin ((p - 1) * x) := by
    by_cases hle : (p - 1) * x ≤ 0
    · have : sin ((p - 1) * x) ≤ 0 := by
        apply Real.sin_nonpos_of_nonpos_of_neg_pi_le hle
        nlinarith [Real.pi_pos]
      linarith
    · have hpos : 0 < (p - 1) * x := lt_of_not_ge hle
      have h1 : sin ((p - 1) * x) < (p - 1) * x := Real.sin_lt hpos
      nlinarith
  have hcomb : 0 < (1 - cos ((p - 1) * x)) * sin x + (x - sin ((p - 1) * x)) * cos x := by
    have a1 : 0 ≤ (1 - cos ((p - 1) * x)) * sin x := mul_nonneg hA hsin.le
    have a2 : 0 < (x - sin ((p - 1) * x)) * cos x := mul_pos hB hcos
    linarith
  have e : sin x + x * cos x - sin (p * x)
      = (1 - cos ((p - 1) * x)) * sin x + (x - sin ((p - 1) * x)) * cos x := by
    rw [hsplit]
    ring
  rw [e]
  exact mul_pos (by positivity) hcomb

lemma fT_zero (p : ℝ) : fT p 0 = 0 := by
  simp [fT]

lemma fT1_zero (p : ℝ) : fT1 p 0 = 0 := by
  simp [fT1]

lemma fT_pos (p x : ℝ) (hp0 : 0 < p) (hp : p ≤ 2) (hx : 0 < x) (hx2 : x < π / 2) :
    0 < fT p x := by
  have h1 : ∀ y, 0 < y → y ≤ π / 2 → 0 < fT1 p y :=
    pos_of_deriv_pos (fT1 p) (fT2 p) (π / 2) (hasDerivAt_fT1 p) (fT1_zero p)
      (fun z hz hz2 => fT2_pos p z hp0 hp hz hz2)
  exact pos_of_deriv_pos (fT p) (fT1 p) (π / 2) (hasDerivAt_fT p) (fT_zero p)
    (fun z hz hz2 => h1 z hz hz2.le) x hx hx2.le

/-- Shinde-Chesneau-Darkunde, Theorem 3.2: for `x ∈ (0, π/2)` and `p ∈ (0, 2]`,
`sin (p x) / (p x) + p * (sin x / x) > 1 + p * cos x`. -/
theorem trigonometric_inequality (p x : ℝ) (hp0 : 0 < p) (hp : p ≤ 2) (hx : 0 < x)
    (hx2 : x < π / 2) :
    1 + p * cos x < sin (p * x) / (p * x) + p * (sin x / x) := by
  have hf := fT_pos p x hp0 hp hx hx2
  have hpx : 0 < p * x := mul_pos hp0 hx
  have e : sin (p * x) / (p * x) + p * (sin x / x)
      = (sin (p * x) + p ^ 2 * sin x) / (p * x) := by
    field_simp
  rw [e, lt_div_iff₀ hpx]
  unfold fT at hf
  nlinarith

/-! ### Checked instances: the hypotheses of both theorems can hold -/

/-- Hypotheses of the hyperbolic theorem hold e.g. for `p = 3`, `x = 1` and for `p = 2`, `x = -1`. -/
example : (2 : ℝ) ≤ 3 ∧ (1 : ℝ) ≠ 0 ∧
    1 + 3 * cosh 1 < sinh (3 * 1) / (3 * 1) + 3 * (sinh 1 / 1) :=
  ⟨by norm_num, one_ne_zero, hyperbolic_inequality 3 1 (by norm_num) one_ne_zero⟩

example : (2 : ℝ) ≤ 2 ∧ (-1 : ℝ) ≠ 0 ∧
    1 + 2 * cosh (-1) < sinh (2 * -1) / (2 * -1) + 2 * (sinh (-1) / -1) :=
  ⟨le_refl _, by norm_num, hyperbolic_inequality 2 (-1) (le_refl _) (by norm_num)⟩

/-- Hypotheses of the trigonometric theorem hold e.g. for `p = 1`, `x = 1` (since `1 < π/2`)
and for `p = 2`, `x = 1`. -/
example : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < π / 2 ∧
    1 + 1 * cos 1 < sin (1 * 1) / (1 * 1) + 1 * (sin 1 / 1) := by
  have hpi : (1 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]
  exact ⟨one_pos, by norm_num, one_pos, hpi,
    trigonometric_inequality 1 1 one_pos (by norm_num) one_pos hpi⟩

example : (0 : ℝ) < 2 ∧ (2 : ℝ) ≤ 2 ∧ (0 : ℝ) < 1 ∧ (1 : ℝ) < π / 2 ∧
    1 + 2 * cos 1 < sin (2 * 1) / (2 * 1) + 2 * (sin 1 / 1) := by
  have hpi : (1 : ℝ) < π / 2 := by linarith [Real.pi_gt_three]
  exact ⟨two_pos, le_refl _, one_pos, hpi,
    trigonometric_inequality 2 1 two_pos (le_refl _) one_pos hpi⟩

end Form20707
