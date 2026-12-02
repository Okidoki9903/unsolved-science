import Mathlib

/-!
# What the constant ratio hypothesis can and cannot solve (SOC-20085)

The M/E_k/1 pointwise stationary fluid flow approximation (PSFFA) reads `x' = -μ(t) F(x) + λ(t)`, with
`F` the inverse of the stationary relation between the mean number in system `x` and the utilization `ρ`
(equations (1.8), (1.9) of doi:10.20944/preprints202401.2243.v1, same author as the source). The abstract of the source
(doi:10.36227/techrxiv.170792669.99660736/v1) announces "an exact solution by using a constant ratio `β`",
that is `λ(t) = β μ(t)`. This file shows how much of the titled problem this hypothesis covers.

* `F_PK`: the displayed `F` is the correct inverse of the Pollaczek-Khinchine relation, for every `k > 1`.
* `constant_ratio_monotone`: for a constant ratio every state variable is monotone in time.
* `exists_nonmonotone_stable`: for every `k > 1` there are rates, continuous and positive with utilization in
  `(0,1)` at all times, having a state variable that is not monotone, and which no constant ratio and no
  nonnegative service rate reproduces.
* `constant_ratio_first_integral`: the elementary separation of variables available for a constant ratio.
-/

open Set

namespace PSFFA

/-- Stationary mean number in the M/E_k/1 system as a function of the utilization (Pollaczek-Khinchine). -/
noncomputable def PK (k r : ℝ) : ℝ := r + r ^ 2 * (1 + 1 / k) / (2 * (1 - r))

/-- The function `G₁⁻¹` of the source. -/
noncomputable def F (k x : ℝ) : ℝ :=
  (k * (x + 1) - Real.sqrt (k ^ 2 * x ^ 2 + 2 * k * x + k ^ 2)) / (k - 1)

/-- `x` is a state variable for the rates `lam`, `mu` on `[0, ∞)`. -/
def IsState (k : ℝ) (lam mu x : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivAt x (-(mu t) * F k (x t) + lam t) t

/-- The displayed `G₁⁻¹` inverts the Pollaczek-Khinchine relation. -/
theorem F_PK {k r : ℝ} (hk : 1 < k) (hr0 : 0 ≤ r) (hr1 : r < 1) : F k (PK k r) = r := by
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 : (0 : ℝ) < 1 - r := by linarith
  have hx : 0 ≤ PK k r := by unfold PK; positivity
  have key : k ^ 2 * (PK k r) ^ 2 + 2 * k * PK k r + k ^ 2
      = (k * (PK k r + 1) - (k - 1) * r) ^ 2 := by
    unfold PK; field_simp; ring
  have hge : 0 ≤ k * (PK k r + 1) - (k - 1) * r := by nlinarith [mul_nonneg hk0.le hx]
  unfold F
  rw [key, Real.sqrt_sq hge]
  have : k - 1 ≠ 0 := by linarith
  field_simp
  ring

lemma disc_pos {k : ℝ} (hk : 1 < k) (x : ℝ) : (k * x + 1) ^ 2 < k ^ 2 * x ^ 2 + 2 * k * x + k ^ 2 := by
  nlinarith

lemma disc_pos' {k : ℝ} (hk : 1 < k) (x : ℝ) : 0 < k ^ 2 * x ^ 2 + 2 * k * x + k ^ 2 :=
  lt_of_le_of_lt (sq_nonneg _) (disc_pos hk x)

lemma abs_lt_sqrt {k : ℝ} (hk : 1 < k) (x : ℝ) :
    k * x + 1 < Real.sqrt (k ^ 2 * x ^ 2 + 2 * k * x + k ^ 2) := by
  apply lt_of_le_of_lt (le_abs_self _)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (disc_pos hk x)

lemma hasDerivAt_F {k : ℝ} (hk : 1 < k) (x : ℝ) :
    HasDerivAt (F k) ((k - k * (k * x + 1) / Real.sqrt (k ^ 2 * x ^ 2 + 2 * k * x + k ^ 2)) / (k - 1)) x := by
  have hd := disc_pos' hk x
  have h1 : HasDerivAt (fun x : ℝ => k ^ 2 * x ^ 2 + 2 * k * x + k ^ 2) (k ^ 2 * (2 * x) + 2 * k) x := by
    have a := ((hasDerivAt_pow 2 x).const_mul (k ^ 2)).add ((hasDerivAt_id' x).const_mul (2 * k))
    have b := a.add_const (k ^ 2)
    have e : k ^ 2 * (((2 : ℕ) : ℝ) * x ^ (2 - 1)) + 2 * k * 1 = k ^ 2 * (2 * x) + 2 * k := by norm_num
    rw [e] at b
    exact b
  have h2 := h1.sqrt hd.ne'
  have h3 : HasDerivAt (fun x : ℝ => k * (x + 1)) (k * 1) x :=
    ((hasDerivAt_id' x).add_const (1 : ℝ)).const_mul k
  have h4 := (h3.sub h2).div_const (k - 1)
  have e : (k * 1 - (k ^ 2 * (2 * x) + 2 * k) / (2 * Real.sqrt (k ^ 2 * x ^ 2 + 2 * k * x + k ^ 2))) / (k - 1)
      = (k - k * (k * x + 1) / Real.sqrt (k ^ 2 * x ^ 2 + 2 * k * x + k ^ 2)) / (k - 1) := by
    rw [show k ^ 2 * (2 * x) + 2 * k = 2 * (k * (k * x + 1)) by ring, mul_div_mul_left _ _ two_ne_zero, mul_one]
  rw [e] at h4
  exact h4

theorem F_strictMono {k : ℝ} (hk : 1 < k) : StrictMono (F k) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(hasDerivAt_F hk x).deriv]
  have hs : 0 < Real.sqrt (k ^ 2 * x ^ 2 + 2 * k * x + k ^ 2) := Real.sqrt_pos.mpr (disc_pos' hk x)
  have h1 := abs_lt_sqrt hk x
  have hk0 : (0 : ℝ) < k := by linarith
  have : k * (k * x + 1) / Real.sqrt (k ^ 2 * x ^ 2 + 2 * k * x + k ^ 2) < k := by
    rw [div_lt_iff₀ hs]
    exact mul_lt_mul_of_pos_left h1 hk0
  apply div_pos <;> linarith

lemma F_continuous {k : ℝ} (hk : 1 < k) : Continuous (F k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_F hk x).continuousAt

theorem F_lt_one {k : ℝ} (hk : 1 < k) (x : ℝ) : F k x < 1 := by
  unfold F
  rw [div_lt_one (by linarith)]
  have := abs_lt_sqrt hk x
  linarith

theorem F_pos {k x : ℝ} (hk : 1 < k) (hx : 0 < x) : 0 < F k x := by
  have h0 : F k 0 = 0 := by
    unfold F
    have : Real.sqrt (k ^ 2 * 0 ^ 2 + 2 * k * 0 + k ^ 2) = k := by
      rw [show k ^ 2 * (0 : ℝ) ^ 2 + 2 * k * 0 + k ^ 2 = k ^ 2 by ring]
      exact Real.sqrt_sq (by linarith)
    rw [this]; simp
  have := F_strictMono hk hx
  rwa [h0] at this

/-- Forward invariance of `β ≤ F(x)`: no Lipschitz or uniqueness argument is needed. -/
lemma forward_ge {k β : ℝ} (hk : 1 < k) {mu x : ℝ → ℝ} (hmu : ∀ t, 0 ≤ t → 0 ≤ mu t)
    (hx : IsState k (fun t => β * mu t) mu x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : β ≤ F k (x a)) : β ≤ F k (x b) := by
  by_contra hcon
  push Not at hcon
  have hcont : ContinuousOn x (Icc a b) := fun t ht =>
    (hx t (ha.trans ht.1)).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun t => F k (x t)) (Icc a b) := (F_continuous hk).comp_continuousOn hcont
  let S : Set ℝ := Icc a b ∩ (fun t => F k (x t)) ⁻¹' Ici β
  have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hSne : S.Nonempty := ⟨a, ⟨le_refl a, hab⟩, h⟩
  have hSb : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  have hs : sSup S ∈ S := hSc.csSup_mem hSne hSb
  set s := sSup S with hsdef
  have hsab : s ∈ Icc a b := hs.1
  have hmono : MonotoneOn x (Icc s b) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s b)
      (f' := fun t => -(mu t) * F k (x t) + β * mu t)
    · exact hcont.mono (Icc_subset_Icc_left hsab.1)
    · intro t ht
      exact (hx t (ha.trans (hsab.1.trans (interior_subset ht).1))).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlt : F k (x t) < β := by
        by_contra hge
        push Not at hge
        have : t ∈ S := ⟨⟨hsab.1.trans ht.1.le, ht.2.le⟩, hge⟩
        exact absurd (le_csSup hSb this) (not_le.mpr ht.1)
      have := hmu t (ha.trans (hsab.1.trans ht.1.le))
      nlinarith
  have h1 := hmono ⟨le_refl s, hsab.2⟩ ⟨hsab.2, le_refl b⟩ hsab.2
  have h2 := (F_strictMono hk).monotone h1
  have h3 : β ≤ F k (x s) := hs.2
  linarith

/-- Forward invariance of `F(x) ≤ β`. -/
lemma forward_le {k β : ℝ} (hk : 1 < k) {mu x : ℝ → ℝ} (hmu : ∀ t, 0 ≤ t → 0 ≤ mu t)
    (hx : IsState k (fun t => β * mu t) mu x) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h : F k (x a) ≤ β) : F k (x b) ≤ β := by
  by_contra hcon
  push Not at hcon
  have hcont : ContinuousOn x (Icc a b) := fun t ht =>
    (hx t (ha.trans ht.1)).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun t => F k (x t)) (Icc a b) := (F_continuous hk).comp_continuousOn hcont
  let S : Set ℝ := Icc a b ∩ (fun t => F k (x t)) ⁻¹' Iic β
  have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨a, ⟨le_refl a, hab⟩, h⟩
  have hSb : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  have hs : sSup S ∈ S := hSc.csSup_mem hSne hSb
  set s := sSup S with hsdef
  have hsab : s ∈ Icc a b := hs.1
  have hanti : AntitoneOn x (Icc s b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s b)
      (f' := fun t => -(mu t) * F k (x t) + β * mu t)
    · exact hcont.mono (Icc_subset_Icc_left hsab.1)
    · intro t ht
      exact (hx t (ha.trans (hsab.1.trans (interior_subset ht).1))).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hlt : β < F k (x t) := by
        by_contra hge
        push Not at hge
        have : t ∈ S := ⟨⟨hsab.1.trans ht.1.le, ht.2.le⟩, hge⟩
        exact absurd (le_csSup hSb this) (not_le.mpr ht.1)
      have := hmu t (ha.trans (hsab.1.trans ht.1.le))
      nlinarith
  have h1 := hanti ⟨le_refl s, hsab.2⟩ ⟨hsab.2, le_refl b⟩ hsab.2
  have h2 := (F_strictMono hk).monotone h1
  have h3 : F k (x s) ≤ β := hs.2
  linarith

/-- **Constant ratio forces monotonicity.** If `λ = β μ` with `μ ≥ 0` (no continuity assumed), then every
state variable is nondecreasing or nonincreasing on `[0, ∞)`, for every real `β`. -/
theorem constant_ratio_monotone {k β : ℝ} (hk : 1 < k) {mu x : ℝ → ℝ} (hmu : ∀ t, 0 ≤ t → 0 ≤ mu t)
    (hx : IsState k (fun t => β * mu t) mu x) : MonotoneOn x (Ici 0) ∨ AntitoneOn x (Ici 0) := by
  have hcont : ContinuousOn x (Ici 0) := fun t ht => (hx t ht).continuousAt.continuousWithinAt
  by_cases hex : ∃ t, 0 ≤ t ∧ β < F k (x t)
  · obtain ⟨t0, ht0, hlt⟩ := hex
    right
    have hall : ∀ t, 0 ≤ t → β ≤ F k (x t) := by
      intro t ht
      rcases le_total t0 t with h | h
      · exact forward_ge hk hmu hx ht0 h hlt.le
      · by_contra hcon
        push Not at hcon
        exact absurd (forward_le hk hmu hx ht h hcon.le) (not_le.mpr hlt)
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0) (f' := fun t => -(mu t) * F k (x t) + β * mu t)
      hcont
    · intro t ht; exact (hx t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have h0 : 0 ≤ t := interior_subset ht
      have h1 := hall t h0
      have h2 := hmu t h0
      nlinarith
  · push Not at hex
    left
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun t => -(mu t) * F k (x t) + β * mu t)
      hcont
    · intro t ht; exact (hx t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have h0 : 0 ≤ t := interior_subset ht
      have h1 := hex t h0
      have h2 := hmu t h0
      nlinarith

lemma sin_shift_not_monotone : ¬ (MonotoneOn (fun t : ℝ => 2 + Real.sin t) (Ici 0) ∨
    AntitoneOn (fun t : ℝ => 2 + Real.sin t) (Ici 0)) := by
  have hpi := Real.pi_pos
  rintro (h | h)
  · have := h (a := Real.pi / 2) (b := Real.pi) (by simp [hpi.le]; positivity) (by simp [hpi.le]) (by linarith)
    norm_num at this
  · have := h (a := 0) (b := Real.pi / 2) (by simp) (by simp [hpi.le]; positivity) (by linarith)
    norm_num at this

/-- **The titled problem is strictly larger.** For every `k > 1` there are a constant service rate and a
continuous arrival rate, with utilization in `(0,1)` at all times, and a positive state variable which is not a
state variable for any constant ratio `β` and any nonnegative service rate. -/
theorem exists_nonmonotone_stable {k : ℝ} (hk : 1 < k) :
    ∃ (M : ℝ) (lam x : ℝ → ℝ), 0 < M ∧ Continuous lam ∧ (∀ t, 0 < x t) ∧
      (∀ t, 0 < lam t / M ∧ lam t / M < 1) ∧ IsState k lam (fun _ => M) x ∧
      ∀ (β : ℝ) (mu : ℝ → ℝ), (∀ t, 0 ≤ t → 0 ≤ mu t) → ¬ IsState k (fun t => β * mu t) mu x := by
  set d := min (F k 1) (1 - F k 3) with hd
  have hdpos : 0 < d := lt_min (F_pos hk one_pos) (by linarith [F_lt_one hk 3])
  have hd1 : d ≤ F k 1 := min_le_left _ _
  have hd3 : d ≤ 1 - F k 3 := min_le_right _ _
  have hM : 0 < 2 / d := by positivity
  have hdM : d * (2 / d) = 2 := by field_simp
  have hmain : ∀ t, 0 < Real.cos t + 2 / d * F k (2 + Real.sin t) ∧
      Real.cos t + 2 / d * F k (2 + Real.sin t) < 2 / d := by
    intro t
    have hs1 := Real.neg_one_le_sin t
    have hs2 := Real.sin_le_one t
    have hc1 := Real.neg_one_le_cos t
    have hc2 := Real.cos_le_one t
    have hlo : d ≤ F k (2 + Real.sin t) :=
      hd1.trans ((F_strictMono hk).monotone (by linarith))
    have hhi : F k (2 + Real.sin t) ≤ 1 - d :=
      ((F_strictMono hk).monotone (by linarith : 2 + Real.sin t ≤ 3)).trans (by linarith)
    have e1 := mul_le_mul_of_nonneg_left hlo hM.le
    have e2 := mul_le_mul_of_nonneg_left hhi hM.le
    constructor <;> nlinarith
  have hcontF := F_continuous hk
  refine ⟨2 / d, fun t => Real.cos t + 2 / d * F k (2 + Real.sin t), fun t => 2 + Real.sin t, hM,
    by fun_prop, ?_, ?_, ?_, ?_⟩
  · intro t; linarith [Real.neg_one_le_sin t]
  · intro t
    exact ⟨div_pos (hmain t).1 hM, (div_lt_one hM).mpr (hmain t).2⟩
  · intro t _
    have := (Real.hasDerivAt_sin t).const_add 2
    convert this using 1
    ring
  · intro β mu hmu hx
    exact sin_shift_not_monotone (constant_ratio_monotone hk hmu hx)

lemma hasDerivAt_PK {k r : ℝ} (hk : 1 < k) (hr1 : r < 1) :
    HasDerivAt (PK k) ((1 - (k + 1) / (2 * k)) + (k + 1) / (2 * k) / (1 - r) ^ 2) r := by
  have hk0 : k ≠ 0 := by linarith
  have h1 : (1 : ℝ) - r ≠ 0 := by linarith
  have hd : (2 : ℝ) * (1 - r) ≠ 0 := mul_ne_zero two_ne_zero h1
  have a : HasDerivAt (fun y : ℝ => y ^ 2 * (1 + 1 / k)) ((2 * r) * (1 + 1 / k)) r := by
    have := (hasDerivAt_pow 2 r).mul_const (1 + 1 / k)
    norm_num at this ⊢
    exact this
  have b : HasDerivAt (fun y : ℝ => 2 * (1 - y)) (2 * -1) r := ((hasDerivAt_id' r).const_sub 1).const_mul 2
  have c := (hasDerivAt_id' r).fun_add (a.fun_div b hd)
  have e : 1 + ((2 * r) * (1 + 1 / k) * (2 * (1 - r)) - r ^ 2 * (1 + 1 / k) * (2 * -1)) / (2 * (1 - r)) ^ 2
      = (1 - (k + 1) / (2 * k)) + (k + 1) / (2 * k) / (1 - r) ^ 2 := by
    field_simp
    ring
  rw [e] at c
  exact c

/-- Exact separation of variables for a constant ratio, in the utilization variable `r(t)`, `x = PK k r`
(`PK' = (1 - c) + c / (1 - r)²`, see `hasDerivAt_PK`).
Along a solution, the displayed function of `r` has derivative `μ`. Elementary; recorded so that it is not
refiled as a solution of the general problem. Here `c = (k+1)/(2k)` (`c = 1/2` is M/D/1, `c = 1` is M/M/1). -/
theorem constant_ratio_first_integral {c β : ℝ} (hβ : β ≠ 1) {mu r : ℝ → ℝ} {t : ℝ}
    (hr1 : r t < 1) (hrβ : r t ≠ β) {r' : ℝ} (hr : HasDerivAt r r' t)
    (hode : ((1 - c) + c / (1 - r t) ^ 2) * r' = mu t * (β - r t)) :
    HasDerivAt (fun s => -(1 - c) * Real.log (β - r s)
        - c / (1 - β) ^ 2 * (Real.log (β - r s) - Real.log (1 - r s))
        - c * ((1 - β) * (1 - r s))⁻¹) (mu t) t := by
  have h1 : (1 : ℝ) - r t ≠ 0 := by linarith
  have h2 : β - r t ≠ 0 := sub_ne_zero.mpr (Ne.symm hrβ)
  have h3 : (1 : ℝ) - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  have dβ : HasDerivAt (fun s => β - r s) (-r') t := by simpa using hr.const_sub β
  have d1 : HasDerivAt (fun s => 1 - r s) (-r') t := by simpa using hr.const_sub 1
  have l1 := dβ.log h2
  have l2 := d1.log h1
  have l3 := (d1.const_mul (1 - β)).fun_inv (mul_ne_zero h3 h1)
  have e := ((l1.const_mul (-(1 - c))).fun_sub ((l1.fun_sub l2).const_mul (c / (1 - β) ^ 2))).fun_sub
    (l3.const_mul c)
  have hmu : mu t = ((1 - c) + c / (1 - r t) ^ 2) * r' / (β - r t) := by
    rw [hode, mul_div_assoc, div_self h2, mul_one]
  have hval : -(1 - c) * (-r' / (β - r t)) - c / (1 - β) ^ 2 * (-r' / (β - r t) - -r' / (1 - r t))
      - c * (-((1 - β) * -r') / ((1 - β) * (1 - r t)) ^ 2) = mu t := by
    rw [hmu]
    field_simp
    ring
  rw [hval] at e
  exact e

end PSFFA
