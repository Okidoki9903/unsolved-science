import Mathlib

/-!
# No Hyers–Ulam constant for two-dimensional (coordinated) convexity

Open problem of W. Afzal, D. Breaz, M. Abbas, L.-I. Cotîrlă, Z. A. Khan, E. Rapeanu, Mathematics 12
(2024), 1238, Section 6: what are the best constants in the Hyers–Ulam theorem for two-dimensional
approximate convexity?  Answer: there are none; the best constant is `+∞`
(`CoordHU.bestConst_rectangle`, `CoordHU.bestConst_eq_top`, `CoordHU.plane_no_approximant`).
-/

open scoped ENNReal NNReal
open Set

namespace CoordHU

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

/-- `ε`-approximate two-dimensional (bidimensional / coordinated) convexity on `Ω₁ × Ω₂`. -/
def ApproxCoordConvex (ε : ℝ) (Ω₁ : Set E₁) (Ω₂ : Set E₂) (F : E₁ → E₂ → ℝ) : Prop :=
  ∀ x ∈ Ω₁, ∀ x' ∈ Ω₁, ∀ y ∈ Ω₂, ∀ y' ∈ Ω₂, ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
    F (r • x + (1 - r) • x') (s • y + (1 - s) • y') ≤
      r * s * F x y + r * (1 - s) * F x y' + (1 - r) * s * F x' y
        + (1 - r) * (1 - s) * F x' y' + ε

/-- Two-dimensional (coordinated) convexity on `Ω₁ × Ω₂`. -/
def CoordConvex (Ω₁ : Set E₁) (Ω₂ : Set E₂) (G : E₁ → E₂ → ℝ) : Prop :=
  ApproxCoordConvex 0 Ω₁ Ω₂ G

/-- `K` is a Hyers–Ulam constant for two-dimensional convexity on `Ω₁ × Ω₂`. -/
def HyersUlamConst (Ω₁ : Set E₁) (Ω₂ : Set E₂) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ∀ F : E₁ → E₂ → ℝ, ApproxCoordConvex ε Ω₁ Ω₂ F →
    ∃ G : E₁ → E₂ → ℝ, CoordConvex Ω₁ Ω₂ G ∧ ∀ x ∈ Ω₁, ∀ y ∈ Ω₂, |F x y - G x y| ≤ K * ε

/-- The best (smallest) Hyers–Ulam constant, as an extended nonnegative real. -/
noncomputable def bestConst (Ω₁ : Set E₁) (Ω₂ : Set E₂) : ℝ≥0∞ :=
  ⨅ (K : ℝ≥0) (_ : HyersUlamConst Ω₁ Ω₂ (K : ℝ)), (K : ℝ≥0∞)

/-! ### The pinwheel function -/

/-- positive part -/
def pp (t : ℝ) : ℝ := max t 0

/-- The pinwheel function on `ℝ²`. -/
def Phi (x y : ℝ) : ℝ :=
  4 * (pp (1 - x) * pp (-y) + pp (x - 1) * pp (1 - y) + pp x * pp (y - 1) + pp (-x) * pp y)
    - (pp (-x) + pp (x - 1)) - (pp (-y) + pp (y - 1))

lemma pp_nonneg (t : ℝ) : 0 ≤ pp t := le_max_right _ _
lemma pp_of_nonneg {t : ℝ} (h : 0 ≤ t) : pp t = t := max_eq_left h
lemma pp_of_nonpos {t : ℝ} (h : t ≤ 0) : pp t = 0 := max_eq_right h

/-- The affine Jensen inequality for `pp`. -/
lemma pp_jensen {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (a b : ℝ) :
    pp (r * a + (1 - r) * b) ≤ r * pp a + (1 - r) * pp b := by
  have h1' : 0 ≤ 1 - r := by linarith
  refine max_le ?_ ?_
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h0)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h1')
  · exact add_nonneg (mul_nonneg h0 (pp_nonneg a)) (mul_nonneg h1' (pp_nonneg b))

lemma pp_sub_left (t : ℝ) : 0 ≤ pp t - pp (t - 1) ∧ pp t - pp (t - 1) ≤ 1 := by
  unfold pp
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, max_eq_right (by linarith)]; norm_num
  · rcases le_total t 1 with h' | h'
    · rw [max_eq_left h, max_eq_right (by linarith)]; constructor <;> linarith
    · rw [max_eq_left h, max_eq_left (by linarith)]; constructor <;> linarith

lemma pp_neg (t : ℝ) : pp (-t) = pp t - t := by
  unfold pp
  rcases le_total t 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

/-- Core one-variable estimate: for `a, b, c ≥ 0`, `d ≥ 1/2` the function
`t ↦ 4 (a (1-t)⁺ + b (-t)⁺ + c t⁺ + d (t-1)⁺) - (-t)⁺ - (t-1)⁺` is `1`-convex. -/
lemma core {a b c d r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 1 / 2 ≤ d)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (u v : ℝ) :
    let f : ℝ → ℝ := fun t =>
      4 * (a * pp (1 - t) + b * pp (-t) + c * pp t + d * pp (t - 1)) - (pp (-t) + pp (t - 1))
    f (r * u + (1 - r) * v) ≤ r * f u + (1 - r) * f v + 1 := by
  intro f
  -- `f = g - β` with `g` convex and `0 ≤ β ≤ 1`
  set g : ℝ → ℝ := fun t =>
    4 * a * pp (1 - t) + 4 * b * pp (-t) + 4 * c * pp t + (4 * d - 2) * pp (t - 1) + t with hg
  have hfg : ∀ t, f t = g t - (pp t - pp (t - 1)) := by
    intro t
    simp only [f, hg, pp_neg t]; ring
  have hgc : g (r * u + (1 - r) * v) ≤ r * g u + (1 - r) * g v := by
    have e1 : 1 - (r * u + (1 - r) * v) = r * (1 - u) + (1 - r) * (1 - v) := by ring
    have e2 : -(r * u + (1 - r) * v) = r * (-u) + (1 - r) * (-v) := by ring
    have e3 : r * u + (1 - r) * v - 1 = r * (u - 1) + (1 - r) * (v - 1) := by ring
    have j1 := mul_le_mul_of_nonneg_left (pp_jensen h0 h1 (1 - u) (1 - v)) (by linarith : 0 ≤ 4 * a)
    have j2 := mul_le_mul_of_nonneg_left (pp_jensen h0 h1 (-u) (-v)) (by linarith : 0 ≤ 4 * b)
    have j3 := mul_le_mul_of_nonneg_left (pp_jensen h0 h1 u v) (by linarith : 0 ≤ 4 * c)
    have j4 := mul_le_mul_of_nonneg_left (pp_jensen h0 h1 (u - 1) (v - 1))
      (by linarith : 0 ≤ 4 * d - 2)
    simp only [hg]
    rw [e1, e2, e3]
    linarith
  have hu := pp_sub_left u
  have hv := pp_sub_left v
  have hw := pp_sub_left (r * u + (1 - r) * v)
  have h1' : 0 ≤ 1 - r := by linarith
  rw [hfg, hfg, hfg]
  have k1 : r * (pp u - pp (u - 1)) ≤ r * 1 := mul_le_mul_of_nonneg_left hu.2 h0
  have k2 : (1 - r) * (pp v - pp (v - 1)) ≤ (1 - r) * 1 := mul_le_mul_of_nonneg_left hv.2 h1'
  linarith [hw.1]

/-- Reflected version of `core`. -/
lemma core' {a b c d r : ℝ} (ha : 0 ≤ a) (hb : 1 / 2 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h0 : 0 ≤ r) (h1 : r ≤ 1) (u v : ℝ) :
    let f : ℝ → ℝ := fun t =>
      4 * (a * pp (1 - t) + b * pp (-t) + c * pp t + d * pp (t - 1)) - (pp (-t) + pp (t - 1))
    f (r * u + (1 - r) * v) ≤ r * f u + (1 - r) * f v + 1 := by
  have h := core (a := c) (b := d) (c := a) (d := b) hc hd ha hb h0 h1 (1 - u) (1 - v)
  intro f
  have e : ∀ t, f t = 4 * (c * pp (1 - (1 - t)) + d * pp (-(1 - t)) + a * pp (1 - t)
      + b * pp (1 - t - 1)) - (pp (-(1 - t)) + pp (1 - t - 1)) := by
    intro t
    simp only [f]
    rw [show 1 - (1 - t) = t by ring, show -(1 - t) = t - 1 by ring,
      show 1 - t - 1 = -t by ring]
    ring
  rw [e, e, e]
  have e2 : 1 - (r * u + (1 - r) * v) = r * (1 - u) + (1 - r) * (1 - v) := by ring
  rw [e2]
  simpa using h

lemma Phi_row (y : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (u v : ℝ) :
    Phi (r * u + (1 - r) * v) y ≤ r * Phi u y + (1 - r) * Phi v y + 1 := by
  have e : ∀ x, Phi x y = (4 * (pp (-y) * pp (1 - x) + pp y * pp (-x) + pp (y - 1) * pp x
      + pp (1 - y) * pp (x - 1)) - (pp (-x) + pp (x - 1))) - (pp (-y) + pp (y - 1)) := by
    intro x; unfold Phi; ring
  rcases le_total y (1 / 2) with hy | hy
  · have hd : 1 / 2 ≤ pp (1 - y) := by rw [pp_of_nonneg (by linarith)]; linarith
    have := core (pp_nonneg (-y)) (pp_nonneg y) (pp_nonneg (y - 1)) hd h0 h1 u v
    simp only at this
    rw [e, e, e]; linarith
  · have hb : 1 / 2 ≤ pp y := by rw [pp_of_nonneg (by linarith)]; linarith
    have := core' (pp_nonneg (-y)) hb (pp_nonneg (y - 1)) (pp_nonneg (1 - y)) h0 h1 u v
    simp only at this
    rw [e, e, e]; linarith

lemma Phi_col (x : ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (u v : ℝ) :
    Phi x (r * u + (1 - r) * v) ≤ r * Phi x u + (1 - r) * Phi x v + 1 := by
  have e : ∀ y, Phi x y = (4 * (pp (x - 1) * pp (1 - y) + pp (1 - x) * pp (-y) + pp (-x) * pp y
      + pp x * pp (y - 1)) - (pp (-y) + pp (y - 1))) - (pp (-x) + pp (x - 1)) := by
    intro y; unfold Phi; ring
  rcases le_total x (1 / 2) with hx | hx
  · have hb : 1 / 2 ≤ pp (1 - x) := by rw [pp_of_nonneg (by linarith)]; linarith
    have := core' (pp_nonneg (x - 1)) hb (pp_nonneg (-x)) (pp_nonneg x) h0 h1 u v
    simp only at this
    rw [e, e, e]; linarith
  · have hd : 1 / 2 ≤ pp x := by rw [pp_of_nonneg (by linarith)]; linarith
    have := core (pp_nonneg (x - 1)) (pp_nonneg (1 - x)) (pp_nonneg (-x)) hd h0 h1 u v
    simp only at this
    rw [e, e, e]; linarith

/-- The pinwheel function is `2`-approximately coordinated convex on all of `ℝ²`. -/
theorem Phi_approx : ApproxCoordConvex 2 (univ : Set ℝ) (univ : Set ℝ) Phi := by
  intro x _ x' _ y _ y' _ r hr s hs
  simp only [smul_eq_mul]
  have h1 := Phi_row (s * y + (1 - s) * y') hr.1 hr.2 x x'
  have h2 := mul_le_mul_of_nonneg_left (Phi_col x hs.1 hs.2 y y') hr.1
  have h3 := mul_le_mul_of_nonneg_left (Phi_col x' hs.1 hs.2 y y') (by linarith [hr.2] : 0 ≤ 1 - r)
  nlinarith

theorem Phi_continuous : Continuous (fun p : ℝ × ℝ => Phi p.1 p.2) := by
  unfold Phi pp; fun_prop

lemma Phi_J1 : Phi 0 0 = 0 := by norm_num [Phi, pp]
lemma Phi_J2 : Phi 1 0 = 0 := by norm_num [Phi, pp]
lemma Phi_J3 : Phi 1 1 = 0 := by norm_num [Phi, pp]
lemma Phi_J4 : Phi 0 1 = 0 := by norm_num [Phi, pp]

lemma Phi_A1 {N : ℝ} (h : 0 ≤ N) : Phi (-N) 0 = -N := by
  unfold Phi
  rw [neg_zero, neg_neg, pp_of_nonneg h, pp_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - -N),
    pp_of_nonpos (by linarith : -N - 1 ≤ 0), pp_of_nonpos (by linarith : -N ≤ 0),
    pp_of_nonpos (le_refl (0 : ℝ)), pp_of_nonpos (by norm_num : (0 : ℝ) - 1 ≤ 0)]
  ring

lemma Phi_A2 {N : ℝ} (h : 0 ≤ N) : Phi 1 (-N) = -N := by
  unfold Phi
  rw [neg_neg, pp_of_nonneg h, sub_self, pp_of_nonpos (le_refl (0 : ℝ)),
    pp_of_nonpos (by linarith : -N - 1 ≤ 0), pp_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0)]
  ring

lemma Phi_A3 {N : ℝ} (h : 0 ≤ N) : Phi (1 + N) 1 = -N := by
  unfold Phi
  rw [sub_self, pp_of_nonpos (le_refl (0 : ℝ)), pp_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
    pp_of_nonpos (by linarith : -(1 + N) ≤ 0), add_sub_cancel_left, pp_of_nonneg h]
  ring

lemma Phi_A4 {N : ℝ} (h : 0 ≤ N) : Phi 0 (1 + N) = -N := by
  unfold Phi
  rw [neg_zero, pp_of_nonpos (le_refl (0 : ℝ)), pp_of_nonpos (by linarith : -(1 + N) ≤ 0),
    add_sub_cancel_left, pp_of_nonneg h, pp_of_nonpos (by norm_num : (0 : ℝ) - 1 ≤ 0)]
  ring

/-- **Lower bound.**  If `G` is coordinated convex on `Ω₁ × Ω₂ ⊇ [-N, 1+N]²` and `|Φ - G| ≤ K` there,
then `K ≥ N / 2`. -/
theorem gap {N K : ℝ} (hN : 0 ≤ N) {G : ℝ → ℝ → ℝ}
    (hG : CoordConvex (Icc (-N) (1 + N)) (Icc (-N) (1 + N)) G)
    (hK : ∀ x ∈ Icc (-N) (1 + N), ∀ y ∈ Icc (-N) (1 + N), |Phi x y - G x y| ≤ K) :
    N / 2 ≤ K := by
  have hN1 : 0 < N + 1 := by linarith
  have m0 : (0 : ℝ) ∈ Icc (-N) (1 + N) := ⟨by linarith, by linarith⟩
  have m1 : (1 : ℝ) ∈ Icc (-N) (1 + N) := ⟨by linarith, by linarith⟩
  have ml : -N ∈ Icc (-N) (1 + N) := ⟨le_refl _, by linarith⟩
  have mr : 1 + N ∈ Icc (-N) (1 + N) := ⟨by linarith, le_refl _⟩
  have hr : N / (N + 1) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hN1]; linarith⟩
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, le_refl _⟩
  have c1 := hG 1 m1 (-N) ml 0 m0 0 m0 _ hr 1 h01
  have c2 := hG 1 m1 1 m1 1 m1 (-N) ml 1 h01 _ hr
  have c3 := hG 0 m0 (1 + N) mr 1 m1 1 m1 _ hr 1 h01
  have c4 := hG 0 m0 0 m0 0 m0 (1 + N) mr 1 h01 _ hr
  simp only [smul_eq_mul] at c1 c2 c3 c4
  have e1 : N / (N + 1) * 1 + (1 - N / (N + 1)) * (-N) = 0 := by field_simp; ring
  have e3 : N / (N + 1) * 0 + (1 - N / (N + 1)) * (1 + N) = 1 := by field_simp; ring
  rw [e1] at c1
  rw [e1] at c2
  rw [e3] at c3
  rw [e3] at c4
  norm_num at c1 c2 c3 c4
  set t := N / (N + 1) with ht
  have ht1 : 1 - t = 1 / (N + 1) := by rw [ht]; field_simp; ring
  have hpos : 0 < 1 - t := by rw [ht1]; positivity
  have b1 := abs_le.1 (hK 0 m0 0 m0)
  have b2 := abs_le.1 (hK 1 m1 0 m0)
  have b3 := abs_le.1 (hK 1 m1 1 m1)
  have b4 := abs_le.1 (hK 0 m0 1 m1)
  have a1 := abs_le.1 (hK (-N) ml 0 m0)
  have a2 := abs_le.1 (hK 1 m1 (-N) ml)
  have a3 := abs_le.1 (hK (1 + N) mr 1 m1)
  have a4 := abs_le.1 (hK 0 m0 (1 + N) mr)
  rw [Phi_J1] at b1; rw [Phi_J2] at b2; rw [Phi_J3] at b3; rw [Phi_J4] at b4
  rw [Phi_A1 hN] at a1; rw [Phi_A2 hN] at a2; rw [Phi_A3 hN] at a3; rw [Phi_A4 hN] at a4
  have hs : (1 - t) * (G 0 0 + G 1 0 + G 1 1 + G 0 1) ≤
      (1 - t) * (G (-N) 0 + G 1 (-N) + G (1 + N) 1 + G 0 (1 + N)) := by linarith
  have := le_of_mul_le_mul_left hs hpos
  linarith [b1.2, b2.2, b3.2, b4.2, a1.1, a2.1, a3.1, a4.1]

/-- On the whole plane one single continuous `2`-approximately coordinated convex function lies at
infinite distance from every coordinated convex function. -/
theorem plane_no_approximant (G : ℝ → ℝ → ℝ) (hG : CoordConvex (univ : Set ℝ) (univ : Set ℝ) G)
    (K : ℝ) : ∃ x y, K < |Phi x y - G x y| := by
  by_contra hcon
  push Not at hcon
  have hK : 0 ≤ K := (abs_nonneg _).trans (hcon 0 0)
  have := gap (N := 2 * K + 1) (K := K) (by linarith) (G := G)
    (fun x _ x' _ y _ y' _ => hG x trivial x' trivial y trivial y' trivial)
    (fun x _ y _ => hcon x y)
  linarith

/-! ### Transfer to arbitrary non-degenerate products -/

lemma exists_affine {E : Type*} [AddCommGroup E] [Module ℝ E] {Ω : Set E} (hc : Convex ℝ Ω)
    (hΩ : Ω.Nontrivial) (N : ℝ) (hN : 0 ≤ N) :
    ∃ (l : E → ℝ) (e : ℝ → E),
      (∀ (x x' : E) (r : ℝ), l (r • x + (1 - r) • x') = r * l x + (1 - r) * l x') ∧
      (∀ (t t' r : ℝ), e (r * t + (1 - r) * t') = r • e t + (1 - r) • e t') ∧
      (∀ t, l (e t) = t) ∧ (∀ t ∈ Icc (-N) (1 + N), e t ∈ Ω) := by
  obtain ⟨p, hp, q, hq, hne⟩ := hΩ
  have hv : q - p ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℝ E, f (q - p) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℝ (q - p)).1 hcon)
  have hL : 0 < 2 * N + 1 := by linarith
  refine ⟨fun x => -N + (2 * N + 1) * (f (x - p) / f (q - p)),
    fun t => p + ((t + N) / (2 * N + 1)) • (q - p), ?_, ?_, ?_, ?_⟩
  · intro x x' r
    have : r • x + (1 - r) • x' - p = r • (x - p) + (1 - r) • (x' - p) := by module
    beta_reduce
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  · intro t t' r
    have : (r * t + (1 - r) * t' + N) / (2 * N + 1) =
        r * ((t + N) / (2 * N + 1)) + (1 - r) * ((t' + N) / (2 * N + 1)) := by
      field_simp; ring
    beta_reduce
    rw [this]
    module
  · intro t
    simp only [add_sub_cancel_left, map_smul, smul_eq_mul]
    field_simp
    ring
  · intro t ht
    have hs0 : 0 ≤ (t + N) / (2 * N + 1) := div_nonneg (by linarith [ht.1]) hL.le
    have hs1 : (t + N) / (2 * N + 1) ≤ 1 := by rw [div_le_one hL]; linarith [ht.2]
    have := hc hp hq (a := 1 - (t + N) / (2 * N + 1)) (b := (t + N) / (2 * N + 1))
      (by linarith) hs0 (by ring)
    convert this using 1
    module

/-- **Main theorem.**  Let `Ω₁, Ω₂` be convex sets (in any real vector spaces), each with at least
two points.  For every `ε > 0` and every `K` there is an `ε`-approximately two-dimensionally convex
function on `Ω₁ × Ω₂` that is not within `K` of any two-dimensionally convex function. -/
theorem no_approximant {Ω₁ : Set E₁} {Ω₂ : Set E₂} (h₁ : Convex ℝ Ω₁) (h₂ : Convex ℝ Ω₂)
    (n₁ : Ω₁.Nontrivial) (n₂ : Ω₂.Nontrivial) {ε : ℝ} (hε : 0 < ε) (K : ℝ) :
    ∃ F : E₁ → E₂ → ℝ, ApproxCoordConvex ε Ω₁ Ω₂ F ∧
      ¬ ∃ G : E₁ → E₂ → ℝ, CoordConvex Ω₁ Ω₂ G ∧ ∀ x ∈ Ω₁, ∀ y ∈ Ω₂, |F x y - G x y| ≤ K := by
  set N : ℝ := 2 * (|K| * (2 / ε)) + 1 with hNdef
  have hN : 0 ≤ N := by positivity
  obtain ⟨l₁, e₁, hl₁, he₁, hle₁, hm₁⟩ := exists_affine h₁ n₁ N hN
  obtain ⟨l₂, e₂, hl₂, he₂, hle₂, hm₂⟩ := exists_affine h₂ n₂ N hN
  refine ⟨fun x y => ε / 2 * Phi (l₁ x) (l₂ y), ?_, ?_⟩
  · intro x _ x' _ y _ y' _ r hr s hs
    have h := Phi_approx (l₁ x) trivial (l₁ x') trivial (l₂ y) trivial (l₂ y') trivial r hr s hs
    simp only [smul_eq_mul] at h
    have h' := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ ε / 2)
    simp only [hl₁, hl₂]
    linarith
  · rintro ⟨G, hG, hK⟩
    have hgap := gap (N := N) (K := |K| * (2 / ε)) hN (G := fun s t => 2 / ε * G (e₁ s) (e₂ t)) ?_ ?_
    · linarith
    · intro x hx x' hx' y hy y' hy' r hr s hs
      have h := hG (e₁ x) (hm₁ x hx) (e₁ x') (hm₁ x' hx') (e₂ y) (hm₂ y hy) (e₂ y') (hm₂ y' hy')
        r hr s hs
      have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / ε)
      simp only [smul_eq_mul, he₁, he₂]
      linarith
    · intro x hx y hy
      have h := hK (e₁ x) (hm₁ x hx) (e₂ y) (hm₂ y hy)
      simp only [hle₁, hle₂] at h
      have e : Phi x y - 2 / ε * G (e₁ x) (e₂ y) =
          (2 / ε) * (ε / 2 * Phi x y - G (e₁ x) (e₂ y)) := by field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 / ε), mul_comm]
      exact mul_le_mul_of_nonneg_right (h.trans (le_abs_self K)) (by positivity)

/-- **Answer to the open problem.**  No real number is a Hyers–Ulam constant for two-dimensional
convexity on a non-degenerate product of convex sets. -/
theorem no_hyersUlamConst {Ω₁ : Set E₁} {Ω₂ : Set E₂} (h₁ : Convex ℝ Ω₁) (h₂ : Convex ℝ Ω₂)
    (n₁ : Ω₁.Nontrivial) (n₂ : Ω₂.Nontrivial) (K : ℝ) : ¬ HyersUlamConst Ω₁ Ω₂ K := by
  intro h
  obtain ⟨F, hF, hno⟩ := no_approximant h₁ h₂ n₁ n₂ one_pos K
  obtain ⟨G, hG, hd⟩ := h 1 zero_le_one F hF
  exact hno ⟨G, hG, by simpa using hd⟩

/-- **Answer to the open problem, as an optimal constant.**  The best constant is `+∞`. -/
theorem bestConst_eq_top {Ω₁ : Set E₁} {Ω₂ : Set E₂} (h₁ : Convex ℝ Ω₁) (h₂ : Convex ℝ Ω₂)
    (n₁ : Ω₁.Nontrivial) (n₂ : Ω₂.Nontrivial) : bestConst Ω₁ Ω₂ = ⊤ := by
  simp [bestConst, no_hyersUlamConst h₁ h₂ n₁ n₂]

/-- The case stated in the paper: a rectangle `[ν₁, ν₂] × [ν₃, ν₄] ⊆ ℝ²`. -/
theorem bestConst_rectangle {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    bestConst (Icc a b) (Icc c d) = ⊤ :=
  bestConst_eq_top (convex_Icc a b) (convex_Icc c d)
    ⟨a, ⟨le_refl _, hab.le⟩, b, ⟨hab.le, le_refl _⟩, hab.ne⟩
    ⟨c, ⟨le_refl _, hcd.le⟩, d, ⟨hcd.le, le_refl _⟩, hcd.ne⟩

/-- The case `Y = ℝⁿ` in each factor (the `n` of the constants `Pₙ, Qₙ`). -/
theorem bestConst_Rn {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    bestConst (univ : Set (Fin n → ℝ)) (univ : Set (Fin m → ℝ)) = ⊤ := by
  have key : ∀ k : ℕ, 0 < k → (univ : Set (Fin k → ℝ)).Nontrivial := by
    intro k hk
    refine ⟨0, trivial, 1, trivial, fun h => ?_⟩
    have := congrFun h ⟨0, hk⟩
    simp at this
  exact bestConst_eq_top convex_univ convex_univ (key n hn) (key m hm)

/-- Sanity check: the inequality used here (Dragomir's (2.1), the paper's Definition 4) says exactly
that all partial functions are convex. -/
theorem coordConvex_iff {Ω₁ : Set E₁} {Ω₂ : Set E₂} (h₁ : Convex ℝ Ω₁) (h₂ : Convex ℝ Ω₂)
    (G : E₁ → E₂ → ℝ) : CoordConvex Ω₁ Ω₂ G ↔
      (∀ y ∈ Ω₂, ConvexOn ℝ Ω₁ (fun x => G x y)) ∧ (∀ x ∈ Ω₁, ConvexOn ℝ Ω₂ (fun y => G x y)) := by
  constructor
  · intro hG
    refine ⟨fun y hy => ⟨h₁, ?_⟩, fun x hx => ⟨h₂, ?_⟩⟩
    · intro x hx x' hx' a b ha hb hab
      obtain rfl : b = 1 - a := by linarith
      have h := hG x hx x' hx' y hy y hy a ⟨ha, by linarith⟩ 1 ⟨by norm_num, le_refl _⟩
      simpa using h
    · intro y hy y' hy' a b ha hb hab
      obtain rfl : b = 1 - a := by linarith
      have h := hG x hx x hx y hy y' hy' 1 ⟨by norm_num, le_refl _⟩ a ⟨ha, by linarith⟩
      simpa using h
  · rintro ⟨hr, hc⟩ x hx x' hx' y hy y' hy' r hr' s hs
    have hy'' : s • y + (1 - s) • y' ∈ Ω₂ := h₂ hy hy' hs.1 (by linarith [hs.2]) (by ring)
    have k1 := (hr _ hy'').2 hx hx' hr'.1 (by linarith [hr'.2] : 0 ≤ 1 - r) (by ring)
    have k2 := (hc x hx).2 hy hy' hs.1 (by linarith [hs.2] : 0 ≤ 1 - s) (by ring)
    have k3 := (hc x' hx').2 hy hy' hs.1 (by linarith [hs.2] : 0 ≤ 1 - s) (by ring)
    simp only [smul_eq_mul] at k1 k2 k3
    have k2' := mul_le_mul_of_nonneg_left k2 hr'.1
    have k3' := mul_le_mul_of_nonneg_left k3 (by linarith [hr'.2] : 0 ≤ 1 - r)
    linarith

end CoordHU
