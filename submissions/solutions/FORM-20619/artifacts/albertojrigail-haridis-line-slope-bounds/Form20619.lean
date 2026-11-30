import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Haridis's Open Problems on Arrangements of Construction Lines and Registration Marks (`FORM-20619`)

Source: Alexandros Haridis, *Some Open Problems Regarding the Number of Lines and Slopes in
Arrangements that Determine Shapes*, arXiv:2011.10700v2 (Oct 2024).

We formally prove in Lean 4.36.0 / Mathlib v4.36.0:
1. **Conjecture 1 (Problem 1 upper bound, sharp):** Every arrangement `(L, P)` in `ℝ²` with
   `k = |P| ≥ 2` (in particular all `k ≥ 3`) satisfies `|L| ≤ k + 1`, with equality attained for
   every `k ≥ 2` (railtracks; and augmented near-pencils for `k ≥ 3`).
2. **Problem 1 exact lower bound (sharp for every `k ≥ 1`):** Every arrangement `(L, P)` satisfies
   `|P| ≤ |L|.choose 2`, and for every `k ≥ 1`, the minimal `n` with `k ≤ n.choose 2` is attained
   by an explicit arrangement with `|P| = k` and `|L| = n`.
3. **Problem 2 (exact sharp slope bounds):** Every arrangement `(L, P)` with `k = |P| ≥ 2`
   satisfies `2 ≤ |D| ≤ k`, with both bounds attained for every `k ≥ 3` (and `|D| = 2 = k` for
   `k = 2`).
4. **Section 4 Linear-Space Classification:** Every linear-space arrangement `(L, P)` with
   `k = |P| ≥ 3` is either a near-pencil (`|L| = k`) or the isolated 5-point, 6-line
   parallelogram-with-diagonals configuration (`k = 5, |L| = 6`). In particular, for `k > 5`,
   an arrangement is a linear space if and only if it is a near-pencil.
-/

namespace Form20619

open Classical

/-- Solving an orthonormal `2 × 2` linear system instantaneously via `linear_combination`. -/
private lemma ortho_solve {a b x y u v : ℝ} (hab : a ^ 2 + b ^ 2 = 1)
    (h1 : a * x + b * y = u) (h2 : (-b) * x + a * y = v) :
    x = a * u - b * v ∧ y = b * u + a * v :=
  ⟨by linear_combination a * h1 - b * h2 - x * hab,
   by linear_combination b * h1 + a * h2 - y * hab⟩

/-! ## Section 1: Euclidean Lines and Arrangements in `ℝ²` -/

/-- A straight line `a * x + b * y = c` in the Euclidean plane `ℝ²`, stored in canonical
Hesse normal form: `a² + b² = 1` and `(0 < a ∨ (a = 0 ∧ b = 1))`. -/
@[ext]
structure Line2D where
  a : ℝ
  b : ℝ
  c : ℝ
  unit : a ^ 2 + b ^ 2 = 1
  canon : 0 < a ∨ (a = 0 ∧ b = 1)

namespace Line2D

/-- Point-line incidence: `p = (x, y)` lies on `l` iff `l.a * x + l.b * y = l.c`. -/
def contains (l : Line2D) (p : ℝ × ℝ) : Prop :=
  l.a * p.1 + l.b * p.2 = l.c

/-- Canonical direction/slope invariant of a line (its canonical unit normal). -/
def slope (l : Line2D) : ℝ × ℝ := (l.a, l.b)

/-- Two lines are parallel iff they have the same canonical normal vector. -/
def Parallel (l₁ l₂ : Line2D) : Prop := l₁.slope = l₂.slope

/-- Euclidean perpendicular distance from a point `p` to a line `l`. -/
def dist (l : Line2D) (p : ℝ × ℝ) : ℝ := |l.a * p.1 + l.b * p.2 - l.c|

/-- Signed distance from `p` to `l`. -/
def sdist (l : Line2D) (p : ℝ × ℝ) : ℝ := l.a * p.1 + l.b * p.2 - l.c

/-- Determinant `a₁ b₂ - b₁ a₂` of two lines' normal vectors. -/
def det (l₁ l₂ : Line2D) : ℝ := l₁.a * l₂.b - l₁.b * l₂.a

lemma dist_eq_abs_sdist (l : Line2D) (p : ℝ × ℝ) : l.dist p = |l.sdist p| := rfl

lemma dist_nonneg (l : Line2D) (p : ℝ × ℝ) : 0 ≤ l.dist p := abs_nonneg _

lemma dist_eq_zero_iff (l : Line2D) (p : ℝ × ℝ) : l.dist p = 0 ↔ l.contains p := by
  simp [dist, contains, sub_eq_zero]

lemma dist_pos_iff (l : Line2D) (p : ℝ × ℝ) : 0 < l.dist p ↔ ¬ l.contains p := by
  rw [lt_iff_le_and_ne, and_iff_right (l.dist_nonneg p), ne_comm, ne_eq, dist_eq_zero_iff]

lemma parallel_refl (l : Line2D) : l.Parallel l := rfl

lemma parallel_symm {l₁ l₂ : Line2D} (h : l₁.Parallel l₂) : l₂.Parallel l₁ := h.symm

lemma parallel_trans {l₁ l₂ l₃ : Line2D} (h₁ : l₁.Parallel l₂) (h₂ : l₂.Parallel l₃) :
    l₁.Parallel l₃ := h₁.trans h₂

lemma parallel_iff_ab (l₁ l₂ : Line2D) : l₁.Parallel l₂ ↔ l₁.a = l₂.a ∧ l₁.b = l₂.b := by
  simp [Parallel, slope]

lemma parallel_iff_det_zero (l₁ l₂ : Line2D) : l₁.Parallel l₂ ↔ l₁.det l₂ = 0 := by
  rw [parallel_iff_ab]
  constructor
  · rintro ⟨ha, hb⟩; simp [det, ha, hb]; ring
  · intro hdet
    have h1 := l₁.unit
    have h2 := l₂.unit
    have hdot_sq : (l₁.a * l₂.a + l₁.b * l₂.b) ^ 2 = 1 := by
      have hd : l₁.a * l₂.b - l₁.b * l₂.a = 0 := hdet
      linear_combination (l₂.a ^ 2 + l₂.b ^ 2) * h1 + h2 -
        (l₁.a * l₂.b - l₁.b * l₂.a) * hd
    have hdot : l₁.a * l₂.a + l₁.b * l₂.b = 1 ∨ l₁.a * l₂.a + l₁.b * l₂.b = -1 := by
      have : (l₁.a * l₂.a + l₁.b * l₂.b - 1) * (l₁.a * l₂.a + l₁.b * l₂.b + 1) = 0 := by
        linear_combination hdot_sq
      rcases mul_eq_zero.mp this with h | h <;> [left; right] <;> linarith
    rcases hdot with hpos | hneg
    · have ha : (l₁.a - l₂.a) ^ 2 + (l₁.b - l₂.b) ^ 2 = 0 := by
        linear_combination h1 + h2 - 2 * hpos
      exact ⟨by nlinarith, by nlinarith⟩
    · have ha : (l₁.a + l₂.a) ^ 2 + (l₁.b + l₂.b) ^ 2 = 0 := by
        linear_combination h1 + h2 + 2 * hneg
      have h1a : l₁.a = -l₂.a := by nlinarith
      have h1b : l₁.b = -l₂.b := by nlinarith
      rcases l₁.canon with ha1 | ⟨ha1, hb1⟩ <;> rcases l₂.canon with ha2 | ⟨ha2, hb2⟩ <;>
        linarith

/-- Unique intersection point of two nonparallel lines (defined via Cramer's rule). -/
noncomputable def inter (l₁ l₂ : Line2D) : ℝ × ℝ :=
  ((l₁.c * l₂.b - l₁.b * l₂.c) / l₁.det l₂, (l₁.a * l₂.c - l₁.c * l₂.a) / l₁.det l₂)

lemma inter_contains_left {l₁ l₂ : Line2D} (h : ¬ l₁.Parallel l₂) :
    l₁.contains (l₁.inter l₂) := by
  have hd : l₁.det l₂ ≠ 0 := mt (parallel_iff_det_zero l₁ l₂).mpr h
  apply mul_right_cancel₀ hd
  simp only [inter]
  rw [add_mul, mul_div_assoc', mul_div_assoc', div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
  simp only [det]; ring

lemma inter_contains_right {l₁ l₂ : Line2D} (h : ¬ l₁.Parallel l₂) :
    l₂.contains (l₁.inter l₂) := by
  have hd : l₁.det l₂ ≠ 0 := mt (parallel_iff_det_zero l₁ l₂).mpr h
  apply mul_right_cancel₀ hd
  simp only [inter]
  rw [add_mul, mul_div_assoc', mul_div_assoc', div_mul_cancel₀ _ hd, div_mul_cancel₀ _ hd]
  simp only [det]; ring

lemma eq_inter_of_contains {l₁ l₂ : Line2D} (h : ¬ l₁.Parallel l₂) {p : ℝ × ℝ}
    (hp₁ : l₁.contains p) (hp₂ : l₂.contains p) : p = l₁.inter l₂ := by
  have hd : l₁.det l₂ ≠ 0 := mt (parallel_iff_det_zero l₁ l₂).mpr h
  simp only [contains] at hp₁ hp₂
  apply Prod.ext
  · apply mul_right_cancel₀ hd
    simp only [inter]
    rw [div_mul_cancel₀ _ hd]
    simp only [det]
    linear_combination l₂.b * hp₁ - l₁.b * hp₂
  · apply mul_right_cancel₀ hd
    simp only [inter]
    rw [div_mul_cancel₀ _ hd]
    simp only [det]
    linear_combination l₁.a * hp₂ - l₂.a * hp₁

lemma existsUnique_inter_of_not_parallel {l₁ l₂ : Line2D} (h : ¬ l₁.Parallel l₂) :
    ∃! p : ℝ × ℝ, l₁.contains p ∧ l₂.contains p :=
  ⟨l₁.inter l₂, ⟨inter_contains_left h, inter_contains_right h⟩,
    fun _ ⟨hp₁, hp₂⟩ => eq_inter_of_contains h hp₁ hp₂⟩

lemma eq_of_parallel_of_contains {l₁ l₂ : Line2D} (hp : l₁.Parallel l₂) {p : ℝ × ℝ}
    (h₁ : l₁.contains p) (h₂ : l₂.contains p) : l₁ = l₂ := by
  rcases (parallel_iff_ab l₁ l₂).mp hp with ⟨ha, hb⟩
  ext
  · exact ha
  · exact hb
  · simp only [contains] at h₁ h₂
    rw [← h₁, ← h₂, ha, hb]

lemma parallel_iff_eq_or_disjoint (l₁ l₂ : Line2D) :
    l₁.Parallel l₂ ↔ l₁ = l₂ ∨ ∀ p : ℝ × ℝ, ¬ (l₁.contains p ∧ l₂.contains p) := by
  constructor
  · intro hp
    by_cases h : l₁ = l₂
    · exact Or.inl h
    · right
      intro p ⟨h₁, h₂⟩
      exact h (eq_of_parallel_of_contains hp h₁ h₂)
  · rintro (rfl | hdisj)
    · exact parallel_refl _
    · by_contra hnp
      exact hdisj (l₁.inter l₂) ⟨inter_contains_left hnp, inter_contains_right hnp⟩

lemma eq_of_contains_two {l₁ l₂ : Line2D} {p q : ℝ × ℝ} (hpq : p ≠ q)
    (hp₁ : l₁.contains p) (hq₁ : l₁.contains q)
    (hp₂ : l₂.contains p) (hq₂ : l₂.contains q) : l₁ = l₂ := by
  by_cases hpar : l₁.Parallel l₂
  · exact eq_of_parallel_of_contains hpar hp₁ hp₂
  · have hp := eq_inter_of_contains hpar hp₁ hp₂
    have hq := eq_inter_of_contains hpar hq₁ hq₂
    exact absurd (hp.trans hq.symm) hpq

/-- Construct the canonical `Line2D` from any nonzero normal `(A, B)` and constant `C`. -/
noncomputable def mkNormalized (A B C : ℝ) (hAB : A ^ 2 + B ^ 2 ≠ 0) : Line2D :=
  let r := Real.sqrt (A ^ 2 + B ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hAB))
  have hr_sq : r ^ 2 = A ^ 2 + B ^ 2 := Real.sq_sqrt (by positivity)
  if hA : 0 < A then
    ⟨A / r, B / r, C / r, by field_simp; linarith, Or.inl (div_pos hA hr_pos)⟩
  else if hAn : A < 0 then
    ⟨-A / r, -B / r, -C / r, by field_simp; linarith, Or.inl (div_pos (neg_pos.mpr hAn) hr_pos)⟩
  else
    ⟨0, 1, C / B, by ring, Or.inr ⟨rfl, rfl⟩⟩

lemma mkNormalized_contains (A B C : ℝ) (hAB : A ^ 2 + B ^ 2 ≠ 0) (p : ℝ × ℝ) :
    (mkNormalized A B C hAB).contains p ↔ A * p.1 + B * p.2 = C := by
  have hr_pos : 0 < Real.sqrt (A ^ 2 + B ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hAB))
  have hr_ne : Real.sqrt (A ^ 2 + B ^ 2) ≠ 0 := hr_pos.ne'
  by_cases hA : 0 < A
  · simp only [mkNormalized, contains, hA, ↓reduceDIte]
    constructor <;> intro h
    · have := congr_arg (· * Real.sqrt (A ^ 2 + B ^ 2)) h
      field_simp at this; linarith
    · field_simp; linarith
  · by_cases hAn : A < 0
    · simp only [mkNormalized, contains, hA, hAn, ↓reduceDIte]
      constructor <;> intro h
      · have := congr_arg (· * Real.sqrt (A ^ 2 + B ^ 2)) h
        field_simp at this; linarith
      · field_simp; linarith
    · have hA0 : A = 0 := le_antisymm (not_lt.mp hA) (not_lt.mp hAn)
      have hBne : B ≠ 0 := by intro hB0; apply hAB; simp [hA0, hB0]
      simp only [mkNormalized, contains, hA, hAn, ↓reduceDIte]
      rw [hA0, zero_mul, zero_add, one_mul, eq_div_iff hBne, mul_comm, zero_add]

/-- The unique straight line through two distinct points `p ≠ q`. -/
noncomputable def lineThrough (p q : ℝ × ℝ) (hpq : p ≠ q) : Line2D :=
  mkNormalized (q.2 - p.2) (p.1 - q.1) (p.1 * q.2 - q.1 * p.2) (by
    intro h
    have h1 : q.2 - p.2 = 0 := by nlinarith
    have h2 : p.1 - q.1 = 0 := by nlinarith
    exact hpq (Prod.ext (by linarith) (by linarith)))

lemma lineThrough_contains_left {p q : ℝ × ℝ} (hpq : p ≠ q) :
    (lineThrough p q hpq).contains p := by
  rw [lineThrough, mkNormalized_contains]; ring

lemma lineThrough_contains_right {p q : ℝ × ℝ} (hpq : p ≠ q) :
    (lineThrough p q hpq).contains q := by
  rw [lineThrough, mkNormalized_contains]; ring

lemma existsUnique_line_through {p q : ℝ × ℝ} (hpq : p ≠ q) :
    ∃! l : Line2D, l.contains p ∧ l.contains q :=
  ⟨lineThrough p q hpq, ⟨lineThrough_contains_left hpq, lineThrough_contains_right hpq⟩,
    fun _ ⟨hp, hq⟩ => eq_of_contains_two hpq hp hq
      (lineThrough_contains_left hpq) (lineThrough_contains_right hpq)⟩

/-- Point-set extensionality: two `Line2D`s are equal iff they contain the same points in `ℝ²`. -/
lemma ext_pointSet (l₁ l₂ : Line2D) :
    (∀ p : ℝ × ℝ, l₁.contains p ↔ l₂.contains p) ↔ l₁ = l₂ := by
  constructor
  · intro h
    let p : ℝ × ℝ := (l₁.c * l₁.a, l₁.c * l₁.b)
    let q : ℝ × ℝ := (l₁.c * l₁.a - l₁.b, l₁.c * l₁.b + l₁.a)
    have h1 := l₁.unit
    have hp₁ : l₁.contains p := by simp [contains, p]; linear_combination l₁.c * h1
    have hq₁ : l₁.contains q := by simp [contains, q]; linear_combination l₁.c * h1
    have hpq : p ≠ q := by
      intro heq
      have h1' : l₁.b = 0 := by
        have := congr_arg Prod.fst heq; simp [p, q] at this; linarith
      have h2' : l₁.a = 0 := by
        have := congr_arg Prod.snd heq; simp [p, q] at this; linarith
      nlinarith
    exact eq_of_contains_two hpq hp₁ hq₁ ((h p).mp hp₁) ((h q).mp hq₁)
  · rintro rfl _; rfl

/-- Parallel lines have constant distance to each other. -/
lemma dist_parallel_eq {l₁ l₂ : Line2D} (hpar : l₁.Parallel l₂) {p q : ℝ × ℝ}
    (hp : l₁.contains p) (hq : l₁.contains q) : l₂.dist p = l₂.dist q := by
  rcases (parallel_iff_ab l₁ l₂).mp hpar with ⟨ha, hb⟩
  simp only [contains] at hp hq
  simp only [dist, ← ha, ← hb, hp, hq]

lemma dist_parallel_symm {l₁ l₂ : Line2D} (hpar : l₁.Parallel l₂) {p q : ℝ × ℝ}
    (hp : l₁.contains p) (hq : l₂.contains q) : l₂.dist p = l₁.dist q := by
  rcases (parallel_iff_ab l₁ l₂).mp hpar with ⟨ha, hb⟩
  simp only [contains] at hp hq
  simp only [dist]
  rw [← ha, ← hb, hp, ha, hb, hq, abs_sub_comm]

/-- Key geometric inequality (Kelly's perpendicular drop):
If `z` is at positive distance `d₀ = l₀.dist z` from `l₀`, `q₁` and `q₂` lie on `l₀` on the
same side of the orthogonal projection of `z` onto `l₀` (strictly ordered as `0 ≤ t₁ < t₂`
along `±(-l₀.b, l₀.a)`), and `l₂` passes through `z` and `q₂`, then `q₁ ∉ l₂` and
`l₂.dist q₁ < l₀.dist z`. -/
lemma kelly_drop {l₀ l₂ : Line2D} {z q₁ q₂ : ℝ × ℝ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hz : ¬ l₀.contains z)
    (hq₁ : l₀.contains q₁) (hq₂ : l₀.contains q₂)
    (hl₂z : l₂.contains z) (hl₂q₂ : l₂.contains q₂)
    (ht₁ : 0 ≤ ε * ((-l₀.b) * (q₁.1 - z.1) + l₀.a * (q₁.2 - z.2)))
    (ht₁₂ : ε * ((-l₀.b) * (q₁.1 - z.1) + l₀.a * (q₁.2 - z.2)) <
            ε * ((-l₀.b) * (q₂.1 - z.1) + l₀.a * (q₂.2 - z.2))) :
    ¬ l₂.contains q₁ ∧ l₂.dist q₁ < l₀.dist z := by
  set s₀ := l₀.sdist z
  set t₁ := ε * ((-l₀.b) * (q₁.1 - z.1) + l₀.a * (q₁.2 - z.2))
  set t₂ := ε * ((-l₀.b) * (q₂.1 - z.1) + l₀.a * (q₂.2 - z.2))
  have hε2 : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> ring
  have hs₀_ne : s₀ ≠ 0 := fun h0 => hz (sub_eq_zero.mp h0)
  have hu0 := l₀.unit
  have hu2 := l₂.unit
  have hq₁' : l₀.a * (q₁.1 - z.1) + l₀.b * (q₁.2 - z.2) = -s₀ := by
    simp only [contains] at hq₁; simp only [s₀, sdist]; linarith
  have hq₂' : l₀.a * (q₂.1 - z.1) + l₀.b * (q₂.2 - z.2) = -s₀ := by
    simp only [contains] at hq₂; simp only [s₀, sdist]; linarith
  -- Express q₁ - q₂ via ortho_solve
  have hq12_norm : l₀.a * (q₁.1 - q₂.1) + l₀.b * (q₁.2 - q₂.2) = 0 := by linarith
  have hq12_tan : (-l₀.b) * (q₁.1 - q₂.1) + l₀.a * (q₁.2 - q₂.2) = ε * (t₁ - t₂) := by
    have hdiff : t₁ - t₂ = ε * ((-l₀.b) * (q₁.1 - q₂.1) + l₀.a * (q₁.2 - q₂.2)) := by
      simp only [t₁, t₂]; ring
    linear_combination ε * hdiff - ((-l₀.b) * (q₁.1 - q₂.1) + l₀.a * (q₁.2 - q₂.2)) * hε2
  obtain ⟨hdx, hdy⟩ := ortho_solve hu0 hq12_norm hq12_tan
  -- Express q₂ - z via ortho_solve
  have hq2z_tan : (-l₀.b) * (q₂.1 - z.1) + l₀.a * (q₂.2 - z.2) = ε * t₂ := by
    simp only [t₂]
    linear_combination -((-l₀.b) * (q₂.1 - z.1) + l₀.a * (q₂.2 - z.2)) * hε2
  obtain ⟨hqz_x, hqz_y⟩ := ortho_solve hu0 hq₂' hq2z_tan
  -- Let α = ⟨n₂, n₀⟩ and β = ⟨n₂, u₀⟩
  set α := l₂.a * l₀.a + l₂.b * l₀.b
  set β := l₂.a * (-l₀.b) + l₂.b * l₀.a
  have hαβ_sq : α ^ 2 + β ^ 2 = 1 := by
    have : α ^ 2 + β ^ 2 = (l₂.a ^ 2 + l₂.b ^ 2) * (l₀.a ^ 2 + l₀.b ^ 2) := by
      simp only [α, β]; ring
    rw [this, hu2, hu0, one_mul]
  -- Since z, q₂ ∈ l₂, ⟨n₂, q₂ - z⟩ = 0, i.e., -s₀ * α + ε * t₂ * β = 0
  have horth : -s₀ * α + ε * t₂ * β = 0 := by
    have hl₂_diff : l₂.a * (q₂.1 - z.1) + l₂.b * (q₂.2 - z.2) = 0 := by
      simp only [contains] at hl₂z hl₂q₂; linarith
    rw [hqz_x, hqz_y] at hl₂_diff
    simp only [α, β]; linarith
  -- Hence β² * (s₀² + t₂²) = s₀²
  have hβ_sq : β ^ 2 * (s₀ ^ 2 + t₂ ^ 2) = s₀ ^ 2 := by
    have h1 : s₀ * α = ε * t₂ * β := by linarith
    have h2 : s₀ ^ 2 * α ^ 2 = t₂ ^ 2 * β ^ 2 := by
      calc s₀ ^ 2 * α ^ 2 = (s₀ * α) ^ 2 := by ring
        _ = (ε * t₂ * β) ^ 2 := by rw [h1]
        _ = ε ^ 2 * t₂ ^ 2 * β ^ 2 := by ring
        _ = t₂ ^ 2 * β ^ 2 := by rw [hε2, one_mul]
    linear_combination s₀ ^ 2 * hαβ_sq - h2
  -- Compute l₂.sdist q₁ = ⟨n₂, q₁ - q₂⟩ = ε * (t₁ - t₂) * β
  have hsdist_q₁ : l₂.sdist q₁ = ε * (t₁ - t₂) * β := by
    have : l₂.sdist q₁ = l₂.a * (q₁.1 - q₂.1) + l₂.b * (q₁.2 - q₂.2) := by
      simp only [sdist, contains] at hl₂q₂ ⊢; linarith
    rw [this, hdx, hdy]
    simp only [β]; ring
  -- Compare squares: (l₂.dist q₁)² * (s₀² + t₂²) = s₀² * (t₂ - t₁)²
  have hsq_eq : (l₂.dist q₁) ^ 2 * (s₀ ^ 2 + t₂ ^ 2) = s₀ ^ 2 * (t₂ - t₁) ^ 2 := by
    rw [dist_eq_abs_sdist, sq_abs, hsdist_q₁]
    calc (ε * (t₁ - t₂) * β) ^ 2 * (s₀ ^ 2 + t₂ ^ 2)
        = ε ^ 2 * (t₂ - t₁) ^ 2 * (β ^ 2 * (s₀ ^ 2 + t₂ ^ 2)) := by ring
      _ = 1 * (t₂ - t₁) ^ 2 * s₀ ^ 2 := by rw [hε2, hβ_sq]
      _ = s₀ ^ 2 * (t₂ - t₁) ^ 2 := by ring
  have hs₀_pos : 0 < s₀ ^ 2 := sq_pos_of_ne_zero hs₀_ne
  have hdenom_pos : 0 < s₀ ^ 2 + t₂ ^ 2 := by positivity
  have hnot_on : ¬ l₂.contains q₁ := by
    intro hcon
    have h0 : l₂.dist q₁ = 0 := (l₂.dist_eq_zero_iff q₁).mpr hcon
    rw [h0] at hsq_eq
    have hprod_pos : 0 < s₀ ^ 2 * (t₂ - t₁) ^ 2 :=
      mul_pos hs₀_pos (sq_pos_of_pos (sub_pos.mpr ht₁₂))
    linarith
  have hdiff_lt : (t₂ - t₁) ^ 2 < s₀ ^ 2 + t₂ ^ 2 := by
    have h1 : (t₂ - t₁) ^ 2 ≤ t₂ ^ 2 := by nlinarith only [ht₁, ht₁₂]
    linarith only [h1, hs₀_pos]
  have hlt_sq : (l₂.dist q₁) ^ 2 < (l₀.dist z) ^ 2 := by
    have hmul : (l₂.dist q₁) ^ 2 * (s₀ ^ 2 + t₂ ^ 2) < s₀ ^ 2 * (s₀ ^ 2 + t₂ ^ 2) := by
      rw [hsq_eq]; exact mul_lt_mul_of_pos_left hdiff_lt hs₀_pos
    calc (l₂.dist q₁) ^ 2 < s₀ ^ 2 := lt_of_mul_lt_mul_right hmul hdenom_pos.le
      _ = (l₀.dist z) ^ 2 := by rw [dist_eq_abs_sdist, sq_abs]
  have hlt : l₂.dist q₁ < l₀.dist z := by
    have h1 := l₂.dist_nonneg q₁
    have h2 := l₀.dist_nonneg z
    nlinarith only [hlt_sq, h1, h2]
  exact ⟨hnot_on, hlt⟩

end Line2D

/-! ## Section 2: Arrangements, Intersection Points, and Lenchner's Affine Ordinary Point Theorem -/

/-- Haridis's exact definition (arXiv:2011.10700v2, Section 1, p. 4) of an arrangement
`A = (L, P)` of construction lines `L` and registration marks `P` in `ℝ²`:
(1) every point in `P` is a point of intersection of at least two distinct lines in `L`;
(2) any two nonparallel lines in `L` have a unique point of intersection in `P`. -/
structure IsArrangement (L : Finset Line2D) (P : Finset (ℝ × ℝ)) : Prop where
  point_on_two_lines :
    ∀ p ∈ P, ∃ l₁ ∈ L, ∃ l₂ ∈ L, l₁ ≠ l₂ ∧ l₁.contains p ∧ l₂.contains p
  nonparallel_meet_in_P :
    ∀ l₁ ∈ L, ∀ l₂ ∈ L, ¬ l₁.Parallel l₂ → ∃! p, l₁.contains p ∧ l₂.contains p ∧ p ∈ P

/-- The finite set of distinct slopes/directions defined by `L`. -/
noncomputable def distinctSlopes (L : Finset Line2D) : Finset (ℝ × ℝ) :=
  L.image Line2D.slope

/-- The finite set of all pairwise intersection points of nonparallel lines in `L`. -/
noncomputable def interPoints (L : Finset Line2D) : Finset (ℝ × ℝ) :=
  ((L ×ˢ L).filter (fun pair => ¬ pair.1.Parallel pair.2)).image
    (fun pair => pair.1.inter pair.2)

lemma mem_interPoints_iff {L : Finset Line2D} {p : ℝ × ℝ} :
    p ∈ interPoints L ↔
      ∃ l₁ ∈ L, ∃ l₂ ∈ L, ¬ l₁.Parallel l₂ ∧ l₁.contains p ∧ l₂.contains p := by
  simp only [interPoints, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨l₁, l₂, ⟨⟨h₁, h₂⟩, hnp⟩, rfl⟩
    exact ⟨l₁, h₁, l₂, h₂, hnp, Line2D.inter_contains_left hnp, Line2D.inter_contains_right hnp⟩
  · rintro ⟨l₁, h₁, l₂, h₂, hnp, hp₁, hp₂⟩
    exact ⟨l₁, l₂, ⟨⟨h₁, h₂⟩, hnp⟩, (Line2D.eq_inter_of_contains hnp hp₁ hp₂).symm⟩

lemma mem_interPoints_iff_two_lines {L : Finset Line2D} {p : ℝ × ℝ} :
    p ∈ interPoints L ↔
      ∃ l₁ ∈ L, ∃ l₂ ∈ L, l₁ ≠ l₂ ∧ l₁.contains p ∧ l₂.contains p := by
  rw [mem_interPoints_iff]
  constructor
  · rintro ⟨l₁, h₁, l₂, h₂, hnp, hp₁, hp₂⟩
    exact ⟨l₁, h₁, l₂, h₂, fun heq => hnp (heq ▸ Line2D.parallel_refl l₁), hp₁, hp₂⟩
  · rintro ⟨l₁, h₁, l₂, h₂, hne, hp₁, hp₂⟩
    have hnp : ¬ l₁.Parallel l₂ := fun hpar =>
      hne (Line2D.eq_of_parallel_of_contains hpar hp₁ hp₂)
    exact ⟨l₁, h₁, l₂, h₂, hnp, hp₁, hp₂⟩

/-- Every valid Haridis arrangement `(L, P)` has `P = interPoints L`. -/
lemma IsArrangement.points_eq_interPoints {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (h : IsArrangement L P) : P = interPoints L := by
  ext p
  rw [mem_interPoints_iff_two_lines]
  constructor
  · exact h.point_on_two_lines p
  · rintro ⟨l₁, h₁, l₂, h₂, hne, hp₁, hp₂⟩
    have hnp : ¬ l₁.Parallel l₂ := fun hpar =>
      hne (Line2D.eq_of_parallel_of_contains hpar hp₁ hp₂)
    obtain ⟨q, ⟨hq₁, hq₂, hqP⟩, _⟩ := h.nonparallel_meet_in_P l₁ h₁ l₂ h₂ hnp
    have hpq : p = q :=
      (Line2D.eq_inter_of_contains hnp hp₁ hp₂).trans
        (Line2D.eq_inter_of_contains hnp hq₁ hq₂).symm
    exact hpq ▸ hqP

/-- Conversely, `(L, interPoints L)` is always a valid Haridis arrangement. -/
lemma isArrangement_interPoints (L : Finset Line2D) : IsArrangement L (interPoints L) where
  point_on_two_lines := fun _ hp => mem_interPoints_iff_two_lines.mp hp
  nonparallel_meet_in_P := fun l₁ h₁ l₂ h₂ hnp => by
    refine ⟨l₁.inter l₂, ⟨Line2D.inter_contains_left hnp, Line2D.inter_contains_right hnp, ?_⟩, ?_⟩
    · exact mem_interPoints_iff.mpr
        ⟨l₁, h₁, l₂, h₂, hnp, Line2D.inter_contains_left hnp, Line2D.inter_contains_right hnp⟩
    · rintro q ⟨hq₁, hq₂, _⟩
      exact Line2D.eq_inter_of_contains hnp hq₁ hq₂

/-- The lines of `L` passing through a point `p`. -/
noncomputable def linesThrough (L : Finset Line2D) (p : ℝ × ℝ) : Finset Line2D :=
  L.filter (fun l => l.contains p)

lemma interPoints_mono {L₁ L₂ : Finset Line2D} (h : L₁ ⊆ L₂) :
    interPoints L₁ ⊆ interPoints L₂ := by
  intro p hp
  rw [mem_interPoints_iff] at hp ⊢
  rcases hp with ⟨l₁, h₁, l₂, h₂, hnp, hp₁, hp₂⟩
  exact ⟨l₁, h h₁, l₂, h h₂, hnp, hp₁, hp₂⟩

/-- Pigeonhole on 3 pairwise distinct real numbers: some two lie on the same side of `0`. -/
private lemma exists_same_side_of_three {α : Type*} {x y z : α} {f : α → ℝ}
    (hxy : f x ≠ f y) (hxz : f x ≠ f z) (hyz : f y ≠ f z) :
    ∃ a ∈ ({x, y, z} : Finset α), ∃ b ∈ ({x, y, z} : Finset α), ∃ ε : ℝ,
      (ε = 1 ∨ ε = -1) ∧ 0 ≤ ε * f a ∧ ε * f a < ε * f b := by
  have hx : x ∈ ({x, y, z} : Finset α) := by simp
  have hy : y ∈ ({x, y, z} : Finset α) := by simp
  have hz : z ∈ ({x, y, z} : Finset α) := by simp
  by_cases h1 : 0 ≤ f x
  · by_cases h2 : 0 ≤ f y
    · rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨x, hx, y, hy, 1, Or.inl rfl, by linarith, by linarith⟩
      · exact ⟨y, hy, x, hx, 1, Or.inl rfl, by linarith, by linarith⟩
    · by_cases h3 : 0 ≤ f z
      · rcases lt_or_gt_of_ne hxz with h | h
        · exact ⟨x, hx, z, hz, 1, Or.inl rfl, by linarith, by linarith⟩
        · exact ⟨z, hz, x, hx, 1, Or.inl rfl, by linarith, by linarith⟩
      · rcases lt_or_gt_of_ne hyz with h | h
        · exact ⟨z, hz, y, hy, -1, Or.inr rfl, by linarith, by linarith⟩
        · exact ⟨y, hy, z, hz, -1, Or.inr rfl, by linarith, by linarith⟩
  · by_cases h2 : 0 ≤ f y
    · by_cases h3 : 0 ≤ f z
      · rcases lt_or_gt_of_ne hyz with h | h
        · exact ⟨y, hy, z, hz, 1, Or.inl rfl, by linarith, by linarith⟩
        · exact ⟨z, hz, y, hy, 1, Or.inl rfl, by linarith, by linarith⟩
      · rcases lt_or_gt_of_ne hxz with h | h
        · exact ⟨z, hz, x, hx, -1, Or.inr rfl, by linarith, by linarith⟩
        · exact ⟨x, hx, z, hz, -1, Or.inr rfl, by linarith, by linarith⟩
    · rcases lt_or_gt_of_ne hxy with h | h
      · exact ⟨y, hy, x, hx, -1, Or.inr rfl, by linarith, by linarith⟩
      · exact ⟨x, hx, y, hy, -1, Or.inr rfl, by linarith, by linarith⟩

/-- Two distinct points on a line `l` have distinct tangent coordinates along `(-l.b, l.a)`. -/
private lemma tangent_coord_ne {l : Line2D} {p q : ℝ × ℝ}
    (hp : l.contains p) (hq : l.contains q) (hpq : p ≠ q) :
    (-l.b) * p.1 + l.a * p.2 ≠ (-l.b) * q.1 + l.a * q.2 := by
  intro heq
  have hnorm : l.a * (p.1 - q.1) + l.b * (p.2 - q.2) = 0 := by
    simp only [Line2D.contains] at hp hq; linarith
  have htan : (-l.b) * (p.1 - q.1) + l.a * (p.2 - q.2) = 0 := by linarith
  obtain ⟨hx, hy⟩ := ortho_solve l.unit hnorm htan
  exact hpq (Prod.ext (by linarith) (by linarith))

/-- **Lenchner's Affine Ordinary Point Theorem** (sharp dual of Sylvester–Gallai in `ℝ²`):
If `L` is a finite set of lines in `ℝ²` that are neither all parallel nor all concurrent, then
there exists an affine intersection point `p ∈ interPoints L` lying on **exactly two** lines of `L`. -/
theorem exists_ordinary_point {L : Finset Line2D}
    (h_not_par : ∃ l₁ ∈ L, ∃ l₂ ∈ L, ¬ l₁.Parallel l₂)
    (h_not_conc : ∀ p : ℝ × ℝ, ∃ l ∈ L, ¬ l.contains p) :
    ∃ p ∈ interPoints L, (linesThrough L p).card = 2 := by
  -- Nonempty set of non-incident pairs (p, l) ∈ interPoints L × L
  set S : Finset ((ℝ × ℝ) × Line2D) :=
    (interPoints L ×ˢ L).filter (fun pair => ¬ pair.2.contains pair.1)
  have hS_ne : S.Nonempty := by
    rcases h_not_par with ⟨l₁, h₁, l₂, h₂, hnp⟩
    have hp_mem : l₁.inter l₂ ∈ interPoints L :=
      mem_interPoints_iff.mpr
        ⟨l₁, h₁, l₂, h₂, hnp, Line2D.inter_contains_left hnp, Line2D.inter_contains_right hnp⟩
    rcases h_not_conc (l₁.inter l₂) with ⟨l₃, h₃, hnc⟩
    exact ⟨(l₁.inter l₂, l₃), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp_mem, h₃⟩, hnc⟩⟩
  -- Minimize perpendicular distance l.dist p over S
  obtain ⟨⟨p₀, l₀⟩, hmin_mem, hmin_le⟩ :=
    S.exists_min_image (fun pair => pair.2.dist pair.1) hS_ne
  have hp₀_in : p₀ ∈ interPoints L := (Finset.mem_product.mp (Finset.mem_filter.mp hmin_mem).1).1
  have hl₀_in : l₀ ∈ L := (Finset.mem_product.mp (Finset.mem_filter.mp hmin_mem).1).2
  have hp₀_not_on : ¬ l₀.contains p₀ := (Finset.mem_filter.mp hmin_mem).2
  have hmin_spec : ∀ p ∈ interPoints L, ∀ l ∈ L, ¬ l.contains p → l₀.dist p₀ ≤ l.dist p := by
    intro p hp l hl hnc
    exact hmin_le (p, l) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hl⟩, hnc⟩)
  -- Helper: any point z ∈ interPoints L has ≥ 2 lines through it
  have hcard_ge_two : ∀ p ∈ interPoints L, 2 ≤ (linesThrough L p).card := by
    intro p hp
    rcases mem_interPoints_iff_two_lines.mp hp with ⟨la, ha, lb, hb, hne, hpa, hpb⟩
    have hsub : ({la, lb} : Finset Line2D) ⊆ linesThrough L p := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨ha, hpa⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨hb, hpb⟩
    calc 2 = ({la, lb} : Finset Line2D).card := (Finset.card_pair hne).symm
      _ ≤ (linesThrough L p).card := Finset.card_le_card hsub
  -- Split on whether there is a line in L through p₀ parallel to l₀
  by_cases hpar_ex : ∃ l₃ ∈ L, l₃.contains p₀ ∧ l₃.Parallel l₀
  · -- Case 2: there is a line l₃ ∈ L through p₀ parallel to l₀
    rcases hpar_ex with ⟨l₃, hl₃_in, hl₃_p₀, hl₃_par⟩
    have hl₃_ne_l₀ : l₃ ≠ l₀ := fun heq => hp₀_not_on (heq ▸ hl₃_p₀)
    -- Let B be all intersection points lying on l₀ or l₃
    set B : Finset (ℝ × ℝ) :=
      (interPoints L).filter (fun p => l₀.contains p ∨ l₃.contains p)
    have hB_ne : B.Nonempty :=
      ⟨p₀, Finset.mem_filter.mpr ⟨hp₀_in, Or.inr hl₃_p₀⟩⟩
    -- Choose z ∈ B minimizing the tangent coordinate ⟨z, (-l₀.b, l₀.a)⟩
    obtain ⟨z, hz_mem, hz_min⟩ :=
      B.exists_min_image (fun p => (-l₀.b) * p.1 + l₀.a * p.2) hB_ne
    have hz_in : z ∈ interPoints L := (Finset.mem_filter.mp hz_mem).1
    have hz_on : l₀.contains z ∨ l₃.contains z := (Finset.mem_filter.mp hz_mem).2
    -- Identify the line l_own containing z and the opposite parallel line l_opp
    have hpair : ∃ l_own ∈ L, ∃ l_opp ∈ L,
        l_own.contains z ∧ l_own.Parallel l_opp ∧ l_opp.Parallel l₀ ∧
        l_opp.dist z = l₀.dist p₀ ∧ ¬ l_opp.contains z ∧
        (∀ p, l_opp.contains p → p ∈ interPoints L → p ∈ B) := by
      rcases hz_on with hz0 | hz3
      · refine ⟨l₀, hl₀_in, l₃, hl₃_in, hz0, hl₃_par.symm, hl₃_par, ?_, ?_, ?_⟩
        · exact Line2D.dist_parallel_symm hl₃_par.symm hz0 hl₃_p₀
        · intro hz3
          exact hl₃_ne_l₀ (Line2D.eq_of_parallel_of_contains hl₃_par hz3 hz0)
        · intro p hp hpI
          exact Finset.mem_filter.mpr ⟨hpI, Or.inr hp⟩
      · refine ⟨l₃, hl₃_in, l₀, hl₀_in, hz3, hl₃_par, Line2D.parallel_refl l₀, ?_, ?_, ?_⟩
        · exact Line2D.dist_parallel_eq hl₃_par hz3 hl₃_p₀
        · intro hz0
          exact hl₃_ne_l₀ (Line2D.eq_of_parallel_of_contains hl₃_par hz3 hz0)
        · intro p hp hpI
          exact Finset.mem_filter.mpr ⟨hpI, Or.inl hp⟩
    rcases hpair with ⟨l_own, hl_own_in, l_opp, hl_opp_in, hz_own, hpar_oo, hpar_opp0,
      hdist_eq, hz_not_opp, hopp_sub_B⟩
    refine ⟨z, hz_in, ?_⟩
    have hge2 := hcard_ge_two z hz_in
    by_contra hne2
    have h_own_in : l_own ∈ linesThrough L z := Finset.mem_filter.mpr ⟨hl_own_in, hz_own⟩
    have h_other_card : 1 < ((linesThrough L z).erase l_own).card := by
      rw [Finset.card_erase_of_mem h_own_in]; omega
    obtain ⟨la, hla, lb, hlb, hlab⟩ := Finset.one_lt_card.mp h_other_card
    have hla_ne : la ≠ l_own := (Finset.mem_erase.mp hla).1
    have hlb_ne : lb ≠ l_own := (Finset.mem_erase.mp hlb).1
    have hla_L : la ∈ L := (Finset.mem_filter.mp (Finset.mem_erase.mp hla).2).1
    have hla_z : la.contains z := (Finset.mem_filter.mp (Finset.mem_erase.mp hla).2).2
    have hlb_L : lb ∈ L := (Finset.mem_filter.mp (Finset.mem_erase.mp hlb).2).1
    have hlb_z : lb.contains z := (Finset.mem_filter.mp (Finset.mem_erase.mp hlb).2).2
    have hla_np : ¬ la.Parallel l_opp := fun hp =>
      hla_ne (Line2D.eq_of_parallel_of_contains (hp.trans hpar_oo.symm) hla_z hz_own)
    have hlb_np : ¬ lb.Parallel l_opp := fun hp =>
      hlb_ne (Line2D.eq_of_parallel_of_contains (hp.trans hpar_oo.symm) hlb_z hz_own)
    set qa := la.inter l_opp
    set qb := lb.inter l_opp
    have hqa_a : la.contains qa := Line2D.inter_contains_left hla_np
    have hqa_opp : l_opp.contains qa := Line2D.inter_contains_right hla_np
    have hqb_b : lb.contains qb := Line2D.inter_contains_left hlb_np
    have hqb_opp : l_opp.contains qb := Line2D.inter_contains_right hlb_np
    have hqa_I : qa ∈ interPoints L :=
      mem_interPoints_iff.mpr ⟨la, hla_L, l_opp, hl_opp_in, hla_np, hqa_a, hqa_opp⟩
    have hqb_I : qb ∈ interPoints L :=
      mem_interPoints_iff.mpr ⟨lb, hlb_L, l_opp, hl_opp_in, hlb_np, hqb_b, hqb_opp⟩
    have hqa_ne_qb : qa ≠ qb := by
      intro heq
      have hzq : z ≠ qa := fun h => hz_not_opp (h ▸ hqa_opp)
      exact hlab (Line2D.eq_of_contains_two hzq hla_z hqa_a hlb_z (heq ▸ hqb_b))
    rcases (Line2D.parallel_iff_ab l_opp l₀).mp hpar_opp0 with ⟨ha_eq, hb_eq⟩
    have hta_ge : 0 ≤ (-l_opp.b) * (qa.1 - z.1) + l_opp.a * (qa.2 - z.2) := by
      have hle := hz_min qa (hopp_sub_B qa hqa_opp hqa_I)
      rw [ha_eq, hb_eq]; linarith
    have htb_ge : 0 ≤ (-l_opp.b) * (qb.1 - z.1) + l_opp.a * (qb.2 - z.2) := by
      have hle := hz_min qb (hopp_sub_B qb hqb_opp hqb_I)
      rw [ha_eq, hb_eq]; linarith
    have htab_ne : (-l_opp.b) * (qa.1 - z.1) + l_opp.a * (qa.2 - z.2) ≠
        (-l_opp.b) * (qb.1 - z.1) + l_opp.a * (qb.2 - z.2) := by
      intro heq
      exact tangent_coord_ne hqa_opp hqb_opp hqa_ne_qb (by linarith)
    rcases lt_or_gt_of_ne htab_ne with hlt | hgt
    · obtain ⟨hnc, hdlt⟩ := Line2D.kelly_drop (ε := 1) (Or.inl rfl) hz_not_opp
        hqa_opp hqb_opp hlb_z hqb_b (by simpa using hta_ge) (by simpa using hlt)
      have hle := hmin_spec qa hqa_I lb hlb_L hnc
      linarith
    · obtain ⟨hnc, hdlt⟩ := Line2D.kelly_drop (ε := 1) (Or.inl rfl) hz_not_opp
        hqb_opp hqa_opp hla_z hqa_a (by simpa using htb_ge) (by simpa using hgt)
      have hle := hmin_spec qb hqb_I la hla_L hnc
      linarith
  · -- Case 1: no line in L through p₀ is parallel to l₀
    refine ⟨p₀, hp₀_in, ?_⟩
    have hge2 := hcard_ge_two p₀ hp₀_in
    by_contra hne2
    obtain ⟨l₁, hl₁, l₂, hl₂, l₃, hl₃, h12, h13, h23⟩ :
        ∃ l₁ ∈ linesThrough L p₀, ∃ l₂ ∈ linesThrough L p₀, ∃ l₃ ∈ linesThrough L p₀,
          l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := by
      obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp (by omega : 0 < (linesThrough L p₀).card)
      have hc1 : 1 < ((linesThrough L p₀).erase l₁).card := by
        rw [Finset.card_erase_of_mem hl₁]; omega
      obtain ⟨l₂, hl₂, l₃, hl₃, h23⟩ := Finset.one_lt_card.mp hc1
      exact ⟨l₁, hl₁, l₂, (Finset.mem_erase.mp hl₂).2, l₃, (Finset.mem_erase.mp hl₃).2,
        (Finset.mem_erase.mp hl₂).1.symm, (Finset.mem_erase.mp hl₃).1.symm, h23⟩
    have hmem : ∀ l ∈ linesThrough L p₀, l ∈ L ∧ l.contains p₀ ∧ ¬ l.Parallel l₀ := by
      intro l hl
      have ⟨hL, hc⟩ := Finset.mem_filter.mp hl
      exact ⟨hL, hc, fun hp => hpar_ex ⟨l, hL, hc, hp⟩⟩
    let f : Line2D → ℝ := fun l =>
      (-l₀.b) * ((l.inter l₀).1 - p₀.1) + l₀.a * ((l.inter l₀).2 - p₀.2)
    have hf_ne : ∀ la ∈ linesThrough L p₀, ∀ lb ∈ linesThrough L p₀, la ≠ lb → f la ≠ f lb := by
      intro la hla lb hlb hne heq
      obtain ⟨_, hpa, hnpa⟩ := hmem la hla
      obtain ⟨_, hpb, hnpb⟩ := hmem lb hlb
      have hqa0 := Line2D.inter_contains_right hnpa
      have hqb0 := Line2D.inter_contains_right hnpb
      have hqeq : la.inter l₀ = lb.inter l₀ := by
        by_contra hqne
        exact tangent_coord_ne hqa0 hqb0 hqne (by simp only [f] at heq; linarith)
      have hpq : p₀ ≠ la.inter l₀ := fun h => hp₀_not_on (h ▸ hqa0)
      exact hne (Line2D.eq_of_contains_two hpq hpa (Line2D.inter_contains_left hnpa)
        hpb (hqeq ▸ Line2D.inter_contains_left hnpb))
    obtain ⟨la, hla3, lb, hlb3, ε, hε, hle, hlt⟩ :=
      exists_same_side_of_three (x := l₁) (y := l₂) (z := l₃) (f := f)
        (hf_ne l₁ hl₁ l₂ hl₂ h12) (hf_ne l₁ hl₁ l₃ hl₃ h13) (hf_ne l₂ hl₂ l₃ hl₃ h23)
    have hla_in : la ∈ linesThrough L p₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hla3
      rcases hla3 with rfl | rfl | rfl <;> assumption
    have hlb_in : lb ∈ linesThrough L p₀ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlb3
      rcases hlb3 with rfl | rfl | rfl <;> assumption
    obtain ⟨hlaL, _, hnpa⟩ := hmem la hla_in
    obtain ⟨hlbL, hpb, hnpb⟩ := hmem lb hlb_in
    obtain ⟨hnc, hdlt⟩ := Line2D.kelly_drop hε hp₀_not_on
      (Line2D.inter_contains_right hnpa) (Line2D.inter_contains_right hnpb)
      hpb (Line2D.inter_contains_left hnpb) hle hlt
    have hqaI : la.inter l₀ ∈ interPoints L :=
      mem_interPoints_iff.mpr ⟨la, hlaL, l₀, hl₀_in, hnpa,
        Line2D.inter_contains_left hnpa, Line2D.inter_contains_right hnpa⟩
    have hmin := hmin_spec (la.inter l₀) hqaI lb hlbL hnc
    linarith

/-! ## Section 3: Haridis Conjecture 1 (Upper Bound) and Problem 2 (Slope Bounds) -/

/-- Deleting one of the two lines through an ordinary point `p` removes `p` from `interPoints`. -/
private lemma card_interPoints_erase_ordinary {L : Finset Line2D} {p : ℝ × ℝ} {l₁ : Line2D}
    (hp : p ∈ interPoints L) (hord : (linesThrough L p).card = 2)
    (hl₁ : l₁ ∈ linesThrough L p) :
    (interPoints (L.erase l₁)).card + 1 ≤ (interPoints L).card := by
  have hsub : interPoints (L.erase l₁) ⊆ (interPoints L).erase p := by
    intro q hq
    refine Finset.mem_erase.mpr ⟨?_, interPoints_mono (Finset.erase_subset l₁ L) hq⟩
    rintro rfl
    rcases mem_interPoints_iff_two_lines.mp hq with ⟨la, hla, lb, hlb, hne, hpa, hpb⟩
    have hla_ne : la ≠ l₁ := (Finset.mem_erase.mp hla).1
    have hlb_ne : lb ≠ l₁ := (Finset.mem_erase.mp hlb).1
    have hsub3 : ({l₁, la, lb} : Finset Line2D) ⊆ linesThrough L q := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hl₁
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hla).2, hpa⟩
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hlb).2, hpb⟩
    have hcard3 : ({l₁, la, lb} : Finset Line2D).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
      simp [hla_ne.symm, hlb_ne.symm]
    have hle := Finset.card_le_card hsub3
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hp] at this
  have hpos : 1 ≤ (interPoints L).card := Finset.card_pos.mpr ⟨p, hp⟩
  omega

/-- **Core Inductive Theorem (General Upper Bound):**
Any finite set `L` of lines in `ℝ²` that are neither all parallel nor all concurrent
determines at least `|L| - 1` affine intersection points (`|L| ≤ |interPoints L| + 1`). -/
theorem card_le_interPoints_add_one :
    ∀ n : ℕ, ∀ L : Finset Line2D, L.card = n →
      (∃ l₁ ∈ L, ∃ l₂ ∈ L, ¬ l₁.Parallel l₂) →
      (∀ p : ℝ × ℝ, ∃ l ∈ L, ¬ l.contains p) →
      L.card ≤ (interPoints L).card + 1 := by
  intro n
  induction n with
  | zero =>
    intro L hcard hnp _
    rcases hnp with ⟨l₁, hl₁, _⟩
    have : 0 < L.card := Finset.card_pos.mpr ⟨l₁, hl₁⟩
    omega
  | succ m ih =>
    intro L hcard h_not_par h_not_conc
    obtain ⟨p, hp, hord⟩ := exists_ordinary_point h_not_par h_not_conc
    obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp (by omega : 0 < (linesThrough L p).card)
    have hl₁_L : l₁ ∈ L := (Finset.mem_filter.mp hl₁).1
    have hdrop := card_interPoints_erase_ordinary hp hord hl₁
    set L' := L.erase l₁
    have hcard' : L'.card = m := by rw [Finset.card_erase_of_mem hl₁_L, hcard]; omega
    -- Case A: all lines in L' are parallel
    by_cases hpar' : ∀ la ∈ L', ∀ lb ∈ L', la.Parallel lb
    · -- Then l₁ is nonparallel to every line in L', producing |L'| distinct points on l₁
      have hnp_all : ∀ l ∈ L', ¬ l.Parallel l₁ := by
        intro l hl hp_l
        rcases h_not_par with ⟨la, hla, lb, hlb, hnp_ab⟩
        have hpar_la : la.Parallel l₁ := by
          by_cases h1 : la = l₁
          · exact h1 ▸ Line2D.parallel_refl _
          · exact (hpar' la (Finset.mem_erase.mpr ⟨h1, hla⟩) l hl).trans hp_l
        have hpar_lb : lb.Parallel l₁ := by
          by_cases h2 : lb = l₁
          · exact h2 ▸ Line2D.parallel_refl _
          · exact (hpar' lb (Finset.mem_erase.mpr ⟨h2, hlb⟩) l hl).trans hp_l
        exact hnp_ab (hpar_la.trans hpar_lb.symm)
      have hinj : Set.InjOn (fun l => l.inter l₁) (L' : Set Line2D) := by
        intro la hla lb hlb heq
        dsimp only at heq
        have hqa : la.contains (la.inter l₁) := Line2D.inter_contains_left (hnp_all la hla)
        have hqb : lb.contains (la.inter l₁) := heq ▸ Line2D.inter_contains_left (hnp_all lb hlb)
        exact Line2D.eq_of_parallel_of_contains (hpar' la hla lb hlb) hqa hqb
      have hsub : L'.image (fun l => l.inter l₁) ⊆ interPoints L := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨l, hl, rfl⟩
        exact mem_interPoints_iff.mpr ⟨l, Finset.mem_of_mem_erase hl, l₁, hl₁_L, hnp_all l hl,
          Line2D.inter_contains_left (hnp_all l hl), Line2D.inter_contains_right (hnp_all l hl)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj] at hle
      omega
    -- Case B: all lines in L' are concurrent at some point q
    · by_cases hconc' : ∃ q : ℝ × ℝ, ∀ l ∈ L', l.contains q
      · rcases hconc' with ⟨q, hq⟩
        have hq_not_l₁ : ¬ l₁.contains q := by
          intro hql₁
          rcases h_not_conc q with ⟨l, hl, hnl⟩
          by_cases h1 : l = l₁
          · exact hnl (h1 ▸ hql₁)
          · exact hnl (hq l (Finset.mem_erase.mpr ⟨h1, hl⟩))
        have hq_in : q ∈ interPoints L := by
          push Not at hpar'
          rcases hpar' with ⟨la, hla, lb, hlb, hnp⟩
          exact mem_interPoints_iff.mpr ⟨la, Finset.mem_of_mem_erase hla,
            lb, Finset.mem_of_mem_erase hlb, hnp, hq la hla, hq lb hlb⟩
        set S' := L'.filter (fun l => ¬ l.Parallel l₁)
        -- At most one line in L' can be parallel to l₁ (since all pass through q)
        have hpar_le_one : (L'.filter (fun l => l.Parallel l₁)).card ≤ 1 := by
          refine Finset.card_le_one.mpr ?_
          intro la hla lb hlb
          have ⟨hla', hpa⟩ := Finset.mem_filter.mp hla
          have ⟨hlb', hpb⟩ := Finset.mem_filter.mp hlb
          exact Line2D.eq_of_parallel_of_contains (hpa.trans hpb.symm) (hq la hla') (hq lb hlb')
        have hS'_card : L'.card ≤ S'.card + 1 := by
          have hpart := Finset.card_filter_add_card_filter_not (s := L')
            (p := fun l => l.Parallel l₁)
          change (L'.filter (fun l => l.Parallel l₁)).card + S'.card = L'.card at hpart
          omega
        have hinj : Set.InjOn (fun l => l.inter l₁) (S' : Set Line2D) := by
          intro la hla lb hlb heq
          dsimp only at heq
          have ⟨hla', hnpa⟩ := Finset.mem_filter.mp hla
          have ⟨hlb', hnpb⟩ := Finset.mem_filter.mp hlb
          have hq_ne : q ≠ la.inter l₁ := fun h =>
            hq_not_l₁ (h ▸ Line2D.inter_contains_right hnpa)
          exact Line2D.eq_of_contains_two hq_ne (hq la hla') (Line2D.inter_contains_left hnpa)
            (hq lb hlb') (heq ▸ Line2D.inter_contains_left hnpb)
        have hq_not_im : q ∉ S'.image (fun l => l.inter l₁) := by
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨l, hl, heq⟩
          have hnp := (Finset.mem_filter.mp hl).2
          exact hq_not_l₁ (heq ▸ Line2D.inter_contains_right hnp)
        have hsub : insert q (S'.image (fun l => l.inter l₁)) ⊆ interPoints L := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hq_in
          · rcases Finset.mem_image.mp hx' with ⟨l, hl, rfl⟩
            have ⟨hl', hnp⟩ := Finset.mem_filter.mp hl
            exact mem_interPoints_iff.mpr ⟨l, Finset.mem_of_mem_erase hl', l₁, hl₁_L, hnp,
              Line2D.inter_contains_left hnp, Line2D.inter_contains_right hnp⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hq_not_im, Finset.card_image_of_injOn hinj] at hle
        omega
      -- Case C: L' is neither all parallel nor all concurrent -> apply IH!
      · push Not at hpar' hconc'
        have hih := ih L' hcard' hpar' hconc'
        omega

/-- **Core Inductive Theorem (Pairwise Nonparallel Case):**
If all lines in `L` are pairwise nonparallel (no two share a slope) and not all concurrent,
then `|L| ≤ |interPoints L|`. -/
theorem card_le_interPoints_of_pairwise_not_parallel :
    ∀ n : ℕ, ∀ L : Finset Line2D, L.card = n →
      (∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → ¬ l₁.Parallel l₂) →
      (∀ p : ℝ × ℝ, ∃ l ∈ L, ¬ l.contains p) →
      L.card ≤ (interPoints L).card := by
  intro n
  induction n with
  | zero =>
    intro L hcard _ _
    omega
  | succ m ih =>
    intro L hcard hpw h_not_conc
    -- L must have at least 3 lines (0, 1, 2 lines are always concurrent!)
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm_le : m ≤ 1 := by omega
      interval_cases m
      · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hcard
        let p : ℝ × ℝ := (l.c * l.a, l.c * l.b)
        have hp : l.contains p := by simp [Line2D.contains, p]; linear_combination l.c * l.unit
        rcases h_not_conc p with ⟨l', hl', hnl'⟩
        rw [hl, Finset.mem_singleton] at hl'
        exact hnl' (hl' ▸ hp)
      · obtain ⟨la, lb, hne, hpair⟩ := Finset.card_eq_two.mp hcard
        have hnp : ¬ la.Parallel lb := hpw la (by simp [hpair]) lb (by simp [hpair]) hne
        rcases h_not_conc (la.inter lb) with ⟨l', hl', hnl'⟩
        rw [hpair] at hl'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
        rcases hl' with rfl | rfl
        · exact hnl' (Line2D.inter_contains_left hnp)
        · exact hnl' (Line2D.inter_contains_right hnp)
    have h_not_par : ∃ l₁ ∈ L, ∃ l₂ ∈ L, ¬ l₁.Parallel l₂ := by
      obtain ⟨la, hla, lb, hlb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      exact ⟨la, hla, lb, hlb, hpw la hla lb hlb hne⟩
    obtain ⟨p, hp, hord⟩ := exists_ordinary_point h_not_par h_not_conc
    obtain ⟨l₁, hl₁⟩ := Finset.card_pos.mp (by omega : 0 < (linesThrough L p).card)
    have hl₁_L : l₁ ∈ L := (Finset.mem_filter.mp hl₁).1
    have hdrop := card_interPoints_erase_ordinary hp hord hl₁
    set L' := L.erase l₁
    have hcard' : L'.card = m := by rw [Finset.card_erase_of_mem hl₁_L, hcard]; omega
    have hpw' : ∀ la ∈ L', ∀ lb ∈ L', la ≠ lb → ¬ la.Parallel lb :=
      fun la hla lb hlb hne =>
        hpw la (Finset.mem_of_mem_erase hla) lb (Finset.mem_of_mem_erase hlb) hne
    by_cases hconc' : ∃ q : ℝ × ℝ, ∀ l ∈ L', l.contains q
    · rcases hconc' with ⟨q, hq⟩
      have hq_not_l₁ : ¬ l₁.contains q := by
        intro hql₁
        rcases h_not_conc q with ⟨l, hl, hnl⟩
        by_cases h1 : l = l₁
        · exact hnl (h1 ▸ hql₁)
        · exact hnl (hq l (Finset.mem_erase.mpr ⟨h1, hl⟩))
      have hq_in : q ∈ interPoints L := by
        obtain ⟨la, hla, lb, hlb, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < L'.card)
        exact mem_interPoints_iff.mpr ⟨la, Finset.mem_of_mem_erase hla,
          lb, Finset.mem_of_mem_erase hlb, hpw' la hla lb hlb hne, hq la hla, hq lb hlb⟩
      have hnp_all : ∀ l ∈ L', ¬ l.Parallel l₁ := fun l hl =>
        hpw l (Finset.mem_of_mem_erase hl) l₁ hl₁_L (Finset.mem_erase.mp hl).1
      have hinj : Set.InjOn (fun l => l.inter l₁) (L' : Set Line2D) := by
        intro la hla lb hlb heq
        dsimp only at heq
        have hq_ne : q ≠ la.inter l₁ := fun h =>
          hq_not_l₁ (h ▸ Line2D.inter_contains_right (hnp_all la hla))
        exact Line2D.eq_of_contains_two hq_ne (hq la hla) (Line2D.inter_contains_left (hnp_all la hla))
          (hq lb hlb) (heq ▸ Line2D.inter_contains_left (hnp_all lb hlb))
      have hq_not_im : q ∉ L'.image (fun l => l.inter l₁) := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨l, hl, heq⟩
        exact hq_not_l₁ (heq ▸ Line2D.inter_contains_right (hnp_all l hl))
      have hsub : insert q (L'.image (fun l => l.inter l₁)) ⊆ interPoints L := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hq_in
        · rcases Finset.mem_image.mp hx' with ⟨l, hl, rfl⟩
          exact mem_interPoints_iff.mpr ⟨l, Finset.mem_of_mem_erase hl, l₁, hl₁_L, hnp_all l hl,
            Line2D.inter_contains_left (hnp_all l hl), Line2D.inter_contains_right (hnp_all l hl)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hq_not_im, Finset.card_image_of_injOn hinj] at hle
      omega
    · push Not at hconc'
      have hih := ih L' hcard' hpw' hconc'
      omega

/-- Helper: any arrangement with `|P| ≥ 2` is neither all parallel nor all concurrent. -/
lemma arrangement_not_par_not_conc {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (hA : IsArrangement L P) (hk : 2 ≤ P.card) :
    (∃ l₁ ∈ L, ∃ l₂ ∈ L, ¬ l₁.Parallel l₂) ∧ (∀ p : ℝ × ℝ, ∃ l ∈ L, ¬ l.contains p) := by
  have hPeq := hA.points_eq_interPoints
  constructor
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    rw [hPeq, mem_interPoints_iff] at hp
    rcases hp with ⟨l₁, h₁, l₂, h₂, hnp, _, _⟩
    exact ⟨l₁, h₁, l₂, h₂, hnp⟩
  · intro q
    by_contra hall
    push Not at hall
    have hsub : P ⊆ {q} := by
      intro p hp
      rw [hPeq, mem_interPoints_iff] at hp
      rcases hp with ⟨l₁, h₁, l₂, h₂, hnp, hp₁, hp₂⟩
      rw [Finset.mem_singleton]
      exact (Line2D.eq_inter_of_contains hnp hp₁ hp₂).trans
        (Line2D.eq_inter_of_contains hnp (hall l₁ h₁) (hall l₂ h₂)).symm
    have hle := Finset.card_le_card hsub
    simp at hle
    omega

/-- **Haridis Conjecture 1 (arXiv:2011.10700v2, Section 4, p. 11):**
At most `k + 1` construction lines are determined by `k ≥ 3` (in fact `k ≥ 2`) registration marks
in the Euclidean plane. -/
theorem haridis_conjecture_1 {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (hA : IsArrangement L P) (hk : 2 ≤ P.card) :
    L.card ≤ P.card + 1 := by
  obtain ⟨hnp, hnc⟩ := arrangement_not_par_not_conc hA hk
  rw [hA.points_eq_interPoints]
  exact card_le_interPoints_add_one L.card L rfl hnp hnc

/-- **Haridis Problem 2 (arXiv:2011.10700v2, Section 2 & Section 4, p. 11):**
Any arrangement `(L, P)` with `k = |P| ≥ 2` (in particular `k ≥ 3`) determines at least `2`
and at most `k` distinct slopes. -/
theorem haridis_problem_2_slope_bounds {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (hA : IsArrangement L P) (hk : 2 ≤ P.card) :
    2 ≤ (distinctSlopes L).card ∧ (distinctSlopes L).card ≤ P.card := by
  obtain ⟨hnp, hnc⟩ := arrangement_not_par_not_conc hA hk
  constructor
  · rcases hnp with ⟨l₁, h₁, l₂, h₂, hne_par⟩
    have hsub : ({l₁.slope, l₂.slope} : Finset (ℝ × ℝ)) ⊆ distinctSlopes L := by
      intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact Finset.mem_image_of_mem _ h₁
      · exact Finset.mem_image_of_mem _ h₂
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair hne_par] at hle
    exact hle
  · have hle_L : (distinctSlopes L).card ≤ L.card := Finset.card_image_le
    by_cases hlt : (distinctSlopes L).card < L.card
    · have hc1 := haridis_conjecture_1 hA hk
      omega
    · have heq : (distinctSlopes L).card = L.card := by omega
      have hinj : Set.InjOn Line2D.slope (L : Set Line2D) :=
        Finset.injOn_of_card_image_eq heq
      have hpw : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → ¬ l₁.Parallel l₂ :=
        fun l₁ h₁ l₂ h₂ hne hpar => hne (hinj h₁ h₂ hpar)
      rw [heq, hA.points_eq_interPoints]
      exact card_le_interPoints_of_pairwise_not_parallel L.card L rfl hpw hnc

/-! ## Section 4: Problem 1 Exact Lower Bound & Sharpness Constructions -/

/-- **Haridis Problem 1 Lower Bound:**
Any arrangement `(L, P)` with `n = |L|` construction lines has at most `n.choose 2`
registration marks (`|P| ≤ |L|.choose 2`). -/
theorem haridis_problem_1_lower_bound {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (hA : IsArrangement L P) :
    P.card ≤ L.card.choose 2 := by
  -- Map each point p ∈ P to an unordered 2-element subset {l₁, l₂} ⊆ L meeting at p
  have hchoice : ∀ p ∈ P, ∃ s ∈ L.powersetCard 2, ∀ l ∈ s, l.contains p := by
    intro p hp
    rcases hA.point_on_two_lines p hp with ⟨l₁, h₁, l₂, h₂, hne, hp₁, hp₂⟩
    refine ⟨{l₁, l₂}, Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  choose f hf_mem hf_cont using hchoice
  have hinj : ∀ p₁ (hp₁ : p₁ ∈ P), ∀ p₂ (hp₂ : p₂ ∈ P), f p₁ hp₁ = f p₂ hp₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ hfeq
    have hcard2 : (f p₁ hp₁).card = 2 := (Finset.mem_powersetCard.mp (hf_mem p₁ hp₁)).2
    obtain ⟨la, lb, hne, hpair⟩ := Finset.card_eq_two.mp hcard2
    have hla1 : la.contains p₁ := hf_cont p₁ hp₁ la (by simp [hpair])
    have hlb1 : lb.contains p₁ := hf_cont p₁ hp₁ lb (by simp [hpair])
    have hla2 : la.contains p₂ := hf_cont p₂ hp₂ la (by rw [← hfeq]; simp [hpair])
    have hlb2 : lb.contains p₂ := hf_cont p₂ hp₂ lb (by rw [← hfeq]; simp [hpair])
    by_contra hpne
    exact hne (Line2D.eq_of_contains_two hpne hla1 hla2 hlb1 hlb2)
  calc P.card
      = (P.attach.image (fun p => f p.1 p.2)).card := by
        rw [Finset.card_image_of_injective, Finset.card_attach]
        intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
        exact Subtype.ext (hinj p₁ hp₁ p₂ hp₂ heq)
    _ ≤ (L.powersetCard 2).card := Finset.card_le_card (by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨⟨p, hp⟩, _, rfl⟩
        exact hf_mem p hp)
    _ = L.card.choose 2 := Finset.card_powersetCard 2 L

/-- Canonical vertical line `x = c`. -/
def vline (c : ℝ) : Line2D :=
  ⟨1, 0, c, by ring, Or.inl one_pos⟩

/-- Canonical horizontal line `y = c`. -/
def hline (c : ℝ) : Line2D :=
  ⟨0, 1, c, by ring, Or.inr ⟨rfl, rfl⟩⟩

lemma vline_contains (c : ℝ) (p : ℝ × ℝ) : (vline c).contains p ↔ p.1 = c := by
  simp [vline, Line2D.contains]

lemma hline_contains (c : ℝ) (p : ℝ × ℝ) : (hline c).contains p ↔ p.2 = c := by
  simp [hline, Line2D.contains]

lemma vline_inj : Function.Injective vline := by
  intro c₁ c₂ h; exact congr_arg Line2D.c h

lemma vline_ne_hline (c₁ c₂ : ℝ) : vline c₁ ≠ hline c₂ := by
  intro h; have := congr_arg Line2D.a h; simp [vline, hline] at this

lemma vline_not_parallel_hline (c₁ c₂ : ℝ) : ¬ (vline c₁).Parallel (hline c₂) := by
  intro h; have := congr_arg Prod.fst h; simp [vline, hline, Line2D.slope] at this

/-- **Sharpness Construction 1 (Railtrack):**
For every `k ≥ 2`, there exists an arrangement `(L, P)` with `|P| = k`, `|L| = k + 1`,
and `|distinctSlopes L| = 2`, proving tightness of both `|L| ≤ k + 1` and `|D| ≥ 2`. -/
theorem exists_railtrack (k : ℕ) (hk : 2 ≤ k) :
    ∃ L P, IsArrangement L P ∧ P.card = k ∧ L.card = k + 1 ∧ (distinctSlopes L).card = 2 := by
  let V : Finset Line2D := (Finset.range k).image (fun i : ℕ => vline (i : ℝ))
  let L : Finset Line2D := insert (hline 0) V
  let P : Finset (ℝ × ℝ) := (Finset.range k).image (fun i : ℕ => ((i : ℝ), (0 : ℝ)))
  have hnot : hline 0 ∉ V := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact vline_ne_hline (i : ℝ) 0 hi
  have hV_card : V.card = k := by
    rw [Finset.card_image_of_injective _ (fun i j h => Nat.cast_injective (vline_inj h)),
      Finset.card_range]
  have hL_card : L.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hnot, hV_card]
  have hP_card : P.card = k := by
    rw [Finset.card_image_of_injective, Finset.card_range]
    intro i j hij
    exact Nat.cast_injective (congr_arg Prod.fst hij)
  have hP_eq : P = interPoints L := by
    ext p
    rw [mem_interPoints_iff]
    constructor
    · intro hp
      rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
      exact ⟨vline (i : ℝ), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi),
        hline 0, Finset.mem_insert_self _ _, vline_not_parallel_hline _ _,
        by simp [vline_contains], by simp [hline_contains]⟩
    · rintro ⟨l₁, h₁, l₂, h₂, hnp, hp₁, hp₂⟩
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact absurd (Line2D.parallel_refl _) hnp
      · rcases Finset.mem_image.mp h₂' with ⟨i, hi, rfl⟩
        rw [hline_contains] at hp₁; rw [vline_contains] at hp₂
        exact Finset.mem_image.mpr ⟨i, hi, Prod.ext hp₂.symm hp₁.symm⟩
      · rcases Finset.mem_image.mp h₁' with ⟨i, hi, rfl⟩
        rw [vline_contains] at hp₁; rw [hline_contains] at hp₂
        exact Finset.mem_image.mpr ⟨i, hi, Prod.ext hp₁.symm hp₂.symm⟩
      · rcases Finset.mem_image.mp h₁' with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h₂' with ⟨j, _, rfl⟩
        exact absurd rfl hnp
  have hD_eq : distinctSlopes L = {((0 : ℝ), (1 : ℝ)), ((1 : ℝ), (0 : ℝ))} := by
    ext s
    simp only [distinctSlopes, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨l, hl, rfl⟩
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · left; rfl
      · rcases Finset.mem_image.mp hl' with ⟨i, _, rfl⟩; right; rfl
    · rintro (rfl | rfl)
      · exact ⟨hline 0, Finset.mem_insert_self _ _, rfl⟩
      · exact ⟨vline 0, Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩), rfl⟩
  refine ⟨L, P, hP_eq ▸ isArrangement_interPoints L, hP_card, hL_card, ?_⟩
  rw [hD_eq, Finset.card_pair]
  intro h; have := congr_arg Prod.fst h; norm_num at this

/-- Line connecting `(0, 1)` to `(t, 0)` (equation `x + t * y = t`). -/
noncomputable def rayLine (t : ℝ) : Line2D :=
  Line2D.mkNormalized 1 t t (by positivity)

lemma rayLine_contains (t : ℝ) (p : ℝ × ℝ) :
    (rayLine t).contains p ↔ p.1 + t * p.2 = t := by
  rw [rayLine, Line2D.mkNormalized_contains, one_mul]

lemma rayLine_slope_eq_iff (t₁ t₂ : ℝ) :
    (rayLine t₁).Parallel (rayLine t₂) ↔ t₁ = t₂ := by
  rw [Line2D.parallel_iff_det_zero]
  have hr₁ : 0 < Real.sqrt (1 ^ 2 + t₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hr₂ : 0 < Real.sqrt (1 ^ 2 + t₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  simp only [rayLine, Line2D.mkNormalized, one_pos, ↓reduceDIte, Line2D.det]
  constructor
  · intro h
    have hmul : (1 / Real.sqrt (1 ^ 2 + t₁ ^ 2) * (t₂ / Real.sqrt (1 ^ 2 + t₂ ^ 2)) -
        t₁ / Real.sqrt (1 ^ 2 + t₁ ^ 2) * (1 / Real.sqrt (1 ^ 2 + t₂ ^ 2))) *
        (Real.sqrt (1 ^ 2 + t₁ ^ 2) * Real.sqrt (1 ^ 2 + t₂ ^ 2)) = 0 := by rw [h, zero_mul]
    have h1 := hr₁.ne'
    have h2 := hr₂.ne'
    field_simp at hmul
    linarith
  · rintro rfl; ring

lemma rayLine_not_parallel_hline (t c : ℝ) : ¬ (rayLine t).Parallel (hline c) := by
  intro h
  have ha := congr_arg Prod.fst h
  have hr : 0 < Real.sqrt (1 ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  simp only [rayLine, Line2D.mkNormalized, one_pos, ↓reduceDIte, hline, Line2D.slope] at ha
  have hpos : (0 : ℝ) < 1 / Real.sqrt (1 ^ 2 + t ^ 2) := div_pos one_pos hr
  linarith

/-- **Sharpness Construction 2 (Near-Pencil):**
For every `k ≥ 3`, there exists an arrangement `(L, P)` with `|P| = k`, `|L| = k`, and
`|distinctSlopes L| = k` (attaining the slope upper bound `|D| = k`). -/
theorem exists_near_pencil (k : ℕ) (hk : 3 ≤ k) :
    ∃ L P, IsArrangement L P ∧ P.card = k ∧ L.card = k ∧ (distinctSlopes L).card = k := by
  let rays : Finset Line2D := (Finset.range (k - 1)).image (fun i : ℕ => rayLine (i : ℝ))
  let L : Finset Line2D := insert (hline 0) rays
  let basePts : Finset (ℝ × ℝ) := (Finset.range (k - 1)).image (fun i : ℕ => ((i : ℝ), (0 : ℝ)))
  let P : Finset (ℝ × ℝ) := insert ((0 : ℝ), (1 : ℝ)) basePts
  have hray_inj : Function.Injective (fun i : ℕ => rayLine (i : ℝ)) := by
    intro i j hij
    exact Nat.cast_injective ((rayLine_slope_eq_iff _ _).mp (congr_arg Line2D.slope hij))
  have hnot_h : hline 0 ∉ rays := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    exact rayLine_not_parallel_hline (i : ℝ) 0 (congr_arg Line2D.slope hi)
  have hL_card : L.card = k := by
    rw [Finset.card_insert_of_notMem hnot_h, Finset.card_image_of_injective _ hray_inj,
      Finset.card_range]
    omega
  have hnot_apex : ((0 : ℝ), (1 : ℝ)) ∉ basePts := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    have := congr_arg Prod.snd hi; norm_num at this
  have hP_card : P.card = k := by
    rw [Finset.card_insert_of_notMem hnot_apex, Finset.card_image_of_injective, Finset.card_range]
    · omega
    · intro i j hij; exact Nat.cast_injective (congr_arg Prod.fst hij)
  have hpw : Set.InjOn Line2D.slope (L : Set Line2D) := by
    intro l₁ h₁ l₂ h₂ hpar
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · rfl
    · rcases Finset.mem_image.mp h₂' with ⟨j, _, rfl⟩
      exact absurd hpar.symm (rayLine_not_parallel_hline _ _)
    · rcases Finset.mem_image.mp h₁' with ⟨i, _, rfl⟩
      exact absurd hpar (rayLine_not_parallel_hline _ _)
    · rcases Finset.mem_image.mp h₁' with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h₂' with ⟨j, _, rfl⟩
      have := (rayLine_slope_eq_iff _ _).mp hpar
      rw [this]
  have hD_card : (distinctSlopes L).card = k := by
    rw [distinctSlopes, Finset.card_image_of_injOn hpw, hL_card]
  have hP_eq : P = interPoints L := by
    ext p
    rw [mem_interPoints_iff]
    constructor
    · intro hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact ⟨rayLine 0, Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩),
          rayLine 1, Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩),
          by rw [rayLine_slope_eq_iff]; norm_num,
          by rw [rayLine_contains]; norm_num, by rw [rayLine_contains]; norm_num⟩
      · rcases Finset.mem_image.mp hp' with ⟨i, hi, rfl⟩
        exact ⟨rayLine (i : ℝ), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi),
          hline 0, Finset.mem_insert_self _ _, rayLine_not_parallel_hline _ _,
          by rw [rayLine_contains]; ring, by rw [hline_contains]⟩
    · rintro ⟨l₁, h₁, l₂, h₂, hnp, hp₁, hp₂⟩
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact absurd (Line2D.parallel_refl _) hnp
      · rcases Finset.mem_image.mp h₂' with ⟨j, hj, rfl⟩
        rw [hline_contains] at hp₁; rw [rayLine_contains] at hp₂
        have hx : p.1 = (j : ℝ) := by rw [hp₁] at hp₂; linarith
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, Prod.ext hx.symm hp₁.symm⟩)
      · rcases Finset.mem_image.mp h₁' with ⟨i, hi, rfl⟩
        rw [rayLine_contains] at hp₁; rw [hline_contains] at hp₂
        have hx : p.1 = (i : ℝ) := by rw [hp₂] at hp₁; linarith
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, Prod.ext hx.symm hp₂.symm⟩)
      · rcases Finset.mem_image.mp h₁' with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h₂' with ⟨j, _, rfl⟩
        have hij : (i : ℝ) ≠ (j : ℝ) := mt (rayLine_slope_eq_iff _ _).mpr hnp
        rw [rayLine_contains] at hp₁ hp₂
        have hy : p.2 = 1 := by
          have : ((i : ℝ) - (j : ℝ)) * (p.2 - 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact absurd (sub_eq_zero.mp h) hij
          · linarith
        have hx : p.1 = 0 := by rw [hy] at hp₁; linarith
        have hp_eq : p = (0, 1) := Prod.ext hx hy
        rw [hp_eq]
        exact Finset.mem_insert_self _ _
  exact ⟨L, P, hP_eq ▸ isArrangement_interPoints L, hP_card, hL_card, hD_card⟩

/-- Line with positive normal slope index `m : ℕ` (`a > 0`) and normalized offset `c : ℝ`:
equation `((m + 1) / r) * x + (-1 / r) * y = c`, where `r = √((m + 1)² + 1)`. -/
noncomputable def slopedLine (m : ℕ) (c : ℝ) : Line2D :=
  let r := Real.sqrt (((m : ℝ) + 1) ^ 2 + 1)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = ((m : ℝ) + 1) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  ⟨((m : ℝ) + 1) / r, -1 / r, c, by field_simp; linarith, Or.inl (div_pos (by positivity) hr_pos)⟩

lemma slopedLine_parallel_iff (m₁ m₂ : ℕ) (c₁ c₂ : ℝ) :
    (slopedLine m₁ c₁).Parallel (slopedLine m₂ c₂) ↔ m₁ = m₂ := by
  rw [Line2D.parallel_iff_det_zero]
  have hr₁ : 0 < Real.sqrt (((m₁ : ℝ) + 1) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have hr₂ : 0 < Real.sqrt (((m₂ : ℝ) + 1) ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  simp only [slopedLine, Line2D.det]
  constructor
  · intro h
    have hmul : ((((m₁ : ℝ) + 1) / Real.sqrt (((m₁ : ℝ) + 1) ^ 2 + 1)) *
        (-1 / Real.sqrt (((m₂ : ℝ) + 1) ^ 2 + 1)) -
        (-1 / Real.sqrt (((m₁ : ℝ) + 1) ^ 2 + 1)) *
        (((m₂ : ℝ) + 1) / Real.sqrt (((m₂ : ℝ) + 1) ^ 2 + 1))) *
        (Real.sqrt (((m₁ : ℝ) + 1) ^ 2 + 1) * Real.sqrt (((m₂ : ℝ) + 1) ^ 2 + 1)) = 0 := by
      rw [h, zero_mul]
    have h1 := hr₁.ne'
    have h2 := hr₂.ne'
    field_simp at hmul
    exact Nat.cast_injective (by linarith : (m₁ : ℝ) = (m₂ : ℝ))
  · rintro rfl; ring

/-- Count of unordered pairs `(i, j)` with `i < j` in a list of slope indices having `ms[i] ≠ ms[j]`. -/
def nonparallelPairCount : List ℕ → ℕ
  | [] => 0
  | m :: ms => (ms.countP (fun x => x != m)) + nonparallelPairCount ms

/-- **General Position Line Realization:**
For any list `ms : List ℕ` of prescribed parallel-class labels, there exists a finite set
`L : Finset Line2D` with `|L| = ms.length` and `|interPoints L| = nonparallelPairCount ms`
(attained by inductively choosing intercepts avoiding all existing lines and intersections). -/
private lemma exists_general_lines_with_slopes :
    ∀ ms : List ℕ, ∃ f : Fin ms.length → Line2D,
      Function.Injective f ∧
      (∀ i : Fin ms.length, ∃ c : ℝ, f i = slopedLine (ms.get i) c) ∧
      (∀ i j k : Fin ms.length, i ≠ j → k ≠ i → k ≠ j → ¬ (f i).Parallel (f j) →
        ¬ (f k).contains ((f i).inter (f j))) := by
  intro ms
  induction ms with
  | nil =>
    exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | cons m rest ih =>
    rcases ih with ⟨f, hfinj, hfslope, hfnoconc⟩
    -- Build finite set of existing lines and existing intersection points
    let Lrest : Finset Line2D := Finset.univ.image f
    let Prest : Finset (ℝ × ℝ) := interPoints Lrest
    let l0 := slopedLine m 0
    -- Forbidden offsets c: existing line offsets and offsets hitting any p ∈ Prest
    let forb : Finset ℝ :=
      (Lrest.image Line2D.c) ∪ (Prest.image (fun p => l0.a * p.1 + l0.b * p.2))
    obtain ⟨c, hc_not⟩ := Infinite.exists_notMem_finset forb
    let lnew := slopedLine m c
    have hlnew_ab : lnew.a = l0.a ∧ lnew.b = l0.b := ⟨rfl, rfl⟩
    have hlnew_not_Lrest : ∀ j : Fin rest.length, lnew ≠ f j := by
      intro j heq
      have hc_in : c ∈ forb := by
        refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f j, Finset.mem_image_of_mem _ (Finset.mem_univ j), ?_⟩)
        rw [← heq]; rfl
      exact hc_not hc_in
    have hlnew_not_Prest : ∀ p ∈ Prest, ¬ lnew.contains p := by
      intro p hp hcon
      have hc_in : c ∈ forb := by
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, ?_⟩)
        simp only [Line2D.contains, hlnew_ab.1, hlnew_ab.2] at hcon
        exact hcon
      exact hc_not hc_in
    let g : Fin (m :: rest).length → Line2D := Fin.cases lnew f
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i j hij
      refine Fin.cases (motive := fun i => ∀ j, g i = g j → i = j) ?_ ?_ i j hij
      · intro j hj
        refine Fin.cases (fun _ => rfl) (fun j' hj' => absurd hj' (hlnew_not_Lrest j')) j hj
      · intro i' j hj
        refine Fin.cases (fun h0 => absurd h0.symm (hlnew_not_Lrest i'))
          (fun j' hj' => congr_arg Fin.succ (hfinj hj')) j hj
    · intro i
      refine Fin.cases ⟨c, rfl⟩ (fun i' => hfslope i') i
    · intro i j k hij hki hkj hnp hcon
      -- Check whether any of i, j, k is 0
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact hij rfl
        | succ j' =>
          cases k using Fin.cases with
          | zero => exact hki rfl
          | succ k' =>
            have hjk : j' ≠ k' := fun h => hkj (congr_arg Fin.succ h.symm)
            -- f j' and f k' both contain p = lnew.inter (f j'), so p ∈ Prest, contradicting hlnew_not_Prest!
            set p := lnew.inter (f j')
            have hp_new : lnew.contains p := Line2D.inter_contains_left hnp
            have hp_j : (f j').contains p := Line2D.inter_contains_right hnp
            have hp_k : (f k').contains p := hcon
            have hp_in : p ∈ Prest := mem_interPoints_iff_two_lines.mpr
              ⟨f j', Finset.mem_image_of_mem _ (Finset.mem_univ j'),
               f k', Finset.mem_image_of_mem _ (Finset.mem_univ k'),
               fun h => hjk (hfinj h), hp_j, hp_k⟩
            exact hlnew_not_Prest p hp_in hp_new
      | succ i' =>
        cases j using Fin.cases with
        | zero =>
          cases k using Fin.cases with
          | zero => exact hkj rfl
          | succ k' =>
            have hik : i' ≠ k' := fun h => hki (congr_arg Fin.succ h.symm)
            set p := (f i').inter lnew
            have hp_i : (f i').contains p := Line2D.inter_contains_left hnp
            have hp_new : lnew.contains p := Line2D.inter_contains_right hnp
            have hp_k : (f k').contains p := hcon
            have hp_in : p ∈ Prest := mem_interPoints_iff_two_lines.mpr
              ⟨f i', Finset.mem_image_of_mem _ (Finset.mem_univ i'),
               f k', Finset.mem_image_of_mem _ (Finset.mem_univ k'),
               fun h => hik (hfinj h), hp_i, hp_k⟩
            exact hlnew_not_Prest p hp_in hp_new
        | succ j' =>
          cases k using Fin.cases with
          | zero =>
            set p := (f i').inter (f j')
            have hp_in : p ∈ Prest := mem_interPoints_iff.mpr
              ⟨f i', Finset.mem_image_of_mem _ (Finset.mem_univ i'),
               f j', Finset.mem_image_of_mem _ (Finset.mem_univ j'), hnp,
               Line2D.inter_contains_left hnp, Line2D.inter_contains_right hnp⟩
            exact hlnew_not_Prest p hp_in hcon
          | succ k' =>
            exact hfnoconc i' j' k' (fun h => hij (congr_arg Fin.succ h))
              (fun h => hki (congr_arg Fin.succ h))
              (fun h => hkj (congr_arg Fin.succ h)) hnp hcon

/-- Helper: counting indices in `Fin l.length` with `l.get j ≠ a` equals `l.countP (· != a)`. -/
private lemma card_fin_get_ne (l : List ℕ) (a : ℕ) :
    (Finset.univ.filter (fun j : Fin l.length => l.get j ≠ a)).card =
      l.countP (fun x => x != a) := by
  induction l with
  | nil => simp
  | cons b u ih =>
    simp only [List.countP_cons, bne_iff_ne]
    let U0 : Finset (Fin (b :: u).length) := Finset.univ.filter (fun j => (b :: u).get j ≠ a)
    have hcard_split : U0.card = (U0.filter (fun j => j = 0)).card +
        (U0.filter (fun j => j ≠ 0)).card :=
      (Finset.card_filter_add_card_filter_not (s := U0) (p := fun j => j = 0)).symm
    have hhead : (U0.filter (fun j => j = 0)).card = if b ≠ a then 1 else 0 := by
      split_ifs with hba
      · have h0 : U0.filter (fun j => j = 0) = {0} := by
          ext j
          simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · exact And.right
          · rintro rfl; exact ⟨hba, rfl⟩
        rw [h0, Finset.card_singleton]
      · have h0 : U0.filter (fun j => j = 0) = ∅ := by
          ext j
          simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false]
          rintro ⟨h1, rfl⟩; exact hba h1
        rw [h0, Finset.card_empty]
    have htail : (U0.filter (fun j => j ≠ 0)).card =
        (Finset.univ.filter (fun j : Fin u.length => u.get j ≠ a)).card := by
      have him : (Finset.univ.filter (fun j : Fin u.length => u.get j ≠ a)).image Fin.succ =
          U0.filter (fun j => j ≠ 0) := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, U0]
        constructor
        · rintro ⟨j', hj', rfl⟩; exact ⟨hj', Fin.succ_ne_zero j'⟩
        · rintro ⟨hj, hne0⟩
          cases j using Fin.cases with
          | zero => exact absurd rfl hne0
          | succ j' => exact ⟨j', hj, rfl⟩
      rw [← him, Finset.card_image_of_injective _ (Fin.succ_injective _)]
    show U0.card = _
    rw [hcard_split, hhead, htail, ih]
    split_ifs <;> simp [add_comm]

/-- Cardinality of `interPoints` for a no-triple-concurrency line arrangement equals
`nonparallelPairCount ms`. -/
private lemma exists_arrangement_of_slopes (ms : List ℕ) :
    ∃ L P, IsArrangement L P ∧ L.card = ms.length ∧ P.card = nonparallelPairCount ms := by
  obtain ⟨f, hfinj, hfslope, hfnoconc⟩ := exists_general_lines_with_slopes ms
  let L : Finset Line2D := Finset.univ.image f
  have hL_card : L.card = ms.length := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
  have hpar_iff : ∀ i j : Fin ms.length, (f i).Parallel (f j) ↔ ms.get i = ms.get j := by
    intro i j
    rcases hfslope i with ⟨ci, hci⟩
    rcases hfslope j with ⟨cj, hcj⟩
    rw [hci, hcj, slopedLine_parallel_iff]
  let Pairs : Finset (Fin ms.length × Fin ms.length) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p => p.1 < p.2 ∧ ms.get p.1 ≠ ms.get p.2)
  have hbij_img : Pairs.image (fun p => (f p.1).inter (f p.2)) = interPoints L := by
    ext x
    simp only [Finset.mem_image, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Prod.exists, mem_interPoints_iff]
    constructor
    · rintro ⟨i, j, ⟨hlt, hne⟩, rfl⟩
      have hnp : ¬ (f i).Parallel (f j) := mt (hpar_iff i j).mp hne
      exact ⟨f i, Finset.mem_image_of_mem _ (Finset.mem_univ i),
        f j, Finset.mem_image_of_mem _ (Finset.mem_univ j), hnp,
        Line2D.inter_contains_left hnp, Line2D.inter_contains_right hnp⟩
    · rintro ⟨l₁, h₁, l₂, h₂, hnp, hx₁, hx₂⟩
      rcases Finset.mem_image.mp h₁ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨j, _, rfl⟩
      have hne_m : ms.get i ≠ ms.get j := mt (hpar_iff i j).mpr hnp
      have hij : i ≠ j := fun h => hne_m (h ▸ rfl)
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨i, j, ⟨hlt, hne_m⟩, (Line2D.eq_inter_of_contains hnp hx₁ hx₂).symm⟩
      · have hnp' : ¬ (f j).Parallel (f i) := fun h => hnp h.symm
        exact ⟨j, i, ⟨hgt, hne_m.symm⟩, (Line2D.eq_inter_of_contains hnp' hx₂ hx₁).symm⟩
  have hbij_inj : Set.InjOn (fun p : Fin ms.length × Fin ms.length => (f p.1).inter (f p.2))
      (Pairs : Set (Fin ms.length × Fin ms.length)) := by
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and] at h₁ h₂
    have hnp₁ : ¬ (f i₁).Parallel (f j₁) := mt (hpar_iff i₁ j₁).mp h₁.2
    have hnp₂ : ¬ (f i₂).Parallel (f j₂) := mt (hpar_iff i₂ j₂).mp h₂.2
    have hi₂_in : i₂ = i₁ ∨ i₂ = j₁ := by
      by_contra hnot
      push Not at hnot
      have hcon : (f i₂).contains ((f i₁).inter (f j₁)) :=
        heq ▸ Line2D.inter_contains_left hnp₂
      exact hfnoconc i₁ j₁ i₂ h₁.1.ne hnot.1 hnot.2 hnp₁ hcon
    have hj₂_in : j₂ = i₁ ∨ j₂ = j₁ := by
      by_contra hnot
      push Not at hnot
      have hcon : (f j₂).contains ((f i₁).inter (f j₁)) :=
        heq ▸ Line2D.inter_contains_right hnp₂
      exact hfnoconc i₁ j₁ j₂ h₁.1.ne hnot.1 hnot.2 hnp₁ hcon
    rcases hi₂_in with rfl | rfl <;> rcases hj₂_in with rfl | rfl
    · exact absurd h₂.1 (lt_irrefl _)
    · rfl
    · exact absurd (lt_trans h₁.1 h₂.1) (lt_irrefl _)
    · exact absurd h₂.1 (lt_irrefl _)
  have hPairs_card : ∀ l : List ℕ,
      ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin l.length × Fin l.length => p.1 < p.2 ∧ l.get p.1 ≠ l.get p.2)).card =
      nonparallelPairCount l := by
    intro l
    induction l with
    | nil => simp [nonparallelPairCount]
    | cons a t iht =>
      set S := (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin (a :: t).length × Fin (a :: t).length =>
          p.1 < p.2 ∧ (a :: t).get p.1 ≠ (a :: t).get p.2)
      set S0 := S.filter (fun p => p.1 = 0)
      set S1 := S.filter (fun p => p.1 ≠ 0)
      have hsplit : S0.card + S1.card = S.card :=
        Finset.card_filter_add_card_filter_not (s := S) (p := fun p => p.1 = 0)
      have hS0 : S0.card = t.countP (fun x => x != a) := by
        let T0 : Finset (Fin t.length) := Finset.univ.filter (fun j => t.get j ≠ a)
        have himg : T0.image (fun j : Fin t.length => ((0 : Fin (a :: t).length), j.succ)) = S0 := by
          ext ⟨i, j⟩
          simp only [Finset.mem_image, T0, S0, S, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨j', hj', hpair⟩
            have hi : i = 0 := (Prod.mk.inj hpair).1.symm
            have hj : j = j'.succ := (Prod.mk.inj hpair).2.symm
            subst hi; subst hj
            exact ⟨⟨Fin.succ_pos j', Ne.symm hj'⟩, rfl⟩
          · rintro ⟨⟨hlt, hne⟩, rfl⟩
            cases j using Fin.cases with
            | zero => exact absurd hlt (lt_irrefl _)
            | succ j' =>
              exact ⟨j', Ne.symm hne, rfl⟩
        rw [← himg, Finset.card_image_of_injective _ (fun j₁ j₂ h => Fin.succ_injective _ (Prod.mk.inj h).2)]
        exact card_fin_get_ne t a
      have hS1 : S1.card = nonparallelPairCount t := by
        let St := (Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin t.length × Fin t.length => p.1 < p.2 ∧ t.get p.1 ≠ t.get p.2)
        have himg : St.image (fun p => (p.1.succ, p.2.succ)) = S1 := by
          ext ⟨i, j⟩
          simp only [Finset.mem_image, St, S1, S, Finset.mem_filter, Finset.mem_product,
            Finset.mem_univ, true_and, Prod.exists]
          constructor
          · rintro ⟨i', j', ⟨hlt, hne⟩, hpair⟩
            have hi : i = i'.succ := (Prod.mk.inj hpair).1.symm
            have hj : j = j'.succ := (Prod.mk.inj hpair).2.symm
            subst hi; subst hj
            exact ⟨⟨Fin.succ_lt_succ_iff.mpr hlt, hne⟩, Fin.succ_ne_zero i'⟩
          · rintro ⟨⟨hlt, hne⟩, hi0⟩
            cases i using Fin.cases with
            | zero => exact absurd rfl hi0
            | succ i' =>
              cases j using Fin.cases with
              | zero => exact absurd hlt (Fin.not_lt_zero _)
              | succ j' =>
                exact ⟨i', j', ⟨Fin.succ_lt_succ_iff.mp hlt, hne⟩, rfl⟩
        rw [← himg, Finset.card_image_of_injective, iht]
        intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        exact Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1)
          (Fin.succ_injective _ (Prod.mk.inj h).2)
      simp only [nonparallelPairCount]
      omega
  refine ⟨L, interPoints L, isArrangement_interPoints L, hL_card, ?_⟩
  rw [← hbij_img, Finset.card_image_of_injOn hbij_inj, hPairs_card ms]

/-- Construct a list of slope labels of length `n` with `q` classes of size `3`, `r` classes
of size `2`, and `s` singleton classes (`3q + 2r + s = n`), whose nonparallel pair count is
`n.choose 2 - (3q + r)`. -/
private def buildSlopeList (q r s : ℕ) : List ℕ :=
  (List.range q).flatMap (fun i => [i, i, i]) ++
  (List.range r).flatMap (fun i => [q + i, q + i]) ++
  (List.range s).map (fun i => q + r + i)

private lemma choose_two_add (a b : ℕ) :
    (a + b).choose 2 = a.choose 2 + b.choose 2 + a * b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← add_assoc, show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right,
      ih, Nat.choose_succ_succ b 1, Nat.choose_one_right]
    ring

private lemma nonparallelPairCount_append_fresh (l₁ l₂ : List ℕ)
    (hdisj : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y) :
    nonparallelPairCount (l₁ ++ l₂) =
      nonparallelPairCount l₁ + nonparallelPairCount l₂ + l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [nonparallelPairCount]
  | cons a t ih =>
    simp only [List.cons_append, nonparallelPairCount, List.countP_append, List.length_cons]
    have hcount2 : l₂.countP (fun x => x != a) = l₂.length := by
      rw [List.countP_eq_length]
      intro y hy
      simp [(hdisj a (by simp) y hy).symm]
    rw [hcount2, ih (fun x hx y hy => hdisj x (by simp [hx]) y hy)]
    ring

private lemma buildSlopeList_length (q r s : ℕ) :
    (buildSlopeList q r s).length = 3 * q + 2 * r + s := by
  simp only [buildSlopeList, List.length_append, List.length_flatMap, List.length_map,
    List.length_range, List.length_cons, List.length_nil]
  simp
  ring

private lemma three_mul_le_choose_two (q : ℕ) : 3 * q ≤ (3 * q).choose 2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 3 * (q + 1) = 3 * q + 3 from by ring, choose_two_add]
    have h3 : (3 : ℕ).choose 2 = 3 := by decide
    omega

private lemma le_choose_two_double (r : ℕ) : r ≤ (2 * r).choose 2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 2 from by ring, choose_two_add]
    have h2 : (2 : ℕ).choose 2 = 1 := by decide
    omega

private lemma nonparallelPairCount_range_triples (q : ℕ) :
    nonparallelPairCount ((List.range q).flatMap (fun i => [i, i, i])) =
      (3 * q).choose 2 - 3 * q := by
  induction q with
  | zero => simp [nonparallelPairCount]
  | succ q ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [nonparallelPairCount_append_fresh]
    · have hlen : ((List.range q).flatMap (fun i => [i, i, i])).length = 3 * q := by
        simp [List.length_flatMap]; ring
      have htr : nonparallelPairCount [q, q, q] = 0 := by simp [nonparallelPairCount]
      rw [ih, htr, hlen]
      simp only [List.length_cons, List.length_nil]
      rw [show 3 * (q + 1) = 3 * q + 3 from by ring, choose_two_add]
      have h3 : (3 : ℕ).choose 2 = 3 := by decide
      have hge := three_mul_le_choose_two q
      omega
    · intro x hx y hy
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with ⟨i, hi, rfl | rfl | rfl⟩ <;> rcases hy with rfl | rfl | rfl <;> omega

private lemma nonparallelPairCount_range_pairs (q r : ℕ) :
    nonparallelPairCount ((List.range r).flatMap (fun i => [q + i, q + i])) =
      (2 * r).choose 2 - r := by
  induction r with
  | zero => simp [nonparallelPairCount]
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [nonparallelPairCount_append_fresh]
    · have hlen : ((List.range r).flatMap (fun i => [q + i, q + i])).length = 2 * r := by
        simp [List.length_flatMap]; ring
      have hpr : nonparallelPairCount [q + r, q + r] = 0 := by simp [nonparallelPairCount]
      rw [ih, hpr, hlen]
      simp only [List.length_cons, List.length_nil]
      rw [show 2 * (r + 1) = 2 * r + 2 from by ring, choose_two_add]
      have h2 : (2 : ℕ).choose 2 = 1 := by decide
      have hge := le_choose_two_double r
      omega
    · intro x hx y hy
      simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with ⟨i, hi, rfl | rfl⟩ <;> rcases hy with rfl | rfl <;> omega

private lemma nonparallelPairCount_range_singles (base s : ℕ) :
    nonparallelPairCount ((List.range s).map (fun i => base + i)) = s.choose 2 := by
  induction s with
  | zero => simp [nonparallelPairCount]
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.map_singleton]
    rw [nonparallelPairCount_append_fresh]
    · have hlen : ((List.range s).map (fun i => base + i)).length = s := by simp
      have h1 : nonparallelPairCount [base + s] = 0 := by simp [nonparallelPairCount]
      rw [ih, h1, hlen, List.length_singleton, mul_one, add_zero, choose_two_add s 1]
      have h12 : (1 : ℕ).choose 2 = 0 := by decide
      omega
    · intro x hx y hy
      simp only [List.mem_map, List.mem_range, List.mem_singleton] at hx hy
      rcases hx with ⟨i, hi, rfl⟩; subst hy; omega

private lemma buildSlopeList_nonparallel (q r s : ℕ) :
    nonparallelPairCount (buildSlopeList q r s) =
      (3 * q + 2 * r + s).choose 2 - (3 * q + r) := by
  unfold buildSlopeList
  have hdisj1 : ∀ x ∈ (List.range q).flatMap (fun i => [i, i, i]),
      ∀ y ∈ (List.range r).flatMap (fun i => [q + i, q + i]), x ≠ y := by
    intro x hx y hy
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with ⟨i, hi, rfl | rfl | rfl⟩ <;> rcases hy with ⟨j, _, rfl | rfl⟩ <;> omega
  have hdisj2 : ∀ x ∈ (List.range q).flatMap (fun i => [i, i, i]) ++
      (List.range r).flatMap (fun i => [q + i, q + i]),
      ∀ y ∈ (List.range s).map (fun i => q + r + i), x ≠ y := by
    intro x hx y hy
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hx hy
    rcases hy with ⟨k, _, rfl⟩
    rcases hx with ⟨i, hi, rfl | rfl | rfl⟩ | ⟨j, hj, rfl | rfl⟩ <;> omega
  rw [nonparallelPairCount_append_fresh _ _ hdisj2,
      nonparallelPairCount_append_fresh _ _ hdisj1,
      nonparallelPairCount_range_triples, nonparallelPairCount_range_pairs,
      nonparallelPairCount_range_singles]
  have hlen1 : ((List.range q).flatMap (fun i => [i, i, i])).length = 3 * q := by
    simp [List.length_flatMap]; ring
  have hlen2 : ((List.range r).flatMap (fun i => [q + i, q + i])).length = 2 * r := by
    simp [List.length_flatMap]; ring
  have hlen3 : ((List.range s).map (fun i => q + r + i)).length = s := by simp
  rw [List.length_append, hlen1, hlen2, hlen3]
  have hch : (3 * q + 2 * r + s).choose 2 =
      (3 * q).choose 2 + (2 * r).choose 2 + 3 * q * (2 * r) + s.choose 2 + (3 * q + 2 * r) * s := by
    rw [choose_two_add (3 * q + 2 * r) s, choose_two_add (3 * q) (2 * r)]
  rw [hch]
  have hq := three_mul_le_choose_two q
  have hr := le_choose_two_double r
  omega

/-- **Exact Sharpness of Problem 1 Lower Bound for EVERY `k ≥ 1`:**
For every integer `k ≥ 1` and minimal `n` such that `k ≤ n.choose 2` (i.e. `(n - 1).choose 2 < k ≤ n.choose 2`),
there exists a valid arrangement `(L, P)` in `ℝ²` with `|P| = k` and `|L| = n`.
This resolves the lower-bound open question in Haridis Section 4 (p. 11). -/
theorem exists_arrangement_min_lines (k n : ℕ) (hk : 1 ≤ k)
    (hle : k ≤ n.choose 2) (hmin : (n - 1).choose 2 < k) :
    ∃ L P, IsArrangement L P ∧ P.card = k ∧ L.card = n := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n ≤ 1 := by omega
    interval_cases n <;> simp at hle <;> omega
  set d := n.choose 2 - k
  have hchoose_step : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [choose_two_add (n - 1) 1]
    have h12 : (1 : ℕ).choose 2 = 0 := by decide
    omega
  have hd_le : d ≤ n - 2 := by omega
  set q := d / 3
  set r := d % 3
  have hqr : 3 * q + r = d := by omega
  have hr2 : r ≤ 2 := by omega
  have h3q2r_le : 3 * q + 2 * r ≤ n := by omega
  set s := n - (3 * q + 2 * r)
  have hsum : 3 * q + 2 * r + s = n := by omega
  obtain ⟨L, P, hA, hL, hP⟩ := exists_arrangement_of_slopes (buildSlopeList q r s)
  rw [buildSlopeList_length, hsum] at hL
  rw [buildSlopeList_nonparallel, hsum, hqr] at hP
  refine ⟨L, P, hA, ?_, hL⟩
  omega

/-! ## Section 5: Haridis Section 4 Linear-Space Classification Theorem -/

/-- The points of `P` incident with a line `l`. -/
noncomputable def pointsOn (P : Finset (ℝ × ℝ)) (l : Line2D) : Finset (ℝ × ℝ) :=
  P.filter (fun p => l.contains p)

/-- Haridis's definition (Section 4, pp. 9–11) of a finite linear-space arrangement:
an arrangement `(L, P)` in which every two distinct points of `P` lie on a line of `L`, and
every line of `L` contains at least two points of `P`. -/
structure IsLinearSpace (L : Finset Line2D) (P : Finset (ℝ × ℝ)) : Prop where
  arr : IsArrangement L P
  two_points_line : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃ l ∈ L, l.contains p ∧ l.contains q
  line_two_points : ∀ l ∈ L, 2 ≤ (pointsOn P l).card

/-- Haridis's exact definition (arXiv:2011.10700v2, Section 4, p. 8) of a **near-pencil**
arrangement: one line `l₀ ∈ L` contains `k - 1` points of `P`, and all other lines in `L`
contain exactly `2` points of `P`, connecting the unique `k`th point (`apex`) with each of
the `k - 1` points on `l₀`. -/
def IsNearPencil (L : Finset Line2D) (P : Finset (ℝ × ℝ)) : Prop :=
  ∃ l₀ ∈ L, ∃ apex ∈ P,
    (∀ p ∈ P, l₀.contains p ↔ p ≠ apex) ∧
    (∀ l ∈ L, l ≠ l₀ → (pointsOn P l).card = 2 ∧ l.contains apex) ∧
    (∀ p ∈ P, p ≠ apex → ∃ l ∈ L, l.contains apex ∧ l.contains p)

/-- Haridis's isolated 5-point linear space (arXiv:2011.10700v2, Section 4, p. 10 & Appendix A, p. 15):
a parallelogram `a, b, d, c` (`ab ∥ cd`, `ac ∥ bd`) together with its two diagonals `ad, bc`
meeting at the 5th point `e`, with `|P| = 5`, `|L| = 6`, and `|distinctSlopes L| = 4`. -/
def IsParallelogramWithDiagonals (L : Finset Line2D) (P : Finset (ℝ × ℝ)) : Prop :=
  ∃ a b c d e : ℝ × ℝ, ∃ lab lcd lac lbd lad lbc : Line2D,
    P = {a, b, c, d, e} ∧ P.card = 5 ∧
    L = {lab, lcd, lac, lbd, lad, lbc} ∧ L.card = 6 ∧
    (distinctSlopes L).card = 4 ∧
    lab.Parallel lcd ∧ lac.Parallel lbd ∧
    lab.contains a ∧ lab.contains b ∧
    lcd.contains c ∧ lcd.contains d ∧
    lac.contains a ∧ lac.contains c ∧
    lbd.contains b ∧ lbd.contains d ∧
    lad.contains a ∧ lad.contains d ∧ lad.contains e ∧
    lbc.contains b ∧ lbc.contains c ∧ lbc.contains e

/-- Every near-pencil arrangement with `k = |P| ≥ 3` is a linear space. -/
theorem IsNearPencil.isLinearSpace {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (hA : IsArrangement L P) (hk : 3 ≤ P.card) (hnp : IsNearPencil L P) :
    IsLinearSpace L P := by
  rcases hnp with ⟨l₀, hl₀_L, apex, hapex_P, hbase, hothers, hconn⟩
  refine ⟨hA, ?_, ?_⟩
  · intro p hp q hq hpq
    by_cases hpa : p = apex
    · subst hpa
      exact hconn q hq hpq.symm
    · by_cases hqa : q = apex
      · subst hqa
        obtain ⟨l, hl, hla, hlp⟩ := hconn p hp hpa
        exact ⟨l, hl, hlp, hla⟩
      · exact ⟨l₀, hl₀_L, (hbase p hp).mpr hpa, (hbase q hq).mpr hqa⟩
  · intro l hl
    by_cases hll₀ : l = l₀
    · subst hll₀
      have heq : pointsOn P l = P.erase apex := by
        ext p
        simp only [pointsOn, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hpP, hpl⟩; exact ⟨(hbase p hpP).mp hpl, hpP⟩
        · rintro ⟨hne, hpP⟩; exact ⟨hpP, (hbase p hpP).mpr hne⟩
      rw [heq, Finset.card_erase_of_mem hapex_P]
      omega
    · rw [(hothers l hl hll₀).1]

/-- Primal Sylvester–Gallai for linear-space arrangements (direct corollary of `kelly_drop`):
every linear-space arrangement `(L, P)` with `|P| ≥ 3` has an ordinary line containing
exactly two points of `P`. -/
theorem sylvester_gallai_linear_space {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (hLS : IsLinearSpace L P) (hk : 3 ≤ P.card) :
    ∃ l₀ ∈ L, (pointsOn P l₀).card = 2 := by
  obtain ⟨_, h_not_conc⟩ := arrangement_not_par_not_conc hLS.arr (by omega)
  -- First show P is not collinear: for every l ∈ L, there is some p ∈ P not on l
  have h_not_col : ∀ l ∈ L, ∃ p ∈ P, ¬ l.contains p := by
    intro l hl
    by_contra hall
    push Not at hall
    -- Every line l' ∈ L has ≥ 2 points of P, both on l, hence l' = l
    have hL_sub : L ⊆ {l} := by
      intro l' hl'
      rw [Finset.mem_singleton]
      obtain ⟨p, hp, q, hq, hpq⟩ :=
        Finset.one_lt_card.mp (by have := hLS.line_two_points l' hl'; omega : 1 < (pointsOn P l').card)
      have ⟨hpP, hpl'⟩ := Finset.mem_filter.mp hp
      have ⟨hqP, hql'⟩ := Finset.mem_filter.mp hq
      exact Line2D.eq_of_contains_two hpq hpl' hql' (hall p hpP) (hall q hqP)
    obtain ⟨p, hpP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    rcases hLS.arr.point_on_two_lines p hpP with ⟨l₁, h₁, l₂, h₂, hne, _, _⟩
    have e1 := Finset.mem_singleton.mp (hL_sub h₁)
    have e2 := Finset.mem_singleton.mp (hL_sub h₂)
    exact hne (e1.trans e2.symm)
  -- Minimize l.dist p over non-incident pairs (p, l) ∈ P × L
  set S : Finset ((ℝ × ℝ) × Line2D) := (P ×ˢ L).filter (fun pair => ¬ pair.2.contains pair.1)
  have hS_ne : S.Nonempty := by
    obtain ⟨p, hpP⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    rcases hLS.arr.point_on_two_lines p hpP with ⟨l, hl, _⟩
    rcases h_not_col l hl with ⟨q, hqP, hnq⟩
    exact ⟨(q, l), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hqP, hl⟩, hnq⟩⟩
  obtain ⟨⟨p₀, l₀⟩, hmin_mem, hmin_le⟩ :=
    S.exists_min_image (fun pair => pair.2.dist pair.1) hS_ne
  have hp₀_P : p₀ ∈ P := (Finset.mem_product.mp (Finset.mem_filter.mp hmin_mem).1).1
  have hl₀_L : l₀ ∈ L := (Finset.mem_product.mp (Finset.mem_filter.mp hmin_mem).1).2
  have hp₀_not_on : ¬ l₀.contains p₀ := (Finset.mem_filter.mp hmin_mem).2
  have hmin_spec : ∀ p ∈ P, ∀ l ∈ L, ¬ l.contains p → l₀.dist p₀ ≤ l.dist p := by
    intro p hp l hl hnc
    exact hmin_le (p, l) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hl⟩, hnc⟩)
  refine ⟨l₀, hl₀_L, ?_⟩
  have hge2 := hLS.line_two_points l₀ hl₀_L
  by_contra hne2
  obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, h12, h13, h23⟩ :
      ∃ q₁ ∈ pointsOn P l₀, ∃ q₂ ∈ pointsOn P l₀, ∃ q₃ ∈ pointsOn P l₀,
        q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ := by
    obtain ⟨q₁, hq₁⟩ := Finset.card_pos.mp (by omega : 0 < (pointsOn P l₀).card)
    have hc1 : 1 < ((pointsOn P l₀).erase q₁).card := by
      rw [Finset.card_erase_of_mem hq₁]; omega
    obtain ⟨q₂, hq₂, q₃, hq₃, h23⟩ := Finset.one_lt_card.mp hc1
    exact ⟨q₁, hq₁, q₂, (Finset.mem_erase.mp hq₂).2, q₃, (Finset.mem_erase.mp hq₃).2,
      (Finset.mem_erase.mp hq₂).1.symm, (Finset.mem_erase.mp hq₃).1.symm, h23⟩
  let f : ℝ × ℝ → ℝ := fun q => (-l₀.b) * (q.1 - p₀.1) + l₀.a * (q.2 - p₀.2)
  have hf_ne : ∀ qa ∈ pointsOn P l₀, ∀ qb ∈ pointsOn P l₀, qa ≠ qb → f qa ≠ f qb := by
    intro qa hqa qb hqb hne heq
    exact tangent_coord_ne (Finset.mem_filter.mp hqa).2 (Finset.mem_filter.mp hqb).2 hne
      (by simp only [f] at heq; linarith)
  obtain ⟨qa, hqa3, qb, hqb3, ε, hε, hle, hlt⟩ :=
    exists_same_side_of_three (x := q₁) (y := q₂) (z := q₃) (f := f)
      (hf_ne q₁ hq₁ q₂ hq₂ h12) (hf_ne q₁ hq₁ q₃ hq₃ h13) (hf_ne q₂ hq₂ q₃ hq₃ h23)
  have hqa_in : qa ∈ pointsOn P l₀ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqa3
    rcases hqa3 with rfl | rfl | rfl <;> assumption
  have hqb_in : qb ∈ pointsOn P l₀ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqb3
    rcases hqb3 with rfl | rfl | rfl <;> assumption
  have hqa_P : qa ∈ P := (Finset.mem_filter.mp hqa_in).1
  have hqa_0 : l₀.contains qa := (Finset.mem_filter.mp hqa_in).2
  have hqb_P : qb ∈ P := (Finset.mem_filter.mp hqb_in).1
  have hqb_0 : l₀.contains qb := (Finset.mem_filter.mp hqb_in).2
  have hp₀_ne_qb : p₀ ≠ qb := fun h => hp₀_not_on (h ▸ hqb_0)
  obtain ⟨lb, hlb_L, hlb_p₀, hlb_qb⟩ := hLS.two_points_line p₀ hp₀_P qb hqb_P hp₀_ne_qb
  obtain ⟨hnc, hdlt⟩ := Line2D.kelly_drop hε hp₀_not_on hqa_0 hqb_0 hlb_p₀ hlb_qb hle hlt
  have hmin := hmin_spec qa hqa_P lb hlb_L hnc
  linarith

/-! Orthonormal coordinate helpers relative to a base line `l₀`. -/

private def tx (l₀ : Line2D) (p : ℝ × ℝ) : ℝ := (-l₀.b) * p.1 + l₀.a * p.2
private def ty (l₀ : Line2D) (p : ℝ × ℝ) : ℝ := l₀.sdist p

private lemma ty_eq_zero_iff (l₀ : Line2D) (p : ℝ × ℝ) : ty l₀ p = 0 ↔ l₀.contains p := by
  simp [ty, Line2D.sdist, Line2D.contains, sub_eq_zero]

private lemma eq_of_tx_ty_eq {l₀ : Line2D} {p q : ℝ × ℝ}
    (hx : tx l₀ p = tx l₀ q) (hy : ty l₀ p = ty l₀ q) : p = q := by
  have h1 : l₀.a * (p.1 - q.1) + l₀.b * (p.2 - q.2) = 0 := by
    simp only [ty, Line2D.sdist] at hy; linarith
  have h2 : (-l₀.b) * (p.1 - q.1) + l₀.a * (p.2 - q.2) = 0 := by
    simp only [tx] at hx; linarith
  obtain ⟨hdx, hdy⟩ := ortho_solve l₀.unit h1 h2
  exact Prod.ext (by linarith) (by linarith)

private lemma line_coord_eq {l₀ l : Line2D} {p q : ℝ × ℝ}
    (hp : l.contains p) (hq : l.contains q) :
    (l.a * l₀.a + l.b * l₀.b) * (ty l₀ q - ty l₀ p) +
    (l.a * (-l₀.b) + l.b * l₀.a) * (tx l₀ q - tx l₀ p) = 0 := by
  have hdiff : l.a * (q.1 - p.1) + l.b * (q.2 - p.2) = 0 := by
    simp only [Line2D.contains] at hp hq; linarith
  have h1 : l₀.a * (q.1 - p.1) + l₀.b * (q.2 - p.2) = ty l₀ q - ty l₀ p := by
    simp only [ty, Line2D.sdist]; ring
  have h2 : (-l₀.b) * (q.1 - p.1) + l₀.a * (q.2 - p.2) = tx l₀ q - tx l₀ p := by
    simp only [tx]; ring
  obtain ⟨hdx, hdy⟩ := ortho_solve l₀.unit h1 h2
  rw [hdx, hdy] at hdiff
  linarith

private lemma parallel_coord_det_zero {l₀ l₁ l₂ : Line2D} {p q r s : ℝ × ℝ}
    (hpar : l₁.Parallel l₂)
    (hp : l₁.contains p) (hq : l₁.contains q)
    (hr : l₂.contains r) (hs : l₂.contains s) :
    (tx l₀ q - tx l₀ p) * (ty l₀ s - ty l₀ r) = (ty l₀ q - ty l₀ p) * (tx l₀ s - tx l₀ r) := by
  rcases (Line2D.parallel_iff_ab l₁ l₂).mp hpar with ⟨ha, hb⟩
  have heq1 := line_coord_eq (l₀ := l₀) hp hq
  have heq2 := line_coord_eq (l₀ := l₀) hr hs
  rw [← ha, ← hb] at heq2
  set α := l₁.a * l₀.a + l₁.b * l₀.b
  set β := l₁.a * (-l₀.b) + l₁.b * l₀.a
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    have : α ^ 2 + β ^ 2 = (l₁.a ^ 2 + l₁.b ^ 2) * (l₀.a ^ 2 + l₀.b ^ 2) := by
      simp only [α, β]; ring
    rw [this, l₁.unit, l₀.unit, one_mul]
  set D := (tx l₀ q - tx l₀ p) * (ty l₀ s - ty l₀ r) - (ty l₀ q - ty l₀ p) * (tx l₀ s - tx l₀ r)
  have hαD : α * D = 0 := by
    simp only [D]
    linear_combination (tx l₀ q - tx l₀ p) * heq2 - (tx l₀ s - tx l₀ r) * heq1
  have hβD : β * D = 0 := by
    simp only [D]
    linear_combination (ty l₀ s - ty l₀ r) * heq1 - (ty l₀ q - ty l₀ p) * heq2
  have hD0 : D = 0 := by linear_combination α * hαD + β * hβD - D * hαβ
  linarith

private lemma collinear_coord_det_zero {l₀ l : Line2D} {p q r : ℝ × ℝ}
    (hp : l.contains p) (hq : l.contains q) (hr : l.contains r) :
    (tx l₀ q - tx l₀ p) * (ty l₀ r - ty l₀ p) = (ty l₀ q - ty l₀ p) * (tx l₀ r - tx l₀ p) :=
  parallel_coord_det_zero (Line2D.parallel_refl l) hp hq hp hr

private lemma parallel_base_iff_ty_eq {l₀ l : Line2D} {p q : ℝ × ℝ}
    (hp : l.contains p) (hq : l.contains q) (hpq : p ≠ q) :
    l.Parallel l₀ ↔ ty l₀ p = ty l₀ q := by
  constructor
  · intro hpar
    rcases (Line2D.parallel_iff_ab l l₀).mp hpar with ⟨ha, hb⟩
    simp only [Line2D.contains] at hp hq
    simp only [ty, Line2D.sdist, ← ha, ← hb]; linarith
  · intro hty
    have htx_ne : tx l₀ q - tx l₀ p ≠ 0 := fun h0 =>
      hpq (eq_of_tx_ty_eq (by linarith) hty)
    have hce := line_coord_eq (l₀ := l₀) hp hq
    rw [show ty l₀ q - ty l₀ p = 0 by linarith, mul_zero, zero_add] at hce
    have hβ0 : l.a * (-l₀.b) + l.b * l₀.a = 0 := (mul_eq_zero.mp hce).resolve_right htx_ne
    rw [Line2D.parallel_iff_det_zero, Line2D.det]; linarith

/-- Key projective/harmonic rigidity lemma:
In a linear-space arrangement `(L, P)` with an ordinary line `l₀` (`P ∩ l₀ = {a, b}`), any
two distinct points `c, d ∈ P \ l₀` with `cd ∥ l₀` must satisfy `tx l₀ d - tx l₀ c = ±(tx l₀ b - tx l₀ a)`
(i.e. `a, b, c, d` form a parallelogram). -/
private lemma trapezoid_must_be_parallelogram {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (hLS : IsLinearSpace L P) {l₀ : Line2D} (hl₀ : l₀ ∈ L) {a b c d : ℝ × ℝ}
    (haP : a ∈ P) (hbP : b ∈ P) (hcP : c ∈ P) (hdP : d ∈ P)
    (hab : a ≠ b) (hcd : c ≠ d)
    (hord : ∀ p ∈ P, l₀.contains p → p = a ∨ p = b)
    (ha0 : l₀.contains a) (hb0 : l₀.contains b)
    (hc0 : ¬ l₀.contains c) (hd0 : ¬ l₀.contains d)
    (hty_cd : ty l₀ c = ty l₀ d) :
    tx l₀ d - tx l₀ c = tx l₀ b - tx l₀ a ∨ tx l₀ d - tx l₀ c = -(tx l₀ b - tx l₀ a) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hne_pos, hne_neg⟩
  set xa := tx l₀ a
  set xb := tx l₀ b
  set xc := tx l₀ c
  set xd := tx l₀ d
  set s := ty l₀ c
  have hya : ty l₀ a = 0 := (ty_eq_zero_iff l₀ a).mpr ha0
  have hyb : ty l₀ b = 0 := (ty_eq_zero_iff l₀ b).mpr hb0
  have hyd : ty l₀ d = s := hty_cd.symm
  have hs_ne : s ≠ 0 := mt (ty_eq_zero_iff l₀ c).mp hc0
  have hA_ne : xb - xa ≠ 0 := fun h => hab (eq_of_tx_ty_eq (by linarith) (by linarith))
  have hC_ne : xd - xc ≠ 0 := fun h => hcd (eq_of_tx_ty_eq (by linarith) (by linarith))
  have hD1_ne : (xb - xa) - (xd - xc) ≠ 0 := fun h => hne_pos (by linarith)
  have hD2_ne : (xb - xa) + (xd - xc) ≠ 0 := fun h => hne_neg (by linarith)
  -- Lines ac, bd, ad, bc all exist in L
  have hac : a ≠ c := fun h => hc0 (h ▸ ha0)
  have hbd : b ≠ d := fun h => hd0 (h ▸ hb0)
  have had : a ≠ d := fun h => hd0 (h ▸ ha0)
  have hbc : b ≠ c := fun h => hc0 (h ▸ hb0)
  obtain ⟨lac, hlac_L, hlac_a, hlac_c⟩ := hLS.two_points_line a haP c hcP hac
  obtain ⟨lbd, hlbd_L, hlbd_b, hlbd_d⟩ := hLS.two_points_line b hbP d hdP hbd
  obtain ⟨lad, hlad_L, hlad_a, hlad_d⟩ := hLS.two_points_line a haP d hdP had
  obtain ⟨lbc, hlbc_L, hlbc_b, hlbc_c⟩ := hLS.two_points_line b hbP c hcP hbc
  -- lac and lbd are nonparallel -> meet at f ∈ P
  have hnp_1 : ¬ lac.Parallel lbd := by
    intro hpar
    have hdet := parallel_coord_det_zero (l₀ := l₀) hpar hlac_a hlac_c hlbd_b hlbd_d
    have hfac : s * ((xb - xa) - (xd - xc)) = 0 := by
      have : (xc - xa) * (s - 0) = (s - 0) * (xd - xb) := by
        simpa only [xa, xb, xc, xd, s, hya, hyb, hyd] using hdet
      linarith
    exact (mul_ne_zero hs_ne hD1_ne) hfac
  obtain ⟨f, ⟨hf_ac, hf_bd, hfP⟩, _⟩ := hLS.arr.nonparallel_meet_in_P lac hlac_L lbd hlbd_L hnp_1
  -- lad and lbc are nonparallel -> meet at e ∈ P
  have hnp_2 : ¬ lad.Parallel lbc := by
    intro hpar
    have hdet := parallel_coord_det_zero (l₀ := l₀) hpar hlad_a hlad_d hlbc_b hlbc_c
    have hfac : s * ((xb - xa) + (xd - xc)) = 0 := by
      have : (xd - xa) * (s - 0) = (s - 0) * (xc - xb) := by
        simpa only [xa, xb, xc, xd, s, hya, hyb, hyd] using hdet
      linarith
    exact (mul_ne_zero hs_ne hD2_ne) hfac
  obtain ⟨e, ⟨he_ad, he_bc, heP⟩, _⟩ := hLS.arr.nonparallel_meet_in_P lad hlad_L lbc hlbc_L hnp_2
  -- Collinearity equations determine (xf, yf) and (xe, ye)
  set xf := tx l₀ f
  set yf := ty l₀ f
  set xe := tx l₀ e
  set ye := ty l₀ e
  have hf1 : (xc - xa) * yf = s * (xf - xa) := by
    have := collinear_coord_det_zero (l₀ := l₀) hlac_a hlac_c hf_ac
    simpa only [xa, xc, xf, yf, s, hya, sub_zero] using this
  have hf2 : (xd - xb) * yf = s * (xf - xb) := by
    have := collinear_coord_det_zero (l₀ := l₀) hlbd_b hlbd_d hf_bd
    simpa only [xb, xd, xf, yf, s, hyb, hyd, sub_zero] using this
  have he1 : (xd - xa) * ye = s * (xe - xa) := by
    have := collinear_coord_det_zero (l₀ := l₀) hlad_a hlad_d he_ad
    simpa only [xa, xd, xe, ye, s, hya, hyd, sub_zero] using this
  have he2 : (xc - xb) * ye = s * (xe - xb) := by
    have := collinear_coord_det_zero (l₀ := l₀) hlbc_b hlbc_c he_bc
    simpa only [xb, xc, xe, ye, s, hyb, sub_zero] using this
  -- Solve for yf, xf, ye, xe (cleared denominators!)
  have hyf_eq : ((xb - xa) - (xd - xc)) * yf = s * (xb - xa) := by linear_combination hf1 - hf2
  have hxf_eq : ((xb - xa) - (xd - xc)) * xf = xb * xc - xa * xd := by
    apply mul_left_cancel₀ hs_ne
    linear_combination (xd - xb) * hf1 - (xc - xa) * hf2
  have hye_eq : ((xb - xa) + (xd - xc)) * ye = s * (xb - xa) := by linear_combination he1 - he2
  have hxe_eq : ((xb - xa) + (xd - xc)) * xe = xb * xd - xa * xc := by
    apply mul_left_cancel₀ hs_ne
    linear_combination (xc - xb) * he1 - (xd - xa) * he2
  -- Show yf ≠ ye (hence e ≠ f and line ef is not parallel to l₀)
  have hyfe_ne : yf ≠ ye := by
    intro heq
    have hdiff : 2 * (xd - xc) * ye = 0 := by
      have hyf' : ((xb - xa) - (xd - xc)) * ye = s * (xb - xa) := heq ▸ hyf_eq
      linarith
    have hye_ne : ye ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hye_eq
      exact (mul_ne_zero hs_ne hA_ne) hye_eq.symm
    have h2C : 2 * (xd - xc) ≠ 0 := mul_ne_zero two_ne_zero hC_ne
    exact (mul_ne_zero h2C hye_ne) hdiff
  have hef_ne : e ≠ f := fun h => hyfe_ne (show ty l₀ f = ty l₀ e by rw [h])
  obtain ⟨lef, hlef_L, hlef_e, hlef_f⟩ := hLS.two_points_line e heP f hfP hef_ne
  have hnp_ef0 : ¬ lef.Parallel l₀ := by
    rw [parallel_base_iff_ty_eq hlef_e hlef_f hef_ne]
    exact hyfe_ne.symm
  obtain ⟨m, ⟨hm_ef, hm_0, hmP⟩, _⟩ := hLS.arr.nonparallel_meet_in_P lef hlef_L l₀ hl₀ hnp_ef0
  -- Collinearity of e, f, m gives (xf - xe) * (-ye) = (yf - ye) * (xm - xe), i.e., xm * (yf - ye) = xe * yf - xf * ye
  set xm := tx l₀ m
  have hym : ty l₀ m = 0 := (ty_eq_zero_iff l₀ m).mpr hm_0
  have hm_col : xm * (yf - ye) = xe * yf - xf * ye := by
    have := collinear_coord_det_zero (l₀ := l₀) hlef_e hlef_f hm_ef
    have : (xf - xe) * (0 - ye) = (yf - ye) * (xm - xe) := by
      simpa only [xe, ye, xf, yf, xm, hym] using this
    linarith
  -- Multiply by D1 * D2 to get 2 * xm = xa + xb!
  have hmid : 2 * xm = xa + xb := by
    set D1 := (xb - xa) - (xd - xc)
    set D2 := (xb - xa) + (xd - xc)
    have hmul_lhs : D1 * D2 * (yf - ye) = 2 * s * (xb - xa) * (xd - xc) := by
      linear_combination D2 * hyf_eq - D1 * hye_eq
    have hmul_rhs : D1 * D2 * (xe * yf - xf * ye) = s * (xb - xa) * (xd - xc) * (xa + xb) := by
      linear_combination (D2 * xe) * hyf_eq + s * (xb - xa) * hxe_eq -
        (D1 * xf) * hye_eq - s * (xb - xa) * hxf_eq
    have hprod : (2 * xm - (xa + xb)) * (s * (xb - xa) * (xd - xc)) = 0 := by
      linear_combination (D1 * D2) * hm_col - xm * hmul_lhs + hmul_rhs
    have hfac_ne : s * (xb - xa) * (xd - xc) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hs_ne hA_ne) hC_ne
    linarith [(mul_eq_zero.mp hprod).resolve_right hfac_ne]
  -- Yet m ∈ P ∩ l₀ = {a, b}, so xm = xa or xm = xb, contradicting xa ≠ xb!
  rcases hord m hmP hm_0 with rfl | rfl
  · exact hA_ne (by linarith)
  · exact hA_ne (by linarith)

/-- Helper: in any linear space `(L, P)` with `|P| ≥ 3` that has a line containing `|P| - 1` points,
`(L, P)` satisfies Haridis's full `IsNearPencil` definition, with `|L| = |P|` and `|distinctSlopes L| = |P|`. -/
private lemma linear_space_of_base_line_card {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (hLS : IsLinearSpace L P) (hk : 3 ≤ P.card)
    (hbase : ∃ l ∈ L, (pointsOn P l).card = P.card - 1) :
    IsNearPencil L P ∧ L.card = P.card ∧ (distinctSlopes L).card = P.card := by
  rcases hbase with ⟨l₀, hl₀_L, hcard₀⟩
  have hdiff_card : (P \ pointsOn P l₀).card = 1 := by
    have hsub : pointsOn P l₀ ⊆ P := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset hsub, hcard₀]; omega
  obtain ⟨apex, hapex_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hapex_P : apex ∈ P := (Finset.mem_sdiff.mp (hapex_eq ▸ Finset.mem_singleton_self apex)).1
  have hapex_not : ¬ l₀.contains apex := by
    intro h
    have := (Finset.mem_sdiff.mp (hapex_eq ▸ Finset.mem_singleton_self apex)).2
    exact this (Finset.mem_filter.mpr ⟨hapex_P, h⟩)
  have hP_split : ∀ p ∈ P, p ≠ apex → l₀.contains p := by
    intro p hp hne
    by_contra hnot
    have hmem : p ∈ P \ pointsOn P l₀ := Finset.mem_sdiff.mpr ⟨hp, fun h => hnot (Finset.mem_filter.mp h).2⟩
    rw [hapex_eq, Finset.mem_singleton] at hmem
    exact hne hmem
  -- Map each q ∈ pointsOn P l₀ to the unique line in L through apex and q
  have hline_ex : ∀ q ∈ pointsOn P l₀, ∃ l ∈ L.erase l₀, l.contains apex ∧ l.contains q := by
    intro q hq
    have ⟨hqP, hq0⟩ := Finset.mem_filter.mp hq
    have hne : apex ≠ q := fun h => hapex_not (h ▸ hq0)
    obtain ⟨l, hlL, hl_a, hl_q⟩ := hLS.two_points_line apex hapex_P q hqP hne
    exact ⟨l, Finset.mem_erase.mpr ⟨fun h => hapex_not (h ▸ hl_a), hlL⟩, hl_a, hl_q⟩
  choose g hg_mem hg_a hg_q using hline_ex
  have hbij_img : (pointsOn P l₀).attach.image (fun q => g q.1 q.2) = L.erase l₀ := by
    ext l
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact hg_mem q hq
    · intro hl
      have ⟨hl_ne, hl_L⟩ := Finset.mem_erase.mp hl
      obtain ⟨p, hp, q, hq, hpq⟩ :=
        Finset.one_lt_card.mp (by have := hLS.line_two_points l hl_L; omega : 1 < (pointsOn P l).card)
      have ⟨hpP, hpl⟩ := Finset.mem_filter.mp hp
      have ⟨hqP, hql⟩ := Finset.mem_filter.mp hq
      -- At least one of p, q must be apex (else both are on l₀, forcing l = l₀!)
      have h_one_apex : p = apex ∨ q = apex := by
        by_contra hnot
        push Not at hnot
        exact hl_ne (Line2D.eq_of_contains_two hpq hpl hql
          (hP_split p hpP hnot.1) (hP_split q hqP hnot.2))
      rcases h_one_apex with rfl | rfl
      · have hq0 : l₀.contains q := hP_split q hqP hpq.symm
        have hq_in : q ∈ pointsOn P l₀ := Finset.mem_filter.mpr ⟨hqP, hq0⟩
        exact ⟨q, hq_in, Line2D.eq_of_contains_two hpq (hg_a q hq_in) (hg_q q hq_in) hpl hql⟩
      · have hp0 : l₀.contains p := hP_split p hpP hpq
        have hp_in : p ∈ pointsOn P l₀ := Finset.mem_filter.mpr ⟨hpP, hp0⟩
        exact ⟨p, hp_in, Line2D.eq_of_contains_two hpq.symm (hg_a p hp_in) (hg_q p hp_in) hql hpl⟩
  have hbij_inj : Function.Injective (fun q : {x // x ∈ pointsOn P l₀} => g q.1 q.2) := by
    intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
    dsimp only at heq
    apply Subtype.ext
    by_contra hne
    have hq₁0 : l₀.contains q₁ := (Finset.mem_filter.mp hq₁).2
    have hq₂0 : l₀.contains q₂ := (Finset.mem_filter.mp hq₂).2
    have h1 : (g q₁ hq₁).contains q₁ := hg_q q₁ hq₁
    have h2 : (g q₁ hq₁).contains q₂ := heq ▸ hg_q q₂ hq₂
    have hl_eq : g q₁ hq₁ = l₀ := Line2D.eq_of_contains_two hne h1 h2 hq₁0 hq₂0
    exact (Finset.mem_erase.mp (hg_mem q₁ hq₁)).1 hl_eq
  have hcard_er : (L.erase l₀).card = (pointsOn P l₀).card := by
    rw [← hbij_img, Finset.card_image_of_injective _ hbij_inj, Finset.card_attach]
  rw [Finset.card_erase_of_mem hl₀_L] at hcard_er
  have hL_pos : 1 ≤ L.card := Finset.card_pos.mpr ⟨l₀, hl₀_L⟩
  have hL_card : L.card = P.card := by omega
  -- Every line l ∈ L \ {l₀} is g q for some q ∈ pointsOn P l₀, hence pointsOn P l = {apex, q} has card 2
  have hother_spec : ∀ l ∈ L, l ≠ l₀ → (pointsOn P l).card = 2 ∧ l.contains apex := by
    intro l hlL hlne
    have hl_er : l ∈ L.erase l₀ := Finset.mem_erase.mpr ⟨hlne, hlL⟩
    rw [← hbij_img] at hl_er
    rcases Finset.mem_image.mp hl_er with ⟨⟨q, hq⟩, _, rfl⟩
    have ⟨hqP, hq0⟩ := Finset.mem_filter.mp hq
    have hne_aq : apex ≠ q := fun h => hapex_not (h ▸ hq0)
    have hpts : pointsOn P (g q hq) = {apex, q} := by
      ext p
      simp only [pointsOn, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hpP, hpg⟩
        by_cases hpa : p = apex
        · exact Or.inl hpa
        · right
          by_contra hpq
          have hp0 : l₀.contains p := hP_split p hpP hpa
          exact (Finset.mem_erase.mp (hg_mem q hq)).1
            (Line2D.eq_of_contains_two hpq hpg (hg_q q hq) hp0 hq0)
      · rintro (hpa | hpq)
        · rw [hpa]; exact ⟨hapex_P, hg_a q hq⟩
        · rw [hpq]; exact ⟨hqP, hg_q q hq⟩
    exact ⟨by rw [hpts, Finset.card_pair hne_aq], hg_a q hq⟩
  -- All lines in L are pairwise nonparallel, so (distinctSlopes L).card = L.card = P.card
  have hslope_inj : Set.InjOn Line2D.slope (L : Set Line2D) := by
    intro l₁ h₁ l₂ h₂ hpar
    by_cases h10 : l₁ = l₀
    · subst h10
      by_cases h20 : l₂ = l₁
      · exact h20.symm
      · have hl2_er : l₂ ∈ L.erase l₁ := Finset.mem_erase.mpr ⟨h20, h₂⟩
        rw [← hbij_img] at hl2_er
        rcases Finset.mem_image.mp hl2_er with ⟨⟨q, hq⟩, _, rfl⟩
        exact Line2D.eq_of_parallel_of_contains hpar (Finset.mem_filter.mp hq).2 (hg_q q hq)
    · by_cases h20 : l₂ = l₀
      · subst h20
        have hl1_er : l₁ ∈ L.erase l₂ := Finset.mem_erase.mpr ⟨h10, h₁⟩
        rw [← hbij_img] at hl1_er
        rcases Finset.mem_image.mp hl1_er with ⟨⟨q, hq⟩, _, rfl⟩
        exact Line2D.eq_of_parallel_of_contains hpar (hg_q q hq) (Finset.mem_filter.mp hq).2
      · exact Line2D.eq_of_parallel_of_contains hpar (hother_spec l₁ h₁ h10).2 (hother_spec l₂ h₂ h20).2
  have hD_card : (distinctSlopes L).card = P.card := by
    rw [distinctSlopes, Finset.card_image_of_injOn hslope_inj, hL_card]
  have hnp : IsNearPencil L P := by
    refine ⟨l₀, hl₀_L, apex, hapex_P, ?_, hother_spec, ?_⟩
    · intro p hpP
      exact ⟨fun hpl hpa => hapex_not (hpa ▸ hpl), hP_split p hpP⟩
    · intro p hpP hpa
      have hp_in : p ∈ pointsOn P l₀ := Finset.mem_filter.mpr ⟨hpP, hP_split p hpP hpa⟩
      exact ⟨g p hp_in, (Finset.mem_erase.mp (hg_mem p hp_in)).2, hg_a p hp_in, hg_q p hp_in⟩
  exact ⟨hnp, hL_card, hD_card⟩

/-- **Haridis Section 4 Linear-Space Classification Theorem (arXiv:2011.10700v2, pp. 10–11):**
Every linear-space arrangement `(L, P)` in `ℝ²` with `k = |P| ≥ 3` is EITHER:
1. a **near-pencil** (`IsNearPencil L P ∧ L.card = P.card ∧ (distinctSlopes L).card = P.card`), OR
2. the isolated 5-point, 6-line, 4-slope parallelogram-with-diagonals configuration
   (`IsParallelogramWithDiagonals L P`, with `P.card = 5`, `L.card = 6`, `(distinctSlopes L).card = 4`).

In particular, for every `k > 5`, an arrangement with `k` registration marks is a linear space
if and only if it is a near-pencil. -/
theorem haridis_linear_space_classification {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (hLS : IsLinearSpace L P) (hk : 3 ≤ P.card) :
    (IsNearPencil L P ∧ L.card = P.card ∧ (distinctSlopes L).card = P.card) ∨
    IsParallelogramWithDiagonals L P := by
  by_cases hnp : ∃ l ∈ L, (pointsOn P l).card = P.card - 1
  · exact Or.inl (linear_space_of_base_line_card hLS hk hnp)
  · right
    -- By primal Sylvester-Gallai, pick an ordinary line l₀ ∈ L with P ∩ l₀ = {a, b}
    obtain ⟨l₀, hl₀_L, hcard₀⟩ := sylvester_gallai_linear_space hLS hk
    obtain ⟨a, b, hab, hpair₀⟩ := Finset.card_eq_two.mp hcard₀
    have haP : a ∈ P := (Finset.mem_filter.mp (hpair₀ ▸ Finset.mem_insert_self a {b})).1
    have ha0 : l₀.contains a := (Finset.mem_filter.mp (hpair₀ ▸ Finset.mem_insert_self a {b})).2
    have hbP : b ∈ P := (Finset.mem_filter.mp (hpair₀ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).1
    have hb0 : l₀.contains b := (Finset.mem_filter.mp (hpair₀ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).2
    have hord : ∀ p ∈ P, l₀.contains p → p = a ∨ p = b := by
      intro p hp hpl
      have hm : p ∈ pointsOn P l₀ := Finset.mem_filter.mpr ⟨hp, hpl⟩
      rw [hpair₀, Finset.mem_insert, Finset.mem_singleton] at hm
      exact hm
    -- Let R = P \ {a, b}. Since (L, P) is not a near-pencil, |R| ≥ 2
    set R := P \ pointsOn P l₀
    have hR_card : 2 ≤ R.card := by
      have hsub : pointsOn P l₀ ⊆ P := Finset.filter_subset _ _
      rw [show R = P \ pointsOn P l₀ from rfl, Finset.card_sdiff_of_subset hsub, hcard₀]
      by_contra hlt
      have hP3 : P.card = 3 := by omega
      exact hnp ⟨l₀, hl₀_L, by omega⟩
    have hR_not_on : ∀ p ∈ R, p ∈ P ∧ ¬ l₀.contains p := by
      intro p hp
      have ⟨hpP, hnot⟩ := Finset.mem_sdiff.mp hp
      exact ⟨hpP, fun h => hnot (Finset.mem_filter.mpr ⟨hpP, h⟩)⟩
    -- Step 1: There exist distinct c, d ∈ R with cd ∥ l₀ (i.e. ty l₀ c = ty l₀ d)
    have hpar_cd : ∃ c ∈ R, ∃ d ∈ R, c ≠ d ∧ ty l₀ c = ty l₀ d := by
      obtain ⟨c, hcR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      obtain ⟨hcP, hc0⟩ := hR_not_on c hcR
      have hac : a ≠ c := fun h => hc0 (h ▸ ha0)
      obtain ⟨lac, hlac_L, hlac_a, hlac_c⟩ := hLS.two_points_line a haP c hcP hac
      -- Since (L, P) is not a near-pencil, pointsOn P lac cannot have size |P| - 1 (nor |P| since b ∉ lac)
      have hb_not_lac : ¬ lac.contains b := fun h =>
        hc0 (Line2D.eq_of_contains_two hab ha0 hb0 hlac_a h ▸ hlac_c)
      have hnot_all_ac : ∃ d ∈ R, ¬ lac.contains d := by
        by_contra hall
        push Not at hall
        have hsub : P.erase b ⊆ pointsOn P lac := by
          intro p hp
          have ⟨hpb, hpP⟩ := Finset.mem_erase.mp hp
          refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
          by_cases hp0 : l₀.contains p
          · rcases hord p hpP hp0 with rfl | rfl
            · exact hlac_a
            · exact absurd rfl hpb
          · exact hall p (Finset.mem_sdiff.mpr ⟨hpP, fun h => hp0 (Finset.mem_filter.mp h).2⟩)
        have hle1 := Finset.card_le_card hsub
        have hle2 : (pointsOn P lac).card ≤ (P.erase b).card :=
          Finset.card_le_card (fun p hp => Finset.mem_erase.mpr
            ⟨fun h => hb_not_lac (h ▸ (Finset.mem_filter.mp hp).2), (Finset.mem_filter.mp hp).1⟩)
        rw [Finset.card_erase_of_mem hbP] at hle1 hle2
        exact hnp ⟨lac, hlac_L, by omega⟩
      obtain ⟨d, hdR, hd_not_lac⟩ := hnot_all_ac
      obtain ⟨hdP, hd0⟩ := hR_not_on d hdR
      have hcd : c ≠ d := fun h => hd_not_lac (h ▸ hlac_c)
      obtain ⟨lcd, hlcd_L, hlcd_c, hlcd_d⟩ := hLS.two_points_line c hcP d hdP hcd
      by_cases hp1 : lcd.Parallel l₀
      · exact ⟨c, hcR, d, hdR, hcd, (parallel_base_iff_ty_eq hlcd_c hlcd_d hcd).mp hp1⟩
      · -- lcd meets l₀ at a or b; cannot be a (else d ∈ lac), so must be b!
        obtain ⟨q, ⟨hq_cd, hq_0, hqP⟩, _⟩ := hLS.arr.nonparallel_meet_in_P lcd hlcd_L l₀ hl₀_L hp1
        have hq_b : q = b := by
          rcases hord q hqP hq_0 with rfl | rfl
          · exfalso
            have : lcd = lac := Line2D.eq_of_contains_two hac hq_cd hlcd_c hlac_a hlac_c
            exact hd_not_lac (this ▸ hlcd_d)
          · rfl
        have hlcd_b : lcd.contains b := hq_b ▸ hq_cd
        have ha_not_lcd : ¬ lcd.contains a := fun h =>
          hc0 (Line2D.eq_of_contains_two hab ha0 hb0 h hlcd_b ▸ hlcd_c)
        -- Since not near-pencil, ∃ e ∈ R not on lcd
        have hnot_all_cd : ∃ e ∈ R, ¬ lcd.contains e := by
          by_contra hall
          push Not at hall
          have hsub : P.erase a ⊆ pointsOn P lcd := by
            intro p hp
            have ⟨hpa, hpP⟩ := Finset.mem_erase.mp hp
            refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
            by_cases hp0 : l₀.contains p
            · rcases hord p hpP hp0 with rfl | rfl
              · exact absurd rfl hpa
              · exact hlcd_b
            · exact hall p (Finset.mem_sdiff.mpr ⟨hpP, fun h => hp0 (Finset.mem_filter.mp h).2⟩)
          have hle1 := Finset.card_le_card hsub
          have hle2 : (pointsOn P lcd).card ≤ (P.erase a).card :=
            Finset.card_le_card (fun p hp => Finset.mem_erase.mpr
              ⟨fun h => ha_not_lcd (h ▸ (Finset.mem_filter.mp hp).2), (Finset.mem_filter.mp hp).1⟩)
          rw [Finset.card_erase_of_mem haP] at hle1 hle2
          exact hnp ⟨lcd, hlcd_L, by omega⟩
        obtain ⟨e, heR, he_not_lcd⟩ := hnot_all_cd
        obtain ⟨heP, he0⟩ := hR_not_on e heR
        have hec : e ≠ c := fun h => he_not_lcd (h ▸ hlcd_c)
        have hed : e ≠ d := fun h => he_not_lcd (h ▸ hlcd_d)
        obtain ⟨lec, hlec_L, hlec_e, hlec_c⟩ := hLS.two_points_line e heP c hcP hec
        obtain ⟨led, hled_L, hled_e, hled_d⟩ := hLS.two_points_line e heP d hdP hed
        by_cases hpec : lec.Parallel l₀
        · exact ⟨e, heR, c, hcR, hec, (parallel_base_iff_ty_eq hlec_e hlec_c hec).mp hpec⟩
        · by_cases hped : led.Parallel l₀
          · exact ⟨e, heR, d, hdR, hed, (parallel_base_iff_ty_eq hled_e hled_d hed).mp hped⟩
          · -- Neither lec nor led can hit b (else e ∈ lcd), so BOTH hit a -> lec = led -> e ∈ lcd!
            exfalso
            obtain ⟨q1, ⟨hq1_l, hq1_0, hq1P⟩, _⟩ := hLS.arr.nonparallel_meet_in_P lec hlec_L l₀ hl₀_L hpec
            obtain ⟨q2, ⟨hq2_l, hq2_0, hq2P⟩, _⟩ := hLS.arr.nonparallel_meet_in_P led hled_L l₀ hl₀_L hped
            have hbc : b ≠ c := fun h => hc0 (h ▸ hb0)
            have hbd : b ≠ d := fun h => hd0 (h ▸ hb0)
            have hq1_a : q1 = a := by
              rcases hord q1 hq1P hq1_0 with rfl | rfl
              · rfl
              · exfalso
                have : lec = lcd := Line2D.eq_of_contains_two hbc hq1_l hlec_c hlcd_b hlcd_c
                exact he_not_lcd (this ▸ hlec_e)
            have hq2_a : q2 = a := by
              rcases hord q2 hq2P hq2_0 with rfl | rfl
              · rfl
              · exfalso
                have : led = lcd := Line2D.eq_of_contains_two hbd hq2_l hled_d hlcd_b hlcd_d
                exact he_not_lcd (this ▸ hled_e)
            have hae : a ≠ e := fun h => he0 (h ▸ ha0)
            have heq_l : lec = led := Line2D.eq_of_contains_two hae
              (hq1_a ▸ hq1_l) hlec_e (hq2_a ▸ hq2_l) hled_e
            have : lec = lcd := Line2D.eq_of_contains_two hcd hlec_c (heq_l ▸ hled_d) hlcd_c hlcd_d
            exact he_not_lcd (this ▸ hlec_e)
    -- Step 2: By trapezoid_must_be_parallelogram, orient c, d so tx d - tx c = tx b - tx a
    obtain ⟨c₀, hc₀R, d₀, hd₀R, hc₀d₀, hty_c₀d₀⟩ := hpar_cd
    obtain ⟨hc₀P, hc₀0⟩ := hR_not_on c₀ hc₀R
    obtain ⟨hd₀P, hd₀0⟩ := hR_not_on d₀ hd₀R
    have hpara := trapezoid_must_be_parallelogram hLS hl₀_L haP hbP hc₀P hd₀P hab hc₀d₀
      hord ha0 hb0 hc₀0 hd₀0 hty_c₀d₀
    have horient : ∃ c ∈ P, ∃ d ∈ P, c ≠ d ∧ ¬ l₀.contains c ∧ ¬ l₀.contains d ∧
        ty l₀ c = ty l₀ d ∧ tx l₀ d - tx l₀ c = tx l₀ b - tx l₀ a := by
      rcases hpara with hpos | hneg
      · exact ⟨c₀, hc₀P, d₀, hd₀P, hc₀d₀, hc₀0, hd₀0, hty_c₀d₀, hpos⟩
      · exact ⟨d₀, hd₀P, c₀, hc₀P, hc₀d₀.symm, hd₀0, hc₀0, hty_c₀d₀.symm, by linarith⟩
    obtain ⟨c, hcP, d, hdP, hcd, hc0, hd0, hty_cd, htx_para⟩ := horient
    set xa := tx l₀ a
    set xb := tx l₀ b
    set xc := tx l₀ c
    set xd := tx l₀ d
    set s := ty l₀ c
    have hya : ty l₀ a = 0 := (ty_eq_zero_iff l₀ a).mpr ha0
    have hyb : ty l₀ b = 0 := (ty_eq_zero_iff l₀ b).mpr hb0
    have hyd : ty l₀ d = s := hty_cd.symm
    have hs_ne : s ≠ 0 := mt (ty_eq_zero_iff l₀ c).mp hc0
    have hA_ne : xb - xa ≠ 0 := fun h => hab (eq_of_tx_ty_eq (by linarith) (by linarith))
    -- Construct the 6 lines: l₀ (ab), lcd, lac, lbd, lad, lbc, and the diagonal center e ∈ P
    have hac : a ≠ c := fun h => hc0 (h ▸ ha0)
    have hbd : b ≠ d := fun h => hd0 (h ▸ hb0)
    have had : a ≠ d := fun h => hd0 (h ▸ ha0)
    have hbc : b ≠ c := fun h => hc0 (h ▸ hb0)
    obtain ⟨lcd, hlcd_L, hlcd_c, hlcd_d⟩ := hLS.two_points_line c hcP d hdP hcd
    obtain ⟨lac, hlac_L, hlac_a, hlac_c⟩ := hLS.two_points_line a haP c hcP hac
    obtain ⟨lbd, hlbd_L, hlbd_b, hlbd_d⟩ := hLS.two_points_line b hbP d hdP hbd
    obtain ⟨lad, hlad_L, hlad_a, hlad_d⟩ := hLS.two_points_line a haP d hdP had
    obtain ⟨lbc, hlbc_L, hlbc_b, hlbc_c⟩ := hLS.two_points_line b hbP c hcP hbc
    -- lad and lbc are nonparallel -> meet at center e ∈ P with ty e = s / 2
    have hnp_diag : ¬ lad.Parallel lbc := by
      intro hpar
      have hdet := parallel_coord_det_zero (l₀ := l₀) hpar hlad_a hlad_d hlbc_b hlbc_c
      have h1 : (xd - xa) * (s - 0) = (s - 0) * (xc - xb) := by
        simpa only [xa, xb, xc, xd, s, hya, hyb, hyd] using hdet
      have h2sA : 2 * s * (xb - xa) = 0 := by linear_combination h1 - s * htx_para
      exact mul_ne_zero (mul_ne_zero two_ne_zero hs_ne) hA_ne h2sA
    obtain ⟨e, ⟨he_ad, he_bc, heP⟩, _⟩ := hLS.arr.nonparallel_meet_in_P lad hlad_L lbc hlbc_L hnp_diag
    have hye : 2 * ty l₀ e = s := by
      have h1 := collinear_coord_det_zero (l₀ := l₀) hlad_a hlad_d he_ad
      have h2 := collinear_coord_det_zero (l₀ := l₀) hlbc_b hlbc_c he_bc
      have h1' : (xd - xa) * ty l₀ e = s * (tx l₀ e - xa) := by
        simpa only [xa, xd, s, hya, hyd, sub_zero] using h1
      have h2' : (xc - xb) * ty l₀ e = s * (tx l₀ e - xb) := by
        simpa only [xb, xc, s, hyb, sub_zero] using h2
      have h3 : (xb - xa) * (2 * ty l₀ e - s) = 0 := by linear_combination h1' - h2' - ty l₀ e * htx_para
      linarith [(mul_eq_zero.mp h3).resolve_left hA_ne]
    -- Show lac ∥ lbd
    have hpar_ac_bd : lac.Parallel lbd := by
      by_contra hnp
      obtain ⟨q, ⟨hq_ac, hq_bd, _⟩, _⟩ := hLS.arr.nonparallel_meet_in_P lac hlac_L lbd hlbd_L hnp
      have h1 := collinear_coord_det_zero (l₀ := l₀) hlac_a hlac_c hq_ac
      have h2 := collinear_coord_det_zero (l₀ := l₀) hlbd_b hlbd_d hq_bd
      have h1' : (xc - xa) * ty l₀ q = s * (tx l₀ q - xa) := by
        simpa only [xa, xc, s, hya, sub_zero] using h1
      have h2' : (xd - xb) * ty l₀ q = s * (tx l₀ q - xb) := by
        simpa only [xb, xd, s, hyb, hyd, sub_zero] using h2
      have h3 : s * (xb - xa) = 0 := by linear_combination h2' - h1' - ty l₀ q * htx_para
      exact mul_ne_zero hs_ne hA_ne h3
    -- Step 3: Prove P = {a, b, c, d, e}
    have hP_eq : P = {a, b, c, d, e} := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hwP
        by_contra hnot5
        push Not at hnot5
        rcases hnot5 with ⟨hwa, hwb, hwc, hwd, hwe⟩
        have hw0 : ¬ l₀.contains w := fun h => (hord w hwP h).elim hwa hwb
        -- First rule out ty l₀ w = s (i.e. w on lcd)
        have hty_w_ne_s : ty l₀ w ≠ s := by
          intro hws
          have h1 := trapezoid_must_be_parallelogram hLS hl₀_L haP hbP hcP hwP hab hwc.symm
            hord ha0 hb0 hc0 hw0 hws.symm
          have h2 := trapezoid_must_be_parallelogram hLS hl₀_L haP hbP hdP hwP hab hwd.symm
            hord ha0 hb0 hd0 hw0 (hty_cd.symm.trans hws.symm)
          rcases h1 with h1p | h1n
          · exact hwd (eq_of_tx_ty_eq (by linarith) (by linarith))
          · rcases h2 with h2p | h2n
            · exact hA_ne (by linarith)
            · exact hA_ne (by linarith)
        -- Now lines wc and wd are both nonparallel to l₀, so both hit l₀ in {a, b}
        obtain ⟨lwc, hlwc_L, hlwc_w, hlwc_c⟩ := hLS.two_points_line w hwP c hcP hwc
        obtain ⟨lwd, hlwd_L, hlwd_w, hlwd_d⟩ := hLS.two_points_line w hwP d hdP hwd
        have hnp_wc : ¬ lwc.Parallel l₀ := by
          rw [parallel_base_iff_ty_eq hlwc_w hlwc_c hwc]; exact hty_w_ne_s
        have hnp_wd : ¬ lwd.Parallel l₀ := by
          rw [parallel_base_iff_ty_eq hlwd_w hlwd_d hwd]; rw [hyd]; exact hty_w_ne_s
        obtain ⟨q1, ⟨hq1_l, hq1_0, hq1P⟩, _⟩ := hLS.arr.nonparallel_meet_in_P lwc hlwc_L l₀ hl₀_L hnp_wc
        obtain ⟨q2, ⟨hq2_l, hq2_0, hq2P⟩, _⟩ := hLS.arr.nonparallel_meet_in_P lwd hlwd_L l₀ hl₀_L hnp_wd
        have hq1_ne_q2 : q1 ≠ q2 := by
          intro heq
          have hwq1 : w ≠ q1 := fun h => hw0 (h ▸ hq1_0)
          have hl_eq : lwc = lwd := Line2D.eq_of_contains_two hwq1 hlwc_w hq1_l hlwd_w (heq ▸ hq2_l)
          have hl_cd : lwc = lcd := Line2D.eq_of_contains_two hcd hlwc_c (hl_eq ▸ hlwd_d) hlcd_c hlcd_d
          have hpar_cd0 : lcd.Parallel l₀ := (parallel_base_iff_ty_eq hlcd_c hlcd_d hcd).mpr hty_cd
          exact hnp_wc (hl_cd ▸ hpar_cd0)
        rcases hord q1 hq1P hq1_0 with rfl | rfl <;> rcases hord q2 hq2P hq2_0 with rfl | rfl
        · exact hq1_ne_q2 rfl
        · -- lwc = lac and lwd = lbd -> w ∈ lac ∩ lbd, impossible since lac ∥ lbd and a ≠ b!
          have e1 : lwc = lac := Line2D.eq_of_contains_two hac hq1_l hlwc_c hlac_a hlac_c
          have e2 : lwd = lbd := Line2D.eq_of_contains_two hbd hq2_l hlwd_d hlbd_b hlbd_d
          have hlac_eq_lbd : lac = lbd :=
            Line2D.eq_of_parallel_of_contains hpar_ac_bd (e1 ▸ hlwc_w) (e2 ▸ hlwd_w)
          exact hc0 (Line2D.eq_of_contains_two hab ha0 hb0 hlac_a (hlac_eq_lbd ▸ hlbd_b) ▸ hlac_c)
        · -- lwc = lbc and lwd = lad -> w ∈ lad ∩ lbc = {e}!
          have e1 : lwc = lbc := Line2D.eq_of_contains_two hbc hq1_l hlwc_c hlbc_b hlbc_c
          have e2 : lwd = lad := Line2D.eq_of_contains_two had hq2_l hlwd_d hlad_a hlad_d
          exact hwe ((Line2D.eq_inter_of_contains hnp_diag (e2 ▸ hlwd_w) (e1 ▸ hlwc_w)).trans
            (Line2D.eq_inter_of_contains hnp_diag he_ad he_bc).symm)
        · exact hq1_ne_q2 rfl
      · rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
    -- All 5 points a, b, c, d, e are pairwise distinct
    have hea : e ≠ a := fun h => hs_ne (by rw [h, hya] at hye; linarith)
    have heb : e ≠ b := fun h => hs_ne (by rw [h, hyb] at hye; linarith)
    have hec : e ≠ c := fun h => hs_ne (by rw [h] at hye; linarith)
    have hed : e ≠ d := fun h => hs_ne (by rw [h, hyd] at hye; linarith)
    have hP_card : P.card = 5 := by
      rw [hP_eq]
      rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hea.symm]),
          Finset.card_insert_of_notMem (by simp [hbc, hbd, heb.symm]),
          Finset.card_insert_of_notMem (by simp [hcd, hec.symm]),
          Finset.card_insert_of_notMem (by simp [hed.symm]),
          Finset.card_singleton]
    -- Step 4: Prove L = {l₀, lcd, lac, lbd, lad, lbc} and L.card = 6
    have hL_eq : L = {l₀, lcd, lac, lbd, lad, lbc} := by
      ext l
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hlL
        obtain ⟨p, hp, q, hq, hpq⟩ :=
          Finset.one_lt_card.mp (by have := hLS.line_two_points l hlL; omega : 1 < (pointsOn P l).card)
        have ⟨hpP, hpl⟩ := Finset.mem_filter.mp hp
        have ⟨hqP, hql⟩ := Finset.mem_filter.mp hq
        rw [hP_eq] at hpP hqP
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpP hqP
        rcases hpP with rfl | rfl | rfl | rfl | rfl <;>
          rcases hqP with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hpq
        · left; exact Line2D.eq_of_contains_two hpq hpl hql ha0 hb0
        · right; right; left; exact Line2D.eq_of_contains_two hpq hpl hql hlac_a hlac_c
        · right; right; right; right; left; exact Line2D.eq_of_contains_two hpq hpl hql hlad_a hlad_d
        · right; right; right; right; left; exact Line2D.eq_of_contains_two hpq hpl hql hlad_a he_ad
        · left; exact Line2D.eq_of_contains_two hpq hpl hql hb0 ha0
        · exact absurd rfl hpq
        · right; right; right; right; right; exact Line2D.eq_of_contains_two hpq hpl hql hlbc_b hlbc_c
        · right; right; right; left; exact Line2D.eq_of_contains_two hpq hpl hql hlbd_b hlbd_d
        · right; right; right; right; right; exact Line2D.eq_of_contains_two hpq hpl hql hlbc_b he_bc
        · right; right; left; exact Line2D.eq_of_contains_two hpq hpl hql hlac_c hlac_a
        · right; right; right; right; right; exact Line2D.eq_of_contains_two hpq hpl hql hlbc_c hlbc_b
        · exact absurd rfl hpq
        · right; left; exact Line2D.eq_of_contains_two hpq hpl hql hlcd_c hlcd_d
        · right; right; right; right; right; exact Line2D.eq_of_contains_two hpq hpl hql hlbc_c he_bc
        · right; right; right; right; left; exact Line2D.eq_of_contains_two hpq hpl hql hlad_d hlad_a
        · right; right; right; left; exact Line2D.eq_of_contains_two hpq hpl hql hlbd_d hlbd_b
        · right; left; exact Line2D.eq_of_contains_two hpq hpl hql hlcd_d hlcd_c
        · exact absurd rfl hpq
        · right; right; right; right; left; exact Line2D.eq_of_contains_two hpq hpl hql hlad_d he_ad
        · right; right; right; right; left; exact Line2D.eq_of_contains_two hpq hpl hql he_ad hlad_a
        · right; right; right; right; right; exact Line2D.eq_of_contains_two hpq hpl hql he_bc hlbc_b
        · right; right; right; right; right; exact Line2D.eq_of_contains_two hpq hpl hql he_bc hlbc_c
        · right; right; right; right; left; exact Line2D.eq_of_contains_two hpq hpl hql he_ad hlad_d
        · exact absurd rfl hpq
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption
    -- All 6 lines are pairwise distinct (quick incidence checks!)
    have hl0_ne_cd : l₀ ≠ lcd := fun h => hc0 (h ▸ hlcd_c)
    have hl0_ne_ac : l₀ ≠ lac := fun h => hc0 (h ▸ hlac_c)
    have hl0_ne_bd : l₀ ≠ lbd := fun h => hd0 (h ▸ hlbd_d)
    have hl0_ne_ad : l₀ ≠ lad := fun h => hd0 (h ▸ hlad_d)
    have hl0_ne_bc : l₀ ≠ lbc := fun h => hc0 (h ▸ hlbc_c)
    have hcd_ne_ac : lcd ≠ lac := fun h =>
      hs_ne (by have := (parallel_base_iff_ty_eq hlcd_c hlcd_d hcd).mpr hty_cd
                have h2 := (parallel_base_iff_ty_eq hlcd_c (h ▸ hlac_a) hac.symm).mp this
                linarith)
    have hcd_ne_bd : lcd ≠ lbd := fun h =>
      hs_ne (by have := (parallel_base_iff_ty_eq hlcd_c hlcd_d hcd).mpr hty_cd
                have h2 := (parallel_base_iff_ty_eq hlcd_d (h ▸ hlbd_b) hbd.symm).mp this
                linarith)
    have hcd_ne_ad : lcd ≠ lad := fun h =>
      hs_ne (by have := (parallel_base_iff_ty_eq hlcd_c hlcd_d hcd).mpr hty_cd
                have h2 := (parallel_base_iff_ty_eq hlcd_d (h ▸ hlad_a) had.symm).mp this
                linarith)
    have hcd_ne_bc : lcd ≠ lbc := fun h =>
      hs_ne (by have := (parallel_base_iff_ty_eq hlcd_c hlcd_d hcd).mpr hty_cd
                have h2 := (parallel_base_iff_ty_eq hlcd_c (h ▸ hlbc_b) hbc.symm).mp this
                linarith)
    have hac_ne_bd : lac ≠ lbd := fun h =>
      hc0 (Line2D.eq_of_contains_two hab ha0 hb0 hlac_a (h ▸ hlbd_b) ▸ hlac_c)
    have hac_ne_ad : lac ≠ lad := fun h =>
      hcd_ne_ac (Line2D.eq_of_contains_two hcd hlcd_c hlcd_d hlac_c (h ▸ hlad_d))
    have hac_ne_bc : lac ≠ lbc := fun h =>
      hl0_ne_ac (Line2D.eq_of_contains_two hab ha0 hb0 hlac_a (h ▸ hlbc_b))
    have hbd_ne_ad : lbd ≠ lad := fun h =>
      hl0_ne_bd (Line2D.eq_of_contains_two hab ha0 hb0 (h ▸ hlad_a) hlbd_b)
    have hbd_ne_bc : lbd ≠ lbc := fun h =>
      hcd_ne_bd (Line2D.eq_of_contains_two hcd hlcd_c hlcd_d (h ▸ hlbc_c) hlbd_d)
    have had_ne_bc : lad ≠ lbc := fun h => hnp_diag (h ▸ Line2D.parallel_refl _)
    have hL_card : L.card = 6 := by
      rw [hL_eq]
      rw [Finset.card_insert_of_notMem (by simp [hl0_ne_cd, hl0_ne_ac, hl0_ne_bd, hl0_ne_ad, hl0_ne_bc]),
          Finset.card_insert_of_notMem (by simp [hcd_ne_ac, hcd_ne_bd, hcd_ne_ad, hcd_ne_bc]),
          Finset.card_insert_of_notMem (by simp [hac_ne_bd, hac_ne_ad, hac_ne_bc]),
          Finset.card_insert_of_notMem (by simp [hbd_ne_ad, hbd_ne_bc]),
          Finset.card_pair had_ne_bc]
    have hpar_l0_cd : l₀.Parallel lcd :=
      ((parallel_base_iff_ty_eq hlcd_c hlcd_d hcd).mpr hty_cd).symm
    have hD_eq : distinctSlopes L = {l₀.slope, lac.slope, lad.slope, lbc.slope} := by
      ext s
      simp only [distinctSlopes, hL_eq, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨l, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
        · exact Or.inl rfl
        · exact Or.inl hpar_l0_cd.symm
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inl hpar_ac_bd.symm)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨l₀, Or.inl rfl, rfl⟩
        · exact ⟨lac, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
        · exact ⟨lad, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl⟩
        · exact ⟨lbc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), rfl⟩
    have hs0_ac : l₀.slope ≠ lac.slope := fun h =>
      hl0_ne_ac (Line2D.eq_of_parallel_of_contains h ha0 hlac_a)
    have hs0_ad : l₀.slope ≠ lad.slope := fun h =>
      hl0_ne_ad (Line2D.eq_of_parallel_of_contains h ha0 hlad_a)
    have hs0_bc : l₀.slope ≠ lbc.slope := fun h =>
      hl0_ne_bc (Line2D.eq_of_parallel_of_contains h hb0 hlbc_b)
    have hsac_ad : lac.slope ≠ lad.slope := fun h =>
      hac_ne_ad (Line2D.eq_of_parallel_of_contains h hlac_a hlad_a)
    have hsac_bc : lac.slope ≠ lbc.slope := fun h =>
      hac_ne_bc (Line2D.eq_of_parallel_of_contains h hlac_c hlbc_c)
    have hsad_bc : lad.slope ≠ lbc.slope := hnp_diag
    have hD_card : (distinctSlopes L).card = 4 := by
      rw [hD_eq]
      rw [Finset.card_insert_of_notMem (by simp [hs0_ac, hs0_ad, hs0_bc]),
          Finset.card_insert_of_notMem (by simp [hsac_ad, hsac_bc]),
          Finset.card_pair hsad_bc]
    exact ⟨a, b, c, d, e, l₀, lcd, lac, lbd, lad, lbc,
      hP_eq, hP_card, hL_eq, hL_card, hD_card,
      hpar_l0_cd, hpar_ac_bd,
      ha0, hb0, hlcd_c, hlcd_d, hlac_a, hlac_c, hlbd_b, hlbd_d,
      hlad_a, hlad_d, he_ad, hlbc_b, hlbc_c, he_bc⟩

/-- Corollary (Haridis Section 4, p. 11): Every linear-space arrangement with `k > 5`
registration marks is a near-pencil (with `|L| = k` and `|D| = k`). -/
theorem haridis_linear_space_gt_five {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (hLS : IsLinearSpace L P) (hk : 5 < P.card) :
    IsNearPencil L P ∧ L.card = P.card ∧ (distinctSlopes L).card = P.card := by
  rcases haridis_linear_space_classification hLS (by omega) with h | hpara
  · exact h
  · rcases hpara with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h5, _⟩
    omega

/-- **Haridis Section 4 "If and Only If" Characterization (arXiv:2011.10700v2, p. 11):**
For any arrangement `(L, P)` with `k = |P| > 5` registration marks, `(L, P)` is a linear space
**if and only if** it is a near-pencil. -/
theorem haridis_linear_space_gt_five_iff {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (hA : IsArrangement L P) (hk : 5 < P.card) :
    IsLinearSpace L P ↔ IsNearPencil L P :=
  ⟨fun hLS => (haridis_linear_space_gt_five hLS hk).1,
   fun hnp => hnp.isLinearSpace hA (by omega)⟩

/-- Exact characterization for `k = 2` (Haridis Section 3, p. 6): every arrangement with
`2` registration marks has exactly `3` construction lines and `2` distinct slopes. -/
theorem haridis_k_eq_two {L : Finset Line2D} {P : Finset (ℝ × ℝ)}
    (hA : IsArrangement L P) (hk : P.card = 2) :
    L.card = 3 ∧ (distinctSlopes L).card = 2 := by
  have hup := haridis_conjecture_1 hA (by omega)
  have hlo := haridis_problem_1_lower_bound hA
  have hsl := haridis_problem_2_slope_bounds hA (by omega)
  have hge3 : 3 ≤ L.card := by
    by_contra hlt
    rcases (by omega : L.card = 0 ∨ L.card = 1 ∨ L.card = 2) with h | h | h <;>
      (rw [h, hk] at hlo; exact absurd hlo (by decide))
  omega

/-- **Existence of Near-Pencil Linear Spaces for every `k ≥ 3`:**
Strengthens `exists_near_pencil` to confirm Haridis's full `IsNearPencil` and `IsLinearSpace`
predicates alongside `(|P|, |L|, |D|) = (k, k, k)`. -/
theorem exists_near_pencil_linear_space (k : ℕ) (hk : 3 ≤ k) :
    ∃ L P, IsLinearSpace L P ∧ IsNearPencil L P ∧
      P.card = k ∧ L.card = k ∧ (distinctSlopes L).card = k := by
  let rays : Finset Line2D := (Finset.range (k - 1)).image (fun i : ℕ => rayLine (i : ℝ))
  let L : Finset Line2D := insert (hline 0) rays
  let basePts : Finset (ℝ × ℝ) := (Finset.range (k - 1)).image (fun i : ℕ => ((i : ℝ), (0 : ℝ)))
  let P : Finset (ℝ × ℝ) := insert ((0 : ℝ), (1 : ℝ)) basePts
  have hray_inj : Function.Injective (fun i : ℕ => rayLine (i : ℝ)) := by
    intro i j hij
    exact Nat.cast_injective ((rayLine_slope_eq_iff _ _).mp (congr_arg Line2D.slope hij))
  have hnot_h : hline 0 ∉ rays := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    exact rayLine_not_parallel_hline (i : ℝ) 0 (congr_arg Line2D.slope hi)
  have hL_card : L.card = k := by
    rw [Finset.card_insert_of_notMem hnot_h, Finset.card_image_of_injective _ hray_inj,
      Finset.card_range]
    omega
  have hnot_apex : ((0 : ℝ), (1 : ℝ)) ∉ basePts := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    have := congr_arg Prod.snd hi; norm_num at this
  have hP_card : P.card = k := by
    rw [Finset.card_insert_of_notMem hnot_apex, Finset.card_image_of_injective, Finset.card_range]
    · omega
    · intro i j hij; exact Nat.cast_injective (congr_arg Prod.fst hij)
  have hpw : Set.InjOn Line2D.slope (L : Set Line2D) := by
    intro l₁ h₁ l₂ h₂ hpar
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · rfl
    · rcases Finset.mem_image.mp h₂' with ⟨j, _, rfl⟩
      exact absurd hpar.symm (rayLine_not_parallel_hline _ _)
    · rcases Finset.mem_image.mp h₁' with ⟨i, _, rfl⟩
      exact absurd hpar (rayLine_not_parallel_hline _ _)
    · rcases Finset.mem_image.mp h₁' with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h₂' with ⟨j, _, rfl⟩
      rw [(rayLine_slope_eq_iff _ _).mp hpar]
  have hD_card : (distinctSlopes L).card = k := by
    rw [distinctSlopes, Finset.card_image_of_injOn hpw, hL_card]
  have hP_eq : P = interPoints L := by
    ext p
    rw [mem_interPoints_iff]
    constructor
    · intro hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact ⟨rayLine 0, Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩),
          rayLine 1, Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩),
          by rw [rayLine_slope_eq_iff]; norm_num,
          by rw [rayLine_contains]; norm_num, by rw [rayLine_contains]; norm_num⟩
      · rcases Finset.mem_image.mp hp' with ⟨i, hi, rfl⟩
        exact ⟨rayLine (i : ℝ), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi),
          hline 0, Finset.mem_insert_self _ _, rayLine_not_parallel_hline _ _,
          by rw [rayLine_contains]; ring, by rw [hline_contains]⟩
    · rintro ⟨l₁, h₁, l₂, h₂, hnp, hp₁, hp₂⟩
      rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
        rcases Finset.mem_insert.mp h₂ with rfl | h₂'
      · exact absurd (Line2D.parallel_refl _) hnp
      · rcases Finset.mem_image.mp h₂' with ⟨j, hj, rfl⟩
        rw [hline_contains] at hp₁; rw [rayLine_contains] at hp₂
        have hx : p.1 = (j : ℝ) := by rw [hp₁] at hp₂; linarith
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, Prod.ext hx.symm hp₁.symm⟩)
      · rcases Finset.mem_image.mp h₁' with ⟨i, hi, rfl⟩
        rw [rayLine_contains] at hp₁; rw [hline_contains] at hp₂
        have hx : p.1 = (i : ℝ) := by rw [hp₂] at hp₁; linarith
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, Prod.ext hx.symm hp₂.symm⟩)
      · rcases Finset.mem_image.mp h₁' with ⟨i, _, rfl⟩
        rcases Finset.mem_image.mp h₂' with ⟨j, _, rfl⟩
        have hij : (i : ℝ) ≠ (j : ℝ) := mt (rayLine_slope_eq_iff _ _).mpr hnp
        rw [rayLine_contains] at hp₁ hp₂
        have hy : p.2 = 1 := by
          have : ((i : ℝ) - (j : ℝ)) * (p.2 - 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h | h
          · exact absurd (sub_eq_zero.mp h) hij
          · linarith
        have hx : p.1 = 0 := by rw [hy] at hp₁; linarith
        have hp_eq : p = (0, 1) := Prod.ext hx hy
        rw [hp_eq]
        exact Finset.mem_insert_self _ _
  have hA : IsArrangement L P := hP_eq ▸ isArrangement_interPoints L
  have hnp : IsNearPencil L P := by
    refine ⟨hline 0, Finset.mem_insert_self _ _, ((0 : ℝ), (1 : ℝ)), Finset.mem_insert_self _ _,
      ?_, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · simp [hline_contains]
      · rcases Finset.mem_image.mp hp' with ⟨i, _, rfl⟩
        simp only [hline_contains, ne_eq, Prod.mk.injEq, true_iff, not_and]
        intro _; norm_num
    · intro l hl hlne
      have hl_ray : l ∈ rays := (Finset.mem_insert.mp hl).resolve_left hlne
      rcases Finset.mem_image.mp hl_ray with ⟨i, hi, rfl⟩
      have hpts : pointsOn P (rayLine (i : ℝ)) = {((0 : ℝ), (1 : ℝ)), ((i : ℝ), (0 : ℝ))} := by
        ext p
        simp only [pointsOn, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, rayLine_contains]
        constructor
        · rintro ⟨hpP, hcon⟩
          rcases Finset.mem_insert.mp hpP with rfl | hp'
          · exact Or.inl rfl
          · rcases Finset.mem_image.mp hp' with ⟨j, _, rfl⟩
            right; exact Prod.ext (by linarith) rfl
        · rintro (rfl | rfl)
          · exact ⟨Finset.mem_insert_self _ _, by ring⟩
          · exact ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi), by ring⟩
      have hpair_ne : ((0 : ℝ), (1 : ℝ)) ≠ ((i : ℝ), (0 : ℝ)) := by
        intro h; have := congr_arg Prod.snd h; norm_num at this
      exact ⟨by rw [hpts, Finset.card_pair hpair_ne], by rw [rayLine_contains]; ring⟩
    · intro p hp hne
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact absurd rfl hne
      · rcases Finset.mem_image.mp hp' with ⟨i, hi, rfl⟩
        exact ⟨rayLine (i : ℝ), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi),
          by rw [rayLine_contains]; ring, by rw [rayLine_contains]; ring⟩
  exact ⟨L, P, hnp.isLinearSpace hA (by omega), hnp, hP_card, hL_card, hD_card⟩

/-- **Existence of Augmented Near-Pencils for every `k ≥ 3` (Haridis Section 4, pp. 8 & 11):**
Attains `(|P|, |L|, |D|) = (k, k + 1, k)` and is neither a linear space nor a near-pencil
(because the parallel line through the apex contains only `1` point of `P`). -/
theorem exists_augmented_near_pencil (k : ℕ) (hk : 3 ≤ k) :
    ∃ L P, IsArrangement L P ∧ ¬ IsLinearSpace L P ∧ ¬ IsNearPencil L P ∧
      P.card = k ∧ L.card = k + 1 ∧ (distinctSlopes L).card = k := by
  let rays : Finset Line2D := (Finset.range (k - 1)).image (fun i : ℕ => rayLine (i : ℝ))
  let L0 : Finset Line2D := insert (hline 0) rays
  let L : Finset Line2D := insert (hline 1) L0
  let basePts : Finset (ℝ × ℝ) := (Finset.range (k - 1)).image (fun i : ℕ => ((i : ℝ), (0 : ℝ)))
  let P : Finset (ℝ × ℝ) := insert ((0 : ℝ), (1 : ℝ)) basePts
  have hray_inj : Function.Injective (fun i : ℕ => rayLine (i : ℝ)) := by
    intro i j hij
    exact Nat.cast_injective ((rayLine_slope_eq_iff _ _).mp (congr_arg Line2D.slope hij))
  have hnot_h0 : hline 0 ∉ rays := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    exact rayLine_not_parallel_hline (i : ℝ) 0 (congr_arg Line2D.slope hi)
  have hnot_h1 : hline 1 ∉ L0 := by
    intro hm
    rcases Finset.mem_insert.mp hm with h01 | hr
    · have := congr_arg Line2D.c h01; norm_num [hline] at this
    · rcases Finset.mem_image.mp hr with ⟨i, _, hi⟩
      exact rayLine_not_parallel_hline (i : ℝ) 1 (congr_arg Line2D.slope hi)
  have hL_card : L.card = k + 1 := by
    rw [Finset.card_insert_of_notMem hnot_h1, Finset.card_insert_of_notMem hnot_h0,
      Finset.card_image_of_injective _ hray_inj, Finset.card_range]
    omega
  have hnot_apex : ((0 : ℝ), (1 : ℝ)) ∉ basePts := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    have := congr_arg Prod.snd hi; norm_num at this
  have hP_card : P.card = k := by
    rw [Finset.card_insert_of_notMem hnot_apex, Finset.card_image_of_injective, Finset.card_range]
    · omega
    · intro i j hij; exact Nat.cast_injective (congr_arg Prod.fst hij)
  have hD_eq : distinctSlopes L = distinctSlopes L0 := by
    ext s
    simp only [distinctSlopes, L, Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨l, rfl | hl0, rfl⟩
      · exact ⟨hline 0, Finset.mem_insert_self _ _, rfl⟩
      · exact ⟨l, hl0, rfl⟩
    · rintro ⟨l, hl0, rfl⟩
      exact ⟨l, Or.inr hl0, rfl⟩
  have hpw0 : Set.InjOn Line2D.slope (L0 : Set Line2D) := by
    intro l₁ h₁ l₂ h₂ hpar
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · rfl
    · rcases Finset.mem_image.mp h₂' with ⟨j, _, rfl⟩
      exact absurd hpar.symm (rayLine_not_parallel_hline _ _)
    · rcases Finset.mem_image.mp h₁' with ⟨i, _, rfl⟩
      exact absurd hpar (rayLine_not_parallel_hline _ _)
    · rcases Finset.mem_image.mp h₁' with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h₂' with ⟨j, _, rfl⟩
      rw [(rayLine_slope_eq_iff _ _).mp hpar]
  have hD_card : (distinctSlopes L).card = k := by
    rw [hD_eq, distinctSlopes, Finset.card_image_of_injOn hpw0,
      Finset.card_insert_of_notMem hnot_h0, Finset.card_image_of_injective _ hray_inj,
      Finset.card_range]
    omega
  have hP_eq : P = interPoints L := by
    ext p
    rw [mem_interPoints_iff]
    constructor
    · intro hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact ⟨rayLine 0, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩)),
          hline 1, Finset.mem_insert_self _ _, rayLine_not_parallel_hline _ _,
          by rw [rayLine_contains]; norm_num, by rw [hline_contains]⟩
      · rcases Finset.mem_image.mp hp' with ⟨i, hi, rfl⟩
        exact ⟨rayLine (i : ℝ), Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hi)),
          hline 0, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          rayLine_not_parallel_hline _ _,
          by rw [rayLine_contains]; ring, by rw [hline_contains]⟩
    · rintro ⟨l₁, h₁, l₂, h₂, hnp, hp₁, hp₂⟩
      have h_mem_h1 : ∀ l ∈ L0, ¬ (hline 1).Parallel l → (hline 1).contains p → l.contains p → p ∈ P := by
        intro l hl hnp' hp_h1 hp_l
        rcases Finset.mem_insert.mp hl with rfl | hl'
        · exact absurd rfl hnp'
        · rcases Finset.mem_image.mp hl' with ⟨j, _, rfl⟩
          rw [hline_contains] at hp_h1; rw [rayLine_contains] at hp_l
          have hx : p.1 = 0 := by rw [hp_h1] at hp_l; linarith
          have hp_eq : p = (0, 1) := Prod.ext hx hp_h1
          rw [hp_eq]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp h₁ with rfl | h₁'
      · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · exact absurd (Line2D.parallel_refl _) hnp
        · exact h_mem_h1 l₂ h₂' hnp hp₁ hp₂
      · rcases Finset.mem_insert.mp h₂ with rfl | h₂'
        · exact h_mem_h1 l₁ h₁' (fun h => hnp h.symm) hp₂ hp₁
        · rcases Finset.mem_insert.mp h₁' with rfl | h₁'' <;>
            rcases Finset.mem_insert.mp h₂' with rfl | h₂''
          · exact absurd (Line2D.parallel_refl _) hnp
          · rcases Finset.mem_image.mp h₂'' with ⟨j, hj, rfl⟩
            rw [hline_contains] at hp₁; rw [rayLine_contains] at hp₂
            have hx : p.1 = (j : ℝ) := by rw [hp₁] at hp₂; linarith
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, hj, Prod.ext hx.symm hp₁.symm⟩)
          · rcases Finset.mem_image.mp h₁'' with ⟨i, hi, rfl⟩
            rw [rayLine_contains] at hp₁; rw [hline_contains] at hp₂
            have hx : p.1 = (i : ℝ) := by rw [hp₂] at hp₁; linarith
            exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, hi, Prod.ext hx.symm hp₂.symm⟩)
          · rcases Finset.mem_image.mp h₁'' with ⟨i, _, rfl⟩
            rcases Finset.mem_image.mp h₂'' with ⟨j, _, rfl⟩
            have hij : (i : ℝ) ≠ (j : ℝ) := mt (rayLine_slope_eq_iff _ _).mpr hnp
            rw [rayLine_contains] at hp₁ hp₂
            have hy : p.2 = 1 := by
              have : ((i : ℝ) - (j : ℝ)) * (p.2 - 1) = 0 := by linarith
              rcases mul_eq_zero.mp this with h | h
              · exact absurd (sub_eq_zero.mp h) hij
              · linarith
            have hx : p.1 = 0 := by rw [hy] at hp₁; linarith
            have hp_eq : p = (0, 1) := Prod.ext hx hy
            rw [hp_eq]; exact Finset.mem_insert_self _ _
  have hA : IsArrangement L P := hP_eq ▸ isArrangement_interPoints L
  have hh1_pts : pointsOn P (hline 1) = {((0 : ℝ), (1 : ℝ))} := by
    ext p
    simp only [pointsOn, Finset.mem_filter, Finset.mem_singleton, hline_contains]
    constructor
    · rintro ⟨hpP, hp1⟩
      rcases Finset.mem_insert.mp hpP with rfl | hp'
      · rfl
      · rcases Finset.mem_image.mp hp' with ⟨i, _, rfl⟩
        norm_num at hp1
    · rintro rfl
      exact ⟨Finset.mem_insert_self _ _, rfl⟩
  have hnot_LS : ¬ IsLinearSpace L P := by
    intro hLS
    have hge2 := hLS.line_two_points (hline 1) (Finset.mem_insert_self _ _)
    rw [hh1_pts, Finset.card_singleton] at hge2
    omega
  have hnot_np : ¬ IsNearPencil L P := fun hnp => hnot_LS (hnp.isLinearSpace hA (by omega))
  exact ⟨L, P, hA, hnot_LS, hnot_np, hP_card, hL_card, hD_card⟩

/-- **Existence of Haridis's Isolated 5-Point Linear Space (arXiv:2011.10700v2, Section 4, p. 10):**
The unit square `[0, 2]²` with center `(1, 1)` and its 4 side lines + 2 diagonals forms a linear-space
arrangement with `(|P|, |L|, |D|) = (5, 6, 4)` that is NOT a near-pencil (confirming that the `k = 5`
exception in `haridis_linear_space_classification` is inhabited and genuinely isolated). -/
theorem exists_five_point_linear_space :
    ∃ L P, IsLinearSpace L P ∧ ¬ IsNearPencil L P ∧ IsParallelogramWithDiagonals L P := by
  let a : ℝ × ℝ := (0, 0)
  let b : ℝ × ℝ := (2, 0)
  let c : ℝ × ℝ := (0, 2)
  let d : ℝ × ℝ := (2, 2)
  let e : ℝ × ℝ := (1, 1)
  let lab : Line2D := hline 0
  let lcd : Line2D := hline 2
  let lac : Line2D := vline 0
  let lbd : Line2D := vline 2
  let lad : Line2D := Line2D.mkNormalized 1 (-1) 0 (by norm_num)
  let lbc : Line2D := Line2D.mkNormalized 1 1 2 (by norm_num)
  let P : Finset (ℝ × ℝ) := {a, b, c, d, e}
  let L : Finset Line2D := {lab, lcd, lac, lbd, lad, lbc}
  have hlad_iff : ∀ p : ℝ × ℝ, lad.contains p ↔ p.1 - p.2 = 0 := fun p => by
    rw [show lad = Line2D.mkNormalized 1 (-1) 0 (by norm_num) from rfl,
      Line2D.mkNormalized_contains]; ring_nf
  have hlbc_iff : ∀ p : ℝ × ℝ, lbc.contains p ↔ p.1 + p.2 = 2 := fun p => by
    rw [show lbc = Line2D.mkNormalized 1 1 2 (by norm_num) from rfl,
      Line2D.mkNormalized_contains]; ring_nf
  have hab_a : lab.contains a := by simp [lab, a, hline_contains]
  have hab_b : lab.contains b := by simp [lab, b, hline_contains]
  have hcd_c : lcd.contains c := by simp [lcd, c, hline_contains]
  have hcd_d : lcd.contains d := by simp [lcd, d, hline_contains]
  have hac_a : lac.contains a := by simp [lac, a, vline_contains]
  have hac_c : lac.contains c := by simp [lac, c, vline_contains]
  have hbd_b : lbd.contains b := by simp [lbd, b, vline_contains]
  have hbd_d : lbd.contains d := by simp [lbd, d, vline_contains]
  have had_a : lad.contains a := by rw [hlad_iff]; norm_num [a]
  have had_d : lad.contains d := by rw [hlad_iff]; norm_num [d]
  have had_e : lad.contains e := by rw [hlad_iff]; norm_num [e]
  have hbc_b : lbc.contains b := by rw [hlbc_iff]; norm_num [b]
  have hbc_c : lbc.contains c := by rw [hlbc_iff]; norm_num [c]
  have hbc_e : lbc.contains e := by rw [hlbc_iff]; norm_num [e]
  have hpar_ab_cd : lab.Parallel lcd := rfl
  have hpar_ac_bd : lac.Parallel lbd := rfl
  have hnp_ab_ac : ¬ lab.Parallel lac := fun h => vline_not_parallel_hline 0 0 h.symm
  have hnp_ab_ad : ¬ lab.Parallel lad := by
    intro h
    have heq := Line2D.eq_of_parallel_of_contains h hab_a had_a
    have h1 : lab.contains d := heq ▸ had_d
    simp [lab, d, hline_contains] at h1
  have hnp_ab_bc : ¬ lab.Parallel lbc := by
    intro h
    have heq := Line2D.eq_of_parallel_of_contains h hab_b hbc_b
    have h1 : lab.contains c := heq ▸ hbc_c
    simp [lab, c, hline_contains] at h1
  have hnp_ac_ad : ¬ lac.Parallel lad := by
    intro h
    have heq := Line2D.eq_of_parallel_of_contains h hac_a had_a
    have h1 : lac.contains d := heq ▸ had_d
    simp [lac, d, vline_contains] at h1
  have hnp_ac_bc : ¬ lac.Parallel lbc := by
    intro h
    have heq := Line2D.eq_of_parallel_of_contains h hac_c hbc_c
    have h1 : lac.contains b := heq ▸ hbc_b
    simp [lac, b, vline_contains] at h1
  have hnp_ad_bc : ¬ lad.Parallel lbc := by
    intro h
    have heq := Line2D.eq_of_parallel_of_contains h had_e hbc_e
    have h1 : lad.contains b := heq ▸ hbc_b
    rw [hlad_iff] at h1; norm_num [b] at h1
  -- Verify P = interPoints L
  have hP_eq : P = interPoints L := by
    ext p
    rw [mem_interPoints_iff]
    constructor
    · intro hp
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨lab, by simp [L], lac, by simp [L], hnp_ab_ac, hab_a, hac_a⟩
      · exact ⟨lab, by simp [L], lbd, by simp [L], fun h => hnp_ab_ac (h.trans hpar_ac_bd.symm), hab_b, hbd_b⟩
      · exact ⟨lcd, by simp [L], lac, by simp [L], fun h => hnp_ab_ac (hpar_ab_cd.trans h), hcd_c, hac_c⟩
      · exact ⟨lcd, by simp [L], lbd, by simp [L], fun h => hnp_ab_ac ((hpar_ab_cd.trans h).trans hpar_ac_bd.symm), hcd_d, hbd_d⟩
      · exact ⟨lad, by simp [L], lbc, by simp [L], hnp_ad_bc, had_e, hbc_e⟩
    · rintro ⟨l₁, h₁, l₂, h₂, hnp, hp₁, hp₂⟩
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      simp only [P, Finset.mem_insert, Finset.mem_singleton]
      rcases h₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases h₂ with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        try exact absurd (Line2D.parallel_refl _) hnp
      all_goals
        simp only [lab, lcd, lac, lbd, hline_contains, vline_contains, hlad_iff, hlbc_iff] at hp₁ hp₂
        first
        | (left; exact Prod.ext (by linarith) (by linarith))
        | (right; left; exact Prod.ext (by linarith) (by linarith))
        | (right; right; left; exact Prod.ext (by linarith) (by linarith))
        | (right; right; right; left; exact Prod.ext (by linarith) (by linarith))
        | (right; right; right; right; exact Prod.ext (by linarith) (by linarith))
  have hA : IsArrangement L P := hP_eq ▸ isArrangement_interPoints L
  have hP_card : P.card = 5 := by
    simp only [P, a, b, c, d, e]
    rw [Finset.card_insert_of_notMem (by norm_num),
        Finset.card_insert_of_notMem (by norm_num),
        Finset.card_insert_of_notMem (by norm_num),
        Finset.card_insert_of_notMem (by norm_num),
        Finset.card_singleton]
  have hLS : IsLinearSpace L P := by
    refine ⟨hA, ?_, ?_⟩
    · intro p hp q hq hpq
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
        rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact ⟨lab, by simp [L], hab_a, hab_b⟩
      · exact ⟨lac, by simp [L], hac_a, hac_c⟩
      · exact ⟨lad, by simp [L], had_a, had_d⟩
      · exact ⟨lad, by simp [L], had_a, had_e⟩
      · exact ⟨lab, by simp [L], hab_b, hab_a⟩
      · exact absurd rfl hpq
      · exact ⟨lbc, by simp [L], hbc_b, hbc_c⟩
      · exact ⟨lbd, by simp [L], hbd_b, hbd_d⟩
      · exact ⟨lbc, by simp [L], hbc_b, hbc_e⟩
      · exact ⟨lac, by simp [L], hac_c, hac_a⟩
      · exact ⟨lbc, by simp [L], hbc_c, hbc_b⟩
      · exact absurd rfl hpq
      · exact ⟨lcd, by simp [L], hcd_c, hcd_d⟩
      · exact ⟨lbc, by simp [L], hbc_c, hbc_e⟩
      · exact ⟨lad, by simp [L], had_d, had_a⟩
      · exact ⟨lbd, by simp [L], hbd_d, hbd_b⟩
      · exact ⟨lcd, by simp [L], hcd_d, hcd_c⟩
      · exact absurd rfl hpq
      · exact ⟨lad, by simp [L], had_d, had_e⟩
      · exact ⟨lad, by simp [L], had_e, had_a⟩
      · exact ⟨lbc, by simp [L], hbc_e, hbc_b⟩
      · exact ⟨lbc, by simp [L], hbc_e, hbc_c⟩
      · exact ⟨lad, by simp [L], had_e, had_d⟩
      · exact absurd rfl hpq
    · intro l hl
      have hpair_le : ∀ p q : ℝ × ℝ, p ≠ q → p ∈ P → q ∈ P → l.contains p → l.contains q →
          2 ≤ (pointsOn P l).card := by
        intro p q hpq hpP hqP hpl hql
        calc 2 = ({p, q} : Finset (ℝ × ℝ)).card := (Finset.card_pair hpq).symm
          _ ≤ (pointsOn P l).card := Finset.card_le_card (by
              intro x hx
              rcases Finset.mem_insert.mp hx with rfl | hx'
              · exact Finset.mem_filter.mpr ⟨hpP, hpl⟩
              · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_filter.mpr ⟨hqP, hql⟩)
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpair_le a b (by norm_num [a, b]) (by simp [P]) (by simp [P]) hab_a hab_b
      · exact hpair_le c d (by norm_num [c, d]) (by simp [P]) (by simp [P]) hcd_c hcd_d
      · exact hpair_le a c (by norm_num [a, c]) (by simp [P]) (by simp [P]) hac_a hac_c
      · exact hpair_le b d (by norm_num [b, d]) (by simp [P]) (by simp [P]) hbd_b hbd_d
      · exact hpair_le a d (by norm_num [a, d]) (by simp [P]) (by simp [P]) had_a had_d
      · exact hpair_le b c (by norm_num [b, c]) (by simp [P]) (by simp [P]) hbc_b hbc_c
  have hnot_np : ¬ IsNearPencil L P := by
    rintro ⟨l₀, hl₀_L, apex, hapex_P, hbase, _, _⟩
    have h4 : (pointsOn P l₀).card = 4 := by
      have heq : pointsOn P l₀ = P.erase apex := by
        ext p
        simp only [pointsOn, Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hp, hpl⟩ => ⟨(hbase p hp).mp hpl, hp⟩, fun ⟨hne, hp⟩ => ⟨hp, (hbase p hp).mpr hne⟩⟩
      rw [heq, Finset.card_erase_of_mem hapex_P, hP_card]
    -- Yet every line in L misses at least 2 points of P, so (pointsOn P l₀).card ≤ 3!
    have hle3 : (pointsOn P l₀).card ≤ 3 := by
      have hmiss2 : ∀ u v : ℝ × ℝ, u ≠ v → u ∈ P → v ∈ P → ¬ l₀.contains u → ¬ l₀.contains v →
          (pointsOn P l₀).card ≤ 3 := by
        intro u v huv huP hvP hnu hnv
        have hsub : pointsOn P l₀ ⊆ (P.erase u).erase v := by
          intro p hp
          have ⟨hpP, hpl⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_erase.mpr ⟨fun h => hnv (h ▸ hpl),
            Finset.mem_erase.mpr ⟨fun h => hnu (h ▸ hpl), hpP⟩⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, hvP⟩),
            Finset.card_erase_of_mem huP, hP_card] at hle
        exact hle
      simp only [L, Finset.mem_insert, Finset.mem_singleton] at hl₀_L
      rcases hl₀_L with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmiss2 c d (by norm_num [c, d]) (by simp [P]) (by simp [P])
          (by simp [lab, c, hline_contains]) (by simp [lab, d, hline_contains])
      · exact hmiss2 a b (by norm_num [a, b]) (by simp [P]) (by simp [P])
          (by simp [lcd, a, hline_contains]) (by simp [lcd, b, hline_contains])
      · exact hmiss2 b d (by norm_num [b, d]) (by simp [P]) (by simp [P])
          (by simp [lac, b, vline_contains]) (by simp [lac, d, vline_contains])
      · exact hmiss2 a c (by norm_num [a, c]) (by simp [P]) (by simp [P])
          (by simp [lbd, a, vline_contains]) (by simp [lbd, c, vline_contains])
      · exact hmiss2 b c (by norm_num [b, c]) (by simp [P]) (by simp [P])
          (by rw [hlad_iff]; norm_num [b]) (by rw [hlad_iff]; norm_num [c])
      · exact hmiss2 a d (by norm_num [a, d]) (by simp [P]) (by simp [P])
          (by rw [hlbc_iff]; norm_num [a]) (by rw [hlbc_iff]; norm_num [d])
    omega
  rcases haridis_linear_space_classification hLS (by omega) with ⟨hnp, _⟩ | hpara
  · exact absurd hnp hnot_np
  · exact ⟨L, P, hLS, hnot_np, hpara⟩

/-! ## Section 6: Master Bundled Theorem for `FORM-20619` -/

/-- Master theorem bundling all resolved bounds and structural theorems from Haridis
(*Some Open Problems Regarding the Number of Lines and Slopes in Arrangements that Determine Shapes*,
arXiv:2011.10700v2):
1. **Conjecture 1 (Problem 1 upper bound):** `|L| ≤ k + 1` for all `k ≥ 3` (in fact `k ≥ 2`).
2. **Problem 1 lower bound:** `k ≤ |L|.choose 2` for all arrangements, and attained for every `k ≥ 1`.
3. **Problem 2 (exact slope bounds):** `2 ≤ |D| ≤ k` for all `k ≥ 3` (in fact `k ≥ 2`), with both
   endpoints attained for all `k ≥ 3` (railtrack achieves `(|L|, |D|) = (k + 1, 2)`, near-pencil
   achieves `(|L|, |D|) = (k, k)`, and augmented near-pencil achieves `(|L|, |D|) = (k + 1, k)`).
4. **Section 4 linear-space classification:** every linear-space arrangement with `k ≥ 3` is either
   a near-pencil (`|L| = |D| = k`) or the isolated 5-point, 6-line, 4-slope parallelogram-with-diagonals
   configuration (`IsParallelogramWithDiagonals L P`, proved inhabited and non-near-pencil);
   and for every `k > 5`, an arrangement is a linear space **if and only if** it is a near-pencil. -/
theorem form_20619_main :
    (∀ L P, IsArrangement L P → 3 ≤ P.card → L.card ≤ P.card + 1) ∧
    (∀ L P, IsArrangement L P → P.card ≤ L.card.choose 2) ∧
    (∀ k n, 1 ≤ k → k ≤ n.choose 2 → (n - 1).choose 2 < k →
      ∃ L P, IsArrangement L P ∧ P.card = k ∧ L.card = n) ∧
    (∀ L P, IsArrangement L P → 3 ≤ P.card →
      2 ≤ (distinctSlopes L).card ∧ (distinctSlopes L).card ≤ P.card) ∧
    (∀ k, 3 ≤ k →
      (∃ L P, IsArrangement L P ∧ P.card = k ∧ L.card = k + 1 ∧ (distinctSlopes L).card = 2) ∧
      (∃ L P, IsLinearSpace L P ∧ IsNearPencil L P ∧ P.card = k ∧ L.card = k ∧ (distinctSlopes L).card = k) ∧
      (∃ L P, IsArrangement L P ∧ ¬ IsLinearSpace L P ∧ ¬ IsNearPencil L P ∧
        P.card = k ∧ L.card = k + 1 ∧ (distinctSlopes L).card = k)) ∧
    (∀ L P, IsLinearSpace L P → 3 ≤ P.card →
      (IsNearPencil L P ∧ L.card = P.card ∧ (distinctSlopes L).card = P.card) ∨
      IsParallelogramWithDiagonals L P) ∧
    (∀ L P, IsArrangement L P → 5 < P.card → (IsLinearSpace L P ↔ IsNearPencil L P)) ∧
    (∃ L P, IsLinearSpace L P ∧ ¬ IsNearPencil L P ∧ IsParallelogramWithDiagonals L P) :=
  ⟨fun _ _ hA hk => haridis_conjecture_1 hA (by omega),
   fun _ _ hA => haridis_problem_1_lower_bound hA,
   exists_arrangement_min_lines,
   fun _ _ hA hk => haridis_problem_2_slope_bounds hA (by omega),
   fun k hk => ⟨exists_railtrack k (by omega), exists_near_pencil_linear_space k hk,
     exists_augmented_near_pencil k hk⟩,
   fun _ _ hLS hk => haridis_linear_space_classification hLS hk,
   fun _ _ hA hk => haridis_linear_space_gt_five_iff hA hk,
   exists_five_point_linear_space⟩

end Form20619

