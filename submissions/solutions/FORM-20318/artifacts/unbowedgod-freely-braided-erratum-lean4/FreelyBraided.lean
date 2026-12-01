import Mathlib

/-!
# Freely braided permutations: the second closed form printed in Theorem 1.3 is false

Mansour (DMTCS 6 (2004) 461-470) answers a question of Green and Losonczy: the generating function
of the permutations avoiding `3421, 4231, 4312, 4321` is

  `F = (1 - 3x - 2x² + (1 + x) √(1 - 4x)) / (1 - 4x - x² + (1 - x²) √(1 - 4x))`.

Theorem 1.3 of the paper states that this equals
`(1 - 3x - x² + x³ - x² (1 + x)² C(x)) / (1 - 4x - x²)`, with `C` the Catalan generating function.

* `FreelyBraided.printed_false` : that second expression is not equal to the first one.
* `FreelyBraided.corrected` : the denominator has to be `1 - 4x - x⁴`.
* `FreelyBraided.recurrence` : hence `fₙ₊₄ = 4 fₙ₊₃ + fₙ - cₙ₊₂ - 2 cₙ₊₁ - cₙ` for `n ≥ 0`
  (with `cₙ` the Catalan numbers).
* `FreelyBraided.count_*` : kernel-checked counts of the permutations themselves for `n ≤ 6`; they
  agree with the first expression and differ from the second one already at `n = 2`.
-/

namespace FreelyBraided

open PowerSeries

/-! ### The permutations -/

/-- `l` contains one of the four patterns `4321, 4231, 4312, 3421` (as values `a b c d` read from
left to right; in all four patterns each of the first two entries exceeds each of the last two,
except that `4231` has `b < c`). -/
def bad (a b c d : ℕ) : Bool :=
  (d < c && c < b && b < a) ||   -- 4321
  (d < b && b < c && c < a) ||   -- 4231
  (c < d && d < b && b < a) ||   -- 4312
  (d < c && c < a && a < b)      -- 3421

/-- All pairs `(x, y)` with `x` before `y` in the list, in order. -/
def pairsB (f : ℕ → ℕ → Bool) : List ℕ → Bool
  | [] => false
  | x :: l => l.any (f x) || pairsB f l

/-- `l` contains a forbidden pattern. -/
def containsBad : List ℕ → Bool
  | [] => false
  | a :: l => go a l || containsBad l
where
  go (a : ℕ) : List ℕ → Bool
  | [] => false
  | b :: l => pairsB (bad a b) l || go a l

/-- Insert `x` everywhere into a list. -/
def ins (x : ℕ) : List ℕ → List (List ℕ)
  | [] => [[x]]
  | y :: l => (x :: y :: l) :: (ins x l).map (y :: ·)

/-- All permutations of `0, …, n - 1`. -/
def perms : ℕ → List (List ℕ)
  | 0 => [[]]
  | n + 1 => (perms n).flatMap (ins n)

/-- The number of freely braided permutations in `Sₙ`. -/
def count (n : ℕ) : ℕ := ((perms n).filter fun l => !containsBad l).length

lemma count_0 : count 0 = 1 := by decide +kernel
lemma count_1 : count 1 = 1 := by decide +kernel
lemma count_2 : count 2 = 2 := by decide +kernel
lemma count_3 : count 3 = 6 := by decide +kernel
lemma count_4 : count 4 = 20 := by decide +kernel
lemma count_5 : count 5 = 71 := by decide +kernel
lemma count_6 : count 6 = 260 := by decide +kernel

/-- `perms n` lists every permutation of `0, …, n - 1`, without repetition, for `n ≤ 5`. -/
lemma perms_complete : ∀ n ∈ Finset.range 6, (perms n).length = n.factorial ∧ (perms n).Nodup ∧
    ∀ l ∈ perms n, l.Nodup ∧ l.length = n ∧ ∀ x ∈ l, x < n := by decide +kernel

/-! ### The generating functions -/

/-- `√(1 - 4x) = 1 - 2 x C(x)`, for a power series `C` with `C = 1 + x C²`. -/
noncomputable def sqrtSeries (C : ℚ⟦X⟧) : ℚ⟦X⟧ := 1 - 2 * X * C

lemma sqrt_sq {C : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) : sqrtSeries C ^ 2 = 1 - 4 * X := by
  unfold sqrtSeries
  have h : X * C ^ 2 = C - 1 := by
    rw [eq_sub_iff_add_eq, add_comm]; exact hC.symm
  calc (1 - 2 * X * C) ^ 2 = 1 - 4 * X * C + 4 * X * (X * C ^ 2) := by ring
    _ = 1 - 4 * X := by rw [h]; ring

/-- `F` is the first expression of Theorem 1.3. -/
def IsFirst (C F : ℚ⟦X⟧) : Prop :=
  F * (1 - 4 * X - X ^ 2 + (1 - X ^ 2) * sqrtSeries C)
    = 1 - 3 * X - 2 * X ^ 2 + (1 + X) * sqrtSeries C

lemma two_ne : (2 : ℚ⟦X⟧) ≠ 0 := by
  intro h
  have := congrArg (constantCoeff (R := ℚ)) h
  simp [← map_ofNat (C (R := ℚ))] at this

lemma ne_zero_of_const {f : ℚ⟦X⟧} (h : constantCoeff f ≠ 0) : f ≠ 0 := by
  rintro rfl
  simp at h

/-- The first expression in closed form: the denominator is `1 - 4x - x⁴`. -/
theorem corrected {C F : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) (hF : IsFirst C F) :
    F * (1 - 4 * X - X ^ 4) = 1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * C := by
  have hs := sqrt_sq hC
  unfold IsFirst at hF
  set s := sqrtSeries C with hsdef
  have hCs : 2 * X * C = 1 - s := by rw [hsdef]; unfold sqrtSeries; ring
  -- multiply by the conjugate of the denominator
  have key : (4 * X) * (F * (1 - 4 * X - X ^ 4)) =
      (4 * X) * (1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * C) := by
    have h1 : F * ((1 - 4 * X - X ^ 2) ^ 2 - (1 - X ^ 2) ^ 2 * s ^ 2)
        = (1 - 3 * X - 2 * X ^ 2 + (1 + X) * s) * (1 - 4 * X - X ^ 2 - (1 - X ^ 2) * s) := by
      rw [← hF]; ring
    rw [hs] at h1
    have h2 : (1 - 3 * X - 2 * X ^ 2 + (1 + X) * s) * (1 - 4 * X - X ^ 2 - (1 - X ^ 2) * s)
        = (1 - 3 * X - 2 * X ^ 2) * (1 - 4 * X - X ^ 2)
          + s * ((1 + X) * (1 - 4 * X - X ^ 2) - (1 - 3 * X - 2 * X ^ 2) * (1 - X ^ 2))
          - (1 + X) * (1 - X ^ 2) * s ^ 2 := by ring
    rw [h2, hs] at h1
    have h3 : F * ((1 - 4 * X - X ^ 2) ^ 2 - (1 - X ^ 2) ^ 2 * (1 - 4 * X))
        = -((4 * X) * (F * (1 - 4 * X - X ^ 4))) := by ring
    rw [h3] at h1
    have h4 : (4 * X : ℚ⟦X⟧) * (X ^ 2 * (1 + X) ^ 2 * C) = 2 * X ^ 2 * (1 + X) ^ 2 * (2 * X * C) := by
      ring
    rw [mul_sub (4 * X), h4, hCs]
    linear_combination -h1
  have h4X : (4 * X : ℚ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff (R := ℚ) 1) h
    rw [show (4 * X : ℚ⟦X⟧) = PowerSeries.C (R := ℚ) 4 * X by simp [map_ofNat], coeff_C_mul,
      coeff_one_X] at this
    simp at this
  exact mul_left_cancel₀ h4X key

lemma coeff_zero_C {C : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) : constantCoeff C = 1 := by
  conv_lhs => rw [hC]
  simp

/-- **The second expression printed in Theorem 1.3 is false**: no power series satisfies both. -/
theorem printed_false {C F : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) (hF : IsFirst C F) :
    F * (1 - 4 * X - X ^ 2) ≠ 1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * C := by
  intro h
  rw [← corrected hC hF] at h
  have h1 : F * (X ^ 2 * (X ^ 2 - 1)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rw [h2] at hF
    unfold IsFirst at hF
    have := congrArg (constantCoeff (R := ℚ)) hF
    simp [sqrtSeries] at this
    norm_num at this
  · rcases mul_eq_zero.1 h2 with h3 | h3
    · exact pow_ne_zero 2 X_ne_zero h3
    · have := congrArg (constantCoeff (R := ℚ)) h3
      simp at this

/-- The first expression does define a power series. -/
theorem exists_first (C : ℚ⟦X⟧) : ∃ F, IsFirst C F := by
  have hu : constantCoeff (1 - 4 * X - X ^ 2 + (1 - X ^ 2) * sqrtSeries C) ≠ 0 := by
    simp [sqrtSeries]
  refine ⟨(1 - 3 * X - 2 * X ^ 2 + (1 + X) * sqrtSeries C) *
    (1 - 4 * X - X ^ 2 + (1 - X ^ 2) * sqrtSeries C)⁻¹, ?_⟩
  unfold IsFirst
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ hu, mul_one]

/-- The recurrence that follows from the corrected formula. -/
theorem recurrence {C F : ℚ⟦X⟧} (hC : C = 1 + X * C ^ 2) (hF : IsFirst C F) (n : ℕ) :
    coeff (n + 4) F = 4 * coeff (n + 3) F + coeff n F
      - coeff (n + 2) C - 2 * coeff (n + 1) C - coeff n C := by
  have h := congrArg (coeff (R := ℚ) (n + 4)) (corrected hC hF)
  have e1 : F * (1 - 4 * X - X ^ 4) = F - PowerSeries.C (R := ℚ) 4 * (F * X) - F * X ^ 4 := by
    simp only [map_ofNat]; ring
  have e2 : (1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * C : ℚ⟦X⟧)
      = 1 - PowerSeries.C (R := ℚ) 3 * X - X ^ 2 + X ^ 3 - C * X ^ 2
        - PowerSeries.C (R := ℚ) 2 * (C * X ^ 3) - C * X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [e1, e2] at h
  simp only [map_sub, map_add, coeff_C_mul] at h
  rw [show n + 4 = (n + 3) + 1 from rfl, coeff_succ_mul_X, show n + 3 + 1 = n + 4 from rfl,
    coeff_mul_X_pow, show n + 4 = (n + 2) + 2 from rfl, coeff_mul_X_pow,
    show n + 2 + 2 = (n + 1) + 3 from rfl, coeff_mul_X_pow,
    show n + 1 + 3 = n + 4 from rfl] at h
  have z1 : coeff (R := ℚ) (n + 4) (1 : ℚ⟦X⟧) = 0 := by
    rw [coeff_one]; simp
  have z2 : coeff (R := ℚ) (n + 4) (X : ℚ⟦X⟧) = 0 := by
    rw [coeff_X]; simp
  have z3 : coeff (R := ℚ) (n + 4) (X ^ 2 : ℚ⟦X⟧) = 0 := by
    rw [coeff_X_pow]; simp
  have z4 : coeff (R := ℚ) (n + 4) (X ^ 3 : ℚ⟦X⟧) = 0 := by
    rw [coeff_X_pow]; simp
  have z5 : coeff (R := ℚ) (n + 4) (C * X ^ 4) = coeff n C := coeff_mul_X_pow C 4 n
  rw [z1, z2, z3, z4, z5] at h
  linarith

/-- The Catalan generating function over `ℚ`. -/
noncomputable def cat : ℚ⟦X⟧ := PowerSeries.map (Nat.castRingHom ℚ) catalanSeries

lemma coeff_cat (n : ℕ) : coeff n cat = (catalan n : ℚ) := by
  simp [cat]

lemma cat_eq : cat = 1 + X * cat ^ 2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  rw [map_add, map_mul, map_pow, map_one, PowerSeries.map_X] at h
  change cat ^ 2 * X + 1 = cat at h
  conv_lhs => rw [← h]
  ring

/-- The first coefficients of the first expression. -/
lemma initial {F : ℚ⟦X⟧} (hF : IsFirst cat F) :
    coeff 0 F = 1 ∧ coeff 1 F = 1 ∧ coeff 2 F = 2 ∧ coeff 3 F = 6 := by
  have h := corrected cat_eq hF
  have e1 : F * (1 - 4 * X - X ^ 4) = F - PowerSeries.C (R := ℚ) 4 * (F * X) - F * X ^ 4 := by
    simp only [map_ofNat]; ring
  have e2 : (1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * cat : ℚ⟦X⟧)
      = 1 - PowerSeries.C (R := ℚ) 3 * X - X ^ 2 + X ^ 3 - cat * X ^ 2
        - PowerSeries.C (R := ℚ) 2 * (cat * X ^ 3) - cat * X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [e1, e2] at h
  have h0 := congrArg (coeff (R := ℚ) 0) h
  have h1 := congrArg (coeff (R := ℚ) 1) h
  have h2 := congrArg (coeff (R := ℚ) 2) h
  have h3 := congrArg (coeff (R := ℚ) 3) h
  have c0 : coeff 0 cat = 1 := by rw [coeff_cat, catalan_zero, Nat.cast_one]
  have c1 : coeff 1 cat = 1 := by rw [coeff_cat, catalan_one, Nat.cast_one]
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_X, coeff_X_pow,
    coeff_zero_mul_X] at h0 h1 h2 h3
  have k1 : coeff (R := ℚ) 1 (F * X) = coeff 0 F := coeff_succ_mul_X 0 F
  have k2 : coeff (R := ℚ) 2 (F * X) = coeff 1 F := coeff_succ_mul_X 1 F
  have k3 : coeff (R := ℚ) 3 (F * X) = coeff 2 F := coeff_succ_mul_X 2 F
  rw [k1] at h1
  rw [k2] at h2
  rw [k3] at h3
  norm_num [c0, c1] at h0 h1 h2 h3
  refine ⟨by simpa using h0, ?_, ?_, ?_⟩ <;> simp_all <;> linarith

/-- For `n ≤ 6` the first expression counts the freely braided permutations. -/
theorem counts_agree {F : ℚ⟦X⟧} (hF : IsFirst cat F) :
    ∀ n ∈ Finset.range 7, coeff n F = (count n : ℚ) := by
  obtain ⟨f0, f1, f2, f3⟩ := initial hF
  have f4 : coeff 4 F = 20 := by
    have := recurrence cat_eq hF 0
    simp only [coeff_cat, Nat.zero_add, catalan_zero, catalan_one, catalan_two] at this
    rw [this, f3, f0]; norm_num
  have f5 : coeff 5 F = 71 := by
    have := recurrence cat_eq hF 1
    simp only [coeff_cat, show 1 + 2 = 3 from rfl, show 1 + 1 = 2 from rfl, show 1 + 3 = 4 from rfl,
      show 1 + 4 = 5 from rfl, catalan_one, catalan_two, catalan_three] at this
    rw [this, f4, f1]; norm_num
  have f6 : coeff 6 F = 260 := by
    have c4 : catalan 4 = 14 := by rw [catalan_eq_centralBinom_div]; decide
    have := recurrence cat_eq hF 2
    simp only [coeff_cat, show 2 + 2 = 4 from rfl, show 2 + 1 = 3 from rfl, show 2 + 3 = 5 from rfl,
      show 2 + 4 = 6 from rfl, catalan_two, catalan_three, c4] at this
    rw [this, f5, f2]; norm_num
  intro n hn
  rw [Finset.mem_range] at hn
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [f0, count_0]; norm_num
  · rw [f1, count_1]; norm_num
  · rw [f2, count_2]; norm_num
  · rw [f3, count_3]; norm_num
  · rw [f4, count_4]; norm_num
  · rw [f5, count_5]; norm_num
  · rw [f6, count_6]; norm_num

/-- The second printed expression has coefficient `3` at `x²`, while `|S₂| = 2`. -/
theorem printed_coefficient {P : ℚ⟦X⟧}
    (hP : P * (1 - 4 * X - X ^ 2) = 1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * cat) :
    coeff 2 P = 3 ∧ count 2 = 2 := by
  refine ⟨?_, count_2⟩
  have e1 : P * (1 - 4 * X - X ^ 2) = P - PowerSeries.C (R := ℚ) 4 * (P * X) - P * X ^ 2 := by
    simp only [map_ofNat]; ring
  have e2 : (1 - 3 * X - X ^ 2 + X ^ 3 - X ^ 2 * (1 + X) ^ 2 * cat : ℚ⟦X⟧)
      = 1 - PowerSeries.C (R := ℚ) 3 * X - X ^ 2 + X ^ 3 - cat * X ^ 2
        - PowerSeries.C (R := ℚ) 2 * (cat * X ^ 3) - cat * X ^ 4 := by
    simp only [map_ofNat]; ring
  rw [e1, e2] at hP
  have h0 := congrArg (coeff (R := ℚ) 0) hP
  have h1 := congrArg (coeff (R := ℚ) 1) hP
  have h2 := congrArg (coeff (R := ℚ) 2) hP
  have c0 : coeff 0 cat = 1 := by rw [coeff_cat, catalan_zero, Nat.cast_one]
  have k1 : coeff (R := ℚ) 1 (P * X) = coeff 0 P := coeff_succ_mul_X 0 P
  have k2 : coeff (R := ℚ) 2 (P * X) = coeff 1 P := coeff_succ_mul_X 1 P
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_one, coeff_X, coeff_X_pow,
    coeff_zero_mul_X] at h0 h1 h2
  rw [k1] at h1
  rw [k2] at h2
  norm_num [c0] at h0 h1 h2
  simp_all
  linarith

end FreelyBraided
