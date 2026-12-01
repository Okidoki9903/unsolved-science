import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The four integer cubes problem

The identities of Sierpiński–Schinzel and Demjanenko give integer witnesses
for the indicated arithmetic progressions. A representation may use negative
integers or zero. The Pell construction follows Cohen, Theorem 6.4.25.
-/

namespace FourCubes

def Representable (n : ℤ) : Prop :=
  ∃ a b c d : ℤ, a ^ 3 + b ^ 3 + c ^ 3 + d ^ 3 = n

private theorem representable_neg {n : ℤ} (h : Representable n) : Representable (-n) := by
  obtain ⟨a, b, c, d, h⟩ := h
  refine ⟨-a, -b, -c, -d, ?_⟩
  rw [← h]
  ring

private theorem progression_6_0 (k : ℤ) : Representable (6 * k) := by
  refine ⟨k + 1, k - 1, -k, -k, ?_⟩
  ring

private theorem progression_6_3 (k : ℤ) : Representable (6 * k + 3) := by
  refine ⟨k, -k + 4, 2 * k - 5, -2 * k + 4, ?_⟩
  ring

private theorem progression_18_1 (k : ℤ) : Representable (18 * k + 1) := by
  refine ⟨3 * k + 30, -3 * k - 26, -2 * k - 23, 2 * k + 14, ?_⟩
  ring

private theorem progression_18_7 (k : ℤ) : Representable (18 * k + 7) := by
  refine ⟨k + 2, 6 * k - 1, 8 * k - 2, -9 * k + 2, ?_⟩
  ring

private theorem progression_18_8 (k : ℤ) : Representable (18 * k + 8) := by
  refine ⟨k - 5, -k + 14, 3 * k - 30, -3 * k + 29, ?_⟩
  ring

private theorem progression_54_2 (k : ℤ) : Representable (54 * k + 2) := by
  refine ⟨29484 * k ^ 2 + 2211 * k + 43, -29484 * k ^ 2 - 2157 * k - 41,
    9828 * k ^ 2 + 485 * k + 4, -9828 * k ^ 2 - 971 * k - 22, ?_⟩
  ring

private theorem progression_54_20 (k : ℤ) : Representable (54 * k + 20) := by
  refine ⟨3 * k - 11, -3 * k + 10, k + 2, -k + 7, ?_⟩
  ring

private theorem progression_216_neg16 (k : ℤ) : Representable (216 * k - 16) := by
  refine ⟨14742 * k ^ 2 - 2157 * k + 82, -14742 * k ^ 2 + 2211 * k - 86,
    4914 * k ^ 2 - 971 * k + 44, -4914 * k ^ 2 + 485 * k - 8, ?_⟩
  ring

private theorem progression_216_92 (k : ℤ) : Representable (216 * k + 92) := by
  refine ⟨3 * k - 164, -3 * k + 160, k - 35, -k + 71, ?_⟩
  ring

/-- The exceptional progression where `83` divides `108 * k + 38`. -/
private theorem progression_83_multiple (k : ℤ) : Representable (83 * (108 * k + 46)) := by
  refine ⟨29484 * k ^ 2 + 25143 * k + 5371, -29484 * k ^ 2 - 25089 * k - 5348,
    9828 * k ^ 2 + 8129 * k + 1682, -9828 * k ^ 2 - 8615 * k - 1889, ?_⟩
  ring

private def pellPair : ℕ → ℤ × ℤ
  | 0 => (-3041, -52)
  | j + 1 =>
    let (a, b) := pellPair j
    (-112488782561 * a - 3420 * 1923517596 * b, -1923517596 * a - 112488782561 * b)

/-- The iteration multiplies by a fixed unit of norm one. -/
private theorem pellPair_norm (j : ℕ) : (pellPair j).1 ^ 2 - 3420 * (pellPair j).2 ^ 2 = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    change (-112488782561 * (pellPair j).1 - 3420 * 1923517596 * (pellPair j).2) ^ 2 -
      3420 * (-1923517596 * (pellPair j).1 - 112488782561 * (pellPair j).2) ^ 2 = 1
    convert ih using 1
    ring

private def offset (a b : ℤ) : ℤ :=
  (25 * a - 2937 * b) ^ 3 + (-19 * a + 2746 * b) ^ 3 + (-9 * a - 602 * b) ^ 3 + (27 * a - 928 * b) ^ 3

private theorem pell_progression (j : ℕ) (k : ℤ) :
    Representable (1494 * k + offset (pellPair j).1 (pellPair j).2) := by
  let a := (pellPair j).1
  let b := (pellPair j).2
  have hn : a ^ 2 - 3420 * b ^ 2 = 1 := pellPair_norm j
  refine ⟨-24 * k + 25 * a - 2937 * b, 27 * k - 19 * a + 2746 * b,
    -19 * k - 9 * a - 602 * b, 10 * k + 27 * a - 928 * b, ?_⟩
  change _ = 1494 * k + offset a b
  calc
    _ = 1494 * k * (a ^ 2 - 3420 * b ^ 2) + offset a b := by unfold offset; ring
    _ = _ := by rw [hn, mul_one]

/-- Entry `r` gives the Pell iteration covering `k ≡ r mod 83`.
    Index 35 uses the separate quadratic identity above. -/
private def pellIndex (r : Fin 83) : ℕ :=
  ([45, 29, 64, 37, 54, 76, 58, 52, 14, 10, 20, 1, 38, 15, 16, 27, 81, 47, 26,
    34, 73, 49, 7, 80, 12, 24, 44, 31, 46, 77, 21, 28, 74, 25, 22, 0, 63, 66,
    33, 69, 62, 36, 5, 72, 3, 65, 53, 39, 48, 8, 32, 75, 67, 6, 40, 68, 57, 56,
    79, 42, 61, 51, 55, 11, 17, 35, 13, 78, 23, 70, 4, 9, 41, 43, 18, 71, 19, 60,
    30, 59, 2, 0, 50] : List ℕ).getD r.val 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem pell_coverage : ∀ r : Fin 83, r.val ≠ 35 →
    offset (pellPair (pellIndex r)).1 (pellPair (pellIndex r)).2 % 1494 =
      (108 * (r.val : ℤ) + 38) % 1494 := by
  decide

private theorem progression_108_38 (k : ℤ) : Representable (108 * k + 38) := by
  by_cases hk : k % 83 = 35
  · have eq : 108 * k + 38 = 83 * (108 * (k / 83) + 46) := by omega
    rw [eq]
    exact progression_83_multiple (k / 83)
  · have hnonneg : 0 ≤ k % 83 := by omega
    let r : Fin 83 := ⟨(k % 83).toNat, by omega⟩
    have hr : (r.val : ℤ) = k % 83 := Int.toNat_of_nonneg hnonneg
    have h35 : r.val ≠ 35 := by omega
    let j := pellIndex r
    let c := offset (pellPair j).1 (pellPair j).2
    have hc : c % 1494 = (108 * (k % 83) + 38) % 1494 := by
      simpa only [hr] using pell_coverage r h35
    have hperiod : (108 * k + 38) % 1494 = (108 * (k % 83) + 38) % 1494 := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      apply Int.emod_eq_zero_of_dvd
      refine ⟨6 * (k / 83), ?_⟩
      have h := Int.emod_add_mul_ediv k 83
      omega
    have hdiv : 1494 ∣ 108 * k + 38 - c := Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hperiod.trans hc.symm))
    obtain ⟨t, ht⟩ := hdiv
    have eq : 108 * k + 38 = 1494 * t + c := by omega
    rw [eq]
    exact pell_progression j t

private theorem progression_18_2 (k : ℤ) : Representable (18 * k + 2) := by
  have h : k % 6 = 0 ∨ k % 6 = 1 ∨ k % 6 = 2 ∨ k % 6 = 3 ∨ k % 6 = 4 ∨ k % 6 = 5 := by omega
  rcases h with h | h | h | h | h | h
  · rw [show 18 * k + 2 = 54 * (k / 3) + 2 by omega]
    exact progression_54_2 _
  · rw [show 18 * k + 2 = 54 * (k / 3) + 20 by omega]
    exact progression_54_20 _
  · rw [show 18 * k + 2 = 108 * (k / 6) + 38 by omega]
    exact progression_108_38 _
  · rw [show 18 * k + 2 = 54 * (k / 3) + 2 by omega]
    exact progression_54_2 _
  · rw [show 18 * k + 2 = 54 * (k / 3) + 20 by omega]
    exact progression_54_20 _
  · by_cases hp : k % 12 = 5
    · rw [show 18 * k + 2 = 216 * (k / 12) + 92 by omega]
      exact progression_216_92 _
    · rw [show 18 * k + 2 = 216 * (k / 12 + 1) - 16 by omega]
      exact progression_216_neg16 _

/-- Demjanenko's theorem for existence of four signed integer cubes. -/
theorem representable_of_residue (n : ℤ) (h4 : n % 9 ≠ 4) (h5 : n % 9 ≠ 5) :
    Representable n := by
  have h : n % 6 = 0 ∨ n % 6 = 3 ∨ n % 18 = 1 ∨ n % 18 = 2 ∨ n % 18 = 7 ∨ n % 18 = 8 ∨
      n % 18 = 10 ∨ n % 18 = 11 ∨ n % 18 = 16 ∨ n % 18 = 17 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h
  · rw [show n = 6 * (n / 6) by omega]
    exact progression_6_0 _
  · rw [show n = 6 * (n / 6) + 3 by omega]
    exact progression_6_3 _
  · rw [show n = 18 * (n / 18) + 1 by omega]
    exact progression_18_1 _
  · rw [show n = 18 * (n / 18) + 2 by omega]
    exact progression_18_2 _
  · rw [show n = 18 * (n / 18) + 7 by omega]
    exact progression_18_7 _
  · rw [show n = 18 * (n / 18) + 8 by omega]
    exact progression_18_8 _
  · rw [show n = -(18 * (-(n / 18) - 1) + 8) by omega]
    exact representable_neg (progression_18_8 _)
  · rw [show n = -(18 * (-(n / 18) - 1) + 7) by omega]
    exact representable_neg (progression_18_7 _)
  · rw [show n = -(18 * (-(n / 18) - 1) + 2) by omega]
    exact representable_neg (progression_18_2 _)
  · rw [show n = -(18 * (-(n / 18) - 1) + 1) by omega]
    exact representable_neg (progression_18_1 _)

/-- It suffices to settle the single progression `9 * k + 4` for all integers `k`. -/
theorem four_cubes_iff_residue_four :
    (∀ n : ℤ, Representable n) ↔ (∀ k : ℤ, Representable (9 * k + 4)) := by
  constructor
  · intro h k
    exact h _
  · intro h n
    by_cases h4 : n % 9 = 4
    · rw [show n = 9 * (n / 9) + 4 by omega]
      exact h _
    · by_cases h5 : n % 9 = 5
      · rw [show n = -(9 * (-(n / 9) - 1) + 4) by omega]
        exact representable_neg (h _)
      · exact representable_of_residue n h4 h5

end FourCubes
