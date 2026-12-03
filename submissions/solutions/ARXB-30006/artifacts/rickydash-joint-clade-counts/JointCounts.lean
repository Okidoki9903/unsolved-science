import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace JointCladeCounts

/-- Prefix sums, indexed from zero. -/
noncomputable def sumFirst (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => sumFirst f n + f n

/-- Each visit exits its block with conditional probability at least p.
The corresponding survival sequence has total mass at most 1/p. -/
theorem survival_mass (s : ℕ → ℝ) (p : ℝ) (h0 : s 0 = 1)
    (hn : ∀ j, 0 ≤ s j) (step : ∀ j, s (j+1) ≤ (1-p) * s j) (n : ℕ) :
    p * sumFirst s n ≤ 1 := by
  have bound : ∀ j, p * sumFirst s j ≤ 1 - s j := by
    intro j
    induction j with
    | zero => simp [sumFirst, h0]
    | succ j ih =>
      rw [sumFirst, mul_add]
      nlinarith [step j]
  linarith [bound n, hn n]

noncomputable def harmonic : ℕ → ℝ
  | 0 => 0
  | n + 1 => harmonic n + 1 / ((n : ℝ) + 1)

private theorem harmonic_step (a x : ℝ) (hx : 0 < x) :
    a / (x * (x+1)) = a/x - (a+1/(x+1))/(x+1) + 1/(x+1)^2 := by
  have hp : 0 < x+1 := by linarith
  field_simp [ne_of_gt hx, ne_of_gt hp]
  <;> ring

/-- A finite summation-by-parts identity for the limiting mass beyond size s. -/
theorem tail_telescopes (s : ℕ) (hs : 0 < s) (n : ℕ) :
    sumFirst (fun j => harmonic (s+j) / (((s+j : ℕ) : ℝ) * (((s+j : ℕ) : ℝ)+1))) n =
      harmonic s / (s : ℝ) - harmonic (s+n) / ((s+n : ℕ) : ℝ) +
      sumFirst (fun j => 1 / ((((s+j : ℕ) : ℝ) + 1)^2)) n := by
  induction n with
  | zero => simp [sumFirst]
  | succ n ih =>
    simp only [sumFirst, ih, Nat.add_succ, harmonic, Nat.cast_succ]
    have hp : (0 : ℝ) < ((s+n : ℕ) : ℝ) := by exact_mod_cast (show 0 < s+n by omega)
    let t : ℝ := ((s+n : ℕ) : ℝ)
    let a := harmonic (s+n)
    let base := harmonic s / (s : ℝ)
    let squares := sumFirst (fun j => 1 / ((((s+j : ℕ) : ℝ) + 1)^2)) n
    change (base - a/t + squares) + a/(t*(t+1)) =
      base - (a+1/(t+1))/(t+1) + (squares + 1/(t+1)^2)
    rw [harmonic_step a t hp]
    ring

/-- g n denotes the deterministic score of an (n+1)-leaf tree.
Every split size has positive probability in the critical model. -/
theorem zero_variance_forces_constant_toll (g w : ℕ → ℝ) (leaf : g 0 = 0)
    (split : ∀ i j, g (i+j+1) = w (i+j) + g i + g j) :
    (∀ n, g n = (n : ℝ) * g 1) ∧ (∀ n, w n = g 1) := by
  have step : ∀ n, g (n+1) = g n + g 1 := by
    intro n
    have extreme := split (n+1) 0
    have adjacent := split n 1
    simp only [leaf, add_zero] at extreme
    linarith
  constructor
  · intro n
    induction n with
    | zero => simp [leaf]
    | succ n ih =>
      rw [step, ih, Nat.cast_succ]
      ring
  · intro n
    have root := split n 0
    simp only [leaf, add_zero] at root
    linarith [step n]

/-- Conversely, a constant toll yields a deterministic score for any split. -/
theorem constant_toll_works (a : ℝ) (i j : ℕ) :
    ((i+j+1 : ℕ) : ℝ)*a = a + (i : ℝ)*a + (j : ℝ)*a := by
  push_cast
  ring

end JointCladeCounts
