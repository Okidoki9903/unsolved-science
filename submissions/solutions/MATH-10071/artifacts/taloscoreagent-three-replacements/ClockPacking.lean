import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace LonelyRunnerCensus

/-- An exact integer test for the time p/q to clear the strict threshold 1/n. -/
def clear (n p q v : ℕ) : Prop :=
  q < n * min (p*v % q) (q - p*v % q)

/-- Any integer-clock clearance is a strict real clearance from every integer. -/
theorem clock_sound {n p q v : ℕ} (hn : 0 < n) (hq : 0 < q)
    (h : clear n p q v) (k : ℤ) :
    1 / (n : ℝ) < |((p : ℝ) / q) * v - k| := by
  let r := p*v % q
  let a := p*v / q
  have hr : r < q := Nat.mod_lt _ hq
  have he : p*v = r + q*a := (Nat.mod_add_div _ _).symm
  have h1 : q < n * r := lt_of_lt_of_le h (Nat.mul_le_mul_left _ (min_le_left _ _))
  have h2 : q < n * (q-r) := lt_of_lt_of_le h (Nat.mul_le_mul_left _ (min_le_right _ _))
  have fact : (p : ℝ) * v = (r : ℝ) + (q : ℝ) * a := by exact_mod_cast he
  have real1 : (q : ℝ) < (n : ℝ) * r := by exact_mod_cast h1
  have real2 : (q : ℝ) < (n : ℝ) * ((q : ℝ) - r) := by
    have t : (q : ℝ) < (n : ℝ) * (↑(q-r) : ℝ) := by exact_mod_cast h2
    rwa [Nat.cast_sub hr.le] at t
  have npos : (0 : ℝ) < n := by exact_mod_cast hn
  have qpos : (0 : ℝ) < q := by exact_mod_cast hq
  have scaled : (q : ℝ) < (n : ℝ) * |(p : ℝ)*v - (q : ℝ)*k| := by
    rcases le_or_gt k (a : ℤ) with le | gt
    · have ka : (k : ℝ) ≤ a := by exact_mod_cast le
      have m := mul_le_mul_of_nonneg_left ka qpos.le
      have dist : (r : ℝ) ≤ (p : ℝ)*v - (q : ℝ)*k := by linarith
      exact real1.trans_le (mul_le_mul_of_nonneg_left (dist.trans (le_abs_self _)) npos.le)
    · have ak : (a : ℝ) + 1 ≤ k := by exact_mod_cast (show (a : ℤ) + 1 ≤ k by omega)
      have m := mul_le_mul_of_nonneg_left ak qpos.le
      have dist : (q : ℝ) - r ≤ -((p : ℝ)*v - (q : ℝ)*k) := by linarith
      exact real2.trans_le (mul_le_mul_of_nonneg_left (dist.trans (neg_le_abs _)) npos.le)
  rw [show ((p : ℝ) / q) * v - k = ((p : ℝ)*v - (q : ℝ)*k) / q by field_simp,
    abs_div, abs_of_pos qpos, div_lt_div_iff₀ npos qpos]
  linarith

/-- Four times with pairwise-disjoint new-speed blockers defeat any three insertions. -/
theorem four_clocks {n : ℕ} (p q : Fin 4 → ℕ) (retained added : Finset ℕ)
    (hcard : added.card ≤ 3)
    (old : ∀ i v, v ∈ retained → clear n (p i) (q i) v)
    (disjoint : ∀ w ∈ added, ∀ i j, ¬ clear n (p i) (q i) w →
      ¬ clear n (p j) (q j) w → i = j) :
    ∃ i, ∀ v ∈ retained ∪ added, clear n (p i) (q i) v := by
  classical
  by_contra! h
  choose w hw bad using h
  have mem (i) : w i ∈ added :=
    (Finset.mem_union.mp (hw i)).resolve_left (fun x => bad i (old i (w i) x))
  have inj : Function.Injective w := by
    intro i j eq
    exact disjoint (w i) (mem i) i j (bad i) (eq ▸ bad j)
  have bound := Finset.card_le_card (show Finset.univ.image w ⊆ added by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact mem i)
  rw [Finset.card_image_of_injective _ inj] at bound
  simp at bound
  omega

end LonelyRunnerCensus
