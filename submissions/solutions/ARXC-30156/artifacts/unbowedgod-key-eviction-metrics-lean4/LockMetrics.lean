import Mathlib

/-!
# Audit of ARXC-30156: what has to be measured when file keys are evicted

Source: "Data Security on Mobile Devices", arXiv:2105.12613v1. The catalog asks for a "fixed-seed benchmark
container objectively beating the public baseline". The only proposal of the source that has a parameter to
optimize is the eviction of file keys (Section 3.5: promotion of data to Complete Protection "if unused
during device lock", and Dynamic Data Protection), said to give protection "without interrupting the user
experience". The theorems below show that the benchmark cannot be set up without further choices.

A trace is a list of idle periods of a key. A period ends either with a use while the device is locked,
after time `g`, or with an unlock, after time `L`. Evicting the key at idle time `x` (`x = ⊤`: never)
exposes it for `min x` (length of the period), and interrupts the user iff the period ends with a use and
the key has been evicted by then.
-/

namespace LockMetrics

open ENNReal NNReal

/-- An idle period of a key. -/
inductive Period
  | use (g : ℝ≥0)
  | unlock (L : ℝ≥0)

/-- Length of a period. -/
def Period.length : Period → ℝ≥0
  | .use g => g
  | .unlock L => L

/-- Time during which the key can be read from memory. -/
noncomputable def exposure (x : ℝ≥0∞) (p : Period) : ℝ≥0∞ := min x p.length

/-- Whether the user is interrupted (`1`) or not (`0`). -/
noncomputable def interruption (x : ℝ≥0∞) : Period → ℝ≥0∞
  | .use g => if x ≤ g then 1 else 0
  | .unlock _ => 0

/-- A policy chooses the eviction time from the past periods. -/
abbrev Policy := List Period → ℝ≥0∞

/-- Sum of a per-period measure along a trace. -/
noncomputable def total (m : ℝ≥0∞ → Period → ℝ≥0∞) (π : Policy) : List Period → List Period → ℝ≥0∞
  | _, [] => 0
  | h, p :: l => m (π h) p + total m π (h ++ [p]) l

/-- **Only security is measured**: the constant policy "evict at once" has exposure zero on every trace,
so nothing can beat it. -/
theorem evict_at_once_optimal (h l : List Period) : total exposure (fun _ => 0) h l = 0 := by
  induction l generalizing h with
  | nil => rfl
  | cons p l ih => simp [total, exposure, ih]

/-- **Only usability is measured**: the constant policy "never evict" interrupts nobody on every trace. -/
theorem never_evict_optimal (h l : List Period) : total interruption (fun _ => ⊤) h l = 0 := by
  induction l generalizing h with
  | nil => rfl
  | cons p l ih => cases p <;> simp [total, interruption, ih]

/-- **Both are measured, without a rate of exchange**: already for one use after a positive time, no policy
attains both optima. -/
theorem no_policy_attains_both (π : Policy) {g : ℝ≥0} (hg : 0 < g) :
    ¬ (total exposure π [] [.use g] = 0 ∧ total interruption π [] [.use g] = 0) := by
  rintro ⟨h1, h2⟩
  simp only [total, exposure, interruption, Period.length, add_zero] at h1 h2
  rcases min_choice (π []) (g : ℝ≥0∞) with h | h
  · rw [h] at h1
    rw [h1] at h2
    simp at h2
  · rw [h] at h1
    exact hg.ne' (by exact_mod_cast h1)

/-- **"Without interrupting the user experience"** cannot be guaranteed: a policy that ever evicts a key,
after whatever history, interrupts the user on some continuation. Hence a policy that interrupts nobody
never evicts anything. -/
theorem interrupts_of_evicts (π : Policy) (h : List Period) (hx : π h ≠ ⊤) :
    ∃ p, total interruption π h [p] = 1 := by
  refine ⟨.use (π h).toNNReal, ?_⟩
  simp [total, interruption, ENNReal.coe_toNNReal hx]

theorem never_evicts_of_no_interruption (π : Policy)
    (hπ : ∀ h l, total interruption π h l = 0) (h : List Period) : π h = ⊤ := by
  by_contra hx
  obtain ⟨p, hp⟩ := interrupts_of_evicts π h hx
  rw [hπ] at hp
  exact zero_ne_one hp

/-- Promotion to Complete Protection "if unused during device lock" is such a policy: whatever evidence of
unused locks it waits for, the next lock may contain a use. -/
theorem promotion_can_fail (promote : List Period → Bool) (h : List Period) (hp : promote h = true) :
    ∃ p, total interruption (fun h => if promote h then 0 else ⊤) h [p] = 1 :=
  interrupts_of_evicts _ h (by simp [hp])

/-! With a rate of exchange `R` (cost of one interruption in units of exposure time) the result still
depends on a convention that the source does not fix: whether fetching a key again after an unlock, when
the user has just authenticated anyway, counts. If it does not, no policy is competitive. -/

/-- Cost of one period when re-fetching after an unlock is free. -/
noncomputable def cost (R x : ℝ≥0∞) (p : Period) : ℝ≥0∞ := exposure x p + R * interruption x p

/-- **No competitive policy when unlocking is free**: if `R > 0`, no policy stays within a finite factor
`c` of the offline optimum on all traces, not even on traces of one period. -/
theorem not_competitive {R : ℝ≥0∞} (hR : 0 < R) (π : Policy) {c : ℝ≥0∞} (hc : c ≠ ⊤) :
    ¬ ∀ p, total (cost R) π [] [p] ≤ c * ⨅ x, cost R x p := by
  intro h
  have hzero : π [] = 0 := by
    by_contra hne
    have h1 := h (.unlock 1)
    have h2 : (⨅ x, cost R x (.unlock 1)) = 0 := by
      refine le_antisymm (iInf_le_of_le 0 ?_) zero_le
      simp [cost, exposure, interruption]
    rw [h2, mul_zero] at h1
    have h3 : min (π []) 1 = 0 := by
      have := le_antisymm h1 zero_le
      simpa [total, cost, exposure, interruption, Period.length] using this
    rcases min_choice (π []) (1 : ℝ≥0∞) with h | h
    · exact hne (h ▸ h3)
    · rw [h] at h3; exact one_ne_zero h3
  -- evicting at once costs `R`, however soon the key is needed
  have hle : ∀ g : ℝ≥0, 0 < g → R ≤ c * g := by
    intro g hg
    have h1 := h (.use g)
    have h2 : (⨅ x, cost R x (.use g)) ≤ g := by
      refine iInf_le_of_le ⊤ ?_
      simp [cost, exposure, interruption, Period.length]
    have h3 : total (cost R) π [] [.use g] = R := by
      simp [total, cost, exposure, interruption, hzero]
    rw [h3] at h1
    exact h1.trans (mul_le_mul_right h2 c)
  -- let `g` tend to zero
  lift c to ℝ≥0 using hc with c'
  have hRt : R ≠ ⊤ := ne_top_of_le_ne_top (by simp) (hle 1 one_pos)
  lift R to ℝ≥0 using hRt with R'
  have hR' : 0 < R' := by exact_mod_cast hR
  have hpos : 0 < R' / (2 * (c' + 1)) := by positivity
  have h4 := hle _ hpos
  rw [← ENNReal.coe_mul, ENNReal.coe_le_coe] at h4
  have h5 : c' * (R' / (2 * (c' + 1))) ≤ R' / 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have hc0 : (0 : ℝ) ≤ c' := c'.2
    have hR0 : (0 : ℝ) < R' := by exact_mod_cast hR'
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h6 : R' / 2 < R' := NNReal.half_lt_self hR'.ne'
  exact absurd (h4.trans h5) (not_le.2 h6)

end LockMetrics
