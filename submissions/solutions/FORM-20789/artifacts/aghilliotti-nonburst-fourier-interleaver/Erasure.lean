import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

open scoped BigOperators

namespace NonBurstDFT

noncomputable section

def width (m : ℕ) : ℕ := 2 * m + 1

def zeroSlot (m : ℕ) : Fin (width m) := ⟨0, by unfold width; omega⟩

/-- Row indices are K followed by the nonzero even residues modulo 2K. -/
def knownIndex (m : ℕ) (i : Fin (width m)) : ℕ :=
  if i.val = 0 then width m else 2 * i.val

def root (m : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / ((2 * width m : ℕ) : ℂ))

def sample (m : ℕ) (a : Fin (width m) → ℂ) (j : ℕ) : ℂ :=
  ∑ i : Fin (width m), a i * (root m ^ j) ^ i.val

def energy {k : ℕ} (a : Fin k → ℂ) : ℝ :=
  ∑ i, Complex.normSq (a i)

def knownValues (m : ℕ) (a : Fin (width m) → ℂ) (i : Fin (width m)) : ℂ :=
  sample m a (knownIndex m i)

def observed (m : ℕ) (σ : Equiv.Perm (Fin (width m)))
    (a : Fin (width m) → ℂ) : ℝ :=
  (energy (knownValues m a) + energy (knownValues m (a ∘ σ))) /
    (2 * (width m : ℝ))

lemma root_primitive (m : ℕ) : IsPrimitiveRoot (root m) (2 * width m) :=
  Complex.isPrimitiveRoot_exp _ (by unfold width; omega)

lemma knownIndex_lt (m : ℕ) (i : Fin (width m)) :
    knownIndex m i < 2 * width m := by
  have hi := i.isLt
  unfold knownIndex width at *
  split <;> omega

lemma knownIndex_injective (m : ℕ) : Function.Injective (knownIndex m) := by
  intro i j h
  apply Fin.ext
  unfold knownIndex width at h
  split at h <;> split at h <;> omega

lemma knownValues_injective (m : ℕ) : Function.Injective (knownValues m) := by
  intro a b h
  have hi : Function.Injective (fun i => root m ^ knownIndex m i) := by
    intro i j hj
    apply knownIndex_injective m
    exact (root_primitive m).pow_inj (knownIndex_lt m i) (knownIndex_lt m j) hj
  apply sub_eq_zero.mp
  apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hi
  intro i
  have hh := congrFun h i
  simpa only [knownValues, sample, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    using sub_eq_zero.mpr hh

lemma root_power_half (m : ℕ) : root m ^ width m = -1 := by
  have hp := root_primitive m
  have hsq : (root m ^ width m) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    exact hp.pow_eq_one
  have hn : root m ^ width m ≠ 1 := by
    intro h
    have hh := hp.pow_inj (show width m < 2 * width m by unfold width; omega)
      (show 0 < 2 * width m by unfold width; omega) (by simpa only [pow_zero] using h)
    unfold width at hh
    omega
  rcases sq_eq_one_iff.mp hsq with h | h
  · exact (hn h).elim
  · exact h

lemma root_unit (m : ℕ) : Complex.normSq (root m) = 1 := by
  rw [Complex.normSq_eq_norm_sq, root, Complex.norm_exp]
  have hpos : (2 * width m : ℕ) ≠ 0 := by unfold width; omega
  have hc : (((2 * width m : ℕ) : ℂ)).im = 0 := by norm_cast
  have hr : (2 * (Real.pi : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
  rw [Complex.div_re, hc, hr]
  simp

lemma sample_ones_at_even (m : ℕ) (i : Fin (width m)) (hi : i.val ≠ 0) :
    sample m (fun _ => 1) (2 * i.val) = 0 := by
  let z := root m ^ (2 * i.val)
  have hz : z ^ width m = 1 := by
    dsimp [z]
    rw [← pow_mul, show 2 * i.val * width m = (2 * width m) * i.val by ring, pow_mul,
      (root_primitive m).pow_eq_one, one_pow]
  have hne : z ≠ 1 := by
    intro he
    have hk := i.isLt
    have hh := (root_primitive m).pow_inj
      (show 2 * i.val < 2 * width m by omega)
      (show 0 < 2 * width m by unfold width; omega) (by simpa only [z, pow_zero] using he)
    omega
  simp only [sample, one_mul]
  rw [Fin.sum_univ_eq_sum_range]
  have h' := geom_sum_mul z (width m)
  rw [hz, sub_self, mul_eq_zero] at h'
  exact h'.resolve_right (sub_ne_zero.mpr hne)

lemma sample_ones_at_middle (m : ℕ) :
    sample m (fun _ => 1) (width m) = 1 := by
  simp only [sample, one_mul, root_power_half]
  rw [Fin.sum_neg_one_pow]
  have ho : ¬ Even (width m) := by rw [width]; simp
  simp [ho]

lemma known_ones_energy (m : ℕ) :
    energy (knownValues m (fun _ => 1)) = 1 := by
  classical
  rw [energy, Finset.sum_eq_single (zeroSlot m)]
  · simp [knownValues, knownIndex, zeroSlot, sample_ones_at_middle]
  · intro i _ hi
    have h : i.val ≠ 0 := fun hv => hi (Fin.ext (by simpa [zeroSlot] using hv))
    simp [knownValues, knownIndex, h, sample_ones_at_even]
  · simp

def spike {k : ℕ} (i : Fin k) (j : Fin k) : ℂ :=
  if j = i then 1 else 0

lemma sample_spike (m : ℕ) (i : Fin (width m)) (j : ℕ) :
    Complex.normSq (sample m (spike i) j) = 1 := by
  classical
  simp only [sample, spike, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, map_pow, root_unit, one_pow]

lemma spike_comp {k : ℕ} (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    spike i ∘ σ = spike (σ.symm i) := by
  funext j
  simp [spike, ← Equiv.eq_symm_apply]

lemma energy_spike {k : ℕ} (i : Fin k) : energy (spike i) = 1 := by
  classical
  simp [energy, spike, apply_ite Complex.normSq]

lemma known_spike_energy (m : ℕ) (i : Fin (width m)) :
    energy (knownValues m (spike i)) = (width m : ℝ) := by
  simp [energy, knownValues, sample_spike]

lemma observed_ones (m : ℕ) (σ : Equiv.Perm (Fin (width m))) :
    observed m σ (fun _ => 1) / energy (fun _ : Fin (width m) => 1) =
      1 / (width m : ℝ) ^ 2 := by
  have h : (width m : ℝ) ≠ 0 := by exact_mod_cast (show width m ≠ 0 from by unfold width; omega)
  unfold observed
  change (energy (knownValues m (fun _ => 1)) + energy (knownValues m (fun _ => 1))) / _ / _ = _
  rw [known_ones_energy]
  simp only [energy, Complex.normSq_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  field_simp
  ring

lemma observed_spike (m : ℕ) (σ : Equiv.Perm (Fin (width m))) (i : Fin (width m)) :
    observed m σ (spike i) / energy (spike i) = 1 := by
  have h : (width m : ℝ) ≠ 0 := by exact_mod_cast (show width m ≠ 0 from by unfold width; omega)
  unfold observed
  rw [energy_spike, spike_comp, known_spike_energy, known_spike_energy]
  field_simp
  ring

lemma even_positive_known (m e : ℕ) (h0 : 0 < e) (hl : e < width m) :
    ∃ i : Fin (width m), knownIndex m i = 2 * e := by
  refine ⟨⟨e, hl⟩, ?_⟩
  simp [knownIndex, Nat.ne_of_gt h0]

/-- Starting at any time, there is a retained sample in the next four
    cyclic positions (counting the starting position). -/
lemma no_four_consecutive_erased (m j : ℕ) (hm : 0 < m) (hj : j < 2 * width m) :
    ∃ t : ℕ, t < 4 ∧ ∃ i : Fin (width m),
      (j + t) % (2 * width m) = knownIndex m i := by
  have hk : 3 ≤ width m := by unfold width; omega
  by_cases h0 : j = 0
  · rcases even_positive_known m 1 (by omega) (by omega) with ⟨i, hi⟩
    refine ⟨2, by omega, i, ?_⟩
    rw [hi, Nat.mod_eq_of_lt (by omega)]
    omega
  by_cases hend : j + 1 = 2 * width m
  · rcases even_positive_known m 1 (by omega) (by omega) with ⟨i, hi⟩
    refine ⟨3, by omega, i, ?_⟩
    rw [hi, show j + 3 = 2 + (2 * width m) * 1 by omega, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega)]
  have he : 0 < (j+1) / 2 := by omega
  have he' : (j+1) / 2 < width m := by omega
  rcases even_positive_known m ((j+1)/2) he he' with ⟨i, hi⟩
  refine ⟨2*((j+1)/2)-j, by omega, i, ?_⟩
  rw [hi, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Arbitrary coefficient permutation, full rank in the first channel,
    no run of four erasures, and exact Rayleigh-quotient obstruction
    for any positive lower and upper frame bounds. -/
theorem nonburst_bad_condition (m : ℕ) (hm : 0 < m)
    (σ : Equiv.Perm (Fin (width m))) :
    Function.Injective (knownValues m) ∧
    (∀ j < 2 * width m, ∃ t : ℕ, t < 4 ∧ ∃ i : Fin (width m),
      (j + t) % (2 * width m) = knownIndex m i) ∧
    (∀ α β : ℝ, 0 < α →
      (∀ a : Fin (width m) → ℂ, α * energy a ≤ observed m σ a ∧
        observed m σ a ≤ β * energy a) →
      (width m : ℝ) ^ 2 ≤ β / α) := by
  refine ⟨knownValues_injective m, fun j hj => no_four_consecutive_erased m j hm hj, ?_⟩
  intro α β ha h
  have hw : 0 < (width m : ℝ) := by exact_mod_cast (show 0 < width m from by unfold width; omega)
  have hlow : α ≤ 1 / (width m : ℝ) ^ 2 := by
    rw [← observed_ones m σ]
    apply (le_div_iff₀ _).mpr (h _).1
    simpa [energy] using hw
  have hhigh : 1 ≤ β := by
    rw [← observed_spike m σ (zeroSlot m)]
    apply (div_le_iff₀ _).mpr (h _).2
    simp [energy_spike]
  apply (le_div_iff₀ ha).mpr
  have hw2 : 0 < (width m : ℝ)^2 := by positivity
  have hm := (le_div_iff₀ hw2).mp hlow
  rw [mul_comm α] at hm
  exact hm.trans hhigh

end

#print axioms NonBurstDFT.nonburst_bad_condition

end NonBurstDFT
