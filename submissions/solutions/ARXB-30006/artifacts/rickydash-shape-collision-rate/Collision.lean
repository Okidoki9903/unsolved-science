import Std

/- Upper induction for the collision recurrence. The variable b n denotes
   S(n)/(n*r^n). Each proof is over the rationals for rational r > 0. -/
namespace ShapeCollision

def partialSum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => partialSum n f + f (n+1)

def reciprocal (n : Nat) : Rat := (n : Rat)⁻¹
def harmonic (n : Nat) : Rat := partialSum n reciprocal
def budget (b : Nat → Rat) (n : Nat) : Rat := partialSum n (fun i => b i * reciprocal i)

private theorem prefix_le (n : Nat) {f g : Nat → Rat}
    (h : ∀ i, 0 < i → i ≤ n → f i ≤ g i) : partialSum n f ≤ partialSum n g := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have h₁ := ih (fun i hpos hi => h i hpos (by omega))
    have h₂ := h (n+1) (by omega) (by omega)
    simp only [partialSum]
    grind

private theorem prefix_scale (n : Nat) (a : Rat) (f : Nat → Rat) :
    partialSum n (fun i => a * f i) = a * partialSum n f := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => simp only [partialSum, ih]; grind

private theorem successor_weight (n : Nat) : 0 < reciprocal (n+1) :=
  Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))

/-- A bounded prefix with remaining harmonic budget certifies the same cap
    forever under the normalized positive convolution upper recurrence. -/
theorem extend_cap (b : Nat → Rat) (base : Nat) (a : Rat)
    (nonnegative : ∀ i, 0 ≤ b i) (cap_nonnegative : 0 ≤ a)
    (seed : ∀ i, 0 < i → i ≤ base → b i ≤ a)
    (mass : budget b base ≤ harmonic base * harmonic base)
    (positive : 0 < harmonic base) (slope : a ≤ 2 * harmonic base)
    (step : ∀ n, base ≤ n → b (n+1) * (harmonic n * harmonic n) ≤
      partialSum n (fun i => b (n+1-i) * (b i * reciprocal i))) :
    ∀ n, base ≤ n → (∀ i, 0 < i → i ≤ n → b i ≤ a) ∧
      budget b n ≤ harmonic n * harmonic n := by
  have induction_result : ∀ d : Nat,
      (∀ i, 0 < i → i ≤ base+d → b i ≤ a) ∧
      budget b (base+d) ≤ harmonic (base+d) * harmonic (base+d) ∧
      0 < harmonic (base+d) ∧ a ≤ 2 * harmonic (base+d) := by
    intro d
    induction d with
    | zero => exact ⟨seed, mass, positive, slope⟩
    | succ d ih =>
      let n := base+d
      obtain ⟨caps, oldmass, hpos, hslope⟩ := ih
      change (∀ i, 0 < i → i ≤ n → b i ≤ a) at caps
      change budget b n ≤ harmonic n * harmonic n at oldmass
      change 0 < harmonic n at hpos
      change a ≤ 2 * harmonic n at hslope
      have hstep := step n (by dsimp [n]; omega)
      have comparison : partialSum n (fun i => b (n+1-i) * (b i * reciprocal i)) ≤
          partialSum n (fun i => a * (b i * reciprocal i)) := by
        apply prefix_le
        intro i hi hin
        have w := Rat.inv_pos.mpr (Rat.natCast_pos.mpr hi)
        apply Rat.mul_le_mul_of_nonneg_right (caps (n+1-i) (by omega) (by omega))
        exact Rat.mul_nonneg (nonnegative i) (Rat.le_of_lt w)
      rw [prefix_scale] at comparison
      have bounded := Rat.mul_le_mul_of_nonneg_left oldmass cap_nonnegative
      have newcap : b (n+1) ≤ a := by
        apply Rat.le_of_mul_le_mul_right _ (Rat.mul_pos hpos hpos)
        exact Rat.le_trans hstep (Rat.le_trans comparison bounded)
      have wpos := successor_weight n
      have wnonneg := Rat.le_of_lt wpos
      have increment := Rat.mul_le_mul_of_nonneg_right newcap wnonneg
      have linear := Rat.mul_le_mul_of_nonneg_right hslope wnonneg
      have square := Rat.mul_nonneg wnonneg wnonneg
      have next_h : harmonic (n+1) = harmonic n + reciprocal (n+1) := rfl
      have next_b : budget b (n+1) = budget b n + b (n+1) * reciprocal (n+1) := rfl
      change (∀ i, 0 < i → i ≤ n+1 → b i ≤ a) ∧ _
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi hin
        by_cases heq : i = n+1
        · simpa [heq] using newcap
        · exact caps i hi (by omega)
      · change budget b (n+1) ≤ harmonic (n+1) * harmonic (n+1)
        rw [next_h, next_b]
        grind
      · change 0 < harmonic (n+1)
        rw [next_h]; grind
      · change a ≤ 2 * harmonic (n+1)
        rw [next_h]; grind
  intro n hn
  obtain ⟨caps, bound, _⟩ := induction_result (n-base)
  have index : base+(n-base) = n := by omega
  simpa only [index] using And.intro caps bound

end ShapeCollision

namespace CollisionFiniteSize

/-- The total of a fixed amount spent at each step is bounded by the
    decrease of the potential through the last step. -/
theorem potential_spent (potential : Nat → Rat) (charge : Rat) (steps : Nat)
    (drop : ∀ k, k < steps → charge ≤ potential k - potential (k+1)) :
    (steps : Rat)*charge ≤ potential 0 - potential steps := by
  induction steps with
  | zero => simp; grind
  | succ n ih =>
    have hprefix := ih (fun k hk => drop k (by omega))
    have last := drop n (by omega)
    have cast : ((n+1 : Nat) : Rat) = (n : Rat)+1 := by simp
    rw [cast]
    grind

/-- Iterating prescribed joins with a lower bound for each block and
    a common harmonic discount gives a lower bound for their actual sum. -/
theorem joined_block_bound (weights : Nat → Rat) {block discount : Rat}
    (hb : 0 ≤ block) (hd : 0 ≤ discount) (first : block ≤ weights 0)
    (join : ∀ k, (discount*block)*weights k ≤ weights (k+1)) :
    ∀ k, block*(discount*block)^k ≤ weights k := by
  intro k
  induction k with
  | zero => simpa using first
  | succ n ih =>
    have hfactor := Rat.mul_nonneg hd hb
    have hg := Rat.mul_le_mul_of_nonneg_left ih hfactor
    have step := join n
    rw [Rat.pow_succ]
    grind

end CollisionFiniteSize
