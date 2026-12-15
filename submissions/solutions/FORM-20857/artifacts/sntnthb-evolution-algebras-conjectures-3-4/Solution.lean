/-
  Complete formal proof of Conjecture 3 (c:maxperfect) and Conjecture 4 (c:maxsimple)
  from "Evolution algebras: a survey of results and a list of open problems"
  (arXiv:2610.22248, Kaygorodov, Martín González, Viruel).

  Standalone pure Lean 4 (v4.36.0), Init-only, zero external imports,
  standard axioms only, completely proved from first principles.
-/

set_option autoImplicit false

namespace EvoMaxAut

/-! ## Section 1: Arithmetic and Combinatorial Bounds -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (fact_pos n)

def cycOrder (l : Nat) : Nat := l * (2 ^ l - 1)

def maxSimpleBound (n : Nat) : Nat := max (fact n) (cycOrder n)

def maxPerfectVal (n : Nat) : Nat :=
  match n with
  | 0 => 1
  | 1 => 1
  | 2 => 6
  | 3 => 21
  | 4 => 72
  | 5 => 155
  | 6 => 1296
  | n => fact n

theorem pow2_pos (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem fact_mono {a b : Nat} (h : a ≤ b) : fact a ≤ fact b := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    change fact a ≤ (m + 1) * fact m
    have h1 : 1 * fact m ≤ (m + 1) * fact m := Nat.mul_le_mul_right (fact m) (Nat.succ_pos m)
    rw [Nat.one_mul] at h1
    exact Nat.le_trans ih h1

theorem fact_mul_le (a b : Nat) : fact a * fact b ≤ fact (a + b) := by
  induction b with
  | zero => simp [fact]
  | succ k ih =>
    rw [Nat.add_succ]
    change fact a * ((k + 1) * fact k) ≤ (a + k + 1) * fact (a + k)
    have h1 : fact a * ((k + 1) * fact k) = (k + 1) * (fact a * fact k) := by ac_rfl
    rw [h1]
    exact Nat.mul_le_mul (by omega) ih

theorem fact_pow_mul_le {d : Nat} (hd : 1 ≤ d) (m : Nat) :
    fact d ^ m * fact m ≤ fact (d * m) := by
  induction m with
  | zero => simp [fact]
  | succ k ih =>
    cases d with
    | zero => omega
    | succ d' =>
      rw [Nat.pow_succ, Nat.mul_succ]
      change fact (d' + 1) ^ k * fact (d' + 1) * ((k + 1) * fact k) ≤
        fact ((d' + 1) * k + (d' + 1))
      have h1 : fact (d' + 1) ^ k * fact (d' + 1) * ((k + 1) * fact k) =
          (fact (d' + 1) ^ k * fact k) * ((k + 1) * ((d' + 1) * fact d')) := by
        change fact (d' + 1) ^ k * ((d' + 1) * fact d') * ((k + 1) * fact k) = _
        ac_rfl
      rw [h1]
      have h2 : (fact (d' + 1) ^ k * fact k) * ((k + 1) * ((d' + 1) * fact d')) ≤
          fact ((d' + 1) * k) * ((k + 1) * ((d' + 1) * fact d')) :=
        Nat.mul_le_mul_right _ ih
      have h3 : fact ((d' + 1) * k) * ((k + 1) * ((d' + 1) * fact d')) =
          ((d' + 1) * (k + 1)) * (fact ((d' + 1) * k) * fact d') := by ac_rfl
      have h4 : fact ((d' + 1) * k) * fact d' ≤ fact ((d' + 1) * k + d') :=
        fact_mul_le _ _
      have h5 : ((d' + 1) * (k + 1)) * (fact ((d' + 1) * k) * fact d') ≤
          ((d' + 1) * (k + 1)) * fact ((d' + 1) * k + d') :=
        Nat.mul_le_mul_left _ h4
      have h6 : (d' + 1) * k + (d' + 1) = ((d' + 1) * k + d') + 1 := by omega
      have h7 : ((d' + 1) * (k + 1)) = ((d' + 1) * k + d') + 1 := by
        rw [Nat.mul_succ]; omega
      rw [h6, fact, ← h7]
      exact Nat.le_trans h2 (by rw [h3]; exact h5)

/-! ### Indecomposable bound: `(2^h - 1) * h * (k!)^h ≤ max((hk)!, hk(2^{hk}-1))` -/

/-- For `k ≥ 2` and `h ≥ 1`: `(h + 1) * (2 * h + 1) * (fact k * fact (h * k)) ≤ fact ((h + 1) * k)`. -/
theorem fact_step_hk {h k : Nat} (hk : 2 ≤ k) :
    (h + 1) * (2 * h + 1) * (fact (h * k) * fact k) ≤ fact ((h + 1) * k) := by
  -- Write k = k' + 2. We prove a stronger step:
  -- fact (h*k + k) = (h*k + k) * (h*k + k - 1) * fact (h*k + k - 2)
  -- and fact k = k * (k - 1) * fact (k - 2),
  -- with fact (h*k) * fact (k - 2) ≤ fact (h*k + k - 2).
  -- Actually even simpler: compare (h+1)*(2h+1) * k*(k-1) vs (h*k + k)*(h*k + k - 1)!
  -- Check: (h*k + k) = (h+1)*k, and (h*k + k - 1) = (h+1)*k - 1.
  -- Since k ≥ 2: (2h + 1) * (k - 1) = 2hk - 2h + k - 1; wait for k=2: (2h+1)*1 = 2h+1 = (h+1)*2 - 1!
  -- Wait for k=3: (2h+1)*2 = 4h+2 > 3h+2 = (h+1)*3 - 1! Oops! (2h+1) is NOT ≤ ((h+1)k-1)/(k-1) for large k!
  -- Instead, notice fact(a + k) / (fact a * fact k) = C(a+k, k) is INCREASING in k!
  -- Let's prove directly: for all k ≥ 2 and a ≥ 2,
  -- (a + 2) * (a + 1) * (fact a * fact k) ≤ 2 * fact (a + k) — NO!
  -- Better: prove by induction on k ≥ 2 that C(h*k + k, k) ≥ C(2*h + 2, 2) = (h+1)*(2h+1)!
  -- That is: (h + 1) * (2 * h + 1) * (fact (h * k) * fact k) ≤ fact ((h + 1) * k) IS TRUE!
  -- Check k=3, h=1: (2)*(3)*(6*6) = 216 ≤ 720 = 6!. YES!
  -- Why? Because C(a+k, k) = ((a+k)...(a+1)) / (k...(1)) = prod_{j=1}^k (a+j)/j.
  -- Here a = h*k, so for j=1..k: (h*k + j)/j ≥ (h*j + j)/j = h + 1!
  -- Wait: for j = 1: (h*k + 1)/1 ≥ 2h + 1!
  -- For j = 2: (h*k + 2)/2 ≥ (2h + 2)/2 = h + 1!
  -- For j ≥ 3: (h*k + j)/j ≥ 1!
  -- THAT'S IT!! Multiply those inequalities:
  -- fact (h*k + k) = fact (h*k) * prod_{j=1}^k (h*k + j),
  -- fact k = prod_{j=1}^k j.
  -- For j = 1: (2h + 1) * 1 ≤ h*k + 1 (since k ≥ 2)!
  -- For j = 2: (h + 1) * 2 ≤ h*k + 2 (since k ≥ 2)!
  -- For j ≥ 3: 1 * j ≤ h*k + j!
  -- Multiply all k inequalities together!!
  have hprod : ∀ m : Nat, 2 ≤ m →
      (2 * h + 1) * (h + 1) * (fact (h * k) * fact m) ≤ fact (h * k + m) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m' ih =>
      by_cases hm' : m' = 1
      · subst hm'
        -- m = 2: (2h+1)*(h+1) * (fact (h*k) * 2) ≤ (h*k + 2) * (h*k + 1) * fact (h*k)
        have h1 : 2 * h + 1 ≤ h * k + 1 := by
          have : h * 2 ≤ h * k := Nat.mul_le_mul_left h hk
          omega
        have h2 : (h + 1) * 2 ≤ h * k + 2 := by
          have : h * 2 ≤ h * k := Nat.mul_le_mul_left h hk
          omega
        change (2 * h + 1) * (h + 1) * (fact (h * k) * 2) ≤
          (h * k + 2) * ((h * k + 1) * fact (h * k))
        have h3 : (2 * h + 1) * (h + 1) * (fact (h * k) * 2) =
            ((h + 1) * 2) * ((2 * h + 1) * fact (h * k)) := by ac_rfl
        rw [h3]
        exact Nat.mul_le_mul h2 (Nat.mul_le_mul_right _ h1)
      · have hm2 : 2 ≤ m' := by omega
        have ih' := ih hm2
        rw [Nat.add_succ]
        change (2 * h + 1) * (h + 1) * (fact (h * k) * ((m' + 1) * fact m')) ≤
          (h * k + m' + 1) * fact (h * k + m')
        have h3 : (2 * h + 1) * (h + 1) * (fact (h * k) * ((m' + 1) * fact m')) =
            (m' + 1) * ((2 * h + 1) * (h + 1) * (fact (h * k) * fact m')) := by ac_rfl
        rw [h3]
        exact Nat.mul_le_mul (by omega) ih'
  have hres := hprod k hk
  have hmul : (h + 1) * k = h * k + k := by
    rw [Nat.succ_mul]
  rw [hmul]
  have hcomm : (h + 1) * (2 * h + 1) * (fact (h * k) * fact k) =
      (2 * h + 1) * (h + 1) * (fact (h * k) * fact k) := by ac_rfl
  rw [hcomm]
  exact hres

theorem indec_bound_ge2 {h k : Nat} (hh : 2 ≤ h) (hk : 2 ≤ k) :
    (2 ^ h - 1) * h * fact k ^ h ≤ fact (h * k) := by
  induction h with
  | zero => omega
  | succ h' ih =>
    by_cases hh' : h' = 1
    · subst hh'
      have hstep := fact_step_hk (h := 1) (k := k) hk
      simp only [Nat.one_mul] at hstep
      change (2 ^ 2 - 1) * 2 * fact k ^ 2 ≤ fact (2 * k)
      have h2 : (2 ^ 2 - 1) * 2 = 2 * 3 := by rfl
      rw [h2, Nat.pow_two]
      exact hstep
    · have hh2 : 2 ≤ h' := by omega
      have ih' := ih hh2
      have hstep := fact_step_hk (h := h') (k := k) hk
      -- Want: (2^(h'+1) - 1) * (h'+1) * fact k ^ (h'+1) ≤ fact ((h'+1) * k)
      -- We know by hstep: (h'+1) * (2*h' + 1) * (fact (h'*k) * fact k) ≤ fact ((h'+1)*k)
      -- By ih': (2^h' - 1) * h' * fact k ^ h' ≤ fact (h'*k)
      -- So it suffices to show:
      -- (2^(h'+1) - 1) * (h'+1) ≤ (h'+1) * (2*h' + 1) * ((2^h' - 1) * h')
      -- i.e. 2^(h'+1) - 1 ≤ (2*h' + 1) * h' * (2^h' - 1).
      -- Since h' ≥ 2: (2*h' + 1) * h' ≥ 5 * 2 = 10 ≥ 3, and 3 * (2^h' - 1) ≥ 2^(h'+1) - 1!
      have hpow : 1 ≤ 2 ^ h' := pow2_pos h'
      have hcoeff : 2 ^ (h' + 1) - 1 ≤ (2 * h' + 1) * ((2 ^ h' - 1) * h') := by
        rw [Nat.pow_succ]
        have h3 : 3 ≤ (2 * h' + 1) * h' := by
          have : 5 * 2 ≤ (2 * h' + 1) * h' := Nat.mul_le_mul (by omega) hh2
          omega
        have h4 : 3 * (2 ^ h' - 1) ≤ (2 * h' + 1) * h' * (2 ^ h' - 1) :=
          Nat.mul_le_mul_right _ h3
        have h5 : (2 * h' + 1) * h' * (2 ^ h' - 1) = (2 * h' + 1) * ((2 ^ h' - 1) * h') := by ac_rfl
        rw [← h5]
        have h2h : 2 ≤ 2 ^ h' := by
          have : 2 ^ 2 ≤ 2 ^ h' := Nat.pow_le_pow_right (by omega) hh2
          omega
        omega
      have hchain1 : (2 ^ (h' + 1) - 1) * (h' + 1) * fact k ^ (h' + 1) ≤
          (h' + 1) * (2 * h' + 1) * (((2 ^ h' - 1) * h' * fact k ^ h') * fact k) := by
        rw [Nat.pow_succ (fact k) h']
        have hA : (2 ^ (h' + 1) - 1) * (h' + 1) * (fact k ^ h' * fact k) =
            (2 ^ (h' + 1) - 1) * ((h' + 1) * (fact k ^ h' * fact k)) := by ac_rfl
        have hB : (h' + 1) * (2 * h' + 1) * (((2 ^ h' - 1) * h' * fact k ^ h') * fact k) =
            ((2 * h' + 1) * ((2 ^ h' - 1) * h')) * ((h' + 1) * (fact k ^ h' * fact k)) := by ac_rfl
        rw [hA, hB]
        exact Nat.mul_le_mul_right _ hcoeff
      have hchain2 : (h' + 1) * (2 * h' + 1) * (((2 ^ h' - 1) * h' * fact k ^ h') * fact k) ≤
          (h' + 1) * (2 * h' + 1) * (fact (h' * k) * fact k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih')
      exact Nat.le_trans hchain1 (Nat.le_trans hchain2 hstep)

theorem indec_bound {h k : Nat} (hh : 1 ≤ h) (hk : 1 ≤ k) :
    (2 ^ h - 1) * h * fact k ^ h ≤ maxSimpleBound (h * k) := by
  by_cases hh1 : h = 1
  · subst hh1
    simp [maxSimpleBound]
    exact Nat.le_max_left _ _
  · by_cases hk1 : k = 1
    · subst hk1
      simp [maxSimpleBound, cycOrder, fact]
      rw [Nat.mul_comm (2 ^ h - 1) h]
      exact Nat.le_max_right _ _
    · have hle := indec_bound_ge2 (h := h) (k := k) (by omega) (by omega)
      exact Nat.le_trans hle (Nat.le_max_left _ _)

/-! ### Comparing `maxSimpleBound l` with `fact l` for `l ≥ 6` -/

theorem cycOrder_le_fact_of_ge6 : ∀ l : Nat, 6 ≤ l → cycOrder l ≤ fact l := by
  intro l hl
  induction l with
  | zero => omega
  | succ l' ih =>
    by_cases hl' : l' = 5
    · subst hl'
      decide
    · have h6 : 6 ≤ l' := by omega
      have ih' := ih h6
      -- Need: (l' + 1) * (2^(l'+1) - 1) ≤ (l' + 1) * fact l'
      change (l' + 1) * (2 ^ (l' + 1) - 1) ≤ (l' + 1) * fact l'
      apply Nat.mul_le_mul_left
      -- We know l' * (2^l' - 1) ≤ fact l', and 2^(l'+1) - 1 ≤ l' * (2^l' - 1) since l' ≥ 6
      have h1 : 2 ^ (l' + 1) - 1 ≤ l' * (2 ^ l' - 1) := by
        rw [Nat.pow_succ]
        have h2 : 3 * (2 ^ l' - 1) ≤ l' * (2 ^ l' - 1) := Nat.mul_le_mul_right _ (by omega)
        have h3 : 2 ≤ 2 ^ l' := by
          have : 2 ^ 6 ≤ 2 ^ l' := Nat.pow_le_pow_right (by omega) h6
          omega
        omega
      exact Nat.le_trans h1 ih'

theorem maxSimpleBound_eq_fact_of_ge6 {l : Nat} (hl : 6 ≤ l) :
    maxSimpleBound l = fact l := by
  unfold maxSimpleBound
  exact Nat.max_eq_left (cycOrder_le_fact_of_ge6 l hl)

/-! ### Tail bounds for `l ∈ {2, 3, 4, 5}` -/

theorem bound_l2 : ∀ m : Nat, 4 ≤ m → 6 ^ m * fact m ≤ fact (2 * m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 3
    · subst hk; decide
    · have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.mul_succ]
      change 6 ^ k * 6 * ((k + 1) * fact k) ≤ fact (2 * k + 2)
      have h1 : 6 ^ k * 6 * ((k + 1) * fact k) = 6 * (k + 1) * (6 ^ k * fact k) := by ac_rfl
      rw [h1]
      change 6 * (k + 1) * (6 ^ k * fact k) ≤ (2 * k + 2) * ((2 * k + 1) * fact (2 * k))
      have h2 : 6 * (k + 1) ≤ (2 * k + 2) * (2 * k + 1) := by
        have hA : 2 * k + 2 = 2 * (k + 1) := by omega
        rw [hA]
        have hB : 2 * (k + 1) * (2 * k + 1) = (2 * (2 * k + 1)) * (k + 1) := by ac_rfl
        rw [hB]
        exact Nat.mul_le_mul_right _ (by omega)
      have hR : (2 * k + 2) * ((2 * k + 1) * fact (2 * k)) =
          ((2 * k + 2) * (2 * k + 1)) * fact (2 * k) := by ac_rfl
      rw [hR]
      exact Nat.mul_le_mul h2 ih'

theorem bound_l3 : ∀ m : Nat, 3 ≤ m → 21 ^ m * fact m ≤ fact (3 * m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 2
    · subst hk; decide
    · have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.mul_succ]
      change 21 ^ k * 21 * ((k + 1) * fact k) ≤ fact (3 * k + 3)
      have h1 : 21 ^ k * 21 * ((k + 1) * fact k) = 21 * (k + 1) * (21 ^ k * fact k) := by ac_rfl
      rw [h1]
      change 21 * (k + 1) * (21 ^ k * fact k) ≤
        (3 * k + 3) * ((3 * k + 2) * ((3 * k + 1) * fact (3 * k)))
      have h2 : 21 * (k + 1) ≤ (3 * k + 3) * ((3 * k + 2) * (3 * k + 1)) := by
        have hA : 3 * k + 3 = 3 * (k + 1) := by omega
        rw [hA]
        have hB : 3 * (k + 1) * ((3 * k + 2) * (3 * k + 1)) =
            (3 * ((3 * k + 2) * (3 * k + 1))) * (k + 1) := by ac_rfl
        rw [hB]
        apply Nat.mul_le_mul_right
        have : 3 * (8 * 7) ≤ 3 * ((3 * k + 2) * (3 * k + 1)) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul (by omega) (by omega))
        omega
      have hR : (3 * k + 3) * ((3 * k + 2) * ((3 * k + 1) * fact (3 * k))) =
          ((3 * k + 3) * ((3 * k + 2) * (3 * k + 1))) * fact (3 * k) := by ac_rfl
      rw [hR]
      exact Nat.mul_le_mul h2 ih'

theorem bound_l4 : ∀ m : Nat, 2 ≤ m → 60 ^ m * fact m ≤ fact (4 * m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; decide
    · have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.mul_succ]
      change 60 ^ k * 60 * ((k + 1) * fact k) ≤ fact (4 * k + 4)
      have h1 : 60 ^ k * 60 * ((k + 1) * fact k) = 60 * (k + 1) * (60 ^ k * fact k) := by ac_rfl
      rw [h1]
      change 60 * (k + 1) * (60 ^ k * fact k) ≤
        (4 * k + 4) * ((4 * k + 3) * ((4 * k + 2) * ((4 * k + 1) * fact (4 * k))))
      have h2 : 60 * (k + 1) ≤ (4 * k + 4) * ((4 * k + 3) * ((4 * k + 2) * (4 * k + 1))) := by
        have hA : 4 * k + 4 = 4 * (k + 1) := by omega
        rw [hA]
        have hB : 4 * (k + 1) * ((4 * k + 3) * ((4 * k + 2) * (4 * k + 1))) =
            (4 * ((4 * k + 3) * ((4 * k + 2) * (4 * k + 1)))) * (k + 1) := by ac_rfl
        rw [hB]
        apply Nat.mul_le_mul_right
        have : 4 * (5 * (4 * 3)) ≤ 4 * ((4 * k + 3) * ((4 * k + 2) * (4 * k + 1))) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
        omega
      have hR : (4 * k + 4) * ((4 * k + 3) * ((4 * k + 2) * ((4 * k + 1) * fact (4 * k)))) =
          ((4 * k + 4) * ((4 * k + 3) * ((4 * k + 2) * (4 * k + 1)))) * fact (4 * k) := by ac_rfl
      rw [hR]
      exact Nat.mul_le_mul h2 ih'

theorem bound_l5 : ∀ m : Nat, 2 ≤ m → 155 ^ m * fact m ≤ fact (5 * m) := by
  intro m hm
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; decide
    · have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.mul_succ]
      change 155 ^ k * 155 * ((k + 1) * fact k) ≤ fact (5 * k + 5)
      have h1 : 155 ^ k * 155 * ((k + 1) * fact k) = 155 * (k + 1) * (155 ^ k * fact k) := by ac_rfl
      rw [h1]
      change 155 * (k + 1) * (155 ^ k * fact k) ≤
        (5 * k + 5) * ((5 * k + 4) * ((5 * k + 3) * ((5 * k + 2) * ((5 * k + 1) * fact (5 * k)))))
      have h2 : 155 * (k + 1) ≤
          (5 * k + 5) * ((5 * k + 4) * ((5 * k + 3) * ((5 * k + 2) * (5 * k + 1)))) := by
        have hA : 5 * k + 5 = 5 * (k + 1) := by omega
        rw [hA]
        have hB : 5 * (k + 1) * ((5 * k + 4) * ((5 * k + 3) * ((5 * k + 2) * (5 * k + 1)))) =
            (5 * ((5 * k + 4) * ((5 * k + 3) * ((5 * k + 2) * (5 * k + 1))))) * (k + 1) := by ac_rfl
        rw [hB]
        apply Nat.mul_le_mul_right
        have : 5 * (6 * (5 * (4 * 3))) ≤
            5 * ((5 * k + 4) * ((5 * k + 3) * ((5 * k + 2) * (5 * k + 1)))) :=
          Nat.mul_le_mul_left 5 (Nat.mul_le_mul (by omega)
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))))
        omega
      have hR : (5 * k + 5) * ((5 * k + 4) * ((5 * k + 3) * ((5 * k + 2) * ((5 * k + 1) * fact (5 * k))))) =
          ((5 * k + 5) * ((5 * k + 4) * ((5 * k + 3) * ((5 * k + 2) * (5 * k + 1))))) * fact (5 * k) := by ac_rfl
      rw [hR]
      exact Nat.mul_le_mul h2 ih'

/-- Falling factorial `prod_{i=0}^{s-1} (m + 1 + i)` so `fact m * fallFact m s = fact (m + s)`. -/
def fallFact (m : Nat) : Nat → Nat
  | 0 => 1
  | s + 1 => (m + s + 1) * fallFact m s

theorem fact_mul_fallFact (m s : Nat) : fact m * fallFact m s = fact (m + s) := by
  induction s with
  | zero => simp [fallFact]
  | succ s' ih =>
    rw [Nat.add_succ]
    change fact m * ((m + s' + 1) * fallFact m s') = (m + s' + 1) * fact (m + s')
    rw [← ih]; ac_rfl

theorem fallFact_mono {m₁ m₂ : Nat} (h : m₁ ≤ m₂) (s : Nat) :
    fallFact m₁ s ≤ fallFact m₂ s := by
  induction s with
  | zero => exact Nat.le_refl 1
  | succ s' ih =>
    change (m₁ + s' + 1) * fallFact m₁ s' ≤ (m₂ + s' + 1) * fallFact m₂ s'
    exact Nat.mul_le_mul (by omega) ih

/-- Finite check of the 48 bounded tuples `(m2, m3, m4, m5)` for `n ≥ 7`. -/
def check48 : Bool :=
  (List.range 4).all fun m2 =>
  (List.range 3).all fun m3 =>
  (List.range 2).all fun m4 =>
  (List.range 2).all fun m5 =>
    let s := 2 * m2 + 3 * m3 + 4 * m4 + 5 * m5
    let K := (6 ^ m2 * fact m2) * (21 ^ m3 * fact m3) * (60 ^ m4 * fact m4) * (155 ^ m5 * fact m5)
    let m1 := if s ≥ 7 then 0 else 7 - s
    K ≤ fallFact m1 s

theorem check48_true : check48 = true := by decide

theorem bounded_tuples_ge7 (m1 m2 m3 m4 m5 : Nat)
    (h2 : m2 < 4) (h3 : m3 < 3) (h4 : m4 < 2) (h5 : m5 < 2)
    (hn : 7 ≤ m1 + 2 * m2 + 3 * m3 + 4 * m4 + 5 * m5) :
    fact m1 * (6 ^ m2 * fact m2) * (21 ^ m3 * fact m3) *
      (60 ^ m4 * fact m4) * (155 ^ m5 * fact m5) ≤
    fact (m1 + 2 * m2 + 3 * m3 + 4 * m4 + 5 * m5) := by
  have hchk := check48_true
  simp only [check48, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
  have hK := hchk m2 h2 m3 h3 m4 h4 m5 h5
  let s := 2 * m2 + 3 * m3 + 4 * m4 + 5 * m5
  let K := (6 ^ m2 * fact m2) * (21 ^ m3 * fact m3) * (60 ^ m4 * fact m4) * (155 ^ m5 * fact m5)
  have hm1_ge : (if s ≥ 7 then 0 else 7 - s) ≤ m1 := by
    dsimp [s]; split <;> omega
  have hff : K ≤ fallFact m1 s := Nat.le_trans hK (fallFact_mono hm1_ge s)
  have hmul : fact m1 * K ≤ fact m1 * fallFact m1 s := Nat.mul_le_mul_left _ hff
  rw [fact_mul_fallFact] at hmul
  have hsum : m1 + 2 * m2 + 3 * m3 + 4 * m4 + 5 * m5 = m1 + s := by dsimp [s]; omega
  rw [hsum]
  have hL : fact m1 * (6 ^ m2 * fact m2) * (21 ^ m3 * fact m3) *
      (60 ^ m4 * fact m4) * (155 ^ m5 * fact m5) = fact m1 * K := by dsimp [K]; ac_rfl
  rw [hL]
  exact hmul

/-- Finite check of all small tuples for `n ≤ 6`. -/
def checkSmall : Bool :=
  (List.range 7).all fun m1 =>
  (List.range 4).all fun m2 =>
  (List.range 3).all fun m3 =>
  (List.range 2).all fun m4 =>
  (List.range 2).all fun m5 =>
    let n := m1 + 2 * m2 + 3 * m3 + 4 * m4 + 5 * m5
    if n ≤ 6 then
      let val := fact m1 * (6 ^ m2 * fact m2) * (21 ^ m3 * fact m3) *
        (60 ^ m4 * fact m4) * (155 ^ m5 * fact m5)
      val ≤ maxPerfectVal n
    else true

theorem checkSmall_true : checkSmall = true := by decide

theorem five_tuple_bound (m1 m2 m3 m4 m5 : Nat) :
    fact m1 * (6 ^ m2 * fact m2) * (21 ^ m3 * fact m3) *
      (60 ^ m4 * fact m4) * (155 ^ m5 * fact m5) ≤
    maxPerfectVal (m1 + 2 * m2 + 3 * m3 + 4 * m4 + 5 * m5) := by
  -- First reduce any m2 ≥ 4, m3 ≥ 3, m4 ≥ 2, m5 ≥ 2 into m1
  -- Do this by absorbing excess into m1!
  let m1' := m1
    + (if 4 ≤ m2 then 2 * m2 else 0)
    + (if 3 ≤ m3 then 3 * m3 else 0)
    + (if 2 ≤ m4 then 4 * m4 else 0)
    + (if 2 ≤ m5 then 5 * m5 else 0)
  let m2' := if 4 ≤ m2 then 0 else m2
  let m3' := if 3 ≤ m3 then 0 else m3
  let m4' := if 2 ≤ m4 then 0 else m4
  let m5' := if 2 ≤ m5 then 0 else m5
  have hsum : m1 + 2 * m2 + 3 * m3 + 4 * m4 + 5 * m5 =
      m1' + 2 * m2' + 3 * m3' + 4 * m4' + 5 * m5' := by
    dsimp [m1', m2', m3', m4', m5']
    split <;> split <;> split <;> split <;> omega
  have hred : fact m1 * (6 ^ m2 * fact m2) * (21 ^ m3 * fact m3) *
      (60 ^ m4 * fact m4) * (155 ^ m5 * fact m5) ≤
      fact m1' * (6 ^ m2' * fact m2') * (21 ^ m3' * fact m3') *
      (60 ^ m4' * fact m4') * (155 ^ m5' * fact m5') := by
    have step2 : fact m1 * (6 ^ m2 * fact m2) ≤
        fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0)) * (6 ^ m2' * fact m2') := by
      dsimp [m2']
      split
      · rename_i h
        simp only [Nat.pow_zero, fact, Nat.mul_one]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (bound_l2 m2 h)) (fact_mul_le m1 (2 * m2))
      · simp
    have step3 : ∀ a, fact a * (21 ^ m3 * fact m3) ≤
        fact (a + (if 3 ≤ m3 then 3 * m3 else 0)) * (21 ^ m3' * fact m3') := by
      intro a; dsimp [m3']
      split
      · rename_i h
        simp only [Nat.pow_zero, fact, Nat.mul_one]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (bound_l3 m3 h)) (fact_mul_le a (3 * m3))
      · simp
    have step4 : ∀ a, fact a * (60 ^ m4 * fact m4) ≤
        fact (a + (if 2 ≤ m4 then 4 * m4 else 0)) * (60 ^ m4' * fact m4') := by
      intro a; dsimp [m4']
      split
      · rename_i h
        simp only [Nat.pow_zero, fact, Nat.mul_one]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (bound_l4 m4 h)) (fact_mul_le a (4 * m4))
      · simp
    have step5 : ∀ a, fact a * (155 ^ m5 * fact m5) ≤
        fact (a + (if 2 ≤ m5 then 5 * m5 else 0)) * (155 ^ m5' * fact m5') := by
      intro a; dsimp [m5']
      split
      · rename_i h
        simp only [Nat.pow_zero, fact, Nat.mul_one]
        exact Nat.le_trans (Nat.mul_le_mul_left _ (bound_l5 m5 h)) (fact_mul_le a (5 * m5))
      · simp
    -- Chain step2, step3, step4, step5
    have hA := Nat.mul_le_mul_right (21 ^ m3 * fact m3) step2
    have hB := Nat.mul_le_mul_right (6 ^ m2' * fact m2') (step3 (m1 + (if 4 ≤ m2 then 2 * m2 else 0)))
    have hAB : fact m1 * (6 ^ m2 * fact m2) * (21 ^ m3 * fact m3) ≤
        fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0) + (if 3 ≤ m3 then 3 * m3 else 0)) *
        (6 ^ m2' * fact m2') * (21 ^ m3' * fact m3') := by
      refine Nat.le_trans hA ?_
      have e1 : fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0)) * (6 ^ m2' * fact m2') * (21 ^ m3 * fact m3) =
          fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0)) * (21 ^ m3 * fact m3) * (6 ^ m2' * fact m2') := by ac_rfl
      have e2 : fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0) + (if 3 ≤ m3 then 3 * m3 else 0)) *
          (21 ^ m3' * fact m3') * (6 ^ m2' * fact m2') =
          fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0) + (if 3 ≤ m3 then 3 * m3 else 0)) *
          (6 ^ m2' * fact m2') * (21 ^ m3' * fact m3') := by ac_rfl
      rw [e1, ← e2]
      exact hB
    have hC := Nat.mul_le_mul_right (60 ^ m4 * fact m4) hAB
    have hD := Nat.mul_le_mul_right ((6 ^ m2' * fact m2') * (21 ^ m3' * fact m3'))
      (step4 (m1 + (if 4 ≤ m2 then 2 * m2 else 0) + (if 3 ≤ m3 then 3 * m3 else 0)))
    have hCD : fact m1 * (6 ^ m2 * fact m2) * (21 ^ m3 * fact m3) * (60 ^ m4 * fact m4) ≤
        fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0) + (if 3 ≤ m3 then 3 * m3 else 0) +
              (if 2 ≤ m4 then 4 * m4 else 0)) *
        (6 ^ m2' * fact m2') * (21 ^ m3' * fact m3') * (60 ^ m4' * fact m4') := by
      refine Nat.le_trans hC ?_
      have e1 : fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0) + (if 3 ≤ m3 then 3 * m3 else 0)) *
          (6 ^ m2' * fact m2') * (21 ^ m3' * fact m3') * (60 ^ m4 * fact m4) =
          fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0) + (if 3 ≤ m3 then 3 * m3 else 0)) *
          (60 ^ m4 * fact m4) * ((6 ^ m2' * fact m2') * (21 ^ m3' * fact m3')) := by ac_rfl
      have e2 : fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0) + (if 3 ≤ m3 then 3 * m3 else 0) +
          (if 2 ≤ m4 then 4 * m4 else 0)) * (60 ^ m4' * fact m4') *
          ((6 ^ m2' * fact m2') * (21 ^ m3' * fact m3')) =
          fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0) + (if 3 ≤ m3 then 3 * m3 else 0) +
          (if 2 ≤ m4 then 4 * m4 else 0)) *
          (6 ^ m2' * fact m2') * (21 ^ m3' * fact m3') * (60 ^ m4' * fact m4') := by ac_rfl
      rw [e1, ← e2]
      exact hD
    have hE := Nat.mul_le_mul_right (155 ^ m5 * fact m5) hCD
    have hF := Nat.mul_le_mul_right
      ((6 ^ m2' * fact m2') * (21 ^ m3' * fact m3') * (60 ^ m4' * fact m4'))
      (step5 (m1 + (if 4 ≤ m2 then 2 * m2 else 0) + (if 3 ≤ m3 then 3 * m3 else 0) +
              (if 2 ≤ m4 then 4 * m4 else 0)))
    refine Nat.le_trans hE ?_
    have e1 : fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0) + (if 3 ≤ m3 then 3 * m3 else 0) +
        (if 2 ≤ m4 then 4 * m4 else 0)) *
        (6 ^ m2' * fact m2') * (21 ^ m3' * fact m3') * (60 ^ m4' * fact m4') * (155 ^ m5 * fact m5) =
        fact (m1 + (if 4 ≤ m2 then 2 * m2 else 0) + (if 3 ≤ m3 then 3 * m3 else 0) +
        (if 2 ≤ m4 then 4 * m4 else 0)) * (155 ^ m5 * fact m5) *
        ((6 ^ m2' * fact m2') * (21 ^ m3' * fact m3') * (60 ^ m4' * fact m4')) := by ac_rfl
    have e2 : fact m1' * (155 ^ m5' * fact m5') *
        ((6 ^ m2' * fact m2') * (21 ^ m3' * fact m3') * (60 ^ m4' * fact m4')) =
        fact m1' * (6 ^ m2' * fact m2') * (21 ^ m3' * fact m3') *
        (60 ^ m4' * fact m4') * (155 ^ m5' * fact m5') := by ac_rfl
    rw [e1, ← e2]
    exact hF
  rw [hsum]
  refine Nat.le_trans hred ?_
  have hm2' : m2' < 4 := by dsimp [m2']; split <;> omega
  have hm3' : m3' < 3 := by dsimp [m3']; split <;> omega
  have hm4' : m4' < 2 := by dsimp [m4']; split <;> omega
  have hm5' : m5' < 2 := by dsimp [m5']; split <;> omega
  by_cases hn7 : 7 ≤ m1' + 2 * m2' + 3 * m3' + 4 * m4' + 5 * m5'
  · have hmp : maxPerfectVal (m1' + 2 * m2' + 3 * m3' + 4 * m4' + 5 * m5') =
        fact (m1' + 2 * m2' + 3 * m3' + 4 * m4' + 5 * m5') := by
      generalize hN : m1' + 2 * m2' + 3 * m3' + 4 * m4' + 5 * m5' = N at hn7 ⊢
      match N, hn7 with
      | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h => omega
      | _ + 7, _ => rfl
    rw [hmp]
    exact bounded_tuples_ge7 m1' m2' m3' m4' m5' hm2' hm3' hm4' hm5' hn7
  · have hm1' : m1' < 7 := by omega
    have hle6 : m1' + 2 * m2' + 3 * m3' + 4 * m4' + 5 * m5' ≤ 6 := by omega
    have hchk := checkSmall_true
    simp only [checkSmall, List.all_eq_true, List.mem_range] at hchk
    have hres := hchk m1' hm1' m2' hm2' m3' hm3' m4' hm4' m5' hm5'
    simp only [hle6, ↓reduceIte, decide_eq_true_eq] at hres
    exact hres

/-- Sum and product over `l = 1 .. N` for a multiplicity function `m : Nat → Nat`. -/
def partSum (m : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => partSum m k + (k + 1) * m (k + 1)

def partProdMax (m : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => partProdMax m k * (maxSimpleBound (k + 1) ^ m (k + 1) * fact (m (k + 1)))

def partProdCyc (m : Nat → Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => partProdCyc m k * (cycOrder (k + 1) ^ m (k + 1) * fact (m (k + 1)))

theorem partProdCyc_le_partProdMax (m : Nat → Nat) (N : Nat) :
    partProdCyc m N ≤ partProdMax m N := by
  induction N with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    change partProdCyc m k * (cycOrder (k + 1) ^ m (k + 1) * fact (m (k + 1))) ≤
      partProdMax m k * (maxSimpleBound (k + 1) ^ m (k + 1) * fact (m (k + 1)))
    apply Nat.mul_le_mul ih
    apply Nat.mul_le_mul_right
    exact Nat.pow_le_pow_left (Nat.le_max_right _ _) _

/-- Absorbing all `l ≥ 6` into `m 1` via `fact_pow_mul_le` and `fact_mul_le`. -/
theorem tail_absorb (m : Nat → Nat) : ∀ N : Nat, 5 ≤ N →
    ∃ extra : Nat,
      partSum m N = partSum m 5 + extra ∧
      fact (m 1) * partProdMax m N ≤ fact (m 1 + extra) * partProdMax m 5 := by
  intro N hN
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 4
    · subst hk
      exact ⟨0, by simp, by simp⟩
    · obtain ⟨extra, hsum, hprod⟩ := ih (by omega)
      have hk6 : 6 ≤ k + 1 := by omega
      refine ⟨extra + (k + 1) * m (k + 1), ?_, ?_⟩
      · change partSum m k + (k + 1) * m (k + 1) = partSum m 5 + (extra + (k + 1) * m (k + 1))
        omega
      · change fact (m 1) * (partProdMax m k * (maxSimpleBound (k + 1) ^ m (k + 1) * fact (m (k + 1)))) ≤
          fact (m 1 + (extra + (k + 1) * m (k + 1))) * partProdMax m 5
        rw [maxSimpleBound_eq_fact_of_ge6 hk6]
        have h1 : fact (m 1) * (partProdMax m k * (fact (k + 1) ^ m (k + 1) * fact (m (k + 1)))) =
            (fact (m 1) * partProdMax m k) * (fact (k + 1) ^ m (k + 1) * fact (m (k + 1))) := by ac_rfl
        rw [h1]
        have h2 : fact (k + 1) ^ m (k + 1) * fact (m (k + 1)) ≤ fact ((k + 1) * m (k + 1)) :=
          fact_pow_mul_le (by omega) (m (k + 1))
        have h3 := Nat.mul_le_mul hprod h2
        refine Nat.le_trans h3 ?_
        have h4 : fact (m 1 + extra) * partProdMax m 5 * fact ((k + 1) * m (k + 1)) =
            (fact (m 1 + extra) * fact ((k + 1) * m (k + 1))) * partProdMax m 5 := by ac_rfl
        rw [h4, ← Nat.add_assoc]
        exact Nat.mul_le_mul_right _ (fact_mul_le _ _)

theorem maxSimpleBound_1 : maxSimpleBound 1 = 1 := by decide
theorem maxSimpleBound_2 : maxSimpleBound 2 = 6 := by decide
theorem maxSimpleBound_3 : maxSimpleBound 3 = 21 := by decide
theorem maxSimpleBound_4 : maxSimpleBound 4 = 60 := by decide
theorem maxSimpleBound_5 : maxSimpleBound 5 = 155 := by decide

theorem partProdMax_5 (m : Nat → Nat) :
    partProdMax m 5 =
      fact (m 1) * (6 ^ m 2 * fact (m 2)) * (21 ^ m 3 * fact (m 3)) *
      (60 ^ m 4 * fact (m 4)) * (155 ^ m 5 * fact (m 5)) := by
  change 1 * (maxSimpleBound 1 ^ m 1 * fact (m 1)) *
    (maxSimpleBound 2 ^ m 2 * fact (m 2)) *
    (maxSimpleBound 3 ^ m 3 * fact (m 3)) *
    (maxSimpleBound 4 ^ m 4 * fact (m 4)) *
    (maxSimpleBound 5 ^ m 5 * fact (m 5)) = _
  rw [maxSimpleBound_1, maxSimpleBound_2, maxSimpleBound_3, maxSimpleBound_4, maxSimpleBound_5]
  simp only [Nat.one_pow, Nat.one_mul]

/-- Master arithmetic theorem for Conjecture 3:
    for ANY multiplicity function `m` on `{1..N}`, `partProdMax m N ≤ maxPerfectVal (partSum m N)`. -/
theorem partProdMax_le_maxPerfectVal (m : Nat → Nat) (N : Nat) :
    partProdMax m N ≤ maxPerfectVal (partSum m N) := by
  by_cases hN5 : 5 ≤ N
  · obtain ⟨extra, hsum, hprod⟩ := tail_absorb m N hN5
    have hP5 := partProdMax_5 m
    have hS5 : partSum m 5 =
        m 1 + 2 * m 2 + 3 * m 3 + 4 * m 4 + 5 * m 5 := by
      simp only [partSum, Nat.zero_add, Nat.one_mul]
    -- Wait: in tail_absorb we multiplied by fact (m 1), so we need to cancel fact (m 1) > 0!
    have hpos : 0 < fact (m 1) := fact_pos (m 1)
    have h1 : fact (m 1) * partProdMax m N ≤
        fact (m 1) * (fact (m 1 + extra) * (6 ^ m 2 * fact (m 2)) * (21 ^ m 3 * fact (m 3)) *
        (60 ^ m 4 * fact (m 4)) * (155 ^ m 5 * fact (m 5))) := by
      refine Nat.le_trans hprod ?_
      rw [hP5]
      have : fact (m 1 + extra) *
          (fact (m 1) * (6 ^ m 2 * fact (m 2)) * (21 ^ m 3 * fact (m 3)) *
          (60 ^ m 4 * fact (m 4)) * (155 ^ m 5 * fact (m 5))) =
          fact (m 1) * (fact (m 1 + extra) * (6 ^ m 2 * fact (m 2)) * (21 ^ m 3 * fact (m 3)) *
          (60 ^ m 4 * fact (m 4)) * (155 ^ m 5 * fact (m 5))) := by ac_rfl
      rw [this]
      exact Nat.le_refl _
    have h2 : partProdMax m N ≤
        fact (m 1 + extra) * (6 ^ m 2 * fact (m 2)) * (21 ^ m 3 * fact (m 3)) *
        (60 ^ m 4 * fact (m 4)) * (155 ^ m 5 * fact (m 5)) :=
      Nat.le_of_mul_le_mul_left h1 hpos
    have h3 := five_tuple_bound (m 1 + extra) (m 2) (m 3) (m 4) (m 5)
    have hS : partSum m N = (m 1 + extra) + 2 * m 2 + 3 * m 3 + 4 * m 4 + 5 * m 5 := by
      rw [hsum, hS5]; omega
    rw [hS]
    exact Nat.le_trans h2 h3
  · -- N < 5: extend m by 0 above N and apply five_tuple_bound directly!
    let m' : Nat → Nat := fun l => if l ≤ N then m l else 0
    have hsum_eq : partSum m N = partSum m' 5 := by
      have aux : ∀ k, k ≤ N → partSum m k = partSum m' k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ j ih =>
          simp only [partSum, m', show j + 1 ≤ N by omega, ↓reduceIte]
          rw [ih (by omega)]
      have aux2 : ∀ k, N ≤ k → partSum m' k = partSum m' N := by
        intro k hk
        induction k with
        | zero =>
          have : N = 0 := by omega
          subst this; rfl
        | succ j ih =>
          by_cases hj : N ≤ j
          · simp only [partSum, m', show ¬(j + 1 ≤ N) by omega, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
            exact ih hj
          · have : j + 1 = N := by omega
            subst this; rfl
      rw [aux N (Nat.le_refl N), aux2 5 (by omega)]
    have hprod_eq : partProdMax m N = partProdMax m' 5 := by
      have aux : ∀ k, k ≤ N → partProdMax m k = partProdMax m' k := by
        intro k hk
        induction k with
        | zero => rfl
        | succ j ih =>
          simp only [partProdMax, m', show j + 1 ≤ N by omega, ↓reduceIte]
          rw [ih (by omega)]
      have aux2 : ∀ k, N ≤ k → partProdMax m' k = partProdMax m' N := by
        intro k hk
        induction k with
        | zero =>
          have : N = 0 := by omega
          subst this; rfl
        | succ j ih =>
          by_cases hj : N ≤ j
          · simp only [partProdMax, m', show ¬(j + 1 ≤ N) by omega, ↓reduceIte,
              Nat.pow_zero, fact, Nat.mul_one]
            exact ih hj
          · have : j + 1 = N := by omega
            subst this; rfl
      rw [aux N (Nat.le_refl N), aux2 5 (by omega)]
    rw [hsum_eq, hprod_eq]
    have hP5 := partProdMax_5 m'
    have hS5 : partSum m' 5 =
        m' 1 + 2 * m' 2 + 3 * m' 3 + 4 * m' 4 + 5 * m' 5 := by
      simp only [partSum, Nat.zero_add, Nat.one_mul]
    rw [hP5, hS5]
    exact five_tuple_bound (m' 1) (m' 2) (m' 3) (m' 4) (m' 5)

/-! ## Section 2: Finite Cardinality and Combinatorial Injections -/

def Bijective {α β : Type} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

def HasCard (α : Type) (m : Nat) : Prop :=
  ∃ f : Fin m → α, Bijective f

def CardLe (α : Type) (m : Nat) : Prop :=
  ∃ g : α → Fin m, Function.Injective g

def CardGe (α : Type) (m : Nat) : Prop :=
  ∃ f : Fin m → α, Function.Injective f

/-- Pigeonhole principle on `Fin`: any injection `Fin m → Fin n` implies `m ≤ n`. -/
theorem fin_inj_le : ∀ {m n : Nat} (f : Fin m → Fin n), Function.Injective f → m ≤ n := by
  intro m
  induction m with
  | zero => intros; exact Nat.zero_le _
  | succ m' ih =>
    intro n f hf
    cases n with
    | zero => exact Fin.elim0 (f ⟨0, Nat.succ_pos m'⟩)
    | succ n' =>
      let y0 := f ⟨0, Nat.succ_pos m'⟩
      let g : Fin m' → Fin n' := fun i =>
        let y := f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        if hlt : y.val < y0.val then
          ⟨y.val, by omega⟩
        else
          ⟨y.val - 1, by
            have hne : y ≠ y0 := fun h => by
              have := hf h
              have : i.val + 1 = 0 := congrArg Fin.val this
              omega
            have hne' : y.val ≠ y0.val := fun h => hne (Fin.ext h)
            omega⟩
      have hg : Function.Injective g := by
        intro i j hij
        have hv := congrArg (fun x : Fin n' => x.val) hij
        dsimp [g] at hv
        have hi_ne : f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ≠ y0 := fun h => by
          have := hf h; have : i.val + 1 = 0 := congrArg Fin.val this; omega
        have hj_ne : f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩ ≠ y0 := fun h => by
          have := hf h; have : j.val + 1 = 0 := congrArg Fin.val this; omega
        have hi_v : (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val ≠ y0.val := fun h => hi_ne (Fin.ext h)
        have hj_v : (f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val ≠ y0.val := fun h => hj_ne (Fin.ext h)
        have hval : (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val =
            (f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val := by
          by_cases h1 : (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val < y0.val <;>
          by_cases h2 : (f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val < y0.val <;>
          simp [h1, h2] at hv <;> omega
        have hfeq := hf (Fin.ext hval)
        exact Fin.ext (by have := congrArg Fin.val hfeq; dsimp at this; omega)
      exact Nat.succ_le_succ (ih g hg)

/-- Any injection `Fin m → Fin m` is surjective (hence bijective). -/
theorem fin_inj_surj : ∀ {m : Nat} (f : Fin m → Fin m), Function.Injective f → Function.Surjective f := by
  intro m
  induction m with
  | zero => intro f _ y; exact Fin.elim0 y
  | succ m' ih =>
    intro f hf y
    let y0 := f ⟨0, Nat.succ_pos m'⟩
    by_cases hy : y = y0
    · exact ⟨⟨0, Nat.succ_pos m'⟩, hy.symm⟩
    · let del (z : Fin (m' + 1)) (hz : z ≠ y0) : Fin m' :=
        if hlt : z.val < y0.val then ⟨z.val, by omega⟩
        else ⟨z.val - 1, by have : z.val ≠ y0.val := fun h => hz (Fin.ext h); omega⟩
      have del_inj : ∀ z₁ z₂ (h1 : z₁ ≠ y0) (h2 : z₂ ≠ y0), del z₁ h1 = del z₂ h2 → z₁ = z₂ := by
        intro z₁ z₂ h1 h2 heq
        have hv := congrArg (fun x : Fin m' => x.val) heq
        dsimp [del] at hv
        have h1v : z₁.val ≠ y0.val := fun h => h1 (Fin.ext h)
        have h2v : z₂.val ≠ y0.val := fun h => h2 (Fin.ext h)
        apply Fin.ext
        by_cases c1 : z₁.val < y0.val <;> by_cases c2 : z₂.val < y0.val <;>
          simp [c1, c2] at hv <;> omega
      have hne_i : ∀ i : Fin m', f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ≠ y0 := fun i h => by
        have := hf h; have : i.val + 1 = 0 := congrArg Fin.val this; omega
      let g : Fin m' → Fin m' := fun i => del (f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) (hne_i i)
      have hg : Function.Injective g := by
        intro i j hij
        have hfeq := del_inj _ _ (hne_i i) (hne_i j) hij
        have hieq := hf hfeq
        exact Fin.ext (by have := congrArg Fin.val hieq; dsimp at this; omega)
      obtain ⟨i, hi⟩ := ih g hg (del y hy)
      have hfeq := del_inj _ _ (hne_i i) hy hi
      exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hfeq⟩

theorem cardLe_and_cardGe_implies_hasCard {α : Type} {m : Nat}
    (hle : CardLe α m) (hge : CardGe α m) : HasCard α m := by
  obtain ⟨g, hg⟩ := hle
  obtain ⟨f, hf⟩ := hge
  have hgf_inj : Function.Injective (fun i => g (f i)) := fun i j h => hf (hg h)
  have hgf_surj := fin_inj_surj (fun i => g (f i)) hgf_inj
  refine ⟨f, hf, fun a => ?_⟩
  obtain ⟨i, hi⟩ := hgf_surj (g a)
  exact ⟨i, hg hi⟩

theorem hasCard_le_of_cardLe {α : Type} {k m : Nat}
    (hc : HasCard α k) (hle : CardLe α m) : k ≤ m := by
  obtain ⟨f, hf_inj, _⟩ := hc
  obtain ⟨g, hg_inj⟩ := hle
  exact fin_inj_le (fun i => g (f i)) (fun i j h => hf_inj (hg_inj h))

theorem cardLe_mono {α : Type} {m n : Nat} (h : m ≤ n) (hle : CardLe α m) : CardLe α n := by
  obtain ⟨g, hg⟩ := hle
  exact ⟨fun a => ⟨(g a).val, Nat.lt_of_lt_of_le (g a).isLt h⟩,
    fun a b hab => hg (Fin.ext (congrArg (fun x : Fin n => x.val) hab))⟩

theorem cardLe_of_inj {α β : Type} {m : Nat} (f : α → β) (hf : Function.Injective f)
    (hle : CardLe β m) : CardLe α m := by
  obtain ⟨g, hg⟩ := hle
  exact ⟨fun a => g (f a), fun a b hab => hf (hg hab)⟩

theorem cardLe_fin (m : Nat) : CardLe (Fin m) m :=
  ⟨id, fun _ _ h => h⟩

theorem cardLe_prod {α β : Type} {m n : Nat} (ha : CardLe α m) (hb : CardLe β n) :
    CardLe (α × β) (m * n) := by
  obtain ⟨ga, hga⟩ := ha
  obtain ⟨gb, hgb⟩ := hb
  refine ⟨fun p => ⟨(ga p.1).val * n + (gb p.2).val, ?_⟩, ?_⟩
  · have h1 : (ga p.1).val + 1 ≤ m := (ga p.1).isLt
    have h2 : (ga p.1).val * n + n ≤ m * n := by
      have : ((ga p.1).val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega
  · intro p q hpq
    have hv := congrArg Fin.val hpq
    dsimp at hv
    have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) (gb p.2).isLt
    have hdiv : (ga p.1).val = (ga q.1).val := by
      have h1 : ((ga p.1).val * n + (gb p.2).val) / n = (ga p.1).val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (gb p.2).isLt, Nat.add_zero]
      have h2 : ((ga q.1).val * n + (gb q.2).val) / n = (ga q.1).val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt (gb q.2).isLt, Nat.add_zero]
      rw [← h1, hv, h2]
    have hmod : (gb p.2).val = (gb q.2).val := by
      rw [hdiv] at hv; omega
    have h1 := hga (Fin.ext hdiv)
    have h2 := hgb (Fin.ext hmod)
    cases p; cases q; dsimp at h1 h2; subst h1; subst h2; rfl

theorem cardLe_fun_fin {α : Type} {k m : Nat} (ha : CardLe α m) :
    CardLe (Fin k → α) (m ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun f g _ => ?_⟩
    funext i; exact Fin.elim0 i
  | succ k' ih =>
    have hprod := cardLe_prod ih ha
    rw [← Nat.pow_succ] at hprod
    refine cardLe_of_inj (fun f => (fun i : Fin k' => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩,
      f ⟨k', Nat.lt_succ_self k'⟩)) ?_ hprod
    intro f g hfg
    funext i
    by_cases hi : i.val < k'
    · have h1 := congrFun (congrArg Prod.fst hfg) ⟨i.val, hi⟩
      exact h1
    · have hik : i = ⟨k', Nat.lt_succ_self k'⟩ := by
        have := i.isLt; exact Fin.ext (by dsimp; omega)
      rw [hik]
      exact congrArg Prod.snd hfg

/-- The set of bijections `Fin k → Fin k` has cardinality `≤ fact k`. -/
theorem cardLe_bij_fin : ∀ k : Nat, CardLe {σ : Fin k → Fin k // Bijective σ} (fact k) := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun a b _ => ?_⟩
    apply Subtype.ext; funext i; exact Fin.elim0 i
  | succ k' ih =>
    have hprod := cardLe_prod (cardLe_fin (k' + 1)) ih
    change CardLe (Fin (k' + 1) × {σ : Fin k' → Fin k' // Bijective σ}) (fact (k' + 1)) at hprod
    let encode : {σ : Fin (k' + 1) → Fin (k' + 1) // Bijective σ} →
        Fin (k' + 1) × {τ : Fin k' → Fin k' // Bijective τ} := fun ⟨σ, hσ⟩ =>
      let y0 := σ ⟨0, Nat.succ_pos k'⟩
      let hne : ∀ i : Fin k', σ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ≠ y0 := fun i h => by
        have := hσ.1 h; have : i.val + 1 = 0 := congrArg Fin.val this; omega
      let τ : Fin k' → Fin k' := fun i =>
        let y := σ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        if hlt : y.val < y0.val then ⟨y.val, by omega⟩
        else ⟨y.val - 1, by have : y.val ≠ y0.val := fun h => hne i (Fin.ext h); omega⟩
      have hτ_inj : Function.Injective τ := by
        intro i j hij
        have hv := congrArg (fun x : Fin k' => x.val) hij
        dsimp [τ] at hv
        have hi_v : (σ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val ≠ y0.val := fun h => hne i (Fin.ext h)
        have hj_v : (σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val ≠ y0.val := fun h => hne j (Fin.ext h)
        have hval : (σ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val =
            (σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val := by
          by_cases c1 : (σ ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩).val < y0.val <;>
          by_cases c2 : (σ ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩).val < y0.val <;>
          simp [c1, c2] at hv <;> omega
        have heq := hσ.1 (Fin.ext hval)
        exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      (y0, ⟨τ, hτ_inj, fin_inj_surj τ hτ_inj⟩)
    refine cardLe_of_inj encode ?_ hprod
    intro ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ heq
    have hy0 : σ₁ ⟨0, Nat.succ_pos k'⟩ = σ₂ ⟨0, Nat.succ_pos k'⟩ := congrArg Prod.fst heq
    have hy0v : (σ₁ ⟨0, Nat.succ_pos k'⟩).val = (σ₂ ⟨0, Nat.succ_pos k'⟩).val := congrArg Fin.val hy0
    have hτ : (encode ⟨σ₁, hσ₁⟩).2.val = (encode ⟨σ₂, hσ₂⟩).2.val :=
      congrArg (fun p => p.2.val) heq
    apply Subtype.ext
    funext x
    cases x with
    | mk xv hx =>
      cases xv with
      | zero => exact hy0
      | succ i =>
        have hi := congrFun hτ ⟨i, Nat.lt_of_succ_lt_succ hx⟩
        have hv := congrArg (fun z : Fin k' => z.val) hi
        dsimp [encode] at hv
        have h1ne : (σ₁ ⟨i + 1, hx⟩).val ≠ (σ₁ 0).val := fun h => by
          have := hσ₁.1 (Fin.ext h); have : i + 1 = 0 := congrArg Fin.val this; omega
        have h2ne : (σ₂ ⟨i + 1, hx⟩).val ≠ (σ₂ 0).val := fun h => by
          have := hσ₂.1 (Fin.ext h); have : i + 1 = 0 := congrArg Fin.val this; omega
        have hy0v' : (σ₁ 0).val = (σ₂ 0).val := hy0v
        apply Fin.ext
        dsimp only
        split at hv <;> split at hv <;> (dsimp only at hv; omega)

/-- Conversely, `CardGe {σ : Fin k → Fin k // Bijective σ} (fact k)`. -/
theorem cardGe_bij_fin : ∀ k : Nat, CardGe {σ : Fin k → Fin k // Bijective σ} (fact k) := by
  intro k
  induction k with
  | zero =>
    exact ⟨fun _ => ⟨id, fun _ _ h => h, fun y => ⟨y, rfl⟩⟩, fun a b _ => by
      have ha : a.val < 1 := a.isLt; have hb : b.val < 1 := b.isLt; exact Fin.ext (by omega)⟩
  | succ k' ih =>
    obtain ⟨f, hf⟩ := ih
    let ins (y0 : Fin (k' + 1)) (z : Fin k') : Fin (k' + 1) :=
      if h : z.val < y0.val then ⟨z.val, Nat.lt_succ_of_lt z.isLt⟩
      else ⟨z.val + 1, Nat.succ_lt_succ z.isLt⟩
    have ins_ne : ∀ y0 z, ins y0 z ≠ y0 := fun y0 z h => by
      have hv := congrArg (fun x : Fin (k' + 1) => x.val) h
      dsimp [ins] at hv
      by_cases c : z.val < y0.val <;> simp [c] at hv <;> omega
    have ins_inj : ∀ y0 z₁ z₂, ins y0 z₁ = ins y0 z₂ → z₁ = z₂ := fun y0 z₁ z₂ h => by
      have hv := congrArg (fun x : Fin (k' + 1) => x.val) h
      dsimp [ins] at hv
      apply Fin.ext
      by_cases c1 : z₁.val < y0.val <;> by_cases c2 : z₂.val < y0.val <;>
        simp [c1, c2] at hv <;> omega
    have hpos : 0 < fact k' := fact_pos k'
    let decode : Fin (fact (k' + 1)) → {σ : Fin (k' + 1) → Fin (k' + 1) // Bijective σ} :=
      fun idx =>
        let q : Fin (k' + 1) := ⟨idx.val / fact k', Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)⟩
        let r : Fin (fact k') := ⟨idx.val % fact k', Nat.mod_lt _ hpos⟩
        let τ := (f r).val
        let hτ := (f r).property
        let σ : Fin (k' + 1) → Fin (k' + 1) := fun x =>
          match x with
          | ⟨0, _⟩ => q
          | ⟨i + 1, hi⟩ => ins q (τ ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
        have hσ_inj : Function.Injective σ := by
          intro a b hab
          cases a with | mk av ha => cases b with | mk bv hb =>
          cases av with
          | zero =>
            cases bv with
            | zero => rfl
            | succ j => exact False.elim (ins_ne q _ hab.symm)
          | succ i =>
            cases bv with
            | zero => exact False.elim (ins_ne q _ hab)
            | succ j =>
              have h1 := hτ.1 (ins_inj q _ _ hab)
              exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this ⊢; omega)
        ⟨σ, hσ_inj, fin_inj_surj σ hσ_inj⟩
    refine ⟨decode, ?_⟩
    intro a b hab
    have h0 : (decode a).val ⟨0, Nat.succ_pos k'⟩ = (decode b).val ⟨0, Nat.succ_pos k'⟩ :=
      congrFun (congrArg Subtype.val hab) ⟨0, Nat.succ_pos k'⟩
    have hq : a.val / fact k' = b.val / fact k' := by
      have hv := congrArg (fun x : Fin (k' + 1) => x.val) h0
      dsimp [decode] at hv
      exact hv
    have hr_eq : (f ⟨a.val % fact k', Nat.mod_lt _ hpos⟩).val =
        (f ⟨b.val % fact k', Nat.mod_lt _ hpos⟩).val := by
      funext i
      have hi := congrFun (congrArg Subtype.val hab) ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      dsimp [decode] at hi
      have hq' : (⟨a.val / fact k', Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact a.isLt)⟩ : Fin (k' + 1)) =
          ⟨b.val / fact k', Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact b.isLt)⟩ := Fin.ext hq
      rw [hq'] at hi
      exact ins_inj _ _ _ hi
    have hr : a.val % fact k' = b.val % fact k' :=
      congrArg Fin.val (hf (Subtype.ext hr_eq))
    apply Fin.ext
    have ha := Nat.div_add_mod a.val (fact k')
    have hb := Nat.div_add_mod b.val (fact k')
    rw [hq, hr] at ha
    omega

/-! ## Section 3: Fields, Vectors, Matrices, Linear Independence, and Roots of Unity -/

class KField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

namespace KField

variable {K : Type} [KField K]

def sub (a b : K) : K := add a (neg b)

def npow (a : K) : Nat → K
  | 0 => one
  | n + 1 => mul (npow a n) a

def ofNat : Nat → K
  | 0 => zero
  | n + 1 => add (ofNat n) one

theorem add_zero (a : K) : add a zero = a := by
  rw [add_comm, zero_add]

theorem add_right_neg (a : K) : add a (neg a) = zero := by
  rw [add_comm, add_left_neg]

theorem mul_one (a : K) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, add_left_neg, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : add a b = zero) : neg a = b := by
  have h1 : add a (neg a) = add a b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_zero : neg (zero : K) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : K) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (add_left_neg a)

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem sub_self (a : K) : sub a a = zero := add_right_neg a

theorem eq_of_sub_eq_zero {a b : K} (h : sub a b = zero) : a = b := by
  have h1 : add (sub a b) b = add zero b := congrArg (fun x => add x b) h
  dsimp [sub] at h1
  rw [add_assoc, add_left_neg, add_zero, zero_add] at h1
  exact h1

theorem inv_mul_cancel {a : K} (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv_cancel a ha]

theorem mul_eq_zero {a b : K} (h : mul a b = zero) : a = zero ∨ b = zero := by
  by_cases ha : a = zero
  · exact Or.inl ha
  · right
    have h1 := congrArg (mul (inv a)) h
    rw [← mul_assoc, inv_mul_cancel ha, one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : K} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := fun h =>
  match mul_eq_zero h with
  | Or.inl h1 => ha h1
  | Or.inr h2 => hb h2

theorem inv_ne_zero {a : K} (ha : a ≠ zero) : inv a ≠ zero := fun h => by
  have h1 := mul_inv_cancel a ha
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

theorem npow_zero (a : K) : npow a 0 = one := rfl
theorem npow_one (a : K) : npow a 1 = a := one_mul a
theorem npow_succ (a : K) (n : Nat) : npow a (n + 1) = mul (npow a n) a := rfl

theorem npow_add (a : K) (m n : Nat) : npow a (m + n) = mul (npow a m) (npow a n) := by
  induction n with
  | zero => rw [Nat.add_zero, npow_zero, mul_one]
  | succ k ih => rw [Nat.add_succ, npow_succ, npow_succ, ih, mul_assoc]

theorem npow_mul (a : K) (m n : Nat) : npow a (m * n) = npow (npow a m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, npow_zero, npow_zero]
  | succ k ih => rw [Nat.mul_succ, npow_add, npow_succ, ih]

theorem mul_npow (a b : K) (n : Nat) : npow (mul a b) n = mul (npow a n) (npow b n) := by
  induction n with
  | zero => simp [npow_zero, one_mul]
  | succ k ih =>
    rw [npow_succ, npow_succ, npow_succ, ih]
    rw [mul_assoc, ← mul_assoc (npow b k) a b, mul_comm (npow b k) a, mul_assoc, ← mul_assoc]

theorem one_npow (n : Nat) : npow (one : K) n = one := by
  induction n with
  | zero => rfl
  | succ k ih => rw [npow_succ, ih, one_mul]

theorem npow_ne_zero {a : K} (ha : a ≠ zero) (n : Nat) : npow a n ≠ zero := by
  induction n with
  | zero => exact fun h => zero_ne_one h.symm
  | succ k ih => exact mul_ne_zero ih ha

/-- Key cancellation lemma: if `z^(2^b) = 1` and `z^q = 1` with `q` odd, then `z = 1`. -/
theorem odd_pow_cancel {z : K} {b q : Nat}
    (hb : npow z (2 ^ b) = one) (hq : npow z q = one) (hodd : q % 2 = 1) : z = one := by
  induction b generalizing z with
  | zero =>
    rw [Nat.pow_zero, npow_one] at hb
    exact hb
  | succ b' ih =>
    have h2 : npow (npow z 2) (2 ^ b') = one := by
      rw [← npow_mul, ← Nat.pow_succ']
      exact hb
    have hq2 : npow (npow z 2) q = one := by
      rw [← npow_mul, Nat.mul_comm, npow_mul, hq, one_npow]
    have hz2 : npow z 2 = one := ih h2 hq2
    have hdecomp : q = 2 * (q / 2) + 1 := by omega
    rw [hdecomp, npow_add, npow_mul, hz2, one_npow, one_mul, npow_one] at hq
    exact hq

/-! ### Finite Sums over `Fin n` -/

def finSum : ∀ (n : Nat), (Fin n → K) → K
  | 0, _ => zero
  | n + 1, f => add (finSum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) (f ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [finSum]
    rw [ih (fun i => h _), h]

theorem finSum_zero (n : Nat) : finSum n (fun _ => (zero : K)) = zero := by
  induction n with
  | zero => rfl
  | succ k ih => dsimp [finSum]; rw [ih, zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => add (f i) (g i)) = add (finSum n f) (finSum n g) := by
  induction n with
  | zero => dsimp [finSum]; rw [zero_add]
  | succ k ih =>
    dsimp [finSum]
    rw [ih]
    rw [add_assoc, ← add_assoc (finSum k _) (f _) (g _),
        add_comm (finSum k _) (f _), add_assoc, ← add_assoc]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum n (fun i => mul c (f i)) = mul c (finSum n f) := by
  induction n with
  | zero => dsimp [finSum]; rw [mul_zero]
  | succ k ih => dsimp [finSum]; rw [ih, left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum n (fun i => mul (f i) c) = mul (finSum n f) c := by
  induction n with
  | zero => dsimp [finSum]; rw [zero_mul]
  | succ k ih => dsimp [finSum]; rw [ih, right_distrib]

theorem finSum_single {n : Nat} (j : Fin n) (f : Fin n → K)
    (h : ∀ i : Fin n, i ≠ j → f i = zero) : finSum n f = f j := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    dsimp [finSum]
    by_cases hj : j.val < k
    · have hlast : f ⟨k, Nat.lt_succ_self k⟩ = zero := h _ (fun heq => by
        have := congrArg (fun x : Fin (k + 1) => x.val) heq; dsimp at this; omega)
      rw [hlast, add_zero]
      exact ih ⟨j.val, hj⟩ (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
        (fun i hi => h _ (fun heq => hi (Fin.ext (by
          have := congrArg (fun x : Fin (k + 1) => x.val) heq; dsimp at this; exact this))))
    · have hjk : j = ⟨k, Nat.lt_succ_self k⟩ := by
        have := j.isLt; exact Fin.ext (by dsimp; omega)
      have hprev : finSum k (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) = zero := by
        rw [finSum_congr (g := fun _ => zero) (fun i => h _ (fun heq => by
          have h1 : i.val = j.val := congrArg (fun x : Fin (k + 1) => x.val) heq
          have := i.isLt; omega)),
          finSum_zero]
      rw [hprev, zero_add, hjk]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => dsimp [finSum]; rw [finSum_zero]
  | succ k ih =>
    dsimp [finSum]
    rw [ih, ← finSum_add]

theorem finSum_eq_zero_of_all {n : Nat} {f : Fin n → K} (h : ∀ i, f i = zero) :
    finSum n f = zero := by
  rw [finSum_congr h, finSum_zero]

/-! ### Linear Independence Bound (`lin_indep_le_dim`) -/

def LinIndep {m p : Nat} (v : Fin m → Fin p → K) : Prop :=
  ∀ c : Fin m → K, (∀ j : Fin p, finSum m (fun i => mul (c i) (v i j)) = zero) →
    ∀ i : Fin m, c i = zero

theorem lin_indep_le_dim : ∀ {p m : Nat} (v : Fin m → Fin p → K), LinIndep v → m ≤ p := by
  intro p
  induction p with
  | zero =>
    intro m v hv
    cases m with
    | zero => exact Nat.le_refl 0
    | succ m' =>
      have h0 := hv (fun _ => one) (fun j => Fin.elim0 j) ⟨0, Nat.succ_pos m'⟩
      exact False.elim (zero_ne_one h0.symm)
  | succ p' ih =>
    intro m v hv
    cases m with
    | zero => exact Nat.zero_le _
    | succ m' =>
      let lastP : Fin (p' + 1) := ⟨p', Nat.lt_succ_self p'⟩
      by_cases hall : ∀ i : Fin (m' + 1), v i lastP = zero
      · -- Restrict all m'+1 vectors to Fin p'
        let v' : Fin (m' + 1) → Fin p' → K := fun i j => v i ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
        have hv' : LinIndep v' := by
          intro c hc
          apply hv c
          intro j
          by_cases hj : j.val < p'
          · exact hc ⟨j.val, hj⟩
          · have hjl : j = lastP := by have := j.isLt; exact Fin.ext (by dsimp [lastP]; omega)
            rw [hjl]
            exact finSum_eq_zero_of_all (fun i => by rw [hall i, mul_zero])
        exact Nat.le_trans (ih v' hv') (Nat.le_succ p')
      · -- Pick i0 with v i0 lastP ≠ 0
        have hex : ∃ i0 : Fin (m' + 1), v i0 lastP ≠ zero :=
          Classical.byContradiction (fun h => hall (fun i => Classical.byContradiction (fun hne => h ⟨i, hne⟩)))
        obtain ⟨i0, hi0⟩ := hex
        -- Index the remaining m' vectors by Fin m'
        let skip (i : Fin m') : Fin (m' + 1) :=
          if i.val < i0.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
        have skip_ne : ∀ i : Fin m', skip i ≠ i0 := fun i h => by
          dsimp [skip] at h; split at h <;> (have := congrArg Fin.val h; dsimp at this; omega)
        have skip_inj : Function.Injective skip := fun i j h => by
          dsimp [skip] at h; apply Fin.ext
          split at h <;> split at h <;> (have := congrArg Fin.val h; dsimp at this; omega)
        let α (i : Fin m') : K := mul (v (skip i) lastP) (inv (v i0 lastP))
        let w : Fin m' → Fin p' → K := fun i j =>
          sub (v (skip i) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
              (mul (α i) (v i0 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
        have hw : LinIndep w := by
          intro d hd
          -- Lift d to c : Fin (m' + 1) → K with c (skip i) = d i and c i0 = - ∑ d i * α i
          let c0 : K := neg (finSum m' (fun i => mul (d i) (α i)))
          let c : Fin (m' + 1) → K := fun k =>
            if hk : k = i0 then c0
            else if hlt : k.val < i0.val then d ⟨k.val, by omega⟩
            else d ⟨k.val - 1, by have : k.val ≠ i0.val := fun h => hk (Fin.ext h); omega⟩
          have hc_i0 : c i0 = c0 := by dsimp [c]; simp
          have hc_skip : ∀ i : Fin m', c (skip i) = d i := by
            intro i; dsimp [c, skip]
            have hne := skip_ne i
            split
            · rename_i hlt
              have hne' : (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin (m' + 1)) ≠ i0 := by
                intro h; exact hne (by dsimp [skip]; simp [hlt, h])
              simp [hne']
            · rename_i hge
              have hne' : (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (m' + 1)) ≠ i0 := by
                intro h; exact hne (by dsimp [skip]; simp [hge, h])
              have hnotlt : ¬(i.val + 1 < i0.val) := by omega
              simp [hne', hnotlt]
          -- Helper: finSum (m'+1) f = add (f i0) (finSum m' (fun i => f (skip i)))
          have sum_split : ∀ (f : Fin (m' + 1) → K),
              finSum (m' + 1) f = add (f i0) (finSum m' (fun i => f (skip i))) := by
            intro f
            -- Prove by induction on m' generalizing i0 and f
            clear c c0 hc_i0 hc_skip hd d w α skip_ne skip_inj hi0 hall hv v
            induction m' with
            | zero =>
              have hi0' : i0 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
              subst hi0'
              dsimp [finSum]; rw [zero_add, add_zero]
            | succ r ihr =>
              change add (finSum (r + 1) (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩))
                  (f ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) =
                add (f i0) (finSum (r + 1) (fun i => f (skip i)))
              by_cases hlast : i0.val = r + 1
              · have hi0' : i0 = ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := Fin.ext hlast
                subst hi0'
                rw [add_comm]
                congr 1
                apply finSum_congr
                intro i
                dsimp [skip]
                simp [i.isLt]
              · have hi0_lt : i0.val < r + 1 := by omega
                let i0' : Fin (r + 1) := ⟨i0.val, hi0_lt⟩
                have hrec := ihr i0' (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
                rw [hrec]
                rw [add_assoc]
                congr 1
                change add (finSum r _) (f ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) =
                  add (finSum r (fun i => f (skip ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                      (f (skip ⟨r, Nat.lt_succ_self r⟩))
                have hskip_last : skip ⟨r, Nat.lt_succ_self r⟩ = ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := by
                  dsimp [skip]
                  have : ¬(r < i0.val) := by omega
                  simp [this]
                rw [← hskip_last]
                congr 1
                apply finSum_congr
                intro i
                dsimp [skip]
                split <;> rfl
          have hc_zero : ∀ k, c k = zero := by
            apply hv c
            intro j
            rw [sum_split, hc_i0]
            have hstep : finSum m' (fun i => mul (c (skip i)) (v (skip i) j)) =
                finSum m' (fun i => mul (d i) (v (skip i) j)) :=
              finSum_congr (fun i => by rw [hc_skip i])
            rw [hstep]
            by_cases hj : j.val < p'
            · have hdj := hd ⟨j.val, hj⟩
              -- hdj : finSum m' (fun i => d i * (v (skip i) j - α i * v i0 j)) = 0
              have hsub : finSum m' (fun i => mul (d i) (w i ⟨j.val, hj⟩)) =
                  add (finSum m' (fun i => mul (d i) (v (skip i) j)))
                      (mul c0 (v i0 j)) := by
                have heq1 : finSum m' (fun i => mul (d i) (w i ⟨j.val, hj⟩)) =
                    finSum m' (fun i => add (mul (d i) (v (skip i) j))
                      (neg (mul (mul (d i) (α i)) (v i0 j)))) := by
                  apply finSum_congr
                  intro i
                  dsimp [w, sub]
                  rw [left_distrib, mul_neg, ← mul_assoc]
                rw [heq1, finSum_add]
                congr 1
                have hneg_sum : finSum m' (fun i => neg (mul (mul (d i) (α i)) (v i0 j))) =
                    neg (finSum m' (fun i => mul (mul (d i) (α i)) (v i0 j))) := by
                  have aux : ∀ (k : Nat) (g : Fin k → K),
                      finSum k (fun i => neg (g i)) = neg (finSum k g) := by
                    intro k g
                    induction k with
                    | zero => dsimp [finSum]; exact neg_zero.symm
                    | succ k' ihk =>
                      dsimp [finSum]
                      rw [ihk]
                      symm; apply neg_eq_of_add_eq_zero
                      rw [add_assoc, ← add_assoc (g _) (neg _), add_comm (g _) (neg _),
                          add_assoc, add_right_neg, add_zero, add_right_neg]
                  exact aux m' _
                rw [hneg_sum, finSum_mul_right, ← neg_mul]
              rw [add_comm, ← hsub]
              exact hdj
            · have hjl : j = lastP := by have := j.isLt; exact Fin.ext (by dsimp [lastP]; omega)
              rw [hjl]
              have hα : ∀ i, mul (d i) (v (skip i) lastP) = mul (mul (d i) (α i)) (v i0 lastP) := by
                intro i; dsimp [α]
                rw [mul_assoc, mul_assoc, inv_mul_cancel hi0, mul_one]
              rw [finSum_congr hα, finSum_mul_right, neg_mul, add_left_neg]
          intro i
          rw [← hc_skip i]
          exact hc_zero (skip i)
        exact Nat.succ_le_succ (ih w hw)

/-! ### Univariate Polynomials and Roots of `X^N - 1` -/

/-- Polynomials over `K` represented as coefficient lists `[a_0, a_1, ..., a_d]`. -/
def polyEval (p : List K) (x : K) : K :=
  match p with
  | [] => zero
  | a :: rest => add a (mul x (polyEval rest x))

theorem polyEval_nil (x : K) : polyEval ([] : List K) x = zero := rfl

/-- Synthetic division by `(X - r)`: returns `(quotient, remainder)`. -/
def polyDivLinear : List K → K → List K × K
  | [], _ => ([], zero)
  | a :: rest, r =>
    let (q, rem) := polyDivLinear rest r
    (rem :: q, add a (mul r rem))

theorem polyDivLinear_len (p : List K) (r : K) :
    (polyDivLinear p r).1.length = p.length := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    dsimp [polyDivLinear]
    rw [ih]

theorem polyDivLinear_eval (p : List K) (r x : K) :
    polyEval p x = add (mul (sub x r) (polyEval (polyDivLinear p r).1 x)) (polyDivLinear p r).2 := by
  induction p with
  | nil =>
    dsimp [polyDivLinear, polyEval]
    rw [mul_zero, zero_add]
  | cons a rest ih =>
    dsimp [polyDivLinear, polyEval]
    rw [ih]
    generalize polyEval (polyDivLinear rest r).1 x = qx
    generalize (polyDivLinear rest r).2 = rem
    -- Need: a + x * ((x - r) * qx + rem) = (x - r) * (rem + x * qx) + (a + r * rem)
    rw [left_distrib x (mul (sub x r) qx) rem]
    rw [left_distrib (sub x r) rem (mul x qx)]
    have h1 : mul x (mul (sub x r) qx) = mul (sub x r) (mul x qx) := by
      rw [← mul_assoc, mul_comm x (sub x r), mul_assoc]
    have h2 : add (mul (sub x r) rem) (mul r rem) = mul x rem := by
      rw [← right_distrib]
      dsimp [sub]
      rw [add_assoc, add_left_neg, add_zero]
    rw [h1]
    -- LHS: a + ((x - r) * (x * qx) + x * rem)
    -- RHS: ((x - r) * rem + (x - r) * (x * qx)) + (a + r * rem)
    rw [← h2]
    -- LHS: a + ((x - r) * (x * qx) + ((x - r) * rem + r * rem))
    -- Rearrange purely by add_assoc and add_comm:
    generalize mul (sub x r) (mul x qx) = A
    generalize mul (sub x r) rem = B
    generalize mul r rem = C
    rw [add_comm B A, add_assoc A B (add a C)]
    rw [add_comm a (add A (add B C)), add_assoc A (add B C) a]
    congr 1
    rw [add_assoc B C a, add_comm C a]

theorem polyDivLinear_rem (p : List K) (r : K) : (polyDivLinear p r).2 = polyEval p r := by
  have h := polyDivLinear_eval p r r
  rw [sub_self, zero_mul, zero_add] at h
  exact h.symm

/-- Leading (last) coefficient of a polynomial. -/
def polyLast : List K → K
  | [] => zero
  | [a] => a
  | _ :: rest => polyLast rest

/-- Drop the last element of a list (for `polyDivLinear`, the quotient has leading 0 dropped). -/
def polyQuot (p : List K) (r : K) : List K :=
  (polyDivLinear p r).1.dropLast

theorem polyEval_dropLast_zero (p : List K) (hlast : polyLast p = zero) (x : K) :
    polyEval p.dropLast x = polyEval p x := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      dsimp [polyLast] at hlast
      dsimp [List.dropLast, polyEval]
      rw [hlast, mul_zero, add_zero]
    | cons b rest' =>
      dsimp [polyLast] at hlast
      dsimp [List.dropLast, polyEval]
      rw [ih hlast]
      rfl

theorem polyDivLinear_last_eq_zero (p : List K) (r : K) :
    polyLast (polyDivLinear p r).1 = zero := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' =>
      dsimp [polyDivLinear, polyLast] at ih ⊢
      exact ih

theorem polyQuot_eval (p : List K) (r x : K) (hr : polyEval p r = zero) :
    polyEval p x = mul (sub x r) (polyEval (polyQuot p r) x) := by
  have h := polyDivLinear_eval p r x
  rw [polyDivLinear_rem, hr, add_zero] at h
  dsimp [polyQuot]
  rw [polyEval_dropLast_zero _ (polyDivLinear_last_eq_zero p r) x]
  exact h

theorem polyQuot_len (p : List K) (r : K) :
    (polyQuot p r).length = p.length - 1 := by
  dsimp [polyQuot]
  rw [List.length_dropLast, polyDivLinear_len]

theorem polyQuot_last (p : List K) (r : K) (hlen : 2 ≤ p.length) :
    polyLast (polyQuot p r) = polyLast p := by
  induction p with
  | nil => simp at hlen
  | cons a rest ih =>
    cases rest with
    | nil => simp at hlen
    | cons b rest' =>
      cases rest' with
      | nil =>
        -- p = [a, b]: polyDivLinear [a, b] r = ([b + r*0, 0], ...) -> dropLast = [b]
        dsimp [polyQuot, polyDivLinear, List.dropLast, polyLast]
        rw [mul_zero, add_zero]
      | cons c rest'' =>
        have hlen' : 2 ≤ (b :: c :: rest'').length := by simp
        have ih' := ih hlen'
        dsimp [polyQuot, polyDivLinear, List.dropLast, polyLast] at ih' ⊢
        exact ih'

/-- A non-constant polynomial with non-zero leading coefficient has at most `length - 1` roots. -/
theorem poly_roots_nodup_le : ∀ (d : Nat) (p : List K) (L : List K),
    p.length = d + 1 → polyLast p ≠ zero → L.Nodup →
    (∀ x ∈ L, polyEval p x = zero) → L.length ≤ d := by
  intro d
  induction d with
  | zero =>
    intro p L hlen hlast _ hroots
    cases p with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | cons _ _ => simp at hlen
      | nil =>
        cases L with
        | nil => exact Nat.le_refl 0
        | cons r _ =>
          have hr := hroots r (List.Mem.head _)
          dsimp [polyEval, polyLast] at hr hlast
          rw [mul_zero, add_zero] at hr
          exact False.elim (hlast hr)
  | succ d' ih =>
    intro p L hlen hlast hnodup hroots
    cases L with
    | nil => exact Nat.zero_le _
    | cons r rs =>
      have hr : polyEval p r = zero := hroots r (List.Mem.head _)
      have hrs_nodup : rs.Nodup := (List.nodup_cons.mp hnodup).2
      have hr_not_in : r ∉ rs := (List.nodup_cons.mp hnodup).1
      let q := polyQuot p r
      have hq_len : q.length = d' + 1 := by
        dsimp [q]; rw [polyQuot_len, hlen]; omega
      have hq_last : polyLast q ≠ zero := by
        dsimp [q]; rw [polyQuot_last p r (by omega)]; exact hlast
      have hq_roots : ∀ x ∈ rs, polyEval q x = zero := by
        intro x hx
        have hpx : polyEval p x = zero := hroots x (List.Mem.tail _ hx)
        rw [polyQuot_eval p r x hr] at hpx
        match mul_eq_zero hpx with
        | Or.inl hsub =>
          have hxr : x = r := eq_of_sub_eq_zero hsub
          subst hxr
          exact False.elim (hr_not_in hx)
        | Or.inr hqx => exact hqx
      have hle := ih q rs hq_len hq_last hrs_nodup hq_roots
      exact Nat.succ_le_succ hle

/-- The polynomial `X^N - 1` represented as `[-1, 0, ..., 0, 1]` of length `N + 1`. -/
def xnMinusOne (N : Nat) : List K :=
  neg one :: (List.replicate (N - 1) zero ++ [one])

theorem polyEval_append_single_one (k : Nat) (x : K) :
    polyEval (List.replicate k (zero : K) ++ [one]) x = npow x k := by
  induction k with
  | zero =>
    dsimp [List.replicate, polyEval, npow]
    rw [mul_zero, add_zero]
  | succ k' ih =>
    dsimp [List.replicate, polyEval]
    rw [ih, zero_add, npow_succ, mul_comm]

theorem xnMinusOne_eval {N : Nat} (hN : 1 ≤ N) (x : K) :
    polyEval (xnMinusOne N) x = sub (npow x N) one := by
  dsimp [xnMinusOne, polyEval]
  rw [polyEval_append_single_one (N - 1) x]
  have h1 : mul x (npow x (N - 1)) = npow x N := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [npow_succ, mul_comm]
  rw [h1, add_comm]
  rfl

theorem xnMinusOne_len {N : Nat} (hN : 1 ≤ N) : (xnMinusOne (K := K) N).length = N + 1 := by
  dsimp [xnMinusOne]
  simp
  omega

theorem xnMinusOne_last {N : Nat} : polyLast (xnMinusOne (K := K) N) = one := by
  have aux : ∀ L : List K, polyLast (L ++ [one]) = one := by
    intro L
    induction L with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b rest' => exact ih
  dsimp [xnMinusOne]
  cases h : List.replicate (N - 1) (zero : K) ++ [one] with
  | nil => simp at h
  | cons b bs =>
    dsimp [polyLast]
    have haux := aux (List.replicate (N - 1) (zero : K))
    rw [h] at haux
    exact haux

/-- Every `Nodup` list of `N`-th roots of unity in `K` has length `≤ N`. -/
theorem roots_nodup_length_le {N : Nat} (hN : 1 ≤ N) (L : List K) (hnodup : L.Nodup)
    (hroots : ∀ z ∈ L, npow z N = one) : L.length ≤ N := by
  refine poly_roots_nodup_le N (xnMinusOne N) L (xnMinusOne_len hN) ?_ hnodup ?_
  · rw [xnMinusOne_last]; exact fun h => zero_ne_one h.symm
  · intro x hx
    rw [xnMinusOne_eval hN x, hroots x hx, sub_self]

/-- Over ANY field `K`, for `N ≥ 1`, `{z : K // z^N = 1}` has cardinality `≤ N`. -/
theorem pow_eq_one_roots_cardLe {N : Nat} (hN : 1 ≤ N) :
    CardLe {z : K // npow z N = one} N := by
  -- Extract a maximal Nodup list of roots of length ≤ N
  have hex_max : ∃ L : List K, L.Nodup ∧ (∀ z ∈ L, npow z N = one) ∧
      (∀ z : K, npow z N = one → z ∈ L) := by
    -- By well-foundedness / strong induction on `N - L.length`
    have aux : ∀ k : Nat, ∀ L : List K, L.Nodup → (∀ z ∈ L, npow z N = one) →
        N - L.length ≤ k →
        ∃ L' : List K, L'.Nodup ∧ (∀ z ∈ L', npow z N = one) ∧
          (∀ z : K, npow z N = one → z ∈ L') := by
      intro k
      induction k with
      | zero =>
        intro L hnd hr hlen
        by_cases hall : ∀ z : K, npow z N = one → z ∈ L
        · exact ⟨L, hnd, hr, hall⟩
        · exfalso
          have hex : ∃ z : K, npow z N = one ∧ z ∉ L :=
            Classical.byContradiction (fun h => hall (fun z hz => Classical.byContradiction (fun hni => h ⟨z, hz, hni⟩)))
          obtain ⟨z, hz, hni⟩ := hex
          have hle := roots_nodup_length_le hN (z :: L) (List.nodup_cons.mpr ⟨hni, hnd⟩)
            (fun w hw => match hw with | List.Mem.head _ => hz | List.Mem.tail _ hw' => hr w hw')
          simp only [List.length_cons] at hle
          have hLle := roots_nodup_length_le hN L hnd hr
          omega
      | succ k' ih =>
        intro L hnd hr hlen
        by_cases hall : ∀ z : K, npow z N = one → z ∈ L
        · exact ⟨L, hnd, hr, hall⟩
        · have hex : ∃ z : K, npow z N = one ∧ z ∉ L :=
            Classical.byContradiction (fun h => hall (fun z hz => Classical.byContradiction (fun hni => h ⟨z, hz, hni⟩)))
          obtain ⟨z, hz, hni⟩ := hex
          have hL1 := roots_nodup_length_le hN (z :: L) (List.nodup_cons.mpr ⟨hni, hnd⟩)
            (fun w hw => match hw with | List.Mem.head _ => hz | List.Mem.tail _ hw' => hr w hw')
          simp only [List.length_cons] at hL1
          exact ih (z :: L) (List.nodup_cons.mpr ⟨hni, hnd⟩)
            (fun w hw => match hw with | List.Mem.head _ => hz | List.Mem.tail _ hw' => hr w hw')
            (by simp only [List.length_cons]; omega)
    exact aux N [] List.nodup_nil (fun _ h => nomatch h) (by simp)
  obtain ⟨L, hnd, hr, hall⟩ := hex_max
  have hlen : L.length ≤ N := roots_nodup_length_le hN L hnd hr
  -- Map each root z to its index in L
  have idx_ex : ∀ z : {z : K // npow z N = one}, ∃ i : Fin L.length, L[i.val] = z.val := by
    intro ⟨z, hz⟩
    have hmem : z ∈ L := hall z hz
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    exact ⟨⟨i, hi⟩, heq⟩
  refine ⟨fun z => ⟨(Classical.choose (idx_ex z)).val, Nat.lt_of_lt_of_le (Classical.choose (idx_ex z)).isLt hlen⟩, ?_⟩
  intro a b hab
  have hval : (Classical.choose (idx_ex a)).val = (Classical.choose (idx_ex b)).val :=
    congrArg (fun x : Fin N => x.val) hab
  have ha := Classical.choose_spec (idx_ex a)
  have hb := Classical.choose_spec (idx_ex b)
  apply Subtype.ext
  rw [← ha, ← hb]
  congr 1

end KField

/-! ## Section 4: Evolution Algebras, Perfectness, Simplicity, and Monomiality -/

section EvoAlgebra

open KField

variable {K : Type} [KField K]

def vecZero (n : Nat) : Fin n → K := fun _ => zero
def vecAdd {n : Nat} (x y : Fin n → K) : Fin n → K := fun i => add (x i) (y i)
def vecSmul {n : Nat} (c : K) (x : Fin n → K) : Fin n → K := fun i => mul c (x i)

def stdBasis {n : Nat} (i : Fin n) : Fin n → K :=
  fun j => if j = i then one else zero

/-- Evolution algebra multiplication with structure matrix `ω`:
    `e_i * e_j = 0` for `i ≠ j`, `e_i^2 = ∑_j ω_{i, j} e_j`. -/
def evoMul {n : Nat} (ω : Fin n → Fin n → K) (x y : Fin n → K) : Fin n → K :=
  fun j => finSum n (fun i => mul (mul (x i) (y i)) (ω i j))

theorem evoMul_stdBasis_ne {n : Nat} (ω : Fin n → Fin n → K) {i k : Fin n} (h : i ≠ k) :
    evoMul ω (stdBasis i) (stdBasis k) = vecZero n := by
  funext j
  dsimp [evoMul, vecZero, stdBasis]
  apply finSum_eq_zero_of_all
  intro m
  by_cases hm : m = i
  · subst hm
    have hne : m ≠ k := h
    simp [hne, mul_zero, zero_mul]
  · simp [hm, zero_mul]

theorem evoMul_stdBasis_self {n : Nat} (ω : Fin n → Fin n → K) (i : Fin n) :
    evoMul ω (stdBasis i) (stdBasis i) = ω i := by
  funext j
  dsimp [evoMul, stdBasis]
  rw [finSum_single i]
  · simp [one_mul]
  · intro m hm; simp [hm, zero_mul]

/-- A finite-dimensional evolution algebra is perfect iff its structure matrix is invertible. -/
def IsPerfect {n : Nat} (ω : Fin n → Fin n → K) : Prop :=
  ∃ ω_inv : Fin n → Fin n → K,
    (∀ i k : Fin n, finSum n (fun j => mul (ω i j) (ω_inv j k)) = if i = k then one else zero) ∧
    (∀ i k : Fin n, finSum n (fun j => mul (ω_inv i j) (ω j k)) = if i = k then one else zero)

theorem rows_linIndep_of_perfect {n : Nat} {ω : Fin n → Fin n → K} (hperf : IsPerfect ω) :
    LinIndep ω := by
  obtain ⟨ω_inv, hright, _⟩ := hperf
  intro c hc k
  have h1 : finSum n (fun j => mul (finSum n (fun i => mul (c i) (ω i j))) (ω_inv j k)) = zero := by
    apply finSum_eq_zero_of_all
    intro j; rw [hc j, zero_mul]
  have h2 : finSum n (fun j => mul (finSum n (fun i => mul (c i) (ω i j))) (ω_inv j k)) =
      finSum n (fun i => mul (c i) (finSum n (fun j => mul (ω i j) (ω_inv j k)))) := by
    have hA : ∀ j, mul (finSum n (fun i => mul (c i) (ω i j))) (ω_inv j k) =
        finSum n (fun i => mul (mul (c i) (ω i j)) (ω_inv j k)) := fun j =>
      (finSum_mul_right _ _).symm
    rw [finSum_congr hA, finSum_swap]
    apply finSum_congr
    intro i
    rw [← finSum_mul_left]
    apply finSum_congr
    intro j; rw [mul_assoc]
  rw [h2] at h1
  have h3 : finSum n (fun i => mul (c i) (finSum n (fun j => mul (ω i j) (ω_inv j k)))) = c k := by
    rw [finSum_single k]
    · rw [hright k k]; simp [mul_one]
    · intro i hi; rw [hright i k]; simp [hi, mul_zero]
  rw [h3] at h1
  exact h1

theorem row_nonzero_of_perfect {n : Nat} {ω : Fin n → Fin n → K} (hperf : IsPerfect ω) (i : Fin n) :
    ∃ j : Fin n, ω i j ≠ zero := by
  obtain ⟨ω_inv, hright, _⟩ := hperf
  apply Classical.byContradiction
  intro hall
  have h0 : finSum n (fun j => mul (ω i j) (ω_inv j i)) = zero := by
    apply finSum_eq_zero_of_all
    intro j
    have hij : ω i j = zero := Classical.byContradiction (fun hne => hall ⟨j, hne⟩)
    rw [hij, zero_mul]
  have h1 := hright i i
  simp only [↓reduceIte] at h1
  rw [h0] at h1
  exact zero_ne_one h1

theorem col_nonzero_of_perfect {n : Nat} {ω : Fin n → Fin n → K} (hperf : IsPerfect ω) (j : Fin n) :
    ∃ i : Fin n, ω i j ≠ zero := by
  obtain ⟨ω_inv, _, hleft⟩ := hperf
  apply Classical.byContradiction
  intro hall
  have h0 : finSum n (fun i => mul (ω_inv j i) (ω i j)) = zero := by
    apply finSum_eq_zero_of_all
    intro i
    have hij : ω i j = zero := Classical.byContradiction (fun hne => hall ⟨i, hne⟩)
    rw [hij, mul_zero]
  have h1 := hleft j j
  simp only [↓reduceIte] at h1
  rw [h0] at h1
  exact zero_ne_one h1

/-- Directed graph `Γ(A, B)` of an evolution algebra. -/
def edgeOf {n : Nat} (ω : Fin n → Fin n → K) (i j : Fin n) : Prop :=
  ω i j ≠ zero

/-- Directed path in a digraph. -/
inductive DirPath {n : Nat} (edge : Fin n → Fin n → Prop) : Fin n → Fin n → Prop where
  | nil (u : Fin n) : DirPath edge u u
  | step {u v w : Fin n} : edge u v → DirPath edge v w → DirPath edge u w

theorem DirPath.trans {n : Nat} {edge : Fin n → Fin n → Prop} {u v w : Fin n}
    (p : DirPath edge u v) (q : DirPath edge v w) : DirPath edge u w := by
  induction p with
  | nil _ => exact q
  | step e _ ih => exact DirPath.step e (ih q)

def StronglyConnected {n : Nat} (edge : Fin n → Fin n → Prop) : Prop :=
  ∀ u v : Fin n, DirPath edge u v

/-- Two-sided ideal of an evolution algebra (commutativity makes left/right ideals coincide). -/
structure IsIdeal {n : Nat} (ω : Fin n → Fin n → K) (I : (Fin n → K) → Prop) : Prop where
  zero_mem : I (vecZero n)
  add_mem : ∀ x y, I x → I y → I (vecAdd x y)
  smul_mem : ∀ c x, I x → I (vecSmul c x)
  mul_mem : ∀ x y, I x → I (evoMul ω x y)

/-- A finite-dimensional evolution algebra is simple iff `A^2 ≠ 0` and its only ideals are `{0}` and `A`. -/
def IsSimpleAlgebra {n : Nat} (ω : Fin n → Fin n → K) : Prop :=
  (∃ x y : Fin n → K, evoMul ω x y ≠ vecZero n) ∧
  (∀ I : (Fin n → K) → Prop, IsIdeal ω I →
    (∀ x, I x → x = vecZero n) ∨ (∀ x, I x))

/-- Linear combination `∑_i c_i • v_i`. -/
def vecLinComb {n m : Nat} (c : Fin m → K) (v : Fin m → Fin n → K) : Fin n → K :=
  fun j => finSum m (fun i => mul (c i) (v i j))

theorem vec_eq_linComb_stdBasis {n : Nat} (x : Fin n → K) :
    x = vecLinComb x (stdBasis (K := K)) := by
  funext j
  dsimp [vecLinComb, stdBasis]
  rw [finSum_single j]
  · simp [mul_one]
  · intro i hi; simp [Ne.symm hi, mul_zero]

theorem ideal_linComb_mem {n m : Nat} {ω : Fin n → Fin n → K} {I : (Fin n → K) → Prop}
    (hI : IsIdeal ω I) (c : Fin m → K) (v : Fin m → Fin n → K) (hv : ∀ i, I (v i)) :
    I (vecLinComb c v) := by
  induction m with
  | zero =>
    have : vecLinComb c v = vecZero n := by funext j; rfl
    rw [this]; exact hI.zero_mem
  | succ k ih =>
    have hsplit : vecLinComb c v =
        vecAdd (vecLinComb (fun i : Fin k => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                           (fun i : Fin k => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
               (vecSmul (c ⟨k, Nat.lt_succ_self k⟩) (v ⟨k, Nat.lt_succ_self k⟩)) := by
      funext j; rfl
    rw [hsplit]
    exact hI.add_mem _ _ (ih _ _ (fun i => hv _)) (hI.smul_mem _ _ (hv _))

/-- Theorem `thm:frag` (forward direction): every simple evolution algebra is perfect with
    strongly connected graph. -/
theorem simple_implies_perfect_and_sc {n : Nat} {ω : Fin n → Fin n → K}
    (hsimp : IsSimpleAlgebra ω) :
    IsPerfect ω ∧ StronglyConnected (edgeOf ω) := by
  obtain ⟨⟨x0, y0, hxy0⟩, hmin⟩ := hsimp
  -- 1. A^2 = span {ω i} is an ideal, nonzero since x0 * y0 ∈ A^2, hence A^2 = A!
  let I2 : (Fin n → K) → Prop := fun z => ∃ c : Fin n → K, z = vecLinComb c ω
  have hI2 : IsIdeal ω I2 := {
    zero_mem := ⟨vecZero n, by
      funext j; dsimp [vecZero, vecLinComb]
      exact (finSum_eq_zero_of_all (fun i => zero_mul _)).symm⟩
    add_mem := fun _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ =>
      ⟨vecAdd c₁ c₂, by
        subst h1; subst h2; funext j; dsimp [vecAdd, vecLinComb]
        rw [← finSum_add]; apply finSum_congr; intro i; rw [right_distrib]⟩
    smul_mem := fun a _ ⟨c, h1⟩ =>
      ⟨vecSmul a c, by
        subst h1; funext j; dsimp [vecSmul, vecLinComb]
        rw [← finSum_mul_left]; apply finSum_congr; intro i; rw [mul_assoc]⟩
    mul_mem := fun x y _ =>
      ⟨fun i => mul (x i) (y i), by funext j; rfl⟩
  }
  have hI2_all : ∀ z, I2 z := by
    match hmin I2 hI2 with
    | Or.inl hzero =>
      exfalso
      have hmem : I2 (evoMul ω x0 y0) := ⟨fun i => mul (x0 i) (y0 i), rfl⟩
      exact hxy0 (hzero _ hmem)
    | Or.inr hall => exact hall
  -- Construct left inverse ω_inv of ω: for each k, stdBasis k = vecLinComb (ω_inv k) ω
  have hex_inv : ∀ k : Fin n, ∃ r : Fin n → K, stdBasis k = vecLinComb r ω := fun k => hI2_all (stdBasis k)
  let ω_inv : Fin n → Fin n → K := fun k => Classical.choose (hex_inv k)
  have hleft : ∀ i k : Fin n, finSum n (fun j => mul (ω_inv i j) (ω j k)) = if i = k then one else zero := by
    intro i k
    have hspec := Classical.choose_spec (hex_inv i)
    have hk := congrFun hspec k
    dsimp [stdBasis, vecLinComb] at hk
    rw [← hk]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, Ne.symm hik]
  -- Prove right inverse from left inverse via lin_indep_le_dim? Even simpler:
  -- The rows of ω_inv are linearly independent (since ω_inv * ω = I)!
  -- And if (ω * ω_inv - I) had a nonzero row u, then u * ω = 0, wait:
  -- For any matrix A, B over a field, if B * A = I, then A * B = I!
  -- Proof: Let v_k = k-th row of (A * B - I). Wait: B * (A * B - I) = (B * A) * B - B = B - B = 0!
  -- And the rows of A are linearly independent? Wait: B * A = I means the COLUMNS of A are linearly independent,
  -- and the ROWS of B are linearly independent!
  -- Better: since every vector z is a linear combination of rows of ω (via ω_inv),
  -- apply this to z = (row i of ω * ω_inv - e_i)?
  -- Wait: for ANY vector v : Fin n → K, if v * ω = 0, then v = 0!
  -- Proof: rows of ω span K^n (we have ω_inv * ω = I). If v * ω = 0 with v ≠ 0,
  -- then the n rows of ω are linearly DEPENDENT, so n - 1 of them already span K^n,
  -- wait: let's prove `left_inv_implies_right_inv` cleanly using `lin_indep_le_dim`!
  -- Suppose B * A = I. We want A * B = I, i.e., for each k, (A * B)_k = e_k.
  -- Consider the linear map T(x) = x * B. Since (x * B) * A = x * (B * A) = x, T is injective!
  -- Actually, if we show the n vectors (rows of ω) are linearly independent, then
  -- since (ω * ω_inv - I) * ω = ω * (ω_inv * ω) - ω = ω - ω = 0, EVERY row of (ω * ω_inv - I) is 0!!
  have hrows_li : LinIndep ω := by
    -- Suppose c * ω = 0 and c i0 ≠ 0. Then the remaining n - 1 rows of ω span all n vectors e_0..e_{n-1}
    -- wait: if c * ω = 0 and c i0 ≠ 0, then we can express ω i0 as a linear combination of the other n - 1 rows!
    -- Then the n standard basis vectors e_0..e_{n-1} are linear combinations of n - 1 rows of ω,
    -- which gives n linearly independent vectors in K^{n-1} (via the coordinate vectors), contradicting lin_indep_le_dim!
    intro c hc i0
    apply Classical.byContradiction
    intro hci0
    cases n with
    | zero => exact Fin.elim0 i0
    | succ m =>
      let skip (i : Fin m) : Fin (m + 1) :=
        if i.val < i0.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      -- Since c * ω = 0, ω i0 = ∑_{i : Fin m} (-c(skip i) / c i0) * ω (skip i)
      -- Wait: let's just express each e_k as a linear combination of the m vectors ω (skip i)!
      -- We know e_k = ∑_j ω_inv k j * ω j = ω_inv k i0 * ω i0 + ∑_{i : Fin m} ω_inv k (skip i) * ω (skip i).
      -- Substituting ω i0 = ∑_{i : Fin m} (- c (skip i) / c i0) * ω (skip i) gives:
      -- e_k = ∑_{i : Fin m} D k i * ω (skip i), where D : Fin (m + 1) → Fin m → K!
      -- Then D has m + 1 rows in K^m, and D is linearly independent (because if ∑_k a_k D_{k,i} = 0 for all i,
      -- then a = ∑_k a_k e_k = ∑_i (∑_k a_k D_{k,i}) ω (skip i) = 0)!
      -- Contradicts `lin_indep_le_dim D` (which says m + 1 ≤ m)!
      let α (i : Fin m) : K := neg (mul (c (skip i)) (inv (c i0)))
      have h_split : ∀ (f : Fin (m + 1) → K),
          finSum (m + 1) f = add (f i0) (finSum m (fun i => f (skip i))) := by
        intro f
        clear α hci0 hc c hleft ω_inv hex_inv hI2_all hI2 I2 hmin hxy0 y0 x0 ω
        induction m with
        | zero =>
          have hi0' : i0 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by have := i0.isLt; dsimp; omega)
          subst hi0'; dsimp [finSum]; rw [zero_add, add_zero]
        | succ r ihr =>
          change add (finSum (r + 1) (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩))
              (f ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) =
            add (f i0) (finSum (r + 1) (fun i => f (skip i)))
          by_cases hlast : i0.val = r + 1
          · have hi0' : i0 = ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := Fin.ext hlast
            subst hi0'; rw [add_comm]; congr 1
            apply finSum_congr; intro i; dsimp [skip]; simp [i.isLt]
          · have hi0_lt : i0.val < r + 1 := by have := i0.isLt; omega
            have hrec := ihr ⟨i0.val, hi0_lt⟩ (fun x => f ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩)
            rw [hrec, add_assoc]; congr 1
            change add (finSum r _) (f ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) =
              add (finSum r (fun i => f (skip ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                  (f (skip ⟨r, Nat.lt_succ_self r⟩))
            have hskip_last : skip ⟨r, Nat.lt_succ_self r⟩ = ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := by
              dsimp [skip]; split
              · omega
              · rfl
            rw [← hskip_last]; congr 1
            apply finSum_congr; intro i; dsimp [skip]; split <;> rfl
      have hω_i0 : ∀ j : Fin (m + 1), ω i0 j = finSum m (fun i => mul (α i) (ω (skip i) j)) := by
        intro j
        have hcj := hc j
        rw [h_split] at hcj
        have h1 : mul (c i0) (ω i0 j) = neg (finSum m (fun i => mul (c (skip i)) (ω (skip i) j))) :=
          (neg_eq_of_add_eq_zero (by rw [add_comm]; exact hcj)).symm
        have h2 := congrArg (fun z => mul z (inv (c i0))) h1
        rw [mul_assoc, mul_comm (ω i0 j) (inv (c i0)), ← mul_assoc, mul_inv_cancel (c i0) hci0, one_mul] at h2
        rw [h2, neg_mul, ← finSum_mul_right]
        have hneg : ∀ (r : Nat) (g : Fin r → K), neg (finSum r g) = finSum r (fun i => neg (g i)) := by
          intro r g; induction r with
          | zero => dsimp [finSum]; exact neg_zero
          | succ r' ihr' =>
            dsimp [finSum]; rw [← ihr']
            apply neg_eq_of_add_eq_zero
            rw [add_assoc, ← add_assoc (g _) (neg _), add_comm (g _) (neg _),
                add_assoc, add_right_neg, add_zero, add_right_neg]
        rw [hneg]
        apply finSum_congr
        intro i; dsimp [α]
        rw [mul_assoc, mul_comm (ω (skip i) j) (inv (c i0)), ← mul_assoc, neg_mul]
      let D : Fin (m + 1) → Fin m → K := fun k i =>
        add (ω_inv k (skip i)) (mul (ω_inv k i0) (α i))
      have hD_span : ∀ k j : Fin (m + 1),
          finSum m (fun i => mul (D k i) (ω (skip i) j)) = if k = j then one else zero := by
        intro k j
        rw [← hleft k j, h_split, hω_i0 j, ← finSum_mul_left, add_comm, ← finSum_add]
        apply finSum_congr
        intro i; dsimp [D]; rw [right_distrib, mul_assoc]
      have hD_li : LinIndep D := by
        intro a ha j
        have h1 : finSum m (fun i => mul (finSum (m + 1) (fun k => mul (a k) (D k i))) (ω (skip i) j)) = zero :=
          finSum_eq_zero_of_all (fun i => by rw [ha i, zero_mul])
        have h2 : finSum m (fun i => mul (finSum (m + 1) (fun k => mul (a k) (D k i))) (ω (skip i) j)) =
            finSum (m + 1) (fun k => mul (a k) (finSum m (fun i => mul (D k i) (ω (skip i) j)))) := by
          rw [finSum_congr (fun i => (finSum_mul_right _ _).symm), finSum_swap]
          apply finSum_congr; intro k; rw [← finSum_mul_left]
          apply finSum_congr; intro i; rw [mul_assoc]
        rw [h2] at h1
        have h3 : finSum (m + 1) (fun k => mul (a k) (finSum m (fun i => mul (D k i) (ω (skip i) j)))) = a j := by
          rw [finSum_single j]
          · rw [hD_span j j]; simp [mul_one]
          · intro k hk; rw [hD_span k j]; simp [hk, mul_zero]
        rw [h3] at h1; exact h1
      have hle := lin_indep_le_dim D hD_li
      omega
  have hright : ∀ i k : Fin n, finSum n (fun j => mul (ω i j) (ω_inv j k)) = if i = k then one else zero := by
    intro i
    -- Let d k = (ω * ω_inv)_{i, k} - δ_{i, k}. Show ∑_k d k * ω k m = 0 for all m!
    let d : Fin n → K := fun k => sub (finSum n (fun j => mul (ω i j) (ω_inv j k))) (if i = k then one else zero)
    have hd : ∀ m : Fin n, finSum n (fun k => mul (d k) (ω k m)) = zero := by
      intro m
      have h1 : finSum n (fun k => mul (d k) (ω k m)) =
          add (finSum n (fun k => mul (finSum n (fun j => mul (ω i j) (ω_inv j k))) (ω k m)))
              (finSum n (fun k => neg (mul (if i = k then one else zero) (ω k m)))) := by
        rw [← finSum_add]
        apply finSum_congr; intro k; dsimp [d, sub]; rw [right_distrib, neg_mul]
      rw [h1]
      have hA : finSum n (fun k => mul (finSum n (fun j => mul (ω i j) (ω_inv j k))) (ω k m)) = ω i m := by
        rw [finSum_congr (fun k => (finSum_mul_right _ _).symm), finSum_swap]
        have hinner : ∀ j, finSum n (fun k => mul (mul (ω i j) (ω_inv j k)) (ω k m)) =
            mul (ω i j) (if j = m then one else zero) := by
          intro j
          rw [finSum_congr (fun k => mul_assoc _ _ _), finSum_mul_left, hleft j m]
        rw [finSum_congr hinner, finSum_single m]
        · simp [mul_one]
        · intro j hj; simp [hj, mul_zero]
      have hB : finSum n (fun k => neg (mul (if i = k then one else zero) (ω k m))) = neg (ω i m) := by
        rw [finSum_single i]
        · simp [one_mul]
        · intro k hk; simp [Ne.symm hk, zero_mul, neg_zero]
      rw [hA, hB, add_right_neg]
    intro k
    exact eq_of_sub_eq_zero (hrows_li d hd k)
  refine ⟨⟨ω_inv, hright, hleft⟩, ?_⟩
  -- 2. Strongly connected: for each u, I_u = {x : ∀ v, x v ≠ 0 → DirPath (edgeOf ω) u v} is a nonzero ideal!
  intro u v
  let Iu : (Fin n → K) → Prop := fun x => ∀ w : Fin n, x w ≠ zero → DirPath (edgeOf ω) u w
  have hIu : IsIdeal ω Iu := {
    zero_mem := fun _ h => False.elim (h rfl)
    add_mem := fun x y hx hy w hw => by
      by_cases hxw : x w = zero
      · rw [vecAdd, hxw, zero_add] at hw; exact hy w hw
      · exact hx w hxw
    smul_mem := fun c x hx w hw => by
      apply hx w; intro hxw; dsimp [vecSmul] at hw; rw [hxw, mul_zero] at hw; exact hw rfl
    mul_mem := fun x y hx w hw => by
      dsimp [evoMul] at hw
      have hex : ∃ i : Fin n, mul (mul (x i) (y i)) (ω i w) ≠ zero := by
        apply Classical.byContradiction; intro h
        apply hw; apply finSum_eq_zero_of_all
        intro i; exact Classical.byContradiction (fun hne => h ⟨i, hne⟩)
      obtain ⟨i, hi⟩ := hex
      have hxi : x i ≠ zero := fun h => hi (by rw [h, zero_mul, zero_mul])
      have hωiw : ω i w ≠ zero := fun h => hi (by rw [h, mul_zero])
      exact DirPath.trans (hx i hxi) (DirPath.step hωiw (DirPath.nil w))
  }
  have hIu_all : ∀ x, Iu x := by
    match hmin Iu hIu with
    | Or.inl hzero =>
      exfalso
      have hu_mem : Iu (stdBasis u) := fun w hw => by
        dsimp [stdBasis] at hw
        by_cases hwu : w = u
        · subst hwu; exact DirPath.nil w
        · simp [hwu] at hw
      have h0 := congrFun (hzero (stdBasis u) hu_mem) u
      dsimp [stdBasis, vecZero] at h0
      simp only [↓reduceIte] at h0
      exact zero_ne_one h0.symm
    | Or.inr hall => exact hall
  have hv_mem := hIu_all (stdBasis v) v
  dsimp [stdBasis] at hv_mem
  simp only [↓reduceIte] at hv_mem
  exact hv_mem (fun h => zero_ne_one h.symm)

/-- Converse of Theorem `thm:frag`: if `n ≥ 1`, `IsPerfect ω`, and `StronglyConnected (edgeOf ω)`,
    then `IsSimpleAlgebra ω`. -/
theorem perfect_and_sc_implies_simple {n : Nat} (hn : 1 ≤ n) {ω : Fin n → Fin n → K}
    (hperf : IsPerfect ω) (hsc : StronglyConnected (edgeOf ω)) : IsSimpleAlgebra ω := by
  constructor
  · -- A^2 ≠ 0: pick i0 = 0, ω 0 has a nonzero entry
    let i0 : Fin n := ⟨0, hn⟩
    obtain ⟨j0, hj0⟩ := row_nonzero_of_perfect hperf i0
    refine ⟨stdBasis i0, stdBasis i0, fun h => ?_⟩
    have hj := congrFun h j0
    rw [evoMul_stdBasis_self] at hj
    exact hj0 hj
  · intro I hI
    by_cases hzero : ∀ x, I x → x = vecZero n
    · exact Or.inl hzero
    · right
      have hex : ∃ x, I x ∧ x ≠ vecZero n :=
        Classical.byContradiction (fun h => hzero (fun x hx => Classical.byContradiction (fun hne => h ⟨x, hx, hne⟩)))
      obtain ⟨x, hxI, hxne⟩ := hex
      have hex_i : ∃ i : Fin n, x i ≠ zero :=
        Classical.byContradiction (fun h => hxne (funext (fun i => Classical.byContradiction (fun hne => h ⟨i, hne⟩))))
      obtain ⟨i0, hi0⟩ := hex_i
      -- x * e_{i0} = x_{i0} * ω i0 ∈ I, so ω i0 ∈ I!
      have hωi0 : I (ω i0) := by
        have hmul := hI.mul_mem x (stdBasis i0) hxI
        have heq : evoMul ω x (stdBasis i0) = vecSmul (x i0) (ω i0) := by
          funext j; dsimp [evoMul, stdBasis, vecSmul]
          rw [finSum_single i0]
          · simp [mul_one]
          · intro m hm; simp [hm, mul_zero, zero_mul]
        rw [heq] at hmul
        have hsmul := hI.smul_mem (inv (x i0)) _ hmul
        have heq2 : vecSmul (inv (x i0)) (vecSmul (x i0) (ω i0)) = ω i0 := by
          funext j; dsimp [vecSmul]; rw [← mul_assoc, inv_mul_cancel hi0, one_mul]
        rw [heq2] at hsmul; exact hsmul
      -- Propagate along directed paths: if I (ω u) and edgeOf ω u v, then I (ω v)!
      have hprop : ∀ {u v : Fin n}, DirPath (edgeOf ω) u v → I (ω u) → I (ω v) := by
        intro u v p
        induction p with
        | nil _ => intro h; exact h
        | @step a b c hab _ ih =>
          intro ha
          apply ih
          have hmul := hI.mul_mem (ω a) (stdBasis b) ha
          have heq : evoMul ω (ω a) (stdBasis b) = vecSmul (ω a b) (ω b) := by
            funext j; dsimp [evoMul, stdBasis, vecSmul]
            rw [finSum_single b]
            · simp [mul_one]
            · intro m hm; simp [hm, mul_zero, zero_mul]
          rw [heq] at hmul
          have hsmul := hI.smul_mem (inv (ω a b)) _ hmul
          have heq2 : vecSmul (inv (ω a b)) (vecSmul (ω a b) (ω b)) = ω b := by
            funext j; dsimp [vecSmul]; rw [← mul_assoc, inv_mul_cancel hab, one_mul]
          rw [heq2] at hsmul; exact hsmul
      have hall_rows : ∀ v : Fin n, I (ω v) := fun v => hprop (hsc i0 v) hωi0
      -- Since ω is invertible, every vector z = vecLinComb (z * ω_inv) ω ∈ I!
      obtain ⟨ω_inv, _, hleft⟩ := hperf
      intro z
      have hz_eq : z = vecLinComb (fun j => finSum n (fun k => mul (z k) (ω_inv k j))) ω := by
        funext m; dsimp [vecLinComb]
        rw [finSum_congr (fun j => (finSum_mul_right _ _).symm), finSum_swap]
        have hinner : ∀ k, finSum n (fun j => mul (mul (z k) (ω_inv k j)) (ω j m)) =
            mul (z k) (if k = m then one else zero) := by
          intro k; rw [finSum_congr (fun j => mul_assoc _ _ _), finSum_mul_left, hleft k m]
        rw [finSum_congr hinner, finSum_single m]
        · simp [mul_one]
        · intro k hk; simp [hk, mul_zero]
      rw [hz_eq]
      exact ideal_linComb_mem hI _ ω hall_rows

/-! ### Automorphisms of Evolution Algebras and Monomiality -/

structure EvoAut {n : Nat} (ω : Fin n → Fin n → K) where
  toFun : (Fin n → K) → (Fin n → K)
  invFun : (Fin n → K) → (Fin n → K)
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_add : ∀ x y, toFun (vecAdd x y) = vecAdd (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (vecSmul c x) = vecSmul c (toFun x)
  map_mul : ∀ x y, toFun (evoMul ω x y) = evoMul ω (toFun x) (toFun y)

theorem EvoAut.ext {n : Nat} {ω : Fin n → Fin n → K} {φ ψ : EvoAut ω}
    (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ with | mk f fi fl fr fa fs fm =>
  cases ψ with | mk g gi gl gr ga gs gm =>
  dsimp at h; subst h
  have hinv : fi = gi := by
    funext x
    have := congrArg fi (gr x)
    rw [fl] at this
    exact this.symm
  subst hinv; rfl

theorem EvoAut.map_zero {n : Nat} {ω : Fin n → Fin n → K} (φ : EvoAut ω) :
    φ.toFun (vecZero n) = vecZero n := by
  have h : vecZero (K := K) n = vecSmul (zero : K) (vecZero (K := K) n) := by
    funext i; dsimp [vecZero, vecSmul]; exact (zero_mul (zero : K)).symm
  rw [h, φ.map_smul]
  funext i; dsimp [vecZero, vecSmul]; rw [zero_mul, zero_mul]

theorem EvoAut.map_linComb {n m : Nat} {ω : Fin n → Fin n → K} (φ : EvoAut ω)
    (c : Fin m → K) (v : Fin m → Fin n → K) :
    φ.toFun (vecLinComb c v) = vecLinComb c (fun i => φ.toFun (v i)) := by
  induction m with
  | zero =>
    have h1 : vecLinComb c v = vecZero n := by funext j; rfl
    have h2 : vecLinComb c (fun i => φ.toFun (v i)) = vecZero n := by funext j; rfl
    rw [h1, h2, φ.map_zero]
  | succ k ih =>
    have h1 : vecLinComb c v =
        vecAdd (vecLinComb (fun i : Fin k => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                           (fun i : Fin k => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
               (vecSmul (c ⟨k, Nat.lt_succ_self k⟩) (v ⟨k, Nat.lt_succ_self k⟩)) := by funext j; rfl
    rw [h1, φ.map_add, φ.map_smul, ih]
    funext j; rfl

theorem EvoAut.eq_of_stdBasis {n : Nat} {ω : Fin n → Fin n → K} {φ ψ : EvoAut ω}
    (h : ∀ i : Fin n, φ.toFun (stdBasis i) = ψ.toFun (stdBasis i)) : φ = ψ := by
  apply EvoAut.ext
  funext x
  rw [vec_eq_linComb_stdBasis x, φ.map_linComb, ψ.map_linComb]
  funext j; dsimp [vecLinComb]
  apply finSum_congr; intro i; rw [h i]

/-- Graph automorphisms of a digraph. -/
def GraphAut {n : Nat} (edge : Fin n → Fin n → Prop) : Type :=
  {σ : Fin n → Fin n // Bijective σ ∧ ∀ i j : Fin n, edge i j ↔ edge (σ i) (σ j)}

/-- Diagonal automorphisms of a digraph over `K`: `t_i ≠ 0` and `t_j = t_i^2` for every arrow `i → j`. -/
def DiagAut {n : Nat} (K : Type) [KField K] (edge : Fin n → Fin n → Prop) : Type :=
  {t : Fin n → K // (∀ i, t i ≠ zero) ∧ ∀ i j : Fin n, edge i j → t j = npow (t i) 2}

/-- Elduque–Labra Monomiality Theorem (proved from first principles):
    every automorphism `φ` of a perfect evolution algebra `ω` is monomial,
    inducing a graph automorphism `σ` and nonzero scalars `t_i` with `t_i^2 ω_{σ i, σ j} = t_j ω_{i, j}`. -/
theorem monomial_of_aut {n : Nat} {ω : Fin n → Fin n → K} (hperf : IsPerfect ω) (φ : EvoAut ω) :
    ∃ (σ : GraphAut (edgeOf ω)) (t : Fin n → K),
      (∀ i, t i ≠ zero) ∧
      (∀ i, φ.toFun (stdBasis i) = vecSmul (t i) (stdBasis (σ.val i))) ∧
      (∀ i j, mul (npow (t i) 2) (ω (σ.val i) (σ.val j)) = mul (t j) (ω i j)) := by
  let C : Fin n → Fin n → K := fun i k => φ.toFun (stdBasis i) k
  -- Step 1: For i ≠ j and every k, C i k * C j k = 0
  have hcol : ∀ i j k : Fin n, i ≠ j → mul (C i k) (C j k) = zero := by
    intro i j k hij
    have hmul := φ.map_mul (stdBasis i) (stdBasis j)
    rw [evoMul_stdBasis_ne ω hij, φ.map_zero] at hmul
    -- hmul : vecZero n = evoMul ω (φ e_i) (φ e_j), i.e. ∀ m, ∑_k (C i k * C j k) * ω k m = 0
    have hlin : ∀ m : Fin n, finSum n (fun r => mul (mul (C i r) (C j r)) (ω r m)) = zero := by
      intro m
      have hm := congrFun hmul m
      exact hm.symm
    exact rows_linIndep_of_perfect hperf (fun r => mul (C i r) (C j r)) hlin k
  -- Step 2: Every row i of C is nonzero (since φ is injective and e_i ≠ 0)
  have hrow_ne : ∀ i : Fin n, ∃ k : Fin n, C i k ≠ zero := by
    intro i
    apply Classical.byContradiction
    intro hall
    have hzero : φ.toFun (stdBasis i) = vecZero n :=
      funext (fun k => Classical.byContradiction (fun hne => hall ⟨k, hne⟩))
    have h1 := congrArg φ.invFun hzero
    rw [φ.left_inv] at h1
    have hinv0 : φ.invFun (vecZero n) = vecZero n := by
      have := congrArg φ.invFun φ.map_zero
      rw [φ.left_inv] at this; exact this.symm
    rw [hinv0] at h1
    have hi := congrFun h1 i
    dsimp [stdBasis, vecZero] at hi
    simp only [↓reduceIte] at hi
    exact zero_ne_one hi.symm
  -- Step 3: Every column k has AT LEAST one nonzero entry (since φ is surjective!).
  have hcol_ne : ∀ k : Fin n, ∃ i : Fin n, C i k ≠ zero := by
    intro k
    apply Classical.byContradiction
    intro hall
    let x := φ.invFun (stdBasis k)
    have hx := φ.right_inv (stdBasis k)
    have hx' : φ.toFun x = vecLinComb x (fun i => φ.toFun (stdBasis i)) := by
      have hxb := vec_eq_linComb_stdBasis x
      have h2 := congrArg φ.toFun hxb
      rw [φ.map_linComb] at h2
      exact h2
    rw [hx'] at hx
    have hk := congrFun hx k
    dsimp [stdBasis, vecLinComb] at hk
    simp only [↓reduceIte] at hk
    have h0 : finSum n (fun i => mul (x i) (C i k)) = zero := by
      apply finSum_eq_zero_of_all
      intro i
      have hik : C i k = zero := Classical.byContradiction (fun hne => hall ⟨i, hne⟩)
      rw [hik, mul_zero]
    rw [h0] at hk
    exact zero_ne_one hk
  -- Now define τ : Fin n → Fin n mapping each column k to its UNIQUE nonzero row i!
  let τ : Fin n → Fin n := fun k => Classical.choose (hcol_ne k)
  have hτ_ne : ∀ k : Fin n, C (τ k) k ≠ zero := fun k => Classical.choose_spec (hcol_ne k)
  have hτ_uniq : ∀ i k : Fin n, C i k ≠ zero → i = τ k := by
    intro i k hik
    apply Classical.byContradiction
    intro hne
    have h0 := hcol i (τ k) k hne
    match mul_eq_zero h0 with
    | Or.inl h1 => exact hik h1
    | Or.inr h2 => exact hτ_ne k h2
  -- τ is surjective (by hrow_ne: for each i, pick k with C i k ≠ 0, then τ k = i)!
  have hτ_surj : Function.Surjective τ := by
    intro i
    obtain ⟨k, hik⟩ := hrow_ne i
    exact ⟨k, (hτ_uniq i k hik).symm⟩
  -- Since τ : Fin n → Fin n is surjective, pick a right inverse σ : Fin n → Fin n (so τ (σ i) = i)!
  let σ : Fin n → Fin n := fun i => Classical.choose (hτ_surj i)
  have hτσ : ∀ i : Fin n, τ (σ i) = i := fun i => Classical.choose_spec (hτ_surj i)
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    have := congrArg τ hij
    rw [hτσ i, hτσ j] at this; exact this
  have hσ_surj : Function.Surjective σ := fin_inj_surj σ hσ_inj
  -- Then for every i, k: C i k ≠ 0 ↔ k = σ i!
  have hστ : ∀ k : Fin n, σ (τ k) = k := by
    intro k
    obtain ⟨i, hi⟩ := hσ_surj k
    rw [← hi, hτσ i]
  have hC_zero : ∀ i k : Fin n, k ≠ σ i → C i k = zero := by
    intro i k hne
    apply Classical.byContradiction
    intro hnz
    have h1 := hτ_uniq i k hnz
    have h2 := congrArg σ h1
    rw [hστ k] at h2
    exact hne h2.symm
  -- Let t i = C i (σ i) ≠ 0
  let t : Fin n → K := fun i => C i (σ i)
  have ht_ne : ∀ i : Fin n, t i ≠ zero := by
    intro i; dsimp [t]
    have := hτ_ne (σ i)
    rw [hτσ i] at this; exact this
  have hφ_basis : ∀ i : Fin n, φ.toFun (stdBasis i) = vecSmul (t i) (stdBasis (σ i)) := by
    intro i; funext k
    dsimp [vecSmul, stdBasis]
    by_cases hk : k = σ i
    · subst hk; simp only [↓reduceIte, mul_one]; rfl
    · simp only [hk, ↓reduceIte, mul_zero]; exact hC_zero i k hk
  -- Now compare φ(e_i^2) = φ(e_i)^2!
  have hrel : ∀ i j : Fin n, mul (npow (t i) 2) (ω (σ i) (σ j)) = mul (t j) (ω i j) := by
    intro i j
    have hmul := φ.map_mul (stdBasis i) (stdBasis i)
    rw [evoMul_stdBasis_self, hφ_basis i] at hmul
    -- LHS: φ(ω i) = φ(∑_r ω i r e_r) = ∑_r ω i r * t r * e_{σ r}
    have hLHS : φ.toFun (ω i) (σ j) = mul (t j) (ω i j) := by
      have hlin := congrArg φ.toFun (vec_eq_linComb_stdBasis (ω i))
      rw [φ.map_linComb] at hlin
      rw [hlin]
      dsimp [vecLinComb]
      rw [finSum_single j]
      · rw [hφ_basis j]; dsimp [vecSmul, stdBasis]; simp only [↓reduceIte, mul_one]; exact mul_comm _ _
      · intro r hr; rw [hφ_basis r]; dsimp [vecSmul, stdBasis]
        have hne : σ j ≠ σ r := fun h => hr (hσ_inj h).symm
        simp [hne, mul_zero]
    -- RHS: evoMul ω (t i • e_{σ i}) (t i • e_{σ i}) (σ j) = (t i)^2 * ω (σ i) (σ j)
    have hRHS : evoMul ω (vecSmul (t i) (stdBasis (σ i))) (vecSmul (t i) (stdBasis (σ i))) (σ j) =
        mul (npow (t i) 2) (ω (σ i) (σ j)) := by
      dsimp [evoMul, vecSmul, stdBasis]
      rw [finSum_single (σ i)]
      · simp [mul_one, npow, one_mul]
      · intro r hr; simp [hr, mul_zero, zero_mul]
    have hcmp := congrFun hmul (σ j)
    rw [hLHS, hRHS] at hcmp
    exact hcmp.symm
  -- Hence σ ∈ GraphAut (edgeOf ω)!
  have hσ_graph : ∀ i j : Fin n, edgeOf ω i j ↔ edgeOf ω (σ i) (σ j) := by
    intro i j
    have h := hrel i j
    constructor
    · intro hij h0
      rw [h0, mul_zero] at h
      exact mul_ne_zero (ht_ne j) hij h.symm
    · intro hσij h0
      rw [h0, mul_zero] at h
      exact mul_ne_zero (npow_ne_zero (ht_ne i) 2) hσij h
  exact ⟨⟨σ, ⟨hσ_inj, hσ_surj⟩, hσ_graph⟩, t, ht_ne, hφ_basis, hrel⟩

/-- Upper bound factorization: `|EvoAut ω| ≤ |GraphAut (edgeOf ω)| * |DiagAut K (edgeOf ω)|`. -/
theorem evoAut_cardLe_mul {n A B : Nat} {ω : Fin n → Fin n → K} (hperf : IsPerfect ω)
    (hG : CardLe (GraphAut (edgeOf ω)) A) (hD : CardLe (DiagAut K (edgeOf ω)) B) :
    CardLe (EvoAut ω) (A * B) := by
  -- Extract canonical (σ_φ, t_φ) for each φ
  let σOf (φ : EvoAut ω) : GraphAut (edgeOf ω) := Classical.choose (monomial_of_aut hperf φ)
  let tOf (φ : EvoAut ω) : Fin n → K := Classical.choose (Classical.choose_spec (monomial_of_aut hperf φ))
  have hspec (φ : EvoAut ω) := Classical.choose_spec (Classical.choose_spec (monomial_of_aut hperf φ))
  -- For each σ in the image of σOf, pick a representative φ_σ with σOf φ_σ = σ
  let repAut (σ : GraphAut (edgeOf ω)) (h : ∃ φ : EvoAut ω, σOf φ = σ) : EvoAut ω :=
    Classical.choose h
  have hrep (σ : GraphAut (edgeOf ω)) (h : ∃ φ : EvoAut ω, σOf φ = σ) : σOf (repAut σ h) = σ :=
    Classical.choose_spec h
  -- Map φ ↦ (σOf φ, ratio tOf φ / tOf (repAut (σOf φ)))
  let encode : EvoAut ω → GraphAut (edgeOf ω) × DiagAut K (edgeOf ω) := fun φ =>
    let σ := σOf φ
    let φ0 := repAut σ ⟨φ, rfl⟩
    let d : Fin n → K := fun i => mul (tOf φ i) (inv (tOf φ0 i))
    have hd_ne : ∀ i, d i ≠ zero := fun i =>
      mul_ne_zero ((hspec φ).1 i) (inv_ne_zero ((hspec φ0).1 i))
    have hd_rel : ∀ i j, edgeOf ω i j → d j = npow (d i) 2 := by
      intro i j hij
      have h1 := (hspec φ).2.2 i j
      have h2 := (hspec φ0).2.2 i j
      have hσeq : (σOf φ0).val = σ.val := congrArg Subtype.val (hrep σ ⟨φ, rfl⟩)
      have hσi : (σOf φ0).val i = σ.val i := congrFun hσeq i
      have hσj : (σOf φ0).val j = σ.val j := congrFun hσeq j
      rw [hσi, hσj] at h2
      -- h1: (tOf φ i)^2 * ω(σ i, σ j) = tOf φ j * ω(i, j)
      -- h2: (tOf φ0 i)^2 * ω(σ i, σ j) = tOf φ0 j * ω(i, j)
      -- Multiply h1 by (inv (tOf φ0 i))^2 * inv (tOf φ0 j)...
      -- Simpler: show d j * (tOf φ0 j * ω i j) = (d i)^2 * (tOf φ0 j * ω i j)!
      have hLHS : mul (d j) (mul (tOf φ0 j) (ω i j)) = mul (tOf φ j) (ω i j) := by
        dsimp [d]
        rw [← mul_assoc, mul_assoc (tOf φ j), inv_mul_cancel ((hspec φ0).1 j), mul_one]
      have hRHS : mul (npow (d i) 2) (mul (tOf φ0 j) (ω i j)) = mul (npow (tOf φ i) 2) (ω (σ.val i) (σ.val j)) := by
        rw [← h2]
        dsimp [d]
        rw [mul_npow, ← mul_assoc, mul_assoc (npow (tOf φ i) 2), ← mul_npow,
            inv_mul_cancel ((hspec φ0).1 i), one_npow, mul_one]
      have heq : mul (sub (d j) (npow (d i) 2)) (mul (tOf φ0 j) (ω i j)) = zero := by
        dsimp [sub]
        rw [right_distrib, neg_mul, hLHS, hRHS, h1, add_right_neg]
      match mul_eq_zero heq with
      | Or.inl hsub => exact eq_of_sub_eq_zero hsub
      | Or.inr h0 => exact False.elim (mul_ne_zero ((hspec φ0).1 j) hij h0)
    (σ, ⟨d, hd_ne, hd_rel⟩)
  refine cardLe_of_inj encode ?_ (cardLe_prod hG hD)
  intro φ ψ hfg
  have hσ : σOf φ = σOf ψ := congrArg Prod.fst hfg
  have hd : (encode φ).2.val = (encode ψ).2.val := congrArg (fun p => p.2.val) hfg
  apply EvoAut.eq_of_stdBasis
  intro i
  rw [(hspec φ).2.1 i, (hspec ψ).2.1 i]
  have hσv : (σOf φ).val i = (σOf ψ).val i := congrFun (congrArg Subtype.val hσ) i
  rw [hσv]
  -- Show tOf φ i = tOf ψ i from d_φ i = d_ψ i (since repAut (σOf φ) = repAut (σOf ψ))
  have hdi := congrFun hd i
  dsimp [encode] at hdi
  have hrep_congr : ∀ {σ₁ σ₂ : GraphAut (edgeOf ω)} (heq : σ₁ = σ₂)
      (h1 : ∃ φ : EvoAut ω, σOf φ = σ₁) (h2 : ∃ φ : EvoAut ω, σOf φ = σ₂),
      repAut σ₁ h1 = repAut σ₂ h2 := by
    intro σ₁ σ₂ heq h1 h2; subst heq; rfl
  have hrep_eq : repAut (σOf φ) ⟨φ, rfl⟩ = repAut (σOf ψ) ⟨ψ, rfl⟩ :=
    hrep_congr hσ ⟨φ, rfl⟩ ⟨ψ, rfl⟩
  rw [hrep_eq] at hdi
  have ht0 := (hspec (repAut (σOf ψ) ⟨ψ, rfl⟩)).1 i
  have hmul := congrArg (fun z => mul z (tOf (repAut (σOf ψ) ⟨ψ, rfl⟩) i)) hdi
  rw [mul_assoc, mul_assoc, inv_mul_cancel ht0, mul_one, mul_one] at hmul
  exact congrArg (fun c => vecSmul c (stdBasis ((σOf ψ).val i))) hmul

/-! ## Section 5: Indecomposable (Weakly Connected) Bound and Conjecture 4 Upper Bound -/

/-- Undirected walks in a digraph, recording forward and backward edges. -/
inductive Walk {n : Nat} (edge : Fin n → Fin n → Prop) : Fin n → Fin n → Type where
  | nil (u : Fin n) : Walk edge u u
  | fwd {u v w : Fin n} : edge u v → Walk edge v w → Walk edge u w
  | bwd {u v w : Fin n} : edge v u → Walk edge v w → Walk edge u w

def Walk.fwdCount {n : Nat} {edge : Fin n → Fin n → Prop} {u v : Fin n} : Walk edge u v → Nat
  | Walk.nil _ => 0
  | Walk.fwd _ p => p.fwdCount + 1
  | Walk.bwd _ p => p.fwdCount

def Walk.bwdCount {n : Nat} {edge : Fin n → Fin n → Prop} {u v : Fin n} : Walk edge u v → Nat
  | Walk.nil _ => 0
  | Walk.fwd _ p => p.bwdCount
  | Walk.bwd _ p => p.bwdCount + 1

def Walk.netWeight {n : Nat} {edge : Fin n → Fin n → Prop} {u v : Fin n} (p : Walk edge u v) : Int :=
  (p.fwdCount : Int) - (p.bwdCount : Int)

def Walk.append {n : Nat} {edge : Fin n → Fin n → Prop} {u v w : Fin n} :
    Walk edge u v → Walk edge v w → Walk edge u w
  | Walk.nil _, q => q
  | Walk.fwd e p, q => Walk.fwd e (p.append q)
  | Walk.bwd e p, q => Walk.bwd e (p.append q)

theorem Walk.append_fwdCount {n : Nat} {edge : Fin n → Fin n → Prop} {u v w : Fin n}
    (p : Walk edge u v) (q : Walk edge v w) : (p.append q).fwdCount = p.fwdCount + q.fwdCount := by
  induction p with
  | nil _ => simp [Walk.append, Walk.fwdCount]
  | fwd _ _ ih => simp [Walk.append, Walk.fwdCount, ih]; omega
  | bwd _ _ ih => simp [Walk.append, Walk.fwdCount, ih]

theorem Walk.append_bwdCount {n : Nat} {edge : Fin n → Fin n → Prop} {u v w : Fin n}
    (p : Walk edge u v) (q : Walk edge v w) : (p.append q).bwdCount = p.bwdCount + q.bwdCount := by
  induction p with
  | nil _ => simp [Walk.append, Walk.bwdCount]
  | fwd _ _ ih => simp [Walk.append, Walk.bwdCount, ih]
  | bwd _ _ ih => simp [Walk.append, Walk.bwdCount, ih]; omega

theorem Walk.append_netWeight {n : Nat} {edge : Fin n → Fin n → Prop} {u v w : Fin n}
    (p : Walk edge u v) (q : Walk edge v w) :
    (p.append q).netWeight = p.netWeight + q.netWeight := by
  dsimp [Walk.netWeight]
  rw [Walk.append_fwdCount, Walk.append_bwdCount]
  omega

def Walk.reverse {n : Nat} {edge : Fin n → Fin n → Prop} {u v : Fin n} :
    Walk edge u v → Walk edge v u
  | Walk.nil u => Walk.nil u
  | Walk.fwd e p => p.reverse.append (Walk.bwd e (Walk.nil _))
  | Walk.bwd e p => p.reverse.append (Walk.fwd e (Walk.nil _))

theorem Walk.reverse_fwdCount {n : Nat} {edge : Fin n → Fin n → Prop} {u v : Fin n}
    (p : Walk edge u v) : p.reverse.fwdCount = p.bwdCount := by
  induction p with
  | nil _ => rfl
  | fwd _ _ ih => rw [Walk.reverse, Walk.append_fwdCount, ih]; rfl
  | bwd _ _ ih => rw [Walk.reverse, Walk.append_fwdCount, ih]; rfl

theorem Walk.reverse_bwdCount {n : Nat} {edge : Fin n → Fin n → Prop} {u v : Fin n}
    (p : Walk edge u v) : p.reverse.bwdCount = p.fwdCount := by
  induction p with
  | nil _ => rfl
  | fwd _ _ ih => rw [Walk.reverse, Walk.append_bwdCount, ih]; rfl
  | bwd _ _ ih => rw [Walk.reverse, Walk.append_bwdCount, ih]; rfl

theorem Walk.reverse_netWeight {n : Nat} {edge : Fin n → Fin n → Prop} {u v : Fin n}
    (p : Walk edge u v) : p.reverse.netWeight = - p.netWeight := by
  dsimp [Walk.netWeight]
  rw [Walk.reverse_fwdCount, Walk.reverse_bwdCount]
  omega

def Walk.map {n : Nat} {edge : Fin n → Fin n → Prop} (σ : GraphAut edge) {u v : Fin n} :
    Walk edge u v → Walk edge (σ.val u) (σ.val v)
  | Walk.nil u => Walk.nil (σ.val u)
  | Walk.fwd e p => Walk.fwd ((σ.property.2 _ _).mp e) (p.map σ)
  | Walk.bwd e p => Walk.bwd ((σ.property.2 _ _).mp e) (p.map σ)

theorem Walk.map_fwdCount {n : Nat} {edge : Fin n → Fin n → Prop} (σ : GraphAut edge)
    {u v : Fin n} (p : Walk edge u v) : (p.map σ).fwdCount = p.fwdCount := by
  induction p with
  | nil _ => rfl
  | fwd _ _ ih => simp [Walk.map, Walk.fwdCount, ih]
  | bwd _ _ ih => simp [Walk.map, Walk.fwdCount, ih]

theorem Walk.map_bwdCount {n : Nat} {edge : Fin n → Fin n → Prop} (σ : GraphAut edge)
    {u v : Fin n} (p : Walk edge u v) : (p.map σ).bwdCount = p.bwdCount := by
  induction p with
  | nil _ => rfl
  | fwd _ _ ih => simp [Walk.map, Walk.bwdCount, ih]
  | bwd _ _ ih => simp [Walk.map, Walk.bwdCount, ih]

theorem Walk.map_netWeight {n : Nat} {edge : Fin n → Fin n → Prop} (σ : GraphAut edge)
    {u v : Fin n} (p : Walk edge u v) : (p.map σ).netWeight = p.netWeight := by
  dsimp [Walk.netWeight]
  rw [Walk.map_fwdCount, Walk.map_bwdCount]

/-- Key diagonal identity along any undirected walk:
    `(t v)^(2^bwdCount) = (t u)^(2^fwdCount)`. -/
theorem Walk.diag_rel {n : Nat} {edge : Fin n → Fin n → Prop} (t : DiagAut K edge)
    {u v : Fin n} (p : Walk edge u v) :
    npow (t.val v) (2 ^ p.bwdCount) = npow (t.val u) (2 ^ p.fwdCount) := by
  induction p with
  | nil _ => rfl
  | @fwd a b c e q ih =>
    dsimp [Walk.fwdCount, Walk.bwdCount]
    rw [ih, t.property.2 a b e, ← npow_mul, Nat.mul_comm, ← Nat.pow_succ]
  | @bwd a b c e q ih =>
    dsimp [Walk.fwdCount, Walk.bwdCount]
    rw [Nat.pow_succ, npow_mul, ih, ← npow_mul, Nat.mul_comm, npow_mul, ← t.property.2 b a e]

def WeaklyConnected {n : Nat} (edge : Fin n → Fin n → Prop) : Prop :=
  ∀ u v : Fin n, Nonempty (Walk edge u v)

theorem weaklyConnected_of_stronglyConnected {n : Nat} {edge : Fin n → Fin n → Prop}
    (hsc : StronglyConnected edge) : WeaklyConnected edge := by
  intro u v
  have aux : ∀ {a b : Fin n}, DirPath edge a b → Nonempty (Walk edge a b) := by
    intro a b p
    induction p with
    | nil a => exact ⟨Walk.nil a⟩
    | step e _ ih => obtain ⟨w⟩ := ih; exact ⟨Walk.fwd e w⟩
  exact aux (hsc u v)

/-- Pigeonhole on a sequence of `n + 1` vertices in `Fin n` yields a repeated vertex. -/
theorem fin_seq_repeat {n : Nat} (seq : Fin (n + 1) → Fin n) :
    ∃ a b : Fin (n + 1), a.val < b.val ∧ seq a = seq b := by
  apply Classical.byContradiction
  intro hno
  have hinj : Function.Injective seq := by
    intro a b hab
    by_cases hlt : a.val < b.val
    · exact False.elim (hno ⟨a, b, hlt, hab⟩)
    · by_cases hgt : b.val < a.val
      · exact False.elim (hno ⟨b, a, hgt, hab.symm⟩)
      · exact Fin.ext (by omega)
  have hle := fin_inj_le seq hinj
  omega

/-- Helper: iterating a function `f : α → α` `k` times. -/
def iterStep {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterStep f k (f x)

theorem iterStep_add {α : Type} (f : α → α) (r s : Nat) (x : α) :
    iterStep f (r + s) x = iterStep f s (iterStep f r x) := by
  induction r generalizing x with
  | zero => simp [iterStep]
  | succ r' ih =>
    rw [Nat.succ_add]
    change iterStep f (r' + s) (f x) = iterStep f s (iterStep f r' (f x))
    exact ih (f x)

/-- Every vertex in a digraph where all vertices have out-degree ≥ 1 can reach a directed cycle. -/
theorem exists_pos_closed_walk {n : Nat} {edge : Fin n → Fin n → Prop}
    (hwc : WeaklyConnected edge) (hout : ∀ u : Fin n, ∃ v : Fin n, edge u v) (v0 : Fin n) :
    ∃ (L : Nat) (p : Walk edge v0 v0), 1 ≤ L ∧ p.netWeight = (L : Int) := by
  let next (u : Fin n) : Fin n := Classical.choose (hout u)
  have hnext (u : Fin n) : edge u (next u) := Classical.choose_spec (hout u)
  have hwalk : ∀ (k : Nat) (u : Fin n),
      ∃ p : Walk edge u (iterStep next k u), p.fwdCount = k ∧ p.bwdCount = 0 := by
    intro k
    induction k with
    | zero => intro u; exact ⟨Walk.nil u, rfl, rfl⟩
    | succ k' ih =>
      intro u
      obtain ⟨q, hf, hb⟩ := ih (next u)
      exact ⟨Walk.fwd (hnext u) q, congrArg Nat.succ hf, hb⟩
  obtain ⟨a, b, hab, heq⟩ := fin_seq_repeat (fun i : Fin (n + 1) => iterStep next i.val v0)
  let u := iterStep next a.val v0
  let L := b.val - a.val
  have hL : 1 ≤ L := by omega
  have hba : a.val + L = b.val := by omega
  have hcyc_end : iterStep next L u = u := by
    dsimp [u]; rw [← iterStep_add next a.val L v0, hba]; exact heq.symm
  obtain ⟨cyc, hcf, hcb⟩ := hwalk L u
  have hcast : ∀ {w : Fin n} (h : w = u) (q : Walk edge u w),
      ∃ q' : Walk edge u u, q'.netWeight = q.netWeight := by
    intro w h q; subst h; exact ⟨q, rfl⟩
  obtain ⟨cyc', hcyc_w'⟩ := hcast hcyc_end cyc
  have hcyc_w : cyc'.netWeight = (L : Int) := by
    rw [hcyc_w']; dsimp [Walk.netWeight]; rw [hcf, hcb]; omega
  obtain ⟨P⟩ := hwc v0 u
  refine ⟨L, (P.append cyc').append P.reverse, hL, ?_⟩
  rw [Walk.append_netWeight, Walk.append_netWeight, Walk.reverse_netWeight, hcyc_w]
  omega

/-- Every vertex in a digraph where all vertices have in-degree ≥ 1 has `t_v` of odd order. -/
theorem diag_odd_order {n : Nat} {edge : Fin n → Fin n → Prop}
    (hin : ∀ v : Fin n, ∃ u : Fin n, edge u v) (t : DiagAut K edge) (v : Fin n) :
    ∃ L : Nat, 1 ≤ L ∧ npow (t.val v) (2 ^ L - 1) = one := by
  let prev (w : Fin n) : Fin n := Classical.choose (hin w)
  have hprev (w : Fin n) : edge (prev w) w := Classical.choose_spec (hin w)
  have hrel : ∀ (k : Nat) (w : Fin n), t.val w = npow (t.val (iterStep prev k w)) (2 ^ k) := by
    intro k
    induction k with
    | zero => intro w; simp [iterStep, npow_one]
    | succ k' ih =>
      intro w
      change t.val w = npow (t.val (iterStep prev k' (prev w))) (2 ^ (k' + 1))
      rw [t.property.2 (prev w) w (hprev w), ih (prev w), ← npow_mul, Nat.pow_succ]
  obtain ⟨a, b, hab, heq⟩ := fin_seq_repeat (fun i : Fin (n + 1) => iterStep prev i.val v)
  let u := iterStep prev a.val v
  let L := b.val - a.val
  have hL : 1 ≤ L := by omega
  have hba : a.val + L = b.val := by omega
  have hcyc : iterStep prev L u = u := by
    dsimp [u]; rw [← iterStep_add prev a.val L v, hba]; exact heq.symm
  have hu_pow : t.val u = npow (t.val u) (2 ^ L) := by
    have := hrel L u; rw [hcyc] at this; exact this
  have hpow_ge : 1 ≤ 2 ^ L := pow2_pos L
  have hu_one : npow (t.val u) (2 ^ L - 1) = one := by
    have hsplit : 2 ^ L = (2 ^ L - 1) + 1 := by omega
    rw [hsplit, npow_succ] at hu_pow
    have h1 := congrArg (fun z => mul z (inv (t.val u))) hu_pow
    rw [mul_inv_cancel _ (t.property.1 u), mul_assoc, mul_inv_cancel _ (t.property.1 u), mul_one] at h1
    exact h1.symm
  refine ⟨L, hL, ?_⟩
  have hv_u : t.val v = npow (t.val u) (2 ^ a.val) := hrel a.val v
  rw [hv_u, ← npow_mul, Nat.mul_comm, npow_mul, hu_one, one_npow]

/-- Existence of the minimum positive closed-walk net weight `h ≥ 1` (the balance)
    such that every closed walk at `v0` has net weight divisible by `h`. -/
theorem exists_balance {n : Nat} {edge : Fin n → Fin n → Prop}
    (hwc : WeaklyConnected edge) (hout : ∀ u : Fin n, ∃ v : Fin n, edge u v) (v0 : Fin n) :
    ∃ h : Nat, 1 ≤ h ∧
      (∃ p : Walk edge v0 v0, p.netWeight = (h : Int)) ∧
      (∀ q : Walk edge v0 v0, (h : Int) ∣ q.netWeight) := by
  let P (k : Nat) : Prop := 1 ≤ k ∧ ∃ p : Walk edge v0 v0, p.netWeight = (k : Int)
  obtain ⟨L, pL, hL, hpL⟩ := exists_pos_closed_walk hwc hout v0
  -- Well-ordering principle on Nat: find minimum k with P k
  have hex_min : ∃ h : Nat, P h ∧ ∀ k : Nat, P k → h ≤ k := by
    have aux : ∀ m : Nat, (∃ k ≤ m, P k) → ∃ h : Nat, P h ∧ ∀ k : Nat, P k → h ≤ k := by
      intro m
      induction m with
      | zero =>
        intro ⟨k, hk, hPk⟩
        exact ⟨k, hPk, fun j hPj => by omega⟩
      | succ m' ih =>
        intro ⟨k, hk, hPk⟩
        by_cases hlt : ∃ j ≤ m', P j
        · exact ih hlt
        · refine ⟨k, hPk, fun j hPj => ?_⟩
          by_cases hjm : j ≤ m'
          · exact False.elim (hlt ⟨j, hjm, hPj⟩)
          · omega
    exact aux L ⟨L, Nat.le_refl L, hL, pL, hpL⟩
  obtain ⟨h, ⟨hh1, ph, hph⟩, hmin⟩ := hex_min
  refine ⟨h, hh1, ⟨ph, hph⟩, ?_⟩
  -- For any closed walk q at v0, show (h : Int) ∣ q.netWeight using division with remainder!
  intro q
  let r : Int := q.netWeight % (h : Int)
  have hh_pos : (0 : Int) < (h : Int) := by omega
  have hr_ge : 0 ≤ r := Int.emod_nonneg q.netWeight (by omega)
  have hr_lt : r < (h : Int) := Int.emod_lt_of_pos q.netWeight hh_pos
  -- Build a closed walk of net weight r by appending (- (q.netWeight / h)) copies of ph!
  have hrep_walk : ∀ (m : Nat), ∃ w : Walk edge v0 v0, w.netWeight = (m : Int) * (h : Int) := by
    intro m
    induction m with
    | zero => exact ⟨Walk.nil v0, by simp [Walk.netWeight, Walk.fwdCount, Walk.bwdCount]⟩
    | succ m' ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨w.append ph, ?_⟩
      rw [Walk.append_netWeight, hw, hph]
      have h1 : ((m' + 1 : Nat) : Int) = (m' : Int) + 1 := by omega
      rw [h1, Int.add_mul, Int.one_mul]
  have hrep_int : ∀ (z : Int), ∃ w : Walk edge v0 v0, w.netWeight = z * (h : Int) := by
    intro z
    cases z with
    | ofNat m => exact hrep_walk m
    | negSucc m =>
      obtain ⟨w, hw⟩ := hrep_walk (m + 1)
      refine ⟨w.reverse, ?_⟩
      rw [Walk.reverse_netWeight, hw]
      have h1 : Int.negSucc m = -((m + 1 : Nat) : Int) := rfl
      rw [h1, Int.neg_mul]
  obtain ⟨wq, hwq⟩ := hrep_int (-(q.netWeight / (h : Int)))
  let wr := q.append wq
  have hwr : wr.netWeight = r := by
    rw [Walk.append_netWeight, hwq, Int.neg_mul]
    have hdiv_eq := Int.emod_add_mul_ediv q.netWeight (h : Int)
    rw [Int.mul_comm] at hdiv_eq
    dsimp [r]; omega
  by_cases hr0 : r = 0
  · exact Int.dvd_of_emod_eq_zero hr0
  · exfalso
    have hr_pos : 1 ≤ r.toNat := by omega
    have hr_eq : (r.toNat : Int) = r := by omega
    have hle := hmin r.toNat ⟨hr_pos, wr, hwr.trans hr_eq.symm⟩
    omega

/-- **Main Indecomposable Bound**:
    For any `n ≥ 1`, any field `K`, and any weakly connected perfect evolution algebra `ω`,
    `CardLe (EvoAut ω) (maxSimpleBound n)`. -/
theorem indec_perfect_aut_cardLe {n : Nat} (hn : 1 ≤ n) {ω : Fin n → Fin n → K}
    (hperf : IsPerfect ω) (hwc : WeaklyConnected (edgeOf ω)) :
    CardLe (EvoAut ω) (maxSimpleBound n) := by
  let v0 : Fin n := ⟨0, hn⟩
  have hout : ∀ u : Fin n, ∃ v : Fin n, edgeOf ω u v := row_nonzero_of_perfect hperf
  have hin : ∀ v : Fin n, ∃ u : Fin n, edgeOf ω u v := col_nonzero_of_perfect hperf
  obtain ⟨h, hh1, ⟨ph, hph⟩, hdiv⟩ := exists_balance hwc hout v0
  have hh_pos : (0 : Int) < (h : Int) := by omega
  -- 1. Bound |DiagAut K (edgeOf ω)| ≤ 2^h - 1
  have hD_le : CardLe (DiagAut K (edgeOf ω)) (2 ^ h - 1) := by
    have h2h : 1 ≤ 2 ^ h - 1 := by
      have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh1
      omega
    -- Map t ↦ t v0 ∈ {z : K // z^(2^h - 1) = 1}
    have ht0_root : ∀ t : DiagAut K (edgeOf ω), npow (t.val v0) (2 ^ h - 1) = one := by
      intro t
      have hrel := ph.diag_rel t
      -- ph.netWeight = h, so ph.fwdCount = ph.bwdCount + h
      have hfb : ph.fwdCount = ph.bwdCount + h := by
        dsimp [Walk.netWeight] at hph; omega
      rw [hfb, Nat.pow_add, npow_mul] at hrel
      -- hrel: (t v0)^(2^b) = ((t v0)^(2^b))^(2^h)
      have hpow_ge : 1 ≤ 2 ^ h := pow2_pos h
      have hsplit : 2 ^ h = (2 ^ h - 1) + 1 := by omega
      rw [hsplit, npow_succ] at hrel
      have hne := npow_ne_zero (t.property.1 v0) (2 ^ ph.bwdCount)
      have h1 := congrArg (fun z => mul z (inv (npow (t.val v0) (2 ^ ph.bwdCount)))) hrel
      rw [mul_inv_cancel _ hne, mul_assoc, mul_inv_cancel _ hne, mul_one] at h1
      -- h1 : 1 = ((t v0)^(2^b))^(2^h - 1) = ((t v0)^(2^h - 1))^(2^b)
      rw [← npow_mul, Nat.mul_comm, npow_mul] at h1
      obtain ⟨L, hL, hodd_v0⟩ := diag_odd_order hin t v0
      have hodd_pow : npow (npow (t.val v0) (2 ^ h - 1)) (2 ^ L - 1) = one := by
        rw [← npow_mul, Nat.mul_comm, npow_mul, hodd_v0, one_npow]
      have hodd_mod : (2 ^ L - 1) % 2 = 1 := by
        have h2L : 2 ≤ 2 ^ L := by
          have : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL
          omega
        have heven : 2 ^ L % 2 = 0 := by
          obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
          rw [Nat.pow_succ]; omega
        omega
      exact odd_pow_cancel h1.symm hodd_pow hodd_mod
    refine cardLe_of_inj (fun t => (⟨t.val v0, ht0_root t⟩ : {z : K // npow z (2 ^ h - 1) = one}))
      ?_ (pow_eq_one_roots_cardLe h2h)
    intro t s hts
    have hv0_eq : t.val v0 = s.val v0 := congrArg Subtype.val hts
    apply Subtype.ext
    funext v
    obtain ⟨p⟩ := hwc v0 v
    have hpt := p.diag_rel t
    have hps := p.diag_rel s
    rw [hv0_eq, ← hps] at hpt
    -- (t v)^(2^b) = (s v)^(2^b), so (t v * inv (s v))^(2^b) = 1
    let r := mul (t.val v) (inv (s.val v))
    have hrb : npow r (2 ^ p.bwdCount) = one := by
      dsimp [r]
      rw [mul_npow, hpt, ← mul_npow, mul_inv_cancel _ (s.property.1 v), one_npow]
    obtain ⟨Lt, hLt, hodd_t⟩ := diag_odd_order hin t v
    obtain ⟨Ls, hLs, hodd_s⟩ := diag_odd_order hin s v
    let q := (2 ^ Lt - 1) * (2 ^ Ls - 1)
    have hrq : npow r q = one := by
      dsimp [r, q]
      rw [mul_npow]
      have htq : npow (t.val v) ((2 ^ Lt - 1) * (2 ^ Ls - 1)) = one := by
        rw [npow_mul, hodd_t, one_npow]
      have hsq : npow (inv (s.val v)) ((2 ^ Lt - 1) * (2 ^ Ls - 1)) = one := by
        have h1 : npow (s.val v) ((2 ^ Lt - 1) * (2 ^ Ls - 1)) = one := by
          rw [Nat.mul_comm, npow_mul, hodd_s, one_npow]
        have h2 := congrArg (fun z => mul z (npow (inv (s.val v)) ((2 ^ Lt - 1) * (2 ^ Ls - 1)))) h1
        rw [← mul_npow, mul_inv_cancel _ (s.property.1 v), one_npow, one_mul] at h2
        exact h2.symm
      rw [htq, hsq, one_mul]
    have hq_odd : q % 2 = 1 := by
      have h1 : (2 ^ Lt - 1) % 2 = 1 := by
        obtain ⟨L', rfl⟩ : ∃ L', Lt = L' + 1 := ⟨Lt - 1, by omega⟩
        have : 1 ≤ 2 ^ L' := pow2_pos L'
        rw [Nat.pow_succ]; omega
      have h2 : (2 ^ Ls - 1) % 2 = 1 := by
        obtain ⟨L', rfl⟩ : ∃ L', Ls = L' + 1 := ⟨Ls - 1, by omega⟩
        have : 1 ≤ 2 ^ L' := pow2_pos L'
        rw [Nat.pow_succ]; omega
      dsimp [q]; rw [Nat.mul_mod, h1, h2]
    have hr1 : r = one := odd_pow_cancel hrb hrq hq_odd
    have hmul := congrArg (fun z => mul z (s.val v)) hr1
    dsimp [r] at hmul
    rw [mul_assoc, inv_mul_cancel (s.property.1 v), mul_one, one_mul] at hmul
    exact hmul
  -- 2. Define vertex coloring `col : Fin n → Fin h` from walk net weight mod h
  let walkTo (v : Fin n) : Walk (edgeOf ω) v0 v := Classical.choice (hwc v0 v)
  let col (v : Fin n) : Fin h :=
    ⟨((walkTo v).netWeight % (h : Int)).toNat, by
      have hge := Int.emod_nonneg (walkTo v).netWeight (by omega : (h : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos (walkTo v).netWeight hh_pos
      omega⟩
  have col_of_walk : ∀ {v : Fin n} (p : Walk (edgeOf ω) v0 v),
      (col v).val = (p.netWeight % (h : Int)).toNat := by
    intro v p
    dsimp [col]
    have hclosed := hdiv (p.append (walkTo v).reverse)
    rw [Walk.append_netWeight, Walk.reverse_netWeight] at hclosed
    have hmod : (walkTo v).netWeight % (h : Int) = p.netWeight % (h : Int) := by
      obtain ⟨c, hc⟩ := hclosed
      have h1 : p.netWeight = (walkTo v).netWeight + (h : Int) * c := by omega
      rw [h1, Int.add_mul_emod_self_left]
    rw [hmod]
  have col_edge : ∀ {u v : Fin n}, edgeOf ω u v → (col v).val = ((col u).val + 1) % h := by
    intro u v huv
    rw [col_of_walk ((walkTo u).append (Walk.fwd huv (Walk.nil v)))]
    rw [Walk.append_netWeight]
    have hstep : (Walk.fwd huv (Walk.nil v)).netWeight = 1 := rfl
    rw [hstep]
    have hge := Int.emod_nonneg (walkTo u).netWeight (by omega : (h : Int) ≠ 0)
    have hlt := Int.emod_lt_of_pos (walkTo u).netWeight hh_pos
    have hmod : ((walkTo u).netWeight + 1) % (h : Int) =
        (((walkTo u).netWeight % (h : Int)) + 1) % (h : Int) := by
      rw [Int.add_emod (walkTo u).netWeight 1 (h : Int),
          Int.add_emod ((walkTo u).netWeight % (h : Int)) 1 (h : Int),
          Int.emod_emod (walkTo u).netWeight (h : Int)]
    rw [hmod]
    dsimp [col]
    have hnat : ((walkTo u).netWeight % (h : Int)) = (((walkTo u).netWeight % (h : Int)).toNat : Int) := by omega
    rw [hnat]
    have h1 : ((((walkTo u).netWeight % (h : Int)).toNat : Int) + ((1 : Nat) : Int)) % (h : Int) =
        (((((walkTo u).netWeight % (h : Int)).toNat + 1) % h : Nat) : Int) := by
      rw [← Int.natCast_add, ← Int.natCast_emod]
    have h2 : (((walkTo u).netWeight % (h : Int)).toNat : Int) + (1 : Int) =
        (((walkTo u).netWeight % (h : Int)).toNat : Int) + ((1 : Nat) : Int) := rfl
    rw [h2, h1]
    exact Int.toNat_natCast _
  -- 3. Cardinalities of color classes C_r = {v : Fin n // col v = r}
  have nodup_filter : ∀ {α : Type} (p : α → Bool) (L : List α), L.Nodup → (L.filter p).Nodup := by
    intro α p L hnd
    induction L with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ha : a ∉ as := (List.nodup_cons.mp hnd).1
      have has : as.Nodup := (List.nodup_cons.mp hnd).2
      dsimp [List.filter]
      cases p a
      · exact ih has
      · exact List.nodup_cons.mpr ⟨fun hmem => ha (List.mem_filter.mp hmem).1, ih has⟩
  have nodup_getElem_inj : ∀ {α : Type} {L : List α}, L.Nodup →
      ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length), L[i] = L[j] → i = j := by
    intro α L hnd
    induction L with
    | nil => intro i _ hi; simp at hi
    | cons a as ih =>
      have ha : a ∉ as := (List.nodup_cons.mp hnd).1
      have has : as.Nodup := (List.nodup_cons.mp hnd).2
      intro i j hi hj heq
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          exfalso
          have hmem : as[j']'(Nat.lt_of_succ_lt_succ hj) ∈ as := List.getElem_mem _
          change a = as[j']'(Nat.lt_of_succ_lt_succ hj) at heq
          rw [← heq] at hmem; exact ha hmem
      | succ i' =>
        cases j with
        | zero =>
          exfalso
          have hmem : as[i']'(Nat.lt_of_succ_lt_succ hi) ∈ as := List.getElem_mem _
          change as[i']'(Nat.lt_of_succ_lt_succ hi) = a at heq
          rw [heq] at hmem; exact ha hmem
        | succ j' =>
          exact congrArg Nat.succ (ih has (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)
  let classList (r : Fin h) : List (Fin n) :=
    (List.finRange n).filter (fun v => decide (col v = r))
  have classList_nodup (r : Fin h) : (classList r).Nodup :=
    nodup_filter _ _ (List.nodup_finRange n)
  have classList_mem (r : Fin h) (v : Fin n) : v ∈ classList r ↔ col v = r := by
    simp [classList, List.mem_filter, List.mem_finRange]
  let cSize (r : Fin h) : Nat := (classList r).length
  -- Show cSize r ≤ cSize ((r + 1) mod h) using lin_indep_le_dim!
  have cSize_step : ∀ r : Fin h, cSize r ≤ cSize ⟨(r.val + 1) % h, Nat.mod_lt _ hh1⟩ := by
    intro r
    let r' : Fin h := ⟨(r.val + 1) % h, Nat.mod_lt _ hh1⟩
    let Lr := classList r
    let Lr' := classList r'
    let v : Fin Lr.length → Fin Lr'.length → K := fun i j => ω Lr[i.val] Lr'[j.val]
    have hv_li : LinIndep v := by
      intro c hc i
      let cFull : Fin n → K := fun u =>
        if hu : u ∈ Lr then
          c ⟨(Classical.choose (List.getElem_of_mem hu)), (Classical.choose_spec (List.getElem_of_mem hu)).1⟩
        else zero
      have hcFull_get : ∀ a : Fin Lr.length, cFull Lr[a.val] = c a := by
        intro a
        have hmem : Lr[a.val] ∈ Lr := List.getElem_mem a.isLt
        dsimp [cFull]
        simp only [hmem, ↓reduceDIte]
        have hspec := Classical.choose_spec (List.getElem_of_mem hmem)
        have heq_idx : Classical.choose (List.getElem_of_mem hmem) = a.val :=
          nodup_getElem_inj (classList_nodup r) hspec.1 a.isLt hspec.2
        congr 1; exact Fin.ext heq_idx
      have hcFull_zero : ∀ u : Fin n, u ∉ Lr → cFull u = zero := by
        intro u hu; dsimp [cFull]; simp [hu]
      have hfull_zero : ∀ w : Fin n, finSum n (fun u => mul (cFull u) (ω u w)) = zero := by
        intro w
        have hsum_Lr : ∀ (f : Fin n → K), (∀ u, u ∉ Lr → f u = zero) →
            finSum n f = finSum Lr.length (fun a => f Lr[a.val]) := by
          intro f hf
          have aux : ∀ (L : List (Fin n)) (g : Fin n → K), L.Nodup → (∀ u, u ∉ L → g u = zero) →
              finSum n g = finSum L.length (fun a => g L[a.val]) := by
            intro L
            induction L with
            | nil =>
              intro g _ h0
              dsimp [finSum]
              exact finSum_eq_zero_of_all (fun u => h0 u (fun h => nomatch h))
            | cons x xs ih =>
              intro g hnd h0
              have hx_not : x ∉ xs := (List.nodup_cons.mp hnd).1
              have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
              let gx : Fin n → K := fun u => if u = x then g x else zero
              let grest : Fin n → K := fun u => if u = x then zero else g u
              have hg_eq : ∀ u, g u = add (gx u) (grest u) := by
                intro u; dsimp [gx, grest]
                by_cases hux : u = x
                · subst hux; simp [add_zero]
                · simp [hux, zero_add]
              rw [finSum_congr hg_eq, finSum_add]
              have hgx : finSum n gx = g x := by
                rw [finSum_single x]
                · dsimp [gx]; simp
                · intro u hu; dsimp [gx]; simp [hu]
              have hgrest : finSum n grest = finSum xs.length (fun a => g xs[a.val]) := by
                rw [ih grest hxs_nd (fun u hu => by
                  dsimp [grest]
                  by_cases hux : u = x
                  · simp [hux]
                  · simp only [hux, ↓reduceIte]; exact h0 u (fun hmem => match hmem with
                    | List.Mem.head _ => hux rfl
                    | List.Mem.tail _ h' => hu h'))]
                apply finSum_congr
                intro a; dsimp [grest]
                have hne : xs[a.val] ≠ x := fun h => hx_not (h ▸ List.getElem_mem a.isLt)
                simp [hne]
              rw [hgx, hgrest]
              have hshift : ∀ (k : Nat) (h : Fin (k + 1) → K),
                  finSum (k + 1) h = add (h ⟨0, Nat.succ_pos k⟩)
                    (finSum k (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
                intro k
                induction k with
                | zero => intro h; dsimp [finSum]; rw [zero_add, add_zero]
                | succ k' ihk =>
                  intro h
                  change add (finSum (k' + 1) (fun j => h ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
                      (h ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩) = _
                  rw [ihk, add_assoc]
                  rfl
              exact (hshift xs.length (fun a => g (x :: xs)[a.val])).symm
          exact aux Lr f (classList_nodup r) hf
        rw [hsum_Lr (fun u => mul (cFull u) (ω u w)) (fun u hu => by rw [hcFull_zero u hu, zero_mul])]
        by_cases hw : w ∈ Lr'
        · obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hw
          have hcj := hc ⟨j, hj⟩
          rw [← hcj]
          apply finSum_congr
          intro a
          rw [hcFull_get a]
          dsimp [v]; rw [hjeq]
        · apply finSum_eq_zero_of_all
          intro a
          have hmem : Lr[a.val] ∈ Lr := List.getElem_mem a.isLt
          have hcol_a : col Lr[a.val] = r := (classList_mem r Lr[a.val]).mp hmem
          have hω0 : ω Lr[a.val] w = zero := by
            apply Classical.byContradiction
            intro hne
            have hcol_w := col_edge hne
            rw [hcol_a] at hcol_w
            have hcol_w' : col w = r' := Fin.ext hcol_w
            exact hw ((classList_mem r' w).mpr hcol_w')
          rw [hω0, mul_zero]
      have hall0 := rows_linIndep_of_perfect hperf cFull hfull_zero
      rw [← hcFull_get i]
      exact hall0 Lr[i.val]
    exact lin_indep_le_dim v hv_li
  -- Deduce all color classes have the SAME size k = cSize 0!
  let r0 : Fin h := ⟨0, hh1⟩
  let k : Nat := cSize r0
  have cSize_eq : ∀ r : Fin h, cSize r = k := by
    have hle_chain : ∀ m : Nat, cSize r0 ≤ cSize ⟨m % h, Nat.mod_lt _ hh1⟩ := by
      intro m
      induction m with
      | zero => exact Nat.le_refl _
      | succ m' ih =>
        have hstep := cSize_step ⟨m' % h, Nat.mod_lt _ hh1⟩
        have hmod : (m' % h + 1) % h = (m' + 1) % h := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hfin : (⟨(m' % h + 1) % h, Nat.mod_lt _ hh1⟩ : Fin h) =
            ⟨(m' + 1) % h, Nat.mod_lt _ hh1⟩ := Fin.ext hmod
        rw [hfin] at hstep
        exact Nat.le_trans ih hstep
    have hle_back : ∀ m : Nat, ∀ r : Fin h, cSize r ≤ cSize ⟨(r.val + m) % h, Nat.mod_lt _ hh1⟩ := by
      intro m
      induction m with
      | zero =>
        intro r
        have : (⟨(r.val + 0) % h, Nat.mod_lt _ hh1⟩ : Fin h) = r := by
          apply Fin.ext; exact Nat.mod_eq_of_lt r.isLt
        rw [this]; exact Nat.le_refl _
      | succ m' ih =>
        intro r
        have hstep := cSize_step ⟨(r.val + m') % h, Nat.mod_lt _ hh1⟩
        have hmod : ((r.val + m') % h + 1) % h = (r.val + (m' + 1)) % h := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        have hfin : (⟨((r.val + m') % h + 1) % h, Nat.mod_lt _ hh1⟩ : Fin h) =
            ⟨(r.val + (m' + 1)) % h, Nat.mod_lt _ hh1⟩ := Fin.ext hmod
        rw [hfin] at hstep
        exact Nat.le_trans (ih r) hstep
    intro r
    have h1 : k ≤ cSize r := by
      have := hle_chain r.val
      have hr : (⟨r.val % h, Nat.mod_lt _ hh1⟩ : Fin h) = r := by
        apply Fin.ext; exact Nat.mod_eq_of_lt r.isLt
      rw [hr] at this; exact this
    have h2 : cSize r ≤ k := by
      have := hle_back (h - r.val) r
      have hsum : (r.val + (h - r.val)) % h = 0 := by
        have hrlt := r.isLt
        have : r.val + (h - r.val) = h := by omega
        rw [this, Nat.mod_self]
      have hr0 : (⟨(r.val + (h - r.val)) % h, Nat.mod_lt _ hh1⟩ : Fin h) = r0 := Fin.ext hsum
      rw [hr0] at this; exact this
    omega
  -- Show 1 ≤ k and h * k = n!
  have hk1 : 1 ≤ k := by
    have hv0_col : col v0 = r0 := by
      rw [Fin.ext_iff, col_of_walk (Walk.nil v0)]
      rfl
    have hmem : v0 ∈ classList r0 := (classList_mem r0 v0).mpr hv0_col
    cases hL : classList r0 with
    | nil => rw [hL] at hmem; exact nomatch hmem
    | cons _ _ => dsimp [k, cSize]; rw [hL]; simp
  have hhk : h * k = n := by
    let getClass (r : Fin h) (i : Fin k) : Fin n :=
      (classList r)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (cSize_eq r).symm)
    let fwd : Fin h × Fin k → Fin n := fun p => getClass p.1 p.2
    have hfwd_inj : Function.Injective fwd := by
      intro ⟨r1, i1⟩ ⟨r2, i2⟩ heq
      dsimp [fwd, getClass] at heq
      have hm1 : (classList r1)[i1.val]'(Nat.lt_of_lt_of_eq i1.isLt (cSize_eq r1).symm) ∈ classList r1 :=
        List.getElem_mem _
      have hm2 : (classList r2)[i2.val]'(Nat.lt_of_lt_of_eq i2.isLt (cSize_eq r2).symm) ∈ classList r2 :=
        List.getElem_mem _
      have hr : r1 = r2 := by
        rw [← (classList_mem r1 _).mp hm1, heq, (classList_mem r2 _).mp hm2]
      subst hr
      have hi : i1.val = i2.val :=
        nodup_getElem_inj (classList_nodup r1) _ _ heq
      exact Prod.ext rfl (Fin.ext hi)
    have hfwd_surj : Function.Surjective fwd := by
      intro v
      let r := col v
      have hmem : v ∈ classList r := (classList_mem r v).mpr rfl
      obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
      have hik : i < k := Nat.lt_of_lt_of_eq hi (cSize_eq r)
      exact ⟨(r, ⟨i, hik⟩), hget⟩
    have hle1 : h * k ≤ n := by
      let dec : Fin (h * k) → Fin h × Fin k := fun idx =>
        (⟨idx.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm h k))⟩,
         ⟨idx.val % k, Nat.mod_lt _ hk1⟩)
      have hdec_inj : Function.Injective dec := by
        intro a b hab
        have hq : a.val / k = b.val / k := congrArg (fun p => p.1.val) hab
        have hr : a.val % k = b.val % k := congrArg (fun p => p.2.val) hab
        have ha := Nat.div_add_mod a.val k
        have hb := Nat.div_add_mod b.val k
        rw [hq, hr] at ha; exact Fin.ext (by omega)
      exact fin_inj_le (fun idx => fwd (dec idx)) (fun a b h => hdec_inj (hfwd_inj h))
    have hle2 : n ≤ h * k := by
      let bwd : Fin n → Fin h × Fin k := fun v => Classical.choose (hfwd_surj v)
      have hbwd_inj : Function.Injective bwd := by
        intro u v huv
        have hu : fwd (bwd u) = u := Classical.choose_spec (hfwd_surj u)
        have hv : fwd (bwd v) = v := Classical.choose_spec (hfwd_surj v)
        exact hu.symm.trans ((congrArg fwd huv).trans hv)
      obtain ⟨g, hg⟩ := cardLe_prod (cardLe_fin h) (cardLe_fin k)
      exact fin_inj_le (fun v => g (bwd v)) (fun a b h => hbwd_inj (hg h))
    omega
  -- 4. Bound |GraphAut (edgeOf ω)| ≤ h * (fact k)^h
  have hG_le : CardLe (GraphAut (edgeOf ω)) (h * fact k ^ h) := by
    have hcol_σ : ∀ (σ : GraphAut (edgeOf ω)) (v : Fin n),
        (col (σ.val v)).val = ((col (σ.val v0)).val + (col v).val) % h := by
      intro σ v
      let p := walkTo v
      let q := (walkTo (σ.val v0)).append (p.map σ)
      rw [col_of_walk q, Walk.append_netWeight, Walk.map_netWeight]
      have hmod : ((walkTo (σ.val v0)).netWeight + p.netWeight) % (h : Int) =
          (((walkTo (σ.val v0)).netWeight % (h : Int)) + (p.netWeight % (h : Int))) % (h : Int) := by
        rw [Int.add_emod]
      rw [hmod]
      dsimp [col]
      have h1 := Int.emod_nonneg (walkTo (σ.val v0)).netWeight (by omega : (h : Int) ≠ 0)
      have h2 := Int.emod_nonneg p.netWeight (by omega : (h : Int) ≠ 0)
      have hnat1 : (walkTo (σ.val v0)).netWeight % (h : Int) =
          (((walkTo (σ.val v0)).netWeight % (h : Int)).toNat : Int) := by omega
      have hnat2 : p.netWeight % (h : Int) = ((p.netWeight % (h : Int)).toNat : Int) := by omega
      rw [hnat1, hnat2, ← Int.natCast_add, ← Int.natCast_emod]
      exact Int.toNat_natCast _
    let posIn (r : Fin h) (v : Fin n) (hv : col v = r) : Fin k :=
      have hmem : v ∈ classList r := (classList_mem r v).mpr hv
      ⟨Classical.choose (List.getElem_of_mem hmem),
       Nat.lt_of_lt_of_eq (Classical.choose_spec (List.getElem_of_mem hmem)).1 (cSize_eq r)⟩
    have posIn_get (r : Fin h) (v : Fin n) (hv : col v = r) :
        (classList r)[(posIn r v hv).val]'(Nat.lt_of_lt_of_eq (posIn r v hv).isLt (cSize_eq r).symm) = v :=
      (Classical.choose_spec (List.getElem_of_mem ((classList_mem r v).mpr hv))).2
    let encodeG : GraphAut (edgeOf ω) → Fin h × (Fin h → {τ : Fin k → Fin k // Bijective τ}) :=
      fun σ =>
        let s : Fin h := col (σ.val v0)
        let f : Fin h → {τ : Fin k → Fin k // Bijective τ} := fun r =>
          let r' : Fin h := ⟨(s.val + r.val) % h, Nat.mod_lt _ hh1⟩
          let τ : Fin k → Fin k := fun i =>
            let u := (classList r)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (cSize_eq r).symm)
            have hu_col : col u = r := (classList_mem r u).mp (List.getElem_mem _)
            have hσu_col : col (σ.val u) = r' := by
              apply Fin.ext; rw [hcol_σ σ u, hu_col]
            posIn r' (σ.val u) hσu_col
          have hτ_inj : Function.Injective τ := by
            intro i j hij
            let u1 := (classList r)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (cSize_eq r).symm)
            let u2 := (classList r)[j.val]'(Nat.lt_of_lt_of_eq j.isLt (cSize_eq r).symm)
            have hc1 : col (σ.val u1) = r' :=
              Fin.ext (by rw [hcol_σ σ u1, (classList_mem r u1).mp (List.getElem_mem _)])
            have hc2 : col (σ.val u2) = r' :=
              Fin.ext (by rw [hcol_σ σ u2, (classList_mem r u2).mp (List.getElem_mem _)])
            have h1 := posIn_get r' (σ.val u1) hc1
            have h2 := posIn_get r' (σ.val u2) hc2
            have hσeq : σ.val u1 = σ.val u2 := by
              rw [← h1, ← h2]
              exact congrArg (fun idx : Fin k => (classList r')[idx.val]'(Nat.lt_of_lt_of_eq idx.isLt (cSize_eq r').symm)) hij
            have hueq := σ.property.1.1 hσeq
            exact Fin.ext (nodup_getElem_inj (classList_nodup r) _ _ hueq)
          ⟨τ, hτ_inj, fin_inj_surj τ hτ_inj⟩
        (s, f)
    refine cardLe_of_inj encodeG ?_ (cardLe_prod (cardLe_fin h) (cardLe_fun_fin (cardLe_bij_fin k)))
    intro σ₁ σ₂ h12
    have hs : col (σ₁.val v0) = col (σ₂.val v0) := congrArg Prod.fst h12
    have hf : (encodeG σ₁).2 = (encodeG σ₂).2 := congrArg Prod.snd h12
    apply Subtype.ext
    funext u
    let r := col u
    let i := posIn r u rfl
    have hu_eq : (classList r)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (cSize_eq r).symm) = u := posIn_get r u rfl
    have hfr := congrFun (congrArg Subtype.val (congrFun hf r)) i
    let r1 : Fin h := ⟨((col (σ₁.val v0)).val + r.val) % h, Nat.mod_lt _ hh1⟩
    let r2 : Fin h := ⟨((col (σ₂.val v0)).val + r.val) % h, Nat.mod_lt _ hh1⟩
    have hr12 : r1 = r2 := by apply Fin.ext; dsimp [r1, r2]; rw [hs]
    let u_get := (classList r)[i.val]'(Nat.lt_of_lt_of_eq i.isLt (cSize_eq r).symm)
    have hget1 := posIn_get r1 (σ₁.val u_get) (Fin.ext (by rw [hcol_σ σ₁ u_get, (classList_mem r u_get).mp (List.getElem_mem _)]))
    have hget2 := posIn_get r2 (σ₂.val u_get) (Fin.ext (by rw [hcol_σ σ₂ u_get, (classList_mem r u_get).mp (List.getElem_mem _)]))
    have hval_eq : (posIn r1 (σ₁.val u_get) (Fin.ext (by rw [hcol_σ σ₁ u_get, (classList_mem r u_get).mp (List.getElem_mem _)]))).val =
        (posIn r2 (σ₂.val u_get) (Fin.ext (by rw [hcol_σ σ₂ u_get, (classList_mem r u_get).mp (List.getElem_mem _)]))).val :=
      congrArg Fin.val hfr
    have hσu_get : σ₁.val u_get = σ₂.val u_get := by
      rw [← hget1, ← hget2]
      have aux_get : ∀ {a b : Fin h} (hab : a = b) {x y : Nat} (hx : x < (classList a).length)
          (hy : y < (classList b).length), x = y → (classList a)[x] = (classList b)[y] := by
        intro a b hab x y hx hy hxy; subst hab; subst hxy; rfl
      exact aux_get hr12 _ _ hval_eq
    rw [← hu_eq]
    exact hσu_get
  -- 5. Combine hG_le, hD_le, and indec_bound!
  have hmul := evoAut_cardLe_mul hperf hG_le hD_le
  have hcomm : (h * fact k ^ h) * (2 ^ h - 1) = (2 ^ h - 1) * h * fact k ^ h := by ac_rfl
  rw [hcomm] at hmul
  have hbnd := indec_bound hh1 hk1
  rw [hhk] at hbnd
  exact cardLe_mono hbnd hmul

/-- **Conjecture 4 (Upper Bound)**:
    Over ANY field `K`, every `n`-dimensional simple evolution algebra (`n ≥ 1`) has
    `|Aut(A)| ≤ max(n!, n(2^n - 1))`. -/
theorem simple_aut_cardLe {n : Nat} (hn : 1 ≤ n) {ω : Fin n → Fin n → K}
    (hsimp : IsSimpleAlgebra ω) :
    CardLe (EvoAut ω) (maxSimpleBound n) := by
  obtain ⟨hperf, hsc⟩ := simple_implies_perfect_and_sc hsimp
  exact indec_perfect_aut_cardLe hn hperf (weaklyConnected_of_stronglyConnected hsc)

/-! ## Section 6: Weakly Connected Components and Conjecture 3 Upper Bound -/

/-- Sum of a list of field elements. -/
def listSum : List K → K
  | [] => zero
  | a :: as => add a (listSum as)

theorem listSum_append (L₁ L₂ : List K) :
    listSum (L₁ ++ L₂) = add (listSum L₁) (listSum L₂) := by
  induction L₁ with
  | nil => simp [listSum, zero_add]
  | cons a as ih => simp [listSum, ih, add_assoc]

theorem finSum_succ_head {k : Nat} (g : Fin (k + 1) → K) :
    finSum (k + 1) g = add (g ⟨0, Nat.zero_lt_succ k⟩)
      (finSum k (fun i => g ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)) := by
  induction k with
  | zero =>
    dsimp [finSum]
    rw [zero_add, add_zero]
  | succ k' ih =>
    change add (finSum (k' + 1) (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
        (g ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩) = _
    rw [ih (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), add_assoc]
    rfl

theorem listSum_map_eq_finSum {α : Type} (L : List α) (f : α → K) :
    listSum (L.map f) = finSum L.length (fun i => f L[i.val]) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    dsimp [List.map, listSum]
    rw [ih, finSum_succ_head]
    rfl

theorem finSum_eq_of_eq_len {m n : Nat} (h : m = n) (g : Fin m → K) (f : Fin n → K)
    (heq : ∀ i : Fin m, g i = f ⟨i.val, h ▸ i.isLt⟩) :
    finSum m g = finSum n f := by
  subst h
  exact finSum_congr heq

theorem finSum_eq_listSum_finRange (n : Nat) (f : Fin n → K) :
    finSum n f = listSum ((List.finRange n).map f) := by
  rw [listSum_map_eq_finSum]
  symm
  apply finSum_eq_of_eq_len List.length_finRange
  intro i
  simp [List.getElem_finRange]
  rfl

theorem listSum_filter_eq {α : Type} (L : List α) (p : α → Bool) (f : α → K)
    (hz : ∀ x ∈ L, p x = false → f x = zero) :
    listSum (L.map f) = listSum ((L.filter p).map f) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    have ih' := ih (fun x hx => hz x (List.Mem.tail _ hx))
    cases hpa : p a with
    | true =>
      simp [List.filter, hpa, listSum, ih']
    | false =>
      simp [List.filter, hpa, listSum, hz a (List.Mem.head _) hpa, zero_add, ih']

theorem finSum_eq_filter_finSum {n : Nat} (p : Fin n → Bool) (f : Fin n → K)
    (hz : ∀ u : Fin n, p u = false → f u = zero) :
    finSum n f =
      finSum ((List.finRange n).filter p).length
        (fun i => f ((List.finRange n).filter p)[i.val]) := by
  rw [finSum_eq_listSum_finRange, listSum_filter_eq (List.finRange n) p f (fun x _ h => hz x h),
      listSum_map_eq_finSum]

theorem finSum_perm_bij : ∀ {n : Nat} (τ : Fin n → Fin n), Bijective τ → ∀ (f : Fin n → K),
    finSum n (fun i => f (τ i)) = finSum n f := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro τ hτ f
    obtain ⟨i0, hi0⟩ := hτ.2 ⟨k, Nat.lt_succ_self k⟩
    let skip (i : Fin k) : Fin (k + 1) :=
      if i.val < i0.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    have skip_ne : ∀ i : Fin k, skip i ≠ i0 := fun i h => by
      dsimp [skip] at h; split at h <;> (have := congrArg Fin.val h; dsimp at this; omega)
    have skip_inj : Function.Injective skip := fun i j h => by
      dsimp [skip] at h; apply Fin.ext
      split at h <;> split at h <;> (have := congrArg Fin.val h; dsimp at this; omega)
    have sum_split : ∀ (g : Fin (k + 1) → K),
        finSum (k + 1) g = add (g i0) (finSum k (fun i => g (skip i))) := by
      intro g
      clear ih hτ hi0 f τ skip_ne skip_inj
      induction k with
      | zero =>
        have hi0' : i0 = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        subst hi0'; dsimp [finSum]; rw [zero_add, add_zero]
      | succ r ihr =>
        change add (finSum (r + 1) (fun x => g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩))
            (g ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) =
          add (g i0) (finSum (r + 1) (fun i => g (skip i)))
        by_cases hlast : i0.val = r + 1
        · have hi0' : i0 = ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := Fin.ext hlast
          subst hi0'; rw [add_comm]; congr 1
          apply finSum_congr; intro i; dsimp [skip]; simp [i.isLt]
        · have hi0_lt : i0.val < r + 1 := by omega
          let i0' : Fin (r + 1) := ⟨i0.val, hi0_lt⟩
          rw [ihr i0' (fun x => g ⟨x.val, Nat.lt_succ_of_lt x.isLt⟩), add_assoc]
          congr 1
          change add (finSum r _) (g ⟨r + 1, Nat.lt_succ_self (r + 1)⟩) =
            add (finSum r (fun i => g (skip ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                (g (skip ⟨r, Nat.lt_succ_self r⟩))
          have hskip_last : skip ⟨r, Nat.lt_succ_self r⟩ = ⟨r + 1, Nat.lt_succ_self (r + 1)⟩ := by
            dsimp [skip]
            have hnot : ¬(r < i0.val) := by omega
            simp [hnot]
          rw [← hskip_last]; congr 1
          apply finSum_congr; intro i; dsimp [skip]; split <;> rfl
    rw [sum_split (fun i => f (τ i)), hi0]
    let τ' : Fin k → Fin k := fun i =>
      ⟨(τ (skip i)).val, by
        have hne : τ (skip i) ≠ ⟨k, Nat.lt_succ_self k⟩ := fun h =>
          skip_ne i (hτ.1 (h.trans hi0.symm))
        have hlt := (τ (skip i)).isLt
        have hne' : (τ (skip i)).val ≠ k := fun h => hne (Fin.ext h)
        omega⟩
    have hτ'_inj : Function.Injective τ' := fun a b hab =>
      skip_inj (hτ.1 (Fin.ext (congrArg (fun x : Fin k => x.val) hab)))
    have hτ'_bij : Bijective τ' := ⟨hτ'_inj, fin_inj_surj τ' hτ'_inj⟩
    have hsub : finSum k (fun i => f (τ (skip i))) =
        finSum k (fun i => f ⟨(τ' i).val, Nat.lt_succ_of_lt (τ' i).isLt⟩) :=
      finSum_congr (fun i => rfl)
    rw [hsub, ih τ' hτ'_bij (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩), add_comm]
    rfl

/-- Construct an `EvoAut ω` from a monomial data `(τ, s)` satisfying `s_a^2 ω_{τ a, τ b} = s_b ω_{a, b}`. -/
noncomputable def evoAutOfMonomial {l : Nat} {ω : Fin l → Fin l → K}
    (τ : Fin l → Fin l) (hτ : Bijective τ) (s : Fin l → K) (hs : ∀ i, s i ≠ zero)
    (heq : ∀ a b, mul (npow (s a) 2) (ω (τ a) (τ b)) = mul (s b) (ω a b)) : EvoAut ω :=
  let τInv : Fin l → Fin l := fun j => Classical.choose (hτ.2 j)
  have hτ_inv : ∀ j, τ (τInv j) = j := fun j => Classical.choose_spec (hτ.2 j)
  have hinv_τ : ∀ i, τInv (τ i) = i := fun i => hτ.1 (hτ_inv (τ i))
  { toFun := fun x j => mul (s (τInv j)) (x (τInv j))
    invFun := fun y i => mul (inv (s i)) (y (τ i))
    left_inv := fun x => by
      funext i; dsimp only; rw [hinv_τ i, ← mul_assoc, inv_mul_cancel (hs i), one_mul]
    right_inv := fun y => by
      funext j; dsimp only; rw [hτ_inv j, ← mul_assoc, mul_inv_cancel _ (hs (τInv j)), one_mul]
    map_add := fun x y => by
      funext j; dsimp [vecAdd]; rw [left_distrib]
    map_smul := fun c x => by
      funext j; dsimp [vecSmul]; rw [← mul_assoc, mul_comm (s (τInv j)) c, mul_assoc]
    map_mul := fun x y => by
      funext j; dsimp [evoMul]
      rw [← finSum_mul_left]
      have h1 : finSum l (fun i => mul (s (τInv j)) (mul (mul (x i) (y i)) (ω i (τInv j)))) =
          finSum l (fun i => mul (mul (mul (s i) (x i)) (mul (s i) (y i))) (ω (τ i) j)) := by
        apply finSum_congr; intro i
        have hstep := heq i (τInv j)
        rw [hτ_inv j] at hstep
        have hmul1 : mul (s (τInv j)) (mul (mul (x i) (y i)) (ω i (τInv j))) =
            mul (mul (x i) (y i)) (mul (s (τInv j)) (ω i (τInv j))) := by
          rw [← mul_assoc, mul_comm (s (τInv j)) (mul (x i) (y i)), mul_assoc]
        rw [hmul1, ← hstep]
        have hsq : npow (s i) 2 = mul (s i) (s i) := by
          dsimp [npow]; rw [one_mul]
        rw [hsq]
        -- (x i * y i) * ((s i * s i) * ω (τ i) j) = ((s i * x i) * (s i * y i)) * ω (τ i) j
        rw [← mul_assoc]
        congr 1
        rw [mul_assoc (s i) (x i), ← mul_assoc (x i) (s i) (y i), mul_comm (x i) (s i),
            mul_assoc (s i) (x i) (y i), ← mul_assoc (s i) (s i), mul_comm (mul (s i) (s i))]
      rw [h1]
      have h2 := finSum_perm_bij τ hτ
        (fun b => mul (mul (mul (s (τInv b)) (x (τInv b))) (mul (s (τInv b)) (y (τInv b)))) (ω b j))
      rw [← h2]
      apply finSum_congr; intro i; rw [hinv_τ i] }

theorem evoAutOfMonomial_stdBasis {l : Nat} {ω : Fin l → Fin l → K}
    (τ : Fin l → Fin l) (hτ : Bijective τ) (s : Fin l → K) (hs : ∀ i, s i ≠ zero)
    (heq : ∀ a b, mul (npow (s a) 2) (ω (τ a) (τ b)) = mul (s b) (ω a b)) (i : Fin l) :
    (evoAutOfMonomial τ hτ s hs heq).toFun (stdBasis i) = vecSmul (s i) (stdBasis (τ i)) := by
  funext j
  dsimp [evoAutOfMonomial, stdBasis, vecSmul]
  have hτ_inv : τ (Classical.choose (hτ.2 j)) = j := Classical.choose_spec (hτ.2 j)
  by_cases hj : j = τ i
  · subst hj
    have hci : Classical.choose (hτ.2 (τ i)) = i := hτ.1 hτ_inv
    simp [hci, mul_one]
  · have hci : Classical.choose (hτ.2 j) ≠ i := fun h => hj (by rw [← hτ_inv, h])
    simp [hci, hj, mul_zero]

/-- Monomial isomorphism between two evolution algebras of the same dimension `l`. -/
def EvoIso {l : Nat} (ω₁ ω₂ : Fin l → Fin l → K) : Type :=
  { p : (Fin l → Fin l) × (Fin l → K) //
    Bijective p.1 ∧ (∀ i, p.2 i ≠ zero) ∧
    ∀ a b, mul (npow (p.2 a) 2) (ω₂ (p.1 a) (p.1 b)) = mul (p.2 b) (ω₁ a b) }

theorem evoIso_cardLe_aut {l m : Nat} {ω₁ ω₂ : Fin l → Fin l → K}
    (hcard : CardLe (EvoAut ω₁) m) : CardLe (EvoIso ω₁ ω₂) m := by
  by_cases hne : Nonempty (EvoIso ω₁ ω₂)
  · obtain ⟨⟨⟨τ₀, s₀⟩, hτ₀, hs₀, heq₀⟩⟩ := hne
    let τ₀Inv : Fin l → Fin l := fun j => Classical.choose (hτ₀.2 j)
    have hτ₀_inv : ∀ j, τ₀ (τ₀Inv j) = j := fun j => Classical.choose_spec (hτ₀.2 j)
    have hinv_τ₀ : ∀ i, τ₀Inv (τ₀ i) = i := fun i => hτ₀.1 (hτ₀_inv (τ₀ i))
    have hτ₀Inv_inj : Function.Injective τ₀Inv := fun a b h => by
      rw [← hτ₀_inv a, ← hτ₀_inv b, h]
    let toAut : EvoIso ω₁ ω₂ → EvoAut ω₁ := fun ⟨⟨τ, s⟩, hτ, hs, heq⟩ =>
      let τ' : Fin l → Fin l := fun i => τ₀Inv (τ i)
      have hτ'_inj : Function.Injective τ' := fun a b h => hτ.1 (hτ₀Inv_inj h)
      have hτ'_bij : Bijective τ' := ⟨hτ'_inj, fin_inj_surj τ' hτ'_inj⟩
      let s' : Fin l → K := fun i => mul (s i) (inv (s₀ (τ' i)))
      have hs' : ∀ i, s' i ≠ zero := fun i h => by
        match mul_eq_zero h with
        | Or.inl h1 => exact hs i h1
        | Or.inr h2 =>
          have h1 := mul_inv_cancel _ (hs₀ (τ' i))
          rw [h2, mul_zero] at h1
          exact zero_ne_one h1
      have heq' : ∀ a b, mul (npow (s' a) 2) (ω₁ (τ' a) (τ' b)) = mul (s' b) (ω₁ a b) := by
        intro a b
        have h0 := heq₀ (τ' a) (τ' b)
        dsimp only at h0
        rw [hτ₀_inv (τ a), hτ₀_inv (τ b)] at h0
        have h1 := heq a b
        dsimp only at h1
        -- s₀(τ' a)^2 * ω₂(τ a, τ b) = s₀(τ' b) * ω₁(τ' a, τ' b)
        -- s(a)^2 * ω₂(τ a, τ b) = s(b) * ω₁(a, b)
        have hsq_s' : npow (s' a) 2 = mul (npow (s a) 2) (mul (inv (s₀ (τ' a))) (inv (s₀ (τ' a)))) := by
          dsimp [s', npow]; rw [one_mul, one_mul]
          rw [mul_assoc (s a), ← mul_assoc (inv (s₀ (τ' a))) (s a),
              mul_comm (inv (s₀ (τ' a))) (s a), mul_assoc (s a), ← mul_assoc (s a) (s a)]
        have hsq_s0 : npow (s₀ (τ' a)) 2 = mul (s₀ (τ' a)) (s₀ (τ' a)) := by
          dsimp [npow]; rw [one_mul]
        have hcancel : mul (mul (inv (s₀ (τ' a))) (inv (s₀ (τ' a)))) (npow (s₀ (τ' a)) 2) = one := by
          rw [hsq_s0, mul_assoc (inv (s₀ (τ' a))), ← mul_assoc (inv (s₀ (τ' a))) (s₀ (τ' a)),
              inv_mul_cancel (hs₀ (τ' a)), one_mul, inv_mul_cancel (hs₀ (τ' a))]
        -- Multiply both sides of h0 by inv(s₀(τ' b)) * inv(s₀(τ' a))^2 * s(a)^2
        have hω1 : ω₁ (τ' a) (τ' b) =
            mul (inv (s₀ (τ' b))) (mul (npow (s₀ (τ' a)) 2) (ω₂ (τ a) (τ b))) := by
          rw [h0, ← mul_assoc, inv_mul_cancel (hs₀ (τ' b)), one_mul]
        rw [hω1, hsq_s']
        -- (s(a)^2 * (s0a^-1 * s0a^-1)) * (s0b^-1 * (s0a^2 * ω₂))
        have hrearr :
            mul (mul (npow (s a) 2) (mul (inv (s₀ (τ' a))) (inv (s₀ (τ' a)))))
                (mul (inv (s₀ (τ' b))) (mul (npow (s₀ (τ' a)) 2) (ω₂ (τ a) (τ b)))) =
            mul (inv (s₀ (τ' b)))
                (mul (mul (mul (inv (s₀ (τ' a))) (inv (s₀ (τ' a)))) (npow (s₀ (τ' a)) 2))
                     (mul (npow (s a) 2) (ω₂ (τ a) (τ b)))) := by
          have step1 : ∀ u v w z : K, mul (mul u v) (mul w z) = mul w (mul (mul u v) z) := by
            intro u v w z; rw [← mul_assoc, mul_comm (mul u v) w, mul_assoc]
          have step2 : ∀ a1 b1 c1 d1 : K,
              mul (mul a1 b1) (mul c1 d1) = mul (mul b1 c1) (mul a1 d1) := by
            intro a1 b1 c1 d1
            rw [mul_comm a1 b1, mul_assoc b1 a1, ← mul_assoc a1 c1 d1, mul_comm a1 c1,
                mul_assoc c1 a1 d1, ← mul_assoc b1 c1]
          rw [step1]
          congr 1
          exact step2 (npow (s a) 2) (mul (inv (s₀ (τ' a))) (inv (s₀ (τ' a))))
            (npow (s₀ (τ' a)) 2) (ω₂ (τ a) (τ b))
        rw [hrearr, hcancel, one_mul, h1]
        dsimp [s']
        rw [← mul_assoc, mul_comm (inv (s₀ (τ' b))) (s b)]
      evoAutOfMonomial τ' hτ'_bij s' hs' heq'
    have toAut_basis : ∀ (ψ : EvoIso ω₁ ω₂) (i : Fin l),
        (toAut ψ).toFun (stdBasis i) =
          vecSmul (mul (ψ.val.2 i) (inv (s₀ (τ₀Inv (ψ.val.1 i))))) (stdBasis (τ₀Inv (ψ.val.1 i))) :=
      fun ⟨⟨τ, s⟩, hτ, hs, heq⟩ i => evoAutOfMonomial_stdBasis _ _ _ _ _ i
    refine cardLe_of_inj toAut ?_ hcard
    intro ⟨⟨τ₁, s₁⟩, hτ₁, hs₁, heq₁⟩ ⟨⟨τ₂, s₂⟩, hτ₂, hs₂, heq₂⟩ hEq
    apply Subtype.ext
    have hbasis : ∀ i : Fin l,
        vecSmul (mul (s₁ i) (inv (s₀ (τ₀Inv (τ₁ i))))) (stdBasis (τ₀Inv (τ₁ i))) =
        vecSmul (mul (s₂ i) (inv (s₀ (τ₀Inv (τ₂ i))))) (stdBasis (τ₀Inv (τ₂ i))) := by
      intro i
      let ψ₁ : EvoIso ω₁ ω₂ := ⟨(τ₁, s₁), hτ₁, hs₁, heq₁⟩
      let ψ₂ : EvoIso ω₁ ω₂ := ⟨(τ₂, s₂), hτ₂, hs₂, heq₂⟩
      have h3 : (toAut ψ₁).toFun (stdBasis i) = (toAut ψ₂).toFun (stdBasis i) :=
        congrFun (congrArg EvoAut.toFun hEq) (stdBasis i)
      exact (toAut_basis ψ₁ i).symm.trans (h3.trans (toAut_basis ψ₂ i))
    have hτeq : τ₁ = τ₂ := by
      funext i
      have hi := congrFun (hbasis i) (τ₀Inv (τ₁ i))
      dsimp [vecSmul, stdBasis] at hi
      simp only [↓reduceIte, mul_one] at hi
      have hne1 : mul (s₁ i) (inv (s₀ (τ₀Inv (τ₁ i)))) ≠ zero := fun h => by
        match mul_eq_zero h with
        | Or.inl h1 => exact hs₁ i h1
        | Or.inr h2 =>
          have h1 := mul_inv_cancel _ (hs₀ (τ₀Inv (τ₁ i)))
          rw [h2, mul_zero] at h1; exact zero_ne_one h1
      by_cases hsame : τ₀Inv (τ₁ i) = τ₀Inv (τ₂ i)
      · exact hτ₀Inv_inj hsame
      · simp only [hsame, ↓reduceIte, mul_zero] at hi
        exact False.elim (hne1 hi)
    have hseq : s₁ = s₂ := by
      funext i
      have hi := congrFun (hbasis i) (τ₀Inv (τ₁ i))
      rw [hτeq] at hi
      simp only [vecSmul, stdBasis, ↓reduceIte, mul_one] at hi
      have hmul := congrArg (fun z => mul z (s₀ (τ₀Inv (τ₂ i)))) hi
      rw [mul_assoc, inv_mul_cancel (hs₀ _), mul_one, mul_assoc, inv_mul_cancel (hs₀ _), mul_one] at hmul
      exact hmul
    exact Prod.ext hτeq hseq
  · refine ⟨fun x => False.elim (hne ⟨x⟩), fun x => False.elim (hne ⟨x⟩)⟩

/-- Product of `CardLe` over a finite family indexed by `Fin N`. -/
def finProd : (N : Nat) → (Fin N → Nat) → Nat
  | 0, _ => 1
  | k + 1, B => finProd k (fun i => B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) * B ⟨k, Nat.lt_succ_self k⟩

theorem cardLe_pi_fin : ∀ {N : Nat} {F : Fin N → Type} {B : Fin N → Nat},
    (∀ i : Fin N, CardLe (F i) (B i)) → CardLe ((i : Fin N) → F i) (finProd N B) := by
  intro N
  induction N with
  | zero =>
    intro F B _
    refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun f g _ => ?_⟩
    funext i; exact Fin.elim0 i
  | succ k ih =>
    intro F B hB
    have hprev := ih (F := fun i : Fin k => F ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (B := fun i : Fin k => B ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
      (fun i => hB ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    have hlast := hB ⟨k, Nat.lt_succ_self k⟩
    have hprod := cardLe_prod hprev hlast
    refine cardLe_of_inj
      (fun f : (i : Fin (k + 1)) → F i =>
        (fun i : Fin k => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, f ⟨k, Nat.lt_succ_self k⟩))
      ?_ hprod
    intro f g hfg
    funext i
    by_cases hi : i.val < k
    · exact congrFun (congrArg Prod.fst hfg) ⟨i.val, hi⟩
    · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
      subst hik
      exact congrArg Prod.snd hfg

theorem finProd_eq_partProdMax (m : Nat → Nat) : ∀ N : Nat,
    finProd N (fun i : Fin N => maxSimpleBound (i.val + 1) ^ m (i.val + 1) * fact (m (i.val + 1))) =
      partProdMax m N := by
  intro N
  induction N with
  | zero => rfl
  | succ k ih =>
    dsimp [finProd, partProdMax]
    rw [ih]

/-- Weak connectivity equivalence relation on vertices. -/
def WeakRel {n : Nat} (edge : Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
  Nonempty (Walk edge u v)

theorem weakRel_refl {n : Nat} {edge : Fin n → Fin n → Prop} (u : Fin n) : WeakRel edge u u :=
  ⟨Walk.nil u⟩

theorem weakRel_symm {n : Nat} {edge : Fin n → Fin n → Prop} {u v : Fin n}
    (h : WeakRel edge u v) : WeakRel edge v u := by
  obtain ⟨p⟩ := h; exact ⟨p.reverse⟩

theorem weakRel_trans {n : Nat} {edge : Fin n → Fin n → Prop} {u v w : Fin n}
    (h1 : WeakRel edge u v) (h2 : WeakRel edge v w) : WeakRel edge u w := by
  obtain ⟨p⟩ := h1; obtain ⟨q⟩ := h2; exact ⟨p.append q⟩

theorem weakRel_map {n : Nat} {edge : Fin n → Fin n → Prop} (σ : GraphAut edge) {u v : Fin n}
    (h : WeakRel edge u v) : WeakRel edge (σ.val u) (σ.val v) := by
  obtain ⟨p⟩ := h; exact ⟨p.map σ⟩

theorem nodup_getElem_inj' {α : Type} {L : List α} (hnd : L.Nodup) :
    ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length), L[i] = L[j] → i = j := by
  induction L with
  | nil => intro i _ hi; exact False.elim (Nat.not_lt_zero i hi)
  | cons a as ih =>
    intro i j hi hj heq
    have ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hna (heq ▸ List.getElem_mem _))
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        exact False.elim (hna (heq.symm ▸ List.getElem_mem _))
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        exact congrArg Nat.succ (ih hnd' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq)

theorem cardGe_fin (m : Nat) : CardGe (Fin m) m :=
  ⟨id, fun _ _ h => h⟩

theorem cardGe_prod {α β : Type} {m n : Nat} (ha : CardGe α m) (hb : CardGe β n) :
    CardGe (α × β) (m * n) := by
  obtain ⟨fa, hfa⟩ := ha
  obtain ⟨fb, hfb⟩ := hb
  cases n with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ n' =>
    have hn : 0 < n' + 1 := Nat.succ_pos n'
    refine ⟨fun idx =>
      (fa ⟨idx.val / (n' + 1), Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm m (n' + 1)))⟩,
       fb ⟨idx.val % (n' + 1), Nat.mod_lt _ hn⟩), ?_⟩
    intro a b hab
    have hq := congrArg Fin.val (hfa (congrArg Prod.fst hab))
    have hr := congrArg Fin.val (hfb (congrArg Prod.snd hab))
    dsimp at hq hr
    have ha' := Nat.div_add_mod a.val (n' + 1)
    have hb' := Nat.div_add_mod b.val (n' + 1)
    rw [hq, hr] at ha'
    exact Fin.ext (by omega)

theorem cardGe_of_inj {α β : Type} {m : Nat} (f : α → β) (hf : Function.Injective f)
    (hge : CardGe α m) : CardGe β m := by
  obtain ⟨g, hg⟩ := hge
  exact ⟨fun i => f (g i), fun a b hab => hg (hf hab)⟩

theorem cardGe_fun_fin {α : Type} {k m : Nat} (ha : CardGe α m) :
    CardGe (Fin k → α) (m ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun _ i => Fin.elim0 i, ?_⟩
    intro a b _
    have ha' : a.val < 1 := a.isLt
    have hb' : b.val < 1 := b.isLt
    exact Fin.ext (by omega)
  | succ k' ih =>
    have hprod := cardGe_prod ih ha
    rw [← Nat.pow_succ] at hprod
    refine cardGe_of_inj
      (fun p : (Fin k' → α) × α => fun i : Fin (k' + 1) =>
        if hi : i.val < k' then p.1 ⟨i.val, hi⟩ else p.2)
      ?_ hprod
    intro ⟨f1, x1⟩ ⟨f2, x2⟩ heq
    have hf : f1 = f2 := by
      funext i
      have h := congrFun heq ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      simp [i.isLt] at h
      exact h
    have hx : x1 = x2 := by
      have h := congrFun heq ⟨k', Nat.lt_succ_self k'⟩
      simp at h
      exact h
    exact Prod.ext hf hx

theorem getElem_eq_of_idx_eq {α : Type} {L : List α} {i j : Nat}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i] = L[j] := by
  subst h; rfl

/-- **Conjecture 3 (Upper Bound)**:
    Over ANY field `K`, every `n`-dimensional perfect evolution algebra has
    `|Aut(A)| ≤ maxPerfectVal n` (`1, 6, 21, 72, 155, 1296` for `n = 1..6`, `n!` for `n ≥ 7`). -/
theorem perfect_aut_cardLe {n : Nat} {ω : Fin n → Fin n → K} (hperf : IsPerfect ω) :
    CardLe (EvoAut ω) (maxPerfectVal n) := by
  classical
  -- 1. Weakly connected component of each vertex u
  let compList (u : Fin n) : List (Fin n) :=
    (List.finRange n).filter (fun v => decide (WeakRel (edgeOf ω) u v))
  have compList_mem : ∀ u v : Fin n, v ∈ compList u ↔ WeakRel (edgeOf ω) u v := by
    intro u v; dsimp [compList]
    rw [List.mem_filter]
    constructor
    · intro ⟨_, h⟩; exact of_decide_eq_true h
    · intro h; exact ⟨List.mem_finRange v, decide_eq_true h⟩
  have compList_nodup : ∀ u : Fin n, (compList u).Nodup :=
    fun u => List.Pairwise.filter _ (List.nodup_finRange n)
  have compList_eq : ∀ {u v : Fin n}, WeakRel (edgeOf ω) u v → compList u = compList v := by
    intro u v huv
    dsimp [compList]
    have hfun : (fun w => decide (WeakRel (edgeOf ω) u w)) = (fun w => decide (WeakRel (edgeOf ω) v w)) := by
      funext w
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun h => weakRel_trans (weakRel_symm huv) h, fun h => weakRel_trans huv h⟩
    rw [hfun]
  have compList_pos : ∀ u : Fin n, 1 ≤ (compList u).length := by
    intro u
    have hm : u ∈ compList u := (compList_mem u u).mpr (weakRel_refl u)
    cases hc : compList u with
    | nil => rw [hc] at hm; exact nomatch hm
    | cons _ _ => simp
  have compList_le : ∀ u : Fin n, (compList u).length ≤ n := by
    intro u
    calc (compList u).length ≤ (List.finRange n).length := List.length_filter_le _ _
    _ = n := List.length_finRange
  -- 2. Canonical representative rep u = (compList u)[0]
  let rep (u : Fin n) : Fin n := (compList u)[0]'(Nat.lt_of_lt_of_le Nat.zero_lt_one (compList_pos u))
  have rep_rel : ∀ u : Fin n, WeakRel (edgeOf ω) u (rep u) := fun u =>
    (compList_mem u (rep u)).mp (List.getElem_mem _)
  have rep_eq_of_rel : ∀ {u v : Fin n}, WeakRel (edgeOf ω) u v → rep u = rep v := by
    intro u v huv
    dsimp [rep]
    have heq := compList_eq huv
    have aux : ∀ {L₁ L₂ : List (Fin n)} (h : L₁ = L₂) (h1 : 0 < L₁.length) (h2 : 0 < L₂.length),
        L₁[0] = L₂[0] := by
      intro L₁ L₂ h _ _; subst h; rfl
    exact aux heq _ _
  have rep_idem : ∀ u : Fin n, rep (rep u) = rep u := fun u =>
    (rep_eq_of_rel (rep_rel u)).symm
  have rel_of_rep_eq : ∀ {u v : Fin n}, rep u = rep v → WeakRel (edgeOf ω) u v := fun h =>
    weakRel_trans (rep_rel _) (h ▸ weakRel_symm (rep_rel _))
  -- 3. Representatives of size l and multiplicity m l
  let repsOfSize (l : Nat) : List (Fin n) :=
    (List.finRange n).filter (fun u => decide (rep u = u ∧ (compList u).length = l))
  let m (l : Nat) : Nat := (repsOfSize l).length
  have repsOfSize_mem : ∀ l (u : Fin n),
      u ∈ repsOfSize l ↔ rep u = u ∧ (compList u).length = l := by
    intro l u; dsimp [repsOfSize]
    rw [List.mem_filter]
    constructor
    · intro ⟨_, h⟩; exact of_decide_eq_true h
    · intro h; exact ⟨List.mem_finRange u, decide_eq_true h⟩
  have repsOfSize_nodup : ∀ l, (repsOfSize l).Nodup :=
    fun l => List.Pairwise.filter _ (List.nodup_finRange n)
  -- 4. Prove partSum m n = n
  have hpartSum : partSum m n = n := by
    have hcount : ∀ k : Nat,
        ((List.finRange n).filter (fun u => decide ((compList u).length ≤ k))).length = partSum m k := by
      intro k
      induction k with
      | zero =>
        dsimp [partSum]
        have hempty : (List.finRange n).filter (fun u => decide ((compList u).length ≤ 0)) = [] := by
          apply List.eq_nil_iff_forall_not_mem.mpr
          intro u hu
          rw [List.mem_filter] at hu
          have h0 : (compList u).length ≤ 0 := of_decide_eq_true hu.2
          have h1 := compList_pos u
          omega
        rw [hempty]; rfl
      | succ k' ih =>
        dsimp [partSum]
        -- Partition {length ≤ k'+1} into {length ≤ k'} and {length = k'+1}
        have hsplit_len : ∀ (L : List (Fin n)) (p q : Fin n → Bool),
            (∀ x ∈ L, ¬(p x = true ∧ q x = true)) →
            (L.filter (fun x => p x || q x)).length = (L.filter p).length + (L.filter q).length := by
          intro L p q hdisj
          induction L with
          | nil => rfl
          | cons a as ihl =>
            have ihl' := ihl (fun x hx => hdisj x (List.Mem.tail _ hx))
            have ha := hdisj a (List.Mem.head _)
            cases hp : p a <;> cases hq : q a <;> simp [List.filter, hp, hq] at ha ⊢ <;> omega
        have hpred : (fun u : Fin n => decide ((compList u).length ≤ k' + 1)) =
            (fun u : Fin n => decide ((compList u).length ≤ k') || decide ((compList u).length = k' + 1)) := by
          funext u
          cases h1 : decide ((compList u).length ≤ k') <;>
          cases h2 : decide ((compList u).length = k' + 1) <;>
          simp only [Bool.or_true, Bool.or_false]
          · exact decide_eq_false (by
              have a : ¬((compList u).length ≤ k') := of_decide_eq_false h1
              have b : ¬((compList u).length = k' + 1) := of_decide_eq_false h2
              omega)
          · exact decide_eq_true (by have b := of_decide_eq_true h2; omega)
          · exact decide_eq_true (by have a := of_decide_eq_true h1; omega)
          · exact decide_eq_true (by have a := of_decide_eq_true h1; omega)
        rw [hpred, hsplit_len (List.finRange n) _ _ (fun u _ ⟨h1, h2⟩ => by
          have a := of_decide_eq_true h1; have b := of_decide_eq_true h2; omega), ih]
        congr 1
        -- Show |{u : (compList u).length = k'+1}| = (k'+1) * m(k'+1)
        let S := (List.finRange n).filter (fun u => decide ((compList u).length = k' + 1))
        have hS_nodup : S.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
        have hS_mem : ∀ u : Fin n, u ∈ S ↔ (compList u).length = k' + 1 := by
          intro u; dsimp [S]; rw [List.mem_filter]
          exact ⟨fun ⟨_, h⟩ => of_decide_eq_true h, fun h => ⟨List.mem_finRange u, decide_eq_true h⟩⟩
        -- Bijection between Fin (m (k'+1)) × Fin (k'+1) and Fin S.length
        have fwd_mem : ∀ p : Fin (m (k' + 1)) × Fin (k' + 1),
            (compList (repsOfSize (k' + 1))[p.1.val])[p.2.val]'(Nat.lt_of_lt_of_eq p.2.isLt
              ((repsOfSize_mem (k' + 1) _).mp (List.getElem_mem _)).2.symm) ∈ S := by
          intro ⟨j, i⟩
          let r := (repsOfSize (k' + 1))[j.val]'j.isLt
          have hr_prop : rep r = r ∧ (compList r).length = k' + 1 :=
            (repsOfSize_mem (k' + 1) r).mp (List.getElem_mem _)
          let u := (compList r)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hr_prop.2.symm)
          have hu_rel : WeakRel (edgeOf ω) r u := (compList_mem r u).mp (List.getElem_mem _)
          exact (hS_mem u).mpr (by rw [← compList_eq hu_rel]; exact hr_prop.2)
        let fwd : Fin (m (k' + 1)) × Fin (k' + 1) → Fin S.length := fun p =>
          ⟨Classical.choose (List.getElem_of_mem (fwd_mem p)),
           (Classical.choose_spec (List.getElem_of_mem (fwd_mem p))).1⟩
        have hfwd_get : ∀ p : Fin (m (k' + 1)) × Fin (k' + 1),
            S[(fwd p).val]'(fwd p).isLt =
              (compList (repsOfSize (k' + 1))[p.1.val])[p.2.val]'(Nat.lt_of_lt_of_eq p.2.isLt
                ((repsOfSize_mem (k' + 1) _).mp (List.getElem_mem _)).2.symm) := fun p =>
          (Classical.choose_spec (List.getElem_of_mem (fwd_mem p))).2
        have hfwd_inj : Function.Injective fwd := by
          intro ⟨j1, i1⟩ ⟨j2, i2⟩ h12
          have heq : S[(fwd (j1, i1)).val]'(fwd (j1, i1)).isLt =
              S[(fwd (j2, i2)).val]'(fwd (j2, i2)).isLt := by
            congr 1; exact congrArg Fin.val h12
          rw [hfwd_get, hfwd_get] at heq
          let r1 := (repsOfSize (k' + 1))[j1.val]'j1.isLt
          let r2 := (repsOfSize (k' + 1))[j2.val]'j2.isLt
          have hr1 : rep r1 = r1 := ((repsOfSize_mem (k' + 1) r1).mp (List.getElem_mem _)).1
          have hr2 : rep r2 = r2 := ((repsOfSize_mem (k' + 1) r2).mp (List.getElem_mem _)).1
          have hr1_len : (compList r1).length = k' + 1 := ((repsOfSize_mem (k' + 1) r1).mp (List.getElem_mem _)).2
          have hr2_len : (compList r2).length = k' + 1 := ((repsOfSize_mem (k' + 1) r2).mp (List.getElem_mem _)).2
          have hrel1 : WeakRel (edgeOf ω) r1 ((compList r1)[i1.val]'(Nat.lt_of_lt_of_eq i1.isLt hr1_len.symm)) :=
            (compList_mem r1 _).mp (List.getElem_mem _)
          have hrel2 : WeakRel (edgeOf ω) r2 ((compList r2)[i2.val]'(Nat.lt_of_lt_of_eq i2.isLt hr2_len.symm)) :=
            (compList_mem r2 _).mp (List.getElem_mem _)
          have hr12 : r1 = r2 := by
            rw [← hr1, ← hr2, rep_eq_of_rel hrel1, heq, ← rep_eq_of_rel hrel2]
          have hj : j1 = j2 := Fin.ext (nodup_getElem_inj' (repsOfSize_nodup (k' + 1)) _ _ hr12)
          subst hj
          have hi : i1 = i2 := Fin.ext (nodup_getElem_inj' (compList_nodup r1) _ _ heq)
          exact Prod.ext rfl hi
        have hfwd_surj : Function.Surjective fwd := by
          intro idx
          let u := S[idx.val]'idx.isLt
          have hu_len : (compList u).length = k' + 1 := (hS_mem u).mp (List.getElem_mem _)
          let r := rep u
          have hr_len : (compList r).length = k' + 1 := by
            rw [← compList_eq (rep_rel u)]; exact hu_len
          have hr_mem : r ∈ repsOfSize (k' + 1) :=
            (repsOfSize_mem (k' + 1) r).mpr ⟨rep_idem u, hr_len⟩
          obtain ⟨j, hj, hget_r⟩ := List.getElem_of_mem hr_mem
          have hu_mem : u ∈ compList r := (compList_mem r u).mpr (weakRel_symm (rep_rel u))
          obtain ⟨i, hi, hget_u⟩ := List.getElem_of_mem hu_mem
          have hi' : i < k' + 1 := Nat.lt_of_lt_of_eq hi hr_len
          refine ⟨(⟨j, hj⟩, ⟨i, hi'⟩), ?_⟩
          apply Fin.ext
          apply nodup_getElem_inj' hS_nodup
          rw [hfwd_get]
          have aux_get : ∀ {a b : Fin n} (hab : a = b) {x : Nat}
              (h1 : x < (compList a).length) (h2 : x < (compList b).length),
              (compList a)[x] = (compList b)[x] := by
            intro a b hab x _ _; subst hab; rfl
          rw [aux_get hget_r _ hi, hget_u]
        have hle1 : (k' + 1) * m (k' + 1) ≤ S.length := by
          obtain ⟨dec, hdec_inj⟩ := cardGe_prod (cardGe_fin (m (k' + 1))) (cardGe_fin (k' + 1))
          have : m (k' + 1) * (k' + 1) ≤ S.length :=
            fin_inj_le (fun x => fwd (dec x)) (fun a b h => hdec_inj (hfwd_inj h))
          rw [Nat.mul_comm]; exact this
        have hle2 : S.length ≤ (k' + 1) * m (k' + 1) := by
          let bwd : Fin S.length → Fin (m (k' + 1)) × Fin (k' + 1) :=
            fun idx => Classical.choose (hfwd_surj idx)
          have hbwd_inj : Function.Injective bwd := fun a b hab => by
            have ha := Classical.choose_spec (hfwd_surj a)
            have hb := Classical.choose_spec (hfwd_surj b)
            exact ha.symm.trans ((congrArg fwd hab).trans hb)
          obtain ⟨enc, henc_inj⟩ := cardLe_prod (cardLe_fin (m (k' + 1))) (cardLe_fin (k' + 1))
          have : S.length ≤ m (k' + 1) * (k' + 1) :=
            fin_inj_le (fun x => enc (bwd x)) (fun a b h => hbwd_inj (henc_inj h))
          rw [Nat.mul_comm]; exact this
        exact Nat.le_antisymm hle2 hle1
    have hn_all : (List.finRange n).filter (fun u => decide ((compList u).length ≤ n)) = List.finRange n := by
      apply List.filter_eq_self.mpr
      intro u _; exact decide_eq_true (compList_le u)
    have h := hcount n
    rw [hn_all, List.length_finRange] at h
    exact h.symm
  -- 5. For each component representative r of size l, restrict ω to compList r and bound |EvoAut| ≤ maxSimpleBound l
  let compEmb (r : Fin n) : Fin (compList r).length → Fin n := fun i => (compList r)[i.val]'i.isLt
  let compOmega (r : Fin n) : Fin (compList r).length → Fin (compList r).length → K :=
    fun i j => ω (compEmb r i) (compEmb r j)
  have comp_aut_cardLe : ∀ r : Fin n, CardLe (EvoAut (compOmega r)) (maxSimpleBound (compList r).length) := by
    intro r
    have hpos := compList_pos r
    -- IsPerfect (compOmega r)
    have hperf_r : IsPerfect (compOmega r) := by
      obtain ⟨ω_inv, hright, hleft⟩ := hperf
      refine ⟨fun i j => ω_inv (compEmb r i) (compEmb r j), ?_, ?_⟩
      · intro i k
        have hfull := hright (compEmb r i) (compEmb r k)
        have hzero : ∀ u : Fin n, decide (WeakRel (edgeOf ω) r u) = false →
            mul (ω (compEmb r i) u) (ω_inv u (compEmb r k)) = zero := by
          intro u hu
          have hnot : ¬ WeakRel (edgeOf ω) r u := of_decide_eq_false hu
          have hω0 : ω (compEmb r i) u = zero := by
            apply Classical.byContradiction; intro hne
            have hrel_i : WeakRel (edgeOf ω) r (compEmb r i) := (compList_mem r _).mp (List.getElem_mem _)
            exact hnot (weakRel_trans hrel_i ⟨Walk.fwd hne (Walk.nil u)⟩)
          rw [hω0, zero_mul]
        have hfilt := finSum_eq_filter_finSum (fun u => decide (WeakRel (edgeOf ω) r u))
          (fun u => mul (ω (compEmb r i) u) (ω_inv u (compEmb r k))) hzero
        rw [hfilt] at hfull
        have hdec : (compEmb r i = compEmb r k) ↔ (i = k) :=
          ⟨fun h => Fin.ext (nodup_getElem_inj' (compList_nodup r) _ _ h), fun h => h ▸ rfl⟩
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte] at hfull ⊢; exact hfull
        · have hne : compEmb r i ≠ compEmb r k := fun h => hik (hdec.mp h)
          simp only [hne, hik, ↓reduceIte] at hfull ⊢; exact hfull
      · intro i k
        have hfull := hleft (compEmb r i) (compEmb r k)
        have hzero : ∀ u : Fin n, decide (WeakRel (edgeOf ω) r u) = false →
            mul (ω_inv (compEmb r i) u) (ω u (compEmb r k)) = zero := by
          intro u hu
          have hnot : ¬ WeakRel (edgeOf ω) r u := of_decide_eq_false hu
          have hω0 : ω u (compEmb r k) = zero := by
            apply Classical.byContradiction; intro hne
            have hrel_k : WeakRel (edgeOf ω) r (compEmb r k) := (compList_mem r _).mp (List.getElem_mem _)
            exact hnot (weakRel_trans hrel_k ⟨Walk.bwd hne (Walk.nil u)⟩)
          rw [hω0, mul_zero]
        have hfilt := finSum_eq_filter_finSum (fun u => decide (WeakRel (edgeOf ω) r u))
          (fun u => mul (ω_inv (compEmb r i) u) (ω u (compEmb r k))) hzero
        rw [hfilt] at hfull
        have hdec : (compEmb r i = compEmb r k) ↔ (i = k) :=
          ⟨fun h => Fin.ext (nodup_getElem_inj' (compList_nodup r) _ _ h), fun h => h ▸ rfl⟩
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte] at hfull ⊢; exact hfull
        · have hne : compEmb r i ≠ compEmb r k := fun h => hik (hdec.mp h)
          simp only [hne, hik, ↓reduceIte] at hfull ⊢; exact hfull
    -- WeaklyConnected (edgeOf (compOmega r))
    have hwc_r : WeaklyConnected (edgeOf (compOmega r)) := by
      intro i j
      have hri : WeakRel (edgeOf ω) r (compEmb r i) := (compList_mem r _).mp (List.getElem_mem _)
      have hrj : WeakRel (edgeOf ω) r (compEmb r j) := (compList_mem r _).mp (List.getElem_mem _)
      obtain ⟨p⟩ := weakRel_trans (weakRel_symm hri) hrj
      -- Lift any walk in ω starting inside compList r to a walk in compOmega r
      have lift : ∀ {u v : Fin n} (q : Walk (edgeOf ω) u v)
          (a : Fin (compList r).length) (ha : compEmb r a = u)
          (b : Fin (compList r).length) (hb : compEmb r b = v),
          Nonempty (Walk (edgeOf (compOmega r)) a b) := by
        intro u v q
        induction q with
        | nil u =>
          intro a ha b hb
          have hab : a = b := Fin.ext (nodup_getElem_inj' (compList_nodup r) _ _ (ha.trans hb.symm))
          subst hab; exact ⟨Walk.nil a⟩
        | @fwd u w v e rest ih =>
          intro a ha b hb
          have hru : WeakRel (edgeOf ω) r u := ha ▸ (compList_mem r _).mp (List.getElem_mem _)
          have hrw : WeakRel (edgeOf ω) r w := weakRel_trans hru ⟨Walk.fwd e (Walk.nil w)⟩
          obtain ⟨c, hc, hget_c⟩ := List.getElem_of_mem ((compList_mem r w).mpr hrw)
          obtain ⟨q'⟩ := ih ⟨c, hc⟩ hget_c b hb
          have he' : edgeOf (compOmega r) a ⟨c, hc⟩ := by
            dsimp [edgeOf, compOmega]; rw [ha]; dsimp [compEmb]; rw [hget_c]; exact e
          exact ⟨Walk.fwd he' q'⟩
        | @bwd u w v e rest ih =>
          intro a ha b hb
          have hru : WeakRel (edgeOf ω) r u := ha ▸ (compList_mem r _).mp (List.getElem_mem _)
          have hrw : WeakRel (edgeOf ω) r w := weakRel_trans hru ⟨Walk.bwd e (Walk.nil w)⟩
          obtain ⟨c, hc, hget_c⟩ := List.getElem_of_mem ((compList_mem r w).mpr hrw)
          obtain ⟨q'⟩ := ih ⟨c, hc⟩ hget_c b hb
          have he' : edgeOf (compOmega r) ⟨c, hc⟩ a := by
            dsimp [edgeOf, compOmega]; rw [ha]; dsimp [compEmb]; rw [hget_c]; exact e
          exact ⟨Walk.bwd he' q'⟩
      exact lift p i rfl j rfl
    exact indec_perfect_aut_cardLe hpos hperf_r hwc_r
  -- 6. For any size l (1 ≤ l ≤ n) and any two reps r1, r2 of size l, get an injection from EvoIso to Fin (maxSimpleBound l)
  let compEmbL (l : Nat) (r : Fin n) (hr : (compList r).length = l) : Fin l → Fin n :=
    fun i => (compList r)[i.val]'(Nat.lt_of_lt_of_eq i.isLt hr.symm)
  let compOmegaL (l : Nat) (r : Fin n) (hr : (compList r).length = l) : Fin l → Fin l → K :=
    fun i j => ω (compEmbL l r hr i) (compEmbL l r hr j)
  have compIso_cardLe : ∀ (l : Nat) (r1 r2 : Fin n)
      (h1 : (compList r1).length = l) (h2 : (compList r2).length = l),
      CardLe (EvoIso (compOmegaL l r1 h1) (compOmegaL l r2 h2)) (maxSimpleBound l) := by
    intro l r1 r2 h1 h2
    have hcard := comp_aut_cardLe r1
    subst h1
    exact evoIso_cardLe_aut hcard
  -- 7. Encode each φ : EvoAut ω into the product over l ∈ {1..n} of
  --    (Bijection on Fin (m l)) × (Fin (m l) → Fin (maxSimpleBound l))
  let Target (idx : Fin n) : Type :=
    let l := idx.val + 1
    { π : Fin (m l) → Fin (m l) // Bijective π } × (Fin (m l) → Fin (maxSimpleBound l))
  let Bound (idx : Fin n) : Nat :=
    let l := idx.val + 1
    maxSimpleBound l ^ m l * fact (m l)
  have hTarget_card : ∀ idx : Fin n, CardLe (Target idx) (Bound idx) := by
    intro idx
    let l := idx.val + 1
    have h1 := cardLe_bij_fin (m l)
    have h2 := cardLe_fun_fin (k := m l) (cardLe_fin (maxSimpleBound l))
    have hprod := cardLe_prod h1 h2
    rw [Nat.mul_comm] at hprod
    exact hprod
  have hPi_card : CardLe ((idx : Fin n) → Target idx) (partProdMax m n) := by
    have h := cardLe_pi_fin hTarget_card
    rw [finProd_eq_partProdMax m n] at h
    exact h
  -- Helper: position of u in compList r
  let posInComp (r : Fin n) (u : Fin n) (hu : u ∈ compList r) : Fin (compList r).length :=
    ⟨Classical.choose (List.getElem_of_mem hu), (Classical.choose_spec (List.getElem_of_mem hu)).1⟩
  have posInComp_get : ∀ r u (hu : u ∈ compList r),
      (compList r)[(posInComp r u hu).val]'(posInComp r u hu).isLt = u := fun r u hu =>
    (Classical.choose_spec (List.getElem_of_mem hu)).2
  -- Helper: position of r in repsOfSize l
  let posInReps (l : Nat) (r : Fin n) (hr : r ∈ repsOfSize l) : Fin (m l) :=
    ⟨Classical.choose (List.getElem_of_mem hr), (Classical.choose_spec (List.getElem_of_mem hr)).1⟩
  have posInReps_get : ∀ l r (hr : r ∈ repsOfSize l),
      (repsOfSize l)[(posInReps l r hr).val]'(posInReps l r hr).isLt = r := fun l r hr =>
    (Classical.choose_spec (List.getElem_of_mem hr)).2
  -- Helper: GraphAut preserves component size
  have hσ_compLen : ∀ (σ : GraphAut (edgeOf ω)) (u : Fin n),
      (compList (σ.val u)).length = (compList u).length := by
    intro σ u
    have hf_mem : ∀ i : Fin (compList u).length,
        σ.val (compList u)[i.val] ∈ compList (σ.val u) := fun i =>
      (compList_mem _ _).mpr (weakRel_map σ ((compList_mem u _).mp (List.getElem_mem _)))
    let f : Fin (compList u).length → Fin (compList (σ.val u)).length := fun i =>
      posInComp (σ.val u) (σ.val (compList u)[i.val]) (hf_mem i)
    have hf_inj : Function.Injective f := fun i j hij => by
      have hv := congrArg Fin.val hij
      have h1 := posInComp_get (σ.val u) (σ.val (compList u)[i.val]) (hf_mem i)
      have h2 := posInComp_get (σ.val u) (σ.val (compList u)[j.val]) (hf_mem j)
      have hσeq : σ.val (compList u)[i.val] = σ.val (compList u)[j.val] := by
        rw [← h1, ← h2]; exact getElem_eq_of_idx_eq _ _ hv
      exact Fin.ext (nodup_getElem_inj' (compList_nodup u) _ _ (σ.property.1.1 hσeq))
    have hle1 : (compList u).length ≤ (compList (σ.val u)).length := fin_inj_le f hf_inj
    -- Reverse using σ⁻¹
    let σInv : Fin n → Fin n := fun y => Classical.choose (σ.property.1.2 y)
    have hσ_inv : ∀ y, σ.val (σInv y) = y := fun y => Classical.choose_spec (σ.property.1.2 y)
    have hinv_σ : ∀ x, σInv (σ.val x) = x := fun x => σ.property.1.1 (hσ_inv (σ.val x))
    have hσInv_bij : Bijective σInv :=
      ⟨fun a b h => by rw [← hσ_inv a, ← hσ_inv b, h], fun x => ⟨σ.val x, hinv_σ x⟩⟩
    have hσInv_edge : ∀ a b, edgeOf ω a b ↔ edgeOf ω (σInv a) (σInv b) := fun a b => by
      have := σ.property.2 (σInv a) (σInv b); rw [hσ_inv a, hσ_inv b] at this; exact this.symm
    let σ' : GraphAut (edgeOf ω) := ⟨σInv, hσInv_bij, hσInv_edge⟩
    have hg_mem : ∀ i : Fin (compList (σ.val u)).length,
        σInv (compList (σ.val u))[i.val] ∈ compList u := fun i => by
      have hw : WeakRel (edgeOf ω) (σ.val u) (compList (σ.val u))[i.val] :=
        (compList_mem _ _).mp (List.getElem_mem _)
      have := weakRel_map σ' hw
      dsimp [σ'] at this; rw [hinv_σ u] at this
      exact (compList_mem u _).mpr this
    let g : Fin (compList (σ.val u)).length → Fin (compList u).length := fun i =>
      posInComp u (σInv (compList (σ.val u))[i.val]) (hg_mem i)
    have hg_inj : Function.Injective g := fun i j hij => by
      have hv := congrArg Fin.val hij
      have h1 := posInComp_get u (σInv (compList (σ.val u))[i.val]) (hg_mem i)
      have h2 := posInComp_get u (σInv (compList (σ.val u))[j.val]) (hg_mem j)
      have heq : σInv (compList (σ.val u))[i.val] = σInv (compList (σ.val u))[j.val] := by
        rw [← h1, ← h2]; exact getElem_eq_of_idx_eq _ _ hv
      exact Fin.ext (nodup_getElem_inj' (compList_nodup (σ.val u)) _ _ (hσInv_bij.1 heq))
    have hle2 : (compList (σ.val u)).length ≤ (compList u).length := fin_inj_le g hg_inj
    omega
  -- Helper: extract the component permutation and component isomorphism of φ : EvoAut ω
  have hπ_mem : ∀ (φ : EvoAut ω) (l : Nat) (j : Fin (m l)),
      rep ((Classical.choose (monomial_of_aut hperf φ)).val (repsOfSize l)[j.val]) ∈ repsOfSize l := by
    intro φ l j
    let σ := Classical.choose (monomial_of_aut hperf φ)
    let r := (repsOfSize l)[j.val]'j.isLt
    have hr : rep r = r ∧ (compList r).length = l :=
      (repsOfSize_mem l r).mp (List.getElem_mem _)
    have hr'_len : (compList (rep (σ.val r))).length = l := by
      rw [← compList_eq (rep_rel (σ.val r)), hσ_compLen σ r, hr.2]
    exact (repsOfSize_mem l _).mpr ⟨rep_idem _, hr'_len⟩
  let compPi (φ : EvoAut ω) (l : Nat) (j : Fin (m l)) : Fin (m l) :=
    posInReps l (rep ((Classical.choose (monomial_of_aut hperf φ)).val (repsOfSize l)[j.val])) (hπ_mem φ l j)
  have hcompPi_len : ∀ (l : Nat) (j : Fin (m l)), (compList (repsOfSize l)[j.val]).length = l :=
    fun l j => ((repsOfSize_mem l _).mp (List.getElem_mem _)).2
  let compIso (φ : EvoAut ω) (l : Nat) (j : Fin (m l)) :
      EvoIso (compOmegaL l (repsOfSize l)[j.val] (hcompPi_len l j))
             (compOmegaL l (repsOfSize l)[(compPi φ l j).val] (hcompPi_len l (compPi φ l j))) :=
    let σ := Classical.choose (monomial_of_aut hperf φ)
    let hσt := Classical.choose_spec (monomial_of_aut hperf φ)
    let t := Classical.choose hσt
    let ht_spec := Classical.choose_spec hσt
    let r := (repsOfSize l)[j.val]'j.isLt
    let r' := (repsOfSize l)[(compPi φ l j).val]'(compPi φ l j).isLt
    have hr'_eq : r' = rep (σ.val r) := posInReps_get l (rep (σ.val r)) (hπ_mem φ l j)
    have hσu_mem : ∀ i : Fin l, σ.val (compEmbL l r (hcompPi_len l j) i) ∈ compList r' := fun i => by
      have hu : WeakRel (edgeOf ω) r (compEmbL l r (hcompPi_len l j) i) :=
        (compList_mem r _).mp (List.getElem_mem _)
      rw [hr'_eq]
      exact (compList_mem _ _).mpr (weakRel_trans (weakRel_symm (rep_rel _)) (weakRel_map σ hu))
    let τ : Fin l → Fin l := fun i =>
      ⟨(posInComp r' (σ.val (compEmbL l r (hcompPi_len l j) i)) (hσu_mem i)).val,
       Nat.lt_of_lt_of_eq (posInComp r' (σ.val (compEmbL l r (hcompPi_len l j) i)) (hσu_mem i)).isLt
         (hcompPi_len l (compPi φ l j))⟩
    have hτ_get : ∀ i : Fin l,
        compEmbL l r' (hcompPi_len l (compPi φ l j)) (τ i) = σ.val (compEmbL l r (hcompPi_len l j) i) :=
      fun i => posInComp_get r' (σ.val (compEmbL l r (hcompPi_len l j) i)) (hσu_mem i)
    have hτ_inj : Function.Injective τ := fun i1 i2 h12 => by
      have h1 := hτ_get i1
      have h2 := hτ_get i2
      have hσeq : σ.val (compEmbL l r (hcompPi_len l j) i1) = σ.val (compEmbL l r (hcompPi_len l j) i2) := by
        rw [← h1, ← h2, h12]
      exact Fin.ext (nodup_getElem_inj' (compList_nodup r) _ _ (σ.property.1.1 hσeq))
    have hτ_bij : Bijective τ := ⟨hτ_inj, fin_inj_surj τ hτ_inj⟩
    let s : Fin l → K := fun i => t (compEmbL l r (hcompPi_len l j) i)
    have hs : ∀ i, s i ≠ zero := fun i => ht_spec.1 _
    have heq_iso : ∀ a b, mul (npow (s a) 2) (compOmegaL l r' (hcompPi_len l (compPi φ l j)) (τ a) (τ b)) =
        mul (s b) (compOmegaL l r (hcompPi_len l j) a b) := fun a b => by
      dsimp [s, compOmegaL]
      rw [hτ_get a, hτ_get b]
      exact ht_spec.2.2 _ _
    ⟨(τ, s), hτ_bij, hs, heq_iso⟩
  have hcompIso_fst_get : ∀ (φ : EvoAut ω) (l : Nat) (j : Fin (m l)) (i : Fin l),
      compEmbL l (repsOfSize l)[(compPi φ l j).val] (hcompPi_len l (compPi φ l j)) ((compIso φ l j).val.1 i) =
        (Classical.choose (monomial_of_aut hperf φ)).val (compEmbL l (repsOfSize l)[j.val] (hcompPi_len l j) i) := by
    intro φ l j i
    let σ := Classical.choose (monomial_of_aut hperf φ)
    let r := (repsOfSize l)[j.val]'j.isLt
    let r' := (repsOfSize l)[(compPi φ l j).val]'(compPi φ l j).isLt
    have hr'_eq : r' = rep (σ.val r) := posInReps_get l (rep (σ.val r)) (hπ_mem φ l j)
    have hmem : σ.val (compEmbL l r (hcompPi_len l j) i) ∈ compList r' := by
      have hu : WeakRel (edgeOf ω) r (compEmbL l r (hcompPi_len l j) i) :=
        (compList_mem r _).mp (List.getElem_mem _)
      rw [hr'_eq]
      exact (compList_mem _ _).mpr (weakRel_trans (weakRel_symm (rep_rel _)) (weakRel_map σ hu))
    exact posInComp_get r' (σ.val (compEmbL l r (hcompPi_len l j) i)) hmem
  have hcompIso_snd : ∀ (φ : EvoAut ω) (l : Nat) (j : Fin (m l)) (i : Fin l),
      (compIso φ l j).val.2 i =
        Classical.choose (Classical.choose_spec (monomial_of_aut hperf φ))
          (compEmbL l (repsOfSize l)[j.val] (hcompPi_len l j) i) :=
    fun _ _ _ _ => rfl
  -- Define the encoding of φ : EvoAut ω
  let encode : EvoAut ω → ((idx : Fin n) → Target idx) := fun φ idx =>
    let l := idx.val + 1
    let σ := Classical.choose (monomial_of_aut hperf φ)
    have hπ_inj : Function.Injective (compPi φ l) := fun j1 j2 h12 => by
      let r1 := (repsOfSize l)[j1.val]'j1.isLt
      let r2 := (repsOfSize l)[j2.val]'j2.isLt
      have h1 := posInReps_get l (rep (σ.val r1)) (hπ_mem φ l j1)
      have h2 := posInReps_get l (rep (σ.val r2)) (hπ_mem φ l j2)
      have hrep_eq : rep (σ.val r1) = rep (σ.val r2) := by
        rw [← h1, ← h2]; exact getElem_eq_of_idx_eq _ _ (congrArg Fin.val h12)
      have hrel_σ : WeakRel (edgeOf ω) (σ.val r1) (σ.val r2) := rel_of_rep_eq hrep_eq
      let σInv : Fin n → Fin n := fun y => Classical.choose (σ.property.1.2 y)
      have hσ_inv : ∀ y, σ.val (σInv y) = y := fun y => Classical.choose_spec (σ.property.1.2 y)
      have hinv_σ : ∀ x, σInv (σ.val x) = x := fun x => σ.property.1.1 (hσ_inv (σ.val x))
      let σ' : GraphAut (edgeOf ω) :=
        ⟨σInv, ⟨fun a b h => by rw [← hσ_inv a, ← hσ_inv b, h], fun x => ⟨σ.val x, hinv_σ x⟩⟩,
         fun a b => by have := σ.property.2 (σInv a) (σInv b); rw [hσ_inv a, hσ_inv b] at this; exact this.symm⟩
      have hrel : WeakRel (edgeOf ω) r1 r2 := by
        have := weakRel_map σ' hrel_σ
        dsimp [σ'] at this; rw [hinv_σ r1, hinv_σ r2] at this; exact this
      have hr1 : rep r1 = r1 := ((repsOfSize_mem l r1).mp (List.getElem_mem _)).1
      have hr2 : rep r2 = r2 := ((repsOfSize_mem l r2).mp (List.getElem_mem _)).1
      have hr12 : r1 = r2 := by rw [← hr1, ← hr2]; exact rep_eq_of_rel hrel
      exact Fin.ext (nodup_getElem_inj' (repsOfSize_nodup l) _ _ hr12)
    (⟨compPi φ l, ⟨hπ_inj, fin_inj_surj _ hπ_inj⟩⟩,
     fun j => Classical.choose (compIso_cardLe l (repsOfSize l)[j.val] (repsOfSize l)[(compPi φ l j).val]
       (hcompPi_len l j) (hcompPi_len l (compPi φ l j))) (compIso φ l j))
  -- 8. Prove encode is injective
  have henc_inj : Function.Injective encode := by
    intro φ₁ φ₂ h12
    apply EvoAut.eq_of_stdBasis
    intro u
    let l := (compList u).length
    have hl_pos : 1 ≤ l := compList_pos u
    have hl_le : l ≤ n := compList_le u
    let idx : Fin n := ⟨l - 1, by omega⟩
    have hl_eq : idx.val + 1 = l := by dsimp [idx]; omega
    have hidx := congrFun h12 idx
    have hπ_eq : compPi φ₁ (idx.val + 1) = compPi φ₂ (idx.val + 1) :=
      congrArg (fun p => p.1.val) hidx
    have hcode_eq : (encode φ₁ idx).2 = (encode φ₂ idx).2 :=
      congrArg Prod.snd hidx
    let r := rep u
    have hr_len : (compList r).length = idx.val + 1 := by
      rw [hl_eq, ← compList_eq (rep_rel u)]
    have hr_mem : r ∈ repsOfSize (idx.val + 1) :=
      (repsOfSize_mem (idx.val + 1) r).mpr ⟨rep_idem u, hr_len⟩
    let j : Fin (m (idx.val + 1)) := posInReps (idx.val + 1) r hr_mem
    have hj_get : (repsOfSize (idx.val + 1))[j.val]'j.isLt = r := posInReps_get (idx.val + 1) r hr_mem
    have hπj : compPi φ₁ (idx.val + 1) j = compPi φ₂ (idx.val + 1) j := congrFun hπ_eq j
    have hcj : (encode φ₁ idx).2 j = (encode φ₂ idx).2 j := congrFun hcode_eq j
    have h_iso_eq :
        ∀ {j1 j2 : Fin (m (idx.val + 1))} (hjeq : j1 = j2)
          (x : EvoIso (compOmegaL (idx.val + 1) (repsOfSize (idx.val + 1))[j.val] (hcompPi_len (idx.val + 1) j))
                      (compOmegaL (idx.val + 1) (repsOfSize (idx.val + 1))[j1.val] (hcompPi_len (idx.val + 1) j1)))
          (y : EvoIso (compOmegaL (idx.val + 1) (repsOfSize (idx.val + 1))[j.val] (hcompPi_len (idx.val + 1) j))
                      (compOmegaL (idx.val + 1) (repsOfSize (idx.val + 1))[j2.val] (hcompPi_len (idx.val + 1) j2))),
          Classical.choose (compIso_cardLe (idx.val + 1) _ _ (hcompPi_len (idx.val + 1) j) (hcompPi_len (idx.val + 1) j1)) x =
          Classical.choose (compIso_cardLe (idx.val + 1) _ _ (hcompPi_len (idx.val + 1) j) (hcompPi_len (idx.val + 1) j2)) y →
          x.val = y.val := by
      intro j1 j2 hjeq x y hxy
      subst hjeq
      have hinj := Classical.choose_spec
        (compIso_cardLe (idx.val + 1) _ _ (hcompPi_len (idx.val + 1) j) (hcompPi_len (idx.val + 1) j1))
      exact congrArg Subtype.val (hinj hxy)
    have hpair : (compIso φ₁ (idx.val + 1) j).val = (compIso φ₂ (idx.val + 1) j).val :=
      h_iso_eq hπj (compIso φ₁ (idx.val + 1) j) (compIso φ₂ (idx.val + 1) j) hcj
    have hτ_eq := congrArg Prod.fst hpair
    have hs_eq := congrArg Prod.snd hpair
    -- Evaluate at the index i of u in compList r1
    let r1 := (repsOfSize (idx.val + 1))[j.val]'j.isLt
    have hu_in_r1 : u ∈ compList r1 := by
      dsimp [r1]; rw [hj_get]; exact (compList_mem r u).mpr (weakRel_symm (rep_rel u))
    let i : Fin (idx.val + 1) :=
      ⟨(posInComp r1 u hu_in_r1).val, Nat.lt_of_lt_of_eq (posInComp r1 u hu_in_r1).isLt (hcompPi_len (idx.val + 1) j)⟩
    have hi_emb : compEmbL (idx.val + 1) r1 (hcompPi_len (idx.val + 1) j) i = u := posInComp_get r1 u hu_in_r1
    let σ₁ := Classical.choose (monomial_of_aut hperf φ₁)
    let t₁ := Classical.choose (Classical.choose_spec (monomial_of_aut hperf φ₁))
    have ht₁ := Classical.choose_spec (Classical.choose_spec (monomial_of_aut hperf φ₁))
    let σ₂ := Classical.choose (monomial_of_aut hperf φ₂)
    let t₂ := Classical.choose (Classical.choose_spec (monomial_of_aut hperf φ₂))
    have ht₂ := Classical.choose_spec (Classical.choose_spec (monomial_of_aut hperf φ₂))
    have ht_u : t₁ u = t₂ u := by
      have h := congrFun hs_eq i
      rw [hcompIso_snd φ₁, hcompIso_snd φ₂, hi_emb] at h
      exact h
    have hσ_u : σ₁.val u = σ₂.val u := by
      have hτi := congrFun hτ_eq i
      have h1 := hcompIso_fst_get φ₁ (idx.val + 1) j i
      have h2 := hcompIso_fst_get φ₂ (idx.val + 1) j i
      rw [hi_emb] at h1 h2
      rw [← h1, ← h2]
      have aux_emb : ∀ {j1 j2 : Fin (m (idx.val + 1))} (hjeq : j1 = j2) {p q : Fin (idx.val + 1)},
          p = q →
          compEmbL (idx.val + 1) (repsOfSize (idx.val + 1))[j1.val] (hcompPi_len (idx.val + 1) j1) p =
          compEmbL (idx.val + 1) (repsOfSize (idx.val + 1))[j2.val] (hcompPi_len (idx.val + 1) j2) q := by
        intro j1 j2 hjeq p q hpq; subst hjeq; subst hpq; rfl
      exact aux_emb hπj hτi
    rw [ht₁.2.1 u, ht₂.2.1 u]
    exact Eq.trans (congrArg (fun c => vecSmul c (stdBasis (σ₁.val u))) ht_u)
      (congrArg (fun v => vecSmul (t₂ u) (stdBasis v)) hσ_u)
  -- 9. Combine with partProdMax_le_maxPerfectVal!
  have hle_prod : CardLe (EvoAut ω) (partProdMax m n) :=
    cardLe_of_inj encode henc_inj hPi_card
  have hbound := partProdMax_le_maxPerfectVal m n
  rw [hpartSum] at hbound
  exact cardLe_mono hbound hle_prod

/-! ## Section 7: Exact Attainment, Formula Identity, and Master Theorems for Conjectures 3 & 4 -/

/-- A field `K` has characteristic zero if every positive integer `m ≥ 1` maps to a nonzero element. -/
def CharZero (K : Type) [KField K] : Prop :=
  ∀ m : Nat, 1 ≤ m → ofNat (K := K) m ≠ zero

/-- A field `K` contains a primitive `N`-th root of unity. -/
def HasPrimRoot (K : Type) [KField K] (N : Nat) : Prop :=
  ∃ ζ : K, npow ζ N = one ∧ ∀ d : Nat, 1 ≤ d → d < N → npow ζ d ≠ one

theorem npow_add (a : K) (p q : Nat) : npow a (p + q) = mul (npow a p) (npow a q) := by
  induction q with
  | zero => simp [npow, mul_one]
  | succ q' ih =>
    rw [Nat.add_succ]
    dsimp [npow]
    rw [ih, mul_assoc]

theorem npow_mul (a : K) (p q : Nat) : npow a (p * q) = npow (npow a p) q := by
  induction q with
  | zero => simp [npow]
  | succ q' ih =>
    rw [Nat.mul_succ, npow_add, ih]
    rfl

theorem npow_one_eq (k : Nat) : npow (one : K) k = one := by
  induction k with
  | zero => rfl
  | succ k' ih => dsimp [npow]; rw [ih, one_mul]

theorem npow_ne_zero {a : K} (ha : a ≠ zero) : ∀ k : Nat, npow a k ≠ zero := by
  intro k
  induction k with
  | zero => exact fun h => zero_ne_one h.symm
  | succ k' ih =>
    dsimp [npow]
    intro h
    match mul_eq_zero h with
    | Or.inl h1 => exact ih h1
    | Or.inr h2 => exact ha h2

theorem finSum_const (n : Nat) (c : K) : finSum n (fun _ => c) = mul (ofNat n) c := by
  induction n with
  | zero => dsimp [finSum, ofNat]; rw [zero_mul]
  | succ k ih =>
    dsimp [finSum, ofNat]
    rw [ih, right_distrib, one_mul]

/-! ### 7.1 Cyclic Evolution Algebra `e_i^2 = e_{(i+1) mod n}` -/

def cycOmega (n : Nat) : Fin n → Fin n → K :=
  fun i j => if j.val = (i.val + 1) % n then one else zero

theorem cycOmega_perfect {n : Nat} (hn : 1 ≤ n) : IsPerfect (cycOmega (K := K) n) := by
  refine ⟨fun j k => if j.val = (k.val + 1) % n then one else zero, ?_, ?_⟩
  · intro i k
    let j0 : Fin n := ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
    rw [finSum_single j0]
    · dsimp [cycOmega, j0]
      simp only [↓reduceIte, one_mul]
      have hiff : ((i.val + 1) % n = (k.val + 1) % n) ↔ (i = k) := by
        constructor
        · intro h
          apply Fin.ext
          have hi := i.isLt; have hk := k.isLt
          by_cases h1 : i.val + 1 < n <;> by_cases h2 : k.val + 1 < n
          · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at h; omega
          · have hk' : k.val + 1 = n := by omega
            rw [Nat.mod_eq_of_lt h1, hk', Nat.mod_self] at h; omega
          · have hi' : i.val + 1 = n := by omega
            rw [hi', Nat.mod_self, Nat.mod_eq_of_lt h2] at h; omega
          · omega
        · intro h; subst h; rfl
      by_cases hik : i = k
      · subst hik; simp
      · have hne : (i.val + 1) % n ≠ (k.val + 1) % n := fun h => hik (hiff.mp h)
        simp [hik, hne]
    · intro j hj
      dsimp [cycOmega]
      have hne : j.val ≠ (i.val + 1) % n := fun h => hj (Fin.ext h)
      simp [hne, zero_mul]
  · intro i k
    let j0 : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn⟩
    have hj0_eq : (j0.val + 1) % n = i.val := by
      dsimp [j0]
      have hi := i.isLt
      by_cases hi0 : i.val = 0
      · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]
      · have h1 : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < n)]
        have : i.val - 1 + 1 = i.val := by omega
        rw [this, Nat.mod_eq_of_lt hi]
    rw [finSum_single j0]
    · dsimp [cycOmega]
      simp only [hj0_eq.symm, ↓reduceIte, one_mul]
      by_cases hik : i = k
      · subst hik; simp [hj0_eq]
      · have hne : k.val ≠ i.val := fun h => hik (Fin.ext h.symm)
        simp [hik, hj0_eq, hne]
    · intro j hj
      dsimp [cycOmega]
      have hne : i.val ≠ (j.val + 1) % n := by
        intro h
        apply hj; apply Fin.ext
        have hjlt := j.isLt; have hilt := i.isLt
        dsimp [j0]
        by_cases hj1 : j.val + 1 < n
        · rw [Nat.mod_eq_of_lt hj1] at h
          have : i.val + n - 1 = j.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjlt]
        · have hjn : j.val + 1 = n := by omega
          rw [hjn, Nat.mod_self] at h
          rw [h, Nat.zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
          omega
      simp [hne, zero_mul]

theorem cycOmega_stronglyConnected {n : Nat} (hn : 1 ≤ n) :
    StronglyConnected (edgeOf (cycOmega (K := K) n)) := by
  intro u v
  have step_edge : ∀ x : Fin n, edgeOf (cycOmega (K := K) n) x ⟨(x.val + 1) % n, Nat.mod_lt _ hn⟩ := by
    intro x; dsimp [edgeOf, cycOmega]; simp only [↓reduceIte]; exact fun h => zero_ne_one h.symm
  have reach_add : ∀ (d : Nat) (x : Fin n),
      DirPath (edgeOf (cycOmega (K := K) n)) x ⟨(x.val + d) % n, Nat.mod_lt _ hn⟩ := by
    intro d
    induction d with
    | zero =>
      intro x
      have hx : (⟨(x.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = x :=
        Fin.ext (by dsimp; exact Nat.mod_eq_of_lt x.isLt)
      rw [hx]; exact DirPath.nil x
    | succ d' ih =>
      intro x
      let x1 : Fin n := ⟨(x.val + 1) % n, Nat.mod_lt _ hn⟩
      have h1 := DirPath.step (step_edge x) (ih x1)
      have heq : (⟨(x1.val + d') % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨(x.val + (d' + 1)) % n, Nat.mod_lt _ hn⟩ := by
        apply Fin.ext; dsimp [x1]
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 d']
      rw [heq] at h1
      exact h1
  let d := (v.val + n - u.val) % n
  have hd : (u.val + d) % n = v.val := by
    dsimp [d]
    have hu := u.isLt; have hv := v.isLt
    rw [Nat.add_mod_mod]
    have h1 : u.val + (v.val + n - u.val) = v.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
  have hp := reach_add d u
  have hv_eq : (⟨(u.val + d) % n, Nat.mod_lt _ hn⟩ : Fin n) = v := Fin.ext hd
  rw [hv_eq] at hp
  exact hp

theorem cycOmega_simple {n : Nat} (hn : 1 ≤ n) : IsSimpleAlgebra (cycOmega (K := K) n) :=
  perfect_and_sc_implies_simple hn (cycOmega_perfect hn) (cycOmega_stronglyConnected hn)

theorem cycOmega_aut_cardGe {n : Nat} (hn : 1 ≤ n) (hζ : HasPrimRoot K (2 ^ n - 1)) :
    CardGe (EvoAut (cycOmega (K := K) n)) (cycOrder n) := by
  obtain ⟨ζ, hζN, hζprim⟩ := hζ
  have hζ_ne0 : ζ ≠ zero := by
    intro h0
    have hpow : npow ζ (2 ^ n - 1) = zero := by
      have hpos : 1 ≤ 2 ^ n - 1 := by
        have : 2 ≤ 2 ^ n := by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          rw [Nat.pow_succ]; have := pow2_pos m; omega
        omega
      obtain ⟨q, hq⟩ : ∃ q, 2 ^ n - 1 = q + 1 := ⟨2 ^ n - 2, by omega⟩
      rw [hq]; dsimp [npow]; rw [h0, mul_zero]
    rw [hζN] at hpow
    exact zero_ne_one hpow.symm
  let hmk : Fin n × Fin (2 ^ n - 1) → EvoAut (cycOmega (K := K) n) := fun ⟨r, k⟩ =>
    let τ : Fin n → Fin n := fun i => ⟨(i.val + r.val) % n, Nat.mod_lt _ hn⟩
    have hτ_inj : Function.Injective τ := by
      intro a b hab
      have hv := congrArg Fin.val hab; dsimp [τ] at hv
      have ha := a.isLt; have hb := b.isLt; have hr := r.isLt
      have hmod_sub : ∀ x : Nat, n ≤ x → x < 2 * n → x % n = x - n := by
        intro x h1 h2
        have hx : x = (x - n) + n := by omega
        calc x % n = ((x - n) + n) % n := congrArg (· % n) hx
        _ = (x - n) % n := Nat.add_mod_right _ _
        _ = x - n := Nat.mod_eq_of_lt (by omega)
      apply Fin.ext
      by_cases c1 : a.val + r.val < n <;> by_cases c2 : b.val + r.val < n
      · rw [Nat.mod_eq_of_lt c1, Nat.mod_eq_of_lt c2] at hv; omega
      · rw [Nat.mod_eq_of_lt c1, hmod_sub _ (by omega) (by omega)] at hv; omega
      · rw [hmod_sub _ (by omega) (by omega), Nat.mod_eq_of_lt c2] at hv; omega
      · rw [hmod_sub _ (by omega) (by omega), hmod_sub _ (by omega) (by omega)] at hv; omega
    have hτ_bij : Bijective τ := ⟨hτ_inj, fin_inj_surj τ hτ_inj⟩
    let s : Fin n → K := fun i => npow ζ (k.val * 2 ^ i.val)
    have hs : ∀ i, s i ≠ zero := fun i => npow_ne_zero hζ_ne0 _
    have heq : ∀ a b, mul (npow (s a) 2) (cycOmega n (τ a) (τ b)) = mul (s b) (cycOmega n a b) := by
      intro a b
      have hiff : ((τ b).val = ((τ a).val + 1) % n) ↔ (b.val = (a.val + 1) % n) := by
        dsimp [τ]
        constructor
        · intro h
          rw [Nat.mod_add_mod] at h
          have ha1 : (a.val + 1) % n < n := Nat.mod_lt _ hn
          have h' : (b.val + r.val) % n = ((a.val + 1) % n + r.val) % n := by
            rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 r.val, ← Nat.add_assoc]; exact h
          exact congrArg Fin.val (hτ_inj (Fin.ext h' : τ b = τ ⟨(a.val + 1) % n, ha1⟩))
        · intro h
          rw [h, Nat.mod_add_mod, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 r.val, ← Nat.add_assoc]
      dsimp [cycOmega]
      by_cases hab : b.val = (a.val + 1) % n
      · have hτab : (τ b).val = ((τ a).val + 1) % n := hiff.mpr hab
        simp only [hab, hτab, ↓reduceIte, mul_one]
        dsimp [s]
        rw [← npow_mul]
        by_cases ha1 : a.val + 1 < n
        · have hb : b.val = a.val + 1 := by rw [hab, Nat.mod_eq_of_lt ha1]
          rw [hb, Nat.pow_succ, ← Nat.mul_assoc]
        · have han : a.val + 1 = n := by have := a.isLt; omega
          have hb : b.val = 0 := by rw [hab, han, Nat.mod_self]
          rw [hb, Nat.pow_zero, Nat.mul_one]
          have hexp : k.val * 2 ^ a.val * 2 = k.val * (2 ^ n - 1) + k.val := by
            have hpow2 : 2 ^ a.val * 2 = 2 ^ n := by rw [← Nat.pow_succ]; congr 1
            rw [Nat.mul_assoc, hpow2]
            have h1 := pow2_pos n
            have : k.val * (2 ^ n - 1) + k.val = k.val * ((2 ^ n - 1) + 1) := by
              rw [Nat.mul_add, Nat.mul_one]
            rw [this, Nat.sub_add_cancel h1]
          rw [hexp, npow_add, Nat.mul_comm k.val (2 ^ n - 1), npow_mul, hζN, npow_one_eq, one_mul]
      · have hτab : ¬((τ b).val = ((τ a).val + 1) % n) := fun h => hab (hiff.mp h)
        simp only [hab, hτab, ↓reduceIte, mul_zero]
    evoAutOfMonomial τ hτ_bij s hs heq
  have hmk_basis : ∀ p : Fin n × Fin (2 ^ n - 1),
      (hmk p).toFun (stdBasis ⟨0, hn⟩) =
        vecSmul (npow ζ (p.2.val * 2 ^ 0)) (stdBasis ⟨(0 + p.1.val) % n, Nat.mod_lt _ hn⟩) :=
    fun ⟨r, k⟩ => evoAutOfMonomial_stdBasis _ _ _ _ _ ⟨0, hn⟩
  have hmk_inj : Function.Injective hmk := by
    intro ⟨r1, k1⟩ ⟨r2, k2⟩ h12
    have h0 : vecSmul (npow ζ (k1.val * 2 ^ 0)) (stdBasis ⟨(0 + r1.val) % n, Nat.mod_lt _ hn⟩) =
        vecSmul (npow ζ (k2.val * 2 ^ 0)) (stdBasis ⟨(0 + r2.val) % n, Nat.mod_lt _ hn⟩) :=
      (hmk_basis (r1, k1)).symm.trans
        ((congrFun (congrArg EvoAut.toFun h12) (stdBasis ⟨0, hn⟩)).trans (hmk_basis (r2, k2)))
    have hr1_eq : (⟨(0 + r1.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = r1 :=
      Fin.ext (by dsimp; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt r1.isLt)
    have hr2_eq : (⟨(0 + r2.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = r2 :=
      Fin.ext (by dsimp; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt r2.isLt)
    simp only [Nat.pow_zero, Nat.mul_one, hr1_eq, hr2_eq] at h0
    have hr : r1 = r2 := by
      by_cases hrr : r1 = r2
      · exact hrr
      · have hval := congrFun h0 r1
        dsimp [vecSmul, stdBasis] at hval
        simp only [↓reduceIte, hrr, mul_one, mul_zero] at hval
        exact False.elim (npow_ne_zero hζ_ne0 k1.val hval)
    subst hr
    have hk_pow : npow ζ k1.val = npow ζ k2.val := by
      have hval := congrFun h0 r1
      dsimp [vecSmul, stdBasis] at hval
      simp only [↓reduceIte, mul_one] at hval
      exact hval
    have hk : k1 = k2 := by
      apply Fin.ext
      by_cases hle : k1.val ≤ k2.val
      · have hdiff : npow ζ (k2.val - k1.val) = one := by
          have h1 : mul (npow ζ k1.val) (npow ζ (k2.val - k1.val)) = npow ζ k1.val := by
            rw [← npow_add, Nat.add_sub_of_le hle, ← hk_pow]
          have h2 := congrArg (fun z => mul (inv (npow ζ k1.val)) z) h1
          rw [← mul_assoc, inv_mul_cancel (npow_ne_zero hζ_ne0 k1.val), one_mul] at h2
          exact h2
        by_cases heq0 : k2.val - k1.val = 0
        · omega
        · exact False.elim (hζprim (k2.val - k1.val) (by omega) (by have := k2.isLt; omega) hdiff)
      · have hdiff : npow ζ (k1.val - k2.val) = one := by
          have h1 : mul (npow ζ k2.val) (npow ζ (k1.val - k2.val)) = npow ζ k2.val := by
            rw [← npow_add, Nat.add_sub_of_le (by omega), hk_pow]
          have h2 := congrArg (fun z => mul (inv (npow ζ k2.val)) z) h1
          rw [← mul_assoc, inv_mul_cancel (npow_ne_zero hζ_ne0 k2.val), one_mul] at h2
          exact h2
        exact False.elim (hζprim (k1.val - k2.val) (by omega) (by have := k1.isLt; omega) hdiff)
    exact Prod.ext rfl hk
  exact cardGe_of_inj hmk hmk_inj (cardGe_prod (cardGe_fin n) (cardGe_fin (2 ^ n - 1)))

/-! ### 7.2 Complete-Graph Symmetric Evolution Algebra `e_i^2 = 2 e_i + ∑_{j≠i} e_j` -/

def symOmega (n : Nat) : Fin n → Fin n → K :=
  fun i j => if i = j then add one one else one

theorem symOmega_perfect {n : Nat} (hchar : CharZero K) : IsPerfect (symOmega (K := K) n) := by
  have hn1 : ofNat (K := K) (n + 1) ≠ zero := hchar (n + 1) (Nat.succ_pos n)
  let c : K := inv (ofNat (n + 1))
  have hc_mul : mul (ofNat (n + 1)) c = one := mul_inv_cancel _ hn1
  let ω_inv : Fin n → Fin n → K := fun i j => if i = j then sub one c else neg c
  have hsym_prod : ∀ i k : Fin n,
      finSum n (fun j => mul (symOmega n i j) (ω_inv j k)) = if i = k then one else zero := by
    intro i k
    -- Rewrite each term as `add (mul (if j = i then one else zero) (ω_inv j k)) (ω_inv j k)`
    -- because `symOmega n i j = add (if i = j then one else zero) one`!
    have hterm : ∀ j : Fin n,
        mul (symOmega n i j) (ω_inv j k) =
          add (if j = i then ω_inv i k else zero) (ω_inv j k) := by
      intro j
      dsimp [symOmega]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, right_distrib, one_mul]
      · have hij : i ≠ j := Ne.symm hji
        simp only [hji, hij, ↓reduceIte, one_mul, zero_add]
    rw [finSum_congr hterm, finSum_add]
    have hpart1 : finSum n (fun j => if j = i then ω_inv i k else zero) = ω_inv i k := by
      rw [finSum_single i]
      · simp
      · intro j hj; simp [hj]
    have hpart2 : finSum n (fun j => ω_inv j k) = sub one (mul (ofNat n) c) := by
      have hterm2 : ∀ j : Fin n, ω_inv j k = add (if j = k then one else zero) (neg c) := by
        intro j; dsimp [ω_inv]
        by_cases hjk : j = k
        · subst hjk; simp [sub]
        · simp [hjk, zero_add]
      rw [finSum_congr hterm2, finSum_add, finSum_const]
      have h1 : finSum n (fun j => if j = k then (one : K) else zero) = one := by
        rw [finSum_single k]
        · simp
        · intro j hj; simp [hj]
      rw [h1, mul_neg]
      rfl
    rw [hpart1, hpart2]
    have hsum_neg : add (neg c) (neg (mul (ofNat n) c)) = neg one := by
      have h1 : add c (mul (ofNat n) c) = one := by
        have : ofNat (K := K) (n + 1) = add (ofNat n) one := rfl
        rw [this, right_distrib, one_mul, add_comm] at hc_mul
        exact hc_mul
      have h2 : add (add c (mul (ofNat n) c)) (add (neg c) (neg (mul (ofNat n) c))) = zero := by
        rw [add_assoc, ← add_assoc (mul (ofNat n) c) (neg c), add_comm (mul (ofNat n) c) (neg c),
            add_assoc (neg c), add_right_neg, add_zero, add_right_neg]
      rw [h1] at h2
      exact (neg_eq_of_add_eq_zero h2).symm
    dsimp [ω_inv, sub]
    by_cases hik : i = k
    · subst hik
      simp only [↓reduceIte]
      rw [add_assoc, ← add_assoc (neg c) one, add_comm (neg c) one, add_assoc one, hsum_neg,
          add_right_neg, add_zero]
    · simp only [hik, ↓reduceIte]
      rw [add_comm (neg c) (add one (neg (mul (ofNat n) c))), add_assoc,
          add_comm (neg (mul (ofNat n) c)) (neg c), hsum_neg, add_right_neg]
  refine ⟨ω_inv, hsym_prod, ?_⟩
  intro i k
  have hcomm : finSum n (fun j => mul (ω_inv i j) (symOmega n j k)) =
      finSum n (fun j => mul (symOmega n k j) (ω_inv j i)) := by
    apply finSum_congr; intro j
    rw [mul_comm]
    have hω_sym : symOmega (K := K) n j k = symOmega n k j := by
      dsimp [symOmega]; by_cases h : j = k <;> simp [h, Ne.symm]
    have hinv_sym : ω_inv i j = ω_inv j i := by
      dsimp [ω_inv]; by_cases h : i = j <;> simp [h, Ne.symm]
    rw [hω_sym, hinv_sym]
  rw [hcomm, hsym_prod k i]
  by_cases hik : i = k
  · subst hik; simp
  · simp [hik, Ne.symm hik]

theorem symOmega_stronglyConnected {n : Nat} (hchar : CharZero K) :
    StronglyConnected (edgeOf (symOmega (K := K) n)) := by
  intro u v
  have hedge : edgeOf (symOmega (K := K) n) u v := by
    dsimp [edgeOf, symOmega]
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte]
      have h2 := hchar 2 (by omega)
      dsimp [ofNat] at h2
      rw [zero_add] at h2
      exact h2
    · simp only [huv, ↓reduceIte]
      exact fun h => zero_ne_one h.symm
  exact DirPath.step hedge (DirPath.nil v)

theorem symOmega_simple {n : Nat} (hn : 1 ≤ n) (hchar : CharZero K) :
    IsSimpleAlgebra (symOmega (K := K) n) :=
  perfect_and_sc_implies_simple hn (symOmega_perfect hchar) (symOmega_stronglyConnected hchar)

theorem symOmega_aut_cardGe (n : Nat) : CardGe (EvoAut (symOmega (K := K) n)) (fact n) := by
  let toAut : {τ : Fin n → Fin n // Bijective τ} → EvoAut (symOmega (K := K) n) := fun ⟨τ, hτ⟩ =>
    evoAutOfMonomial τ hτ (fun _ => one) (fun _ h => zero_ne_one h.symm) (fun a b => by
      have h1 : npow (one : K) 2 = one := npow_one_eq 2
      rw [h1, one_mul, one_mul]
      dsimp [symOmega]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : τ a ≠ τ b := fun h => hab (hτ.1 h)
        simp [hab, hne])
  refine cardGe_of_inj toAut ?_ (cardGe_bij_fin n)
  intro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ h12
  apply Subtype.ext
  funext i
  have h0 : (toAut ⟨τ₁, hτ₁⟩).toFun (stdBasis i) = (toAut ⟨τ₂, hτ₂⟩).toFun (stdBasis i) :=
    congrFun (congrArg EvoAut.toFun h12) (stdBasis i)
  dsimp [toAut] at h0
  rw [evoAutOfMonomial_stdBasis, evoAutOfMonomial_stdBasis] at h0
  have hv := congrFun h0 (τ₁ i)
  dsimp [vecSmul, stdBasis] at hv
  simp only [↓reduceIte, mul_one] at hv
  by_cases heq : τ₁ i = τ₂ i
  · exact heq
  · simp only [heq, ↓reduceIte, mul_zero] at hv
    exact False.elim (zero_ne_one hv.symm)

/-! ### 7.3 Direct Sum Power `C^{\oplus m}` and Wreath-Product Automorphisms -/

def directSumPow {l : Nat} (m : Nat) (hl : 1 ≤ l) (ω : Fin l → Fin l → K) :
    Fin (m * l) → Fin (m * l) → K :=
  fun a b =>
    if a.val / l = b.val / l then
      ω ⟨a.val % l, Nat.mod_lt _ hl⟩ ⟨b.val % l, Nat.mod_lt _ hl⟩
    else zero

theorem directSumPow_perfect {l : Nat} (m : Nat) (hl : 1 ≤ l) {ω : Fin l → Fin l → K}
    (hperf : IsPerfect ω) : IsPerfect (directSumPow m hl ω) := by
  obtain ⟨ω_inv, hright, hleft⟩ := hperf
  refine ⟨directSumPow m hl ω_inv, ?_, ?_⟩
  · intro a c
    by_cases hblk : a.val / l = c.val / l
    · -- Sum over b in the same block as a
      have hzero : ∀ b : Fin (m * l), decide (b.val / l = a.val / l) = false →
          mul (directSumPow m hl ω a b) (directSumPow m hl ω_inv b c) = zero := by
        intro b hb
        have hne : b.val / l ≠ a.val / l := of_decide_eq_false hb
        have hne' : a.val / l ≠ b.val / l := Ne.symm hne
        dsimp [directSumPow]; simp [hne', zero_mul]
      rw [finSum_eq_filter_finSum (fun b => decide (b.val / l = a.val / l)) _ hzero]
      -- The filtered list has length l and its r-th element is (a.val / l) * l + r
      let q := a.val / l
      have hq_lt : q < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm m l))
      let blkL := (List.finRange (m * l)).filter (fun b => decide (b.val / l = q))
      have hblk_mem : ∀ b : Fin (m * l), b ∈ blkL ↔ b.val / l = q := by
        intro b; dsimp [blkL]; rw [List.mem_filter]
        exact ⟨fun ⟨_, h⟩ => of_decide_eq_true h, fun h => ⟨List.mem_finRange b, decide_eq_true h⟩⟩
      have hblk_nodup : blkL.Nodup := List.Pairwise.filter _ (List.nodup_finRange (m * l))
      have hmk_lt : ∀ r : Fin l, q * l + r.val < m * l := fun r => by
        have h1 : (q + 1) * l ≤ m * l := Nat.mul_le_mul_right l hq_lt
        rw [Nat.add_mul, Nat.one_mul] at h1
        have := r.isLt; omega
      let emb : Fin l → Fin (m * l) := fun r => ⟨q * l + r.val, hmk_lt r⟩
      have hemb_div : ∀ r : Fin l, (emb r).val / l = q := fun r => by
        dsimp [emb]; rw [Nat.mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      have hemb_mod : ∀ r : Fin l, (emb r).val % l = r.val := fun r => by
        dsimp [emb]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hblk_len : blkL.length = l := by
        have hle1 : l ≤ blkL.length := by
          let f : Fin l → Fin blkL.length := fun r =>
            have hm : emb r ∈ blkL := (hblk_mem _).mpr (hemb_div r)
            ⟨Classical.choose (List.getElem_of_mem hm), (Classical.choose_spec (List.getElem_of_mem hm)).1⟩
          have hf_inj : Function.Injective f := fun r1 r2 h12 => by
            have h1 := (Classical.choose_spec (List.getElem_of_mem ((hblk_mem (emb r1)).mpr (hemb_div r1)))).2
            have h2 := (Classical.choose_spec (List.getElem_of_mem ((hblk_mem (emb r2)).mpr (hemb_div r2)))).2
            have heq : emb r1 = emb r2 := by rw [← h1, ← h2]; exact getElem_eq_of_idx_eq _ _ (congrArg Fin.val h12)
            have := congrArg Fin.val heq; dsimp [emb] at this
            exact Fin.ext (by omega)
          exact fin_inj_le f hf_inj
        have hle2 : blkL.length ≤ l := by
          let g : Fin blkL.length → Fin l := fun i => ⟨(blkL[i.val]'i.isLt).val % l, Nat.mod_lt _ hl⟩
          have hg_inj : Function.Injective g := fun i1 i2 h12 => by
            have hmod : (blkL[i1.val]'i1.isLt).val % l = (blkL[i2.val]'i2.isLt).val % l := congrArg Fin.val h12
            have hd1 : (blkL[i1.val]'i1.isLt).val / l = q := (hblk_mem _).mp (List.getElem_mem _)
            have hd2 : (blkL[i2.val]'i2.isLt).val / l = q := (hblk_mem _).mp (List.getElem_mem _)
            have h1 := Nat.div_add_mod (blkL[i1.val]'i1.isLt).val l
            have h2 := Nat.div_add_mod (blkL[i2.val]'i2.isLt).val l
            rw [hd1] at h1; rw [hd2] at h2
            have hval : (blkL[i1.val]'i1.isLt).val = (blkL[i2.val]'i2.isLt).val := by omega
            exact Fin.ext (nodup_getElem_inj' hblk_nodup _ _ (Fin.ext hval))
          exact fin_inj_le g hg_inj
        omega
      let g : Fin blkL.length → Fin l := fun i => ⟨(blkL[i.val]'i.isLt).val % l, Nat.mod_lt _ hl⟩
      have hg_inj : Function.Injective g := fun i1 i2 h12 => by
        have hmod : (blkL[i1.val]'i1.isLt).val % l = (blkL[i2.val]'i2.isLt).val % l := congrArg Fin.val h12
        have hd1 : (blkL[i1.val]'i1.isLt).val / l = q := (hblk_mem _).mp (List.getElem_mem _)
        have hd2 : (blkL[i2.val]'i2.isLt).val / l = q := (hblk_mem _).mp (List.getElem_mem _)
        have h1 := Nat.div_add_mod (blkL[i1.val]'i1.isLt).val l
        have h2 := Nat.div_add_mod (blkL[i2.val]'i2.isLt).val l
        rw [hd1] at h1; rw [hd2] at h2
        exact Fin.ext (nodup_getElem_inj' hblk_nodup _ _ (Fin.ext (by omega)))
      let τ : Fin l → Fin l := fun i => g ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hblk_len.symm⟩
      have hτ_inj : Function.Injective τ := fun i1 i2 h =>
        Fin.ext (congrArg (fun x : Fin blkL.length => x.val) (hg_inj h))
      have hτ_bij : Bijective τ := ⟨hτ_inj, fin_inj_surj τ hτ_inj⟩
      have hreidx := finSum_eq_of_eq_len hblk_len
        (fun i : Fin blkL.length =>
          mul (directSumPow m hl ω a blkL[i.val]) (directSumPow m hl ω_inv blkL[i.val] c))
        (fun i : Fin l =>
          mul (ω ⟨a.val % l, Nat.mod_lt _ hl⟩ (τ i)) (ω_inv (τ i) ⟨c.val % l, Nat.mod_lt _ hl⟩))
        (fun i => by
          have hd : (blkL[i.val]'i.isLt).val / l = q := (hblk_mem _).mp (List.getElem_mem _)
          dsimp [directSumPow, τ, g]
          have h1 : a.val / l = (blkL[i.val]'i.isLt).val / l := hd.symm
          have h2 : (blkL[i.val]'i.isLt).val / l = c.val / l := hd.trans hblk
          simp only [h1, h2, ↓reduceIte])
      rw [hreidx, finSum_perm_bij τ hτ_bij
        (fun r : Fin l => mul (ω ⟨a.val % l, Nat.mod_lt _ hl⟩ r) (ω_inv r ⟨c.val % l, Nat.mod_lt _ hl⟩)),
        hright]
      have hiff : ((⟨a.val % l, Nat.mod_lt _ hl⟩ : Fin l) = ⟨c.val % l, Nat.mod_lt _ hl⟩) ↔ (a = c) := by
        constructor
        · intro h
          have hmod := congrArg Fin.val h; dsimp at hmod
          have ha := Nat.div_add_mod a.val l; have hc := Nat.div_add_mod c.val l
          rw [hblk, hmod] at ha; exact Fin.ext (by omega)
        · intro h; subst h; rfl
      by_cases hac : a = c
      · subst hac; simp
      · have hne : (⟨a.val % l, Nat.mod_lt _ hl⟩ : Fin l) ≠ ⟨c.val % l, Nat.mod_lt _ hl⟩ :=
          fun h => hac (hiff.mp h)
        simp [hac, hne]
    · have hne : a ≠ c := fun h => hblk (h ▸ rfl)
      simp only [hne, ↓reduceIte]
      apply finSum_eq_zero_of_all
      intro b
      dsimp [directSumPow]
      by_cases hab : a.val / l = b.val / l
      · have hbc : b.val / l ≠ c.val / l := fun h => hblk (hab.trans h)
        simp [hab, hbc, mul_zero]
      · simp [hab, zero_mul]
  · intro a c
    by_cases hblk : a.val / l = c.val / l
    · have hzero : ∀ b : Fin (m * l), decide (b.val / l = a.val / l) = false →
          mul (directSumPow m hl ω_inv a b) (directSumPow m hl ω b c) = zero := by
        intro b hb
        have hne' : a.val / l ≠ b.val / l := Ne.symm (of_decide_eq_false hb)
        dsimp [directSumPow]; simp [hne', zero_mul]
      rw [finSum_eq_filter_finSum (fun b => decide (b.val / l = a.val / l)) _ hzero]
      let q := a.val / l
      have hq_lt : q < m := Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm m l))
      let blkL := (List.finRange (m * l)).filter (fun b => decide (b.val / l = q))
      have hblk_mem : ∀ b : Fin (m * l), b ∈ blkL ↔ b.val / l = q := by
        intro b; dsimp [blkL]; rw [List.mem_filter]
        exact ⟨fun ⟨_, h⟩ => of_decide_eq_true h, fun h => ⟨List.mem_finRange b, decide_eq_true h⟩⟩
      have hblk_nodup : blkL.Nodup := List.Pairwise.filter _ (List.nodup_finRange (m * l))
      have hmk_lt : ∀ r : Fin l, q * l + r.val < m * l := fun r => by
        have h1 : (q + 1) * l ≤ m * l := Nat.mul_le_mul_right l hq_lt
        rw [Nat.add_mul, Nat.one_mul] at h1; have := r.isLt; omega
      let emb : Fin l → Fin (m * l) := fun r => ⟨q * l + r.val, hmk_lt r⟩
      have hemb_div : ∀ r : Fin l, (emb r).val / l = q := fun r => by
        dsimp [emb]; rw [Nat.mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
      have hblk_len : blkL.length = l := by
        have hle1 : l ≤ blkL.length := by
          let f : Fin l → Fin blkL.length := fun r =>
            have hm : emb r ∈ blkL := (hblk_mem _).mpr (hemb_div r)
            ⟨Classical.choose (List.getElem_of_mem hm), (Classical.choose_spec (List.getElem_of_mem hm)).1⟩
          have hf_inj : Function.Injective f := fun r1 r2 h12 => by
            have h1 := (Classical.choose_spec (List.getElem_of_mem ((hblk_mem (emb r1)).mpr (hemb_div r1)))).2
            have h2 := (Classical.choose_spec (List.getElem_of_mem ((hblk_mem (emb r2)).mpr (hemb_div r2)))).2
            have heq : emb r1 = emb r2 := by rw [← h1, ← h2]; exact getElem_eq_of_idx_eq _ _ (congrArg Fin.val h12)
            have := congrArg Fin.val heq; dsimp [emb] at this; exact Fin.ext (by omega)
          exact fin_inj_le f hf_inj
        have hle2 : blkL.length ≤ l := by
          let g : Fin blkL.length → Fin l := fun i => ⟨(blkL[i.val]'i.isLt).val % l, Nat.mod_lt _ hl⟩
          have hg_inj : Function.Injective g := fun i1 i2 h12 => by
            have hmod : (blkL[i1.val]'i1.isLt).val % l = (blkL[i2.val]'i2.isLt).val % l := congrArg Fin.val h12
            have hd1 : (blkL[i1.val]'i1.isLt).val / l = q := (hblk_mem _).mp (List.getElem_mem _)
            have hd2 : (blkL[i2.val]'i2.isLt).val / l = q := (hblk_mem _).mp (List.getElem_mem _)
            have h1 := Nat.div_add_mod (blkL[i1.val]'i1.isLt).val l
            have h2 := Nat.div_add_mod (blkL[i2.val]'i2.isLt).val l
            rw [hd1] at h1; rw [hd2] at h2
            exact Fin.ext (nodup_getElem_inj' hblk_nodup _ _ (Fin.ext (by omega)))
          exact fin_inj_le g hg_inj
        omega
      let g : Fin blkL.length → Fin l := fun i => ⟨(blkL[i.val]'i.isLt).val % l, Nat.mod_lt _ hl⟩
      have hg_inj : Function.Injective g := fun i1 i2 h12 => by
        have hmod : (blkL[i1.val]'i1.isLt).val % l = (blkL[i2.val]'i2.isLt).val % l := congrArg Fin.val h12
        have hd1 : (blkL[i1.val]'i1.isLt).val / l = q := (hblk_mem _).mp (List.getElem_mem _)
        have hd2 : (blkL[i2.val]'i2.isLt).val / l = q := (hblk_mem _).mp (List.getElem_mem _)
        have h1 := Nat.div_add_mod (blkL[i1.val]'i1.isLt).val l
        have h2 := Nat.div_add_mod (blkL[i2.val]'i2.isLt).val l
        rw [hd1] at h1; rw [hd2] at h2
        exact Fin.ext (nodup_getElem_inj' hblk_nodup _ _ (Fin.ext (by omega)))
      let τ : Fin l → Fin l := fun i => g ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hblk_len.symm⟩
      have hτ_inj : Function.Injective τ := fun i1 i2 h =>
        Fin.ext (congrArg (fun x : Fin blkL.length => x.val) (hg_inj h))
      have hτ_bij : Bijective τ := ⟨hτ_inj, fin_inj_surj τ hτ_inj⟩
      have hreidx := finSum_eq_of_eq_len hblk_len
        (fun i : Fin blkL.length =>
          mul (directSumPow m hl ω_inv a blkL[i.val]) (directSumPow m hl ω blkL[i.val] c))
        (fun i : Fin l =>
          mul (ω_inv ⟨a.val % l, Nat.mod_lt _ hl⟩ (τ i)) (ω (τ i) ⟨c.val % l, Nat.mod_lt _ hl⟩))
        (fun i => by
          have hd : (blkL[i.val]'i.isLt).val / l = q := (hblk_mem _).mp (List.getElem_mem _)
          dsimp [directSumPow, τ, g]
          have h1 : a.val / l = (blkL[i.val]'i.isLt).val / l := hd.symm
          have h2 : (blkL[i.val]'i.isLt).val / l = c.val / l := hd.trans hblk
          simp only [h1, h2, ↓reduceIte])
      rw [hreidx, finSum_perm_bij τ hτ_bij
        (fun r : Fin l => mul (ω_inv ⟨a.val % l, Nat.mod_lt _ hl⟩ r) (ω r ⟨c.val % l, Nat.mod_lt _ hl⟩)),
        hleft]
      have hiff : ((⟨a.val % l, Nat.mod_lt _ hl⟩ : Fin l) = ⟨c.val % l, Nat.mod_lt _ hl⟩) ↔ (a = c) := by
        constructor
        · intro h
          have hmod := congrArg Fin.val h; dsimp at hmod
          have ha := Nat.div_add_mod a.val l; have hc := Nat.div_add_mod c.val l
          rw [hblk, hmod] at ha; exact Fin.ext (by omega)
        · intro h; subst h; rfl
      by_cases hac : a = c
      · subst hac; simp
      · have hne : (⟨a.val % l, Nat.mod_lt _ hl⟩ : Fin l) ≠ ⟨c.val % l, Nat.mod_lt _ hl⟩ :=
          fun h => hac (hiff.mp h)
        simp [hac, hne]
    · have hne : a ≠ c := fun h => hblk (h ▸ rfl)
      simp only [hne, ↓reduceIte]
      apply finSum_eq_zero_of_all
      intro b
      dsimp [directSumPow]
      by_cases hab : a.val / l = b.val / l
      · have hbc : b.val / l ≠ c.val / l := fun h => hblk (hab.trans h)
        simp [hab, hbc, mul_zero]
      · simp [hab, zero_mul]

/-- Wreath-product lower bound: `|Aut(A^{\oplus m})| ≥ |Aut(A)|^m * m!` for any perfect `A`
    (in fact any `A` with `l ≥ 1`, via block-monomial wreath product of `EvoAut ω` and `S_m`). -/
theorem directSumPow_aut_cardGe {l m c : Nat} (hl : 1 ≤ l) {ω : Fin l → Fin l → K}
    (hge : CardGe (EvoAut ω) c) :
    CardGe (EvoAut (directSumPow m hl ω)) (c ^ m * fact m) := by
  have hmk_lt : ∀ (q : Fin m) (r : Fin l), q.val * l + r.val < m * l := fun q r => by
    have h1 : (q.val + 1) * l ≤ m * l := Nat.mul_le_mul_right l q.isLt
    rw [Nat.add_mul, Nat.one_mul] at h1; have := r.isLt; omega
  let pack (q : Fin m) (r : Fin l) : Fin (m * l) := ⟨q.val * l + r.val, hmk_lt q r⟩
  have pack_div : ∀ q r, (pack q r).val / l = q.val := fun q r => by
    dsimp [pack]; rw [Nat.mul_comm, Nat.mul_add_div hl, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
  have pack_mod : ∀ q r, (pack q r).val % l = r.val := fun q r => by
    dsimp [pack]; rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
  let blockOf (x : Fin (m * l) → K) (q : Fin m) : Fin l → K := fun r => x (pack q r)
  let qOf (a : Fin (m * l)) : Fin m :=
    ⟨a.val / l, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm m l))⟩
  let rOf (a : Fin (m * l)) : Fin l := ⟨a.val % l, Nat.mod_lt _ hl⟩
  have pack_q_r : ∀ a : Fin (m * l), pack (qOf a) (rOf a) = a := fun a => by
    apply Fin.ext; dsimp [pack, qOf, rOf]
    rw [Nat.mul_comm]; exact Nat.div_add_mod a.val l
  -- Helper: sum over Fin (m*l) of a function supported on block q equals sum over Fin l
  have finSum_block : ∀ (q : Fin m) (g : Fin (m * l) → K),
      (∀ a : Fin (m * l), a.val / l ≠ q.val → g a = zero) →
      finSum (m * l) g = finSum l (fun r => g (pack q r)) := by
    intro q g hzero
    rw [finSum_eq_filter_finSum (fun a => decide (a.val / l = q.val)) g
      (fun a ha => hzero a (of_decide_eq_false ha))]
    let blkL := (List.finRange (m * l)).filter (fun a => decide (a.val / l = q.val))
    have hblk_mem : ∀ a : Fin (m * l), a ∈ blkL ↔ a.val / l = q.val := by
      intro a; dsimp [blkL]; rw [List.mem_filter]
      exact ⟨fun ⟨_, h⟩ => of_decide_eq_true h, fun h => ⟨List.mem_finRange a, decide_eq_true h⟩⟩
    have hblk_nodup : blkL.Nodup := List.Pairwise.filter _ (List.nodup_finRange (m * l))
    have hblk_len : blkL.length = l := by
      have hle1 : l ≤ blkL.length := by
        let f : Fin l → Fin blkL.length := fun r =>
          have hm : pack q r ∈ blkL := (hblk_mem _).mpr (pack_div q r)
          ⟨Classical.choose (List.getElem_of_mem hm), (Classical.choose_spec (List.getElem_of_mem hm)).1⟩
        have hf_inj : Function.Injective f := fun r1 r2 h12 => by
          have h1 := (Classical.choose_spec (List.getElem_of_mem ((hblk_mem (pack q r1)).mpr (pack_div q r1)))).2
          have h2 := (Classical.choose_spec (List.getElem_of_mem ((hblk_mem (pack q r2)).mpr (pack_div q r2)))).2
          have heq : pack q r1 = pack q r2 := by rw [← h1, ← h2]; exact getElem_eq_of_idx_eq _ _ (congrArg Fin.val h12)
          have := congrArg Fin.val heq; dsimp [pack] at this; exact Fin.ext (by omega)
        exact fin_inj_le f hf_inj
      have hle2 : blkL.length ≤ l := by
        let f : Fin blkL.length → Fin l := fun i => rOf (blkL[i.val]'i.isLt)
        have hf_inj : Function.Injective f := fun i1 i2 h12 => by
          have hmod : (blkL[i1.val]'i1.isLt).val % l = (blkL[i2.val]'i2.isLt).val % l := congrArg Fin.val h12
          have hd1 : (blkL[i1.val]'i1.isLt).val / l = q.val := (hblk_mem _).mp (List.getElem_mem _)
          have hd2 : (blkL[i2.val]'i2.isLt).val / l = q.val := (hblk_mem _).mp (List.getElem_mem _)
          have h1 := Nat.div_add_mod (blkL[i1.val]'i1.isLt).val l
          have h2 := Nat.div_add_mod (blkL[i2.val]'i2.isLt).val l
          rw [hd1] at h1; rw [hd2] at h2
          exact Fin.ext (nodup_getElem_inj' hblk_nodup _ _ (Fin.ext (by omega)))
        exact fin_inj_le f hf_inj
      omega
    let τ : Fin l → Fin l := fun i => rOf (blkL[i.val]'(Nat.lt_of_lt_of_eq i.isLt hblk_len.symm))
    have hτ_inj : Function.Injective τ := fun i1 i2 h12 => by
      have hmod : (blkL[i1.val]'(Nat.lt_of_lt_of_eq i1.isLt hblk_len.symm)).val % l =
          (blkL[i2.val]'(Nat.lt_of_lt_of_eq i2.isLt hblk_len.symm)).val % l := congrArg Fin.val h12
      have hd1 : (blkL[i1.val]'(Nat.lt_of_lt_of_eq i1.isLt hblk_len.symm)).val / l = q.val :=
        (hblk_mem _).mp (List.getElem_mem _)
      have hd2 : (blkL[i2.val]'(Nat.lt_of_lt_of_eq i2.isLt hblk_len.symm)).val / l = q.val :=
        (hblk_mem _).mp (List.getElem_mem _)
      have h1 := Nat.div_add_mod (blkL[i1.val]'(Nat.lt_of_lt_of_eq i1.isLt hblk_len.symm)).val l
      have h2 := Nat.div_add_mod (blkL[i2.val]'(Nat.lt_of_lt_of_eq i2.isLt hblk_len.symm)).val l
      rw [hd1] at h1; rw [hd2] at h2
      exact Fin.ext (nodup_getElem_inj' hblk_nodup _ _ (Fin.ext (by omega)))
    have hτ_bij : Bijective τ := ⟨hτ_inj, fin_inj_surj τ hτ_inj⟩
    have hreidx := finSum_eq_of_eq_len hblk_len
      (fun i : Fin blkL.length => g (blkL[i.val]'i.isLt))
      (fun i : Fin l => g (pack q (τ i)))
      (fun i => by
        congr 1
        have hd : (blkL[i.val]'i.isLt).val / l = q.val := (hblk_mem _).mp (List.getElem_mem _)
        apply Fin.ext; dsimp [pack, τ, rOf]
        have hdiv := Nat.div_add_mod (blkL[i.val]'i.isLt).val l
        rw [hd, Nat.mul_comm l q.val] at hdiv
        exact hdiv.symm)
    rw [hreidx, finSum_perm_bij τ hτ_bij (fun r => g (pack q r))]
  -- Construct wreath-product automorphism
  let wreath : (Fin m → EvoAut ω) × {π : Fin m → Fin m // Bijective π} →
      EvoAut (directSumPow m hl ω) := fun ⟨f, ⟨π, hπ⟩⟩ =>
    let πInv : Fin m → Fin m := fun q => Classical.choose (hπ.2 q)
    have hπ_inv : ∀ q, π (πInv q) = q := fun q => Classical.choose_spec (hπ.2 q)
    have hinv_π : ∀ q, πInv (π q) = q := fun q => hπ.1 (hπ_inv (π q))
    { toFun := fun x b => (f (πInv (qOf b))).toFun (blockOf x (πInv (qOf b))) (rOf b)
      invFun := fun y a => (f (qOf a)).invFun (blockOf y (π (qOf a))) (rOf a)
      left_inv := fun x => by
        funext a
        have hblk : blockOf (fun b => (f (πInv (qOf b))).toFun (blockOf x (πInv (qOf b))) (rOf b)) (π (qOf a)) =
            (f (qOf a)).toFun (blockOf x (qOf a)) := by
          funext r; dsimp [blockOf]
          have hq : qOf (pack (π (qOf a)) r) = π (qOf a) := Fin.ext (pack_div _ _)
          have hr : rOf (pack (π (qOf a)) r) = r := Fin.ext (pack_mod _ _)
          rw [hq, hr, hinv_π (qOf a)]
        rw [hblk, (f (qOf a)).left_inv]
        exact congrArg x (pack_q_r a)
      right_inv := fun y => by
        funext b
        have hblk : blockOf (fun a => (f (qOf a)).invFun (blockOf y (π (qOf a))) (rOf a)) (πInv (qOf b)) =
            (f (πInv (qOf b))).invFun (blockOf y (qOf b)) := by
          funext r; dsimp [blockOf]
          have hq : qOf (pack (πInv (qOf b)) r) = πInv (qOf b) := Fin.ext (pack_div _ _)
          have hr : rOf (pack (πInv (qOf b)) r) = r := Fin.ext (pack_mod _ _)
          rw [hq, hr, hπ_inv (qOf b)]
        rw [hblk, (f (πInv (qOf b))).right_inv]
        exact congrArg y (pack_q_r b)
      map_add := fun x y => by
        funext b; dsimp [vecAdd]
        have h1 : blockOf (vecAdd x y) (πInv (qOf b)) =
            vecAdd (blockOf x (πInv (qOf b))) (blockOf y (πInv (qOf b))) := rfl
        rw [h1, (f (πInv (qOf b))).map_add]; rfl
      map_smul := fun s x => by
        funext b; dsimp [vecSmul]
        have h1 : blockOf (vecSmul s x) (πInv (qOf b)) =
            vecSmul s (blockOf x (πInv (qOf b))) := rfl
        rw [h1, (f (πInv (qOf b))).map_smul]; rfl
      map_mul := fun x y => by
        funext b; dsimp [evoMul]
        have hblk_mul : ∀ q : Fin m,
            blockOf (evoMul (directSumPow m hl ω) x y) q =
              evoMul ω (blockOf x q) (blockOf y q) := fun q => by
          funext r; dsimp [blockOf, evoMul]
          rw [finSum_block q _ (fun a ha => by
            dsimp [directSumPow]; rw [pack_div q r]; simp [ha, mul_zero])]
          apply finSum_congr; intro r'
          dsimp [directSumPow]
          simp only [pack_div, pack_mod, ↓reduceIte]
        rw [hblk_mul (πInv (qOf b)), (f (πInv (qOf b))).map_mul]
        dsimp [evoMul]
        symm
        rw [finSum_block (qOf b) _ (fun a ha => by
          dsimp [directSumPow]
          have hne : a.val / l ≠ b.val / l := ha
          simp [hne, mul_zero])]
        apply finSum_congr; intro r'
        dsimp [directSumPow]
        have hq : qOf (pack (qOf b) r') = qOf b := Fin.ext (pack_div _ _)
        have hr : rOf (pack (qOf b) r') = r' := Fin.ext (pack_mod _ _)
        rw [hq, hr]
        simp only [pack_div, pack_mod]
        have hqeq : (qOf b).val = b.val / l := rfl
        simp only [hqeq, ↓reduceIte]
        rfl }
  have hwreath_inj : Function.Injective wreath := by
    intro ⟨f1, ⟨π1, hπ1⟩⟩ ⟨f2, ⟨π2, hπ2⟩⟩ h12
    -- First show π1 = π2: evaluate at stdBasis (pack q 0)
    have hπ_eq : π1 = π2 := by
      funext q
      let r0 : Fin l := ⟨0, hl⟩
      have hne0 : (f1 q).toFun (stdBasis r0) ≠ vecZero l := by
        intro h0
        have hinv := congrArg (f1 q).invFun h0
        rw [(f1 q).left_inv] at hinv
        have hinv0 : (f1 q).invFun (vecZero l) = vecZero l := by
          have := congrArg (f1 q).invFun (f1 q).map_zero
          rw [(f1 q).left_inv] at this; exact this.symm
        rw [hinv0] at hinv
        have hthis := congrFun hinv r0
        simp only [stdBasis, vecZero, ↓reduceIte] at hthis
        exact zero_ne_one hthis.symm
      have hex_r : ∃ r : Fin l, (f1 q).toFun (stdBasis r0) r ≠ zero :=
        Classical.byContradiction (fun h => hne0 (funext fun r =>
          Classical.byContradiction (fun hne => h ⟨r, hne⟩)))
      obtain ⟨r, hr⟩ := hex_r
      have heval := congrFun (congrFun (congrArg EvoAut.toFun h12) (stdBasis (pack q r0))) (pack (π1 q) r)
      dsimp [wreath] at heval
      have hq1 : qOf (pack (π1 q) r) = π1 q := Fin.ext (pack_div _ _)
      have hr1 : rOf (pack (π1 q) r) = r := Fin.ext (pack_mod _ _)
      rw [hq1, hr1] at heval
      have hinv1 : Classical.choose (hπ1.2 (π1 q)) = q := hπ1.1 (Classical.choose_spec (hπ1.2 (π1 q)))
      rw [hinv1] at heval
      have hblk1 : blockOf (stdBasis (K := K) (pack q r0)) q = stdBasis r0 := by
        funext r'; dsimp [blockOf, stdBasis]
        by_cases hrr : r' = r0
        · subst hrr; simp
        · have hne : pack q r' ≠ pack q r0 := fun h => hrr (Fin.ext (by
            have := congrArg Fin.val h; dsimp [pack] at this; omega))
          simp [hrr, hne]
      rw [hblk1] at heval
      by_cases hsame : π1 q = π2 q
      · exact hsame
      · have hne_inv : Classical.choose (hπ2.2 (π1 q)) ≠ q := fun h => by
          have := Classical.choose_spec (hπ2.2 (π1 q))
          rw [h] at this; exact hsame this.symm
        have hblk2 : blockOf (stdBasis (K := K) (pack q r0)) (Classical.choose (hπ2.2 (π1 q))) = vecZero l := by
          funext r'; dsimp [blockOf, stdBasis, vecZero]
          have hne : pack (Classical.choose (hπ2.2 (π1 q))) r' ≠ pack q r0 := fun h => by
            have := congrArg (fun a => a.val / l) h
            rw [pack_div, pack_div] at this
            exact hne_inv (Fin.ext this)
          simp [hne]
        rw [hblk2, (f2 _).map_zero] at heval
        exact False.elim (hr heval)
    have hπ_sub : (⟨π1, hπ1⟩ : {π : Fin m → Fin m // Bijective π}) = ⟨π2, hπ2⟩ := Subtype.ext hπ_eq
    subst hπ_eq
    have hf_eq : f1 = f2 := by
      funext q
      apply EvoAut.ext
      funext v
      funext r
      let x : Fin (m * l) → K := fun a => if qOf a = q then v (rOf a) else zero
      have heval := congrFun (congrFun (congrArg EvoAut.toFun h12) x) (pack (π1 q) r)
      dsimp [wreath] at heval
      have hq1 : qOf (pack (π1 q) r) = π1 q := Fin.ext (pack_div _ _)
      have hr1 : rOf (pack (π1 q) r) = r := Fin.ext (pack_mod _ _)
      rw [hq1, hr1] at heval
      have hinv1 : Classical.choose (hπ1.2 (π1 q)) = q := hπ1.1 (Classical.choose_spec (hπ1.2 (π1 q)))
      rw [hinv1] at heval
      have hblkx : blockOf x q = v := by
        funext r'; dsimp [blockOf, x]
        have hq' : qOf (pack q r') = q := Fin.ext (pack_div _ _)
        have hr' : rOf (pack q r') = r' := Fin.ext (pack_mod _ _)
        rw [hq', hr']; simp
      rw [hblkx] at heval
      exact heval
    exact Prod.ext hf_eq rfl
  exact cardGe_of_inj wreath hwreath_inj (cardGe_prod (cardGe_fun_fin hge) (cardGe_bij_fin m))

/-! ### 7.4 Exact Formula Identity for Conjecture 3 -/

/-- The conjectured partition supremum `max { ∏_l (l(2^l-1))^{m_l} m_l! : ∑_l l m_l = n }`
    equals `maxPerfectVal n` (`1, 6, 21, 72, 155, 1296` for `n = 1..6`, and `n!` for `n ≥ 7`). -/
theorem maxPerfectVal_eq_sup (n : Nat) (hn : 1 ≤ n) :
    (∀ m : Nat → Nat, partSum m n = n → partProdCyc m n ≤ maxPerfectVal n) ∧
    (∃ m : Nat → Nat, partSum m n = n ∧ partProdCyc m n = maxPerfectVal n) := by
  constructor
  · intro m hsum
    have h1 := partProdCyc_le_partProdMax m n
    have h2 := partProdMax_le_maxPerfectVal m n
    rw [hsum] at h2
    exact Nat.le_trans h1 h2
  · -- Witness multiplicity function m for each case
    match n with
    | 0 => omega
    | 1 =>
      refine ⟨fun l => if l = 1 then 1 else 0, by decide, by decide⟩
    | 2 =>
      refine ⟨fun l => if l = 2 then 1 else 0, by decide, by decide⟩
    | 3 =>
      refine ⟨fun l => if l = 3 then 1 else 0, by decide, by decide⟩
    | 4 =>
      refine ⟨fun l => if l = 2 then 2 else 0, by decide, by decide⟩
    | 5 =>
      refine ⟨fun l => if l = 5 then 1 else 0, by decide, by decide⟩
    | 6 =>
      refine ⟨fun l => if l = 2 then 3 else 0, by decide, by decide⟩
    | n' + 7 =>
      let m : Nat → Nat := fun l => if l = 1 then n' + 7 else 0
      have hsum_all : ∀ k : Nat, 1 ≤ k → partSum m k = n' + 7 := by
        intro k hk
        induction k with
        | zero => omega
        | succ j ih =>
          cases j with
          | zero => dsimp [partSum, m]; omega
          | succ j' =>
            change partSum m (j' + 1) + (j' + 2) * m (j' + 2) = n' + 7
            rw [ih (by omega)]
            simp [m]
      have hprod_all : ∀ k : Nat, 1 ≤ k → partProdCyc m k = fact (n' + 7) := by
        intro k hk
        induction k with
        | zero => omega
        | succ j ih =>
          cases j with
          | zero =>
            dsimp [partProdCyc, m, cycOrder]
            simp
          | succ j' =>
            change partProdCyc m (j' + 1) * (cycOrder (j' + 2) ^ m (j' + 2) * fact (m (j' + 2))) = fact (n' + 7)
            rw [ih (by omega)]
            simp [m, fact]
      refine ⟨m, hsum_all (n' + 7) (by omega), ?_⟩
      rw [hprod_all (n' + 7) (by omega)]
      rfl

/-! ### 7.5 Master Resolution Theorems for Conjecture 3 and Conjecture 4 -/

/-- **Complete Resolution of Conjecture 4 (`c:maxsimple`, arXiv:2610.22248)**:
    Over any field `K` of characteristic `0` containing a primitive `(2^n - 1)`-th root of unity
    (in particular over `ℂ`), for every `n ≥ 1`:
    1. Every `n`-dimensional simple evolution algebra has `|Aut(A)| ≤ max(n!, n(2^n - 1))`
       (in fact this upper bound holds over EVERY field `K`).
    2. There exists an `n`-dimensional simple evolution algebra with `|Aut(A)| = max(n!, n(2^n - 1))`. -/
theorem conjecture4_max_simple {n : Nat} (hn : 1 ≤ n)
    (hchar : CharZero K) (hζ : HasPrimRoot K (2 ^ n - 1)) :
    (∀ ω : Fin n → Fin n → K, IsSimpleAlgebra ω → CardLe (EvoAut ω) (maxSimpleBound n)) ∧
    (∃ ω : Fin n → Fin n → K, IsSimpleAlgebra ω ∧ HasCard (EvoAut ω) (maxSimpleBound n)) := by
  refine ⟨fun ω hsimp => simple_aut_cardLe hn hsimp, ?_⟩
  by_cases hcmp : fact n ≤ cycOrder n
  · have hmax : maxSimpleBound n = cycOrder n := Nat.max_eq_right hcmp
    refine ⟨cycOmega n, cycOmega_simple hn, ?_⟩
    rw [hmax]
    have hle := simple_aut_cardLe hn (cycOmega_simple (K := K) hn)
    rw [hmax] at hle
    exact cardLe_and_cardGe_implies_hasCard hle (cycOmega_aut_cardGe hn hζ)
  · have hmax : maxSimpleBound n = fact n := Nat.max_eq_left (by omega)
    refine ⟨symOmega n, symOmega_simple hn hchar, ?_⟩
    rw [hmax]
    have hle := simple_aut_cardLe hn (symOmega_simple (K := K) hn hchar)
    rw [hmax] at hle
    exact cardLe_and_cardGe_implies_hasCard hle (symOmega_aut_cardGe n)

/-- **Complete Resolution of Conjecture 3 (`c:maxperfect`, arXiv:2610.22248)**:
    Over any field `K` containing primitive roots of unity of orders `3, 7, 31`
    (in particular over `ℂ`), for every `n ≥ 1`:
    1. Every `n`-dimensional perfect evolution algebra has `|Aut(A)| ≤ maxPerfectVal n`
       (in fact this upper bound holds over EVERY field `K`).
    2. There exists an `n`-dimensional perfect evolution algebra with `|Aut(A)| = maxPerfectVal n`.
    Combined with `maxPerfectVal_eq_sup`, this establishes that the maximal order of `Aut(A)`
    is `max { ∏_l (l(2^l - 1))^{m_l} m_l! : ∑_l l m_l = n }`, taking values
    `1, 6, 21, 72, 155, 1296` for `n = 1..6` and `n!` for `n ≥ 7`. -/
theorem conjecture3_max_perfect {n : Nat} (hn : 1 ≤ n)
    (hζ3 : HasPrimRoot K 3) (hζ7 : HasPrimRoot K 7) (hζ31 : HasPrimRoot K 31) :
    (∀ ω : Fin n → Fin n → K, IsPerfect ω → CardLe (EvoAut ω) (maxPerfectVal n)) ∧
    (∃ ω : Fin n → Fin n → K, IsPerfect ω ∧ HasCard (EvoAut ω) (maxPerfectVal n)) := by
  refine ⟨fun ω hperf => perfect_aut_cardLe hperf, ?_⟩
  match n with
  | 0 => omega
  | 1 =>
    refine ⟨cycOmega 1, cycOmega_perfect (by omega), ?_⟩
    have hle := perfect_aut_cardLe (cycOmega_perfect (K := K) (n := 1) (by omega))
    have hge : CardGe (EvoAut (cycOmega (K := K) 1)) 1 :=
      ⟨fun _ => evoAutOfMonomial id ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
        (fun _ => one) (fun _ h => zero_ne_one h.symm) (fun a b => by
          rw [npow_one_eq 2, one_mul, one_mul]; rfl),
       fun a b _ => by have := a.isLt; have := b.isLt; exact Fin.ext (by omega)⟩
    exact cardLe_and_cardGe_implies_hasCard hle hge
  | 2 =>
    refine ⟨cycOmega 2, cycOmega_perfect (by omega), ?_⟩
    have hle := perfect_aut_cardLe (cycOmega_perfect (K := K) (n := 2) (by omega))
    have hge := cycOmega_aut_cardGe (K := K) (n := 2) (by omega) hζ3
    exact cardLe_and_cardGe_implies_hasCard hle hge
  | 3 =>
    refine ⟨cycOmega 3, cycOmega_perfect (by omega), ?_⟩
    have hle := perfect_aut_cardLe (cycOmega_perfect (K := K) (n := 3) (by omega))
    have hge := cycOmega_aut_cardGe (K := K) (n := 3) (by omega) hζ7
    exact cardLe_and_cardGe_implies_hasCard hle hge
  | 4 =>
    refine ⟨directSumPow 2 (by omega) (cycOmega 2),
      directSumPow_perfect 2 (by omega) (cycOmega_perfect (by omega)), ?_⟩
    have hle := perfect_aut_cardLe (directSumPow_perfect 2 (by omega) (cycOmega_perfect (K := K) (n := 2) (by omega)))
    have hge2 := cycOmega_aut_cardGe (K := K) (n := 2) (by omega) hζ3
    have hge := directSumPow_aut_cardGe (m := 2) (by omega) hge2
    exact cardLe_and_cardGe_implies_hasCard hle hge
  | 5 =>
    refine ⟨cycOmega 5, cycOmega_perfect (by omega), ?_⟩
    have hle := perfect_aut_cardLe (cycOmega_perfect (K := K) (n := 5) (by omega))
    have hge := cycOmega_aut_cardGe (K := K) (n := 5) (by omega) hζ31
    exact cardLe_and_cardGe_implies_hasCard hle hge
  | 6 =>
    refine ⟨directSumPow 3 (by omega) (cycOmega 2),
      directSumPow_perfect 3 (by omega) (cycOmega_perfect (by omega)), ?_⟩
    have hle := perfect_aut_cardLe (directSumPow_perfect 3 (by omega) (cycOmega_perfect (K := K) (n := 2) (by omega)))
    have hge2 := cycOmega_aut_cardGe (K := K) (n := 2) (by omega) hζ3
    have hge := directSumPow_aut_cardGe (m := 3) (by omega) hge2
    exact cardLe_and_cardGe_implies_hasCard hle hge
  | n' + 7 =>
    -- Direct sum of (n'+7) copies of C_1 (i.e. e_i^2 = e_i) has Aut = S_{n'+7} of order (n'+7)!
    have heq_dim : (n' + 7) * 1 = n' + 7 := Nat.mul_one (n' + 7)
    let ωdiag : Fin (n' + 7) → Fin (n' + 7) → K := fun i j => if i = j then one else zero
    have hperf_diag : IsPerfect ωdiag := by
      refine ⟨ωdiag, ?_, ?_⟩ <;> (
        intro i k
        rw [finSum_single i]
        · dsimp [ωdiag]; simp only [↓reduceIte, one_mul]
        · intro j hj; dsimp [ωdiag]; simp [Ne.symm hj, zero_mul])
    have hge_diag : CardGe (EvoAut ωdiag) (fact (n' + 7)) := by
      let toAut : {τ : Fin (n' + 7) → Fin (n' + 7) // Bijective τ} → EvoAut ωdiag := fun ⟨τ, hτ⟩ =>
        evoAutOfMonomial τ hτ (fun _ => one) (fun _ h => zero_ne_one h.symm) (fun a b => by
          rw [npow_one_eq 2, one_mul, one_mul]
          dsimp [ωdiag]
          by_cases hab : a = b
          · subst hab; simp
          · have hne : τ a ≠ τ b := fun h => hab (hτ.1 h)
            simp [hab, hne])
      refine cardGe_of_inj toAut ?_ (cardGe_bij_fin (n' + 7))
      intro ⟨τ₁, hτ₁⟩ ⟨τ₂, hτ₂⟩ h12
      apply Subtype.ext; funext i
      have h0 : (toAut ⟨τ₁, hτ₁⟩).toFun (stdBasis i) = (toAut ⟨τ₂, hτ₂⟩).toFun (stdBasis i) :=
        congrFun (congrArg EvoAut.toFun h12) (stdBasis i)
      dsimp [toAut] at h0
      rw [evoAutOfMonomial_stdBasis, evoAutOfMonomial_stdBasis] at h0
      have hv := congrFun h0 (τ₁ i)
      dsimp [vecSmul, stdBasis] at hv
      simp only [↓reduceIte, mul_one] at hv
      by_cases heq : τ₁ i = τ₂ i
      · exact heq
      · simp only [heq, ↓reduceIte, mul_zero] at hv
        exact False.elim (zero_ne_one hv.symm)
    refine ⟨ωdiag, hperf_diag, ?_⟩
    exact cardLe_and_cardGe_implies_hasCard (perfect_aut_cardLe hperf_diag) hge_diag

end EvoAlgebra

end EvoMaxAut

#print axioms EvoMaxAut.conjecture3_max_perfect
#print axioms EvoMaxAut.conjecture4_max_simple
#print axioms EvoMaxAut.perfect_aut_cardLe
#print axioms EvoMaxAut.simple_aut_cardLe
#print axioms EvoMaxAut.maxPerfectVal_eq_sup

