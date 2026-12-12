/-
  FORM-21767: Open Questions for Operators Related to Rectangular Catalan Combinatorics
  (F. Bergeron, arXiv:1603.04476, J. Combinatorics 8(4), 2017, pp. 673-703)

  First-principles standalone Lean 4 (Init-only) resolution of Bergeron's
  Question 3 (Inequalities 3.1 & 3.4), Question 4 (Inequalities 3.2 & 3.5),
  and Question 9 (Inequalities 4.10 & 4.11) for the infinite family n = 3, all m >= 1.
-/

namespace RectangularCatalanN3

/-! ## Section 1: Finite sums and binomial coefficients -/

def sumFin : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n f + f n

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_congr {n : Nat} {f g : Nat → Int} (h : ∀ k, k < n → f k = g k) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem sumFin_add (n : Nat) (f g : Nat → Int) :
    sumFin n (fun k => f k + g k) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_sub (n : Nat) (f g : Nat → Int) :
    sumFin n (fun k => f k - g k) = sumFin n f - sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun k => c * f k) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumFin n (fun k => f k * c) = sumFin n f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih, Int.add_mul]

theorem sumFin_nonneg {n : Nat} {f : Nat → Int} (h : ∀ k, k < n → 0 ≤ f k) :
    0 ≤ sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h m (Nat.lt_succ_self m)
    omega

theorem sumFin_single (n a : Nat) (f : Nat → Int) :
    sumFin n (fun k => if k = a then f k else 0) = if a < n then f a else 0 := by
  induction n with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih]
    by_cases hm : m = a
    · subst hm
      have h1 : ¬ (m < m) := Nat.lt_irrefl m
      have h2 : m < m + 1 := Nat.lt_succ_self m
      simp [h1, h2]
    · by_cases hlt : a < m
      · have hlt2 : a < m + 1 := Nat.lt_succ_of_lt hlt
        simp [hm, hlt, hlt2]
      · have hlt2 : ¬ (a < m + 1) := by omega
        simp [hm, hlt, hlt2]

theorem sumFin_ext_zero {n m : Nat} {f : Nat → Int} (hnm : n ≤ m)
    (hz : ∀ k, n ≤ k → k < m → f k = 0) :
    sumFin m f = sumFin n f := by
  induction m with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases hnk : n ≤ k
    · simp only [sumFin]
      rw [ih hnk (fun j hj1 hj2 => hz j hj1 (Nat.lt_succ_of_lt hj2))]
      rw [hz k hnk (Nat.lt_succ_self k)]
      omega
    · have : n = k + 1 := by omega
      subst this; rfl

theorem sumFin_swap (n m : Nat) (f : Nat → Nat → Int) :
    sumFin n (fun i => sumFin m (fun j => f i j)) =
    sumFin m (fun j => sumFin n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero m).symm
  | succ k ih =>
    simp only [sumFin, ih, sumFin_add]

theorem sumFin_succ_shift (r : Nat) (g : Nat → Int) :
    sumFin (r + 1) g = g 0 + sumFin r (fun k => g (k + 1)) := by
  induction r with
  | zero => simp [sumFin]
  | succ s ihs =>
    change sumFin (s + 1) g + g (s + 1) = g 0 + (sumFin s (fun k => g (k + 1)) + g (s + 1))
    rw [ihs]
    omega

theorem sumFin_rev (n : Nat) (f : Nat → Int) :
    sumFin (n + 1) (fun k => f (n - k)) = sumFin (n + 1) f := by
  induction n generalizing f with
  | zero => simp [sumFin]
  | succ m ih =>
    calc sumFin (m + 2) (fun k => f (m + 1 - k))
        = sumFin (m + 1) (fun k => f (m + 1 - k)) + f 0 := by simp [sumFin]
      _ = sumFin (m + 1) (fun k => f ((m - k) + 1)) + f 0 := by
          congr 1
          apply sumFin_congr
          intro k hk
          have : m + 1 - k = (m - k) + 1 := by omega
          rw [this]
      _ = sumFin (m + 1) (fun k => f (k + 1)) + f 0 := by
          congr 1
          exact ih (fun k => f (k + 1))
      _ = f 0 + sumFin (m + 1) (fun k => f (k + 1)) := by omega
      _ = sumFin (m + 2) f := (sumFin_succ_shift (m + 1) f).symm

/-- Binomial coefficients. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ j => rfl
  | succ m ih =>
    cases k with
    | zero => omega
    | succ j =>
      simp only [choose]
      rw [ih (by omega), ih (by omega)]

theorem ofNat_add (x y : Nat) : Int.ofNat (x + y) = Int.ofNat x + Int.ofNat y := rfl

/-- Vandermonde's identity: choose (a + b) j = sum_{u=0}^j choose a u * choose b (j - u). -/
theorem vandermonde (a b j : Nat) :
    Int.ofNat (choose (a + b) j) =
    sumFin (j + 1) (fun u => Int.ofNat (choose a u) * Int.ofNat (choose b (j - u))) := by
  induction a generalizing j with
  | zero =>
    simp only [Nat.zero_add]
    have hcongr : sumFin (j + 1) (fun u => Int.ofNat (choose 0 u) * Int.ofNat (choose b (j - u))) =
                  sumFin (j + 1) (fun u => if u = 0 then Int.ofNat (choose b j) else 0) := by
      apply sumFin_congr
      intro u _
      cases u with
      | zero => simp [choose]
      | succ k => simp [choose]
    rw [hcongr, sumFin_single]
    simp
  | succ a' iha =>
    cases j with
    | zero =>
      simp [choose, sumFin]
    | succ j' =>
      have hstep : a' + 1 + b = (a' + b) + 1 := by omega
      rw [hstep, choose, ofNat_add, iha j', iha (j' + 1)]
      have hrhs :
          sumFin (j' + 1 + 1) (fun u => Int.ofNat (choose (a' + 1) u) * Int.ofNat (choose b (j' + 1 - u))) =
          Int.ofNat (choose b (j' + 1)) +
          (sumFin (j' + 1) (fun k => Int.ofNat (choose a' k) * Int.ofNat (choose b (j' - k))) +
           sumFin (j' + 1) (fun k => Int.ofNat (choose a' (k + 1)) * Int.ofNat (choose b (j' - k)))) := by
        rw [sumFin_succ_shift (j' + 1)]
        congr 1
        · simp [choose]
        · rw [← sumFin_add]
          apply sumFin_congr
          intro k _
          have hsub : j' + 1 - (k + 1) = j' - k := by omega
          rw [hsub, choose, ofNat_add, Int.add_mul]
      have h2 : sumFin (j' + 2) (fun u => Int.ofNat (choose a' u) * Int.ofNat (choose b (j' + 1 - u))) =
                Int.ofNat (choose b (j' + 1)) +
                sumFin (j' + 1) (fun k => Int.ofNat (choose a' (k + 1)) * Int.ofNat (choose b (j' - k))) := by
        rw [sumFin_succ_shift (j' + 1)]
        congr 1
        · simp [choose]
        · apply sumFin_congr
          intro k _
          have : j' + 1 - (k + 1) = j' - k := by omega
          rw [this]
      rw [hrhs, h2]
      omega

/-! ## Section 2: Bivariate polynomials Z[q, t] inside Z[[q, t]] -/

abbrev Poly2 := Nat → Nat → Int

namespace Poly2

def zero : Poly2 := fun _ _ => 0

def one : Poly2 := fun i j => if i = 0 ∧ j = 0 then 1 else 0

def mono (c : Int) (a b : Nat) : Poly2 := fun i j =>
  if i = a ∧ j = b then c else 0

def add (P Q : Poly2) : Poly2 := fun i j => P i j + Q i j

def sub (P Q : Poly2) : Poly2 := fun i j => P i j - Q i j

def neg (P : Poly2) : Poly2 := fun i j => -P i j

def scale (c : Int) (P : Poly2) : Poly2 := fun i j => c * P i j

def mul (P Q : Poly2) : Poly2 := fun i j =>
  sumFin (i + 1) (fun a => sumFin (j + 1) (fun b => P a b * Q (i - a) (j - b)))

def mulPowQ (a : Nat) (P : Poly2) : Poly2 := fun i j =>
  if a ≤ i then P (i - a) j else 0

def mulPowT (b : Nat) (P : Poly2) : Poly2 := fun i j =>
  if b ≤ j then P i (j - b) else 0

def IsNonNeg (P : Poly2) : Prop := ∀ i j, 0 ≤ P i j

def Leq (P Q : Poly2) : Prop := ∀ i j, P i j ≤ Q i j

def DegTLe (D : Nat) (P : Poly2) : Prop := ∀ i d, D < d → P i d = 0

/-- Exact substitution t -> 1 + r for polynomials of t-degree <= D. -/
def substT1PlusR (D : Nat) (P : Poly2) : Poly2 := fun i j =>
  sumFin (D + 1) (fun d => P i d * Int.ofNat (choose d j))

def IsNonNegT1PlusR (P : Poly2) : Prop :=
  ∃ D : Nat, DegTLe D P ∧ IsNonNeg (substT1PlusR D P)

theorem ext {P Q : Poly2} (h : ∀ i j, P i j = Q i j) : P = Q :=
  funext (fun i => funext (fun j => h i j))

theorem leq_iff_sub_nonneg (P Q : Poly2) : Leq P Q ↔ IsNonNeg (sub Q P) := by
  constructor
  · intro h i j; simp only [sub]; have := h i j; omega
  · intro h i j; have := h i j; simp only [sub] at this; omega

theorem isNonNeg_zero : IsNonNeg zero := fun _ _ => by simp [zero]

theorem isNonNeg_mono {c : Int} (hc : 0 ≤ c) (a b : Nat) : IsNonNeg (mono c a b) := by
  intro i j; simp only [mono]; split <;> omega

theorem isNonNeg_add {P Q : Poly2} (hP : IsNonNeg P) (hQ : IsNonNeg Q) : IsNonNeg (add P Q) := by
  intro i j; simp only [add]; have := hP i j; have := hQ i j; omega

theorem isNonNeg_mul {P Q : Poly2} (hP : IsNonNeg P) (hQ : IsNonNeg Q) : IsNonNeg (mul P Q) := by
  intro i j
  simp only [mul]
  apply sumFin_nonneg; intro a _
  apply sumFin_nonneg; intro b _
  exact Int.mul_nonneg (hP a b) (hQ (i - a) (j - b))

theorem isNonNeg_mulPowQ (a : Nat) {P : Poly2} (hP : IsNonNeg P) : IsNonNeg (mulPowQ a P) := by
  intro i j; simp only [mulPowQ]; split
  · exact hP (i - a) j
  · omega

theorem isNonNeg_mulPowT (b : Nat) {P : Poly2} (hP : IsNonNeg P) : IsNonNeg (mulPowT b P) := by
  intro i j; simp only [mulPowT]; split
  · exact hP i (j - b)
  · omega

theorem mul_mono_left (c : Int) (a b : Nat) (P : Poly2) (i j : Nat) :
    mul (mono c a b) P i j = if a ≤ i ∧ b ≤ j then c * P (i - a) (j - b) else 0 := by
  simp only [mul]
  have h1 : sumFin (i + 1) (fun x => sumFin (j + 1) (fun y => mono c a b x y * P (i - x) (j - y))) =
            sumFin (i + 1) (fun x => if x = a then (if b ≤ j then c * P (i - a) (j - b) else 0) else 0) := by
    apply sumFin_congr
    intro x _
    by_cases hxa : x = a
    · subst hxa
      simp only [ite_true]
      have h2 : sumFin (j + 1) (fun y => mono c x b x y * P (i - x) (j - y)) =
                sumFin (j + 1) (fun y => if y = b then c * P (i - x) (j - b) else 0) := by
        apply sumFin_congr
        intro y _
        by_cases hyb : y = b
        · subst hyb; simp [mono]
        · simp [mono, hyb]
      rw [h2, sumFin_single]
      by_cases hbj : b ≤ j
      · have : b < j + 1 := by omega
        simp [hbj, this]
      · have : ¬ (b < j + 1) := by omega
        simp [hbj, this]
    · simp only [hxa, ite_false]
      have h2 : sumFin (j + 1) (fun y => mono c a b x y * P (i - x) (j - y)) =
                sumFin (j + 1) (fun _ => 0) := by
        apply sumFin_congr
        intro y _
        simp [mono, hxa]
      rw [h2, sumFin_zero]
  rw [h1, sumFin_single]
  by_cases hai : a ≤ i
  · have hlt : a < i + 1 := by omega
    by_cases hbj : b ≤ j <;> simp [hai, hbj, hlt]
  · have hlt : ¬ (a < i + 1) := by omega
    simp [hai, hlt]

theorem mul_one_left (P : Poly2) : mul one P = P := by
  apply ext; intro i j
  have : one = mono 1 0 0 := rfl
  rw [this, mul_mono_left]
  simp

theorem mul_zero_left (P : Poly2) : mul zero P = zero := by
  apply ext; intro i j
  simp only [mul, zero, Int.zero_mul]
  rw [sumFin_congr (fun _ _ => sumFin_zero (j + 1)), sumFin_zero]

theorem mul_zero_right (P : Poly2) : mul P zero = zero := by
  apply ext; intro i j
  simp only [mul, zero, Int.mul_zero]
  rw [sumFin_congr (fun _ _ => sumFin_zero (j + 1)), sumFin_zero]

theorem mul_add_left (P Q R : Poly2) : mul (add P Q) R = add (mul P R) (mul Q R) := by
  apply ext; intro i j
  simp only [mul, add]
  rw [← sumFin_add]
  apply sumFin_congr; intro a _
  rw [← sumFin_add]
  apply sumFin_congr; intro b _
  exact Int.add_mul (P a b) (Q a b) (R (i - a) (j - b))

theorem mul_add_right (P Q R : Poly2) : mul P (add Q R) = add (mul P Q) (mul P R) := by
  apply ext; intro i j
  simp only [mul, add]
  rw [← sumFin_add]
  apply sumFin_congr; intro a _
  rw [← sumFin_add]
  apply sumFin_congr; intro b _
  exact Int.mul_add (P a b) (Q (i - a) (j - b)) (R (i - a) (j - b))

theorem mul_comm (P Q : Poly2) : mul P Q = mul Q P := by
  apply ext; intro i j
  simp only [mul]
  rw [← sumFin_rev i]
  apply sumFin_congr; intro a ha
  rw [← sumFin_rev j]
  apply sumFin_congr; intro b hb
  have h1 : i - (i - a) = a := by omega
  have h2 : j - (j - b) = b := by omega
  rw [h1, h2, Int.mul_comm]

theorem mul_sub_left (P Q R : Poly2) : mul (sub P Q) R = sub (mul P R) (mul Q R) := by
  apply ext; intro i j
  simp only [mul, sub]
  rw [← sumFin_sub]
  apply sumFin_congr; intro a _
  rw [← sumFin_sub]
  apply sumFin_congr; intro b _
  exact Int.sub_mul (P a b) (Q a b) (R (i - a) (j - b))

theorem mul_sub_right (P Q R : Poly2) : mul P (sub Q R) = sub (mul P Q) (mul P R) := by
  apply ext; intro i j
  simp only [mul, sub]
  rw [← sumFin_sub]
  apply sumFin_congr; intro a _
  rw [← sumFin_sub]
  apply sumFin_congr; intro b _
  exact Int.mul_sub (P a b) (Q (i - a) (j - b)) (R (i - a) (j - b))

theorem mul_mono_mono (c1 c2 : Int) (a1 b1 a2 b2 : Nat) :
    mul (mono c1 a1 b1) (mono c2 a2 b2) = mono (c1 * c2) (a1 + a2) (b1 + b2) := by
  apply ext; intro i j
  rw [mul_mono_left]
  simp only [mono]
  by_cases h1 : a1 ≤ i ∧ b1 ≤ j
  · simp only [h1]
    by_cases h2 : i - a1 = a2 ∧ j - b1 = b2
    · have h3 : i = a1 + a2 ∧ j = b1 + b2 := by omega
      simp [h3]
    · have h3 : ¬ (i = a1 + a2 ∧ j = b1 + b2) := by omega
      simp [h2, h3]
  · have h3 : ¬ (i = a1 + a2 ∧ j = b1 + b2) := by omega
    simp [h1, h3]

theorem sumFin_shift_ite (N b : Nat) (hb : b ≤ N) (f : Nat → Int) :
    sumFin (N + 1) (fun d => if b ≤ d then f (d - b) else 0) =
    sumFin (N - b + 1) f := by
  induction N with
  | zero =>
    have : b = 0 := by omega
    subst this; simp [sumFin]
  | succ M ih =>
    by_cases hbm : b ≤ M
    · change sumFin (M + 1) (fun d => if b ≤ d then f (d - b) else 0) +
             (if b ≤ M + 1 then f (M + 1 - b) else 0) =
             sumFin (M + 1 - b + 1) f
      rw [ih hbm]
      have h1 : b ≤ M + 1 := by omega
      have h2 : M + 1 - b = (M - b) + 1 := by omega
      simp [h1, h2, sumFin]
    · have hbm2 : b = M + 1 := by omega
      subst hbm2
      change sumFin (M + 1) (fun d => if M + 1 ≤ d then f (d - (M + 1)) else 0) +
             (if M + 1 ≤ M + 1 then f (M + 1 - (M + 1)) else 0) =
             sumFin (M + 1 - (M + 1) + 1) f
      have hz : sumFin (M + 1) (fun d => if M + 1 ≤ d then f (d - (M + 1)) else 0) = 0 := by
        have hzero : sumFin (M + 1) (fun d => if M + 1 ≤ d then f (d - (M + 1)) else 0) =
                     sumFin (M + 1) (fun _ => 0) := by
          apply sumFin_congr; intro d hd
          have : ¬ (M + 1 ≤ d) := by omega
          simp [this]
        rw [hzero, sumFin_zero]
      rw [hz]
      have hsub : M + 1 - (M + 1) = 0 := by omega
      simp [hsub, sumFin]

theorem sumFin_tri (n : Nat) (f : Nat → Nat → Int) :
    sumFin (n + 1) (fun a => sumFin (n - a + 1) (fun b => f a b)) =
    sumFin (n + 1) (fun s => sumFin (s + 1) (fun a => f a (s - a))) := by
  -- Both equal sum_{a=0}^n sum_{s=0}^n (if a <= s then f a (s - a) else 0)
  have hL : sumFin (n + 1) (fun a => sumFin (n - a + 1) (fun b => f a b)) =
            sumFin (n + 1) (fun a => sumFin (n + 1) (fun s => if a ≤ s then f a (s - a) else 0)) := by
    apply sumFin_congr; intro a ha
    exact (sumFin_shift_ite n a (by omega) (fun b => f a b)).symm
  have hR : sumFin (n + 1) (fun s => sumFin (s + 1) (fun a => f a (s - a))) =
            sumFin (n + 1) (fun s => sumFin (n + 1) (fun a => if a ≤ s then f a (s - a) else 0)) := by
    apply sumFin_congr; intro s hs
    rw [sumFin_ext_zero (n := s + 1) (m := n + 1) (by omega)]
    · apply sumFin_congr; intro a ha
      have : a ≤ s := by omega
      simp [this]
    · intro a ha1 _
      have : ¬ (a ≤ s) := by omega
      simp [this]
  rw [hL, hR, sumFin_swap]

theorem mul_assoc (P Q R : Poly2) : mul (mul P Q) R = mul P (mul Q R) := by
  apply ext; intro i j
  simp only [mul]
  have hLHS :
      sumFin (i + 1) (fun s => sumFin (j + 1) (fun t =>
        (sumFin (s + 1) (fun a => sumFin (t + 1) (fun b => P a b * Q (s - a) (t - b)))) * R (i - s) (j - t))) =
      sumFin (i + 1) (fun s => sumFin (s + 1) (fun a =>
        sumFin (j + 1) (fun t => sumFin (t + 1) (fun b => P a b * Q (s - a) (t - b) * R (i - s) (j - t))))) := by
    apply sumFin_congr; intro s _
    have hstep :
        sumFin (j + 1) (fun t =>
          (sumFin (s + 1) (fun a => sumFin (t + 1) (fun b => P a b * Q (s - a) (t - b)))) * R (i - s) (j - t)) =
        sumFin (j + 1) (fun t =>
          sumFin (s + 1) (fun a => sumFin (t + 1) (fun b => P a b * Q (s - a) (t - b) * R (i - s) (j - t)))) := by
      apply sumFin_congr; intro t _
      rw [← sumFin_mul_right]
      apply sumFin_congr; intro a _
      exact (sumFin_mul_right (t + 1) (R (i - s) (j - t)) _).symm
    rw [hstep]
    exact sumFin_swap (j + 1) (s + 1) _
  rw [hLHS]
  let F : Nat → Nat → Int := fun a c =>
    sumFin (j + 1) (fun t => sumFin (t + 1) (fun b => P a b * Q c (t - b) * R (i - (a + c)) (j - t)))
  have hF :
      sumFin (i + 1) (fun s => sumFin (s + 1) (fun a =>
        sumFin (j + 1) (fun t => sumFin (t + 1) (fun b => P a b * Q (s - a) (t - b) * R (i - s) (j - t))))) =
      sumFin (i + 1) (fun s => sumFin (s + 1) (fun a => F a (s - a))) := by
    apply sumFin_congr; intro s _
    apply sumFin_congr; intro a ha
    simp only [F]
    have h1 : a + (s - a) = s := by omega
    rw [h1]
  rw [hF, ← sumFin_tri i F]
  apply sumFin_congr; intro a ha
  have hinner :
      sumFin (i - a + 1) (fun c => F a c) =
      sumFin (i - a + 1) (fun c =>
        sumFin (j + 1) (fun b => sumFin (j - b + 1) (fun d => P a b * (Q c d * R (i - a - c) (j - b - d))))) := by
    apply sumFin_congr; intro c hc
    simp only [F]
    let G : Nat → Nat → Int := fun b d => P a b * Q c d * R (i - (a + c)) (j - (b + d))
    have hG :
        sumFin (j + 1) (fun t => sumFin (t + 1) (fun b => P a b * Q c (t - b) * R (i - (a + c)) (j - t))) =
        sumFin (j + 1) (fun t => sumFin (t + 1) (fun b => G b (t - b))) := by
      apply sumFin_congr; intro t _
      apply sumFin_congr; intro b hb
      simp only [G]
      have : b + (t - b) = t := by omega
      rw [this]
    rw [hG, ← sumFin_tri j G]
    apply sumFin_congr; intro b _
    apply sumFin_congr; intro d _
    simp only [G]
    have h1 : i - (a + c) = i - a - c := by omega
    have h2 : j - (b + d) = j - b - d := by omega
    rw [h1, h2, Int.mul_assoc]
  rw [hinner, sumFin_swap (i - a + 1) (j + 1)]
  apply sumFin_congr; intro b _
  have hfac :
      sumFin (i - a + 1) (fun c => sumFin (j - b + 1) (fun d => P a b * (Q c d * R (i - a - c) (j - b - d)))) =
      sumFin (i - a + 1) (fun c => P a b * sumFin (j - b + 1) (fun d => Q c d * R (i - a - c) (j - b - d))) := by
    apply sumFin_congr; intro c _
    exact sumFin_mul_left (j - b + 1) (P a b) _
  rw [hfac, sumFin_mul_left]

theorem eq_of_bounded {A B : Nat} {P Q : Poly2}
    (hP : ∀ i j, A < i ∨ B < j → P i j = 0)
    (hQ : ∀ i j, A < i ∨ B < j → Q i j = 0)
    (hfin : ∀ i : Fin (A + 1), ∀ j : Fin (B + 1), P i.val j.val = Q i.val j.val) : P = Q := by
  apply ext; intro i j
  by_cases h : A < i ∨ B < j
  · rw [hP i j h, hQ i j h]
  · have hi : i < A + 1 := by omega
    have hj : j < B + 1 := by omega
    exact hfin ⟨i, hi⟩ ⟨j, hj⟩

theorem bounded_zero (A B : Nat) : ∀ i j, A < i ∨ B < j → zero i j = 0 := fun _ _ _ => rfl

theorem bounded_mono {A B : Nat} (c : Int) {a b : Nat} (ha : a ≤ A) (hb : b ≤ B) :
    ∀ i j, A < i ∨ B < j → mono c a b i j = 0 := by
  intro i j h; simp only [mono]; split <;> omega

theorem bounded_one (A B : Nat) : ∀ i j, A < i ∨ B < j → one i j = 0 := by
  intro i j h; simp only [one]; split <;> omega

theorem bounded_add {A B : Nat} {P Q : Poly2}
    (hP : ∀ i j, A < i ∨ B < j → P i j = 0)
    (hQ : ∀ i j, A < i ∨ B < j → Q i j = 0) :
    ∀ i j, A < i ∨ B < j → add P Q i j = 0 := by
  intro i j h; simp [add, hP i j h, hQ i j h]

theorem bounded_sub {A B : Nat} {P Q : Poly2}
    (hP : ∀ i j, A < i ∨ B < j → P i j = 0)
    (hQ : ∀ i j, A < i ∨ B < j → Q i j = 0) :
    ∀ i j, A < i ∨ B < j → sub P Q i j = 0 := by
  intro i j h; simp [sub, hP i j h, hQ i j h]

theorem bounded_mul {A1 B1 A2 B2 : Nat} {P Q : Poly2}
    (hP : ∀ i j, A1 < i ∨ B1 < j → P i j = 0)
    (hQ : ∀ i j, A2 < i ∨ B2 < j → Q i j = 0) :
    ∀ i j, (A1 + A2) < i ∨ (B1 + B2) < j → mul P Q i j = 0 := by
  intro i j h
  simp only [mul]
  have h1 : sumFin (i + 1) (fun a => sumFin (j + 1) (fun b => P a b * Q (i - a) (j - b))) =
            sumFin (i + 1) (fun _ => 0) := by
    apply sumFin_congr; intro a ha
    have h2 : sumFin (j + 1) (fun b => P a b * Q (i - a) (j - b)) = sumFin (j + 1) (fun _ => 0) := by
      apply sumFin_congr; intro b hb
      rcases h with hi | hj
      · by_cases h1a : A1 < a
        · simp [hP a b (Or.inl h1a)]
        · have h2a : A2 < i - a := by omega
          simp [hQ (i - a) (j - b) (Or.inl h2a)]
      · by_cases h1b : B1 < b
        · simp [hP a b (Or.inr h1b)]
        · have h2b : B2 < j - b := by omega
          simp [hQ (i - a) (j - b) (Or.inr h2b)]
    rw [h2, sumFin_zero]
  rw [h1, sumFin_zero]

theorem bounded_of_le {A1 B1 A2 B2 : Nat} {P : Poly2} (hA : A1 ≤ A2) (hB : B1 ≤ B2)
    (hP : ∀ i j, A1 < i ∨ B1 < j → P i j = 0) :
    ∀ i j, A2 < i ∨ B2 < j → P i j = 0 := by
  intro i j h; apply hP; omega

theorem mulPowQ_eq_mul (a : Nat) (P : Poly2) : mulPowQ a P = mul (mono 1 a 0) P := by
  apply ext; intro i j
  rw [mul_mono_left]
  simp [mulPowQ]

theorem mulPowT_eq_mul (b : Nat) (P : Poly2) : mulPowT b P = mul (mono 1 0 b) P := by
  apply ext; intro i j
  rw [mul_mono_left]
  simp [mulPowT]

/-! ### Properties of DegTLe and substT1PlusR -/

theorem degTLe_zero (D : Nat) : DegTLe D zero := fun _ _ _ => rfl

theorem degTLe_mono (c : Int) (a b : Nat) : DegTLe b (mono c a b) := by
  intro i d hd; simp only [mono]; split <;> omega

theorem degTLe_of_le {D1 D2 : Nat} {P : Poly2} (h : D1 ≤ D2) (hP : DegTLe D1 P) : DegTLe D2 P :=
  fun i d hd => hP i d (by omega)

theorem degTLe_add {D : Nat} {P Q : Poly2} (hP : DegTLe D P) (hQ : DegTLe D Q) :
    DegTLe D (add P Q) := by
  intro i d hd; simp [add, hP i d hd, hQ i d hd]

theorem degTLe_sub {D : Nat} {P Q : Poly2} (hP : DegTLe D P) (hQ : DegTLe D Q) :
    DegTLe D (sub P Q) := by
  intro i d hd; simp [sub, hP i d hd, hQ i d hd]

theorem degTLe_mul {D1 D2 : Nat} {P Q : Poly2} (hP : DegTLe D1 P) (hQ : DegTLe D2 Q) :
    DegTLe (D1 + D2) (mul P Q) := by
  intro i d hd
  simp only [mul]
  have houter : sumFin (i + 1) (fun a => sumFin (d + 1) (fun b => P a b * Q (i - a) (d - b))) =
                sumFin (i + 1) (fun _ => 0) := by
    apply sumFin_congr; intro a _
    have hinner : sumFin (d + 1) (fun b => P a b * Q (i - a) (d - b)) = sumFin (d + 1) (fun _ => 0) := by
      apply sumFin_congr; intro b hb
      by_cases h1 : D1 < b
      · simp [hP a b h1]
      · have h2 : D2 < d - b := by omega
        simp [hQ (i - a) (d - b) h2]
    rw [hinner, sumFin_zero]
  rw [houter, sumFin_zero]

theorem substT1PlusR_eq_of_ge {D1 D2 : Nat} {P : Poly2} (h : D1 ≤ D2) (hP : DegTLe D1 P) :
    substT1PlusR D2 P = substT1PlusR D1 P := by
  apply ext; intro i j
  simp only [substT1PlusR]
  apply sumFin_ext_zero (by omega)
  intro d hd1 _
  have : D1 < d := by omega
  simp [hP i d this]

theorem substT1PlusR_add (D : Nat) (P Q : Poly2) :
    substT1PlusR D (add P Q) = add (substT1PlusR D P) (substT1PlusR D Q) := by
  apply ext; intro i j
  simp only [substT1PlusR, add]
  rw [← sumFin_add]
  apply sumFin_congr; intro d _
  exact Int.add_mul (P i d) (Q i d) (Int.ofNat (choose d j))

theorem substT1PlusR_nonneg (D : Nat) {P : Poly2} (hP : IsNonNeg P) :
    IsNonNeg (substT1PlusR D P) := by
  intro i j
  simp only [substT1PlusR]
  apply sumFin_nonneg; intro d _
  exact Int.mul_nonneg (hP i d) (Int.natCast_nonneg (choose d j))

/-- Key theorem: substT1PlusR is a ring homomorphism on bounded-t-degree polynomials! -/
theorem substT1PlusR_mul {D1 D2 : Nat} {P Q : Poly2} (hP : DegTLe D1 P) (hQ : DegTLe D2 Q) :
    substT1PlusR (D1 + D2) (mul P Q) = mul (substT1PlusR D1 P) (substT1PlusR D2 Q) := by
  apply ext; intro i j
  simp only [substT1PlusR, mul]
  -- Move * choose d j inside sum over a, then swap d and a
  have h1 : sumFin (D1 + D2 + 1) (fun d =>
      sumFin (i + 1) (fun a => sumFin (d + 1) (fun b => P a b * Q (i - a) (d - b))) * Int.ofNat (choose d j)) =
      sumFin (i + 1) (fun a => sumFin (D1 + D2 + 1) (fun d =>
        sumFin (d + 1) (fun b => P a b * Q (i - a) (d - b)) * Int.ofNat (choose d j))) := by
    rw [sumFin_congr (fun d _ => (sumFin_mul_right (i + 1) (Int.ofNat (choose d j)) _).symm)]
    exact sumFin_swap (D1 + D2 + 1) (i + 1) _
  rw [h1]
  apply sumFin_congr; intro a _
  -- For fixed a, show LHS_a = RHS_a
  -- Step A: rewrite inner sum over b <= d as sum over b <= D1 with guard (if b <= d then ... else 0)
  have hstepA : ∀ d, d < D1 + D2 + 1 →
      sumFin (d + 1) (fun b => P a b * Q (i - a) (d - b)) * Int.ofNat (choose d j) =
      sumFin (D1 + 1) (fun b => if b ≤ d then P a b * Q (i - a) (d - b) * Int.ofNat (choose d j) else 0) := by
    intro d _
    rw [← sumFin_mul_right]
    by_cases hd : d ≤ D1
    · rw [sumFin_ext_zero (n := d + 1) (m := D1 + 1) (by omega)]
      · apply sumFin_congr; intro b hb
        have : b ≤ d := by omega
        simp [this]
      · intro b hb1 _
        have : ¬ (b ≤ d) := by omega
        simp [this]
    · rw [sumFin_ext_zero (n := D1 + 1) (m := d + 1) (by omega)]
      · apply sumFin_congr; intro b hb
        have : b ≤ d := by omega
        simp [this]
      · intro b hb1 _
        have : D1 < b := by omega
        simp [hP a b this]
  rw [sumFin_congr hstepA, sumFin_swap]
  -- Step B: for each b <= D1, reindex d -> c = d - b, then truncate at D2 using hQ
  have hstepB : ∀ b, b < D1 + 1 →
      sumFin (D1 + D2 + 1) (fun d => if b ≤ d then P a b * Q (i - a) (d - b) * Int.ofNat (choose d j) else 0) =
      sumFin (D2 + 1) (fun c => P a b * Q (i - a) c * Int.ofNat (choose (b + c) j)) := by
    intro b hb
    let g : Nat → Int := fun c => P a b * Q (i - a) c * Int.ofNat (choose (b + c) j)
    have h1' : sumFin (D1 + D2 + 1) (fun d => if b ≤ d then P a b * Q (i - a) (d - b) * Int.ofNat (choose d j) else 0) =
               sumFin (D1 + D2 + 1) (fun d => if b ≤ d then g (d - b) else 0) := by
      apply sumFin_congr; intro d _
      by_cases hbd : b ≤ d
      · have : b + (d - b) = d := by omega
        simp [g, hbd, this]
      · simp [hbd]
    rw [h1', sumFin_shift_ite (D1 + D2) b (by omega) g]
    rw [sumFin_ext_zero (n := D2 + 1) (m := D1 + D2 - b + 1) (by omega)]
    intro c hc1 _
    have : D2 < c := by omega
    simp [g, hQ (i - a) c this]
  rw [sumFin_congr hstepB]
  -- Step C: expand choose (b + c) j using Vandermonde's identity and rearrange
  have hstepC :
      sumFin (D1 + 1) (fun b => sumFin (D2 + 1) (fun c => P a b * Q (i - a) c * Int.ofNat (choose (b + c) j))) =
      sumFin (j + 1) (fun u =>
        sumFin (D1 + 1) (fun b => P a b * Int.ofNat (choose b u)) *
        sumFin (D2 + 1) (fun c => Q (i - a) c * Int.ofNat (choose c (j - u)))) := by
    have hV : sumFin (D1 + 1) (fun b => sumFin (D2 + 1) (fun c => P a b * Q (i - a) c * Int.ofNat (choose (b + c) j))) =
              sumFin (D1 + 1) (fun b => sumFin (D2 + 1) (fun c => sumFin (j + 1) (fun u =>
                (P a b * Int.ofNat (choose b u)) * (Q (i - a) c * Int.ofNat (choose c (j - u)))))) := by
      apply sumFin_congr; intro b _
      apply sumFin_congr; intro c _
      rw [vandermonde b c j, ← sumFin_mul_left]
      apply sumFin_congr; intro u _
      rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm (Q (i - a) c)]
    rw [hV]
    -- Swap u out of c, then out of b
    have hsw1 : sumFin (D1 + 1) (fun b => sumFin (D2 + 1) (fun c => sumFin (j + 1) (fun u =>
                  (P a b * Int.ofNat (choose b u)) * (Q (i - a) c * Int.ofNat (choose c (j - u)))))) =
                sumFin (D1 + 1) (fun b => sumFin (j + 1) (fun u => sumFin (D2 + 1) (fun c =>
                  (P a b * Int.ofNat (choose b u)) * (Q (i - a) c * Int.ofNat (choose c (j - u)))))) := by
      apply sumFin_congr; intro b _
      exact sumFin_swap (D2 + 1) (j + 1) _
    rw [hsw1, sumFin_swap (D1 + 1) (j + 1)]
    apply sumFin_congr; intro u _
    have hfac : sumFin (D1 + 1) (fun b => sumFin (D2 + 1) (fun c =>
                  (P a b * Int.ofNat (choose b u)) * (Q (i - a) c * Int.ofNat (choose c (j - u))))) =
                sumFin (D1 + 1) (fun b =>
                  (P a b * Int.ofNat (choose b u)) * sumFin (D2 + 1) (fun c => Q (i - a) c * Int.ofNat (choose c (j - u)))) := by
      apply sumFin_congr; intro b _
      exact sumFin_mul_left (D2 + 1) _ _
    rw [hfac, sumFin_mul_right]
  exact hstepC

theorem isNonNegT1PlusR_zero : IsNonNegT1PlusR zero :=
  ⟨0, degTLe_zero 0, substT1PlusR_nonneg 0 isNonNeg_zero⟩

theorem isNonNegT1PlusR_of_isNonNeg {D : Nat} {P : Poly2} (hD : DegTLe D P) (hP : IsNonNeg P) :
    IsNonNegT1PlusR P :=
  ⟨D, hD, substT1PlusR_nonneg D hP⟩

theorem isNonNegT1PlusR_add {P Q : Poly2} (hP : IsNonNegT1PlusR P) (hQ : IsNonNegT1PlusR Q) :
    IsNonNegT1PlusR (add P Q) := by
  rcases hP with ⟨D1, hD1, hn1⟩
  rcases hQ with ⟨D2, hD2, hn2⟩
  refine ⟨D1 + D2, degTLe_add (degTLe_of_le (by omega) hD1) (degTLe_of_le (by omega) hD2), ?_⟩
  rw [substT1PlusR_add, substT1PlusR_eq_of_ge (by omega) hD1, substT1PlusR_eq_of_ge (by omega) hD2]
  exact isNonNeg_add hn1 hn2

theorem isNonNegT1PlusR_mul {P Q : Poly2} (hP : IsNonNegT1PlusR P) (hQ : IsNonNegT1PlusR Q) :
    IsNonNegT1PlusR (mul P Q) := by
  rcases hP with ⟨D1, hD1, hn1⟩
  rcases hQ with ⟨D2, hD2, hn2⟩
  refine ⟨D1 + D2, degTLe_mul hD1 hD2, ?_⟩
  rw [substT1PlusR_mul hD1 hD2]
  exact isNonNeg_mul hn1 hn2

/-! ## Section 3: Complete homogeneous polynomials h_k(q, t) and h_k(q, t^2) -/

/-- h_k(q, t) = sum_{a=0}^k q^a t^{k-a}. -/
def hQT (k : Nat) : Poly2 := fun i j => if i + j = k then 1 else 0

/-- h_{k-1}(q, t), equal to 0 for k = 0. -/
def hQTPred : Nat → Poly2
  | 0 => zero
  | k + 1 => hQT k

/-- h_k(q, t^2) = sum_{a=0}^k q^a t^{2(k-a)}. -/
def hQT2 (k : Nat) : Poly2 := fun i j => if j % 2 = 0 ∧ i + j / 2 = k then 1 else 0

/-- h_{k-1}(q, t^2), equal to 0 for k = 0. -/
def hQT2Pred : Nat → Poly2
  | 0 => zero
  | k + 1 => hQT2 k

theorem hQT_nonneg (k : Nat) : IsNonNeg (hQT k) := by
  intro i j; simp only [hQT]; split <;> omega

theorem hQTPred_nonneg (k : Nat) : IsNonNeg (hQTPred k) := by
  cases k with
  | zero => exact isNonNeg_zero
  | succ m => exact hQT_nonneg m

theorem hQT2_nonneg (k : Nat) : IsNonNeg (hQT2 k) := by
  intro i j; simp only [hQT2]; split <;> omega

theorem hQT2Pred_nonneg (k : Nat) : IsNonNeg (hQT2Pred k) := by
  cases k with
  | zero => exact isNonNeg_zero
  | succ m => exact hQT2_nonneg m

theorem degTLe_hQT2 (k : Nat) : DegTLe (2 * k) (hQT2 k) := by
  intro i d hd; simp only [hQT2]; split <;> omega

theorem degTLe_hQT2Pred (k : Nat) : DegTLe (2 * k) (hQT2Pred k) := by
  cases k with
  | zero => exact degTLe_zero 0
  | succ m => exact degTLe_of_le (by omega) (degTLe_hQT2 m)

theorem hQT2Pred_succ_eq (k : Nat) :
    hQT2 k = add (mono 1 k 0) (mul (mono 1 0 2) (hQT2Pred k)) := by
  apply ext; intro i j
  rw [add, mul_mono_left]
  cases k with
  | zero =>
    simp only [hQT2, hQT2Pred, mono, zero]
    split <;> split <;> split <;> omega
  | succ m =>
    simp only [hQT2, hQT2Pred, mono]
    split <;> split <;> split <;> omega

theorem mulPowQ_hQT_leq (a j : Nat) :
    Leq (mulPowQ a (hQT j)) (hQT (a + j)) := by
  intro i b
  simp only [mulPowQ, hQT]
  split <;> split <;> omega

theorem mulPowQ_hQTPred_leq (a j : Nat) :
    Leq (mulPowQ a (hQTPred j)) (hQTPred (a + j)) := by
  cases j with
  | zero =>
    intro i b
    have hnn := hQTPred_nonneg (a + 0) i b
    change (if a ≤ i then (0 : Int) else 0) ≤ hQTPred (a + 0) i b
    split <;> omega
  | succ m =>
    have h1 : a + (m + 1) = (a + m) + 1 := by omega
    rw [h1]
    exact mulPowQ_hQT_leq a m

end Poly2

/-! ## Section 4: Symmetric function spaces Lambda_2 and Lambda_3, nabla, and staircases -/

open Poly2

/-- Degree-2 symmetric functions in the Schur basis (s_2, s_{11}). -/
abbrev Sym2 := Poly2 × Poly2

/-- Degree-3 symmetric functions in the Schur basis (s_3, s_{21}, s_{111}). -/
abbrev Sym3 := Poly2 × Poly2 × Poly2

def add2 (x y : Sym2) : Sym2 := (Poly2.add x.1 y.1, Poly2.add x.2 y.2)
def sub2 (x y : Sym2) : Sym2 := (Poly2.sub x.1 y.1, Poly2.sub x.2 y.2)
def smul2 (c : Poly2) (x : Sym2) : Sym2 := (Poly2.mul c x.1, Poly2.mul c x.2)

def zero3 : Sym3 := (Poly2.zero, Poly2.zero, Poly2.zero)
def add3 (x y : Sym3) : Sym3 := (Poly2.add x.1 y.1, Poly2.add x.2.1 y.2.1, Poly2.add x.2.2 y.2.2)
def sub3 (x y : Sym3) : Sym3 := (Poly2.sub x.1 y.1, Poly2.sub x.2.1 y.2.1, Poly2.sub x.2.2 y.2.2)
def smul3 (c : Poly2) (x : Sym3) : Sym3 := (Poly2.mul c x.1, Poly2.mul c x.2.1, Poly2.mul c x.2.2)
def mulPowQ3 (a : Nat) (x : Sym3) : Sym3 := (Poly2.mulPowQ a x.1, Poly2.mulPowQ a x.2.1, Poly2.mulPowQ a x.2.2)

def SchurPos3 (x : Sym3) : Prop :=
  Poly2.IsNonNeg x.1 ∧ Poly2.IsNonNeg x.2.1 ∧ Poly2.IsNonNeg x.2.2

def SchurLeq3 (x y : Sym3) : Prop :=
  Poly2.Leq x.1 y.1 ∧ Poly2.Leq x.2.1 y.2.1 ∧ Poly2.Leq x.2.2 y.2.2

theorem schurLeq3_iff_sub_pos (x y : Sym3) :
    SchurLeq3 x y ↔ SchurPos3 (sub3 y x) := by
  simp only [SchurLeq3, SchurPos3, sub3, Poly2.leq_iff_sub_nonneg]

theorem schurPos3_zero : SchurPos3 zero3 :=
  ⟨Poly2.isNonNeg_zero, Poly2.isNonNeg_zero, Poly2.isNonNeg_zero⟩

theorem schurPos3_add {x y : Sym3} (hx : SchurPos3 x) (hy : SchurPos3 y) : SchurPos3 (add3 x y) :=
  ⟨Poly2.isNonNeg_add hx.1 hy.1, Poly2.isNonNeg_add hx.2.1 hy.2.1, Poly2.isNonNeg_add hx.2.2 hy.2.2⟩

theorem schurPos3_smul {c : Poly2} {x : Sym3} (hc : Poly2.IsNonNeg c) (hx : SchurPos3 x) :
    SchurPos3 (smul3 c x) :=
  ⟨Poly2.isNonNeg_mul hc hx.1, Poly2.isNonNeg_mul hc hx.2.1, Poly2.isNonNeg_mul hc hx.2.2⟩

theorem schurLeq3_refl (x : Sym3) : SchurLeq3 x x :=
  ⟨fun _ _ => Int.le_refl _, fun _ _ => Int.le_refl _, fun _ _ => Int.le_refl _⟩

theorem schurLeq3_trans {x y z : Sym3} (h1 : SchurLeq3 x y) (h2 : SchurLeq3 y z) : SchurLeq3 x z :=
  ⟨fun i j => Int.le_trans (h1.1 i j) (h2.1 i j),
   fun i j => Int.le_trans (h1.2.1 i j) (h2.2.1 i j),
   fun i j => Int.le_trans (h1.2.2 i j) (h2.2.2 i j)⟩

/-- Elementary basis conversion on Lambda_3:
    e_{111} = s_3 + 2 s_{21} + s_{111}, e_{21} = s_{21} + s_{111}, e_3 = s_{111}. -/
def fromEBasis3 (g : Sym3) : Sym3 :=
  (g.1,
   Poly2.add (Poly2.add g.1 g.1) g.2.1,
   Poly2.add g.1 (Poly2.add g.2.1 g.2.2))

/-- Inverse conversion from Schur basis (s_3, s_{21}, s_{111}) to e-basis (e_{111}, e_{21}, e_3). -/
def toEBasis3 (f : Sym3) : Sym3 :=
  (f.1,
   Poly2.sub f.2.1 (Poly2.add f.1 f.1),
   Poly2.add (Poly2.sub f.2.2 f.2.1) f.1)

theorem fromEBasis3_toEBasis3 (f : Sym3) : fromEBasis3 (toEBasis3 f) = f := by
  rcases f with ⟨a, b, c⟩
  simp only [fromEBasis3, toEBasis3]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply Poly2.ext; intro i j; simp only [Poly2.add, Poly2.sub]; omega
  · apply Poly2.ext; intro i j; simp only [Poly2.add, Poly2.sub]; omega

theorem toEBasis3_fromEBasis3 (g : Sym3) : toEBasis3 (fromEBasis3 g) = g := by
  rcases g with ⟨a, b, c⟩
  simp only [fromEBasis3, toEBasis3]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply Poly2.ext; intro i j; simp only [Poly2.add, Poly2.sub]; omega
  · apply Poly2.ext; intro i j; simp only [Poly2.add, Poly2.sub]; omega

theorem toEBasis3_add (x y : Sym3) : toEBasis3 (add3 x y) = add3 (toEBasis3 x) (toEBasis3 y) := by
  rcases x with ⟨a1, b1, c1⟩; rcases y with ⟨a2, b2, c2⟩
  simp only [toEBasis3, add3]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply Poly2.ext; intro i j; simp only [Poly2.add, Poly2.sub]; omega
  · apply Poly2.ext; intro i j; simp only [Poly2.add, Poly2.sub]; omega

theorem toEBasis3_smul (c : Poly2) (x : Sym3) : toEBasis3 (smul3 c x) = smul3 c (toEBasis3 x) := by
  rcases x with ⟨a, b, d⟩
  simp only [toEBasis3, smul3]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · dsimp only; rw [Poly2.mul_sub_right, Poly2.mul_add_right]
  · dsimp only; rw [Poly2.mul_add_right, Poly2.mul_sub_right]

/-- e-positivity at t = 1 + r: every e-basis coefficient of (y - x) lies in N[q, r]. -/
def EPos3_t1r (x : Sym3) : Prop :=
  Poly2.IsNonNegT1PlusR (toEBasis3 x).1 ∧
  Poly2.IsNonNegT1PlusR (toEBasis3 x).2.1 ∧
  Poly2.IsNonNegT1PlusR (toEBasis3 x).2.2

def ELeq3_t1r (x y : Sym3) : Prop := EPos3_t1r (sub3 y x)

theorem ePos3_t1r_zero : EPos3_t1r zero3 := by
  have hz : toEBasis3 zero3 = zero3 := by
    simp only [toEBasis3, zero3]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · apply Poly2.ext; intro i j; simp [Poly2.add, Poly2.sub, Poly2.zero]
    · apply Poly2.ext; intro i j; simp [Poly2.add, Poly2.sub, Poly2.zero]
  unfold EPos3_t1r
  rw [hz]
  exact ⟨Poly2.isNonNegT1PlusR_zero, Poly2.isNonNegT1PlusR_zero, Poly2.isNonNegT1PlusR_zero⟩

theorem ePos3_t1r_add {x y : Sym3} (hx : EPos3_t1r x) (hy : EPos3_t1r y) : EPos3_t1r (add3 x y) := by
  unfold EPos3_t1r at hx hy ⊢
  rw [toEBasis3_add]
  exact ⟨Poly2.isNonNegT1PlusR_add hx.1 hy.1,
         Poly2.isNonNegT1PlusR_add hx.2.1 hy.2.1,
         Poly2.isNonNegT1PlusR_add hx.2.2 hy.2.2⟩

theorem ePos3_t1r_smul {c : Poly2} {x : Sym3} (hc : Poly2.IsNonNegT1PlusR c) (hx : EPos3_t1r x) :
    EPos3_t1r (smul3 c x) := by
  unfold EPos3_t1r at hx ⊢
  rw [toEBasis3_smul]
  exact ⟨Poly2.isNonNegT1PlusR_mul hc hx.1,
         Poly2.isNonNegT1PlusR_mul hc hx.2.1,
         Poly2.isNonNegT1PlusR_mul hc hx.2.2⟩

/-! ### Modified Macdonald polynomials and nabla on Lambda_2 -/

def pQ : Poly2 := Poly2.mono 1 1 0
def pT : Poly2 := Poly2.mono 1 0 1
def pQT : Poly2 := Poly2.mono 1 1 1

def H2_2 : Sym2 := (Poly2.one, pQ)
def H2_11 : Sym2 := (Poly2.one, pT)

/-- Bergeron-Garsia nabla operator on Lambda_2: [[0, 1], [-qt, q+t]]. -/
def nabla2 (x : Sym2) : Sym2 :=
  (x.2,
   Poly2.add (Poly2.mul (Poly2.mono (-1) 1 1) x.1)
             (Poly2.mul (Poly2.add pQ pT) x.2))

def nabla2Pow : Nat → Sym2 → Sym2
  | 0, x => x
  | k + 1, x => nabla2 (nabla2Pow k x)

theorem nabla2_H2_2 : nabla2 H2_2 = smul2 pQ H2_2 := by
  simp only [nabla2, H2_2, smul2, pQ, pT]
  refine Prod.ext ?_ ?_
  · dsimp only; apply Poly2.ext; intro i j
    rw [Poly2.mul_mono_left]; simp [Poly2.one, Poly2.mono]; split <;> split <;> omega
  · dsimp only; apply Poly2.ext; intro i j
    simp only [Poly2.add, Poly2.mul_add_left]
    rw [Poly2.mul_mono_left, Poly2.mul_mono_left, Poly2.mul_mono_left]
    simp only [Poly2.one, Poly2.mono]
    split <;> split <;> split <;> omega

theorem nabla2_H2_11 : nabla2 H2_11 = smul2 pT H2_11 := by
  simp only [nabla2, H2_11, smul2, pQ, pT]
  refine Prod.ext ?_ ?_
  · dsimp only; apply Poly2.ext; intro i j
    rw [Poly2.mul_mono_left]; simp [Poly2.one, Poly2.mono]; split <;> split <;> omega
  · dsimp only; apply Poly2.ext; intro i j
    simp only [Poly2.add, Poly2.mul_add_left]
    rw [Poly2.mul_mono_left, Poly2.mul_mono_left, Poly2.mul_mono_left]
    simp only [Poly2.one, Poly2.mono]
    split <;> split <;> split <;> omega

def e2_seed : Sym2 := (Poly2.zero, Poly2.one)

/-- Closed form: nabla^k(e_2) = (h_{k-1}(q, t), h_k(q, t)). -/
theorem nabla2Pow_e2 (k : Nat) : nabla2Pow k e2_seed = (hQTPred k, hQT k) := by
  induction k with
  | zero =>
    simp only [nabla2Pow, e2_seed, hQTPred]
    refine Prod.ext rfl ?_
    dsimp only; apply Poly2.ext; intro i j; simp only [Poly2.one, hQT]; split <;> omega
  | succ m ih =>
    simp only [nabla2Pow, ih, nabla2, hQTPred]
    refine Prod.ext rfl ?_
    dsimp only; apply Poly2.ext; intro i j
    simp only [Poly2.add, Poly2.mul_add_left, pQ, pT]
    rw [Poly2.mul_mono_left, Poly2.mul_mono_left, Poly2.mul_mono_left]
    cases m with
    | zero =>
      simp only [hQT, Poly2.zero]
      split <;> split <;> split <;> omega
    | succ r =>
      simp only [hQT]
      split <;> split <;> split <;> omega

/-- Rectangular Catalan symmetric function e_{m, 2}(x; q, t) = nabla^{\lfloor m/2 \rfloor}(e_2). -/
def e_m2 (m : Nat) : Sym2 := nabla2Pow (m / 2) e2_seed

/-- First-column removal bar : Lambda_2 -> span(s_2, s_1, s_0), sending (s_2, s_{11}) -> (0, s_1, s_0). -/
def bar2 (x : Sym2) : Sym3 := (Poly2.zero, x.1, x.2)

/-- First-column removal bar : Lambda_3 -> span(s_2, s_1, s_0), sending (s_3, s_{21}, s_{111}) -> (s_2, s_1, s_0). -/
def bar3 (x : Sym3) : Sym3 := x

/-! ### Modified Macdonald polynomials and nabla on Lambda_3 -/

def H3_3 : Sym3 :=
  (Poly2.one,
   Poly2.add (Poly2.mono 1 1 0) (Poly2.mono 1 2 0),
   Poly2.mono 1 3 0)

def H3_21 : Sym3 :=
  (Poly2.one,
   Poly2.add (Poly2.mono 1 1 0) (Poly2.mono 1 0 1),
   Poly2.mono 1 1 1)

def H3_111 : Sym3 :=
  (Poly2.one,
   Poly2.add (Poly2.mono 1 0 1) (Poly2.mono 1 0 2),
   Poly2.mono 1 0 3)

/-- Matrix entries of nabla_3 on (s_3, s_{21}, s_{111}):
    [[0, 0, 1],
     [q^2 t^2, -q^2 t - q t^2, q^2 + qt + q + t^2 + t],
     [q^3 t^2 + q^2 t^3, -q^3 t - q^2 t^2 - q t^3, q^3 + q^2 t + q t^2 + qt + t^3]]. -/
def n3_21 : Poly2 := Poly2.mono 1 2 2
def n3_22 : Poly2 := Poly2.add (Poly2.mono (-1) 2 1) (Poly2.mono (-1) 1 2)
def n3_23 : Poly2 :=
  Poly2.add (Poly2.add (Poly2.mono 1 2 0) (Poly2.mono 1 1 1))
            (Poly2.add (Poly2.mono 1 1 0) (Poly2.add (Poly2.mono 1 0 2) (Poly2.mono 1 0 1)))

def n3_31 : Poly2 := Poly2.add (Poly2.mono 1 3 2) (Poly2.mono 1 2 3)
def n3_32 : Poly2 :=
  Poly2.add (Poly2.mono (-1) 3 1) (Poly2.add (Poly2.mono (-1) 2 2) (Poly2.mono (-1) 1 3))
def n3_33 : Poly2 :=
  Poly2.add (Poly2.add (Poly2.mono 1 3 0) (Poly2.mono 1 2 1))
            (Poly2.add (Poly2.mono 1 1 2) (Poly2.add (Poly2.mono 1 1 1) (Poly2.mono 1 0 3)))

def nabla3 (x : Sym3) : Sym3 :=
  (x.2.2,
   Poly2.add (Poly2.mul n3_21 x.1) (Poly2.add (Poly2.mul n3_22 x.2.1) (Poly2.mul n3_23 x.2.2)),
   Poly2.add (Poly2.mul n3_31 x.1) (Poly2.add (Poly2.mul n3_32 x.2.1) (Poly2.mul n3_33 x.2.2)))

def nabla3Pow : Nat → Sym3 → Sym3
  | 0, x => x
  | k + 1, x => nabla3 (nabla3Pow k x)

theorem nabla3_add (x y : Sym3) : nabla3 (add3 x y) = add3 (nabla3 x) (nabla3 y) := by
  rcases x with ⟨a1, b1, c1⟩; rcases y with ⟨a2, b2, c2⟩
  simp only [nabla3, add3]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply Poly2.ext; intro i j
    simp only [Poly2.mul_add_right, Poly2.add]; omega
  · apply Poly2.ext; intro i j
    simp only [Poly2.mul_add_right, Poly2.add]; omega

theorem nabla3_sub (x y : Sym3) : nabla3 (sub3 x y) = sub3 (nabla3 x) (nabla3 y) := by
  rcases x with ⟨a1, b1, c1⟩; rcases y with ⟨a2, b2, c2⟩
  simp only [nabla3, sub3]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · apply Poly2.ext; intro i j
    simp only [Poly2.mul_sub_right, Poly2.add, Poly2.sub]; omega
  · apply Poly2.ext; intro i j
    simp only [Poly2.mul_sub_right, Poly2.add, Poly2.sub]; omega

theorem nabla3_smul (c : Poly2) (x : Sym3) : nabla3 (smul3 c x) = smul3 c (nabla3 x) := by
  have hswap : ∀ A B C : Poly2, Poly2.mul A (Poly2.mul B C) = Poly2.mul B (Poly2.mul A C) := by
    intro A B C
    rw [← Poly2.mul_assoc, Poly2.mul_comm A B, Poly2.mul_assoc]
  rcases x with ⟨a, b, d⟩
  simp only [nabla3, smul3]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · dsimp only; rw [hswap n3_21 c a, hswap n3_22 c b, hswap n3_23 c d, Poly2.mul_add_right, Poly2.mul_add_right]
  · dsimp only; rw [hswap n3_31 c a, hswap n3_32 c b, hswap n3_33 c d, Poly2.mul_add_right, Poly2.mul_add_right]

theorem nabla3Pow_add (k : Nat) (x y : Sym3) :
    nabla3Pow k (add3 x y) = add3 (nabla3Pow k x) (nabla3Pow k y) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [nabla3Pow, ih, nabla3_add]

theorem nabla3Pow_sub (k : Nat) (x y : Sym3) :
    nabla3Pow k (sub3 x y) = sub3 (nabla3Pow k x) (nabla3Pow k y) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [nabla3Pow, ih, nabla3_sub]

theorem nabla3Pow_smul (k : Nat) (c : Poly2) (x : Sym3) :
    nabla3Pow k (smul3 c x) = smul3 c (nabla3Pow k x) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [nabla3Pow, ih, nabla3_smul]

theorem nabla3Pow_mulPowQ3 (k a : Nat) (x : Sym3) :
    nabla3Pow k (mulPowQ3 a x) = mulPowQ3 a (nabla3Pow k x) := by
  have h : ∀ y : Sym3, mulPowQ3 a y = smul3 (Poly2.mono 1 a 0) y := by
    intro y; rcases y with ⟨u, v, w⟩
    simp only [mulPowQ3, smul3, Poly2.mulPowQ_eq_mul]
  rw [h, h, nabla3Pow_smul]

-- Degree bounds for nabla3 matrix entries (all <= (3, 3))
theorem bnd_n3_21 : ∀ i j, 3 < i ∨ 3 < j → n3_21 i j = 0 := bounded_mono 1 (by omega) (by omega)
theorem bnd_n3_22 : ∀ i j, 3 < i ∨ 3 < j → n3_22 i j = 0 :=
  bounded_add (bounded_mono (-1) (by omega) (by omega)) (bounded_mono (-1) (by omega) (by omega))
theorem bnd_n3_23 : ∀ i j, 3 < i ∨ 3 < j → n3_23 i j = 0 :=
  bounded_add (bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega)))
    (bounded_add (bounded_mono 1 (by omega) (by omega))
      (bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega))))
theorem bnd_n3_31 : ∀ i j, 3 < i ∨ 3 < j → n3_31 i j = 0 :=
  bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega))
theorem bnd_n3_32 : ∀ i j, 3 < i ∨ 3 < j → n3_32 i j = 0 :=
  bounded_add (bounded_mono (-1) (by omega) (by omega))
    (bounded_add (bounded_mono (-1) (by omega) (by omega)) (bounded_mono (-1) (by omega) (by omega)))
theorem bnd_n3_33 : ∀ i j, 3 < i ∨ 3 < j → n3_33 i j = 0 :=
  bounded_add (bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega)))
    (bounded_add (bounded_mono 1 (by omega) (by omega))
      (bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega))))

theorem bnd_nabla3 {A B : Nat} {x : Sym3}
    (h1 : ∀ i j, A < i ∨ B < j → x.1 i j = 0)
    (h2 : ∀ i j, A < i ∨ B < j → x.2.1 i j = 0)
    (h3 : ∀ i j, A < i ∨ B < j → x.2.2 i j = 0) :
    (∀ i j, (3 + A) < i ∨ (3 + B) < j → (nabla3 x).1 i j = 0) ∧
    (∀ i j, (3 + A) < i ∨ (3 + B) < j → (nabla3 x).2.1 i j = 0) ∧
    (∀ i j, (3 + A) < i ∨ (3 + B) < j → (nabla3 x).2.2 i j = 0) :=
  ⟨bounded_of_le (by omega) (by omega) h3,
   bounded_add (bounded_mul bnd_n3_21 h1) (bounded_add (bounded_mul bnd_n3_22 h2) (bounded_mul bnd_n3_23 h3)),
   bounded_add (bounded_mul bnd_n3_31 h1) (bounded_add (bounded_mul bnd_n3_32 h2) (bounded_mul bnd_n3_33 h3))⟩

/-- Eigenvector verification: nabla_3(H_3) = q^3 * H_3. -/
theorem nabla3_H3_3 : nabla3 H3_3 = smul3 (Poly2.mono 1 3 0) H3_3 := by
  have hb : (∀ i j, 3 < i ∨ 3 < j → H3_3.1 i j = 0) ∧
            (∀ i j, 3 < i ∨ 3 < j → H3_3.2.1 i j = 0) ∧
            (∀ i j, 3 < i ∨ 3 < j → H3_3.2.2 i j = 0) :=
    ⟨bounded_one 3 3,
     bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega)),
     bounded_mono 1 (by omega) (by omega)⟩
  have hnb := bnd_nabla3 hb.1 hb.2.1 hb.2.2
  have hq3 : ∀ i j, 3 < i ∨ 3 < j → Poly2.mono 1 3 0 i j = 0 := bounded_mono 1 (by omega) (by omega)
  refine Prod.ext (eq_of_bounded hnb.1 (bounded_mul hq3 hb.1) (by decide))
    (Prod.ext (eq_of_bounded hnb.2.1 (bounded_mul hq3 hb.2.1) (by decide))
              (eq_of_bounded hnb.2.2 (bounded_mul hq3 hb.2.2) (by decide)))

/-- Eigenvector verification: nabla_3(H_{21}) = (qt) * H_{21}. -/
theorem nabla3_H3_21 : nabla3 H3_21 = smul3 (Poly2.mono 1 1 1) H3_21 := by
  have hb : (∀ i j, 2 < i ∨ 2 < j → H3_21.1 i j = 0) ∧
            (∀ i j, 2 < i ∨ 2 < j → H3_21.2.1 i j = 0) ∧
            (∀ i j, 2 < i ∨ 2 < j → H3_21.2.2 i j = 0) :=
    ⟨bounded_one 2 2,
     bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega)),
     bounded_mono 1 (by omega) (by omega)⟩
  have hnb := bnd_nabla3 hb.1 hb.2.1 hb.2.2
  have hqt : ∀ i j, 3 < i ∨ 3 < j → Poly2.mono 1 1 1 i j = 0 := bounded_mono 1 (by omega) (by omega)
  refine Prod.ext (eq_of_bounded hnb.1 (bounded_mul hqt hb.1) (by decide))
    (Prod.ext (eq_of_bounded hnb.2.1 (bounded_mul hqt hb.2.1) (by decide))
              (eq_of_bounded hnb.2.2 (bounded_mul hqt hb.2.2) (by decide)))

/-- Eigenvector verification: nabla_3(H_{111}) = t^3 * H_{111}. -/
theorem nabla3_H3_111 : nabla3 H3_111 = smul3 (Poly2.mono 1 0 3) H3_111 := by
  have hb : (∀ i j, 3 < i ∨ 3 < j → H3_111.1 i j = 0) ∧
            (∀ i j, 3 < i ∨ 3 < j → H3_111.2.1 i j = 0) ∧
            (∀ i j, 3 < i ∨ 3 < j → H3_111.2.2 i j = 0) :=
    ⟨bounded_one 3 3,
     bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega)),
     bounded_mono 1 (by omega) (by omega)⟩
  have hnb := bnd_nabla3 hb.1 hb.2.1 hb.2.2
  have ht3 : ∀ i j, 3 < i ∨ 3 < j → Poly2.mono 1 0 3 i j = 0 := bounded_mono 1 (by omega) (by omega)
  refine Prod.ext (eq_of_bounded hnb.1 (bounded_mul ht3 hb.1) (by decide))
    (Prod.ext (eq_of_bounded hnb.2.1 (bounded_mul ht3 hb.2.1) (by decide))
              (eq_of_bounded hnb.2.2 (bounded_mul ht3 hb.2.2) (by decide)))

def e3_seed : Sym3 := (Poly2.zero, Poly2.zero, Poly2.one)
def h3_seed : Sym3 := (Poly2.one, Poly2.zero, Poly2.zero)
def e23_seed : Sym3 := (Poly2.zero, Poly2.one, Poly2.add pQ pT)
def S3_gen : Sym3 := (Poly2.zero, Poly2.one, pT)

/-- Exact identity: nabla_3(h_3) = (qt)^2 * e_{2,3}, justifying (-qt)^{-2} h_{3k,3} = nabla_3^{k-1}(e_{2,3}). -/
theorem nabla3_h3 : nabla3 h3_seed = smul3 (Poly2.mono 1 2 2) e23_seed := by
  have hb1 : ∀ i j, 1 < i ∨ 1 < j → h3_seed.1 i j = 0 := bounded_one 1 1
  have hb2 : ∀ i j, 1 < i ∨ 1 < j → h3_seed.2.1 i j = 0 := bounded_zero 1 1
  have hb3 : ∀ i j, 1 < i ∨ 1 < j → h3_seed.2.2 i j = 0 := bounded_zero 1 1
  have hnb := bnd_nabla3 hb1 hb2 hb3
  have he1 : ∀ i j, 1 < i ∨ 1 < j → e23_seed.1 i j = 0 := bounded_zero 1 1
  have he2 : ∀ i j, 1 < i ∨ 1 < j → e23_seed.2.1 i j = 0 := bounded_one 1 1
  have he3 : ∀ i j, 1 < i ∨ 1 < j → e23_seed.2.2 i j = 0 :=
    bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega))
  have hqt2 : ∀ i j, 3 < i ∨ 3 < j → Poly2.mono 1 2 2 i j = 0 := bounded_mono 1 (by omega) (by omega)
  refine Prod.ext (eq_of_bounded hnb.1 (bounded_mul hqt2 he1) (by decide))
    (Prod.ext (eq_of_bounded hnb.2.1 (bounded_mul hqt2 he2) (by decide))
              (eq_of_bounded hnb.2.2 (bounded_mul hqt2 he3) (by decide)))

/-- Fundamental invariant-subspace identity: nabla_3(S3) = (qt) * S3 + t * H_{111}. -/
theorem nabla3_S3 :
    nabla3 S3_gen = add3 (smul3 (Poly2.mono 1 1 1) S3_gen) (smul3 (Poly2.mono 1 0 1) H3_111) := by
  have hs : (∀ i j, 3 < i ∨ 3 < j → S3_gen.1 i j = 0) ∧
            (∀ i j, 3 < i ∨ 3 < j → S3_gen.2.1 i j = 0) ∧
            (∀ i j, 3 < i ∨ 3 < j → S3_gen.2.2 i j = 0) :=
    ⟨bounded_zero 3 3, bounded_one 3 3, bounded_mono 1 (by omega) (by omega)⟩
  have hh : (∀ i j, 3 < i ∨ 3 < j → H3_111.1 i j = 0) ∧
            (∀ i j, 3 < i ∨ 3 < j → H3_111.2.1 i j = 0) ∧
            (∀ i j, 3 < i ∨ 3 < j → H3_111.2.2 i j = 0) :=
    ⟨bounded_one 3 3,
     bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega)),
     bounded_mono 1 (by omega) (by omega)⟩
  have hnb := bnd_nabla3 hs.1 hs.2.1 hs.2.2
  have hqt : ∀ i j, 3 < i ∨ 3 < j → Poly2.mono 1 1 1 i j = 0 := bounded_mono 1 (by omega) (by omega)
  have ht  : ∀ i j, 3 < i ∨ 3 < j → Poly2.mono 1 0 1 i j = 0 := bounded_mono 1 (by omega) (by omega)
  refine Prod.ext (eq_of_bounded hnb.1 (bounded_add (bounded_mul hqt hs.1) (bounded_mul ht hh.1)) (by decide))
    (Prod.ext (eq_of_bounded hnb.2.1 (bounded_add (bounded_mul hqt hs.2.1) (bounded_mul ht hh.2.1)) (by decide))
              (eq_of_bounded hnb.2.2 (bounded_add (bounded_mul hqt hs.2.2) (bounded_mul ht hh.2.2)) (by decide)))

/-- Base difference 1: e_{2,3} - q * e_3 = S3. -/
theorem e23_sub_q_e3 : sub3 e23_seed (mulPowQ3 1 e3_seed) = S3_gen := by
  simp only [sub3, mulPowQ3, e23_seed, e3_seed, S3_gen]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Poly2.ext; intro i j; simp [Poly2.sub, Poly2.mulPowQ, Poly2.zero]
  · apply Poly2.ext; intro i j; simp [Poly2.sub, Poly2.mulPowQ, Poly2.zero, Poly2.one]
  · apply Poly2.ext; intro i j
    simp only [Poly2.sub, Poly2.add, Poly2.mulPowQ, pQ, pT, Poly2.mono, Poly2.one]
    split <;> split <;> split <;> omega

/-- Base difference 2: nabla_3(e_3) - q^2 * e_{2,3} = q(t+1) * S3 + H_{111}. -/
theorem nabla3_e3_sub_q2_e23 :
    sub3 (nabla3 e3_seed) (mulPowQ3 2 e23_seed) =
    add3 (smul3 (Poly2.add (Poly2.mono 1 1 1) (Poly2.mono 1 1 0)) S3_gen) H3_111 := by
  have he : (∀ i j, 3 < i ∨ 3 < j → e3_seed.1 i j = 0) ∧
            (∀ i j, 3 < i ∨ 3 < j → e3_seed.2.1 i j = 0) ∧
            (∀ i j, 3 < i ∨ 3 < j → e3_seed.2.2 i j = 0) :=
    ⟨bounded_zero 3 3, bounded_zero 3 3, bounded_one 3 3⟩
  have hnb := bnd_nabla3 he.1 he.2.1 he.2.2
  have he23 : (∀ i j, 3 < i ∨ 3 < j → e23_seed.1 i j = 0) ∧
              (∀ i j, 3 < i ∨ 3 < j → e23_seed.2.1 i j = 0) ∧
              (∀ i j, 3 < i ∨ 3 < j → e23_seed.2.2 i j = 0) :=
    ⟨bounded_zero 3 3, bounded_one 3 3,
     bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega))⟩
  have hq2 : ∀ i j, 3 < i ∨ 3 < j → Poly2.mono 1 2 0 i j = 0 := bounded_mono 1 (by omega) (by omega)
  have hq2e1 : ∀ i j, 6 < i ∨ 6 < j → (mulPowQ3 2 e23_seed).1 i j = 0 := by
    rw [show (mulPowQ3 2 e23_seed).1 = Poly2.mul (Poly2.mono 1 2 0) e23_seed.1 from Poly2.mulPowQ_eq_mul 2 _]
    exact bounded_mul hq2 he23.1
  have hq2e2 : ∀ i j, 6 < i ∨ 6 < j → (mulPowQ3 2 e23_seed).2.1 i j = 0 := by
    rw [show (mulPowQ3 2 e23_seed).2.1 = Poly2.mul (Poly2.mono 1 2 0) e23_seed.2.1 from Poly2.mulPowQ_eq_mul 2 _]
    exact bounded_mul hq2 he23.2.1
  have hq2e3 : ∀ i j, 6 < i ∨ 6 < j → (mulPowQ3 2 e23_seed).2.2 i j = 0 := by
    rw [show (mulPowQ3 2 e23_seed).2.2 = Poly2.mul (Poly2.mono 1 2 0) e23_seed.2.2 from Poly2.mulPowQ_eq_mul 2 _]
    exact bounded_mul hq2 he23.2.2
  have hs : (∀ i j, 3 < i ∨ 3 < j → S3_gen.1 i j = 0) ∧
            (∀ i j, 3 < i ∨ 3 < j → S3_gen.2.1 i j = 0) ∧
            (∀ i j, 3 < i ∨ 3 < j → S3_gen.2.2 i j = 0) :=
    ⟨bounded_zero 3 3, bounded_one 3 3, bounded_mono 1 (by omega) (by omega)⟩
  have hh : (∀ i j, 6 < i ∨ 6 < j → H3_111.1 i j = 0) ∧
            (∀ i j, 6 < i ∨ 6 < j → H3_111.2.1 i j = 0) ∧
            (∀ i j, 6 < i ∨ 6 < j → H3_111.2.2 i j = 0) :=
    ⟨bounded_one 6 6,
     bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega)),
     bounded_mono 1 (by omega) (by omega)⟩
  have hqt1 : ∀ i j, 3 < i ∨ 3 < j → Poly2.add (Poly2.mono 1 1 1) (Poly2.mono 1 1 0) i j = 0 :=
    bounded_add (bounded_mono 1 (by omega) (by omega)) (bounded_mono 1 (by omega) (by omega))
  refine Prod.ext (eq_of_bounded (bounded_sub hnb.1 hq2e1) (bounded_add (bounded_mul hqt1 hs.1) hh.1) (by decide))
    (Prod.ext (eq_of_bounded (bounded_sub hnb.2.1 hq2e2) (bounded_add (bounded_mul hqt1 hs.2.1) hh.2.1) (by decide))
              (eq_of_bounded (bounded_sub hnb.2.2 hq2e3) (bounded_add (bounded_mul hqt1 hs.2.2) hh.2.2) (by decide)))

/-! ## Section 5: Staircase cell counts, rectangular Catalan functions for n = 3, and Question 3 -/

def staircaseSumAux (m n : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => staircaseSumAux m n r + (r * m) / n

/-- Total number of cells below the (m, n)-staircase path: sum_{r=0}^{n-1} floor(r * m / n). -/
def staircaseSum (m n : Nat) : Nat := staircaseSumAux m n n

/-- Bergeron's alpha(m, n): cells between (m-1, n)-staircase and (m, n)-staircase. -/
def alpha (m n : Nat) : Nat := staircaseSum m n - staircaseSum (m - 1) n

/-- Bergeron's beta(m, n) = alpha(m, n) - gcd(m, n) + 1. -/
def beta (m n : Nat) : Nat := alpha m n + 1 - Nat.gcd m n

/-- Bergeron's alpha'(m, n): cells between (m, n-1)-staircase and (m, n)-staircase. -/
def alphaPrime (m n : Nat) : Nat := staircaseSum m n - staircaseSum m (n - 1)

/-- Bergeron's beta'(m, n) = alpha'(m, n) - gcd(m, n) + 1. -/
def betaPrime (m n : Nat) : Nat := alphaPrime m n + 1 - Nat.gcd m n

theorem staircaseSum_2 (m : Nat) : staircaseSum m 2 = m / 2 := by
  simp [staircaseSum, staircaseSumAux]

theorem staircaseSum_3 (m : Nat) : staircaseSum m 3 = m / 3 + (2 * m) / 3 := by
  simp [staircaseSum, staircaseSumAux]

theorem gcd_3k (k : Nat) : Nat.gcd (3 * k) 3 = 3 := by
  have h : 3 * k % 3 = 0 := by omega
  rw [Nat.gcd_comm, Nat.gcd_rec, h, Nat.gcd_zero_left]

theorem gcd_3k_plus_1 (k : Nat) : Nat.gcd (3 * k + 1) 3 = 1 := by
  have h : (3 * k + 1) % 3 = 1 := by omega
  rw [Nat.gcd_comm, Nat.gcd_rec, h]
  decide

theorem gcd_3k_plus_2 (k : Nat) : Nat.gcd (3 * k + 2) 3 = 1 := by
  have h : (3 * k + 2) % 3 = 2 := by omega
  rw [Nat.gcd_comm, Nat.gcd_rec, h]
  decide

/-- Rectangular Catalan symmetric function e_{m, 3}(x; q, t). -/
def e_m3 (m : Nat) : Sym3 :=
  if m % 3 = 2 then nabla3Pow (m / 3) e23_seed else nabla3Pow (m / 3) e3_seed

/-- Renormalized complete homogeneous rectangular Catalan function (-qt)^{1-gcd(m,3)} h_{m, 3}(x; q, t).
    For m = 3k (k >= 1), (-qt)^{-2} nabla_3^k(h_3) = nabla_3^{k-1}(e_{2,3}) by nabla3_h3.
    For gcd(m, 3) = 1, d = 1 so (-qt)^0 h_{m, 3} = e_{m, 3}. -/
def h_m3_norm (m : Nat) : Sym3 :=
  if m % 3 = 0 then nabla3Pow (m / 3 - 1) e23_seed else e_m3 m

theorem e_m3_3k (k : Nat) : e_m3 (3 * k) = nabla3Pow k e3_seed := by
  have h1 : (3 * k) % 3 = 0 := by omega
  have h2 : (3 * k) / 3 = k := by omega
  simp [e_m3, h1, h2]

theorem e_m3_3k_plus_1 (k : Nat) : e_m3 (3 * k + 1) = nabla3Pow k e3_seed := by
  have h1 : (3 * k + 1) % 3 = 1 := by omega
  have h2 : (3 * k + 1) / 3 = k := by omega
  simp [e_m3, h1, h2]

theorem e_m3_3k_plus_2 (k : Nat) : e_m3 (3 * k + 2) = nabla3Pow k e23_seed := by
  have h1 : (3 * k + 2) % 3 = 2 := by omega
  have h2 : (3 * k + 2) / 3 = k := by omega
  simp [e_m3, h1, h2]

theorem h_m3_norm_3k_succ (k : Nat) : h_m3_norm (3 * (k + 1)) = nabla3Pow k e23_seed := by
  have h1 : (3 * (k + 1)) % 3 = 0 := by omega
  simp [h_m3_norm, h1]

theorem h_m3_norm_3k_plus_1 (k : Nat) : h_m3_norm (3 * k + 1) = nabla3Pow k e3_seed := by
  have h1 : (3 * k + 1) % 3 = 1 := by omega
  simp [h_m3_norm, h1, e_m3_3k_plus_1]

theorem h_m3_norm_3k_plus_2 (k : Nat) : h_m3_norm (3 * k + 2) = nabla3Pow k e23_seed := by
  have h1 : (3 * k + 2) % 3 = 2 := by omega
  simp [h_m3_norm, h1, e_m3_3k_plus_2]

/-! ### Closed forms on the nabla_3-invariant subspace span{S3_gen, H3_111} -/

theorem smul3_smul3 (c1 c2 : Poly2) (x : Sym3) :
    smul3 c1 (smul3 c2 x) = smul3 (Poly2.mul c1 c2) x := by
  rcases x with ⟨a, b, d⟩
  simp only [smul3, Poly2.mul_assoc]

theorem smul3_one (x : Sym3) : smul3 Poly2.one x = x := by
  rcases x with ⟨a, b, d⟩
  simp only [smul3, Poly2.mul_one_left]

theorem smul3_add_left (c1 c2 : Poly2) (x : Sym3) :
    smul3 (Poly2.add c1 c2) x = add3 (smul3 c1 x) (smul3 c2 x) := by
  rcases x with ⟨a, b, d⟩
  simp only [smul3, add3, Poly2.mul_add_left]

theorem add3_assoc (x y z : Sym3) : add3 (add3 x y) z = add3 x (add3 y z) := by
  rcases x with ⟨a1, b1, c1⟩; rcases y with ⟨a2, b2, c2⟩; rcases z with ⟨a3, b3, c3⟩
  simp only [add3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Poly2.ext; intro i j; simp only [Poly2.add]; omega
  · apply Poly2.ext; intro i j; simp only [Poly2.add]; omega
  · apply Poly2.ext; intro i j; simp only [Poly2.add]; omega

theorem nabla3Pow_H3_111 (k : Nat) :
    nabla3Pow k H3_111 = smul3 (Poly2.mono 1 0 (3 * k)) H3_111 := by
  induction k with
  | zero =>
    simp only [nabla3Pow, Nat.mul_zero]
    exact (smul3_one H3_111).symm
  | succ m ih =>
    simp only [nabla3Pow, ih, nabla3_smul, nabla3_H3_111, smul3_smul3, Poly2.mul_mono_mono]
    have h1 : 3 * m + 3 = 3 * (m + 1) := by omega
    simp [h1]

/-- Exact closed form for nabla_3^k(S3) for all k >= 0:
    nabla_3^k(S3) = q^k t^k * S3 + t^k h_{k-1}(q, t^2) * H_{111}. -/
theorem nabla3Pow_S3 (k : Nat) :
    nabla3Pow k S3_gen =
    add3 (smul3 (Poly2.mono 1 k k) S3_gen)
         (smul3 (Poly2.mul (Poly2.mono 1 0 k) (Poly2.hQT2Pred k)) H3_111) := by
  induction k with
  | zero =>
    simp only [nabla3Pow, Poly2.hQT2Pred, Poly2.mul_zero_right]
    have h1 : smul3 (Poly2.mono 1 0 0) S3_gen = S3_gen := smul3_one S3_gen
    rw [h1]
    rcases S3_gen with ⟨a, b, d⟩
    simp only [add3, smul3, Poly2.mul_zero_left]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Poly2.ext; intro i j; simp [Poly2.add, Poly2.zero]
    · apply Poly2.ext; intro i j; simp [Poly2.add, Poly2.zero]
    · apply Poly2.ext; intro i j; simp [Poly2.add, Poly2.zero]
  | succ m ih =>
    simp only [nabla3Pow, ih, nabla3_add, nabla3_smul, nabla3_S3, nabla3_H3_111]
    have hdist : smul3 (Poly2.mono 1 m m)
                   (add3 (smul3 (Poly2.mono 1 1 1) S3_gen) (smul3 (Poly2.mono 1 0 1) H3_111)) =
                 add3 (smul3 (Poly2.mono 1 (m + 1) (m + 1)) S3_gen)
                      (smul3 (Poly2.mono 1 m (m + 1)) H3_111) := by
      rcases S3_gen with ⟨a1, b1, c1⟩; rcases H3_111 with ⟨a2, b2, c2⟩
      simp only [smul3, add3, Poly2.mul_add_right, ← Poly2.mul_assoc, Poly2.mul_mono_mono]
      simp
    rw [hdist, add3_assoc]
    congr 1
    rw [smul3_smul3, ← smul3_add_left]
    congr 1
    -- Show: mono 1 m (m+1) + (mono 1 0 m * hQT2Pred m) * mono 1 0 3 = mono 1 0 (m+1) * hQT2 m
    have hcoef :
        Poly2.add (Poly2.mono 1 m (m + 1))
          (Poly2.mul (Poly2.mul (Poly2.mono 1 0 m) (Poly2.hQT2Pred m)) (Poly2.mono 1 0 3)) =
        Poly2.mul (Poly2.mono 1 0 (m + 1)) (Poly2.hQT2 m) := by
      rw [Poly2.hQT2Pred_succ_eq m, Poly2.mul_add_right, Poly2.mul_mono_mono]
      simp only [Int.one_mul, Nat.zero_add]
      congr 1
      -- Show: (mono 1 0 m * hQT2Pred m) * mono 1 0 3 = mono 1 0 (m+1) * (mono 1 0 2 * hQT2Pred m)
      rw [Poly2.mul_comm (Poly2.mul (Poly2.mono 1 0 m) (Poly2.hQT2Pred m)) (Poly2.mono 1 0 3),
          ← Poly2.mul_assoc, ← Poly2.mul_assoc, Poly2.mul_mono_mono, Poly2.mul_mono_mono]
      have h3m : 3 + m = m + 1 + 2 := by omega
      simp [h3m]
    exact hcoef

theorem S3_schurPos : SchurPos3 S3_gen :=
  ⟨Poly2.isNonNeg_zero, Poly2.isNonNeg_mono (by omega) 0 0, Poly2.isNonNeg_mono (by omega) 0 1⟩

theorem H3_111_schurPos : SchurPos3 H3_111 :=
  ⟨Poly2.isNonNeg_mono (by omega) 0 0,
   Poly2.isNonNeg_add (Poly2.isNonNeg_mono (by omega) 0 1) (Poly2.isNonNeg_mono (by omega) 0 2),
   Poly2.isNonNeg_mono (by omega) 0 3⟩

theorem nabla3Pow_S3_schurPos (k : Nat) : SchurPos3 (nabla3Pow k S3_gen) := by
  rw [nabla3Pow_S3]
  exact schurPos3_add
    (schurPos3_smul (Poly2.isNonNeg_mono (by omega) k k) S3_schurPos)
    (schurPos3_smul (Poly2.isNonNeg_mul (Poly2.isNonNeg_mono (by omega) 0 k) (Poly2.hQT2Pred_nonneg k)) H3_111_schurPos)

theorem nabla3Pow_H3_111_schurPos (k : Nat) : SchurPos3 (nabla3Pow k H3_111) := by
  rw [nabla3Pow_H3_111]
  exact schurPos3_smul (Poly2.isNonNeg_mono (by omega) 0 (3 * k)) H3_111_schurPos

/-- Exact difference identity for m = 3k + 2: e_{3k+2, 3} - q * e_{3k+1, 3} = nabla_3^k(S3). -/
theorem diff_3k_plus_2 (k : Nat) :
    sub3 (e_m3 (3 * k + 2)) (mulPowQ3 1 (e_m3 (3 * k + 1))) = nabla3Pow k S3_gen := by
  rw [e_m3_3k_plus_2, e_m3_3k_plus_1, ← nabla3Pow_mulPowQ3, ← nabla3Pow_sub, e23_sub_q_e3]

theorem nabla3Pow_succ_shift (k : Nat) (x : Sym3) :
    nabla3Pow (k + 1) x = nabla3Pow k (nabla3 x) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change nabla3 (nabla3Pow (m + 1) x) = nabla3 (nabla3Pow m (nabla3 x))
    rw [ih]

/-- Exact difference identity for m = 3(k + 1):
    e_{3(k+1), 3} - q^2 * e_{3k+2, 3} = q(t+1) * nabla_3^k(S3) + nabla_3^k(H_{111}). -/
theorem diff_3k_succ (k : Nat) :
    sub3 (e_m3 (3 * (k + 1))) (mulPowQ3 2 (e_m3 (3 * k + 2))) =
    add3 (smul3 (Poly2.add (Poly2.mono 1 1 1) (Poly2.mono 1 1 0)) (nabla3Pow k S3_gen))
         (nabla3Pow k H3_111) := by
  rw [e_m3_3k, e_m3_3k_plus_2, nabla3Pow_succ_shift, ← nabla3Pow_mulPowQ3, ← nabla3Pow_sub,
      nabla3_e3_sub_q2_e23, nabla3Pow_add, nabla3Pow_smul]

theorem mulPowQ3_zero (x : Sym3) : mulPowQ3 0 x = x := by
  rcases x with ⟨a, b, c⟩
  simp only [mulPowQ3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Poly2.ext; intro i j; simp [Poly2.mulPowQ]
  · apply Poly2.ext; intro i j; simp [Poly2.mulPowQ]
  · apply Poly2.ext; intro i j; simp [Poly2.mulPowQ]

theorem sub3_self (x : Sym3) : sub3 x x = zero3 := by
  rcases x with ⟨a, b, c⟩
  simp only [sub3, zero3]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply Poly2.ext; intro i j; simp [Poly2.sub, Poly2.zero]
  · apply Poly2.ext; intro i j; simp [Poly2.sub, Poly2.zero]
  · apply Poly2.ext; intro i j; simp [Poly2.sub, Poly2.zero]

/-- MAIN THEOREM 1 (Bergeron arXiv:1603.04476, Eq. (3.1) S_Inclusion for n = 3):
    For all m >= 2, q^{alpha(m,3)} e_{m-1, 3}(x; q, t) <=_s e_{m, 3}(x; q, t). -/
theorem question3_eq31_n3 (m : Nat) (hm : m ≥ 2) :
    SchurLeq3 (mulPowQ3 (alpha m 3) (e_m3 (m - 1))) (e_m3 m) := by
  rw [schurLeq3_iff_sub_pos]
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * (k + 1) := ⟨m / 3 - 1, by omega⟩
    have ha : alpha (3 * (k + 1)) 3 = 2 := by
      simp only [alpha, staircaseSum_3]; omega
    have hm1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    rw [ha, hm1, diff_3k_succ]
    exact schurPos3_add
      (schurPos3_smul (Poly2.isNonNeg_add (Poly2.isNonNeg_mono (by omega) 1 1) (Poly2.isNonNeg_mono (by omega) 1 0))
        (nabla3Pow_S3_schurPos k))
      (nabla3Pow_H3_111_schurPos k)
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
    have ha : alpha (3 * k + 1) 3 = 0 := by
      simp only [alpha, staircaseSum_3]; omega
    have hm1 : 3 * k + 1 - 1 = 3 * k := by omega
    rw [ha, hm1, mulPowQ3_zero, e_m3_3k_plus_1, e_m3_3k, sub3_self]
    exact schurPos3_zero
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
    have ha : alpha (3 * k + 2) 3 = 1 := by
      simp only [alpha, staircaseSum_3]; omega
    have hm1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
    rw [ha, hm1, diff_3k_plus_2]
    exact nabla3Pow_S3_schurPos k

/-- MAIN THEOREM 2 (Bergeron arXiv:1603.04476, Question 3 / Eq. (3.4) InclusionEH for n = 3):
    For all m >= 2, q^{beta(m,3)} e_{m-1, 3}(x; q, t) <=_s (-qt)^{1-gcd(m,3)} h_{m, 3}(x; q, t). -/
theorem question3_eq34_n3 (m : Nat) (hm : m ≥ 2) :
    SchurLeq3 (mulPowQ3 (beta m 3) (e_m3 (m - 1))) (h_m3_norm m) := by
  rw [schurLeq3_iff_sub_pos]
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * (k + 1) := ⟨m / 3 - 1, by omega⟩
    have hb : beta (3 * (k + 1)) 3 = 0 := by
      simp only [beta, alpha, staircaseSum_3, gcd_3k]; omega
    have hm1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    rw [hb, hm1, mulPowQ3_zero, h_m3_norm_3k_succ, e_m3_3k_plus_2, sub3_self]
    exact schurPos3_zero
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
    have hb : beta (3 * k + 1) 3 = 0 := by
      simp only [beta, alpha, staircaseSum_3, gcd_3k_plus_1]; omega
    have hm1 : 3 * k + 1 - 1 = 3 * k := by omega
    rw [hb, hm1, mulPowQ3_zero, h_m3_norm_3k_plus_1, e_m3_3k, sub3_self]
    exact schurPos3_zero
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
    have hb : beta (3 * k + 2) 3 = 1 := by
      simp only [beta, alpha, staircaseSum_3, gcd_3k_plus_2]; omega
    have hm1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
    rw [hb, hm1, h_m3_norm_3k_plus_2, ← e_m3_3k_plus_2, diff_3k_plus_2]
    exact nabla3Pow_S3_schurPos k

/-! ## Section 6: Question 9 (Inequalities 4.10 & 4.11, e-positivity at t = 1 + r) for n = 3 -/

/-- toEBasis3(S3_gen) = (0, 1, t - 1) is e-positive at t = 1 + r: (0, 1, r). -/
theorem S3_ePos_t1r : EPos3_t1r S3_gen := by
  unfold EPos3_t1r
  refine ⟨?_, ?_, ?_⟩
  · -- component 1: zero
    exact Poly2.isNonNegT1PlusR_zero
  · -- component 2: 1 - (0 + 0) = 1
    have hD : Poly2.DegTLe 0 (toEBasis3 S3_gen).2.1 := by
      intro i d hd; simp only [toEBasis3, S3_gen, Poly2.sub, Poly2.add, Poly2.one, Poly2.zero]
      split <;> omega
    refine ⟨0, hD, ?_⟩
    intro i j
    simp only [Poly2.substT1PlusR, sumFin, toEBasis3, S3_gen, Poly2.sub, Poly2.add, Poly2.one, Poly2.zero]
    split <;> cases j <;> simp [choose]
  · -- component 3: (t - 1) + 0 -> at t = 1 + r this is r = mono 1 0 1
    have hD : Poly2.DegTLe 1 (toEBasis3 S3_gen).2.2 := by
      intro i d hd; simp only [toEBasis3, S3_gen, Poly2.add, Poly2.sub, pT, Poly2.mono, Poly2.one, Poly2.zero]
      split <;> split <;> omega
    refine ⟨1, hD, ?_⟩
    have heq : Poly2.substT1PlusR 1 (toEBasis3 S3_gen).2.2 = Poly2.mono 1 0 1 := by
      apply Poly2.ext; intro i j
      simp only [Poly2.substT1PlusR, sumFin, toEBasis3, S3_gen, Poly2.add, Poly2.sub, pT, Poly2.mono, Poly2.one, Poly2.zero]
      cases j with
      | zero => simp [choose]; split <;> omega
      | succ j' =>
        cases j' with
        | zero => simp [choose]
        | succ j'' => simp [choose]
    rw [heq]
    exact Poly2.isNonNeg_mono (by omega) 0 1

/-- toEBasis3(H3_111) = (1, t^2 + t - 2, t^3 - t^2 - t + 1) is e-positive at t = 1 + r:
    (1, 3r + r^2, 2r^2 + r^3). -/
theorem H3_111_ePos_t1r : EPos3_t1r H3_111 := by
  unfold EPos3_t1r
  refine ⟨?_, ?_, ?_⟩
  · -- component 1: 1
    exact Poly2.isNonNegT1PlusR_of_isNonNeg (Poly2.degTLe_mono 1 0 0) (Poly2.isNonNeg_mono (by omega) 0 0)
  · -- component 2: t + t^2 - 2 -> 3r + r^2
    have hD : Poly2.DegTLe 2 (toEBasis3 H3_111).2.1 := by
      intro i d hd; simp only [toEBasis3, H3_111, Poly2.sub, Poly2.add, Poly2.mono, Poly2.one]
      split <;> split <;> split <;> omega
    refine ⟨2, hD, ?_⟩
    have heq : Poly2.substT1PlusR 2 (toEBasis3 H3_111).2.1 =
               Poly2.add (Poly2.mono 3 0 1) (Poly2.mono 1 0 2) := by
      apply Poly2.ext; intro i j
      simp only [Poly2.substT1PlusR, sumFin, toEBasis3, H3_111, Poly2.add, Poly2.sub, Poly2.mono, Poly2.one]
      cases j with
      | zero => simp [choose]; split <;> omega
      | succ j1 =>
        cases j1 with
        | zero => simp [choose]; split <;> omega
        | succ j2 =>
          cases j2 with
          | zero => simp [choose]
          | succ j3 => simp [choose]
    rw [heq]
    exact Poly2.isNonNeg_add (Poly2.isNonNeg_mono (by omega) 0 1) (Poly2.isNonNeg_mono (by omega) 0 2)
  · -- component 3: t^3 - t^2 - t + 1 -> 2r^2 + r^3
    have hD : Poly2.DegTLe 3 (toEBasis3 H3_111).2.2 := by
      intro i d hd; simp only [toEBasis3, H3_111, Poly2.sub, Poly2.add, Poly2.mono, Poly2.one]
      split <;> split <;> split <;> split <;> omega
    refine ⟨3, hD, ?_⟩
    have heq : Poly2.substT1PlusR 3 (toEBasis3 H3_111).2.2 =
               Poly2.add (Poly2.mono 2 0 2) (Poly2.mono 1 0 3) := by
      apply Poly2.ext; intro i j
      simp only [Poly2.substT1PlusR, sumFin, toEBasis3, H3_111, Poly2.add, Poly2.sub, Poly2.mono, Poly2.one]
      cases j with
      | zero => simp [choose]; split <;> omega
      | succ j1 =>
        cases j1 with
        | zero => simp [choose]; split <;> omega
        | succ j2 =>
          cases j2 with
          | zero => simp [choose]; split <;> omega
          | succ j3 =>
            cases j3 with
            | zero => simp [choose]
            | succ j4 => simp [choose]
    rw [heq]
    exact Poly2.isNonNeg_add (Poly2.isNonNeg_mono (by omega) 0 2) (Poly2.isNonNeg_mono (by omega) 0 3)

theorem nabla3Pow_S3_ePos_t1r (k : Nat) : EPos3_t1r (nabla3Pow k S3_gen) := by
  rw [nabla3Pow_S3]
  refine ePos3_t1r_add ?_ ?_
  · exact ePos3_t1r_smul
      (Poly2.isNonNegT1PlusR_of_isNonNeg (Poly2.degTLe_mono 1 k k) (Poly2.isNonNeg_mono (by omega) k k))
      S3_ePos_t1r
  · exact ePos3_t1r_smul
      (Poly2.isNonNegT1PlusR_of_isNonNeg
        (Poly2.degTLe_mul (Poly2.degTLe_mono 1 0 k) (Poly2.degTLe_hQT2Pred k))
        (Poly2.isNonNeg_mul (Poly2.isNonNeg_mono (by omega) 0 k) (Poly2.hQT2Pred_nonneg k)))
      H3_111_ePos_t1r

theorem nabla3Pow_H3_111_ePos_t1r (k : Nat) : EPos3_t1r (nabla3Pow k H3_111) := by
  rw [nabla3Pow_H3_111]
  exact ePos3_t1r_smul
    (Poly2.isNonNegT1PlusR_of_isNonNeg (Poly2.degTLe_mono 1 0 (3 * k)) (Poly2.isNonNeg_mono (by omega) 0 (3 * k)))
    H3_111_ePos_t1r

/-- MAIN THEOREM 3 (Bergeron arXiv:1603.04476, Question 9 / Eq. (4.10) for n = 3):
    For all m >= 2, q^{alpha(m,3)} e_{m-1, 3}(x; q, 1+r) <=_e e_{m, 3}(x; q, 1+r). -/
theorem question9_eq410_n3 (m : Nat) (hm : m ≥ 2) :
    ELeq3_t1r (mulPowQ3 (alpha m 3) (e_m3 (m - 1))) (e_m3 m) := by
  unfold ELeq3_t1r
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * (k + 1) := ⟨m / 3 - 1, by omega⟩
    have ha : alpha (3 * (k + 1)) 3 = 2 := by
      simp only [alpha, staircaseSum_3]; omega
    have hm1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    rw [ha, hm1, diff_3k_succ]
    refine ePos3_t1r_add ?_ (nabla3Pow_H3_111_ePos_t1r k)
    exact ePos3_t1r_smul
      (Poly2.isNonNegT1PlusR_of_isNonNeg
        (Poly2.degTLe_add (Poly2.degTLe_mono 1 1 1) (Poly2.degTLe_of_le (by omega) (Poly2.degTLe_mono 1 1 0)))
        (Poly2.isNonNeg_add (Poly2.isNonNeg_mono (by omega) 1 1) (Poly2.isNonNeg_mono (by omega) 1 0)))
      (nabla3Pow_S3_ePos_t1r k)
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
    have ha : alpha (3 * k + 1) 3 = 0 := by
      simp only [alpha, staircaseSum_3]; omega
    have hm1 : 3 * k + 1 - 1 = 3 * k := by omega
    rw [ha, hm1, mulPowQ3_zero, e_m3_3k_plus_1, e_m3_3k, sub3_self]
    exact ePos3_t1r_zero
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
    have ha : alpha (3 * k + 2) 3 = 1 := by
      simp only [alpha, staircaseSum_3]; omega
    have hm1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
    rw [ha, hm1, diff_3k_plus_2]
    exact nabla3Pow_S3_ePos_t1r k

/-- MAIN THEOREM 4 (Bergeron arXiv:1603.04476, Question 9 / Eq. (4.11) for n = 3):
    For all m >= 2, q^{beta(m,3)} e_{m-1, 3}(x; q, 1+r) <=_e (-q(1+r))^{1-gcd(m,3)} h_{m, 3}(x; q, 1+r). -/
theorem question9_eq411_n3 (m : Nat) (hm : m ≥ 2) :
    ELeq3_t1r (mulPowQ3 (beta m 3) (e_m3 (m - 1))) (h_m3_norm m) := by
  unfold ELeq3_t1r
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * (k + 1) := ⟨m / 3 - 1, by omega⟩
    have hb : beta (3 * (k + 1)) 3 = 0 := by
      simp only [beta, alpha, staircaseSum_3, gcd_3k]; omega
    have hm1 : 3 * (k + 1) - 1 = 3 * k + 2 := by omega
    rw [hb, hm1, mulPowQ3_zero, h_m3_norm_3k_succ, e_m3_3k_plus_2, sub3_self]
    exact ePos3_t1r_zero
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
    have hb : beta (3 * k + 1) 3 = 0 := by
      simp only [beta, alpha, staircaseSum_3, gcd_3k_plus_1]; omega
    have hm1 : 3 * k + 1 - 1 = 3 * k := by omega
    rw [hb, hm1, mulPowQ3_zero, h_m3_norm_3k_plus_1, e_m3_3k, sub3_self]
    exact ePos3_t1r_zero
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
    have hb : beta (3 * k + 2) 3 = 1 := by
      simp only [beta, alpha, staircaseSum_3, gcd_3k_plus_2]; omega
    have hm1 : 3 * k + 2 - 1 = 3 * k + 1 := by omega
    rw [hb, hm1, h_m3_norm_3k_plus_2, ← e_m3_3k_plus_2, diff_3k_plus_2]
    exact nabla3Pow_S3_ePos_t1r k

/-! ## Section 7: Question 4 (Inequalities 3.2 & 3.5, Inclusionco & InclusionEHco) for n = 3 -/

/-- Helper: e_{3k+2, 3} = q * e_{3k, 3} + nabla_3^k(S3). -/
theorem e3k2_decomp (k : Nat) :
    nabla3Pow k e23_seed = add3 (mulPowQ3 1 (nabla3Pow k e3_seed)) (nabla3Pow k S3_gen) := by
  have h := diff_3k_plus_2 k
  rw [e_m3_3k_plus_2, e_m3_3k_plus_1] at h
  have hrearr : ∀ x y : Sym3, add3 y (sub3 x y) = x := by
    intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    simp only [add3, sub3]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Poly2.ext; intro i j; simp only [Poly2.add, Poly2.sub]; omega
    · apply Poly2.ext; intro i j; simp only [Poly2.add, Poly2.sub]; omega
    · apply Poly2.ext; intro i j; simp only [Poly2.add, Poly2.sub]; omega
  rw [← h, hrearr]

/-- Helper: e_{3(k+1), 3} = q^2 * e_{3k+2, 3} + q(t+1) * nabla_3^k(S3) + nabla_3^k(H_{111}). -/
theorem e3k_succ_decomp (k : Nat) :
    nabla3Pow (k + 1) e3_seed =
    add3 (mulPowQ3 2 (nabla3Pow k e23_seed))
      (add3 (smul3 (Poly2.add (Poly2.mono 1 1 1) (Poly2.mono 1 1 0)) (nabla3Pow k S3_gen))
            (nabla3Pow k H3_111)) := by
  have h := diff_3k_succ k
  rw [e_m3_3k, e_m3_3k_plus_2] at h
  have hrearr : ∀ x y : Sym3, add3 y (sub3 x y) = x := by
    intro ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
    simp only [add3, sub3]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Poly2.ext; intro i j; simp only [Poly2.add, Poly2.sub]; omega
    · apply Poly2.ext; intro i j; simp only [Poly2.add, Poly2.sub]; omega
    · apply Poly2.ext; intro i j; simp only [Poly2.add, Poly2.sub]; omega
  rw [← h, hrearr]

/-- Pure t-power lower bound on nabla_3^k(S3):
    at (0, 3k) in [s_{21}] and at (0, 3k+1) in [s_{111}], coefficient >= 1. -/
theorem nabla3Pow_S3_pureT (k : Nat) :
    1 ≤ (nabla3Pow k S3_gen).2.1 0 (3 * k) ∧
    1 ≤ (nabla3Pow k S3_gen).2.2 0 (3 * k + 1) := by
  cases k with
  | zero =>
    simp [nabla3Pow, S3_gen, Poly2.one, pT, Poly2.mono]
  | succ m =>
    rw [nabla3Pow_S3]
    have hnn1 := schurPos3_smul (Poly2.isNonNeg_mono (c := 1) (by omega) (m + 1) (m + 1)) S3_schurPos
    have h1 : 0 ≤ (Poly2.mono 1 (m + 1) (m + 1)).mul S3_gen.2.1 0 (3 * (m + 1)) := hnn1.2.1 0 _
    have h2 : 0 ≤ (Poly2.mono 1 (m + 1) (m + 1)).mul S3_gen.2.2 0 (3 * (m + 1) + 1) := hnn1.2.2 0 _
    have hcoeff : Poly2.mul (Poly2.mono 1 0 (m + 1)) (Poly2.hQT2 m) 0 (3 * m + 1) = 1 := by
      rw [Poly2.mul_mono_left]
      simp only [Poly2.hQT2]
      have hge : 0 ≤ 0 ∧ m + 1 ≤ 3 * m + 1 := by omega
      have hsub : 3 * m + 1 - (m + 1) = 2 * m := by omega
      have hev : (2 * m) % 2 = 0 ∧ 0 + (2 * m) / 2 = m := by omega
      simp [hge, hsub, hev]
    have hnn_c : Poly2.IsNonNeg (Poly2.mul (Poly2.mono 1 0 (m + 1)) (Poly2.hQT2 m)) :=
      Poly2.isNonNeg_mul (Poly2.isNonNeg_mono (c := 1) (by omega) 0 (m + 1)) (Poly2.hQT2_nonneg m)
    have hterm1 : 1 ≤ Poly2.mul (Poly2.mul (Poly2.mono 1 0 (m + 1)) (Poly2.hQT2 m)) H3_111.2.1 0 (3 * (m + 1)) := by
      rw [Poly2.mul_comm, show H3_111.2.1 = Poly2.add (Poly2.mono 1 0 1) (Poly2.mono 1 0 2) from rfl,
          Poly2.mul_add_left]
      simp only [Poly2.add]
      have hp1 : 0 ≤ Poly2.mul (Poly2.mono 1 0 1) (Poly2.mul (Poly2.mono 1 0 (m + 1)) (Poly2.hQT2 m)) 0 (3 * (m + 1)) :=
        Poly2.isNonNeg_mul (Poly2.isNonNeg_mono (c := 1) (by omega) 0 1) hnn_c 0 _
      have hp2 : Poly2.mul (Poly2.mono 1 0 2) (Poly2.mul (Poly2.mono 1 0 (m + 1)) (Poly2.hQT2 m)) 0 (3 * (m + 1)) = 1 := by
        rw [Poly2.mul_mono_left]
        have hle : 0 ≤ 0 ∧ 2 ≤ 3 * (m + 1) := by omega
        have hsub : 3 * (m + 1) - 2 = 3 * m + 1 := by omega
        simp [hle, hsub, hcoeff]
      omega
    have hterm2 : 1 ≤ Poly2.mul (Poly2.mul (Poly2.mono 1 0 (m + 1)) (Poly2.hQT2 m)) H3_111.2.2 0 (3 * (m + 1) + 1) := by
      rw [Poly2.mul_comm, show H3_111.2.2 = Poly2.mono 1 0 3 from rfl, Poly2.mul_mono_left]
      have hle : 0 ≤ 0 ∧ 3 ≤ 3 * (m + 1) + 1 := by omega
      have hsub : 3 * (m + 1) + 1 - 3 = 3 * m + 1 := by omega
      simp [hle, hsub, hcoeff]
    simp only [add3, smul3, Poly2.hQT2Pred, Poly2.add]
    exact ⟨by omega, by omega⟩

/-- Top-homogeneous dominance theorem for n = 3:
    For all k >= 0,
    (1) nabla_3^k(e_3) is Schur-positive, [s_{21}] >= h_{3k-1}(q, t), [s_{111}] >= h_{3k}(q, t);
    (2) nabla_3^k(e_{2,3}) is Schur-positive, [s_{21}] >= h_{3k}(q, t), [s_{111}] >= h_{3k+1}(q, t). -/
theorem n3_top_dominance (k : Nat) :
    (SchurPos3 (nabla3Pow k e3_seed) ∧
     Poly2.Leq (hQTPred (3 * k)) (nabla3Pow k e3_seed).2.1 ∧
     Poly2.Leq (hQT (3 * k)) (nabla3Pow k e3_seed).2.2) ∧
    (SchurPos3 (nabla3Pow k e23_seed) ∧
     Poly2.Leq (hQTPred (3 * k + 1)) (nabla3Pow k e23_seed).2.1 ∧
     Poly2.Leq (hQT (3 * k + 1)) (nabla3Pow k e23_seed).2.2) := by
  -- Helper: from part (1) for k, deduce part (2) for k
  have h1to2 : ∀ m,
      (SchurPos3 (nabla3Pow m e3_seed) ∧
       Poly2.Leq (hQTPred (3 * m)) (nabla3Pow m e3_seed).2.1 ∧
       Poly2.Leq (hQT (3 * m)) (nabla3Pow m e3_seed).2.2) →
      (SchurPos3 (nabla3Pow m e23_seed) ∧
       Poly2.Leq (hQTPred (3 * m + 1)) (nabla3Pow m e23_seed).2.1 ∧
       Poly2.Leq (hQT (3 * m + 1)) (nabla3Pow m e23_seed).2.2) := by
    intro m ⟨hpos, h21, h111⟩
    rw [e3k2_decomp m]
    have hSpos := nabla3Pow_S3_schurPos m
    have hSpure := nabla3Pow_S3_pureT m
    have hqpos : SchurPos3 (mulPowQ3 1 (nabla3Pow m e3_seed)) :=
      ⟨Poly2.isNonNeg_mulPowQ 1 hpos.1, Poly2.isNonNeg_mulPowQ 1 hpos.2.1, Poly2.isNonNeg_mulPowQ 1 hpos.2.2⟩
    refine ⟨schurPos3_add hqpos hSpos, ?_, ?_⟩
    · -- [s_{21}] >= hQT (3*m)
      intro i j
      simp only [hQTPred, add3, mulPowQ3, Poly2.add, Poly2.mulPowQ, hQT]
      have hs := hSpos.2.1 i j
      by_cases hij : i + j = 3 * m
      · simp only [hij, ite_true]
        cases i with
        | zero =>
          have hj : j = 3 * m := by omega
          subst hj
          have := hSpure.1
          simp only [Nat.not_le.mpr (by omega : 0 < 1), ite_false]
          omega
        | succ i' =>
          have hge : 1 ≤ i' + 1 := by omega
          have hmpos : 0 < 3 * m := by omega
          have h3m : 3 * m = (3 * m - 1) + 1 := by omega
          have hle := h21 i' j
          rw [h3m] at hle
          simp only [hQTPred, hQT] at hle
          have hij' : i' + j = 3 * m - 1 := by omega
          simp only [hij', ite_true] at hle
          have hsub : i' + 1 - 1 = i' := by omega
          simp only [hge, ite_true, hsub]
          omega
      · simp only [hij, ite_false]
        have := hqpos.2.1 i j
        simp only [mulPowQ3, Poly2.mulPowQ] at this
        omega
    · -- [s_{111}] >= hQT (3*m + 1)
      intro i j
      simp only [add3, mulPowQ3, Poly2.add, Poly2.mulPowQ, hQT]
      have hs := hSpos.2.2 i j
      by_cases hij : i + j = 3 * m + 1
      · simp only [hij, ite_true]
        cases i with
        | zero =>
          have hj : j = 3 * m + 1 := by omega
          subst hj
          have := hSpure.2
          simp only [Nat.not_le.mpr (by omega : 0 < 1), ite_false]
          omega
        | succ i' =>
          have hge : 1 ≤ i' + 1 := by omega
          have hle := h111 i' j
          simp only [hQT] at hle
          have hij' : i' + j = 3 * m := by omega
          simp only [hij', ite_true] at hle
          have hsub : i' + 1 - 1 = i' := by omega
          simp only [hge, ite_true, hsub]
          omega
      · simp only [hij, ite_false]
        have := hqpos.2.2 i j
        simp only [mulPowQ3, Poly2.mulPowQ] at this
        omega
  induction k with
  | zero =>
    have h0 : SchurPos3 (nabla3Pow 0 e3_seed) ∧
              Poly2.Leq (hQTPred 0) (nabla3Pow 0 e3_seed).2.1 ∧
              Poly2.Leq (hQT 0) (nabla3Pow 0 e3_seed).2.2 := by
      refine ⟨⟨Poly2.isNonNeg_zero, Poly2.isNonNeg_zero, Poly2.isNonNeg_mono (by omega) 0 0⟩, ?_, ?_⟩
      · intro i j; simp [nabla3Pow, e3_seed, hQTPred, Poly2.zero]
      · intro i j; simp only [nabla3Pow, e3_seed, hQT, Poly2.one]; split <;> split <;> omega
    exact ⟨h0, h1to2 0 h0⟩
  | succ m ih =>
    rcases ih with ⟨_, hpos2, h21_2, h111_2⟩
    have hstep1 : SchurPos3 (nabla3Pow (m + 1) e3_seed) ∧
                  Poly2.Leq (hQTPred (3 * (m + 1))) (nabla3Pow (m + 1) e3_seed).2.1 ∧
                  Poly2.Leq (hQT (3 * (m + 1))) (nabla3Pow (m + 1) e3_seed).2.2 := by
      rw [e3k_succ_decomp m]
      have hq2pos : SchurPos3 (mulPowQ3 2 (nabla3Pow m e23_seed)) :=
        ⟨Poly2.isNonNeg_mulPowQ 2 hpos2.1, Poly2.isNonNeg_mulPowQ 2 hpos2.2.1, Poly2.isNonNeg_mulPowQ 2 hpos2.2.2⟩
      have hSpos := nabla3Pow_S3_schurPos m
      have hHpos := nabla3Pow_H3_111_schurPos m
      have hqt1pos : Poly2.IsNonNeg (Poly2.add (Poly2.mono 1 1 1) (Poly2.mono 1 1 0)) :=
        Poly2.isNonNeg_add (Poly2.isNonNeg_mono (by omega) 1 1) (Poly2.isNonNeg_mono (by omega) 1 0)
      have hqt1Spos : SchurPos3 (smul3 (Poly2.add (Poly2.mono 1 1 1) (Poly2.mono 1 1 0)) (nabla3Pow m S3_gen)) :=
        schurPos3_smul hqt1pos hSpos
      have hSpure := nabla3Pow_S3_pureT m
      -- Bound from nabla3Pow m H3_111 at (0, 3m+2) in [s_21] and (0, 3m+3) in [s_111]
      have hHpure1 : 1 ≤ (nabla3Pow m H3_111).2.1 0 (3 * m + 2) := by
        rw [nabla3Pow_H3_111]
        simp only [smul3]
        rw [Poly2.mul_mono_left]
        have hle : 0 ≤ 0 ∧ 3 * m ≤ 3 * m + 2 := by omega
        have hsub : 3 * m + 2 - 3 * m = 2 := by omega
        simp [hle, hsub, H3_111, Poly2.add, Poly2.mono]
      have hHpure2 : 1 ≤ (nabla3Pow m H3_111).2.2 0 (3 * m + 3) := by
        rw [nabla3Pow_H3_111]
        simp only [smul3]
        rw [Poly2.mul_mono_left]
        have hle : 0 ≤ 0 ∧ 3 * m ≤ 3 * m + 3 := by omega
        have hsub : 3 * m + 3 - 3 * m = 3 := by omega
        simp [hle, hsub, H3_111, Poly2.mono]
      -- Bound from q(t+1) * nabla3Pow m S3_gen at (1, 3m+1) in [s_21] and (1, 3m+2) in [s_111]
      have hSqt1 : 1 ≤ (smul3 (Poly2.add (Poly2.mono 1 1 1) (Poly2.mono 1 1 0)) (nabla3Pow m S3_gen)).2.1 1 (3 * m + 1) := by
        simp only [smul3]
        rw [Poly2.mul_add_left]
        simp only [Poly2.add]
        have hp1 : 1 ≤ Poly2.mul (Poly2.mono 1 1 1) (nabla3Pow m S3_gen).2.1 1 (3 * m + 1) := by
          rw [Poly2.mul_mono_left]
          have hle : 1 ≤ 1 ∧ 1 ≤ 3 * m + 1 := by omega
          have hsub : 3 * m + 1 - 1 = 3 * m := by omega
          simp only [hle, Nat.sub_self, hsub, Int.one_mul]
          exact hSpure.1
        have hp2 : 0 ≤ Poly2.mul (Poly2.mono 1 1 0) (nabla3Pow m S3_gen).2.1 1 (3 * m + 1) :=
          Poly2.isNonNeg_mul (Poly2.isNonNeg_mono (c := 1) (by omega) 1 0) hSpos.2.1 1 _
        omega
      have hSqt2 : 1 ≤ (smul3 (Poly2.add (Poly2.mono 1 1 1) (Poly2.mono 1 1 0)) (nabla3Pow m S3_gen)).2.2 1 (3 * m + 2) := by
        simp only [smul3]
        rw [Poly2.mul_add_left]
        simp only [Poly2.add]
        have hp1 : 1 ≤ Poly2.mul (Poly2.mono 1 1 1) (nabla3Pow m S3_gen).2.2 1 (3 * m + 2) := by
          rw [Poly2.mul_mono_left]
          have hle : 1 ≤ 1 ∧ 1 ≤ 3 * m + 2 := by omega
          have hsub : 3 * m + 2 - 1 = 3 * m + 1 := by omega
          simp only [hle, Nat.sub_self, hsub, Int.one_mul]
          exact hSpure.2
        have hp2 : 0 ≤ Poly2.mul (Poly2.mono 1 1 0) (nabla3Pow m S3_gen).2.2 1 (3 * m + 2) :=
          Poly2.isNonNeg_mul (Poly2.isNonNeg_mono (c := 1) (by omega) 1 0) hSpos.2.2 1 _
        omega
      refine ⟨schurPos3_add hq2pos (schurPos3_add hqt1Spos hHpos), ?_, ?_⟩
      · -- [s_{21}] >= hQT (3m + 2)
        intro i j
        have h3m : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
        rw [h3m]
        have ha := hq2pos.2.1 i j
        have hb := hqt1Spos.2.1 i j
        have hc := hHpos.2.1 i j
        change hQTPred ((3 * m + 2) + 1) i j ≤
          (mulPowQ3 2 (nabla3Pow m e23_seed)).2.1 i j +
          ((smul3 (Poly2.add (Poly2.mono 1 1 1) (Poly2.mono 1 1 0)) (nabla3Pow m S3_gen)).2.1 i j +
           (nabla3Pow m H3_111).2.1 i j)
        simp only [hQTPred, hQT]
        by_cases hij : i + j = 3 * m + 2
        · simp only [hij, ite_true]
          cases i with
          | zero =>
            have hj : j = 3 * m + 2 := by omega
            subst hj; omega
          | succ i1 =>
            cases i1 with
            | zero =>
              have hj : j = 3 * m + 1 := by omega
              subst hj; simp only [Nat.zero_add] at ha hb hc ⊢; omega
            | succ i2 =>
              have hge : 2 ≤ i2 + 2 := by omega
              have hle := h21_2 i2 j
              simp only [hQTPred, hQT] at hle
              have hij' : i2 + j = 3 * m := by omega
              simp only [hij', ite_true] at hle
              have hval : (mulPowQ3 2 (nabla3Pow m e23_seed)).2.1 (i2 + 2) j = (nabla3Pow m e23_seed).2.1 i2 j := by
                simp only [mulPowQ3, Poly2.mulPowQ]
                have hsub : i2 + 2 - 2 = i2 := by omega
                simp [hge, hsub]
              rw [hval]; omega
        · simp only [hij, ite_false]; omega
      · -- [s_{111}] >= hQT (3m + 3)
        intro i j
        have ha := hq2pos.2.2 i j
        have hb := hqt1Spos.2.2 i j
        have hc := hHpos.2.2 i j
        change hQT (3 * (m + 1)) i j ≤
          (mulPowQ3 2 (nabla3Pow m e23_seed)).2.2 i j +
          ((smul3 (Poly2.add (Poly2.mono 1 1 1) (Poly2.mono 1 1 0)) (nabla3Pow m S3_gen)).2.2 i j +
           (nabla3Pow m H3_111).2.2 i j)
        simp only [hQT]
        by_cases hij : i + j = 3 * (m + 1)
        · simp only [hij, ite_true]
          cases i with
          | zero =>
            have hj : j = 3 * m + 3 := by omega
            subst hj; omega
          | succ i1 =>
            cases i1 with
            | zero =>
              have hj : j = 3 * m + 2 := by omega
              subst hj; simp only [Nat.zero_add] at ha hb hc ⊢; omega
            | succ i2 =>
              have hge : 2 ≤ i2 + 2 := by omega
              have hle := h111_2 i2 j
              simp only [hQT] at hle
              have hij' : i2 + j = 3 * m + 1 := by omega
              simp only [hij', ite_true] at hle
              have hval : (mulPowQ3 2 (nabla3Pow m e23_seed)).2.2 (i2 + 2) j = (nabla3Pow m e23_seed).2.2 i2 j := by
                simp only [mulPowQ3, Poly2.mulPowQ]
                have hsub : i2 + 2 - 2 = i2 := by omega
                simp [hge, hsub]
              rw [hval]; omega
        · simp only [hij, ite_false]; omega
    exact ⟨hstep1, h1to2 (m + 1) hstep1⟩

theorem alphaPrime_3 (m : Nat) : alphaPrime m 3 = m / 3 + (2 * m) / 3 - m / 2 := by
  simp only [alphaPrime, show (3 : Nat) - 1 = 2 from rfl, staircaseSum_3, staircaseSum_2]

/-- MAIN THEOREM 5 (Bergeron arXiv:1603.04476, Question 4 / Eq. (3.2) Inclusionco for n = 3):
    For all m >= 1, q^{alpha'(m,3)} bar(e_{m, 2}(x; q, t)) <=_s bar(e_{m, 3}(x; q, t)). -/
theorem question4_eq32_n3 (m : Nat) (hm : m ≥ 1) :
    SchurLeq3 (mulPowQ3 (alphaPrime m 3) (bar2 (e_m2 m))) (bar3 (e_m3 m)) := by
  have he2 : e_m2 m = (hQTPred (m / 2), hQT (m / 2)) := nabla2Pow_e2 (m / 2)
  rw [he2]
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k := ⟨m / 3, by omega⟩
    have hsum : alphaPrime (3 * k) 3 + (3 * k) / 2 = 3 * k := by
      rw [alphaPrime_3]; omega
    rw [e_m3_3k]
    have hdom := (n3_top_dominance k).1
    refine ⟨?_, ?_, ?_⟩
    · intro i j; simp only [mulPowQ3, bar2, bar3, Poly2.mulPowQ, Poly2.zero]
      have := hdom.1.1 i j; split <;> omega
    · intro i j
      have h1 := Poly2.mulPowQ_hQTPred_leq (alphaPrime (3 * k) 3) ((3 * k) / 2) i j
      rw [hsum] at h1
      exact Int.le_trans h1 (hdom.2.1 i j)
    · intro i j
      have h1 := Poly2.mulPowQ_hQT_leq (alphaPrime (3 * k) 3) ((3 * k) / 2) i j
      rw [hsum] at h1
      exact Int.le_trans h1 (hdom.2.2 i j)
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
    have hsum : alphaPrime (3 * k + 1) 3 + (3 * k + 1) / 2 = 3 * k := by
      rw [alphaPrime_3]; omega
    rw [e_m3_3k_plus_1]
    have hdom := (n3_top_dominance k).1
    refine ⟨?_, ?_, ?_⟩
    · intro i j; simp only [mulPowQ3, bar2, bar3, Poly2.mulPowQ, Poly2.zero]
      have := hdom.1.1 i j; split <;> omega
    · intro i j
      have h1 := Poly2.mulPowQ_hQTPred_leq (alphaPrime (3 * k + 1) 3) ((3 * k + 1) / 2) i j
      rw [hsum] at h1
      exact Int.le_trans h1 (hdom.2.1 i j)
    · intro i j
      have h1 := Poly2.mulPowQ_hQT_leq (alphaPrime (3 * k + 1) 3) ((3 * k + 1) / 2) i j
      rw [hsum] at h1
      exact Int.le_trans h1 (hdom.2.2 i j)
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
    have hsum : alphaPrime (3 * k + 2) 3 + (3 * k + 2) / 2 = 3 * k + 1 := by
      rw [alphaPrime_3]; omega
    rw [e_m3_3k_plus_2]
    have hdom := (n3_top_dominance k).2
    refine ⟨?_, ?_, ?_⟩
    · intro i j; simp only [mulPowQ3, bar2, bar3, Poly2.mulPowQ, Poly2.zero]
      have := hdom.1.1 i j; split <;> omega
    · intro i j
      have h1 := Poly2.mulPowQ_hQTPred_leq (alphaPrime (3 * k + 2) 3) ((3 * k + 2) / 2) i j
      rw [hsum] at h1
      exact Int.le_trans h1 (hdom.2.1 i j)
    · intro i j
      have h1 := Poly2.mulPowQ_hQT_leq (alphaPrime (3 * k + 2) 3) ((3 * k + 2) / 2) i j
      rw [hsum] at h1
      exact Int.le_trans h1 (hdom.2.2 i j)

/-- MAIN THEOREM 6 (Bergeron arXiv:1603.04476, Question 4 / Eq. (3.5) InclusionEHco for n = 3):
    For all m >= 1, q^{beta'(m,3)} bar(e_{m, 2}(x; q, t)) <=_s (-qt)^{1-gcd(m,3)} bar(h_{m, 3}(x; q, t)). -/
theorem question4_eq35_n3 (m : Nat) (hm : m ≥ 1) :
    SchurLeq3 (mulPowQ3 (betaPrime m 3) (bar2 (e_m2 m))) (bar3 (h_m3_norm m)) := by
  have he2 : e_m2 m = (hQTPred (m / 2), hQT (m / 2)) := nabla2Pow_e2 (m / 2)
  rw [he2]
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * (k + 1) := ⟨m / 3 - 1, by omega⟩
    have hsum : betaPrime (3 * (k + 1)) 3 + (3 * (k + 1)) / 2 = 3 * k + 1 := by
      simp only [betaPrime, alphaPrime_3, gcd_3k]; omega
    rw [h_m3_norm_3k_succ]
    have hdom := (n3_top_dominance k).2
    refine ⟨?_, ?_, ?_⟩
    · intro i j; simp only [mulPowQ3, bar2, bar3, Poly2.mulPowQ, Poly2.zero]
      have := hdom.1.1 i j; split <;> omega
    · intro i j
      have h1 := Poly2.mulPowQ_hQTPred_leq (betaPrime (3 * (k + 1)) 3) ((3 * (k + 1)) / 2) i j
      rw [hsum] at h1
      exact Int.le_trans h1 (hdom.2.1 i j)
    · intro i j
      have h1 := Poly2.mulPowQ_hQT_leq (betaPrime (3 * (k + 1)) 3) ((3 * (k + 1)) / 2) i j
      rw [hsum] at h1
      exact Int.le_trans h1 (hdom.2.2 i j)
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 1 := ⟨m / 3, by omega⟩
    have hbp : betaPrime (3 * k + 1) 3 = alphaPrime (3 * k + 1) 3 := by
      simp only [betaPrime, gcd_3k_plus_1]; omega
    rw [hbp, h_m3_norm_3k_plus_1, ← e_m3_3k_plus_1, ← he2]
    exact question4_eq32_n3 (3 * k + 1) (by omega)
  · obtain ⟨k, rfl⟩ : ∃ k, m = 3 * k + 2 := ⟨m / 3, by omega⟩
    have hbp : betaPrime (3 * k + 2) 3 = alphaPrime (3 * k + 2) 3 := by
      simp only [betaPrime, gcd_3k_plus_2]; omega
    rw [hbp, h_m3_norm_3k_plus_2, ← e_m3_3k_plus_2, ← he2]
    exact question4_eq32_n3 (3 * k + 2) (by omega)

end RectangularCatalanN3

/-! ## Section 8: Axiom audit -/
#print axioms RectangularCatalanN3.question3_eq31_n3
#print axioms RectangularCatalanN3.question3_eq34_n3
#print axioms RectangularCatalanN3.question4_eq32_n3
#print axioms RectangularCatalanN3.question4_eq35_n3
#print axioms RectangularCatalanN3.question9_eq410_n3
#print axioms RectangularCatalanN3.question9_eq411_n3
#print axioms RectangularCatalanN3.nabla3_H3_3
#print axioms RectangularCatalanN3.nabla3_H3_21
#print axioms RectangularCatalanN3.nabla3_H3_111
#print axioms RectangularCatalanN3.nabla3_h3
#print axioms RectangularCatalanN3.nabla3Pow_S3
