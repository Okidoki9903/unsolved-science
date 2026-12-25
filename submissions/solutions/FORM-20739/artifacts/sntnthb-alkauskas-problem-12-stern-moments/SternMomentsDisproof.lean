/-!
# Disproof of Continuous BV, Analytic, and Positive-Measure Moment Representations
# for the Moments of Stern's Diatomic Sequence (Alkauskas, arXiv:1609.09842, Problem 12)

This standalone Lean 4 (`v4.36.0`, `Init`-only, zero external imports) formalization
establishes from first principles:

1. **Exact Fibonacci lower bound**: Starting from the definition of Stern's diatomic sequence
   `stern : Nat → Nat` and `Q L N = ∑_{n = 2^N + 1}^{2^{N+1}} (stern n)^L`, we prove
   `Q L N ≥ (fib (N + 2))^L` for all `L, N : Nat`, and hence in any Archimedean ordered field `R`
   containing the golden ratio `φ > 0` (`φ^2 = φ + 1`), every moment growth rate `μ_L` satisfies
   `μ_L ≥ φ^L / 2` for all `L : Nat`.

2. **Exact transfer-matrix recurrence & Collatz–Wielandt certificates**: We prove that the
   bivariate moment vector `w L N j = ∑_{k=0}^{2^N-1} a(2^N+k)^j a(2^N+k+1)^{L-j}` satisfies
   `w L (N + 1) = M_L * w L N` with `w L N 0 = Q L N`. Using verified positive integer
   eigenvector certificates for `M_L^T` (`0 ≤ L ≤ 12`), we certify exact rational intervals
   `lo_L / (2 D) ≤ μ_L ≤ hi_L / (2 D)` (`D = 10^11`) for `0 ≤ L ≤ 12`.

3. **Negative 7×7 Hankel quadratic form**: Using the explicit rational degree-6 polynomial
   `P(x) = ∑_{i=0}^6 v_i x^i` with `v = (1855, -21381, 82305, -145870, 130858, -57815, 10000)`,
   we prove `∑_{i=0}^6 ∑_{j=0}^6 v_i v_j μ_{i+j} < 0`.

4. **Main Disproof Theorems** (for Problem 12 of Alkauskas, arXiv:1609.09842):
   - **No positive linear functional / non-decreasing function (positive measure)**:
     There is no positive linear functional on polynomials (and in particular no non-decreasing
     function `p : R → R` on `[0, φ]`, even discontinuous) with `∫_0^φ x^L dp(x) = μ_L` for `0 ≤ L ≤ 12`.
   - **No continuous function of bounded variation (and no Lipschitz / C¹ / analytic function)**:
     There is no function `p : R → R` of bounded variation on `[0, φ]` that is continuous at `φ`
     with Riemann–Stieltjes moments `∫_0^φ x^L dp(x) = μ_L` for all `L ≥ 0`.
-/

namespace SternMomentsDisproof

/-! ## Section 1: Finite Sums, Binomial Coefficients, and Binomial Theorem -/

/-- Sum of `f k` for `k = 0, 1, ..., n - 1`. -/
def sumNat (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => sumNat n f + f n

theorem sumNat_zero (f : Nat → Nat) : sumNat 0 f = 0 := rfl

theorem sumNat_succ (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = sumNat n f + f n := rfl

theorem sumNat_congr {n : Nat} {f g : Nat → Nat} (h : ∀ k, k < n → f k = g k) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat_succ]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sumNat_add (n : Nat) (f g : Nat → Nat) :
    sumNat n (fun k => f k + g k) = sumNat n f + sumNat n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat_succ, ih]
    omega

theorem sumNat_mul_left (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun k => c * f k) = c * sumNat n f := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat_succ, ih, Nat.mul_add]

theorem sumNat_mul_right (n c : Nat) (f : Nat → Nat) :
    sumNat n (fun k => f k * c) = sumNat n f * c := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat_succ, ih, Nat.add_mul]

theorem sumNat_comm (m n : Nat) (f : Nat → Nat → Nat) :
    sumNat m (fun i => sumNat n (fun j => f i j)) =
    sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumNat_zero]
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumNat_succ, ← ih, Nat.add_zero]
  | succ m ih =>
    simp only [sumNat_succ, ih, sumNat_add]

theorem sumNat_le_sumNat {n : Nat} {f g : Nat → Nat} (h : ∀ k, k < n → f k ≤ g k) :
    sumNat n f ≤ sumNat n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [sumNat_succ]
    exact Nat.add_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem le_sumNat_of_mem {n k : Nat} (hk : k < n) (f : Nat → Nat) :
    f k ≤ sumNat n f := by
  induction n with
  | zero => cases hk
  | succ n ih =>
    simp only [sumNat_succ]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt => exact Nat.le_trans (ih hlt) (Nat.le_add_right _ _)
    | inr heq => subst heq; exact Nat.le_add_left _ _

theorem sumNat_split_even_odd (n : Nat) (f : Nat → Nat) :
    sumNat (2 * n) f = sumNat n (fun k => f (2 * k)) + sumNat n (fun k => f (2 * k + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, sumNat_succ, sumNat_succ, ih, sumNat_succ, sumNat_succ]
    omega

theorem sumNat_shift_one (n : Nat) (f : Nat → Nat) :
    sumNat (n + 1) f = f 0 + sumNat n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    rw [sumNat_succ, ih, sumNat_succ]
    omega

/-- Binomial coefficients via Pascal's recurrence. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [binom, ih]
    have h0 : ∀ m k, m < k → binom m k = 0 := by
      intro m
      induction m with
      | zero => intro k hk; cases k with | zero => omega | succ k => rfl
      | succ m ihm =>
        intro k hk
        cases k with
        | zero => omega
        | succ k =>
          simp only [binom]
          rw [ihm k (by omega), ihm (k + 1) (by omega)]
    rw [h0 n (n + 1) (Nat.lt_succ_self n)]

theorem binom_pos {n k : Nat} (h : k ≤ n) : 0 < binom n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; decide
  | succ n ih =>
    cases k with
    | zero => simp [binom]
    | succ k =>
      simp only [binom]
      have h1 : 0 < binom n k := ih (by omega)
      omega

theorem binom_eq_zero_of_lt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

/-- Binomial theorem in `Nat`. -/
theorem add_pow_eq_sumNat (a b n : Nat) :
    (a + b) ^ n = sumNat (n + 1) (fun r => binom n r * a ^ r * b ^ (n - r)) := by
  induction n with
  | zero => simp [sumNat, binom]
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.mul_add]
    rw [← sumNat_mul_right, ← sumNat_mul_right]
    -- First sum: (∑_{r=0}^n C(n,r) a^r b^{n-r}) * a = ∑_{r=0}^n C(n,r) a^{r+1} b^{n-r}
    have hA : sumNat (n + 1) (fun r => binom n r * a ^ r * b ^ (n - r) * a) =
              sumNat (n + 1) (fun r => binom n r * a ^ (r + 1) * b ^ (n - r)) := by
      apply sumNat_congr
      intro r _
      rw [Nat.pow_succ]
      have : binom n r * a ^ r * b ^ (n - r) * a = binom n r * (a ^ r * a) * b ^ (n - r) := by
        simp only [Nat.mul_assoc, Nat.mul_comm (b ^ (n - r)) a]
      exact this
    -- Second sum: (∑_{r=0}^n C(n,r) a^r b^{n-r}) * b = ∑_{r=0}^n C(n,r) a^r b^{n+1-r}
    have hB : sumNat (n + 1) (fun r => binom n r * a ^ r * b ^ (n - r) * b) =
              sumNat (n + 1) (fun r => binom n r * a ^ r * b ^ (n + 1 - r)) := by
      apply sumNat_congr
      intro r hr
      have hsub : n + 1 - r = (n - r) + 1 := by omega
      rw [hsub, Nat.pow_succ, Nat.mul_assoc]
    rw [hA, hB]
    -- Rewrite RHS by peeling off r = 0 and r = n + 1
    rw [sumNat_shift_one (n + 1)]
    simp only [binom_zero_right, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.sub_zero]
    rw [sumNat_shift_one n (fun r => binom n r * a ^ r * b ^ (n + 1 - r))]
    simp only [binom_zero_right, Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.sub_zero]
    rw [sumNat_succ n (fun r => binom n r * a ^ (r + 1) * b ^ (n - r))]
    rw [sumNat_succ n (fun k => binom (n + 1) (k + 1) * a ^ (k + 1) * b ^ (n + 1 - (k + 1)))]
    simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one, binom_self, Nat.one_mul]
    have hmid : sumNat n (fun r => binom n r * a ^ (r + 1) * b ^ (n - r)) +
                sumNat n (fun k => binom n (k + 1) * a ^ (k + 1) * b ^ (n + 1 - (k + 1))) =
                sumNat n (fun k => binom (n + 1) (k + 1) * a ^ (k + 1) * b ^ (n + 1 - (k + 1))) := by
      rw [← sumNat_add]
      apply sumNat_congr
      intro k _
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub, binom, Nat.add_mul, Nat.add_mul]
    omega

/-! ## Section 2: Stern's Diatomic Sequence and Fibonacci Lower Bound -/

/-- Stern's diatomic sequence: `a(0)=0`, `a(1)=1`, `a(2n)=a(n)`, `a(2n+1)=a(n)+a(n+1)`. -/
def stern (n : Nat) : Nat :=
  if n = 0 then 0
  else if n = 1 then 1
  else if n % 2 = 0 then stern (n / 2)
  else stern (n / 2) + stern (n / 2 + 1)
termination_by n
decreasing_by
  all_goals omega

theorem stern_zero : stern 0 = 0 := by unfold stern; rfl
theorem stern_one : stern 1 = 1 := by unfold stern; rfl

theorem stern_two_mul (n : Nat) : stern (2 * n) = stern n := by
  cases n with
  | zero => rfl
  | succ n =>
    conv => lhs; unfold stern
    have h0 : 2 * (n + 1) ≠ 0 := by omega
    have h1 : 2 * (n + 1) ≠ 1 := by omega
    have hev : (2 * (n + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (n + 1)) / 2 = n + 1 := by omega
    simp [h0, h1, hev, hdiv]

theorem stern_two_mul_add_one (n : Nat) :
    stern (2 * n + 1) = stern n + stern (n + 1) := by
  cases n with
  | zero => simp [stern_zero, stern_one]
  | succ n =>
    conv => lhs; unfold stern
    have hdiv : (2 * (n + 1) + 1) / 2 = n + 1 := by omega
    simp [hdiv]

theorem stern_pow_two (N : Nat) : stern (2 ^ N) = 1 := by
  induction N with
  | zero => exact stern_one
  | succ N ih =>
    have h : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [h, stern_two_mul, ih]

/-- Alkauskas's Stern moment sum `Q^{(L)}(N) = ∑_{n=2^N+1}^{2^{N+1}} a(n)^L`. -/
def Q (L N : Nat) : Nat :=
  sumNat (2 ^ N) (fun k => (stern (2 ^ N + 1 + k)) ^ L)

theorem Q_eq_sum_from_pow2 (L N : Nat) :
    Q L N = sumNat (2 ^ N) (fun k => (stern (2 ^ N + k)) ^ L) := by
  unfold Q
  have hpos : 0 < 2 ^ N := Nat.pow_pos (by decide : 0 < 2)
  cases hm : 2 ^ N with
  | zero => omega
  | succ m =>
    rw [sumNat_succ, sumNat_shift_one]
    have h1 : m + 1 + 1 + m = 2 ^ (N + 1) := by
      have : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [Nat.pow_succ]; omega
      omega
    have h2 : m + 1 + 0 = 2 ^ N := by omega
    rw [h1, stern_pow_two, h2, stern_pow_two]
    have hmid : sumNat m (fun k => (stern (2 ^ N + 1 + k)) ^ L) =
                sumNat m (fun k => (stern (2 ^ N + (k + 1))) ^ L) := by
      apply sumNat_congr
      intro k _
      have : 2 ^ N + 1 + k = 2 ^ N + (k + 1) := by omega
      rw [this]
    rw [hmid]
    omega

/-- Fibonacci numbers: `F_0 = 0`, `F_1 = 1`, `F_{n+2} = F_n + F_{n+1}`. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- At every level `N`, some adjacent pair `(a(2^N+k), a(2^N+k+1))` equals
    `(F_{N+1}, F_{N+2})` or `(F_{N+2}, F_{N+1})`. -/
theorem stern_fib_pair (N : Nat) :
    ∃ k, k < 2 ^ N ∧
      ((stern (2 ^ N + k) = fib (N + 1) ∧ stern (2 ^ N + k + 1) = fib (N + 2)) ∨
       (stern (2 ^ N + k) = fib (N + 2) ∧ stern (2 ^ N + k + 1) = fib (N + 1))) := by
  induction N with
  | zero =>
    refine ⟨0, by decide, Or.inl ⟨?_, ?_⟩⟩
    · simp only [Nat.pow_zero, Nat.add_zero, stern_one]; rfl
    · have h2 : 2 ^ 0 + 0 + 1 = 2 * 1 := by decide
      rw [h2, stern_two_mul, stern_one]; rfl
  | succ N ih =>
    rcases ih with ⟨k, hk, hpair⟩
    have h2pow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
    rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · -- `(a(m), a(m+1)) = (F_{N+1}, F_{N+2})`: take `2m + 1`, giving `(F_{N+3}, F_{N+2})`
      refine ⟨2 * k + 1, by omega, Or.inr ⟨?_, ?_⟩⟩
      · have hidx : 2 ^ (N + 1) + (2 * k + 1) = 2 * (2 ^ N + k) + 1 := by omega
        rw [hidx, stern_two_mul_add_one, ha, hb]; rfl
      · have hidx : 2 ^ (N + 1) + (2 * k + 1) + 1 = 2 * (2 ^ N + k + 1) := by omega
        rw [hidx, stern_two_mul, hb]
    · -- `(a(m), a(m+1)) = (F_{N+2}, F_{N+1})`: take `2m`, giving `(F_{N+2}, F_{N+3})`
      refine ⟨2 * k, by omega, Or.inl ⟨?_, ?_⟩⟩
      · have hidx : 2 ^ (N + 1) + 2 * k = 2 * (2 ^ N + k) := by omega
        rw [hidx, stern_two_mul, ha]
      · have hidx : 2 ^ (N + 1) + 2 * k + 1 = 2 * (2 ^ N + k) + 1 := by omega
        rw [hidx, stern_two_mul_add_one, ha, hb]
        simp only [fib]; omega

/-- Fundamental combinatorial lower bound: `Q^{(L)}(N) ≥ F_{N+2}^L` for all `L, N`. -/
theorem Q_ge_fib_pow (L N : Nat) : (fib (N + 2)) ^ L ≤ Q L N := by
  rcases stern_fib_pair N with ⟨k, hk, ⟨_, hb⟩ | ⟨ha, _⟩⟩
  · -- `stern (2^N + k + 1) = fib (N + 2)`, which is directly term `k` of `Q L N`!
    unfold Q
    have h := le_sumNat_of_mem hk (fun j => (stern (2 ^ N + 1 + j)) ^ L)
    have hidx : 2 ^ N + 1 + k = 2 ^ N + k + 1 := by omega
    rw [hidx, hb] at h
    exact h
  · -- `stern (2^N + k) = fib (N + 2)`, which is term `k` of `Q_eq_sum_from_pow2`!
    rw [Q_eq_sum_from_pow2]
    have h := le_sumNat_of_mem hk (fun j => (stern (2 ^ N + j)) ^ L)
    rw [ha] at h
    exact h

/-! ## Section 3: Exact Transfer-Matrix Recurrence and Collatz–Wielandt Bounds -/

/-- Bivariate moment vector `w L N j = ∑_{k=0}^{2^N-1} a(2^N+k)^j a(2^N+k+1)^{L-j}`. -/
def w (L N j : Nat) : Nat :=
  sumNat (2 ^ N) (fun k => (stern (2 ^ N + k)) ^ j * (stern (2 ^ N + k + 1)) ^ (L - j))

theorem w_zero_eq_Q (L N : Nat) : w L N 0 = Q L N := by
  unfold w Q
  apply sumNat_congr
  intro k _
  have hidx : 2 ^ N + 1 + k = 2 ^ N + k + 1 := by omega
  simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_zero, hidx]

theorem w_zero_init (L : Nat) : w L 0 0 = 1 := by
  rw [w_zero_eq_Q]
  unfold Q
  simp only [Nat.pow_zero, sumNat, Nat.zero_add]
  have h : stern 2 = 1 := by
    have h2 : (2 : Nat) = 2 * 1 := rfl
    rw [h2, stern_two_mul, stern_one]
  rw [h, Nat.one_pow]

/-- Entry `(j, i)` of the `(L+1) × (L+1)` transfer matrix `M_L`. -/
def matEntry (L j i : Nat) : Nat :=
  (if j ≤ i then binom (L - j) (i - j) else 0) +
  (if i ≤ j then binom j i else 0)

theorem matEntry_zero_pos {L i : Nat} (hi : i ≤ L) : 1 ≤ matEntry L 0 i := by
  unfold matEntry
  have h1 : 0 < binom L i := binom_pos hi
  simp only [Nat.zero_le, ite_true, Nat.sub_zero]
  omega

/-- Exact linear recurrence `w L (N + 1) j = ∑_{i=0}^L M_L[j, i] * w L N i`. -/
theorem w_succ (L N j : Nat) (hj : j ≤ L) :
    w L (N + 1) j = sumNat (L + 1) (fun i => matEntry L j i * w L N i) := by
  unfold w
  have h2pow : 2 ^ (N + 1) = 2 * 2 ^ N := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [h2pow, sumNat_split_even_odd]
  -- Even part: k ↦ a(2^N+k)^j * (a(2^N+k) + a(2^N+k+1))^{L-j}
  have hEven :
      sumNat (2 ^ N) (fun k =>
        (stern (2 * 2 ^ N + 2 * k)) ^ j * (stern (2 * 2 ^ N + 2 * k + 1)) ^ (L - j)) =
      sumNat (L + 1) (fun i =>
        (if j ≤ i then binom (L - j) (i - j) else 0) *
        sumNat (2 ^ N) (fun k => (stern (2 ^ N + k)) ^ i * (stern (2 ^ N + k + 1)) ^ (L - i))) := by
    have hstep :
        sumNat (2 ^ N) (fun k =>
          (stern (2 * 2 ^ N + 2 * k)) ^ j * (stern (2 * 2 ^ N + 2 * k + 1)) ^ (L - j)) =
        sumNat (2 ^ N) (fun k =>
          sumNat (L + 1) (fun i =>
            (if j ≤ i then binom (L - j) (i - j) else 0) *
            ((stern (2 ^ N + k)) ^ i * (stern (2 ^ N + k + 1)) ^ (L - i)))) := by
      apply sumNat_congr
      intro k _
      have he1 : 2 * 2 ^ N + 2 * k = 2 * (2 ^ N + k) := by omega
      rw [he1, stern_two_mul, stern_two_mul_add_one]
      rw [add_pow_eq_sumNat, ← sumNat_mul_left]
      -- Re-index r ∈ [0, L-j] to i = j + r ∈ [0, L]
      have hreindex : ∀ m, m ≤ L + 1 →
          sumNat m (fun i =>
            (if j ≤ i then binom (L - j) (i - j) else 0) *
            ((stern (2 ^ N + k)) ^ i * (stern (2 ^ N + k + 1)) ^ (L - i))) =
          if m ≤ j then 0
          else sumNat (m - j) (fun r =>
            (stern (2 ^ N + k)) ^ j *
            (binom (L - j) r * (stern (2 ^ N + k)) ^ r * (stern (2 ^ N + k + 1)) ^ (L - j - r))) := by
        intro m
        induction m with
        | zero => intro _; simp [sumNat]
        | succ m ihm =>
          intro hm
          rw [sumNat_succ, ihm (by omega)]
          by_cases hmj : m < j
          · have h1 : m ≤ j := by omega
            have h2 : m + 1 ≤ j := by omega
            have h3 : ¬ (j ≤ m) := by omega
            simp [h1, h2, h3]
          · have hjm : j ≤ m := by omega
            have h2 : ¬ (m + 1 ≤ j) := by omega
            have hsub : m + 1 - j = (m - j) + 1 := by omega
            by_cases heq : m = j
            · subst heq
              have hsub1 : m + 1 - m = 1 := by omega
              simp only [Nat.le_refl, ite_true, h2, ite_false, Nat.sub_self, hsub1,
                sumNat, Nat.zero_add, Nat.pow_zero, Nat.mul_one, Nat.sub_zero]
              rw [← Nat.mul_assoc, Nat.mul_comm (binom (L - m) 0) ((stern (2 ^ N + k)) ^ m),
                  Nat.mul_assoc]
            · have h1 : ¬ (m ≤ j) := by omega
              simp only [h1, h2, ite_false, hjm, ite_true, hsub, sumNat_succ]
              congr 1
              have hp : (stern (2 ^ N + k)) ^ m = (stern (2 ^ N + k)) ^ j * (stern (2 ^ N + k)) ^ (m - j) := by
                rw [← Nat.pow_add]
                congr 1; omega
              have hsub2 : L - m = L - j - (m - j) := by omega
              rw [hp, hsub2]
              -- Normalize multiplication order
              generalize (stern (2 ^ N + k)) ^ j = A
              generalize (stern (2 ^ N + k)) ^ (m - j) = B
              generalize (stern (2 ^ N + k + 1)) ^ (L - j - (m - j)) = C
              generalize binom (L - j) (m - j) = K
              calc K * (A * B * C) = K * (A * (B * C)) := by rw [Nat.mul_assoc A B C]
                _ = (K * A) * (B * C) := by rw [Nat.mul_assoc]
                _ = (A * K) * (B * C) := by rw [Nat.mul_comm K A]
                _ = A * (K * (B * C)) := by rw [Nat.mul_assoc]
                _ = A * (K * B * C) := by rw [Nat.mul_assoc K B C]
      have hfull := hreindex (L + 1) (Nat.le_refl _)
      have hnotle : ¬ (L + 1 ≤ j) := by omega
      have hsubL : L + 1 - j = L - j + 1 := by omega
      simp only [hnotle, ite_false, hsubL] at hfull
      exact hfull.symm
    rw [hstep, sumNat_comm]
    apply sumNat_congr
    intro i _
    rw [sumNat_mul_left]
  -- Odd part: k ↦ (a(2^N+k) + a(2^N+k+1))^j * a(2^N+k+1)^{L-j}
  have hOdd :
      sumNat (2 ^ N) (fun k =>
        (stern (2 * 2 ^ N + (2 * k + 1))) ^ j * (stern (2 * 2 ^ N + (2 * k + 1) + 1)) ^ (L - j)) =
      sumNat (L + 1) (fun i =>
        (if i ≤ j then binom j i else 0) *
        sumNat (2 ^ N) (fun k => (stern (2 ^ N + k)) ^ i * (stern (2 ^ N + k + 1)) ^ (L - i))) := by
    have hstep :
        sumNat (2 ^ N) (fun k =>
          (stern (2 * 2 ^ N + (2 * k + 1))) ^ j * (stern (2 * 2 ^ N + (2 * k + 1) + 1)) ^ (L - j)) =
        sumNat (2 ^ N) (fun k =>
          sumNat (L + 1) (fun i =>
            (if i ≤ j then binom j i else 0) *
            ((stern (2 ^ N + k)) ^ i * (stern (2 ^ N + k + 1)) ^ (L - i)))) := by
      apply sumNat_congr
      intro k _
      have ho1 : 2 * 2 ^ N + (2 * k + 1) = 2 * (2 ^ N + k) + 1 := by omega
      have ho2 : 2 * (2 ^ N + k) + 1 + 1 = 2 * (2 ^ N + k + 1) := by omega
      rw [ho1, ho2, stern_two_mul_add_one, stern_two_mul]
      rw [add_pow_eq_sumNat, ← sumNat_mul_right]
      have htrunc : ∀ m, j + 1 ≤ m →
          sumNat m (fun i =>
            (if i ≤ j then binom j i else 0) *
            ((stern (2 ^ N + k)) ^ i * (stern (2 ^ N + k + 1)) ^ (L - i))) =
          sumNat (j + 1) (fun r =>
            binom j r * (stern (2 ^ N + k)) ^ r * (stern (2 ^ N + k + 1)) ^ (j - r) *
            (stern (2 ^ N + k + 1)) ^ (L - j)) := by
        intro m
        induction m with
        | zero => intro h; omega
        | succ m ihm =>
          intro hm
          by_cases hgt : j < m
          · rw [sumNat_succ, ihm (by omega)]
            have hnotle : ¬ (m ≤ j) := by omega
            simp [hnotle]
          · have heq : m = j := by omega
            subst heq
            apply sumNat_congr
            intro r hr
            have hrj : r ≤ m := by omega
            simp only [hrj, ite_true]
            have hp : (stern (2 ^ N + k + 1)) ^ (L - r) =
                      (stern (2 ^ N + k + 1)) ^ (m - r) * (stern (2 ^ N + k + 1)) ^ (L - m) := by
              rw [← Nat.pow_add]
              congr 1; omega
            rw [hp]
            simp only [Nat.mul_assoc]
      exact (htrunc (L + 1) (by omega)).symm
    rw [hstep, sumNat_comm]
    apply sumNat_congr
    intro i _
    rw [sumNat_mul_left]
  rw [hEven, hOdd, ← sumNat_add]
  apply sumNat_congr
  intro i _
  unfold matEntry
  rw [Nat.add_mul]

/-- Row 0 of `M_L` has all entries `≥ 1`, so `Q L (N + 1) ≥ ∑_{i=0}^L w L N i`. -/
theorem Q_succ_ge_sum_w (L N : Nat) :
    sumNat (L + 1) (fun i => w L N i) ≤ Q L (N + 1) := by
  rw [← w_zero_eq_Q, w_succ L N 0 (Nat.zero_le L)]
  apply sumNat_le_sumNat
  intro i hi
  have h1 : 1 ≤ matEntry L 0 i := matEntry_zero_pos (by omega)
  calc w L N i = 1 * w L N i := (Nat.one_mul _).symm
    _ ≤ matEntry L 0 i * w L N i := Nat.mul_le_mul_right _ h1

/-- Collatz–Wielandt linear functional `S_u(N) = ∑_{i=0}^L u(i) * w L N i`. -/
def weightedSum (L : Nat) (u : Nat → Nat) (N : Nat) : Nat :=
  sumNat (L + 1) (fun i => u i * w L N i)

/-- Exact Collatz–Wielandt one-step inequality for `S_u(N)`. -/
theorem weightedSum_step (L D lo hi : Nat) (u : Nat → Nat)
    (hlo : ∀ i, i ≤ L → lo * u i ≤ D * sumNat (L + 1) (fun j => matEntry L j i * u j))
    (hhi : ∀ i, i ≤ L → D * sumNat (L + 1) (fun j => matEntry L j i * u j) ≤ hi * u i)
    (N : Nat) :
    lo * weightedSum L u N ≤ D * weightedSum L u (N + 1) ∧
    D * weightedSum L u (N + 1) ≤ hi * weightedSum L u N := by
  have hrew : weightedSum L u (N + 1) =
      sumNat (L + 1) (fun i => (sumNat (L + 1) (fun j => matEntry L j i * u j)) * w L N i) := by
    unfold weightedSum
    calc sumNat (L + 1) (fun j => u j * w L (N + 1) j)
        = sumNat (L + 1) (fun j => u j * sumNat (L + 1) (fun i => matEntry L j i * w L N i)) := by
            apply sumNat_congr; intro j hj; rw [w_succ L N j (by omega)]
      _ = sumNat (L + 1) (fun j => sumNat (L + 1) (fun i => u j * (matEntry L j i * w L N i))) := by
            apply sumNat_congr; intro j _; rw [sumNat_mul_left]
      _ = sumNat (L + 1) (fun i => sumNat (L + 1) (fun j => u j * (matEntry L j i * w L N i))) := by
            rw [sumNat_comm]
      _ = sumNat (L + 1) (fun i => sumNat (L + 1) (fun j => (matEntry L j i * u j) * w L N i)) := by
            apply sumNat_congr; intro i _; apply sumNat_congr; intro j _
            rw [Nat.mul_comm (matEntry L j i) (u j), Nat.mul_assoc]
      _ = sumNat (L + 1) (fun i => (sumNat (L + 1) (fun j => matEntry L j i * u j)) * w L N i) := by
            apply sumNat_congr; intro i _; rw [sumNat_mul_right]
  constructor
  · rw [hrew]
    unfold weightedSum
    rw [← sumNat_mul_left, ← sumNat_mul_left]
    apply sumNat_le_sumNat
    intro i hi'
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (hlo i (by omega))
  · rw [hrew]
    unfold weightedSum
    rw [← sumNat_mul_left, ← sumNat_mul_left]
    apply sumNat_le_sumNat
    intro i hi'
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (hhi i (by omega))

/-- Multi-step Collatz–Wielandt bounds by induction on `N`. -/
theorem weightedSum_pow_bounds (L D lo hi : Nat) (u : Nat → Nat)
    (hlo : ∀ i, i ≤ L → lo * u i ≤ D * sumNat (L + 1) (fun j => matEntry L j i * u j))
    (hhi : ∀ i, i ≤ L → D * sumNat (L + 1) (fun j => matEntry L j i * u j) ≤ hi * u i)
    (N : Nat) :
    lo ^ N * weightedSum L u 0 ≤ D ^ N * weightedSum L u N ∧
    D ^ N * weightedSum L u N ≤ hi ^ N * weightedSum L u 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := weightedSum_step L D lo hi u hlo hhi N
    constructor
    · calc lo ^ (N + 1) * weightedSum L u 0
          = lo * (lo ^ N * weightedSum L u 0) := by rw [Nat.pow_succ, Nat.mul_comm (lo ^ N) lo, Nat.mul_assoc]
        _ ≤ lo * (D ^ N * weightedSum L u N) := Nat.mul_le_mul_left _ ih.1
        _ = D ^ N * (lo * weightedSum L u N) := by rw [← Nat.mul_assoc, Nat.mul_comm lo (D ^ N), Nat.mul_assoc]
        _ ≤ D ^ N * (D * weightedSum L u (N + 1)) := Nat.mul_le_mul_left _ hstep.1
        _ = D ^ (N + 1) * weightedSum L u (N + 1) := by rw [Nat.pow_succ, Nat.mul_assoc]
    · calc D ^ (N + 1) * weightedSum L u (N + 1)
          = D ^ N * (D * weightedSum L u (N + 1)) := by rw [Nat.pow_succ, Nat.mul_assoc]
        _ ≤ D ^ N * (hi * weightedSum L u N) := Nat.mul_le_mul_left _ hstep.2
        _ = hi * (D ^ N * weightedSum L u N) := by rw [← Nat.mul_assoc, Nat.mul_comm (D ^ N) hi, Nat.mul_assoc]
        _ ≤ hi * (hi ^ N * weightedSum L u 0) := Nat.mul_le_mul_left _ ih.2
        _ = hi ^ (N + 1) * weightedSum L u 0 := by rw [Nat.pow_succ, Nat.mul_comm (hi ^ N) hi, Nat.mul_assoc]

/-- Direct upper and lower bounds on `Q L N` from a Collatz–Wielandt certificate. -/
theorem Q_cert_bounds (L D lo hi umax : Nat) (u : Nat → Nat)
    (hlo : ∀ i, i ≤ L → lo * u i ≤ D * sumNat (L + 1) (fun j => matEntry L j i * u j))
    (hhi : ∀ i, i ≤ L → D * sumNat (L + 1) (fun j => matEntry L j i * u j) ≤ hi * u i)
    (humax : ∀ i, i ≤ L → u i ≤ umax) :
    (∀ N, u 0 * D ^ N * Q L N ≤ hi ^ N * weightedSum L u 0) ∧
    (∀ N, lo ^ N * weightedSum L u 0 ≤ D ^ N * umax * Q L (N + 1)) := by
  constructor
  · intro N
    have h1 : u 0 * Q L N ≤ weightedSum L u N := by
      rw [← w_zero_eq_Q]
      unfold weightedSum
      exact le_sumNat_of_mem (Nat.zero_lt_succ L) (fun i => u i * w L N i)
    have h2 := (weightedSum_pow_bounds L D lo hi u hlo hhi N).2
    calc u 0 * D ^ N * Q L N
        = D ^ N * (u 0 * Q L N) := by rw [Nat.mul_comm (u 0) (D ^ N), Nat.mul_assoc]
      _ ≤ D ^ N * weightedSum L u N := Nat.mul_le_mul_left _ h1
      _ ≤ hi ^ N * weightedSum L u 0 := h2
  · intro N
    have h1 : weightedSum L u N ≤ umax * Q L (N + 1) := by
      calc weightedSum L u N
          = sumNat (L + 1) (fun i => u i * w L N i) := rfl
        _ ≤ sumNat (L + 1) (fun i => umax * w L N i) :=
            sumNat_le_sumNat (fun i hi' => Nat.mul_le_mul_right _ (humax i (by omega)))
        _ = umax * sumNat (L + 1) (fun i => w L N i) := sumNat_mul_left _ _ _
        _ ≤ umax * Q L (N + 1) := Nat.mul_le_mul_left _ (Q_succ_ge_sum_w L N)
    have h2 := (weightedSum_pow_bounds L D lo hi u hlo hhi N).1
    calc lo ^ N * weightedSum L u 0
        ≤ D ^ N * weightedSum L u N := h2
      _ ≤ D ^ N * (umax * Q L (N + 1)) := Nat.mul_le_mul_left _ h1
      _ = D ^ N * umax * Q L (N + 1) := (Nat.mul_assoc _ _ _).symm

/-! ## Section 4: Archimedean Ordered Field Abstraction (Standard Algebraic Signature) -/

/-- Standard algebraic signature of an Archimedean ordered field (e.g. `ℝ`). -/
class ArchOrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b, lt a b ↔ le a b ∧ ¬ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  archimedean : ∀ x, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)

section FieldBasics

variable {R : Type} [F : ArchOrderedField R]

def ofNatR : Nat → R
  | 0 => F.zero
  | n + 1 => F.add (ofNatR n) F.one

def ofIntR : Int → R
  | Int.ofNat n => ofNatR n
  | Int.negSucc n => F.neg (ofNatR (n + 1))

def subR (a b : R) : R := F.add a (F.neg b)
def divR (a b : R) : R := F.mul a (F.inv b)
def powR (a : R) : Nat → R
  | 0 => F.one
  | n + 1 => F.mul (powR a n) a

def sumR (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => F.zero
  | n + 1 => F.add (sumR n f) (f n)

theorem add_zeroR (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem mul_oneR (a : R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distribR (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem neg_add_cancelR (a : R) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg_cancel]

theorem add_left_cancelR {a b c : R} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, neg_add_cancelR, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zeroR (a : R) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zeroR]
  exact add_left_cancelR h

theorem zero_mulR (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zeroR]

theorem neg_mulR (a b : R) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul (F.neg a) b) = F.add (F.mul a b) (F.neg (F.mul a b)) := by
    rw [← right_distribR, F.add_neg_cancel, zero_mulR, F.add_neg_cancel]
  exact add_left_cancelR h

theorem mul_negR (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, neg_mulR, F.mul_comm]

theorem neg_negR (a : R) : F.neg (F.neg a) = a := by
  have h : F.add (F.neg a) (F.neg (F.neg a)) = F.add (F.neg a) a := by
    rw [F.add_neg_cancel, neg_add_cancelR]
  exact add_left_cancelR h

theorem neg_addR (a b : R) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.neg (F.add a b)) =
           F.add (F.add a b) (F.add (F.neg a) (F.neg b)) := by
    rw [F.add_neg_cancel]
    calc F.zero = F.add F.zero F.zero := (F.zero_add _).symm
      _ = F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by rw [F.add_neg_cancel, F.add_neg_cancel]
      _ = F.add (F.add a b) (F.add (F.neg a) (F.neg b)) := by
          rw [F.add_assoc, ← F.add_assoc (F.neg a) b (F.neg b), F.add_comm (F.neg a) b,
              F.add_assoc b (F.neg a) (F.neg b), ← F.add_assoc]
  exact add_left_cancelR h

theorem neg_zeroR : F.neg (F.zero : R) = F.zero := by
  have h : F.add F.zero (F.neg F.zero) = F.add F.zero F.zero := by
    rw [F.add_neg_cancel, F.zero_add]
  exact add_left_cancelR h

theorem sub_selfR (a : R) : subR a a = F.zero := F.add_neg_cancel a

theorem add_le_add_rightR {a b : R} (h : F.le a b) (c : R) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_addR {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (add_le_add_rightR h1 c) (F.add_le_add_left c d b h2)

theorem le_of_ltR {a b : R} (h : F.lt a b) : F.le a b :=
  (F.lt_iff_le_not_le a b).mp h |>.1

theorem ne_of_ltR {a b : R} (h : F.lt a b) : a ≠ b := by
  intro heq; subst heq
  exact ((F.lt_iff_le_not_le a a).mp h).2 (F.le_refl a)

theorem lt_of_le_of_ltR {a b c : R} (h1 : F.le a b) (h2 : F.lt b c) : F.lt a c := by
  rw [F.lt_iff_le_not_le] at h2 ⊢
  exact ⟨F.le_trans a b c h1 h2.1, fun hca => h2.2 (F.le_trans c a b hca h1)⟩

theorem lt_of_lt_of_leR {a b c : R} (h1 : F.lt a b) (h2 : F.le b c) : F.lt a c := by
  rw [F.lt_iff_le_not_le] at h1 ⊢
  exact ⟨F.le_trans a b c h1.1 h2, fun hca => h1.2 (F.le_trans b c a h2 hca)⟩

theorem lt_transR {a b c : R} (h1 : F.lt a b) (h2 : F.lt b c) : F.lt a c :=
  lt_of_le_of_ltR (le_of_ltR h1) h2

theorem not_lt_of_leR {a b : R} (h : F.le b a) : ¬ F.lt a b := by
  intro hlt
  exact ((F.lt_iff_le_not_le a b).mp hlt).2 h

theorem lt_or_geR (a b : R) : F.lt a b ∨ F.le b a := by
  rcases F.le_total a b with hab | hba
  · by_cases hba : F.le b a
    · exact Or.inr hba
    · exact Or.inl ((F.lt_iff_le_not_le a b).mpr ⟨hab, hba⟩)
  · exact Or.inr hba

theorem neg_le_negR {a b : R} (h : F.le a b) : F.le (F.neg b) (F.neg a) := by
  have h1 := F.add_le_add_left a b (F.neg a) h
  rw [neg_add_cancelR] at h1
  have h2 := add_le_add_rightR h1 (F.neg b)
  rw [F.zero_add, F.add_assoc, F.add_neg_cancel, add_zeroR] at h2
  exact h2

theorem sub_nonnegR {a b : R} (h : F.le b a) : F.le F.zero (subR a b) := by
  have h1 := add_le_add_rightR h (F.neg b)
  rw [F.add_neg_cancel] at h1
  exact h1

theorem le_of_sub_nonnegR {a b : R} (h : F.le F.zero (subR a b)) : F.le b a := by
  have h1 := add_le_add_rightR h b
  rw [F.zero_add, subR, F.add_assoc, neg_add_cancelR, add_zeroR] at h1
  exact h1

theorem sub_posR {a b : R} (h : F.lt b a) : F.lt F.zero (subR a b) := by
  rw [F.lt_iff_le_not_le] at h ⊢
  refine ⟨sub_nonnegR h.1, fun hle => h.2 ?_⟩
  have h1 := add_le_add_rightR hle b
  rw [F.zero_add, subR, F.add_assoc, neg_add_cancelR, add_zeroR] at h1
  exact h1

theorem sq_nonnegR (a : R) : F.le F.zero (F.mul a a) := by
  rcases F.le_total F.zero a with h | h
  · exact F.mul_nonneg a a h h
  · have hn : F.le F.zero (F.neg a) := by
      have h1 := neg_le_negR h; rw [neg_zeroR] at h1; exact h1
    have h2 := F.mul_nonneg (F.neg a) (F.neg a) hn hn
    rw [neg_mulR, mul_negR, neg_negR] at h2
    exact h2

theorem zero_lt_oneR : F.lt (F.zero : R) F.one := by
  have hle : F.le (F.zero : R) F.one := by
    have h := sq_nonnegR (F.one : R); rw [F.one_mul] at h; exact h
  rw [F.lt_iff_le_not_le]
  exact ⟨hle, fun h1 => F.zero_ne_one (F.le_antisymm _ _ hle h1)⟩

theorem mul_le_mul_of_nonneg_leftR {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul c a) (F.mul c b) := by
  have h1 := F.mul_nonneg c (subR b a) hc (sub_nonnegR h)
  rw [subR, F.left_distrib, mul_negR] at h1
  exact le_of_sub_nonnegR h1

theorem mul_le_mul_of_nonneg_rightR {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_leftR h hc

theorem mul_posR {a b : R} (ha : F.lt F.zero a) (hb : F.lt F.zero b) : F.lt F.zero (F.mul a b) := by
  rw [F.lt_iff_le_not_le]
  refine ⟨F.mul_nonneg a b (le_of_ltR ha) (le_of_ltR hb), fun hle => ?_⟩
  have h0 : F.mul a b = F.zero := F.le_antisymm _ _ hle (F.mul_nonneg a b (le_of_ltR ha) (le_of_ltR hb))
  have hane : a ≠ F.zero := (ne_of_ltR ha).symm
  have hb0 : b = F.zero := by
    calc b = F.mul F.one b := (F.one_mul b).symm
      _ = F.mul (F.mul (F.inv a) a) b := by rw [F.mul_comm (F.inv a) a, F.mul_inv_cancel a hane]
      _ = F.mul (F.inv a) (F.mul a b) := F.mul_assoc _ _ _
      _ = F.mul (F.inv a) F.zero := by rw [h0]
      _ = F.zero := mul_zeroR _
  exact (ne_of_ltR hb).symm hb0

theorem inv_posR {a : R} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  rcases lt_or_geR (F.zero : R) (F.inv a) with hpos | hle
  · exact hpos
  · exfalso
    have h1 := mul_le_mul_of_nonneg_leftR hle (le_of_ltR ha)
    rw [F.mul_inv_cancel a (ne_of_ltR ha).symm, mul_zeroR] at h1
    exact not_lt_of_leR h1 zero_lt_oneR

theorem mul_lt_mul_of_pos_leftR {a b c : R} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul c a) (F.mul c b) := by
  have h1 := mul_posR hc (sub_posR h)
  rw [subR, F.left_distrib, mul_negR] at h1
  rw [F.lt_iff_le_not_le] at h1 ⊢
  refine ⟨le_of_sub_nonnegR h1.1, fun hle => h1.2 ?_⟩
  have h2 := add_le_add_rightR hle (F.neg (F.mul c a))
  rw [F.add_neg_cancel] at h2
  exact h2

theorem mul_lt_mul_of_pos_rightR {a b c : R} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_leftR h hc

theorem pow_nonnegR {a : R} (ha : F.le F.zero a) (n : Nat) : F.le F.zero (powR a n) := by
  induction n with
  | zero => exact le_of_ltR zero_lt_oneR
  | succ n ih => exact F.mul_nonneg _ _ ih ha

theorem pow_posR {a : R} (ha : F.lt F.zero a) (n : Nat) : F.lt F.zero (powR a n) := by
  induction n with
  | zero => exact zero_lt_oneR
  | succ n ih => exact mul_posR ih ha

theorem pow_mulR (a b : R) (n : Nat) : powR (F.mul a b) n = F.mul (powR a n) (powR b n) := by
  induction n with
  | zero => simp [powR, F.one_mul]
  | succ n ih =>
    simp only [powR, ih]
    rw [F.mul_assoc, ← F.mul_assoc (powR b n) a b, F.mul_comm (powR b n) a,
        F.mul_assoc a (powR b n) b, ← F.mul_assoc]

theorem pow_addR (a : R) (m n : Nat) : powR a (m + n) = F.mul (powR a m) (powR a n) := by
  induction n with
  | zero => simp [powR, mul_oneR]
  | succ n ih =>
    rw [Nat.add_succ, powR, ih, powR, F.mul_assoc]

theorem one_powR (n : Nat) : powR (F.one : R) n = F.one := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [powR, ih, mul_oneR]

theorem pow_le_powR {a b : R} (ha : F.le F.zero a) (hab : F.le a b) (n : Nat) :
    F.le (powR a n) (powR b n) := by
  induction n with
  | zero => exact F.le_refl _
  | succ n ih =>
    simp only [powR]
    have hb : F.le F.zero b := F.le_trans _ _ _ ha hab
    exact F.le_trans _ _ _
      (mul_le_mul_of_nonneg_rightR ih ha)
      (mul_le_mul_of_nonneg_leftR hab (pow_nonnegR hb n))

theorem ofNatR_add (m n : Nat) : ofNatR (m + n) = F.add (ofNatR m) (ofNatR n : R) := by
  induction n with
  | zero => simp [ofNatR, add_zeroR]
  | succ n ih =>
    rw [Nat.add_succ, ofNatR, ih, ofNatR, F.add_assoc]

theorem ofNatR_mul (m n : Nat) : ofNatR (m * n) = F.mul (ofNatR m) (ofNatR n : R) := by
  induction n with
  | zero => simp [ofNatR, mul_zeroR]
  | succ n ih =>
    rw [Nat.mul_succ, ofNatR_add, ih, ofNatR, F.left_distrib, mul_oneR]

theorem ofNatR_pow (m n : Nat) : ofNatR (m ^ n) = powR (ofNatR m : R) n := by
  induction n with
  | zero => simp [ofNatR, powR, F.zero_add]
  | succ n ih => rw [Nat.pow_succ, ofNatR_mul, ih, powR]

theorem natRec_eq_ofNatR (n : Nat) :
    (Nat.rec (motive := fun _ => R) F.zero (fun _ acc => F.add acc F.one) n) = ofNatR n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun z => F.add z F.one) ih

theorem ofNatR_nonneg (n : Nat) : F.le (F.zero : R) (ofNatR n) := by
  induction n with
  | zero => exact F.le_refl _
  | succ n ih =>
    rw [ofNatR]
    have h1 := add_le_addR ih (le_of_ltR zero_lt_oneR)
    rw [F.zero_add] at h1
    exact h1

theorem ofNatR_pos {n : Nat} (hn : 0 < n) : F.lt (F.zero : R) (ofNatR n) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [ofNatR]
    have h1 := add_le_add_rightR (ofNatR_nonneg n) (F.one : R)
    rw [F.zero_add] at h1
    exact lt_of_lt_of_leR zero_lt_oneR h1

theorem ofNatR_le_ofNatR {m n : Nat} (h : m ≤ n) : F.le (ofNatR m : R) (ofNatR n) := by
  have hd : n = m + (n - m) := by omega
  rw [hd, ofNatR_add]
  have h1 := F.add_le_add_left F.zero (ofNatR (n - m) : R) (ofNatR m) (ofNatR_nonneg _)
  rw [add_zeroR] at h1
  exact h1

theorem ofIntR_neg (a : Int) : ofIntR (-a) = F.neg (ofIntR a : R) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero => simp [ofIntR, ofNatR, neg_zeroR]
    | succ m => rfl
  | negSucc m =>
    have h : -(Int.negSucc m) = Int.ofNat (m + 1) := rfl
    rw [h]; simp [ofIntR, neg_negR]

theorem ofIntR_add (a b : Int) : ofIntR (a + b) = F.add (ofIntR a) (ofIntR b : R) := by
  have hpos_neg : ∀ m n : Nat,
      ofIntR (Int.ofNat m + Int.negSucc n) = F.add (ofNatR m) (F.neg (ofNatR (n + 1) : R)) := by
    intro m n
    by_cases h : n + 1 ≤ m
    · have heq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
        rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
      rw [heq]; simp only [ofIntR]
      have hm : m = (m - (n + 1)) + (n + 1) := by omega
      have h1 : ofNatR m = F.add (ofNatR (m - (n + 1)) : R) (ofNatR (n + 1)) := by
        conv => lhs; rw [hm]
        exact ofNatR_add _ _
      rw [h1, F.add_assoc, F.add_neg_cancel, add_zeroR]
    · have heq : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
        rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [heq]; simp only [ofIntR]
      have hn : n + 1 = m + (n - m + 1) := by omega
      have h1 : ofNatR (n + 1) = F.add (ofNatR m : R) (ofNatR (n - m + 1)) := by
        conv => lhs; rw [hn]
        exact ofNatR_add _ _
      rw [h1, neg_addR, ← F.add_assoc, F.add_neg_cancel, F.zero_add]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_add m n
    | negSucc n => exact hpos_neg m n
  | negSucc m =>
    cases b with
    | ofNat n => rw [Int.add_comm, F.add_comm]; exact hpos_neg n m
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [heq]; simp only [ofIntR]
      have h1 : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [h1, ofNatR_add, neg_addR]

theorem ofIntR_mul (a b : Int) : ofIntR (a * b) = F.mul (ofIntR a) (ofIntR b : R) := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => exact ofNatR_mul m n
    | negSucc n =>
      have h : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        rw [Int.negSucc_eq, Int.mul_neg, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast,
            Int.natCast_mul, Int.natCast_add]; rfl
      rw [h, ofIntR_neg]; simp only [ofIntR]; rw [ofNatR_mul, mul_negR]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have h : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        rw [Int.negSucc_eq, Int.neg_mul, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast,
            Int.natCast_mul, Int.natCast_add]; rfl
      rw [h, ofIntR_neg]; simp only [ofIntR]; rw [ofNatR_mul, neg_mulR]
    | negSucc n =>
      have h : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := by
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.neg_mul_neg, Int.ofNat_eq_natCast,
            Int.natCast_mul, Int.natCast_add, Int.natCast_add]; rfl
      rw [h]; simp only [ofIntR]; rw [ofNatR_mul, neg_mulR, mul_negR, neg_negR]

theorem ofIntR_neg_lt_zero {a : Int} (ha : a < 0) : F.lt (ofIntR a : R) F.zero := by
  cases a with
  | ofNat n => rw [Int.ofNat_eq_natCast] at ha; omega
  | negSucc n =>
    simp only [ofIntR]
    have hp : F.lt (F.zero : R) (ofNatR (n + 1)) := ofNatR_pos (Nat.succ_pos n)
    rw [F.lt_iff_le_not_le] at hp ⊢
    refine ⟨?_, ?_⟩
    · have h1 := neg_le_negR hp.1; rw [neg_zeroR] at h1; exact h1
    · intro hle
      have h1 := neg_le_negR hle; rw [neg_negR, neg_zeroR] at h1
      exact hp.2 h1

theorem ofIntR_nonneg {a : Int} (ha : 0 ≤ a) : F.le (F.zero : R) (ofIntR a) := by
  cases a with
  | ofNat n => exact ofNatR_nonneg n
  | negSucc n => rw [Int.negSucc_eq] at ha; omega

theorem ofIntR_nonpos {a : Int} (ha : a ≤ 0) : F.le (ofIntR a : R) F.zero := by
  cases a with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast] at ha
    have hn : n = 0 := by omega
    subst hn; exact F.le_refl _
  | negSucc n =>
    exact le_of_ltR (ofIntR_neg_lt_zero (by rw [Int.negSucc_eq]; omega))

/-- Bernoulli's inequality: `(1 + x)^n ≥ 1 + n * x` for `x ≥ 0`. -/
theorem bernoulliR {x : R} (hx : F.le F.zero x) (n : Nat) :
    F.le (F.add F.one (F.mul (ofNatR n) x)) (powR (F.add F.one x) n) := by
  induction n with
  | zero =>
    simp only [powR, ofNatR, zero_mulR, add_zeroR]
    exact F.le_refl _
  | succ n ih =>
    simp only [powR, ofNatR]
    have h1x : F.le F.zero (F.add F.one x) := by
      have h := add_le_addR (le_of_ltR zero_lt_oneR) hx; rw [F.zero_add] at h; exact h
    have hmul := mul_le_mul_of_nonneg_rightR ih h1x
    have hexp : F.mul (F.add F.one (F.mul (ofNatR n) x)) (F.add F.one x) =
                F.add (F.add F.one (F.mul (F.add (ofNatR n) F.one) x))
                      (F.mul (ofNatR n) (F.mul x x)) := by
      rw [F.left_distrib, right_distribR, right_distribR, F.one_mul, F.one_mul, mul_oneR,
          F.mul_assoc (ofNatR n) x x, right_distribR (ofNatR n) F.one x, F.one_mul,
          F.add_assoc, F.add_assoc, ← F.add_assoc (F.mul (ofNatR n) x) x]
    have hsq : F.le F.zero (F.mul (ofNatR n) (F.mul x x)) :=
      F.mul_nonneg _ _ (ofNatR_nonneg n) (sq_nonnegR x)
    have hdrop : F.le (F.add F.one (F.mul (F.add (ofNatR n) F.one) x))
                      (F.mul (F.add F.one (F.mul (ofNatR n) x)) (F.add F.one x)) := by
      rw [hexp]
      have h := F.add_le_add_left F.zero _ (F.add F.one (F.mul (F.add (ofNatR n) F.one) x)) hsq
      rw [add_zeroR] at h
      exact h
    exact F.le_trans _ _ _ hdrop hmul

/-- Key Archimedean growth-rate lemma: if `a > 0`, `b ≥ 0`, and `a^N ≤ C * b^N` for all
    `N ≥ N₀` (with `C > 0`), then `a ≤ b`. -/
theorem growth_rate_le {a b C : R} (ha : F.lt F.zero a) (hb : F.le F.zero b)
    (_hC : F.lt F.zero C) (N₀ : Nat)
    (hbound : ∀ N, N₀ ≤ N → F.le (powR a N) (F.mul C (powR b N))) :
    F.le a b := by
  rcases lt_or_geR b a with hlt | hle
  · exfalso
    by_cases hb0 : b = F.zero
    · subst hb0
      have h1 := hbound (N₀ + 1) (Nat.le_succ N₀)
      have hp0 : powR (F.zero : R) (N₀ + 1) = F.zero := by simp [powR, mul_zeroR]
      rw [hp0, mul_zeroR] at h1
      exact not_lt_of_leR h1 (pow_posR ha (N₀ + 1))
    · have hbpos : F.lt F.zero b := by
        rw [F.lt_iff_le_not_le]
        exact ⟨hb, fun h => hb0 (F.le_antisymm _ _ hb h).symm⟩
      -- Let r = a / b > 1, x = r - 1 > 0
      let r := divR a b
      let x := subR r F.one
      have hrb : F.mul r b = a := by
        show F.mul (F.mul a (F.inv b)) b = a
        rw [F.mul_assoc, F.mul_comm (F.inv b) b, F.mul_inv_cancel b hb0, mul_oneR]
      have hr1 : F.lt F.one r := by
        have h := mul_lt_mul_of_pos_rightR hlt (inv_posR hbpos)
        rw [F.mul_inv_cancel b hb0] at h
        exact h
      have hxpos : F.lt F.zero x := sub_posR hr1
      have h1x : F.add F.one x = r := by
        show F.add F.one (F.add r (F.neg F.one)) = r
        rw [F.add_comm r (F.neg F.one), ← F.add_assoc, F.add_neg_cancel, F.zero_add]
      -- By Archimedean property, choose n > C / x
      rcases F.archimedean (divR C x) with ⟨n, hn⟩
      rw [natRec_eq_ofNatR] at hn
      let N := max N₀ n
      have hN0 : N₀ ≤ N := Nat.le_max_left _ _
      have hNn : n ≤ N := Nat.le_max_right _ _
      -- C < n * x ≤ N * x < 1 + N * x ≤ (1 + x)^N = r^N
      have hCx : F.lt C (F.mul (ofNatR N) x) := by
        have h1 := mul_lt_mul_of_pos_rightR hn hxpos
        have hsimp : F.mul (divR C x) x = C := by
          show F.mul (F.mul C (F.inv x)) x = C
          rw [F.mul_assoc, F.mul_comm (F.inv x) x, F.mul_inv_cancel x (ne_of_ltR hxpos).symm, mul_oneR]
        rw [hsimp] at h1
        exact lt_of_lt_of_leR h1 (mul_le_mul_of_nonneg_rightR (ofNatR_le_ofNatR hNn) (le_of_ltR hxpos))
      have hCr : F.lt C (powR r N) := by
        have h1 : F.lt (F.mul (ofNatR N) x) (F.add F.one (F.mul (ofNatR N) x)) := by
          have h := add_le_add_rightR (le_of_ltR zero_lt_oneR) (F.mul (ofNatR N) x)
          rw [F.zero_add] at h
          rw [F.lt_iff_le_not_le]
          refine ⟨h, fun hle => ?_⟩
          have h2 := add_le_add_rightR hle (F.neg (F.mul (ofNatR N) x))
          rw [F.add_assoc, F.add_neg_cancel, add_zeroR] at h2
          exact not_lt_of_leR h2 zero_lt_oneR
        have h2 := bernoulliR (le_of_ltR hxpos) N
        rw [h1x] at h2
        exact lt_of_lt_of_leR (lt_transR hCx h1) h2
      -- Multiply by b^N > 0: C * b^N < r^N * b^N = a^N
      have hcontra := mul_lt_mul_of_pos_rightR hCr (pow_posR hbpos N)
      rw [← pow_mulR, hrb] at hcontra
      exact not_lt_of_leR (hbound N hN0) hcontra
  · exact hle

/-! ## Section 5: Stern Moments `μ_L`, Golden Ratio Lower Bound, and Certified Intervals -/

/-- `IsSternMoment R L μ` captures the asymptotic growth rate
    `Q^{(L)}(N) / 2^N ≍ μ^N` (strictly weaker than `Q^{(L)}(N) / 2^N ~ c_L μ^N` with `c_L > 0`). -/
def IsSternMoment (R : Type) [F : ArchOrderedField R] (L : Nat) (μ : R) : Prop :=
  F.le F.zero μ ∧
  ∃ c₁ c₂ : R, F.lt F.zero c₁ ∧ F.lt F.zero c₂ ∧ ∃ N₀ : Nat, ∀ N, N₀ ≤ N →
    F.le (F.mul c₁ (powR μ N)) (divR (ofNatR (Q L N)) (powR (ofNatR 2) N)) ∧
    F.le (divR (ofNatR (Q L N)) (powR (ofNatR 2) N)) (F.mul c₂ (powR μ N))

/-- Fibonacci-golden-ratio inequality: `F_{N+2} ≥ φ^N` for all `N : Nat`. -/
theorem fib_ge_phi_pow {φ : R} (hφpos : F.lt F.zero φ) (hφeq : F.mul φ φ = F.add φ F.one)
    (N : Nat) :
    F.le (powR φ N) (ofNatR (fib (N + 2))) := by
  -- Strong induction on N via pairs (N, N+1)
  have hpair : ∀ k, F.le (powR φ k) (ofNatR (fib (k + 2))) ∧
                    F.le (powR φ (k + 1)) (ofNatR (fib (k + 3))) := by
    intro k
    induction k with
    | zero =>
      constructor
      · show F.le F.one (ofNatR 1)
        simp only [ofNatR, F.zero_add]; exact F.le_refl _
      · show F.le (F.mul F.one φ) (ofNatR 2)
        rw [F.one_mul]
        -- Since φ > 0 and φ^2 = φ + 1, we have φ < 2 (if 2 ≤ φ then 2φ ≤ φ^2 = φ+1, so φ ≤ 1, contradiction)
        rcases F.le_total φ (ofNatR 2) with h | h
        · exact h
        · exfalso
          have h2 : ofNatR 2 = F.add F.one F.one := by simp [ofNatR, F.zero_add]
          have h2φ : F.le (F.mul (ofNatR 2) φ) (F.mul φ φ) :=
            mul_le_mul_of_nonneg_rightR h (le_of_ltR hφpos)
          rw [h2, right_distribR, F.one_mul, hφeq] at h2φ
          have hφ1 : F.le φ F.one := by
            have h3 := F.add_le_add_left _ _ (F.neg φ) h2φ
            rw [← F.add_assoc, ← F.add_assoc, neg_add_cancelR, F.zero_add, F.zero_add] at h3
            exact h3
          have h21 : F.le (F.add F.one F.one) F.one := by
            rw [← h2]; exact F.le_trans _ _ _ h hφ1
          have h10 : F.le (F.one : R) F.zero := by
            have h3 := add_le_add_rightR h21 (F.neg F.one)
            rw [F.add_assoc, F.add_neg_cancel, add_zeroR] at h3
            exact h3
          exact not_lt_of_leR h10 zero_lt_oneR
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hstep : powR φ (k + 2) = F.add (powR φ k) (powR φ (k + 1)) := by
        calc powR φ (k + 2)
            = F.mul (powR φ k) (F.mul φ φ) := by simp only [powR, F.mul_assoc]
          _ = F.mul (powR φ k) (F.add φ F.one) := by rw [hφeq]
          _ = F.add (F.mul (powR φ k) φ) (F.mul (powR φ k) F.one) := F.left_distrib _ _ _
          _ = F.add (powR φ (k + 1)) (powR φ k) := by rw [powR, mul_oneR]
          _ = F.add (powR φ k) (powR φ (k + 1)) := F.add_comm _ _
      rw [hstep]
      have hfib : fib (k + 1 + 3) = fib (k + 2) + fib (k + 3) := rfl
      rw [hfib, ofNatR_add]
      exact add_le_addR ih.1 ih.2
  exact (hpair N).1

/-- Main asymptotic lower bound: `μ_L ≥ φ^L / 2` for ALL `L : Nat`. -/
theorem stern_moment_ge_half_phi_pow {φ : R} (hφpos : F.lt F.zero φ)
    (hφeq : F.mul φ φ = F.add φ F.one) (L : Nat) {μ : R} (hμ : IsSternMoment R L μ) :
    F.le (divR (powR φ L) (ofNatR 2)) μ := by
  rcases hμ with ⟨hμnn, _, c₂, _, hc₂pos, N₀, hN⟩
  have h2pos : F.lt (F.zero : R) (ofNatR 2) := ofNatR_pos (by decide)
  have h2ne : (ofNatR 2 : R) ≠ F.zero := (ne_of_ltR h2pos).symm
  have hbase_pos : F.lt F.zero (divR (powR φ L) (ofNatR 2)) :=
    mul_posR (pow_posR hφpos L) (inv_posR h2pos)
  apply growth_rate_le hbase_pos hμnn hc₂pos N₀
  intro N hNN₀
  -- (φ^L / 2)^N = (φ^N)^L / 2^N ≤ F_{N+2}^L / 2^N ≤ Q L N / 2^N ≤ c₂ * μ^N
  have hpow : powR (divR (powR φ L) (ofNatR 2)) N =
              divR (powR (powR φ N) L) (powR (ofNatR 2) N) := by
    have hinvpow : ∀ m, powR (F.inv (ofNatR 2 : R)) m = F.inv (powR (ofNatR 2 : R) m) := by
      intro m
      have hne : powR (ofNatR 2 : R) m ≠ F.zero := (ne_of_ltR (pow_posR h2pos m)).symm
      have hm : F.mul (powR (ofNatR 2 : R) m) (powR (F.inv (ofNatR 2 : R)) m) = F.one := by
        rw [← pow_mulR, F.mul_inv_cancel _ h2ne, one_powR]
      calc powR (F.inv (ofNatR 2 : R)) m
          = F.mul F.one (powR (F.inv (ofNatR 2 : R)) m) := (F.one_mul _).symm
        _ = F.mul (F.mul (F.inv (powR (ofNatR 2 : R) m)) (powR (ofNatR 2 : R) m))
                  (powR (F.inv (ofNatR 2 : R)) m) := by
            rw [F.mul_comm (F.inv _) _, F.mul_inv_cancel _ hne]
        _ = F.mul (F.inv (powR (ofNatR 2 : R) m))
                  (F.mul (powR (ofNatR 2 : R) m) (powR (F.inv (ofNatR 2 : R)) m)) := F.mul_assoc _ _ _
        _ = F.inv (powR (ofNatR 2 : R) m) := by rw [hm, mul_oneR]
    have hswap : ∀ (a : R) (m n : Nat), powR (powR a m) n = powR (powR a n) m := by
      intro a m n
      induction n with
      | zero => simp only [powR, one_powR]
      | succ n ihn =>
        simp only [powR, ihn]
        rw [pow_mulR]
    show powR (F.mul (powR φ L) (F.inv (ofNatR 2))) N =
         F.mul (powR (powR φ N) L) (F.inv (powR (ofNatR 2) N))
    rw [pow_mulR, hswap, hinvpow]
  rw [hpow]
  have hfib : F.le (powR (powR φ N) L) (ofNatR (Q L N)) := by
    have h1 : F.le (powR (powR φ N) L) (powR (ofNatR (fib (N + 2))) L) :=
      pow_le_powR (pow_nonnegR (le_of_ltR hφpos) N) (fib_ge_phi_pow hφpos hφeq N) L
    rw [← ofNatR_pow] at h1
    exact F.le_trans _ _ _ h1 (ofNatR_le_ofNatR (Q_ge_fib_pow L N))
  have hdiv : F.le (divR (powR (powR φ N) L) (powR (ofNatR 2) N))
                   (divR (ofNatR (Q L N)) (powR (ofNatR 2) N)) :=
    mul_le_mul_of_nonneg_rightR hfib (le_of_ltR (inv_posR (pow_posR h2pos N)))
  exact F.le_trans _ _ _ hdiv (hN N hNN₀).2

/-- Certifying exact rational bounds `lo / (2 D) ≤ μ_L ≤ hi / (2 D)` from a
    Collatz–Wielandt positive eigenvector certificate. -/
theorem stern_moment_cert_bounds (L D lo hi umax : Nat) (u : Nat → Nat)
    (hD : 0 < D) (hlo_pos : 0 < lo) (hu0 : 0 < u 0) (humax_pos : 0 < umax)
    (hlo : ∀ i, i ≤ L → lo * u i ≤ D * sumNat (L + 1) (fun j => matEntry L j i * u j))
    (hhi : ∀ i, i ≤ L → D * sumNat (L + 1) (fun j => matEntry L j i * u j) ≤ hi * u i)
    (humax : ∀ i, i ≤ L → u i ≤ umax)
    {μ : R} (hμ : IsSternMoment R L μ) :
    F.le (ofNatR lo) (F.mul (ofNatR (2 * D)) μ) ∧
    F.le (F.mul (ofNatR (2 * D)) μ) (ofNatR hi) := by
  rcases hμ with ⟨hμnn, c₁, c₂, hc₁pos, hc₂pos, N₀, hN⟩
  have hQ := Q_cert_bounds L D lo hi umax u hlo hhi humax
  have h2pos : F.lt (F.zero : R) (ofNatR 2) := ofNatR_pos (by decide)
  have hDpos : F.lt (F.zero : R) (ofNatR D) := ofNatR_pos hD
  have h2Dpos : F.lt (F.zero : R) (ofNatR (2 * D)) := by
    rw [ofNatR_mul]; exact mul_posR h2pos hDpos
  have hu0pos : F.lt (F.zero : R) (ofNatR (u 0)) := ofNatR_pos hu0
  have hS0pos_nat : 0 < weightedSum L u 0 := by
    have h1 : u 0 * w L 0 0 ≤ weightedSum L u 0 :=
      le_sumNat_of_mem (Nat.zero_lt_succ L) (fun i => u i * w L 0 i)
    rw [w_zero_init, Nat.mul_one] at h1
    omega
  have hS0pos : F.lt (F.zero : R) (ofNatR (weightedSum L u 0)) := ofNatR_pos hS0pos_nat
  have humaxpos : F.lt (F.zero : R) (ofNatR umax) := ofNatR_pos humax_pos
  constructor
  · -- Lower bound: `lo ≤ (2 * D) * μ`
    -- For all N ≥ N₀: `lo^N * S0 ≤ D^N * umax * Q L (N+1) ≤ D^N * umax * 2^{N+1} * c₂ * μ^{N+1}`
    have hCpos : F.lt F.zero (divR (F.mul (F.mul (ofNatR umax) (ofNatR 2)) (F.mul c₂ μ))
                                   (ofNatR (weightedSum L u 0))) := by
      -- First check μ > 0 (since lo > 0 and Q L (N+1) ≥ ... wait: if μ = 0, c₂ * 0 = 0 < Q L N / 2^N!)
      have hμpos : F.lt F.zero μ := by
        rcases lt_or_geR F.zero μ with hp | hle
        · exact hp
        · exfalso
          have hμ0 : μ = F.zero := F.le_antisymm _ _ hle hμnn
          have h1 := (hN (N₀ + 1) (Nat.le_succ N₀)).2
          rw [hμ0] at h1
          have hp0 : powR (F.zero : R) (N₀ + 1) = F.zero := by simp [powR, mul_zeroR]
          rw [hp0, mul_zeroR] at h1
          have hQpos : 0 < Q L (N₀ + 1) := by
            have hge := Q_ge_fib_pow L (N₀ + 1)
            have hfp : 0 < fib (N₀ + 1 + 2) := by
              have hfibpos : ∀ k, 0 < fib (k + 1) := by
                intro k; induction k with
                | zero => decide
                | succ k ih =>
                  cases k with
                  | zero => decide
                  | succ k =>
                    have hdef : fib (k + 1 + 2) = fib (k + 1) + fib (k + 1 + 1) := rfl
                    rw [hdef]; omega
              exact hfibpos (N₀ + 2)
            exact Nat.lt_of_lt_of_le (Nat.pow_pos hfp) hge
          have hdivpos : F.lt F.zero (divR (ofNatR (Q L (N₀ + 1))) (powR (ofNatR 2) (N₀ + 1))) :=
            mul_posR (ofNatR_pos hQpos) (inv_posR (pow_posR h2pos (N₀ + 1)))
          exact not_lt_of_leR h1 hdivpos
      exact mul_posR (mul_posR (mul_posR humaxpos h2pos) (mul_posR hc₂pos hμpos)) (inv_posR hS0pos)
    apply growth_rate_le (ofNatR_pos hlo_pos) (F.mul_nonneg _ _ (le_of_ltR h2Dpos) hμnn) hCpos N₀
    intro N hNN₀
    -- lo^N * S0 ≤ D^N * umax * Q L (N+1)
    have hcert : F.le (F.mul (powR (ofNatR lo) N) (ofNatR (weightedSum L u 0)))
                      (F.mul (F.mul (powR (ofNatR D) N) (ofNatR umax)) (ofNatR (Q L (N + 1)))) := by
      have hn := ofNatR_le_ofNatR (R := R) (hQ.2 N)
      rw [ofNatR_mul, ofNatR_mul, ofNatR_mul, ofNatR_pow, ofNatR_pow] at hn
      exact hn
    -- Q L (N+1) ≤ 2^{N+1} * c₂ * μ^{N+1}
    have hQub : F.le (ofNatR (Q L (N + 1)))
                     (F.mul (powR (ofNatR 2) (N + 1)) (F.mul c₂ (powR μ (N + 1)))) := by
      have h1 := (hN (N + 1) (by omega)).2
      have h2 := mul_le_mul_of_nonneg_leftR h1 (le_of_ltR (pow_posR h2pos (N + 1)))
      have hsimp : F.mul (powR (ofNatR 2) (N + 1)) (divR (ofNatR (Q L (N + 1))) (powR (ofNatR 2) (N + 1))) =
                   ofNatR (Q L (N + 1)) := by
        show F.mul (powR (ofNatR 2) (N + 1))
                   (F.mul (ofNatR (Q L (N + 1))) (F.inv (powR (ofNatR 2) (N + 1)))) = _
        rw [F.mul_comm (ofNatR (Q L (N + 1))) _, ← F.mul_assoc,
            F.mul_inv_cancel _ (ne_of_ltR (pow_posR h2pos (N + 1))).symm, F.one_mul]
      rw [hsimp] at h2
      exact h2
    have hcomb := F.le_trans _ _ _ hcert
      (mul_le_mul_of_nonneg_leftR hQub
        (F.mul_nonneg _ _ (pow_nonnegR (le_of_ltR hDpos) N) (le_of_ltR humaxpos)))
    -- Divide both sides by S0 > 0
    have hdiv := mul_le_mul_of_nonneg_rightR hcomb (le_of_ltR (inv_posR hS0pos))
    have hlhs : F.mul (F.mul (powR (ofNatR lo) N) (ofNatR (weightedSum L u 0)))
                      (F.inv (ofNatR (weightedSum L u 0))) = powR (ofNatR lo) N := by
      rw [F.mul_assoc, F.mul_inv_cancel _ (ne_of_ltR hS0pos).symm, mul_oneR]
    rw [hlhs] at hdiv
    -- Rearrange RHS to match C * ((2*D)*μ)^N
    have hrhs :
        F.mul (F.mul (F.mul (powR (ofNatR D) N) (ofNatR umax))
                     (F.mul (powR (ofNatR 2) (N + 1)) (F.mul c₂ (powR μ (N + 1)))))
              (F.inv (ofNatR (weightedSum L u 0))) =
        F.mul (divR (F.mul (F.mul (ofNatR umax) (ofNatR 2)) (F.mul c₂ μ))
                    (ofNatR (weightedSum L u 0)))
              (powR (F.mul (ofNatR (2 * D)) μ) N) := by
      rw [ofNatR_mul, pow_mulR, pow_mulR]
      show F.mul (F.mul (F.mul (powR (ofNatR D) N) (ofNatR umax))
                        (F.mul (F.mul (powR (ofNatR 2) N) (ofNatR 2)) (F.mul c₂ (F.mul (powR μ N) μ))))
                 (F.inv (ofNatR (weightedSum L u 0))) =
           F.mul (F.mul (F.mul (F.mul (ofNatR umax) (ofNatR 2)) (F.mul c₂ μ))
                        (F.inv (ofNatR (weightedSum L u 0))))
                 (F.mul (F.mul (powR (ofNatR 2) N) (powR (ofNatR D) N)) (powR μ N))
      generalize powR (ofNatR D : R) N = pD
      generalize powR (ofNatR 2 : R) N = p2
      generalize powR μ N = pμ
      generalize ofNatR umax (R := R) = U
      generalize ofNatR 2 (R := R) = T
      generalize F.inv (ofNatR (weightedSum L u 0) : R) = invS
      -- Clean step-by-step associative-commutative rearrangement:
      calc F.mul (F.mul (F.mul pD U) (F.mul (F.mul p2 T) (F.mul c₂ (F.mul pμ μ)))) invS
          = F.mul (F.mul (F.mul U T) (F.mul c₂ μ)) (F.mul invS (F.mul (F.mul p2 pD) pμ)) := by
            have hA : F.mul (F.mul pD U) (F.mul p2 T) = F.mul (F.mul U T) (F.mul p2 pD) := by
              calc F.mul (F.mul pD U) (F.mul p2 T)
                  = F.mul (F.mul U pD) (F.mul T p2) := by rw [F.mul_comm pD U, F.mul_comm p2 T]
                _ = F.mul U (F.mul pD (F.mul T p2)) := F.mul_assoc _ _ _
                _ = F.mul U (F.mul T (F.mul pD p2)) := by
                    rw [← F.mul_assoc pD T p2, F.mul_comm pD T, F.mul_assoc T pD p2]
                _ = F.mul (F.mul U T) (F.mul p2 pD) := by rw [← F.mul_assoc, F.mul_comm pD p2]
            have hB : F.mul (F.mul c₂ (F.mul pμ μ)) invS = F.mul (F.mul c₂ μ) (F.mul invS pμ) := by
              calc F.mul (F.mul c₂ (F.mul pμ μ)) invS
                  = F.mul (F.mul c₂ (F.mul μ pμ)) invS := by rw [F.mul_comm pμ μ]
                _ = F.mul (F.mul (F.mul c₂ μ) pμ) invS := by rw [← F.mul_assoc c₂ μ pμ]
                _ = F.mul (F.mul c₂ μ) (F.mul pμ invS) := F.mul_assoc _ _ _
                _ = F.mul (F.mul c₂ μ) (F.mul invS pμ) := by rw [F.mul_comm pμ invS]
            calc F.mul (F.mul (F.mul pD U) (F.mul (F.mul p2 T) (F.mul c₂ (F.mul pμ μ)))) invS
                = F.mul (F.mul (F.mul (F.mul pD U) (F.mul p2 T)) (F.mul c₂ (F.mul pμ μ))) invS := by
                  rw [← F.mul_assoc (F.mul pD U)]
              _ = F.mul (F.mul (F.mul pD U) (F.mul p2 T)) (F.mul (F.mul c₂ (F.mul pμ μ)) invS) :=
                  F.mul_assoc _ _ _
              _ = F.mul (F.mul (F.mul U T) (F.mul p2 pD)) (F.mul (F.mul c₂ μ) (F.mul invS pμ)) := by
                  rw [hA, hB]
              _ = F.mul (F.mul (F.mul U T) (F.mul c₂ μ)) (F.mul (F.mul p2 pD) (F.mul invS pμ)) := by
                  rw [F.mul_assoc (F.mul U T), ← F.mul_assoc (F.mul p2 pD) (F.mul c₂ μ),
                      F.mul_comm (F.mul p2 pD) (F.mul c₂ μ), F.mul_assoc (F.mul c₂ μ),
                      ← F.mul_assoc (F.mul U T)]
              _ = F.mul (F.mul (F.mul U T) (F.mul c₂ μ)) (F.mul invS (F.mul (F.mul p2 pD) pμ)) := by
                  rw [← F.mul_assoc (F.mul p2 pD) invS pμ, F.mul_comm (F.mul p2 pD) invS,
                      F.mul_assoc invS (F.mul p2 pD) pμ]
        _ = F.mul (F.mul (F.mul (F.mul U T) (F.mul c₂ μ)) invS) (F.mul (F.mul p2 pD) pμ) :=
            (F.mul_assoc _ _ _).symm
    rw [hrhs] at hdiv
    exact hdiv
  · -- Upper bound: `(2 * D) * μ ≤ hi`
    by_cases hμ0 : μ = F.zero
    · subst hμ0; rw [mul_zeroR]; exact ofNatR_nonneg hi
    · have hμpos : F.lt F.zero μ := by
        rw [F.lt_iff_le_not_le]
        exact ⟨hμnn, fun h => hμ0 (F.le_antisymm _ _ hμnn h).symm⟩
      have hCpos : F.lt F.zero (divR (ofNatR (weightedSum L u 0)) (F.mul (ofNatR (u 0)) c₁)) :=
        mul_posR hS0pos (inv_posR (mul_posR hu0pos hc₁pos))
      apply growth_rate_le (mul_posR h2Dpos hμpos) (ofNatR_nonneg hi) hCpos N₀
      intro N hNN₀
      -- u0 * D^N * Q L N ≤ hi^N * S0
      have hcert : F.le (F.mul (F.mul (ofNatR (u 0)) (powR (ofNatR D) N)) (ofNatR (Q L N)))
                        (F.mul (powR (ofNatR hi) N) (ofNatR (weightedSum L u 0))) := by
        have hn := ofNatR_le_ofNatR (R := R) (hQ.1 N)
        rw [ofNatR_mul, ofNatR_mul, ofNatR_mul, ofNatR_pow, ofNatR_pow] at hn
        exact hn
      -- 2^N * c₁ * μ^N ≤ Q L N
      have hQlb : F.le (F.mul (powR (ofNatR 2) N) (F.mul c₁ (powR μ N))) (ofNatR (Q L N)) := by
        have h1 := (hN N hNN₀).1
        have h2 := mul_le_mul_of_nonneg_leftR h1 (le_of_ltR (pow_posR h2pos N))
        have hsimp : F.mul (powR (ofNatR 2) N) (divR (ofNatR (Q L N)) (powR (ofNatR 2) N)) =
                     ofNatR (Q L N) := by
          show F.mul (powR (ofNatR 2) N) (F.mul (ofNatR (Q L N)) (F.inv (powR (ofNatR 2) N))) = _
          rw [F.mul_comm (ofNatR (Q L N)) _, ← F.mul_assoc,
              F.mul_inv_cancel _ (ne_of_ltR (pow_posR h2pos N)).symm, F.one_mul]
        rw [hsimp] at h2
        exact h2
      have hcomb := F.le_trans _ _ _
        (mul_le_mul_of_nonneg_leftR hQlb
          (F.mul_nonneg _ _ (le_of_ltR hu0pos) (pow_nonnegR (le_of_ltR hDpos) N)))
        hcert
      -- Rearrange LHS to (u0 * c₁) * ((2*D)*μ)^N and divide by u0 * c₁ > 0
      have hlhs :
          F.mul (F.mul (ofNatR (u 0)) (powR (ofNatR D) N))
                (F.mul (powR (ofNatR 2) N) (F.mul c₁ (powR μ N))) =
          F.mul (F.mul (ofNatR (u 0)) c₁) (powR (F.mul (ofNatR (2 * D)) μ) N) := by
        rw [ofNatR_mul, pow_mulR, pow_mulR]
        generalize ofNatR (u 0) (R := R) = U
        generalize powR (ofNatR D : R) N = pD
        generalize powR (ofNatR 2 : R) N = p2
        generalize powR μ N = pμ
        calc F.mul (F.mul U pD) (F.mul p2 (F.mul c₁ pμ))
            = F.mul U (F.mul pD (F.mul p2 (F.mul c₁ pμ))) := F.mul_assoc _ _ _
          _ = F.mul U (F.mul (F.mul p2 pD) (F.mul c₁ pμ)) := by
              rw [← F.mul_assoc pD p2, F.mul_comm pD p2]
          _ = F.mul U (F.mul c₁ (F.mul (F.mul p2 pD) pμ)) := by
              rw [← F.mul_assoc (F.mul p2 pD) c₁ pμ, F.mul_comm (F.mul p2 pD) c₁,
                  F.mul_assoc c₁ (F.mul p2 pD) pμ]
          _ = F.mul (F.mul U c₁) (F.mul (F.mul p2 pD) pμ) := (F.mul_assoc _ _ _).symm
      rw [hlhs] at hcomb
      have hdiv := mul_le_mul_of_nonneg_leftR hcomb (le_of_ltR (inv_posR (mul_posR hu0pos hc₁pos)))
      rw [← F.mul_assoc, F.mul_comm (F.inv _) _,
          F.mul_inv_cancel _ (ne_of_ltR (mul_posR hu0pos hc₁pos)).symm, F.one_mul] at hdiv
      have hrhs :
          F.mul (F.inv (F.mul (ofNatR (u 0)) c₁))
                (F.mul (powR (ofNatR hi) N) (ofNatR (weightedSum L u 0))) =
          F.mul (divR (ofNatR (weightedSum L u 0)) (F.mul (ofNatR (u 0)) c₁))
                (powR (ofNatR hi) N) := by
        unfold divR
        rw [F.mul_comm (powR (ofNatR hi) N) _, ← F.mul_assoc,
            F.mul_comm (F.inv _) (ofNatR (weightedSum L u 0))]
      rw [hrhs] at hdiv
      exact hdiv

/-! ## Section 6: Verified Collatz–Wielandt Certificates for `L = 0 .. 12` -/

/-- Common denominator `D = 10^11` for `2 * μ_L` rational bounds. -/
def certD : Nat := 100000000000

/-- Positive integer eigenvector certificate for `M_L^T`. -/
structure CWCert where
  L : Nat
  lo : Nat
  hi : Nat
  umax : Nat
  u : List Nat

def CWCert.uAt (c : CWCert) (i : Nat) : Nat :=
  c.u.getD i 0

/-- Boolean checker for a Collatz–Wielandt certificate (pure kernel `decide`). -/
def checkCWCert (c : CWCert) : Bool :=
  (c.u.length == c.L + 1) &&
  (0 < c.lo) &&
  (0 < c.uAt 0) &&
  (0 < c.umax) &&
  (List.range (c.L + 1)).all (fun i =>
    let ui := c.uAt i
    let mtu := sumNat (c.L + 1) (fun j => matEntry c.L j i * c.uAt j)
    (ui ≤ c.umax) && (c.lo * ui ≤ certD * mtu) && (certD * mtu ≤ c.hi * ui))

theorem checkCWCert_sound (c : CWCert) (h : checkCWCert c = true) :
    0 < c.lo ∧ 0 < c.uAt 0 ∧ 0 < c.umax ∧
    (∀ i, i ≤ c.L → c.uAt i ≤ c.umax) ∧
    (∀ i, i ≤ c.L → c.lo * c.uAt i ≤ certD * sumNat (c.L + 1) (fun j => matEntry c.L j i * c.uAt j)) ∧
    (∀ i, i ≤ c.L → certD * sumNat (c.L + 1) (fun j => matEntry c.L j i * c.uAt j) ≤ c.hi * c.uAt i) := by
  unfold checkCWCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨_, hlo⟩, hu0⟩, humax⟩, hall⟩
  refine ⟨hlo, hu0, humax, ?_, ?_, ?_⟩
  · intro i hi
    have hmem : i ∈ List.range (c.L + 1) := List.mem_range.mpr (by omega)
    exact (hall i hmem).1.1
  · intro i hi
    have hmem : i ∈ List.range (c.L + 1) := List.mem_range.mpr (by omega)
    exact (hall i hmem).1.2
  · intro i hi
    have hmem : i ∈ List.range (c.L + 1) := List.mem_range.mpr (by omega)
    exact (hall i hmem).2

def cert0 : CWCert := ⟨0, 200000000000, 200000000000, 1, [1]⟩
def cert1 : CWCert := ⟨1, 300000000000, 300000000000, 1, [1, 1]⟩
def cert2 : CWCert := ⟨2, 456155281280, 456155281281, 10000000000000,
  [6403882032022, 10000000000000, 6403882032022]⟩
def cert3 : CWCert := ⟨3, 700000000000, 700000000000, 2, [1, 2, 2, 1]⟩
def cert4 : CWCert := ⟨4, 1081507290636, 1081507290637, 10000000000000,
  [3333333333333, 8025121510612, 10000000000000, 8025121510612, 3333333333333]⟩
def cert5 : CWCert := ⟨5, 1679795897113, 1679795897114, 10000000000000,
  [2449489742783, 6898979485566, 10000000000000, 10000000000000, 6898979485566, 2449489742783]⟩
def cert6 : CWCert := ⟨6, 2620249197813, 2620249197814, 10000000000000,
  [1642862063913, 5319705149025, 8739541780537, 10000000000000, 8739541780537, 5319705149025, 1642862063913]⟩
def cert7 : CWCert := ⟨7, 4101833412689, 4101833412691, 10000000000000,
  [1166918912787, 4288333446701, 7893823115965, 10000000000000, 10000000000000, 7893823115965, 4288333446701, 1166918912787]⟩
def cert8 : CWCert := ⟨8, 6440713788895, 6440713788899, 10000000000000,
  [780473787359, 3220366559859, 6597487383633, 9145476796044, 10000000000000, 9145476796044, 6597487383633, 3220366559859, 780473787359]⟩
def cert9 : CWCert := ⟨9, 10139956148035, 10139956148043, 10000000000000,
  [541434374311, 2484989850262, 5634934733489, 8518527917564, 10000000000000, 10000000000000, 8518527917564, 5634934733489, 2484989850262, 541434374311]⟩
def cert10 : CWCert := ⟨10, 16001022572405, 16001022572422, 10000000000000,
  [360493217561, 1825137159171, 4556461282544, 7504263345609, 9414698943298, 10000000000000, 9414698943298, 7504263345609, 4556461282544, 1825137159171, 360493217561]⟩
def cert11 : CWCert := ⟨11, 25302289682998, 25302289683039, 10000000000000,
  [245758675163, 1362399299990, 3724405726145, 6674833423291, 8961009493250, 10000000000000, 10000000000000, 8961009493250, 6674833423291, 3724405726145, 1362399299990, 245758675163]⟩
def cert12 : CWCert := ⟨12, 40085134149738, 40085134149770, 10000000000000,
  [162961968816, 982662489562, 2925809223478, 5694479054585, 8201572538570, 9612795647055, 10000000000000, 9612795647055, 8201572538570, 5694479054585, 2925809223478, 982662489562, 162961968816]⟩

def certTable (L : Nat) : CWCert :=
  match L with
  | 0 => cert0 | 1 => cert1 | 2 => cert2 | 3 => cert3 | 4 => cert4
  | 5 => cert5 | 6 => cert6 | 7 => cert7 | 8 => cert8 | 9 => cert9
  | 10 => cert10 | 11 => cert11 | _ => cert12

theorem certTable_ok :
    checkCWCert cert0 = true ∧ checkCWCert cert1 = true ∧ checkCWCert cert2 = true ∧
    checkCWCert cert3 = true ∧ checkCWCert cert4 = true ∧ checkCWCert cert5 = true ∧
    checkCWCert cert6 = true ∧ checkCWCert cert7 = true ∧ checkCWCert cert8 = true ∧
    checkCWCert cert9 = true ∧ checkCWCert cert10 = true ∧ checkCWCert cert11 = true ∧
    checkCWCert cert12 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals decide

theorem certTable_bounds {μ : Nat → R} (hμ : ∀ L, L ≤ 12 → IsSternMoment R L (μ L))
    (L : Nat) (hL : L ≤ 12) :
    F.le (ofNatR (certTable L).lo) (F.mul (ofNatR (2 * certD)) (μ L)) ∧
    F.le (F.mul (ofNatR (2 * certD)) (μ L)) (ofNatR (certTable L).hi) := by
  have hok : checkCWCert (certTable L) = true ∧ (certTable L).L = L := by
    rcases certTable_ok with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    match L, hL with
    | 0, _ => exact ⟨h0, rfl⟩
    | 1, _ => exact ⟨h1, rfl⟩
    | 2, _ => exact ⟨h2, rfl⟩
    | 3, _ => exact ⟨h3, rfl⟩
    | 4, _ => exact ⟨h4, rfl⟩
    | 5, _ => exact ⟨h5, rfl⟩
    | 6, _ => exact ⟨h6, rfl⟩
    | 7, _ => exact ⟨h7, rfl⟩
    | 8, _ => exact ⟨h8, rfl⟩
    | 9, _ => exact ⟨h9, rfl⟩
    | 10, _ => exact ⟨h10, rfl⟩
    | 11, _ => exact ⟨h11, rfl⟩
    | 12, _ => exact ⟨h12, rfl⟩
  have hs := checkCWCert_sound (certTable L) hok.1
  have hμL : IsSternMoment R (certTable L).L (μ L) := by rw [hok.2]; exact hμ L hL
  exact stern_moment_cert_bounds (certTable L).L certD (certTable L).lo (certTable L).hi
    (certTable L).umax (certTable L).uAt (by decide) hs.1 hs.2.1 hs.2.2.1
    hs.2.2.2.2.1 hs.2.2.2.2.2 hs.2.2.2.1 hμL

/-! ## Section 7: Negative 7×7 Hankel Quadratic Form -/

/-- Explicit integer coefficients of the degree-6 witness polynomial `P(x) = ∑_{i=0}^6 v_i x^i`. -/
def vCoeff (i : Nat) : Int :=
  match i with
  | 0 => 1855
  | 1 => -21381
  | 2 => 82305
  | 3 => -145870
  | 4 => 130858
  | 5 => -57815
  | 6 => 10000
  | _ => 0

/-- Exact integer interval upper bound for `∑_{i=0}^6 ∑_{j=0}^6 v_i v_j (2 D μ_{i+j})`. -/
def hankelUpperTerm (i j : Nat) : Int :=
  let c := vCoeff i * vCoeff j
  if 0 ≤ c then c * Int.ofNat (certTable (i + j)).hi
  else c * Int.ofNat (certTable (i + j)).lo

def sumInt (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | n + 1 => sumInt n f + f n

def hankelUpperBound : Int :=
  sumInt 7 (fun i => sumInt 7 (fun j => hankelUpperTerm i j))

/-- Verified by pure kernel `decide`: `hankelUpperBound = -29777332234846 < 0`. -/
theorem hankelUpperBound_neg : hankelUpperBound < 0 := by decide

theorem ofIntR_sumInt (n : Nat) (f : Nat → Int) :
    ofIntR (sumInt n f) = sumR n (fun k => ofIntR (f k) : Nat → R) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumInt, sumR, ofIntR_add, ih]

theorem sumR_le_sumR {n : Nat} {f g : Nat → R} (h : ∀ k, k < n → F.le (f k) (g k)) :
    F.le (sumR n f) (sumR n g) := by
  induction n with
  | zero => exact F.le_refl _
  | succ n ih =>
    simp only [sumR]
    exact add_le_addR (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h n (Nat.lt_succ_self n))

theorem sumR_mul_left (n : Nat) (c : R) (f : Nat → R) :
    sumR n (fun k => F.mul c (f k)) = F.mul c (sumR n f) := by
  induction n with
  | zero => simp [sumR, mul_zeroR]
  | succ n ih => simp only [sumR, ih, F.left_distrib]

theorem sumR_mul_right (n : Nat) (c : R) (f : Nat → R) :
    sumR n (fun k => F.mul (f k) c) = F.mul (sumR n f) c := by
  induction n with
  | zero => simp [sumR, zero_mulR]
  | succ n ih => simp only [sumR, ih, right_distribR]

theorem sumR_add (n : Nat) (f g : Nat → R) :
    sumR n (fun k => F.add (f k) (g k)) = F.add (sumR n f) (sumR n g) := by
  induction n with
  | zero => simp [sumR, F.zero_add]
  | succ n ih =>
    simp only [sumR, ih]
    rw [F.add_assoc, ← F.add_assoc (sumR n g) (f n) (g n), F.add_comm (sumR n g) (f n),
        F.add_assoc (f n) (sumR n g) (g n), ← F.add_assoc]

/-- The 7×7 Hankel quadratic form `∑_{i,j=0}^6 v_i v_j μ_{i+j}` is strictly negative. -/
theorem stern_hankel_quadratic_form_neg {μ : Nat → R}
    (hμ : ∀ L, L ≤ 12 → IsSternMoment R L (μ L)) :
    F.lt (sumR 7 (fun i => sumR 7 (fun j =>
      F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j))) (μ (i + j))))) F.zero := by
  have h2Dpos : F.lt (F.zero : R) (ofNatR (2 * certD)) := ofNatR_pos (by decide)
  -- Show (2 * certD) * (quadratic form) ≤ ofIntR hankelUpperBound < 0
  have hscaled :
      F.le (F.mul (ofNatR (2 * certD))
             (sumR 7 (fun i => sumR 7 (fun j =>
               F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j))) (μ (i + j))))))
           (ofIntR hankelUpperBound) := by
    unfold hankelUpperBound
    rw [ofIntR_sumInt, ← sumR_mul_left]
    apply sumR_le_sumR
    intro i hi
    rw [ofIntR_sumInt, ← sumR_mul_left]
    apply sumR_le_sumR
    intro j hj
    have hij : i + j ≤ 12 := by omega
    have hb := certTable_bounds hμ (i + j) hij
    have hrearr :
        F.mul (ofNatR (2 * certD)) (F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j))) (μ (i + j))) =
        F.mul (ofIntR (vCoeff i * vCoeff j)) (F.mul (ofNatR (2 * certD)) (μ (i + j))) := by
      rw [ofIntR_mul, ← F.mul_assoc, F.mul_comm (ofNatR (2 * certD)) _, F.mul_assoc]
    rw [hrearr]
    unfold hankelUpperTerm
    by_cases hc : 0 ≤ vCoeff i * vCoeff j
    · simp only [hc, ite_true]
      conv => rhs; rw [ofIntR_mul]
      exact mul_le_mul_of_nonneg_leftR hb.2 (ofIntR_nonneg hc)
    · simp only [hc, ite_false]
      conv => rhs; rw [ofIntR_mul]
      have hle0 : vCoeff i * vCoeff j ≤ 0 := Int.le_of_lt (Int.lt_of_not_ge hc)
      have hneg : F.le F.zero (F.neg (ofIntR (vCoeff i * vCoeff j) : R)) := by
        have h1 := neg_le_negR (ofIntR_nonpos (R := R) hle0)
        rw [neg_zeroR] at h1; exact h1
      have h1 := mul_le_mul_of_nonneg_leftR hb.1 hneg
      rw [neg_mulR, neg_mulR] at h1
      have h2 := neg_le_negR h1
      rw [neg_negR, neg_negR] at h2
      exact h2
  have hlt0 : F.lt (F.mul (ofNatR (2 * certD))
             (sumR 7 (fun i => sumR 7 (fun j =>
               F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j))) (μ (i + j)))))) F.zero :=
    lt_of_le_of_ltR hscaled (ofIntR_neg_lt_zero hankelUpperBound_neg)
  have hfin := mul_lt_mul_of_pos_leftR hlt0 (inv_posR h2Dpos)
  rw [← F.mul_assoc, F.mul_comm (F.inv _) _,
      F.mul_inv_cancel _ (ne_of_ltR h2Dpos).symm, F.one_mul, mul_zeroR] at hfin
  exact hfin

/-! ## Section 8: First-Principles Riemann–Stieltjes Integral and Main Disproof Theorems -/

/-- Absolute value in an ordered field. -/
noncomputable def absR (x : R) : R :=
  if Classical.propDecidable (F.le F.zero x) |>.decide then x else F.neg x

theorem absR_nonneg (x : R) : F.le F.zero (absR x) := by
  unfold absR
  by_cases h : F.le F.zero x
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    rcases F.le_total F.zero x with h1 | h2
    · exact False.elim (h h1)
    · have h3 := neg_le_negR h2; rw [neg_zeroR] at h3; exact h3

theorem le_absR (x : R) : F.le x (absR x) := by
  unfold absR
  by_cases h : F.le F.zero x
  · simp [h, F.le_refl]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    rcases F.le_total F.zero x with h1 | h2
    · exact False.elim (h h1)
    · have h3 := neg_le_negR h2; rw [neg_zeroR] at h3
      exact F.le_trans _ _ _ h2 h3

theorem neg_le_absR (x : R) : F.le (F.neg x) (absR x) := by
  unfold absR
  by_cases h : F.le F.zero x
  · simp only [h, decide_true, ite_true]
    have h1 := neg_le_negR h; rw [neg_zeroR] at h1
    exact F.le_trans _ _ _ h1 h
  · simp [h, F.le_refl]

theorem absR_le_iff {x b : R} : F.le (absR x) b ↔ F.le (F.neg b) x ∧ F.le x b := by
  constructor
  · intro h
    refine ⟨?_, F.le_trans _ _ _ (le_absR x) h⟩
    have h1 := neg_le_negR (F.le_trans _ _ _ (neg_le_absR x) h)
    rw [neg_negR] at h1; exact h1
  · rintro ⟨h1, h2⟩
    unfold absR
    by_cases h : F.le F.zero x
    · simp [h, h2]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      have h3 := neg_le_negR h1; rw [neg_negR] at h3; exact h3

theorem absR_add (x y : R) : F.le (absR (F.add x y)) (F.add (absR x) (absR y)) := by
  rw [absR_le_iff]
  constructor
  · rw [neg_addR]
    have hx := (absR_le_iff.mp (F.le_refl (absR x))).1
    have hy := (absR_le_iff.mp (F.le_refl (absR y))).1
    exact add_le_addR hx hy
  · exact add_le_addR (le_absR x) (le_absR y)

theorem absR_mul (x y : R) : absR (F.mul x y) = F.mul (absR x) (absR y) := by
  unfold absR
  by_cases hx : F.le F.zero x <;> by_cases hy : F.le F.zero y
  · have hxy := F.mul_nonneg x y hx hy
    simp [hx, hy, hxy]
  · have hy' : F.le y F.zero := (F.le_total F.zero y).resolve_left hy
    have hny : F.le F.zero (F.neg y) := by have h := neg_le_negR hy'; rw [neg_zeroR] at h; exact h
    have hxy : F.le (F.mul x y) F.zero := by
      have h := F.mul_nonneg x (F.neg y) hx hny
      rw [mul_negR] at h
      have h2 := neg_le_negR h; rw [neg_negR, neg_zeroR] at h2; exact h2
    by_cases hxy0 : F.le F.zero (F.mul x y)
    · have heq : F.mul x y = F.zero := F.le_antisymm _ _ hxy hxy0
      simp [hx, hy, heq, mul_negR, neg_zeroR]
    · simp [hx, hy, hxy0, mul_negR]
  · have hx' : F.le x F.zero := (F.le_total F.zero x).resolve_left hx
    have hnx : F.le F.zero (F.neg x) := by have h := neg_le_negR hx'; rw [neg_zeroR] at h; exact h
    have hxy : F.le (F.mul x y) F.zero := by
      have h := F.mul_nonneg (F.neg x) y hnx hy
      rw [neg_mulR] at h
      have h2 := neg_le_negR h; rw [neg_negR, neg_zeroR] at h2; exact h2
    by_cases hxy0 : F.le F.zero (F.mul x y)
    · have heq : F.mul x y = F.zero := F.le_antisymm _ _ hxy hxy0
      simp [hx, hy, heq, neg_mulR, neg_zeroR]
    · simp [hx, hy, hxy0, neg_mulR]
  · have hx' : F.le x F.zero := (F.le_total F.zero x).resolve_left hx
    have hy' : F.le y F.zero := (F.le_total F.zero y).resolve_left hy
    have hnx : F.le F.zero (F.neg x) := by have h := neg_le_negR hx'; rw [neg_zeroR] at h; exact h
    have hny : F.le F.zero (F.neg y) := by have h := neg_le_negR hy'; rw [neg_zeroR] at h; exact h
    have hxy : F.le F.zero (F.mul x y) := by
      have h := F.mul_nonneg (F.neg x) (F.neg y) hnx hny
      rw [neg_mulR, mul_negR, neg_negR] at h; exact h
    simp [hx, hy, hxy, neg_mulR, mul_negR, neg_negR]

theorem absR_of_nonneg {x : R} (h : F.le F.zero x) : absR x = x := by
  unfold absR; simp [h]

theorem absR_sub_comm (x y : R) : absR (subR x y) = absR (subR y x) := by
  have h : subR x y = F.neg (subR y x) := by
    unfold subR; rw [neg_addR, neg_negR, F.add_comm]
  rw [h]
  apply F.le_antisymm
  · rw [absR_le_iff]
    refine ⟨?_, neg_le_absR _⟩
    have h1 := neg_le_negR (le_absR (subR y x))
    exact h1
  · rw [absR_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 := neg_le_negR (le_absR (F.neg (subR y x)))
      rw [neg_negR] at h1; exact h1
    · have h1 := neg_le_absR (F.neg (subR y x))
      rw [neg_negR] at h1; exact h1

theorem absR_sumR (n : Nat) (f : Nat → R) :
    F.le (absR (sumR n f)) (sumR n (fun k => absR (f k))) := by
  induction n with
  | zero => simp [sumR, absR_of_nonneg (F.le_refl F.zero), F.le_refl]
  | succ n ih =>
    simp only [sumR]
    exact F.le_trans _ _ _ (absR_add _ _) (add_le_add_rightR ih _)

/-- A partition `a = t_0 ≤ t_1 ≤ ... ≤ t_m = b` of `[a, b]`. -/
structure Partition (R : Type) [F : ArchOrderedField R] (a b : R) where
  m : Nat
  hm : 0 < m
  pts : Nat → R
  start_eq : pts 0 = a
  end_eq : pts m = b
  mono : ∀ k, k < m → F.le (pts k) (pts (k + 1))

/-- A tagged partition of `[a, b]` with tags `ξ_k ∈ [t_k, t_{k+1}]`. -/
structure TaggedPartition (R : Type) [F : ArchOrderedField R] (a b : R) extends Partition R a b where
  tags : Nat → R
  tag_ge : ∀ k, k < m → F.le (pts k) (tags k)
  tag_le : ∀ k, k < m → F.le (tags k) (pts (k + 1))

/-- Mesh `< δ`: every subinterval has length `< δ`. -/
def MeshLt {a b : R} (P : Partition R a b) (δ : R) : Prop :=
  ∀ k, k < P.m → F.lt (subR (P.pts (k + 1)) (P.pts k)) δ

/-- Riemann–Stieltjes sum `∑_{k=0}^{m-1} f(ξ_k) (p(t_{k+1}) - p(t_k))`. -/
def rsSum (p f : R → R) {a b : R} (P : TaggedPartition R a b) : R :=
  sumR P.m (fun k => F.mul (f (P.tags k)) (subR (p (P.pts (k + 1))) (p (P.pts k))))

/-- Partition variation `∑_{k=0}^{m-1} |p(t_{k+1}) - p(t_k)|`. -/
noncomputable def partVar (p : R → R) {a b : R} (P : Partition R a b) : R :=
  sumR P.m (fun k => absR (subR (p (P.pts (k + 1))) (p (P.pts k))))

/-- Standard `ε-δ` Riemann–Stieltjes integral `∫_a^b f dp = I`. -/
def HasRSIntegral (p f : R → R) (a b I : R) : Prop :=
  ∀ ε : R, F.lt F.zero ε → ∃ δ : R, F.lt F.zero δ ∧
    ∀ P : TaggedPartition R a b, MeshLt P.toPartition δ →
      F.lt (absR (subR (rsSum p f P) I)) ε

/-- `HasTotalVariation p a b V`: `V` is the total variation of `p` on `[a, b]`,
    i.e. `V = sup_P partVar p P`. -/
def HasTotalVariation (p : R → R) (a b V : R) : Prop :=
  (∀ P : Partition R a b, F.le (partVar p P) V) ∧
  (∀ ε : R, F.lt F.zero ε → ∃ P : Partition R a b, F.lt (subR V ε) (partVar p P))

/-- Continuity of `p` at `x`. -/
def ContinuousAtR (p : R → R) (x : R) : Prop :=
  ∀ ε : R, F.lt F.zero ε → ∃ δ : R, F.lt F.zero δ ∧
    ∀ y : R, F.lt (absR (subR y x)) δ → F.lt (absR (subR (p y) (p x))) ε

/-- Existence of a uniform tagged partition of `[a, b]` of mesh `< δ` (for `a < b`). -/
theorem exists_uniform_partition {a b δ : R} (hab : F.lt a b) (hδ : F.lt F.zero δ) :
    ∃ P : TaggedPartition R a b, MeshLt P.toPartition δ := by
  have hba : F.lt F.zero (subR b a) := sub_posR hab
  rcases F.archimedean (divR (subR b a) δ) with ⟨n, hn⟩
  rw [natRec_eq_ofNatR] at hn
  let m := n + 1
  have hmpos : 0 < m := Nat.succ_pos n
  have hmRpos : F.lt (F.zero : R) (ofNatR m) := ofNatR_pos hmpos
  let h := divR (subR b a) (ofNatR m)
  have hhpos : F.lt F.zero h := mul_posR hba (inv_posR hmRpos)
  have hhlt : F.lt h δ := by
    -- (b - a) / δ < n < m, so (b - a) / m < δ
    have hnm : F.lt (ofNatR n : R) (ofNatR m) := by
      show F.lt (ofNatR n) (F.add (ofNatR n) F.one)
      have h1 := F.add_le_add_left F.zero F.one (ofNatR n) (le_of_ltR zero_lt_oneR)
      rw [add_zeroR] at h1
      rw [F.lt_iff_le_not_le]
      refine ⟨h1, fun hle => ?_⟩
      have h2 := F.add_le_add_left _ _ (F.neg (ofNatR n)) hle
      rw [← F.add_assoc, neg_add_cancelR, F.zero_add] at h2
      exact not_lt_of_leR h2 zero_lt_oneR
    have hltm : F.lt (divR (subR b a) δ) (ofNatR m) := lt_transR hn hnm
    have h1 := mul_lt_mul_of_pos_rightR hltm hδ
    have hsimp1 : F.mul (divR (subR b a) δ) δ = subR b a := by
      show F.mul (F.mul (subR b a) (F.inv δ)) δ = _
      rw [F.mul_assoc, F.mul_comm (F.inv δ) δ, F.mul_inv_cancel δ (ne_of_ltR hδ).symm, mul_oneR]
    rw [hsimp1] at h1
    have h2 := mul_lt_mul_of_pos_rightR h1 (inv_posR hmRpos)
    have hsimp2 : F.mul (F.mul (ofNatR m) δ) (F.inv (ofNatR m)) = δ := by
      rw [F.mul_comm (ofNatR m) δ, F.mul_assoc, F.mul_inv_cancel _ (ne_of_ltR hmRpos).symm, mul_oneR]
    rw [hsimp2] at h2
    exact h2
  let pts : Nat → R := fun k => F.add a (F.mul (ofNatR k) h)
  have hstep : ∀ k, subR (pts (k + 1)) (pts k) = h := by
    intro k
    show F.add (F.add a (F.mul (F.add (ofNatR k) F.one) h))
               (F.neg (F.add a (F.mul (ofNatR k) h))) = h
    rw [right_distribR, F.one_mul, neg_addR]
    calc F.add (F.add a (F.add (F.mul (ofNatR k) h) h)) (F.add (F.neg a) (F.neg (F.mul (ofNatR k) h)))
        = F.add (F.add a (F.neg a)) (F.add (F.add (F.mul (ofNatR k) h) h) (F.neg (F.mul (ofNatR k) h))) := by
          rw [F.add_assoc a, ← F.add_assoc (F.add (F.mul (ofNatR k) h) h) (F.neg a),
              F.add_comm (F.add (F.mul (ofNatR k) h) h) (F.neg a),
              F.add_assoc (F.neg a), ← F.add_assoc a (F.neg a)]
      _ = F.add (F.add (F.mul (ofNatR k) h) h) (F.neg (F.mul (ofNatR k) h)) := by
          rw [F.add_neg_cancel, F.zero_add]
      _ = F.add h (F.add (F.mul (ofNatR k) h) (F.neg (F.mul (ofNatR k) h))) := by
          rw [F.add_comm (F.mul (ofNatR k) h) h, F.add_assoc]
      _ = h := by rw [F.add_neg_cancel, add_zeroR]
  refine ⟨⟨⟨m, hmpos, pts, ?_, ?_, ?_⟩, pts, ?_, ?_⟩, ?_⟩
  · show F.add a (F.mul F.zero h) = a; rw [zero_mulR, add_zeroR]
  · show F.add a (F.mul (ofNatR m) (F.mul (subR b a) (F.inv (ofNatR m)))) = b
    rw [F.mul_comm (subR b a) _, ← F.mul_assoc,
        F.mul_inv_cancel _ (ne_of_ltR hmRpos).symm, F.one_mul, subR,
        F.add_comm b (F.neg a), ← F.add_assoc, F.add_neg_cancel, F.zero_add]
  · intro k _
    have h1 := le_of_sub_nonnegR (by rw [hstep k]; exact le_of_ltR hhpos)
    exact h1
  · intro k _; exact F.le_refl _
  · intro k _
    exact le_of_sub_nonnegR (by rw [hstep k]; exact le_of_ltR hhpos)
  · intro k _
    rw [hstep k]; exact hhlt

/-- Concatenating two partitions `P₁` on `[a, t]` and `P₂` on `[t, b]` yields a partition on `[a, b]`. -/
def concatPart {a t b : R} (P₁ : Partition R a t) (P₂ : Partition R t b) : Partition R a b where
  m := P₁.m + P₂.m
  hm := Nat.add_pos_left P₁.hm P₂.m
  pts := fun k => if k ≤ P₁.m then P₁.pts k else P₂.pts (k - P₁.m)
  start_eq := by simp [P₁.start_eq]
  end_eq := by
    have h : ¬ (P₁.m + P₂.m ≤ P₁.m) := by have := P₂.hm; omega
    simp [h, P₂.end_eq]
  mono := by
    intro k hk
    by_cases h1 : k + 1 ≤ P₁.m
    · have h0 : k ≤ P₁.m := by omega
      simp only [h0, h1, ite_true]
      exact P₁.mono k (by omega)
    · by_cases h0 : k ≤ P₁.m
      · have heq : k = P₁.m := by omega
        subst heq
        simp only [Nat.le_refl, ite_true, h1, ite_false]
        have hsub : P₁.m + 1 - P₁.m = 1 := by omega
        have hend : P₁.pts P₁.m = P₂.pts 0 := P₁.end_eq.trans P₂.start_eq.symm
        rw [hsub, hend]
        exact P₂.mono 0 P₂.hm
      · simp only [h0, h1, ite_false]
        have hsub : k + 1 - P₁.m = (k - P₁.m) + 1 := by omega
        rw [hsub]
        exact P₂.mono (k - P₁.m) (by omega)

/-- Concatenating two tagged partitions. -/
def concatTagged {a t b : R} (P₁ : TaggedPartition R a t) (P₂ : TaggedPartition R t b) :
    TaggedPartition R a b where
  toPartition := concatPart P₁.toPartition P₂.toPartition
  tags := fun k => if k < P₁.m then P₁.tags k else P₂.tags (k - P₁.m)
  tag_ge := by
    intro k hk
    show F.le ((concatPart P₁.toPartition P₂.toPartition).pts k) _
    unfold concatPart
    by_cases h : k < P₁.m
    · have hle : k ≤ P₁.m := by omega
      simp only [h, hle, ite_true]
      exact P₁.tag_ge k h
    · by_cases heq : k = P₁.m
      · subst heq
        simp only [h, ite_false, Nat.le_refl, ite_true, Nat.sub_self]
        have hend : P₁.pts P₁.m = P₂.pts 0 := P₁.end_eq.trans P₂.start_eq.symm
        rw [hend]
        exact P₂.tag_ge 0 P₂.hm
      · have hnotle : ¬ (k ≤ P₁.m) := by omega
        have hk2 : k - P₁.m < P₂.m := by
          have : k < P₁.m + P₂.m := hk; omega
        simp only [h, hnotle, ite_false]
        exact P₂.tag_ge (k - P₁.m) hk2
  tag_le := by
    intro k hk
    show F.le _ ((concatPart P₁.toPartition P₂.toPartition).pts (k + 1))
    unfold concatPart
    by_cases h : k < P₁.m
    · have hle : k + 1 ≤ P₁.m := by omega
      simp only [h, hle, ite_true]
      exact P₁.tag_le k h
    · have hnotle : ¬ (k + 1 ≤ P₁.m) := by omega
      have hk2 : k - P₁.m < P₂.m := by
        have : k < P₁.m + P₂.m := hk; omega
      simp only [h, hnotle, ite_false]
      have hsub : k + 1 - P₁.m = (k - P₁.m) + 1 := by omega
      rw [hsub]
      exact P₂.tag_le (k - P₁.m) hk2

theorem sumR_add_index (m₁ m₂ : Nat) (f : Nat → R) :
    sumR (m₁ + m₂) f = F.add (sumR m₁ f) (sumR m₂ (fun k => f (m₁ + k))) := by
  induction m₂ with
  | zero => simp [sumR, add_zeroR]
  | succ m₂ ih =>
    rw [Nat.add_succ, sumR, ih, sumR, F.add_assoc]

theorem sumR_congr {n : Nat} {f g : Nat → R} (h : ∀ k, k < n → f k = g k) :
    sumR n f = sumR n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumR]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem partVar_concat (p : R → R) {a t b : R} (P₁ : Partition R a t) (P₂ : Partition R t b) :
    partVar p (concatPart P₁ P₂) = F.add (partVar p P₁) (partVar p P₂) := by
  unfold partVar
  show sumR (P₁.m + P₂.m) _ = _
  rw [sumR_add_index]
  congr 1
  · apply sumR_congr
    intro k hk
    unfold concatPart
    have h1 : k ≤ P₁.m := by omega
    have h2 : k + 1 ≤ P₁.m := by omega
    simp only [h1, h2, ite_true]
  · apply sumR_congr
    intro k hk
    unfold concatPart
    have h2 : ¬ (P₁.m + k + 1 ≤ P₁.m) := by omega
    have hsub2 : P₁.m + k + 1 - P₁.m = k + 1 := by omega
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.add_zero, Nat.le_refl, ite_true, h2, ite_false, hsub2, P₁.end_eq, ← P₂.start_eq]
    · have h1 : ¬ (P₁.m + k ≤ P₁.m) := by omega
      have hsub1 : P₁.m + k - P₁.m = k := by omega
      simp only [h1, h2, ite_false, hsub1, hsub2]

theorem rsSum_concat (p f : R → R) {a t b : R}
    (P₁ : TaggedPartition R a t) (P₂ : TaggedPartition R t b) :
    rsSum p f (concatTagged P₁ P₂) = F.add (rsSum p f P₁) (rsSum p f P₂) := by
  unfold rsSum
  show sumR (P₁.m + P₂.m) _ = _
  rw [sumR_add_index]
  congr 1
  · apply sumR_congr
    intro k hk
    unfold concatTagged concatPart
    have h1 : k ≤ P₁.m := by omega
    have h2 : k + 1 ≤ P₁.m := by omega
    simp only [hk, h1, h2, ite_true]
  · apply sumR_congr
    intro k hk
    unfold concatTagged concatPart
    have hnotlt : ¬ (P₁.m + k < P₁.m) := by omega
    have h2 : ¬ (P₁.m + k + 1 ≤ P₁.m) := by omega
    have hsub1 : P₁.m + k - P₁.m = k := by omega
    have hsub2 : P₁.m + k + 1 - P₁.m = k + 1 := by omega
    by_cases hk0 : k = 0
    · subst hk0
      have hend : P₁.pts P₁.m = P₂.pts 0 := P₁.end_eq.trans P₂.start_eq.symm
      have hnotlt0 : ¬ (P₁.m < P₁.m) := by omega
      have h20 : ¬ (P₁.m + 1 ≤ P₁.m) := by omega
      have hsub0 : P₁.m + 1 - P₁.m = 1 := by omega
      simp only [Nat.add_zero, hnotlt0, ite_false, Nat.le_refl, ite_true, h20,
        Nat.sub_self, hsub0, hend]
    · have h1 : ¬ (P₁.m + k ≤ P₁.m) := by omega
      simp only [hnotlt, h1, h2, ite_false, hsub1, hsub2]

theorem meshLt_concat {a t b δ : R} {P₁ : Partition R a t} {P₂ : Partition R t b}
    (h1 : MeshLt P₁ δ) (h2 : MeshLt P₂ δ) : MeshLt (concatPart P₁ P₂) δ := by
  intro k hk
  unfold concatPart
  by_cases hlt : k < P₁.m
  · have ha : k ≤ P₁.m := by omega
    have hb : k + 1 ≤ P₁.m := by omega
    simp only [ha, hb, ite_true]
    exact h1 k hlt
  · have hb : ¬ (k + 1 ≤ P₁.m) := by omega
    by_cases heq : k = P₁.m
    · subst heq
      have hsub : P₁.m + 1 - P₁.m = 1 := by omega
      have hend : P₁.pts P₁.m = P₂.pts 0 := P₁.end_eq.trans P₂.start_eq.symm
      simp only [Nat.le_refl, ite_true, hb, ite_false, hsub, hend]
      exact h2 0 P₂.hm
    · have ha : ¬ (k ≤ P₁.m) := by omega
      have hk2 : k - P₁.m < P₂.m := by
        have : k < P₁.m + P₂.m := hk; omega
      have hsub : k + 1 - P₁.m = (k - P₁.m) + 1 := by omega
      simp only [ha, hb, ite_false, hsub]
      exact h2 (k - P₁.m) hk2

/-! ### Main Theorem 1: No Positive Linear Functional or Non-Decreasing Function -/

/-- A positive linear functional on polynomials (covering ALL positive Borel / Stieltjes measures
    on `[0, φ]` or `ℝ`, including discontinuous functions with arbitrary atoms). -/
structure PositivePolyFunctional (R : Type) [F : ArchOrderedField R] where
  eval : (Nat → R) → Nat → R -- `eval c d` evaluates the functional on `∑_{k=0}^{d-1} c_k x^k`
  linear : ∀ c d, eval c d = sumR d (fun k => F.mul (c k) (eval (fun j => if j = k then F.one else F.zero) (k + 1)))
  pos_sq : ∀ (v : Nat → R) (d : Nat),
    F.le F.zero (sumR d (fun i => sumR d (fun j =>
      F.mul (F.mul (v i) (v j))
            (eval (fun k => if k = i + j then F.one else F.zero) (i + j + 1)))))

/-- **Main Theorem 1A (No Positive Measure / Positive Linear Functional)**:
    There is NO positive linear functional `I` on polynomials (in particular, no positive Borel
    measure on `[0, φ]` or `ℝ`, even with atoms) whose moments `I(x^L)` equal the Stern
    diatomic moments `μ_L` for `0 ≤ L ≤ 12`. -/
theorem no_positive_linear_functional_for_stern_moments
    (I : PositivePolyFunctional R) {μ : Nat → R}
    (hμ : ∀ L, L ≤ 12 → IsSternMoment R L (μ L))
    (hmom : ∀ L, L ≤ 12 → I.eval (fun k => if k = L then F.one else F.zero) (L + 1) = μ L) :
    False := by
  have hneg := stern_hankel_quadratic_form_neg hμ
  have hpos := I.pos_sq (fun i => ofIntR (vCoeff i)) 7
  have heq :
      sumR 7 (fun i => sumR 7 (fun j =>
        F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j)))
              (I.eval (fun k => if k = i + j then F.one else F.zero) (i + j + 1)))) =
      sumR 7 (fun i => sumR 7 (fun j =>
        F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j))) (μ (i + j)))) := by
    apply sumR_congr; intro i hi
    apply sumR_congr; intro j hj
    rw [hmom (i + j) (by omega)]
  rw [heq] at hpos
  exact not_lt_of_leR hpos hneg

/-- **Main Theorem 1B (No Non-Decreasing Riemann–Stieltjes Function on `[0, φ]`)**:
    There is NO non-decreasing function `p : R → R` on `[0, φ]` (even discontinuous, with arbitrary
    jumps) whose Riemann–Stieltjes moments `∫_0^φ x^L dp(x)` equal `μ_L` for `0 ≤ L ≤ 12`. -/
theorem no_nondecreasing_rs_function_for_stern_moments
    {φ : R} (hφpos : F.lt F.zero φ) (p : R → R)
    (hmono : ∀ x y, F.le F.zero x → F.le x y → F.le y φ → F.le (p x) (p y))
    {μ : Nat → R} (hμ : ∀ L, L ≤ 12 → IsSternMoment R L (μ L))
    (hmom : ∀ L, L ≤ 12 → HasRSIntegral p (fun x => powR x L) F.zero φ (μ L)) :
    False := by
  -- Let Q_val = ∑_{i=0}^6 ∑_{j=0}^6 v_i v_j μ_{i+j} < 0
  let Qval := sumR 7 (fun i => sumR 7 (fun j =>
    F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j))) (μ (i + j))))
  have hQneg : F.lt Qval F.zero := stern_hankel_quadratic_form_neg hμ
  -- Choose ε > 0 so small that (∑ |v_i v_j|) * ε < -Qval
  let Scoef : Nat := sumNat 7 (fun i => sumNat 7 (fun j => (vCoeff i * vCoeff j).natAbs))
  have hSpos : 0 < Scoef := by decide
  let ε := divR (F.neg Qval) (F.mul (ofNatR 2) (ofNatR Scoef))
  have hεpos : F.lt F.zero ε := by
    have hnq : F.lt F.zero (F.neg Qval) := by
      have h := sub_posR hQneg; unfold subR at h; rw [F.zero_add] at h; exact h
    exact mul_posR hnq (inv_posR (mul_posR (ofNatR_pos (by decide)) (ofNatR_pos hSpos)))
  -- Obtain a common mesh bound δ > 0 for all L = 0..12
  have hcommon : ∀ n, n ≤ 13 → ∃ δ : R, F.lt F.zero δ ∧
      ∀ L, L < n → ∀ P : TaggedPartition R F.zero φ, MeshLt P.toPartition δ →
        F.lt (absR (subR (rsSum p (fun x => powR x L) P) (μ L))) ε := by
    intro n
    induction n with
    | zero =>
      intro _; exact ⟨F.one, zero_lt_oneR, fun _ h => by omega⟩
    | succ n ih =>
      intro hn
      rcases ih (by omega) with ⟨δ₁, hδ₁pos, hδ₁⟩
      rcases hmom n (by omega) ε hεpos with ⟨δ₂, hδ₂pos, hδ₂⟩
      rcases F.le_total δ₁ δ₂ with hle | hle
      · refine ⟨δ₁, hδ₁pos, fun L hL P hmesh => ?_⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hL) with
        | inl hlt => exact hδ₁ L hlt P hmesh
        | inr heq =>
          subst heq
          exact hδ₂ P (fun k hk => lt_of_lt_of_leR (hmesh k hk) hle)
      · refine ⟨δ₂, hδ₂pos, fun L hL P hmesh => ?_⟩
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hL) with
        | inl hlt => exact hδ₁ L hlt P (fun k hk => lt_of_lt_of_leR (hmesh k hk) hle)
        | inr heq => subst heq; exact hδ₂ P hmesh
  rcases hcommon 13 (Nat.le_refl 13) with ⟨δ, hδpos, hδ⟩
  rcases exists_uniform_partition hφpos hδpos with ⟨P, hmesh⟩
  -- Define P_sum = ∑_{i=0}^6 ∑_{j=0}^6 v_i v_j rsSum(x^{i+j}, P)
  let Psum := sumR 7 (fun i => sumR 7 (fun j =>
    F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j)))
          (rsSum p (fun x => powR x (i + j)) P)))
  -- Step 1: Psum ≥ 0 because Psum = rsSum p (fun x => (∑ v_i x^i)^2) P and p is non-decreasing!
  have hPsum_nonneg : F.le F.zero Psum := by
    -- Rewrite Psum as ∑_{k=0}^{P.m - 1} (∑ v_i ξ_k^i)^2 * (p(t_{k+1}) - p(t_k))
    have hcomm : ∀ (m n : Nat) (g : Nat → Nat → R),
        sumR m (fun i => sumR n (fun j => g i j)) =
        sumR n (fun j => sumR m (fun i => g i j)) := by
      intro m n g
      induction m with
      | zero =>
        simp only [sumR]
        induction n with | zero => rfl | succ n ihn => simp only [sumR, ← ihn, F.zero_add]
      | succ m ihm =>
        simp only [sumR, ihm, sumR_add]
    have hrew : Psum = sumR P.m (fun k =>
        F.mul (F.mul (sumR 7 (fun i => F.mul (ofIntR (vCoeff i)) (powR (P.tags k) i)))
                     (sumR 7 (fun j => F.mul (ofIntR (vCoeff j)) (powR (P.tags k) j))))
              (subR (p (P.pts (k + 1))) (p (P.pts k)))) := by
      -- Pull sumR P.m out of sumR 7 and sumR 7
      have h1 : Psum = sumR 7 (fun i => sumR 7 (fun j => sumR P.m (fun k =>
          F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j)))
                (F.mul (powR (P.tags k) (i + j)) (subR (p (P.pts (k + 1))) (p (P.pts k))))))) := by
        apply sumR_congr; intro i _
        apply sumR_congr; intro j _
        unfold rsSum
        rw [← sumR_mul_left]
      rw [h1]
      -- Swap outer sumR 7 (j) with sumR P.m (k)
      have h2 : sumR 7 (fun i => sumR 7 (fun j => sumR P.m (fun k =>
          F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j)))
                (F.mul (powR (P.tags k) (i + j)) (subR (p (P.pts (k + 1))) (p (P.pts k))))))) =
          sumR P.m (fun k => sumR 7 (fun i => sumR 7 (fun j =>
            F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j)))
                  (F.mul (powR (P.tags k) (i + j)) (subR (p (P.pts (k + 1))) (p (P.pts k))))))) := by
        calc sumR 7 (fun i => sumR 7 (fun j => sumR P.m (fun k =>
                F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j)))
                      (F.mul (powR (P.tags k) (i + j)) (subR (p (P.pts (k + 1))) (p (P.pts k)))))))
            = sumR 7 (fun i => sumR P.m (fun k => sumR 7 (fun j =>
                F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j)))
                      (F.mul (powR (P.tags k) (i + j)) (subR (p (P.pts (k + 1))) (p (P.pts k))))))) := by
              apply sumR_congr; intro i _; rw [hcomm]
          _ = sumR P.m (fun k => sumR 7 (fun i => sumR 7 (fun j =>
                F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j)))
                      (F.mul (powR (P.tags k) (i + j)) (subR (p (P.pts (k + 1))) (p (P.pts k))))))) := by
              rw [hcomm]
      rw [h2]
      apply sumR_congr; intro k _
      rw [← sumR_mul_right, ← sumR_mul_right]
      apply sumR_congr; intro i _
      rw [← sumR_mul_left, ← sumR_mul_right]
      apply sumR_congr; intro j _
      rw [pow_addR]
      generalize ofIntR (vCoeff i) (R := R) = A
      generalize ofIntR (vCoeff j) (R := R) = B
      generalize powR (P.tags k) i = X
      generalize powR (P.tags k) j = Y
      generalize subR (p (P.pts (k + 1))) (p (P.pts k)) = Dp
      calc F.mul (F.mul A B) (F.mul (F.mul X Y) Dp)
          = F.mul (F.mul (F.mul A B) (F.mul X Y)) Dp := (F.mul_assoc _ _ _).symm
        _ = F.mul (F.mul (F.mul A X) (F.mul B Y)) Dp := by
            congr 1
            rw [F.mul_assoc A B, ← F.mul_assoc B X Y, F.mul_comm B X,
                F.mul_assoc X B Y, ← F.mul_assoc A X]
    rw [hrew]
    -- Every term in sumR P.m is ≥ 0!
    have hpts_bounds : ∀ k, k ≤ P.m → F.le F.zero (P.pts k) ∧ F.le (P.pts k) φ := by
      intro k hk
      constructor
      · induction k with
        | zero => rw [P.start_eq]; exact F.le_refl _
        | succ k ih => exact F.le_trans _ _ _ (ih (by omega)) (P.mono k (by omega))
      · have hrev : ∀ d k, k + d = P.m → F.le (P.pts k) φ := by
          intro d
          induction d with
          | zero => intro k heq; simp only [Nat.add_zero] at heq; rw [heq, P.end_eq]; exact F.le_refl _
          | succ d ihd =>
            intro k heq
            exact F.le_trans _ _ _ (P.mono k (by omega)) (ihd (k + 1) (by omega))
        exact hrev (P.m - k) k (by omega)
    have hsum_nn : ∀ n, n ≤ P.m → F.le F.zero (sumR n (fun k =>
        F.mul (F.mul (sumR 7 (fun i => F.mul (ofIntR (vCoeff i)) (powR (P.tags k) i)))
                     (sumR 7 (fun j => F.mul (ofIntR (vCoeff j)) (powR (P.tags k) j))))
              (subR (p (P.pts (k + 1))) (p (P.pts k))))) := by
      intro n
      induction n with
      | zero => intro _; exact F.le_refl _
      | succ n ihn =>
        intro hn
        simp only [sumR]
        have h1 := ihn (by omega)
        have h2 : F.le F.zero (F.mul
            (F.mul (sumR 7 (fun i => F.mul (ofIntR (vCoeff i)) (powR (P.tags n) i)))
                   (sumR 7 (fun j => F.mul (ofIntR (vCoeff j)) (powR (P.tags n) j))))
            (subR (p (P.pts (n + 1))) (p (P.pts n)))) := by
          apply F.mul_nonneg
          · exact sq_nonnegR _
          · exact sub_nonnegR (hmono _ _ (hpts_bounds n (by omega)).1 (P.mono n (by omega))
                                         (hpts_bounds (n + 1) (by omega)).2)
        have h3 := add_le_addR h1 h2
        rw [F.zero_add] at h3; exact h3
    exact hsum_nn P.m (Nat.le_refl _)
  -- Step 2: |Psum - Qval| ≤ Scoef * ε = (-Qval) / 2 < -Qval, so Psum < 0!
  have hdiff : F.le (absR (subR Psum Qval)) (F.mul (ofNatR Scoef) ε) := by
    have hsub_eq : subR Psum Qval = sumR 7 (fun i => sumR 7 (fun j =>
        F.mul (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j)))
              (subR (rsSum p (fun x => powR x (i + j)) P) (μ (i + j))))) := by
      have hneg_sum : ∀ n (g : Nat → R), F.neg (sumR n g) = sumR n (fun k => F.neg (g k)) := by
        intro n g
        induction n with
        | zero => exact neg_zeroR
        | succ n ihn => simp only [sumR, neg_addR, ihn]
      unfold subR
      rw [hneg_sum, ← sumR_add]
      apply sumR_congr; intro i _
      rw [hneg_sum, ← sumR_add]
      apply sumR_congr; intro j _
      rw [← mul_negR, ← F.left_distrib]
    rw [hsub_eq]
    have hScoefR : ofNatR Scoef = sumR 7 (fun i => sumR 7 (fun j =>
        absR (F.mul (ofIntR (vCoeff i)) (ofIntR (vCoeff j) : R)))) := by
      have hnatAbs : ∀ a : Int, (ofNatR a.natAbs : R) = absR (ofIntR a) := by
        intro a
        cases a with
        | ofNat n =>
          simp only [Int.natAbs, ofIntR]
          exact (absR_of_nonneg (ofNatR_nonneg n)).symm
        | negSucc n =>
          simp only [Int.natAbs, ofIntR]
          have hp : F.le (F.zero : R) (ofNatR (n + 1)) := ofNatR_nonneg (n + 1)
          apply F.le_antisymm
          · have h := neg_le_absR (F.neg (ofNatR (n + 1) : R)); rw [neg_negR] at h; exact h
          · rw [absR_le_iff]; exact ⟨F.le_refl _, F.le_trans _ _ _ (by have := neg_le_negR hp; rw [neg_zeroR] at this; exact this) hp⟩
      have hsumNat_ofNat : ∀ m (g : Nat → Nat), (ofNatR (sumNat m g) : R) = sumR m (fun k => ofNatR (g k)) := by
        intro m g
        induction m with | zero => rfl | succ m ihm => simp [sumNat, sumR, ofNatR_add, ihm]
      unfold Scoef
      rw [hsumNat_ofNat]
      apply sumR_congr; intro i _
      rw [hsumNat_ofNat]
      apply sumR_congr; intro j _
      rw [hnatAbs, ofIntR_mul]
    rw [hScoefR, ← sumR_mul_right]
    apply F.le_trans _ _ _ (absR_sumR 7 _)
    apply sumR_le_sumR; intro i hi
    rw [← sumR_mul_right]
    apply F.le_trans _ _ _ (absR_sumR 7 _)
    apply sumR_le_sumR; intro j hj
    rw [absR_mul]
    exact mul_le_mul_of_nonneg_leftR (le_of_ltR (hδ (i + j) (by omega) P hmesh)) (absR_nonneg _)
  -- Since Psum ≥ 0 and Qval < 0, subR Psum Qval ≥ -Qval, contradicting ≤ (-Qval)/2!
  have hge : F.le (F.neg Qval) (absR (subR Psum Qval)) := by
    have h1 := add_le_add_rightR hPsum_nonneg (F.neg Qval)
    rw [F.zero_add] at h1
    exact F.le_trans _ _ _ h1 (le_absR _)
  have hle_half : F.mul (ofNatR Scoef) ε = divR (F.neg Qval) (ofNatR 2) := by
    show F.mul (ofNatR Scoef) (F.mul (F.neg Qval) (F.inv (F.mul (ofNatR 2) (ofNatR Scoef)))) =
         F.mul (F.neg Qval) (F.inv (ofNatR 2))
    have h2ne : (ofNatR 2 : R) ≠ F.zero := (ne_of_ltR (ofNatR_pos (by decide))).symm
    have hSne : (ofNatR Scoef : R) ≠ F.zero := (ne_of_ltR (ofNatR_pos hSpos)).symm
    have hinv_mul : F.inv (F.mul (ofNatR 2 : R) (ofNatR Scoef)) =
                    F.mul (F.inv (ofNatR 2)) (F.inv (ofNatR Scoef)) := by
      have hne : F.mul (ofNatR 2 : R) (ofNatR Scoef) ≠ F.zero :=
        (ne_of_ltR (mul_posR (ofNatR_pos (by decide)) (ofNatR_pos hSpos))).symm
      have hprod : F.mul (F.mul (ofNatR 2 : R) (ofNatR Scoef))
                         (F.mul (F.inv (ofNatR 2)) (F.inv (ofNatR Scoef))) = F.one := by
        rw [F.mul_assoc (ofNatR 2), ← F.mul_assoc (ofNatR Scoef) (F.inv (ofNatR 2)),
            F.mul_comm (ofNatR Scoef) (F.inv (ofNatR 2)), F.mul_assoc (F.inv (ofNatR 2)),
            F.mul_inv_cancel _ hSne, mul_oneR, F.mul_inv_cancel _ h2ne]
      calc F.inv (F.mul (ofNatR 2 : R) (ofNatR Scoef))
          = F.mul (F.inv (F.mul (ofNatR 2 : R) (ofNatR Scoef))) F.one := (mul_oneR _).symm
        _ = F.mul (F.inv (F.mul (ofNatR 2 : R) (ofNatR Scoef)))
                  (F.mul (F.mul (ofNatR 2 : R) (ofNatR Scoef))
                         (F.mul (F.inv (ofNatR 2)) (F.inv (ofNatR Scoef)))) := by rw [hprod]
        _ = F.mul (F.inv (ofNatR 2)) (F.inv (ofNatR Scoef)) := by
            rw [← F.mul_assoc, F.mul_comm (F.inv _) _, F.mul_inv_cancel _ hne, F.one_mul]
    rw [hinv_mul]
    calc F.mul (ofNatR Scoef) (F.mul (F.neg Qval) (F.mul (F.inv (ofNatR 2)) (F.inv (ofNatR Scoef))))
        = F.mul (ofNatR Scoef) (F.mul (F.inv (ofNatR Scoef)) (F.mul (F.neg Qval) (F.inv (ofNatR 2)))) := by
          congr 1
          rw [F.mul_comm (F.inv (ofNatR 2)) (F.inv (ofNatR Scoef)), ← F.mul_assoc,
              F.mul_comm (F.neg Qval) (F.inv (ofNatR Scoef)), F.mul_assoc]
      _ = F.mul (F.mul (ofNatR Scoef) (F.inv (ofNatR Scoef))) (F.mul (F.neg Qval) (F.inv (ofNatR 2))) :=
          (F.mul_assoc _ _ _).symm
      _ = F.mul (F.neg Qval) (F.inv (ofNatR 2)) := by
          rw [F.mul_inv_cancel _ hSne, F.one_mul]
  have hcontra := F.le_trans _ _ _ hge (by rw [hle_half] at hdiff; exact hdiff)
  have h2ne : (ofNatR 2 : R) ≠ F.zero := (ne_of_ltR (ofNatR_pos (by decide))).symm
  have h2mul := mul_le_mul_of_nonneg_rightR hcontra (le_of_ltR (ofNatR_pos (by decide : 0 < 2)))
  have hrhs2 : F.mul (divR (F.neg Qval) (ofNatR 2)) (ofNatR 2) = F.neg Qval := by
    show F.mul (F.mul (F.neg Qval) (F.inv (ofNatR 2))) (ofNatR 2) = _
    rw [F.mul_assoc, F.mul_comm (F.inv _) _, F.mul_inv_cancel _ h2ne, mul_oneR]
  rw [hrhs2] at h2mul
  have h2eq : ofNatR 2 = F.add (F.one : R) F.one := by simp [ofNatR, F.zero_add]
  rw [h2eq, F.left_distrib, mul_oneR] at h2mul
  have hnq_le0 : F.le (F.neg Qval) F.zero := by
    have h := add_le_add_rightR h2mul (F.neg (F.neg Qval))
    rw [F.add_assoc, F.add_neg_cancel, add_zeroR] at h
    exact h
  have hnq_pos : F.lt F.zero (F.neg Qval) := by
    have h := sub_posR hQneg; unfold subR at h; rw [F.zero_add] at h; exact h
  exact not_lt_of_leR hnq_le0 hnq_pos

/-! ### Main Theorem 2: No Continuous Function of Bounded Variation (or Analytic / C¹ Function) -/

/-- If `p` has total variation `V` on `[0, φ]` and is continuous at `φ`, then for every `η > 0`,
    there exists `t ∈ (0, φ)` such that every partition of `[t, φ]` has variation `≤ η`. -/
theorem tail_variation_small {φ V η : R} (hφpos : F.lt F.zero φ)
    (p : R → R) (hTV : HasTotalVariation p F.zero φ V) (hcont : ContinuousAtR p φ)
    (hη : F.lt F.zero η) :
    ∃ t : R, F.lt F.zero t ∧ F.lt t φ ∧
      ∀ P₂ : Partition R t φ, F.le (partVar p P₂) η := by
  have h2pos : F.lt (F.zero : R) (ofNatR 2) := ofNatR_pos (by decide)
  have h2ne : (ofNatR 2 : R) ≠ F.zero := (ne_of_ltR h2pos).symm
  let η2 := divR η (ofNatR 2)
  have hη2pos : F.lt F.zero η2 := mul_posR hη (inv_posR h2pos)
  have hη2_add : F.add η2 η2 = η := by
    show F.add (F.mul η (F.inv (ofNatR 2))) (F.mul η (F.inv (ofNatR 2))) = η
    rw [← right_distribR]
    have h2 : F.add η η = F.mul η (ofNatR 2) := by
      have : ofNatR 2 = F.add (F.one : R) F.one := by simp [ofNatR, F.zero_add]
      rw [this, F.left_distrib, mul_oneR]
    rw [h2, F.mul_assoc, F.mul_inv_cancel _ h2ne, mul_oneR]
  -- Pick a partition P of [0, φ] with partVar p P > V - η/2
  rcases hTV.2 η2 hη2pos with ⟨P, hP⟩
  -- Pick δ > 0 from continuity at φ so |y - φ| < δ → |p(y) - p(φ)| < η/2
  rcases hcont η2 hη2pos with ⟨δ, hδpos, hδ⟩
  -- Find the last index k < P.m such that P.pts k < φ
  -- (Must exist because P.pts 0 = 0 < φ and P.pts P.m = φ)
  have hex_strict : ∃ k, k < P.m ∧ F.lt (P.pts k) φ ∧ P.pts (k + 1) = φ := by
    have haux : ∀ n, n ≤ P.m → P.pts n = φ → ∃ k, k < n ∧ F.lt (P.pts k) φ ∧ P.pts (k + 1) = φ := by
      intro n
      induction n with
      | zero =>
        intro _ h0; rw [P.start_eq] at h0; exact False.elim ((ne_of_ltR hφpos) h0)
      | succ n ihn =>
        intro hn hsn
        rcases lt_or_geR (P.pts n) φ with hlt | hge
        · exact ⟨n, Nat.lt_succ_self n, hlt, hsn⟩
        · have hle : F.le (P.pts n) φ := by
            have hmono := P.mono n (by omega)
            rw [hsn] at hmono; exact hmono
          have heq : P.pts n = φ := F.le_antisymm _ _ hle hge
          rcases ihn (by omega) heq with ⟨k, hk, hlt, hnext⟩
          exact ⟨k, Nat.lt_succ_of_lt hk, hlt, hnext⟩
    exact haux P.m (Nat.le_refl _) P.end_eq
  rcases hex_strict with ⟨k₀, hk₀, hpk₀_lt, hpk₀_next⟩
  -- Choose t ∈ (max(0, P.pts k₀), φ) with φ - t < δ
  -- Specifically, let gap = min(φ - P.pts k₀, δ) / 2, and t = φ - gap!
  let d1 := subR φ (P.pts k₀)
  have hd1pos : F.lt F.zero d1 := sub_posR hpk₀_lt
  let dmin := if Classical.propDecidable (F.le d1 δ) |>.decide then d1 else δ
  have hdmin_pos : F.lt F.zero dmin := by
    unfold dmin; by_cases h : F.le d1 δ <;> simp [h, hd1pos, hδpos]
  have hdmin_le_d1 : F.le dmin d1 := by
    unfold dmin; by_cases h : F.le d1 δ
    · simp [h, F.le_refl]
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]
      exact (F.le_total d1 δ).resolve_left h
  have hdmin_le_δ : F.le dmin δ := by
    unfold dmin; by_cases h : F.le d1 δ
    · simp [h]
    · simp [h, F.le_refl]
  let gap := divR dmin (ofNatR 2)
  have hgap_pos : F.lt F.zero gap := mul_posR hdmin_pos (inv_posR h2pos)
  have hgap_lt_dmin : F.lt gap dmin := by
    have h1 : F.add gap gap = dmin := by
      show F.add (F.mul dmin (F.inv (ofNatR 2))) (F.mul dmin (F.inv (ofNatR 2))) = dmin
      rw [← right_distribR]
      have h2 : F.add dmin dmin = F.mul dmin (ofNatR 2) := by
        have : ofNatR 2 = F.add (F.one : R) F.one := by simp [ofNatR, F.zero_add]
        rw [this, F.left_distrib, mul_oneR]
      rw [h2, F.mul_assoc, F.mul_inv_cancel _ h2ne, mul_oneR]
    rw [← h1]
    have h := F.add_le_add_left F.zero gap gap (le_of_ltR hgap_pos)
    rw [add_zeroR] at h
    rw [F.lt_iff_le_not_le]
    refine ⟨h, fun hle => ?_⟩
    have h2 := F.add_le_add_left _ _ (F.neg gap) hle
    rw [← F.add_assoc, neg_add_cancelR, F.zero_add] at h2
    exact not_lt_of_leR h2 hgap_pos
  let t := subR φ gap
  have ht_lt_φ : F.lt t φ := by
    have h : subR φ t = gap := by
      unfold t subR; rw [neg_addR, neg_negR, F.add_comm (F.neg φ) gap, ← F.add_assoc,
        F.add_comm φ gap, F.add_assoc, F.add_neg_cancel, add_zeroR]
    rw [F.lt_iff_le_not_le]
    refine ⟨le_of_sub_nonnegR (by rw [h]; exact le_of_ltR hgap_pos), fun hle => ?_⟩
    have h1 := sub_nonnegR hle
    have h2 : subR t φ = F.neg gap := by
      unfold t subR; rw [F.add_comm φ (F.neg gap), F.add_assoc, F.add_neg_cancel, add_zeroR]
    rw [h2] at h1
    have h3 := neg_le_negR h1; rw [neg_negR, neg_zeroR] at h3
    exact not_lt_of_leR h3 hgap_pos
  have hpk₀_lt_t : F.lt (P.pts k₀) t := by
    have hgap_lt_d1 : F.lt gap d1 := lt_of_lt_of_leR hgap_lt_dmin hdmin_le_d1
    have h1 := sub_posR hgap_lt_d1
    have h2 : subR d1 gap = subR t (P.pts k₀) := by
      unfold d1 t subR
      rw [F.add_assoc, F.add_comm (F.neg (P.pts k₀)) (F.neg gap), ← F.add_assoc]
    rw [h2] at h1
    rw [F.lt_iff_le_not_le] at h1 ⊢
    refine ⟨le_of_sub_nonnegR h1.1, fun hle => h1.2 ?_⟩
    have h3 := add_le_add_rightR hle (F.neg (P.pts k₀)); rw [F.add_neg_cancel] at h3; exact h3
  have hpk₀_nonneg : F.le F.zero (P.pts k₀) := by
    have haux : ∀ k, k ≤ P.m → F.le F.zero (P.pts k) := by
      intro k
      induction k with
      | zero => intro _; rw [P.start_eq]; exact F.le_refl _
      | succ k ihk => intro hk; exact F.le_trans _ _ _ (ihk (by omega)) (P.mono k (by omega))
    exact haux k₀ (by omega)
  have ht_pos : F.lt F.zero t := lt_of_le_of_ltR hpk₀_nonneg hpk₀_lt_t
  -- Continuity at φ gives |p(t) - p(φ)| < η/2
  have hpt_close : F.lt (absR (subR (p t) (p φ))) η2 := by
    apply hδ t
    have hsub : subR t φ = F.neg gap := by
      unfold t subR; rw [F.add_comm φ (F.neg gap), F.add_assoc, F.add_neg_cancel, add_zeroR]
    rw [hsub]
    have habs : absR (F.neg gap) = gap := by
      apply F.le_antisymm
      · rw [absR_le_iff]; exact ⟨F.le_refl _, F.le_trans _ _ _ (by have := neg_le_negR (le_of_ltR hgap_pos); rw [neg_zeroR] at this; exact this) (le_of_ltR hgap_pos)⟩
      · have h := neg_le_absR (F.neg gap); rw [neg_negR] at h; exact h
    rw [habs]
    exact lt_of_lt_of_leR hgap_lt_dmin hdmin_le_δ
  -- Construct partition P₁ of [0, t] with pts 0..k₀ from P and pt (k₀+1) = t
  let P₁ : Partition R F.zero t := {
    m := k₀ + 1
    hm := Nat.succ_pos k₀
    pts := fun k => if k ≤ k₀ then P.pts k else t
    start_eq := by simp [P.start_eq]
    end_eq := by
      have h : ¬ (k₀ + 1 ≤ k₀) := by omega
      simp [h]
    mono := by
      intro k hk
      by_cases h1 : k + 1 ≤ k₀
      · have h0 : k ≤ k₀ := by omega
        simp only [h0, h1, ite_true]
        exact P.mono k (by omega)
      · have heq : k = k₀ := by omega
        subst heq
        simp only [Nat.le_refl, ite_true, h1, ite_false]
        exact le_of_ltR hpk₀_lt_t
  }
  -- Show partVar p P ≤ partVar p P₁ + |p(φ) - p(t)|
  have hvarP_le : F.le (partVar p P) (F.add (partVar p P₁) (absR (subR (p t) (p φ)))) := by
    -- All terms of partVar p P for k ≥ k₀ + 1 are 0 because P.pts k = φ for k ≥ k₀ + 1!
    have htail0 : ∀ k, k₀ + 1 ≤ k → k ≤ P.m → P.pts k = φ := by
      intro k hk1 hkm
      have hle : F.le φ (P.pts k) := by
        have hstep : ∀ d, k₀ + 1 + d ≤ P.m → F.le φ (P.pts (k₀ + 1 + d)) := by
          intro d
          induction d with
          | zero => intro _; rw [Nat.add_zero, hpk₀_next]; exact F.le_refl _
          | succ d ihd =>
            intro hd
            exact F.le_trans _ _ _ (ihd (by omega)) (P.mono (k₀ + 1 + d) (by omega))
        have heq : k₀ + 1 + (k - (k₀ + 1)) = k := by omega
        rw [← heq]
        exact hstep (k - (k₀ + 1)) (by omega)
      have hge : F.le (P.pts k) φ := by
        have hstep : ∀ d m, m + d = P.m → F.le (P.pts m) φ := by
          intro d
          induction d with
          | zero => intro m heq; simp only [Nat.add_zero] at heq; rw [heq, P.end_eq]; exact F.le_refl _
          | succ d ihd =>
            intro m heq
            exact F.le_trans _ _ _ (P.mono m (by omega)) (ihd (m + 1) (by omega))
        exact hstep (P.m - k) k (by omega)
      exact F.le_antisymm _ _ hge hle
    -- Therefore partVar p P = sumR (k₀ + 1) (terms of P)
    have htrunc : partVar p P = sumR (k₀ + 1) (fun k => absR (subR (p (P.pts (k + 1))) (p (P.pts k)))) := by
      unfold partVar
      have haux : ∀ n, k₀ + 1 ≤ n → n ≤ P.m →
          sumR n (fun k => absR (subR (p (P.pts (k + 1))) (p (P.pts k)))) =
          sumR (k₀ + 1) (fun k => absR (subR (p (P.pts (k + 1))) (p (P.pts k)))) := by
        intro n
        induction n with
        | zero => intro h; omega
        | succ n ihn =>
          intro h1 h2
          by_cases heq : n = k₀
          · subst heq; rfl
          · rw [sumR, ihn (by omega) (by omega)]
            rw [htail0 (n + 1) (by omega) h2, htail0 n (by omega) (by omega),
                sub_selfR, absR_of_nonneg (F.le_refl F.zero), add_zeroR]
      exact haux P.m (by omega) (Nat.le_refl _)
    rw [htrunc]
    unfold partVar
    show F.le (sumR (k₀ + 1) _) (F.add (sumR (k₀ + 1) _) _)
    rw [sumR, sumR, F.add_assoc]
    have hprefix : sumR k₀ (fun k => absR (subR (p (P.pts (k + 1))) (p (P.pts k)))) =
                   sumR k₀ (fun k => absR (subR (p (P₁.pts (k + 1))) (p (P₁.pts k)))) := by
      apply sumR_congr
      intro k hk
      show absR (subR (p (P.pts (k + 1))) (p (P.pts k))) =
           absR (subR (p (if k + 1 ≤ k₀ then P.pts (k + 1) else t))
                      (p (if k ≤ k₀ then P.pts k else t)))
      have h1 : k + 1 ≤ k₀ := by omega
      have h0 : k ≤ k₀ := by omega
      simp [h1, h0]
    rw [hprefix]
    apply F.add_le_add_left
    -- Last term: |p(φ) - p(P.pts k₀)| ≤ |p(t) - p(P.pts k₀)| + |p(t) - p(φ)|
    rw [hpk₀_next]
    have hP1last : P₁.pts (k₀ + 1) = t ∧ P₁.pts k₀ = P.pts k₀ := by
      constructor
      · show (if k₀ + 1 ≤ k₀ then P.pts (k₀ + 1) else t) = t
        have h : ¬ (k₀ + 1 ≤ k₀) := by omega
        simp [h]
      · show (if k₀ ≤ k₀ then P.pts k₀ else t) = P.pts k₀
        simp
    rw [hP1last.1, hP1last.2]
    have htri : subR (p φ) (p (P.pts k₀)) = F.add (subR (p t) (p (P.pts k₀))) (subR (p φ) (p t)) := by
      unfold subR
      rw [F.add_comm (p t) (F.neg (p (P.pts k₀))), F.add_assoc,
          F.add_comm (p φ) (F.neg (p t)), ← F.add_assoc (p t), F.add_neg_cancel, F.zero_add,
          F.add_comm]
    rw [htri, absR_sub_comm (p t) (p φ)]
    exact absR_add _ _
  -- Hence V - η < partVar p P₁
  have hP1_gt : F.lt (subR V η) (partVar p P₁) := by
    have h1 := lt_of_lt_of_leR hP hvarP_le
    -- V - η/2 < partVar p P₁ + |p(t) - p(φ)| < partVar p P₁ + η/2
    have h2 : F.lt (F.add (partVar p P₁) (absR (subR (p t) (p φ)))) (F.add (partVar p P₁) η2) := by
      have h := sub_posR hpt_close
      have heq : subR (F.add (partVar p P₁) η2) (F.add (partVar p P₁) (absR (subR (p t) (p φ)))) =
                 subR η2 (absR (subR (p t) (p φ))) := by
        unfold subR
        rw [neg_addR, F.add_comm (partVar p P₁) η2, F.add_assoc η2,
            ← F.add_assoc (partVar p P₁), F.add_neg_cancel, F.zero_add]
      rw [F.lt_iff_le_not_le] at h ⊢
      refine ⟨le_of_sub_nonnegR (by rw [heq]; exact h.1), fun hle => h.2 ?_⟩
      have h3 := add_le_add_rightR hle (F.neg (F.add (partVar p P₁) (absR (subR (p t) (p φ)))))
      rw [F.add_neg_cancel] at h3; rw [← heq]; exact h3
    have h3 := lt_transR h1 h2
    -- Subtract η2 from both sides
    have h4 := sub_posR h3
    have heq : subR (F.add (partVar p P₁) η2) (subR V η2) = subR (partVar p P₁) (subR V η) := by
      unfold subR
      rw [neg_addR, neg_negR, neg_addR, neg_negR, ← hη2_add, F.add_assoc,
          F.add_comm η2 (F.add (F.neg V) η2), F.add_assoc (F.neg V) η2 η2,
          ← F.add_assoc (partVar p P₁)]
    rw [heq] at h4
    rw [F.lt_iff_le_not_le] at h4 ⊢
    refine ⟨le_of_sub_nonnegR h4.1, fun hle => h4.2 ?_⟩
    have h5 := add_le_add_rightR hle (F.neg (subR V η)); rw [F.add_neg_cancel] at h5; exact h5
  -- Now for ANY partition P₂ of [t, φ], partVar P₁ + partVar P₂ = partVar (concat P₁ P₂) ≤ V!
  refine ⟨t, ht_pos, ht_lt_φ, fun P₂ => ?_⟩
  have htot := hTV.1 (concatPart P₁ P₂)
  rw [partVar_concat] at htot
  -- V - η < partVar P₁ and partVar P₁ + partVar P₂ ≤ V implies partVar P₂ ≤ η!
  have h1 := add_le_add_rightR (le_of_ltR hP1_gt) (partVar p P₂)
  have h2 := F.le_trans _ _ _ h1 htot
  have h3 := F.add_le_add_left _ _ (F.neg V) h2
  rw [← F.add_assoc, subR, ← F.add_assoc, neg_add_cancelR, F.zero_add] at h3
  have h4 := F.add_le_add_left _ _ η h3
  rw [← F.add_assoc, F.add_neg_cancel, F.zero_add, add_zeroR] at h4
  exact h4

/-- **Main Theorem 2 (No Continuous Function of Bounded Variation — and No Analytic Function)**:
    There is NO function `p : R → R` of bounded variation on `[0, φ]` that is continuous at `φ`
    (in particular, NO continuous function of bounded variation and NO `C¹` / analytic function
    on `[0, φ]`) whose Riemann–Stieltjes moments `∫_0^φ x^L dp(x)` equal `μ_L` for all `L ≥ 0`. -/
theorem no_continuous_bv_function_for_stern_moments
    {φ V : R} (hφpos : F.lt F.zero φ) (hφeq : F.mul φ φ = F.add φ F.one)
    (p : R → R) (hTV : HasTotalVariation p F.zero φ V) (hcont : ContinuousAtR p φ)
    {μ : Nat → R} (hμ : ∀ L, IsSternMoment R L (μ L))
    (hmom : ∀ L, HasRSIntegral p (fun x => powR x L) F.zero φ (μ L)) :
    False := by
  have h8pos : F.lt (F.zero : R) (ofNatR 8) := ofNatR_pos (by decide)
  let eighth := divR F.one (ofNatR 8)
  have he8pos : F.lt F.zero eighth := mul_posR zero_lt_oneR (inv_posR h8pos)
  -- Step 1: Pick t ∈ (0, φ) such that every partition of [t, φ] has variation ≤ 1/8
  rcases tail_variation_small hφpos p hTV hcont he8pos with ⟨t, htpos, htlt, htail⟩
  -- Step 2: Note V ≥ 0 (since partVar of any partition is ≥ 0)
  rcases exists_uniform_partition hφpos zero_lt_oneR with ⟨P0, _⟩
  have hVnn : F.le F.zero V := by
    have h1 : F.le F.zero (partVar p P0.toPartition) := by
      unfold partVar
      have haux : ∀ n, F.le F.zero (sumR n (fun k => absR (subR (p (P0.pts (k + 1))) (p (P0.pts k))))) := by
        intro n; induction n with
        | zero => exact F.le_refl _
        | succ n ihn =>
          simp only [sumR]
          have h := add_le_addR ihn (absR_nonneg (subR (p (P0.pts (n + 1))) (p (P0.pts n))))
          rw [F.zero_add] at h; exact h
      exact haux P0.m
    exact F.le_trans _ _ _ h1 (hTV.1 P0.toPartition)
  -- Step 3: Choose L so large that (t / φ)^L * V ≤ 1/8
  have hL_exists : ∃ L : Nat, F.le (F.mul (powR (divR t φ) L) V) eighth := by
    -- Let r = φ / t > 1, x = r - 1 > 0
    let r := divR φ t
    let x := subR r F.one
    have hrt : F.mul r t = φ := by
      show F.mul (F.mul φ (F.inv t)) t = φ
      rw [F.mul_assoc, F.mul_comm (F.inv t) t, F.mul_inv_cancel t (ne_of_ltR htpos).symm, mul_oneR]
    have hr1 : F.lt F.one r := by
      have h := mul_lt_mul_of_pos_rightR htlt (inv_posR htpos)
      rw [F.mul_inv_cancel t (ne_of_ltR htpos).symm] at h; exact h
    have hxpos : F.lt F.zero x := sub_posR hr1
    have h1x : F.add F.one x = r := by
      show F.add F.one (F.add r (F.neg F.one)) = r
      rw [F.add_comm r (F.neg F.one), ← F.add_assoc, F.add_neg_cancel, F.zero_add]
    rcases F.archimedean (divR (F.mul (ofNatR 8) V) x) with ⟨L, hL⟩
    rw [natRec_eq_ofNatR] at hL
    refine ⟨L, ?_⟩
    -- 8 * V < L * x ≤ 1 + L * x ≤ r^L, so (t/φ)^L * V = V / r^L ≤ 1/8
    have h8V : F.le (F.mul (ofNatR 8) V) (powR r L) := by
      have h1 := mul_lt_mul_of_pos_rightR hL hxpos
      have hsimp : F.mul (divR (F.mul (ofNatR 8) V) x) x = F.mul (ofNatR 8) V := by
        show F.mul (F.mul (F.mul (ofNatR 8) V) (F.inv x)) x = _
        rw [F.mul_assoc, F.mul_comm (F.inv x) x, F.mul_inv_cancel x (ne_of_ltR hxpos).symm, mul_oneR]
      rw [hsimp] at h1
      have h2 := bernoulliR (le_of_ltR hxpos) L
      rw [h1x] at h2
      have h3 : F.le (F.mul (ofNatR L) x) (F.add F.one (F.mul (ofNatR L) x)) := by
        have h := add_le_add_rightR (le_of_ltR zero_lt_oneR) (F.mul (ofNatR L) x)
        rw [F.zero_add] at h; exact h
      exact F.le_trans _ _ _ (le_of_ltR h1) (F.le_trans _ _ _ h3 h2)
    have hrinv : F.mul (divR t φ) r = F.one := by
      show F.mul (F.mul t (F.inv φ)) (F.mul φ (F.inv t)) = F.one
      rw [F.mul_assoc t, ← F.mul_assoc (F.inv φ) φ, F.mul_comm (F.inv φ) φ,
          F.mul_inv_cancel φ (ne_of_ltR hφpos).symm, F.one_mul,
          F.mul_inv_cancel t (ne_of_ltR htpos).symm]
    have hpow_inv : F.mul (powR (divR t φ) L) (powR r L) = F.one := by
      rw [← pow_mulR, hrinv, one_powR]
    have h1 : F.le (F.mul (powR (divR t φ) L) (F.mul (ofNatR 8) V))
                   (F.mul (powR (divR t φ) L) (powR r L)) :=
      mul_le_mul_of_nonneg_leftR h8V (pow_nonnegR (le_of_ltR (mul_posR htpos (inv_posR hφpos))) L)
    rw [hpow_inv] at h1
    have h2 := mul_le_mul_of_nonneg_rightR h1 (le_of_ltR (inv_posR h8pos))
    have hlhs : F.mul (F.mul (powR (divR t φ) L) (F.mul (ofNatR 8) V)) (F.inv (ofNatR 8)) =
                F.mul (powR (divR t φ) L) V := by
      rw [F.mul_assoc, F.mul_assoc, F.mul_comm V (F.inv (ofNatR 8)),
          ← F.mul_assoc (ofNatR 8), F.mul_inv_cancel _ (ne_of_ltR h8pos).symm, F.one_mul]
    rw [hlhs] at h2
    exact h2
  rcases hL_exists with ⟨L, hL⟩
  -- Step 4: For this L, take ε = φ^L / 8 > 0 in HasRSIntegral p (x^L) 0 φ (μ L)
  have hφLpos : F.lt F.zero (powR φ L) := pow_posR hφpos L
  let ε := F.mul (powR φ L) eighth
  have hεpos : F.lt F.zero ε := mul_posR hφLpos he8pos
  rcases hmom L ε hεpos with ⟨δ, hδpos, hδ⟩
  -- Build a tagged partition P = concat P₁ P₂ of [0, φ] through t with mesh < δ
  rcases exists_uniform_partition htpos hδpos with ⟨P₁, hmesh₁⟩
  rcases exists_uniform_partition htlt hδpos with ⟨P₂, hmesh₂⟩
  let P := concatTagged P₁ P₂
  have hmeshP : MeshLt P.toPartition δ := meshLt_concat hmesh₁ hmesh₂
  have hclose := hδ P hmeshP
  -- Bound |rsSum p (x^L) P₁| ≤ t^L * V and |rsSum p (x^L) P₂| ≤ φ^L * (1/8)
  have hbound₁ : F.le (absR (rsSum p (fun x => powR x L) P₁)) (F.mul (powR t L) V) := by
    unfold rsSum
    apply F.le_trans _ _ _ (absR_sumR P₁.m _)
    have h1 : F.le (sumR P₁.m (fun k => absR (F.mul (powR (P₁.tags k) L) (subR (p (P₁.pts (k + 1))) (p (P₁.pts k))))))
                   (sumR P₁.m (fun k => F.mul (powR t L) (absR (subR (p (P₁.pts (k + 1))) (p (P₁.pts k)))))) := by
      apply sumR_le_sumR; intro k hk
      rw [absR_mul]
      -- 0 ≤ P₁.tags k ≤ t
      have htag_nn : F.le F.zero (P₁.tags k) := by
        have hpts_nn : ∀ n, n ≤ P₁.m → F.le F.zero (P₁.pts n) := by
          intro n; induction n with
          | zero => intro _; rw [P₁.start_eq]; exact F.le_refl _
          | succ n ihn => intro hn; exact F.le_trans _ _ _ (ihn (by omega)) (P₁.mono n (by omega))
        exact F.le_trans _ _ _ (hpts_nn k (by omega)) (P₁.tag_ge k hk)
      have htag_le : F.le (P₁.tags k) t := by
        have hpts_le : ∀ n, n ≤ P₁.m → F.le (P₁.pts n) t := by
          intro n hn
          have hrev : ∀ d, n + d = P₁.m → F.le (P₁.pts n) t := by
            intro d; induction d generalizing n with
            | zero => intro heq; simp only [Nat.add_zero] at heq; rw [heq, P₁.end_eq]; exact F.le_refl _
            | succ d ihd => intro heq; exact F.le_trans _ _ _ (P₁.mono n (by omega)) (ihd (n + 1) (by omega) (by omega))
          exact hrev (P₁.m - n) (by omega)
        exact F.le_trans _ _ _ (P₁.tag_le k hk) (hpts_le (k + 1) (by omega))
      rw [absR_of_nonneg (pow_nonnegR htag_nn L)]
      exact mul_le_mul_of_nonneg_rightR (pow_le_powR htag_nn htag_le L) (absR_nonneg _)
    rw [sumR_mul_left] at h1
    have hV1 : F.le (partVar p P₁.toPartition) V := by
      have htot := hTV.1 (concatPart P₁.toPartition P₂.toPartition)
      rw [partVar_concat] at htot
      have hP2nn : F.le F.zero (partVar p P₂.toPartition) := by
        unfold partVar
        have haux : ∀ n, F.le F.zero (sumR n (fun k => absR (subR (p (P₂.pts (k + 1))) (p (P₂.pts k))))) := by
          intro n; induction n with | zero => exact F.le_refl _ | succ n ihn =>
            simp only [sumR]
            have h := add_le_addR ihn (absR_nonneg (subR (p (P₂.pts (n + 1))) (p (P₂.pts n))))
            rw [F.zero_add] at h; exact h
        exact haux P₂.m
      have h2 := F.add_le_add_left _ _ (partVar p P₁.toPartition) hP2nn
      rw [add_zeroR] at h2
      exact F.le_trans _ _ _ h2 htot
    exact F.le_trans _ _ _ h1 (mul_le_mul_of_nonneg_leftR hV1 (pow_nonnegR (le_of_ltR htpos) L))
  have hbound₂ : F.le (absR (rsSum p (fun x => powR x L) P₂)) (F.mul (powR φ L) eighth) := by
    unfold rsSum
    apply F.le_trans _ _ _ (absR_sumR P₂.m _)
    have h1 : F.le (sumR P₂.m (fun k => absR (F.mul (powR (P₂.tags k) L) (subR (p (P₂.pts (k + 1))) (p (P₂.pts k))))))
                   (sumR P₂.m (fun k => F.mul (powR φ L) (absR (subR (p (P₂.pts (k + 1))) (p (P₂.pts k)))))) := by
      apply sumR_le_sumR; intro k hk
      rw [absR_mul]
      have htag_nn : F.le F.zero (P₂.tags k) := by
        have hpts_ge : ∀ n, n ≤ P₂.m → F.le t (P₂.pts n) := by
          intro n; induction n with
          | zero => intro _; rw [P₂.start_eq]; exact F.le_refl _
          | succ n ihn => intro hn; exact F.le_trans _ _ _ (ihn (by omega)) (P₂.mono n (by omega))
        exact F.le_trans _ _ _ (le_of_ltR htpos) (F.le_trans _ _ _ (hpts_ge k (by omega)) (P₂.tag_ge k hk))
      have htag_le : F.le (P₂.tags k) φ := by
        have hpts_le : ∀ n, n ≤ P₂.m → F.le (P₂.pts n) φ := by
          intro n hn
          have hrev : ∀ d, n + d = P₂.m → F.le (P₂.pts n) φ := by
            intro d; induction d generalizing n with
            | zero => intro heq; simp only [Nat.add_zero] at heq; rw [heq, P₂.end_eq]; exact F.le_refl _
            | succ d ihd => intro heq; exact F.le_trans _ _ _ (P₂.mono n (by omega)) (ihd (n + 1) (by omega) (by omega))
          exact hrev (P₂.m - n) (by omega)
        exact F.le_trans _ _ _ (P₂.tag_le k hk) (hpts_le (k + 1) (by omega))
      rw [absR_of_nonneg (pow_nonnegR htag_nn L)]
      exact mul_le_mul_of_nonneg_rightR (pow_le_powR htag_nn htag_le L) (absR_nonneg _)
    rw [sumR_mul_left] at h1
    exact F.le_trans _ _ _ h1 (mul_le_mul_of_nonneg_leftR (htail P₂.toPartition) (le_of_ltR hφLpos))
  -- Also t^L * V ≤ φ^L * (1/8) by choice of L!
  have hbound₁' : F.le (absR (rsSum p (fun x => powR x L) P₁)) (F.mul (powR φ L) eighth) := by
    have hmul := mul_le_mul_of_nonneg_leftR hL (le_of_ltR hφLpos)
    have hlhs : F.mul (powR φ L) (F.mul (powR (divR t φ) L) V) = F.mul (powR t L) V := by
      rw [← F.mul_assoc, ← pow_mulR]
      have hsimp : F.mul φ (divR t φ) = t := by
        show F.mul φ (F.mul t (F.inv φ)) = t
        rw [F.mul_comm t _, ← F.mul_assoc, F.mul_inv_cancel φ (ne_of_ltR hφpos).symm, F.one_mul]
      rw [hsimp]
    rw [hlhs] at hmul
    exact F.le_trans _ _ _ hbound₁ hmul
  -- Combine: μ_L ≤ |rsSum P₁| + |rsSum P₂| + |rsSum P - μ_L| < (3/8) * φ^L < (1/2) * φ^L!
  have hμ_le : F.le (μ L) (F.add (absR (rsSum p (fun x => powR x L) P))
                                 (absR (subR (rsSum p (fun x => powR x L) P) (μ L)))) := by
    have heq : μ L = F.add (rsSum p (fun x => powR x L) P)
                           (F.neg (subR (rsSum p (fun x => powR x L) P) (μ L))) := by
      unfold subR; rw [neg_addR, neg_negR, ← F.add_assoc, F.add_neg_cancel, F.zero_add]
    conv => lhs; rw [heq]
    exact add_le_addR (le_absR (rsSum p (fun x => powR x L) P))
                      (neg_le_absR (subR (rsSum p (fun x => powR x L) P) (μ L)))
  have hP_le : F.le (absR (rsSum p (fun x => powR x L) P))
                    (F.add (F.mul (powR φ L) eighth) (F.mul (powR φ L) eighth)) := by
    show F.le (absR (rsSum p (fun x => powR x L) (concatTagged P₁ P₂))) _
    rw [rsSum_concat]
    exact F.le_trans _ _ _ (absR_add _ _) (add_le_addR hbound₁' hbound₂)
  have hμ_lt : F.lt (μ L) (F.add (F.add (F.mul (powR φ L) eighth) (F.mul (powR φ L) eighth))
                                 (F.mul (powR φ L) eighth)) := by
    have h1 := add_le_add_rightR hP_le (absR (subR (rsSum p (fun x => powR x L) P) (μ L)))
    have h2 : F.lt (F.add (F.add (F.mul (powR φ L) eighth) (F.mul (powR φ L) eighth))
                          (absR (subR (rsSum p (fun x => powR x L) P) (μ L))))
                   (F.add (F.add (F.mul (powR φ L) eighth) (F.mul (powR φ L) eighth)) ε) := by
      have h := sub_posR hclose
      let A := F.add (F.mul (powR φ L) eighth) (F.mul (powR φ L) eighth)
      have heq : subR (F.add A ε) (F.add A (absR (subR (rsSum p (fun x => powR x L) P) (μ L)))) =
                 subR ε (absR (subR (rsSum p (fun x => powR x L) P) (μ L))) := by
        unfold subR
        rw [neg_addR, F.add_comm A ε, F.add_assoc ε, ← F.add_assoc A, F.add_neg_cancel, F.zero_add]
      rw [F.lt_iff_le_not_le] at h ⊢
      refine ⟨le_of_sub_nonnegR (by rw [heq]; exact h.1), fun hle => h.2 ?_⟩
      have h3 := add_le_add_rightR hle (F.neg (F.add A (absR (subR (rsSum p (fun x => powR x L) P) (μ L)))))
      rw [F.add_neg_cancel] at h3; rw [← heq]; exact h3
    exact lt_of_le_of_ltR (F.le_trans _ _ _ hμ_le h1) h2
  -- Compare with stern_moment_ge_half_phi_pow: φ^L / 2 ≤ μ L < (3/8) * φ^L!
  have hμ_ge := stern_moment_ge_half_phi_pow hφpos hφeq L (hμ L)
  have hcontra := lt_of_le_of_ltR hμ_ge hμ_lt
  -- Multiply both sides by 8: 4 * φ^L < 3 * φ^L, contradiction!
  have h8mul := mul_lt_mul_of_pos_rightR hcontra h8pos
  have hlhs8 : F.mul (divR (powR φ L) (ofNatR 2)) (ofNatR 8) = F.mul (powR φ L) (ofNatR 4) := by
    have h8 : ofNatR 8 = F.mul (ofNatR 2 : R) (ofNatR 4) := ofNatR_mul 2 4
    show F.mul (F.mul (powR φ L) (F.inv (ofNatR 2))) (ofNatR 8) = _
    rw [h8, F.mul_assoc, ← F.mul_assoc (F.inv (ofNatR 2)), F.mul_comm (F.inv _) (ofNatR 2),
        F.mul_inv_cancel _ (ne_of_ltR (ofNatR_pos (by decide : 0 < 2))).symm, F.one_mul]
  have hrhs8 : F.mul (F.add (F.add (F.mul (powR φ L) eighth) (F.mul (powR φ L) eighth))
                            (F.mul (powR φ L) eighth)) (ofNatR 8) =
               F.mul (powR φ L) (ofNatR 3) := by
    have he8 : F.mul (F.mul (powR φ L) eighth) (ofNatR 8) = powR φ L := by
      show F.mul (F.mul (powR φ L) (F.mul F.one (F.inv (ofNatR 8)))) (ofNatR 8) = _
      rw [F.one_mul, F.mul_assoc, F.mul_comm (F.inv _) _,
          F.mul_inv_cancel _ (ne_of_ltR h8pos).symm, mul_oneR]
    rw [right_distribR, right_distribR, he8]
    have h3 : ofNatR 3 = F.add (F.add (F.one : R) F.one) F.one := by simp [ofNatR, F.zero_add]
    rw [h3, F.left_distrib, F.left_distrib, mul_oneR]
  rw [hlhs8, hrhs8] at h8mul
  have h34 : F.le (F.mul (powR φ L) (ofNatR 3)) (F.mul (powR φ L) (ofNatR 4)) :=
    mul_le_mul_of_nonneg_leftR (ofNatR_le_ofNatR (by decide : 3 ≤ 4)) (le_of_ltR hφLpos)
  exact not_lt_of_leR h34 h8mul

end FieldBasics

end SternMomentsDisproof

#print axioms SternMomentsDisproof.Q_ge_fib_pow
#print axioms SternMomentsDisproof.w_succ
#print axioms SternMomentsDisproof.stern_moment_ge_half_phi_pow
#print axioms SternMomentsDisproof.stern_hankel_quadratic_form_neg
#print axioms SternMomentsDisproof.no_positive_linear_functional_for_stern_moments
#print axioms SternMomentsDisproof.no_nondecreasing_rs_function_for_stern_moments
#print axioms SternMomentsDisproof.no_continuous_bv_function_for_stern_moments
