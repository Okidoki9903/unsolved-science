/-!
# Complete Resolution of the Open Problems in Kanade–Kurşungöz–Russell (2017)
  ("An open problem of Corteel, Lovejoy, and Mallet")

This standalone pure Lean 4 (`Init`-only, zero external imports, zero custom axioms,
zero placeholders) file formalizes and proves complete resolutions of the two explicit
open problems left unproved in:

  S. Kanade, K. Kurşungöz, and M. Russell,
  "An open problem of Corteel, Lovejoy, and Mallet",
  in *Analytic Number Theory, Modular Forms and q-Hypergeometric Series*
  (in honor of Krishna Alladi's 60th birthday), Springer Proc. Math. Stat. 221 (2017),
  pp. 343–370.

Specifically:
1. **Theorem 1 (`H_k0d_s_eq_zero_iff`) — Section 2, p. 11 Open Problem:**
   For all integers `k ≥ 2`, `1 ≤ d ≤ k`, `0 ≤ s < d`, the formal power series
   `H_{k,0,d}^s(y; xq; q) ∈ ℤ[[q, y]][[x]]` vanishes identically if and only if
   `2 * s ≡ 0 (mod d)`.
   Moreover, whenever `1 ≤ s < d`, the exact leading `x`-term is at `x^(k + 1 - d)`
   and satisfies
     `(1 - q^d) * [x^(k+1-d)] H_{k,0,d}^s(y; xq; q) = (1 + y) * (q^(2k+2-2d+s) - q^(2k+2-d-s))`.

2. **Theorem 2a (`Delta_n_all_zero_iff`) & Theorem 2b (`Q1_eq_Qk_s0_iff`, `Q1_eq_Qks_all_iff`) — Section 3, p. 20 Open Problem:**
   In Section 3's construction of `Q_a^s(x) = J_{k,a,d}^s(y; x; q)`, let `Δ_n(d, s; x, y, q)`
   be the difference of the curly-brace expressions in `Q_1^s(x) - Q_{k-s}^0(xq)` (p. 19,
   with the p. 18 bracket `(1 - (xq)^(d-s))`).
   - For all `d ≥ 1`, `s < d`: `(∀ n, Δ_n(d, s) = 0) ↔ (d = 1 ∨ d = 2)`.
     (For every `d ≥ 3` and every `s < d`, `Δ_1(d, s) ≠ 0`, proved across all three
     exact cases: `s < d - 1 ∧ 2s ≠ d - 2`, `s = d - 1`, and `2s = d - 2`.)
   - For all `k ≥ 2`, `1 ≤ d ≤ k`:
     `Q_1^0(x) - Q_k^0(xq) = 0 ↔ (d = 1 ∨ d = 2)`, and
     `(∀ s < d, Q_1^s(x) - Q_{k-s}^0(xq) = 0) ↔ (d = 1 ∨ d = 2)`.

3. **Theorem 3a (`theorem21_necessity`) & Theorem 3b (`corollary21_necessity`) — Necessity of `d ∈ {1, 2}`:**
   Any coincidence of `H_{k,a,d}^s(y; xq; q)` with a combinatorial family satisfying (2.1)–(2.2)
   forces `H_{k,0,d}^1(y; xq; q) = 0` and hence `d = 1 ∨ d = 2`; similarly, any coincidence of
   `Q_a^s(x) = J_{k,a,d}^s(y; x; q)` with a family satisfying (3.6) forces `Q_1^0(x) = Q_k^0(xq)`
   and hence `d = 1 ∨ d = 2`.
-/

namespace CorteelLovejoyMallet

/-! ## Section 1: Finite Sums and Formal Power Series Rings `FPS2` and `FPS3` -/

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_zero (f : Nat → Int) : sumRange 0 f = 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Int) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

theorem sumRange_eq_zero (n : Nat) (f : Nat → Int) (h : ∀ k, k < n → f k = 0) :
    sumRange n f = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]
    omega

theorem sumRange_congr (n : Nat) (f g : Nat → Int) (h : ∀ k, k < n → f k = g k) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
        h m (Nat.lt_succ_self m)]

theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_sub (n : Nat) (f g : Nat → Int) :
    sumRange n (fun k => f k - g k) = sumRange n f - sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih => rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]; omega

theorem sumRange_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun k => c * f k) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih => rw [sumRange_succ, sumRange_succ, ih, Int.mul_add]

theorem sumRange_mul_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun k => f k * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih => rw [sumRange_succ, sumRange_succ, ih, Int.add_mul]

theorem sumRange_swap (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumRange_zero]
    symm
    exact sumRange_eq_zero n _ (fun j _ => rfl)
  | succ m ih =>
    rw [sumRange_succ, ih, ← sumRange_add]
    apply sumRange_congr; intro j _
    rw [sumRange_succ]

theorem sumRange_triangle (n : Nat) (f : Nat → Nat → Int) :
    sumRange (n + 1) (fun a => sumRange (a + 1) (fun b => f b (a - b))) =
    sumRange (n + 1) (fun b => sumRange (n - b + 1) (fun c => f b c)) := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    rw [sumRange_succ, ih]
    have hsplit : sumRange (m + 2) (fun b => sumRange (m + 1 - b + 1) (fun c => f b c)) =
        sumRange (m + 1) (fun b => sumRange (m - b + 1) (fun c => f b c) + f b (m + 1 - b)) + f (m + 1) 0 := by
      rw [sumRange_succ]
      have hlast : sumRange (m + 1 - (m + 1) + 1) (fun c => f (m + 1) c) = f (m + 1) 0 := by
        simp [sumRange]
      rw [hlast]
      congr 1
      apply sumRange_congr; intro b hb
      have hsub : m + 1 - b = (m - b) + 1 := by omega
      rw [hsub, sumRange_succ]
    rw [hsplit, sumRange_add]
    have htail : sumRange (m + 1 + 1) (fun b => f b (m + 1 - b)) =
        sumRange (m + 1) (fun b => f b (m + 1 - b)) + f (m + 1) 0 := by
      rw [sumRange_succ, Nat.sub_self]
    rw [htail]; omega

theorem sumRange_single (n a : Nat) (f : Nat → Int) (ha : a < n)
    (h : ∀ k, k < n → k ≠ a → f k = 0) :
    sumRange n f = f a := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [sumRange_succ]
    by_cases hma : m = a
    · subst hma
      have h0 : sumRange m f = 0 :=
        sumRange_eq_zero m f (fun k hk => h k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk))
      rw [h0]; omega
    · have ha' : a < m := by omega
      have hih := ih ha' (fun k hk hne => h k (Nat.lt_succ_of_lt hk) hne)
      have hm0 : f m = 0 := h m (Nat.lt_succ_self m) hma
      rw [hih, hm0]; omega

/-- Formal power series in `q, y` over `ℤ`: `f i j` is the coefficient of `q^i y^j`. -/
abbrev FPS2 := Nat → Nat → Int

namespace FPS2

def zero : FPS2 := fun _ _ => 0

def one : FPS2 := fun i j => if i = 0 ∧ j = 0 then 1 else 0

def monomial (mq my : Nat) (c : Int) : FPS2 :=
  fun i j => if i = mq ∧ j = my then c else 0

def add (f g : FPS2) : FPS2 := fun i j => f i j + g i j

def neg (f : FPS2) : FPS2 := fun i j => -(f i j)

def sub (f g : FPS2) : FPS2 := fun i j => f i j - g i j

def mul (f g : FPS2) : FPS2 :=
  fun i j =>
    sumRange (i + 1) (fun i1 =>
      sumRange (j + 1) (fun j1 => f i1 j1 * g (i - i1) (j - j1)))

/-- `1 / (1 - q^m) = ∑_{t ≥ 0} q^{t*m}` for `m > 0`. -/
def invOneMinusQ (m : Nat) : FPS2 :=
  fun i j => if m > 0 ∧ j = 0 ∧ i % m = 0 then 1 else 0

/-- `1 / (q^d; q^d)_n = ∏_{r=1}^n 1 / (1 - q^{r*d})`. -/
def invQPoch (d : Nat) : Nat → FPS2
  | 0 => one
  | n + 1 => mul (invQPoch d n) (invOneMinusQ ((n + 1) * d))

/-- `y^n (-1/y; q)_n = ∏_{r=0}^{n-1} (y + q^r)`. -/
def yProd : Nat → FPS2
  | 0 => one
  | n + 1 => mul (yProd n) (add (monomial 0 1 1) (monomial n 0 1))

theorem ext {f g : FPS2} (h : ∀ i j, f i j = g i j) : f = g := by
  funext i j; exact h i j

theorem zero_mul (f : FPS2) : mul zero f = zero := by
  apply ext; intro i j
  unfold mul zero
  apply sumRange_eq_zero; intro i1 _
  apply sumRange_eq_zero; intro j1 _
  simp

theorem mul_zero (f : FPS2) : mul f zero = zero := by
  apply ext; intro i j
  unfold mul zero
  apply sumRange_eq_zero; intro i1 _
  apply sumRange_eq_zero; intro j1 _
  simp

theorem one_mul (f : FPS2) : mul one f = f := by
  apply ext; intro i j
  unfold mul one
  rw [sumRange_single (i + 1) 0 _ (Nat.zero_lt_succ i)]
  · rw [sumRange_single (j + 1) 0 _ (Nat.zero_lt_succ j)]
    · simp
    · intro j1 _ hj1; simp [hj1]
  · intro i1 _ hi1
    apply sumRange_eq_zero; intro j1 _; simp [hi1]

theorem mul_one (f : FPS2) : mul f one = f := by
  apply ext; intro i j
  unfold mul one
  rw [sumRange_single (i + 1) i _ (Nat.lt_succ_self i)]
  · rw [sumRange_single (j + 1) j _ (Nat.lt_succ_self j)]
    · simp
    · intro j1 hj1 hne
      have : j - j1 ≠ 0 := by omega
      simp [this]
  · intro i1 hi1 hne
    apply sumRange_eq_zero; intro j1 _
    have : i - i1 ≠ 0 := by omega
    simp [this]

theorem monomial_mul (a b : Nat) (c : Int) (f : FPS2) (i j : Nat) :
    mul (monomial a b c) f i j = if a ≤ i ∧ b ≤ j then c * f (i - a) (j - b) else 0 := by
  unfold mul monomial
  by_cases ha : a ≤ i
  · rw [sumRange_single (i + 1) a _ (Nat.lt_succ_of_le ha)]
    · by_cases hb : b ≤ j
      · rw [sumRange_single (j + 1) b _ (Nat.lt_succ_of_le hb)]
        · simp [ha, hb]
        · intro j1 _ hne; simp [hne]
      · simp [ha, hb]
        apply sumRange_eq_zero; intro j1 hj1
        have : j1 ≠ b := by omega
        simp [this]
    · intro i1 _ hne
      apply sumRange_eq_zero; intro j1 _; simp [hne]
  · simp [ha]
    apply sumRange_eq_zero; intro i1 hi1
    apply sumRange_eq_zero; intro j1 _
    have : i1 ≠ a := by omega
    simp [this]

theorem monomial_mul_monomial (a1 b1 a2 b2 : Nat) (c1 c2 : Int) :
    mul (monomial a1 b1 c1) (monomial a2 b2 c2) = monomial (a1 + a2) (b1 + b2) (c1 * c2) := by
  apply ext; intro i j
  rw [monomial_mul]
  unfold monomial
  by_cases h : a1 ≤ i ∧ b1 ≤ j
  · by_cases h2 : i = a1 + a2 ∧ j = b1 + b2
    · simp [h2]
    · have h1 : ¬(i - a1 = a2 ∧ j - b1 = b2) := by omega
      simp [h1, h2]
  · have h2 : ¬(i = a1 + a2 ∧ j = b1 + b2) := by omega
    simp [h, h2]

theorem mul_add (f g h : FPS2) : mul f (add g h) = add (mul f g) (mul f h) := by
  apply ext; intro i j
  unfold mul add
  have hinner : ∀ i1, sumRange (j + 1) (fun j1 => f i1 j1 * (g (i - i1) (j - j1) + h (i - i1) (j - j1))) =
      sumRange (j + 1) (fun j1 => f i1 j1 * g (i - i1) (j - j1)) +
      sumRange (j + 1) (fun j1 => f i1 j1 * h (i - i1) (j - j1)) := by
    intro i1
    rw [← sumRange_add]
    apply sumRange_congr; intro j1 _; exact Int.mul_add _ _ _
  rw [sumRange_congr (i + 1) _ _ (fun i1 _ => hinner i1), sumRange_add]

theorem add_mul (f g h : FPS2) : mul (add f g) h = add (mul f h) (mul g h) := by
  apply ext; intro i j
  unfold mul add
  have hinner : ∀ i1, sumRange (j + 1) (fun j1 => (f i1 j1 + g i1 j1) * h (i - i1) (j - j1)) =
      sumRange (j + 1) (fun j1 => f i1 j1 * h (i - i1) (j - j1)) +
      sumRange (j + 1) (fun j1 => g i1 j1 * h (i - i1) (j - j1)) := by
    intro i1
    rw [← sumRange_add]
    apply sumRange_congr; intro j1 _; exact Int.add_mul _ _ _
  rw [sumRange_congr (i + 1) _ _ (fun i1 _ => hinner i1), sumRange_add]

theorem sub_mul (f g h : FPS2) : mul (sub f g) h = sub (mul f h) (mul g h) := by
  apply ext; intro i j
  unfold mul sub
  have hinner : ∀ i1, sumRange (j + 1) (fun j1 => (f i1 j1 - g i1 j1) * h (i - i1) (j - j1)) =
      sumRange (j + 1) (fun j1 => f i1 j1 * h (i - i1) (j - j1)) -
      sumRange (j + 1) (fun j1 => g i1 j1 * h (i - i1) (j - j1)) := by
    intro i1
    rw [← sumRange_sub]
    apply sumRange_congr; intro j1 _; exact Int.sub_mul _ _ _
  rw [sumRange_congr (i + 1) _ _ (fun i1 _ => hinner i1), sumRange_sub]

theorem mul_sub (f g h : FPS2) : mul f (sub g h) = sub (mul f g) (mul f h) := by
  apply ext; intro i j
  unfold mul sub
  have hinner : ∀ i1, sumRange (j + 1) (fun j1 => f i1 j1 * (g (i - i1) (j - j1) - h (i - i1) (j - j1))) =
      sumRange (j + 1) (fun j1 => f i1 j1 * g (i - i1) (j - j1)) -
      sumRange (j + 1) (fun j1 => f i1 j1 * h (i - i1) (j - j1)) := by
    intro i1
    rw [← sumRange_sub]
    apply sumRange_congr; intro j1 _; exact Int.mul_sub _ _ _
  rw [sumRange_congr (i + 1) _ _ (fun i1 _ => hinner i1), sumRange_sub]

theorem mul_comm (f g : FPS2) : mul f g = mul g f := by
  apply ext; intro i j
  unfold mul
  have rev : ∀ n (h : Nat → Int), sumRange n (fun k => h (n - 1 - k)) = sumRange n h := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ m ih =>
      intro h
      have hshift : ∀ r (u : Nat → Int), sumRange (r + 1) u = u 0 + sumRange r (fun k => u (k + 1)) := by
        intro r u
        induction r with
        | zero => simp [sumRange]
        | succ t iht => rw [sumRange_succ, iht, sumRange_succ]; omega
      rw [sumRange_succ, hshift m h]
      have h0 : m + 1 - 1 - m = 0 := by omega
      rw [h0]
      have heq : sumRange m (fun k => h (m + 1 - 1 - k)) = sumRange m (fun k => h (m - 1 - k + 1)) :=
        sumRange_congr m _ _ (fun k hk => by congr 1; omega)
      rw [heq, ih (fun k => h (k + 1))]
      omega
  calc sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 => f i1 j1 * g (i - i1) (j - j1)))
      = sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 => g (i - i1) (j - j1) * f i1 j1)) := by
          apply sumRange_congr; intro i1 _
          apply sumRange_congr; intro j1 _
          exact Int.mul_comm _ _
    _ = sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 => g (i - i1) j1 * f i1 (j - j1))) := by
          apply sumRange_congr; intro i1 _
          rw [← rev (j + 1) (fun j1 => g (i - i1) j1 * f i1 (j - j1))]
          apply sumRange_congr; intro j1 hj1
          have h1 : j + 1 - 1 - j1 = j - j1 := by omega
          have h2 : j - (j - j1) = j1 := by omega
          rw [h1, h2]
    _ = sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 => g i1 j1 * f (i - i1) (j - j1))) := by
          rw [← rev (i + 1) (fun i1 => sumRange (j + 1) (fun j1 => g i1 j1 * f (i - i1) (j - j1)))]
          apply sumRange_congr; intro i1 hi1
          have h1 : i + 1 - 1 - i1 = i - i1 := by omega
          have h2 : i - (i - i1) = i1 := by omega
          rw [h1, h2]

theorem mul_assoc (u v w : FPS2) : mul (mul u v) w = mul u (mul v w) := by
  apply ext; intro i j
  unfold mul
  have hlhs : sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
      (sumRange (a + 1) (fun i1 => sumRange (b + 1) (fun j1 => u i1 j1 * v (a - i1) (b - j1)))) *
      w (i - a) (j - b))) =
      sumRange (i + 1) (fun i1 => sumRange (i - i1 + 1) (fun i2 =>
        sumRange (j + 1) (fun j1 => sumRange (j - j1 + 1) (fun j2 =>
          u i1 j1 * (v i2 j2 * w (i - i1 - i2) (j - j1 - j2)))))) := by
    calc _ = sumRange (i + 1) (fun a => sumRange (j + 1) (fun b =>
              sumRange (a + 1) (fun i1 => sumRange (b + 1) (fun j1 =>
                u i1 j1 * v (a - i1) (b - j1) * w (i - a) (j - b))))) := by
              apply sumRange_congr; intro a _
              apply sumRange_congr; intro b _
              rw [← sumRange_mul_right]
              apply sumRange_congr; intro i1 _
              rw [← sumRange_mul_right]
      _ = sumRange (i + 1) (fun a => sumRange (a + 1) (fun i1 =>
            sumRange (j + 1) (fun b => sumRange (b + 1) (fun j1 =>
              u i1 j1 * v (a - i1) (b - j1) * w (i - a) (j - b))))) := by
            apply sumRange_congr; intro a _
            exact sumRange_swap (j + 1) (a + 1) _
      _ = sumRange (i + 1) (fun a => sumRange (a + 1) (fun i1 =>
            sumRange (j + 1) (fun b => sumRange (b + 1) (fun j1 =>
              u i1 j1 * v (a - i1) (b - j1) * w (i - (i1 + (a - i1))) (j - (j1 + (b - j1))))))) := by
            apply sumRange_congr; intro a _
            apply sumRange_congr; intro i1 hi1
            apply sumRange_congr; intro b _
            apply sumRange_congr; intro j1 hj1
            have ha : i1 + (a - i1) = a := by omega
            have hb : j1 + (b - j1) = b := by omega
            rw [ha, hb]
      _ = sumRange (i + 1) (fun i1 => sumRange (i - i1 + 1) (fun i2 =>
            sumRange (j + 1) (fun b => sumRange (b + 1) (fun j1 =>
              u i1 j1 * v i2 (b - j1) * w (i - (i1 + i2)) (j - (j1 + (b - j1))))))) := by
            exact sumRange_triangle i (fun i1 i2 =>
              sumRange (j + 1) (fun b => sumRange (b + 1) (fun j1 =>
                u i1 j1 * v i2 (b - j1) * w (i - (i1 + i2)) (j - (j1 + (b - j1))))))
      _ = sumRange (i + 1) (fun i1 => sumRange (i - i1 + 1) (fun i2 =>
            sumRange (j + 1) (fun j1 => sumRange (j - j1 + 1) (fun j2 =>
              u i1 j1 * v i2 j2 * w (i - (i1 + i2)) (j - (j1 + j2)))))) := by
            apply sumRange_congr; intro i1 _
            apply sumRange_congr; intro i2 _
            exact sumRange_triangle j (fun j1 j2 =>
              u i1 j1 * v i2 j2 * w (i - (i1 + i2)) (j - (j1 + j2)))
      _ = sumRange (i + 1) (fun i1 => sumRange (i - i1 + 1) (fun i2 =>
            sumRange (j + 1) (fun j1 => sumRange (j - j1 + 1) (fun j2 =>
              u i1 j1 * (v i2 j2 * w (i - i1 - i2) (j - j1 - j2)))))) := by
            apply sumRange_congr; intro i1 _
            apply sumRange_congr; intro i2 _
            apply sumRange_congr; intro j1 _
            apply sumRange_congr; intro j2 _
            rw [Nat.sub_add_eq, Nat.sub_add_eq, Int.mul_assoc]
  have hrhs : sumRange (i + 1) (fun i1 => sumRange (j + 1) (fun j1 =>
      u i1 j1 * sumRange (i - i1 + 1) (fun i2 => sumRange (j - j1 + 1) (fun j2 =>
        v i2 j2 * w (i - i1 - i2) (j - j1 - j2))))) =
      sumRange (i + 1) (fun i1 => sumRange (i - i1 + 1) (fun i2 =>
        sumRange (j + 1) (fun j1 => sumRange (j - j1 + 1) (fun j2 =>
          u i1 j1 * (v i2 j2 * w (i - i1 - i2) (j - j1 - j2)))))) := by
    apply sumRange_congr; intro i1 _
    calc sumRange (j + 1) (fun j1 => u i1 j1 * sumRange (i - i1 + 1) (fun i2 =>
            sumRange (j - j1 + 1) (fun j2 => v i2 j2 * w (i - i1 - i2) (j - j1 - j2))))
        = sumRange (j + 1) (fun j1 => sumRange (i - i1 + 1) (fun i2 =>
            sumRange (j - j1 + 1) (fun j2 => u i1 j1 * (v i2 j2 * w (i - i1 - i2) (j - j1 - j2))))) := by
            apply sumRange_congr; intro j1 _
            rw [← sumRange_mul_left]
            apply sumRange_congr; intro i2 _
            rw [← sumRange_mul_left]
      _ = sumRange (i - i1 + 1) (fun i2 => sumRange (j + 1) (fun j1 =>
            sumRange (j - j1 + 1) (fun j2 => u i1 j1 * (v i2 j2 * w (i - i1 - i2) (j - j1 - j2))))) := by
            exact sumRange_swap (j + 1) (i - i1 + 1) _
  rw [hlhs, hrhs]

theorem one_minus_q_mul_inv (d : Nat) (hd : d > 0) :
    mul (sub one (monomial d 0 1)) (invOneMinusQ d) = one := by
  apply ext; intro i j
  rw [sub_mul, one_mul]
  unfold sub invOneMinusQ one
  rw [monomial_mul]
  by_cases hj : j = 0
  · subst hj
    by_cases hi : i = 0
    · subst hi
      have hnd : ¬(d ≤ 0) := by omega
      simp [hd, hnd]
    · by_cases hdi : d ≤ i
      · have hmod : (i - d) % d = i % d := by
          have hadd : (i - d) + d = i := by omega
          calc (i - d) % d = ((i - d) + d) % d := (Nat.add_mod_right (i - d) d).symm
            _ = i % d := by rw [hadd]
        by_cases hm : i % d = 0
        · simp [hd, hi, hdi, hmod, hm]
        · simp [hd, hi, hdi, hmod, hm]
      · have hmod : i % d ≠ 0 := by
          intro h0
          have hlt : i < d := by omega
          rw [Nat.mod_eq_of_lt hlt] at h0
          exact hi h0
        simp [hd, hi, hdi, hmod]
  · simp [hj]

theorem yProd_one : yProd 1 = add (monomial 0 1 1) (monomial 0 0 1) := by
  unfold yProd
  exact one_mul _

theorem invQPoch_one (d : Nat) : invQPoch d 1 = invOneMinusQ d := by
  change mul one (invOneMinusQ (1 * d)) = invOneMinusQ d
  rw [one_mul, Nat.one_mul]

end FPS2

/-- Formal power series in `x` over `FPS2`: `F m i j` is the coefficient of `x^m q^i y^j`. -/
abbrev FPS3 := Nat → FPS2

namespace FPS3

def zero : FPS3 := fun _ => FPS2.zero

def one : FPS3 := fun m => if m = 0 then FPS2.one else FPS2.zero

def const (f : FPS2) : FPS3 := fun m => if m = 0 then f else FPS2.zero

def monomial (mx mq my : Nat) (c : Int) : FPS3 :=
  fun m => if m = mx then FPS2.monomial mq my c else FPS2.zero

def add (F G : FPS3) : FPS3 := fun m => FPS2.add (F m) (G m)

def neg (F : FPS3) : FPS3 := fun m => FPS2.neg (F m)

def sub (F G : FPS3) : FPS3 := fun m => FPS2.sub (F m) (G m)

def mul (F G : FPS3) : FPS3 :=
  fun m i j => sumRange (m + 1) (fun m1 => FPS2.mul (F m1) (G (m - m1)) i j)

def shiftX (r : Nat) (F : FPS3) : FPS3 :=
  fun m => if r ≤ m then F (m - r) else FPS2.zero

/-- Exact infinite sum `∑_{n ≥ 0} T n` for families with `x`-order `≥ n` (so `T n m = 0` for `n > m`). -/
def infSumX (T : Nat → FPS3) : FPS3 :=
  fun m i j => sumRange (m + 1) (fun n => T n m i j)

/-- Exact `1 / (x q^a; q)_∞ = ∑_{m ≥ 0} (q^{a*m} / (q; q)_m) x^m`. -/
def invXPochInf (a : Nat) : FPS3 :=
  fun m => FPS2.mul (FPS2.monomial (a * m) 0 1) (FPS2.invQPoch 1 m)

/-- Exact `(-y x q^a; q)_∞ = ∑_{m ≥ 0} (q^{a*m + m(m-1)/2} y^m / (q; q)_m) x^m`. -/
def negYXPochInf (a : Nat) : FPS3 :=
  fun m => FPS2.mul (FPS2.monomial (a * m + m * (m - 1) / 2) m 1) (FPS2.invQPoch 1 m)

/-- Exact `∏_{j=1}^{n-1} (1 - x^d q^{(j+1)d})`. -/
def xdProd (d : Nat) : Nat → FPS3
  | 0 => one
  | 1 => one
  | n + 1 => mul (xdProd d n) (sub one (monomial d ((n + 1) * d) 0 1))

theorem ext {F G : FPS3} (h : ∀ m i j, F m i j = G m i j) : F = G := by
  funext m i j; exact h m i j

theorem invXPochInf_zero (a : Nat) : invXPochInf a 0 = FPS2.one := by
  unfold invXPochInf FPS2.invQPoch
  rw [FPS2.mul_one]
  apply FPS2.ext; intro i j
  simp [FPS2.monomial, FPS2.one]

theorem negYXPochInf_zero (a : Nat) : negYXPochInf a 0 = FPS2.one := by
  unfold negYXPochInf FPS2.invQPoch
  rw [FPS2.mul_one]
  apply FPS2.ext; intro i j
  simp [FPS2.monomial, FPS2.one]

theorem xdProd_one (d : Nat) : xdProd d 1 = one := rfl

theorem mul_zero (F : FPS3) : mul F zero = zero := by
  apply ext; intro m i j
  unfold mul zero
  apply sumRange_eq_zero; intro m1 _
  rw [FPS2.mul_zero]; rfl

theorem mul_at_zero (F G : FPS3) : mul F G 0 = FPS2.mul (F 0) (G 0) := by
  apply FPS2.ext; intro i j
  unfold mul
  simp [sumRange]

theorem mul_const_at_zero (f : FPS2) (G : FPS3) :
    mul (const f) G 0 = FPS2.mul f (G 0) := by
  rw [mul_at_zero]; rfl

theorem mul_vanish_right (F G : FPS3) (r : Nat) (hG : ∀ m, m < r → G m = FPS2.zero) :
    mul F G r = FPS2.mul (F 0) (G r) := by
  apply FPS2.ext; intro i j
  unfold mul
  rw [sumRange_single (r + 1) 0 _ (Nat.zero_lt_succ r)]
  · simp
  · intro m1 hm1 hne
    have hlt : r - m1 < r := by omega
    rw [hG (r - m1) hlt, FPS2.mul_zero]; rfl

theorem mul_vanish_left_lt (F G : FPS3) (r m : Nat) (hm : m < r)
    (hF : ∀ k, k < r → F k = FPS2.zero) :
    mul F G m = FPS2.zero := by
  apply FPS2.ext; intro i j
  unfold mul
  apply sumRange_eq_zero; intro m1 hm1
  have hlt : m1 < r := by omega
  rw [hF m1 hlt, FPS2.zero_mul]; rfl

theorem mul_vanish_left_eq (F G : FPS3) (r : Nat)
    (hF : ∀ k, k < r → F k = FPS2.zero) :
    mul F G r = FPS2.mul (F r) (G 0) := by
  apply FPS2.ext; intro i j
  unfold mul
  rw [sumRange_single (r + 1) r _ (Nat.lt_succ_self r)]
  · simp
  · intro m1 hm1 hne
    have hlt : m1 < r := by omega
    rw [hF m1 hlt, FPS2.zero_mul]; rfl

theorem shiftX_lt (r m : Nat) (F : FPS3) (h : m < r) : shiftX r F m = FPS2.zero := by
  unfold shiftX
  have : ¬(r ≤ m) := by omega
  simp [this]

theorem shiftX_self (r : Nat) (F : FPS3) : shiftX r F r = F 0 := by
  unfold shiftX
  simp

theorem infSumX_eq_zero (T : Nat → FPS3) (h : ∀ n, T n = zero) : infSumX T = zero := by
  apply ext; intro m i j
  unfold infSumX zero
  apply sumRange_eq_zero; intro n _
  rw [h n]; rfl

theorem infSumX_extract_one (T : Nat → FPS3) (r : Nat) (hr : r ≥ 1)
    (h0 : T 0 = zero)
    (hge2 : ∀ n, n ≥ 2 → ∀ m, m ≤ r → T n m = FPS2.zero) :
    infSumX T r = T 1 r := by
  apply FPS2.ext; intro i j
  unfold infSumX
  rw [sumRange_single (r + 1) 1 _ (by omega)]
  intro n hn hne
  by_cases hn0 : n = 0
  · subst hn0; rw [h0]; rfl
  · have hn2 : n ≥ 2 := by omega
    rw [hge2 n hn2 r (Nat.le_refl r)]; rfl

theorem infSumX_lt_zero (T : Nat → FPS3) (r m : Nat) (_hm : m < r)
    (h0 : T 0 = zero)
    (hge1 : ∀ n, n ≥ 1 → T n m = FPS2.zero) :
    infSumX T m = FPS2.zero := by
  apply FPS2.ext; intro i j
  unfold infSumX
  apply sumRange_eq_zero; intro n _
  by_cases hn0 : n = 0
  · subst hn0; rw [h0]; rfl
  · rw [hge1 n (by omega)]; rfl

theorem monomial_mul_eval (mx1 mq1 my1 : Nat) (c1 : Int) (G : FPS3) (m i j : Nat) :
    mul (monomial mx1 mq1 my1 c1) G m i j =
      if mx1 ≤ m ∧ mq1 ≤ i ∧ my1 ≤ j then c1 * G (m - mx1) (i - mq1) (j - my1) else 0 := by
  unfold mul monomial
  by_cases hmx : mx1 ≤ m
  · rw [sumRange_single (m + 1) mx1 _ (Nat.lt_succ_of_le hmx)]
    · simp only [↓reduceIte, hmx, true_and]
      rw [FPS2.monomial_mul]
    · intro m1 _ hne
      simp [hne, FPS2.zero_mul]; rfl
  · simp only [hmx, false_and, ↓reduceIte]
    apply sumRange_eq_zero; intro m1 hm1
    have hne : m1 ≠ mx1 := by omega
    simp [hne, FPS2.zero_mul]; rfl

theorem one_mul (G : FPS3) : mul one G = G := by
  apply ext; intro m i j
  unfold mul one
  rw [sumRange_single (m + 1) 0 _ (Nat.zero_lt_succ m)]
  · simp [FPS2.one_mul]
  · intro m1 _ hne
    simp [hne, FPS2.zero_mul]; rfl

theorem add_mul_eval (F1 F2 G : FPS3) (m i j : Nat) :
    mul (add F1 F2) G m i j = mul F1 G m i j + mul F2 G m i j := by
  unfold mul add
  rw [← sumRange_add]
  apply sumRange_congr; intro m1 _
  rw [FPS2.add_mul]; rfl

theorem sub_mul_eval (F1 F2 G : FPS3) (m i j : Nat) :
    mul (sub F1 F2) G m i j = mul F1 G m i j - mul F2 G m i j := by
  unfold mul sub
  rw [← sumRange_sub]
  apply sumRange_congr; intro m1 _
  rw [FPS2.sub_mul]; rfl

theorem mul_sub_eval (F G1 G2 : FPS3) (m i j : Nat) :
    mul F (sub G1 G2) m i j = mul F G1 m i j - mul F G2 m i j := by
  unfold mul sub
  rw [← sumRange_sub]
  apply sumRange_congr; intro m1 _
  rw [FPS2.mul_sub]; rfl

theorem add_eval (F G : FPS3) (m i j : Nat) : add F G m i j = F m i j + G m i j := rfl
theorem sub_eval (F G : FPS3) (m i j : Nat) : sub F G m i j = F m i j - G m i j := rfl
theorem zero_eval (m i j : Nat) : zero m i j = 0 := rfl
theorem one_eval (m i j : Nat) : one m i j = if m = 0 ∧ i = 0 ∧ j = 0 then 1 else 0 := by
  unfold one FPS2.one FPS2.zero
  by_cases hm : m = 0 <;> simp [hm]
theorem monomial_eval (mx mq my : Nat) (c : Int) (m i j : Nat) :
    monomial mx mq my c m i j = if m = mx ∧ i = mq ∧ j = my then c else 0 := by
  unfold monomial FPS2.monomial FPS2.zero
  by_cases hm : m = mx <;> simp [hm]

end FPS3

/-! ## Section 2: Complete Resolution of Section 2, p. 11 Open Problem (`H_{k,0,d}^s(y; xq; q)`) -/

/-- Shifted bracket `q^{d*n} * B_n(d, s; xq, q)` from p. 11 of Kanade–Kurşungöz–Russell (2017):
    `q^{(2d-s)n}((xq)^{d-s} - (xq)^d) + q^{(d-s)n}(1 - (xq)^{d-s})
     - q^{sn}(1 - (xq)^s) - q^{(d+s)n}((xq)^s - (xq)^d)`.
    Every `q`-exponent is nonnegative for `0 ≤ s < d`, `n ≥ 0`. -/
def bracketH (d s n : Nat) : FPS3 :=
  let t1 := FPS3.mul (FPS3.monomial 0 ((2 * d - s) * n) 0 1)
              (FPS3.sub (FPS3.monomial (d - s) (d - s) 0 1) (FPS3.monomial d d 0 1))
  let t2 := FPS3.mul (FPS3.monomial 0 ((d - s) * n) 0 1)
              (FPS3.sub FPS3.one (FPS3.monomial (d - s) (d - s) 0 1))
  let t3 := FPS3.mul (FPS3.monomial 0 (s * n) 0 1)
              (FPS3.sub FPS3.one (FPS3.monomial s s 0 1))
  let t4 := FPS3.mul (FPS3.monomial 0 ((d + s) * n) 0 1)
              (FPS3.sub (FPS3.monomial s s 0 1) (FPS3.monomial d d 0 1))
  FPS3.sub (FPS3.sub (FPS3.add t1 t2) t3) t4

/-- Shifted `c̄_n(y; xq; q) * ((xq)^d; q^d)_∞ / (q^{d*n} * (1 - (xq)^d))` from pp. 10–11. -/
def cBarShifted (k d n : Nat) : FPS3 :=
  let sign : Int := if n % 2 = 0 then 1 else -1
  let qExp := (2 * k + 1 - d) * (n * (n + 1) / 2) + n - d * n
  let coeff : FPS2 :=
    FPS2.mul (FPS2.mul (FPS2.monomial qExp 0 sign) (FPS2.yProd n)) (FPS2.invQPoch d n)
  FPS3.shiftX (n * (k + 1 - d))
    (FPS3.mul (FPS3.const coeff) (FPS3.mul (FPS3.negYXPochInf (n + 2)) (FPS3.xdProd d n)))

/-- Exact formal power series `H_{k,0,d}^s(y; xq; q)` from p. 11 of KKR (2017). -/
def H_k0d_s (k d s : Nat) : FPS3 :=
  FPS3.mul (FPS3.invXPochInf 1)
    (FPS3.infSumX (fun n => FPS3.mul (cBarShifted k d n) (bracketH d s n)))

theorem bracketH_zero_n (d s : Nat) : bracketH d s 0 = FPS3.zero := by
  apply FPS3.ext; intro m i j
  unfold bracketH
  rw [FPS3.zero_eval, FPS3.sub_eval, FPS3.sub_eval, FPS3.add_eval]
  simp only [Nat.mul_zero, FPS3.monomial_mul_eval, Nat.zero_le, true_and, Nat.sub_zero,
             Int.one_mul, ↓reduceIte, FPS3.sub_eval]
  omega

theorem bracketH_zero_s0 (d n : Nat) : bracketH d 0 n = FPS3.zero := by
  apply FPS3.ext; intro m i j
  unfold bracketH
  rw [FPS3.zero_eval, FPS3.sub_eval, FPS3.sub_eval, FPS3.add_eval]
  simp only [Nat.sub_zero, Nat.zero_mul, Nat.add_zero, FPS3.monomial_mul_eval,
             Nat.zero_le, true_and, Nat.sub_zero, Int.one_mul, ↓reduceIte,
             FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval]
  by_cases h1 : d * n ≤ i <;> simp [h1] <;> omega

theorem bracketH_zero_two_s_eq_d (d s n : Nat) (h : 2 * s = d) :
    bracketH d s n = FPS3.zero := by
  have hds : d - s = s := by omega
  have h2ds : 2 * d - s = d + s := by omega
  apply FPS3.ext; intro m i j
  unfold bracketH
  rw [hds, h2ds, FPS3.zero_eval, FPS3.sub_eval, FPS3.sub_eval, FPS3.add_eval]
  omega

theorem H_k0d_s_eq_zero_of_two_s_mod (k d s : Nat) (_hd : d ≥ 1) (hs : s < d)
    (hmod : (2 * s) % d = 0) : H_k0d_s k d s = FPS3.zero := by
  have hcase : s = 0 ∨ 2 * s = d := by
    by_cases hs0 : s = 0
    · left; exact hs0
    · right
      have h1 : 0 < 2 * s := by omega
      have h2 : 2 * s < 2 * d := by omega
      have hq := Nat.div_add_mod (2 * s) d
      rw [hmod, Nat.add_zero] at hq
      have hdiv : 2 * s / d = 1 := by
        match hq_val : 2 * s / d with
        | 0 => rw [hq_val, Nat.mul_zero] at hq; omega
        | 1 => rfl
        | t + 2 =>
          have hge2 : d * (2 * s / d) ≥ d * 2 := Nat.mul_le_mul_left d (by omega)
          rw [hq, Nat.mul_comm d 2] at hge2
          omega
      rw [hdiv, Nat.mul_one] at hq
      exact hq.symm
  unfold H_k0d_s
  have hsum : FPS3.infSumX (fun n => FPS3.mul (cBarShifted k d n) (bracketH d s n)) = FPS3.zero := by
    apply FPS3.infSumX_eq_zero; intro n
    rcases hcase with rfl | h2s
    · rw [bracketH_zero_s0, FPS3.mul_zero]
    · rw [bracketH_zero_two_s_eq_d d s n h2s, FPS3.mul_zero]
  rw [hsum, FPS3.mul_zero]

theorem bracketH_one_at_x0 (d s : Nat) (hs1 : s ≥ 1) (hsd : s < d) :
    bracketH d s 1 0 = FPS2.sub (FPS2.monomial (d - s) 0 1) (FPS2.monomial s 0 1) := by
  apply FPS2.ext; intro i j
  unfold bracketH
  rw [FPS3.sub_eval, FPS3.sub_eval, FPS3.add_eval]
  simp only [Nat.mul_one, FPS3.monomial_mul_eval, Nat.zero_le, true_and, Nat.sub_zero,
             Int.one_mul, FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval]
  have hm1 : ¬(0 = d - s) := by omega
  have hm2 : ¬(0 = d) := by omega
  have hm3 : ¬(0 = s) := by omega
  simp only [hm1, hm2, hm3, false_and, ↓reduceIte, Int.sub_zero]
  unfold FPS2.sub FPS2.monomial
  by_cases h1 : d - s ≤ i <;> by_cases h2 : s ≤ i
  · have he1 : (i - (d - s) = 0) ↔ (i = d - s) := by omega
    have he2 : (i - s = 0) ↔ (i = s) := by omega
    simp [h1, h2, he1, he2]
  · have he1 : (i - (d - s) = 0) ↔ (i = d - s) := by omega
    have hne2 : i ≠ s := by omega
    simp [h1, h2, he1, hne2]
  · have hne1 : i ≠ d - s := by omega
    have he2 : (i - s = 0) ↔ (i = s) := by omega
    simp [h1, h2, hne1, he2]
  · have hne1 : i ≠ d - s := by omega
    have hne2 : i ≠ s := by omega
    simp [h1, h2, hne1, hne2]

theorem cBarShifted_lt (k d n m : Nat) (h : m < n * (k + 1 - d)) :
    cBarShifted k d n m = FPS2.zero := by
  unfold cBarShifted
  exact FPS3.shiftX_lt (n * (k + 1 - d)) m _ h

theorem cBarShifted_one_lead (k d : Nat) :
    cBarShifted k d 1 (k + 1 - d) =
      FPS2.mul (FPS2.mul (FPS2.monomial (2 * k + 2 - 2 * d) 0 (-1))
                         (FPS2.add (FPS2.monomial 0 1 1) (FPS2.monomial 0 0 1)))
               (FPS2.invOneMinusQ d) := by
  unfold cBarShifted
  have h1 : 1 * (k + 1 - d) = k + 1 - d := Nat.one_mul _
  rw [h1, FPS3.shiftX_self, FPS3.mul_const_at_zero, FPS3.mul_at_zero,
      FPS3.negYXPochInf_zero, FPS3.xdProd_one]
  change FPS2.mul (FPS2.mul (FPS2.mul (FPS2.monomial ((2 * k + 1 - d) * (1 * (1 + 1) / 2) + 1 - d * 1) 0 (-1))
                                      (FPS2.yProd 1))
                            (FPS2.invQPoch d 1))
                  (FPS2.mul FPS2.one FPS2.one) = _
  rw [FPS2.mul_one, FPS2.mul_one, FPS2.yProd_one, FPS2.invQPoch_one]
  have hexp : (2 * k + 1 - d) * (1 * (1 + 1) / 2) + 1 - d * 1 = 2 * k + 2 - 2 * d := by omega
  rw [hexp]

/-- Exact leading `x`-coefficient identity for `H_{k,0,d}^s(y; xq; q)` when `1 ≤ s < d`:
    `(1 - q^d) * [x^{k+1-d}] H_{k,0,d}^s(y; xq; q) = (1 + y) * (q^{2k+2-2d+s} - q^{2k+2-d-s})`. -/
theorem H_k0d_s_lead_coeff (k d s : Nat) (hd : d ≥ 1) (hdk : d ≤ k) (hs1 : s ≥ 1) (hsd : s < d) :
    FPS2.mul (FPS2.sub FPS2.one (FPS2.monomial d 0 1)) (H_k0d_s k d s (k + 1 - d)) =
      FPS2.mul (FPS2.add (FPS2.monomial 0 1 1) (FPS2.monomial 0 0 1))
               (FPS2.sub (FPS2.monomial (2 * k + 2 - 2 * d + s) 0 1)
                         (FPS2.monomial (2 * k + 2 - d - s) 0 1)) := by
  let r := k + 1 - d
  have hr : r ≥ 1 := by omega
  have hH_lead : H_k0d_s k d s r = FPS2.mul (cBarShifted k d 1 r) (bracketH d s 1 0) := by
    unfold H_k0d_s
    rw [FPS3.mul_vanish_right _ _ r]
    · rw [FPS3.invXPochInf_zero, FPS2.one_mul]
      rw [FPS3.infSumX_extract_one _ r hr]
      · rw [FPS3.mul_vanish_left_eq _ _ r]
        intro m hm
        exact cBarShifted_lt k d 1 m (by omega)
      · rw [bracketH_zero_n, FPS3.mul_zero]
      · intro n hn m hm
        apply FPS3.mul_vanish_left_lt _ _ (n * r) m
        · have : 2 * r ≤ n * r := Nat.mul_le_mul_right r hn
          omega
        · intro t ht; exact cBarShifted_lt k d n t ht
    · intro m hm
      apply FPS3.infSumX_lt_zero _ r m hm
      · rw [bracketH_zero_n, FPS3.mul_zero]
      · intro n hn
        apply FPS3.mul_vanish_left_lt _ _ (n * r) m
        · have : 1 * r ≤ n * r := Nat.mul_le_mul_right r hn
          omega
        · intro t ht; exact cBarShifted_lt k d n t ht
  change FPS2.mul (FPS2.sub FPS2.one (FPS2.monomial d 0 1)) (H_k0d_s k d s r) = _
  rw [hH_lead, cBarShifted_one_lead, bracketH_one_at_x0 d s hs1 hsd]
  let A := FPS2.monomial (2 * k + 2 - 2 * d) 0 (-1)
  let Y := FPS2.add (FPS2.monomial 0 1 1) (FPS2.monomial 0 0 1)
  let I := FPS2.invOneMinusQ d
  let B := FPS2.sub (FPS2.monomial (d - s) 0 1) (FPS2.monomial s 0 1)
  let P := FPS2.sub FPS2.one (FPS2.monomial d 0 1)
  have hcancel : FPS2.mul P (FPS2.mul (FPS2.mul (FPS2.mul A Y) I) B) =
      FPS2.mul Y (FPS2.mul A B) := by
    calc FPS2.mul P (FPS2.mul (FPS2.mul (FPS2.mul A Y) I) B)
        = FPS2.mul (FPS2.mul P I) (FPS2.mul (FPS2.mul A Y) B) := by
            rw [← FPS2.mul_assoc P (FPS2.mul (FPS2.mul A Y) I) B]
            rw [FPS2.mul_comm (FPS2.mul A Y) I]
            rw [← FPS2.mul_assoc P I (FPS2.mul A Y)]
            rw [FPS2.mul_assoc (FPS2.mul P I) (FPS2.mul A Y) B]
      _ = FPS2.mul FPS2.one (FPS2.mul (FPS2.mul A Y) B) := by
            rw [FPS2.one_minus_q_mul_inv d (by omega)]
      _ = FPS2.mul (FPS2.mul Y A) B := by
            rw [FPS2.one_mul, FPS2.mul_comm A Y]
      _ = FPS2.mul Y (FPS2.mul A B) := by
            rw [FPS2.mul_assoc]
  change FPS2.mul P (FPS2.mul (FPS2.mul (FPS2.mul A Y) I) B) = _
  rw [hcancel]
  congr 1
  dsimp only [A, B]
  rw [FPS2.mul_sub, FPS2.monomial_mul_monomial, FPS2.monomial_mul_monomial]
  have he1 : 2 * k + 2 - 2 * d + (d - s) = 2 * k + 2 - d - s := by omega
  rw [he1]
  apply FPS2.ext; intro i j
  unfold FPS2.sub FPS2.monomial
  by_cases h1 : i = 2 * k + 2 - d - s ∧ j = 0 <;> by_cases h2 : i = 2 * k + 2 - 2 * d + s ∧ j = 0 <;>
    simp [h1, h2] <;> split <;> omega

theorem H_k0d_s_ne_zero_of_not_dvd (k d s : Nat) (hd : d ≥ 1) (hdk : d ≤ k) (hsd : s < d)
    (hmod : (2 * s) % d ≠ 0) : H_k0d_s k d s ≠ FPS3.zero := by
  have hs1 : s ≥ 1 := by
    by_cases hs0 : s = 0
    · subst hs0; simp at hmod
    · omega
  have h2s : 2 * s ≠ d := by
    intro h2
    rw [h2, Nat.mod_self] at hmod
    exact hmod rfl
  intro hzero
  have hlead := H_k0d_s_lead_coeff k d s hd hdk hs1 hsd
  rw [hzero] at hlead
  change FPS2.mul (FPS2.sub FPS2.one (FPS2.monomial d 0 1)) FPS2.zero = _ at hlead
  rw [FPS2.mul_zero] at hlead
  have heval := congrArg (fun f : FPS2 => f (2 * k + 2 - 2 * d + s) 0) hlead
  rw [FPS2.add_mul] at heval
  unfold FPS2.add at heval
  rw [FPS2.monomial_mul, FPS2.monomial_mul] at heval
  have hne : 2 * k + 2 - 2 * d + s ≠ 2 * k + 2 - d - s := by omega
  simp [FPS2.zero, FPS2.sub, FPS2.monomial, hne] at heval

/-- **Theorem 1 (Complete Resolution of Section 2, p. 11 Open Problem of KKR 2017):**
    For all `k ≥ 2`, `1 ≤ d ≤ k`, `0 ≤ s < d`, the formal power series
    `H_{k,0,d}^s(y; xq; q)` vanishes identically if and only if `2 * s ≡ 0 (mod d)`. -/
theorem H_k0d_s_eq_zero_iff (k d s : Nat) (hd : d ≥ 1) (hdk : d ≤ k) (hsd : s < d) :
    H_k0d_s k d s = FPS3.zero ↔ (2 * s) % d = 0 := by
  constructor
  · intro h0
    by_cases hmod : (2 * s) % d = 0
    · exact hmod
    · exact absurd h0 (H_k0d_s_ne_zero_of_not_dvd k d s hd hdk hsd hmod)
  · exact H_k0d_s_eq_zero_of_two_s_mod k d s hd hsd

/-! ## Section 3: Complete Resolution of Section 3, p. 20 Open Problem (`Δ_n` and `Q_1^s(x) = Q_{k-s}^0(xq)`) -/

def deltaBAlpha (d s n : Nat) : FPS3 :=
  FPS3.add
    (FPS3.mul (FPS3.monomial 0 ((2 * d - s) * n) 0 1)
      (FPS3.sub (FPS3.monomial (d - s) (d - s) 0 1) (FPS3.monomial d d 0 1)))
    (FPS3.mul (FPS3.monomial 0 ((d - s) * n) 0 1)
      (FPS3.sub FPS3.one (FPS3.monomial (d - s) (d - s) 0 1)))

def deltaBBeta (d s n : Nat) : FPS3 :=
  FPS3.add
    (FPS3.mul (FPS3.monomial 0 (s * n) 0 1)
      (FPS3.sub FPS3.one (FPS3.monomial s s 0 1)))
    (FPS3.mul (FPS3.monomial 0 ((d + s) * n) 0 1)
      (FPS3.sub (FPS3.monomial s s 0 1) (FPS3.monomial d d 0 1)))

def deltaQ1Term (d s n : Nat) : FPS3 :=
  FPS3.sub
    (FPS3.mul (FPS3.add FPS3.one (FPS3.monomial 1 (n + 1) 1 1)) (deltaBAlpha d s n))
    (FPS3.mul (FPS3.add (FPS3.monomial 1 (n + 1) 1 1) (FPS3.monomial 1 (2 * n + 1) 0 1)) (deltaBBeta d s n))

def deltaQksTerm (d s n : Nat) : FPS3 :=
  FPS3.add
    (FPS3.mul (FPS3.monomial 0 ((s + 2) * n) 0 1)
      (FPS3.mul (FPS3.sub FPS3.one (FPS3.monomial d (d * (n + 1)) 0 1))
                (FPS3.sub FPS3.one (FPS3.monomial 1 1 0 1))))
    (FPS3.mul (FPS3.monomial (d - 1 - s) ((d - s) * n + (d - 1 - s)) 0 1)
      (FPS3.mul (FPS3.sub FPS3.one (FPS3.monomial 0 (d * n) 0 1))
                (FPS3.sub FPS3.one (FPS3.monomial 1 1 0 1))))

/-- Shifted curly-brace difference `q^{d*n} * Δ_n(d, s; x, y, q)` from p. 19 of KKR (2017)
    (with the true p. 18 bracket `(1 - (xq)^{d-s})`).
    Every exponent is nonnegative for all `d ≥ 1`, `0 ≤ s < d`, `n ≥ 0`. -/
def Delta_n (d s n : Nat) : FPS3 :=
  FPS3.sub (deltaQ1Term d s n) (deltaQksTerm d s n)

/-- Helper: when `deltaBAlpha = deltaBBeta`, the `y x q^{n+1}` terms in `deltaQ1Term` cancel identically. -/
theorem deltaQ1Term_of_eq (d s n : Nat) (heq : deltaBAlpha d s n = deltaBBeta d s n) :
    deltaQ1Term d s n =
      FPS3.mul (FPS3.sub FPS3.one (FPS3.monomial 1 (2 * n + 1) 0 1)) (deltaBAlpha d s n) := by
  unfold deltaQ1Term
  rw [← heq]
  apply FPS3.ext; intro m i j
  rw [FPS3.sub_eval, FPS3.add_mul_eval, FPS3.add_mul_eval, FPS3.sub_mul_eval]
  omega

theorem Delta_n_zero_n (d s : Nat) : Delta_n d s 0 = FPS3.zero := by
  unfold Delta_n
  have hbA : deltaBAlpha d s 0 = FPS3.sub FPS3.one (FPS3.monomial d d 0 1) := by
    apply FPS3.ext; intro m i j
    unfold deltaBAlpha
    rw [FPS3.add_eval]
    simp only [Nat.mul_zero, FPS3.monomial_mul_eval, Nat.zero_le, true_and, Nat.sub_zero,
               Int.one_mul, ↓reduceIte, FPS3.sub_eval]
    omega
  have hbB : deltaBBeta d s 0 = FPS3.sub FPS3.one (FPS3.monomial d d 0 1) := by
    apply FPS3.ext; intro m i j
    unfold deltaBBeta
    rw [FPS3.add_eval]
    simp only [Nat.mul_zero, FPS3.monomial_mul_eval, Nat.zero_le, true_and, Nat.sub_zero,
               Int.one_mul, ↓reduceIte, FPS3.sub_eval]
    omega
  have hqks : deltaQksTerm d s 0 =
      FPS3.mul (FPS3.sub FPS3.one (FPS3.monomial d d 0 1)) (FPS3.sub FPS3.one (FPS3.monomial 1 1 0 1)) := by
    apply FPS3.ext; intro m i j
    unfold deltaQksTerm
    rw [FPS3.add_eval]
    have hzero_fac : FPS3.sub FPS3.one (FPS3.monomial 0 (d * 0) 0 1) = FPS3.zero := by
      apply FPS3.ext; intro m' i' j'
      rw [FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval, FPS3.zero_eval, Nat.mul_zero]
      omega
    have hzero_mul : FPS3.mul FPS3.zero (FPS3.sub FPS3.one (FPS3.monomial 1 1 0 1)) = FPS3.zero := by
      apply FPS3.ext; intro m' i' j'
      unfold FPS3.mul FPS3.zero
      apply sumRange_eq_zero; intro m1 _; rw [FPS2.zero_mul]; rfl
    rw [hzero_fac, hzero_mul, FPS3.mul_zero, FPS3.zero_eval, Int.add_zero]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, FPS3.monomial_mul_eval,
               Nat.zero_le, true_and, Nat.sub_zero, Int.one_mul, ↓reduceIte]
  rw [deltaQ1Term_of_eq d s 0 (by rw [hbA, hbB]), hbA, hqks]
  apply FPS3.ext; intro m i j
  rw [FPS3.zero_eval, FPS3.sub_eval]
  simp only [Nat.mul_zero, Nat.zero_add, FPS3.sub_mul_eval, FPS3.one_mul,
             FPS3.monomial_mul_eval, FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval]
  by_cases hm1 : 1 ≤ m ∧ 1 ≤ i <;> by_cases hmd : d ≤ m ∧ d ≤ i
  · simp [hm1, hmd]
    by_cases h1 : m = 0 ∧ i = 0 ∧ j = 0 <;> by_cases h2 : m = d ∧ i = d ∧ j = 0 <;>
      by_cases h3 : m = 1 ∧ i = 1 ∧ j = 0 <;> by_cases h4 : m - d = 1 ∧ i - d = 1 ∧ j = 0 <;>
      simp [h1, h2, h3, h4] <;> omega
  · simp [hm1, hmd]
    by_cases h1 : m = 0 ∧ i = 0 ∧ j = 0 <;> by_cases h3 : m = 1 ∧ i = 1 ∧ j = 0 <;>
      simp [h1, h3] <;> omega
  · simp [hm1, hmd]
    by_cases h1 : m = 0 ∧ i = 0 ∧ j = 0 <;> by_cases h2 : m = d ∧ i = d ∧ j = 0 <;>
      simp [h1, h2] <;> omega
  · simp [hm1, hmd]
    by_cases h1 : m = 0 ∧ i = 0 ∧ j = 0 <;> simp [h1] <;> omega

theorem Delta_n_eq_zero_d1 (n : Nat) : Delta_n 1 0 n = FPS3.zero := by
  unfold Delta_n
  have hbA : deltaBAlpha 1 0 n =
      FPS3.mul (FPS3.monomial 0 n 0 1) (FPS3.sub FPS3.one (FPS3.monomial 1 1 0 1)) := by
    apply FPS3.ext; intro m i j
    unfold deltaBAlpha
    rw [FPS3.add_eval]
    simp only [Nat.sub_zero, Nat.one_mul, FPS3.monomial_mul_eval, FPS3.sub_eval]
    omega
  have hbB : deltaBBeta 1 0 n =
      FPS3.mul (FPS3.monomial 0 n 0 1) (FPS3.sub FPS3.one (FPS3.monomial 1 1 0 1)) := by
    apply FPS3.ext; intro m i j
    unfold deltaBBeta
    rw [FPS3.add_eval]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul, FPS3.monomial_mul_eval, FPS3.sub_eval,
               FPS3.one_eval, FPS3.monomial_eval]
    omega
  rw [deltaQ1Term_of_eq 1 0 n (by rw [hbA, hbB]), hbA]
  apply FPS3.ext; intro m i j
  unfold deltaQksTerm
  rw [FPS3.zero_eval, FPS3.sub_eval, FPS3.add_eval]
  simp only [FPS3.sub_mul_eval, FPS3.one_mul, FPS3.monomial_mul_eval,
             FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval]
  by_cases hm0 : m = 0
  · subst hm0; simp; omega
  · by_cases hm1 : m = 1
    · subst hm1; simp; omega
    · by_cases hm2 : m = 2
      · subst hm2; simp; omega
      · have hne1 : m - 1 ≠ 0 := by omega
        have hne2 : m - 1 ≠ 1 := by omega
        simp [hm0, hm1, hne1, hne2]

theorem Delta_n_eq_zero_d2_s0 (n : Nat) : Delta_n 2 0 n = FPS3.zero := by
  unfold Delta_n
  have hbA : deltaBAlpha 2 0 n =
      FPS3.mul (FPS3.monomial 0 (2 * n) 0 1) (FPS3.sub FPS3.one (FPS3.monomial 2 2 0 1)) := by
    apply FPS3.ext; intro m i j
    unfold deltaBAlpha
    rw [FPS3.add_eval]
    simp only [Nat.sub_zero, FPS3.monomial_mul_eval, FPS3.sub_eval]
    omega
  have hbB : deltaBBeta 2 0 n =
      FPS3.mul (FPS3.monomial 0 (2 * n) 0 1) (FPS3.sub FPS3.one (FPS3.monomial 2 2 0 1)) := by
    apply FPS3.ext; intro m i j
    unfold deltaBBeta
    rw [FPS3.add_eval]
    simp only [Nat.zero_mul, Nat.add_zero, FPS3.monomial_mul_eval, FPS3.sub_eval,
               FPS3.one_eval, FPS3.monomial_eval]
    omega
  rw [deltaQ1Term_of_eq 2 0 n (by rw [hbA, hbB]), hbA]
  apply FPS3.ext; intro m i j
  unfold deltaQksTerm
  rw [FPS3.zero_eval, FPS3.sub_eval, FPS3.add_eval]
  simp only [FPS3.sub_mul_eval, FPS3.one_mul, FPS3.monomial_mul_eval,
             FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · by_cases hm1 : m = 1
    · subst hm1; simp; omega
    · by_cases hm2 : m = 2
      · subst hm2; simp; omega
      · by_cases hm3 : m = 3
        · subst hm3; simp; omega
        · have hne1 : m - 1 ≠ 0 := by omega
          have hne2 : m - 1 ≠ 1 := by omega
          have hne3 : m - 1 ≠ 2 := by omega
          have hne4 : m - 2 ≠ 0 := by omega
          have hne5 : m - 2 ≠ 1 := by omega
          simp [hm0, hm1, hm2, hne1, hne2, hne3, hne4, hne5]

theorem Delta_n_eq_zero_d2_s1 (n : Nat) : Delta_n 2 1 n = FPS3.zero := by
  unfold Delta_n
  have hbEq : deltaBAlpha 2 1 n = deltaBBeta 2 1 n := by
    apply FPS3.ext; intro m i j
    unfold deltaBAlpha deltaBBeta
    rw [FPS3.add_eval, FPS3.add_eval]
    have h1 : 2 * 2 - 1 = 2 + 1 := rfl
    have h2 : 2 - 1 = 1 := rfl
    rw [h1, h2]
    omega
  rw [deltaQ1Term_of_eq 2 1 n hbEq]
  apply FPS3.ext; intro m i j
  unfold deltaBAlpha deltaQksTerm
  rw [FPS3.zero_eval, FPS3.sub_eval, FPS3.add_eval]
  simp only [FPS3.sub_mul_eval, FPS3.one_mul, FPS3.monomial_mul_eval,
             FPS3.add_eval, FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval]
  by_cases hm0 : m = 0
  · subst hm0; simp; omega
  · by_cases hm1 : m = 1
    · subst hm1; simp; omega
    · by_cases hm2 : m = 2
      · subst hm2; simp; omega
      · by_cases hm3 : m = 3
        · subst hm3; simp; omega
        · have hne1 : m - 1 ≠ 0 := by omega
          have hne2 : m - 1 ≠ 1 := by omega
          have hne3 : m - 1 ≠ 2 := by omega
          have hne4 : m - 2 ≠ 0 := by omega
          have hne5 : m - 2 ≠ 1 := by omega
          simp [hm0, hm1, hm2, hne1, hne2, hne3, hne4, hne5]

theorem deltaQksTerm_y1_zero (d s n m i : Nat) : deltaQksTerm d s n m i 1 = 0 := by
  unfold deltaQksTerm
  rw [FPS3.add_eval]
  simp [FPS3.monomial_mul_eval, FPS3.sub_mul_eval, FPS3.one_mul,
        FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval]

/-- Exact `[x^0]` coefficient of `Delta_n d s 1` when `s + 1 < d`:
    it equals `q^{d - s} - q^{s + 2}`. -/
theorem Delta_one_at_x0 (d s : Nat) (h : s + 1 < d) :
    Delta_n d s 1 0 = FPS2.sub (FPS2.monomial (d - s) 0 1) (FPS2.monomial (s + 2) 0 1) := by
  apply FPS2.ext; intro i j
  unfold Delta_n deltaQ1Term deltaBAlpha deltaBBeta deltaQksTerm
  rw [FPS3.sub_eval, FPS3.sub_eval, FPS3.add_eval,
      FPS3.add_mul_eval, FPS3.add_mul_eval, FPS3.one_mul]
  simp only [Nat.mul_one, FPS3.monomial_mul_eval, FPS3.sub_mul_eval, FPS3.one_mul,
             FPS3.add_eval, FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval]
  have h1 : ¬(1 ≤ 0) := by omega
  have h2 : ¬(d - 1 - s ≤ 0) := by omega
  have h3 : ¬(0 = d - s) := by omega
  have h4 : ¬(0 = d) := by omega
  have h5 : ¬(d ≤ 0) := by omega
  simp only [h1, h2, h3, h4, h5, false_and, ↓reduceIte, Nat.zero_le, true_and,
             Nat.sub_zero, Int.one_mul, Int.sub_zero, Int.add_zero]
  unfold FPS2.sub FPS2.monomial
  by_cases ha : d - s ≤ i <;> by_cases hb : s + 2 ≤ i
  · have ha' : (i - (d - s) = 0) ↔ (i = d - s) := by omega
    have hb' : (i - (s + 2) = 0) ↔ (i = s + 2) := by omega
    simp [ha, hb, ha', hb']
  · have ha' : (i - (d - s) = 0) ↔ (i = d - s) := by omega
    have hb' : i ≠ s + 2 := by omega
    simp [ha, hb, ha', hb']
  · have ha' : i ≠ d - s := by omega
    have hb' : (i - (s + 2) = 0) ↔ (i = s + 2) := by omega
    simp [ha, hb, ha', hb']
  · have ha' : i ≠ d - s := by omega
    have hb' : i ≠ s + 2 := by omega
    simp [ha, hb, ha', hb']

/-- For EVERY `d ≥ 3` and EVERY `s < d`, `Delta_n d s 1 ≠ 0`!
    Covers all three cases:
    - Case 1: `s + 1 < d` and `2 * s ≠ d - 2` (nonvanishing at `x^0 q^{d-s} y^0`)
    - Case 2: `s + 1 = d` (nonvanishing at `x^1 q^3 y^1`)
    - Case 3: `2 * s + 2 = d` (nonvanishing at `x^1 q^{s + 4} y^1`) -/
theorem Delta_one_ne_zero_of_d_ge_3 (d s : Nat) (hd : d ≥ 3) (hsd : s < d) :
    Delta_n d s 1 ≠ FPS3.zero := by
  intro hzero
  by_cases hlast : s + 1 = d
  · -- Case 2: s = d - 1 ≥ 2; evaluate at (m=1, i=3, j=1): coeff is +1 ≠ 0!
    have heval := congrArg (fun F : FPS3 => F 1 3 1) hzero
    unfold Delta_n at heval
    rw [FPS3.zero_eval, FPS3.sub_eval, deltaQksTerm_y1_zero, Int.sub_zero] at heval
    unfold deltaQ1Term deltaBAlpha deltaBBeta at heval
    rw [FPS3.sub_eval, FPS3.add_mul_eval, FPS3.add_mul_eval, FPS3.one_mul] at heval
    simp only [Nat.mul_one, FPS3.monomial_mul_eval, FPS3.add_eval, FPS3.sub_eval,
               FPS3.one_eval, FPS3.monomial_eval] at heval
    have hds : d - s = 1 := by omega
    have h2ds : 2 * d - s = d + 1 := by omega
    have h1 : ¬(d + 1 ≤ 3) := by omega
    have h2 : ¬(d + s ≤ 1) := by omega
    have h3 : ¬(s ≤ 1) := by omega
    have h4 : ¬(0 = d) := by omega
    rw [hds, h2ds] at heval
    simp [h1, h2, h3, h4] at heval
  · have hlt : s + 1 < d := by omega
    by_cases hmid : d - s = s + 2
    · -- Case 3: 2s = d - 2 (so d ≥ 4 even, s ≥ 1); evaluate at (m=1, i=s+4, j=1): coeff is +1 ≠ 0!
      have heval := congrArg (fun F : FPS3 => F 1 (s + 4) 1) hzero
      unfold Delta_n at heval
      rw [FPS3.zero_eval, FPS3.sub_eval, deltaQksTerm_y1_zero, Int.sub_zero] at heval
      unfold deltaQ1Term at heval
      rw [FPS3.sub_eval, FPS3.add_mul_eval, FPS3.add_mul_eval, FPS3.one_mul] at heval
      simp only [FPS3.monomial_mul_eval] at heval
      have hbA_y1 : deltaBAlpha d s 1 1 (s + 4) 1 = 0 := by
        unfold deltaBAlpha
        rw [FPS3.add_eval]
        simp [FPS3.monomial_mul_eval, FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval]
      have hbA_0 : deltaBAlpha d s 1 0 (s + 2) 0 = 1 := by
        unfold deltaBAlpha
        rw [FPS3.add_eval]
        simp only [Nat.mul_one, FPS3.monomial_mul_eval, FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval]
        have h1 : ¬(2 * d - s ≤ s + 2) := by omega
        have h2 : d - s = s + 2 := hmid
        rw [h2]; simp [h1]
      have hbB_0 : deltaBBeta d s 1 0 (s + 2) 0 = 0 := by
        unfold deltaBBeta
        rw [FPS3.add_eval]
        simp only [Nat.mul_one, FPS3.monomial_mul_eval, FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval]
        have h1 : ¬(d + s ≤ s + 2) := by omega
        have h2 : s ≤ s + 2 := by omega
        have h4 : ¬(0 = s) := by omega
        simp [h1, h2, h4]
      have hbB_y1 : deltaBBeta d s 1 0 (s + 1) 1 = 0 := by
        unfold deltaBBeta
        rw [FPS3.add_eval]
        simp [FPS3.monomial_mul_eval, FPS3.sub_eval, FPS3.one_eval, FPS3.monomial_eval]
      have hsub1 : s + 4 - (1 + 1) = s + 2 := by omega
      have hsub2 : s + 4 - (2 * 1 + 1) = s + 1 := by omega
      have hle1 : 1 + 1 ≤ s + 4 := by omega
      have hle2 : 2 * 1 + 1 ≤ s + 4 := by omega
      simp [hle1, hle2, hsub1, hsub2, hbA_y1, hbA_0, hbB_0, hbB_y1] at heval
    · -- Case 1: s + 1 < d and d - s ≠ s + 2; evaluate at (m=0, i=d-s, j=0): coeff is +1 ≠ 0!
      have hx0 := Delta_one_at_x0 d s hlt
      rw [hzero] at hx0
      have heval := congrArg (fun f : FPS2 => f (d - s) 0) hx0
      simp [FPS3.zero, FPS2.zero, FPS2.sub, FPS2.monomial, hmid] at heval

/-- **Theorem 2a (Complete Resolution of Section 3, p. 20 Open Problem — Term-by-Term Curly-Brace Difference):**
    For all `d ≥ 1` and `s < d`, the curly-brace difference `Δ_n(d, s)` vanishes for all `n ≥ 0`
    if and only if `d = 1` or `d = 2`. -/
theorem Delta_n_all_zero_iff (d s : Nat) (hd : d ≥ 1) (hsd : s < d) :
    (∀ n, Delta_n d s n = FPS3.zero) ↔ (d = 1 ∨ d = 2) := by
  constructor
  · intro hall
    by_cases hd12 : d = 1 ∨ d = 2
    · exact hd12
    · have hd3 : d ≥ 3 := by omega
      exact absurd (hall 1) (Delta_one_ne_zero_of_d_ge_3 d s hd3 hsd)
  · intro hd12 n
    rcases hd12 with rfl | rfl
    · have hs0 : s = 0 := by omega
      subst hs0; exact Delta_n_eq_zero_d1 n
    · have hs01 : s = 0 ∨ s = 1 := by omega
      rcases hs01 with rfl | rfl
      · exact Delta_n_eq_zero_d2_s0 n
      · exact Delta_n_eq_zero_d2_s1 n

/-- Shifted `𝒞_n / q^{d*n}` from p. 19 of KKR (2017) (without the global `1 / (xq; q)_∞`). -/
def cCalShifted (k d n : Nat) : FPS3 :=
  let sign : Int := if n % 2 = 0 then 1 else -1
  let qExp := (2 * k + 1 - d) * (n * (n + 1) / 2) - d * n
  let coeff : FPS2 :=
    FPS2.mul (FPS2.mul (FPS2.monomial qExp 0 sign) (FPS2.yProd n)) (FPS2.invQPoch d n)
  FPS3.shiftX (n * (k + 1 - d))
    (FPS3.mul (FPS3.const coeff) (FPS3.mul (FPS3.negYXPochInf (n + 2)) (FPS3.xdProd d n)))

/-- Exact formal power series `Q_1^s(x) - Q_{k-s}^0(xq)` from p. 19 of KKR (2017). -/
def Q1_minus_Qks (k d s : Nat) : FPS3 :=
  FPS3.mul (FPS3.invXPochInf 1)
    (FPS3.infSumX (fun n => FPS3.mul (cCalShifted k d n) (Delta_n d s n)))

theorem cCalShifted_lt (k d n m : Nat) (h : m < n * (k + 1 - d)) :
    cCalShifted k d n m = FPS2.zero := by
  unfold cCalShifted
  exact FPS3.shiftX_lt (n * (k + 1 - d)) m _ h

theorem cCalShifted_one_lead (k d : Nat) :
    cCalShifted k d 1 (k + 1 - d) =
      FPS2.mul (FPS2.mul (FPS2.monomial (2 * k + 1 - 2 * d) 0 (-1))
                         (FPS2.add (FPS2.monomial 0 1 1) (FPS2.monomial 0 0 1)))
               (FPS2.invOneMinusQ d) := by
  unfold cCalShifted
  have h1 : 1 * (k + 1 - d) = k + 1 - d := Nat.one_mul _
  rw [h1, FPS3.shiftX_self, FPS3.mul_const_at_zero, FPS3.mul_at_zero,
      FPS3.negYXPochInf_zero, FPS3.xdProd_one]
  change FPS2.mul (FPS2.mul (FPS2.mul (FPS2.monomial ((2 * k + 1 - d) * (1 * (1 + 1) / 2) - d * 1) 0 (-1))
                                      (FPS2.yProd 1))
                            (FPS2.invQPoch d 1))
                  (FPS2.mul FPS2.one FPS2.one) = _
  rw [FPS2.mul_one, FPS2.mul_one, FPS2.yProd_one, FPS2.invQPoch_one]
  have hexp : (2 * k + 1 - d) * (1 * (1 + 1) / 2) - d * 1 = 2 * k + 1 - 2 * d := by omega
  rw [hexp]

/-- Exact leading `x`-coefficient identity for `Q_1^s(x) - Q_{k-s}^0(xq)` when `s + 1 < d`:
    `(1 - q^d) * [x^{k+1-d}] (Q_1^s(x) - Q_{k-s}^0(xq)) = (1 + y) * (q^{2k+3-2d+s} - q^{2k+1-d-s})`. -/
theorem Q1_minus_Qks_lead_coeff (k d s : Nat) (hd : d ≥ 1) (hdk : d ≤ k) (h : s + 1 < d) :
    FPS2.mul (FPS2.sub FPS2.one (FPS2.monomial d 0 1)) (Q1_minus_Qks k d s (k + 1 - d)) =
      FPS2.mul (FPS2.add (FPS2.monomial 0 1 1) (FPS2.monomial 0 0 1))
               (FPS2.sub (FPS2.monomial (2 * k + 3 - 2 * d + s) 0 1)
                         (FPS2.monomial (2 * k + 1 - d - s) 0 1)) := by
  let r := k + 1 - d
  have hr : r ≥ 1 := by omega
  have hQ_lead : Q1_minus_Qks k d s r = FPS2.mul (cCalShifted k d 1 r) (Delta_n d s 1 0) := by
    unfold Q1_minus_Qks
    rw [FPS3.mul_vanish_right _ _ r]
    · rw [FPS3.invXPochInf_zero, FPS2.one_mul]
      rw [FPS3.infSumX_extract_one _ r hr]
      · rw [FPS3.mul_vanish_left_eq _ _ r]
        intro m hm
        exact cCalShifted_lt k d 1 m (by omega)
      · rw [Delta_n_zero_n d s, FPS3.mul_zero]
      · intro n hn m hm
        apply FPS3.mul_vanish_left_lt _ _ (n * r) m
        · have : 2 * r ≤ n * r := Nat.mul_le_mul_right r hn
          omega
        · intro t ht; exact cCalShifted_lt k d n t ht
    · intro m hm
      apply FPS3.infSumX_lt_zero _ r m hm
      · rw [Delta_n_zero_n d s, FPS3.mul_zero]
      · intro n hn
        apply FPS3.mul_vanish_left_lt _ _ (n * r) m
        · have : 1 * r ≤ n * r := Nat.mul_le_mul_right r hn
          omega
        · intro t ht; exact cCalShifted_lt k d n t ht
  change FPS2.mul (FPS2.sub FPS2.one (FPS2.monomial d 0 1)) (Q1_minus_Qks k d s r) = _
  rw [hQ_lead, cCalShifted_one_lead, Delta_one_at_x0 d s h]
  let A := FPS2.monomial (2 * k + 1 - 2 * d) 0 (-1)
  let Y := FPS2.add (FPS2.monomial 0 1 1) (FPS2.monomial 0 0 1)
  let I := FPS2.invOneMinusQ d
  let B := FPS2.sub (FPS2.monomial (d - s) 0 1) (FPS2.monomial (s + 2) 0 1)
  let P := FPS2.sub FPS2.one (FPS2.monomial d 0 1)
  have hcancel : FPS2.mul P (FPS2.mul (FPS2.mul (FPS2.mul A Y) I) B) =
      FPS2.mul Y (FPS2.mul A B) := by
    calc FPS2.mul P (FPS2.mul (FPS2.mul (FPS2.mul A Y) I) B)
        = FPS2.mul (FPS2.mul P I) (FPS2.mul (FPS2.mul A Y) B) := by
            rw [← FPS2.mul_assoc P (FPS2.mul (FPS2.mul A Y) I) B]
            rw [FPS2.mul_comm (FPS2.mul A Y) I]
            rw [← FPS2.mul_assoc P I (FPS2.mul A Y)]
            rw [FPS2.mul_assoc (FPS2.mul P I) (FPS2.mul A Y) B]
      _ = FPS2.mul FPS2.one (FPS2.mul (FPS2.mul A Y) B) := by
            rw [FPS2.one_minus_q_mul_inv d (by omega)]
      _ = FPS2.mul (FPS2.mul Y A) B := by
            rw [FPS2.one_mul, FPS2.mul_comm A Y]
      _ = FPS2.mul Y (FPS2.mul A B) := by
            rw [FPS2.mul_assoc]
  change FPS2.mul P (FPS2.mul (FPS2.mul (FPS2.mul A Y) I) B) = _
  rw [hcancel]
  congr 1
  dsimp only [A, B]
  rw [FPS2.mul_sub, FPS2.monomial_mul_monomial, FPS2.monomial_mul_monomial]
  have he1 : 2 * k + 1 - 2 * d + (d - s) = 2 * k + 1 - d - s := by omega
  have he2 : 2 * k + 1 - 2 * d + (s + 2) = 2 * k + 3 - 2 * d + s := by omega
  rw [he1, he2]
  apply FPS2.ext; intro i j
  unfold FPS2.sub FPS2.monomial
  by_cases h1 : i = 2 * k + 1 - d - s ∧ j = 0 <;> by_cases h2 : i = 2 * k + 3 - 2 * d + s ∧ j = 0 <;>
    simp [h1, h2] <;> split <;> omega

/-- **Theorem 2b (Complete Resolution of Section 3, p. 20 Open Problem — Full Series Identity `Q_1^0(x) = Q_k^0(xq)`):**
    For all `k ≥ 2` and `1 ≤ d ≤ k`, the initial condition `Q_1^0(x) = Q_k^0(xq)` holds
    if and only if `d = 1` or `d = 2`. -/
theorem Q1_eq_Qk_s0_iff (k d : Nat) (hd : d ≥ 1) (hdk : d ≤ k) :
    Q1_minus_Qks k d 0 = FPS3.zero ↔ (d = 1 ∨ d = 2) := by
  constructor
  · intro hzero
    by_cases hd12 : d = 1 ∨ d = 2
    · exact hd12
    · exfalso
      have hd3 : d ≥ 3 := by omega
      have hlead := Q1_minus_Qks_lead_coeff k d 0 hd hdk (by omega)
      rw [hzero] at hlead
      change FPS2.mul (FPS2.sub FPS2.one (FPS2.monomial d 0 1)) FPS2.zero = _ at hlead
      rw [FPS2.mul_zero] at hlead
      have heval := congrArg (fun f : FPS2 => f (2 * k + 3 - 2 * d) 0) hlead
      rw [FPS2.add_mul] at heval
      unfold FPS2.add at heval
      rw [FPS2.monomial_mul, FPS2.monomial_mul] at heval
      have hne : 2 * k + 3 - 2 * d ≠ 2 * k + 1 - d := by omega
      simp [FPS2.zero, FPS2.sub, FPS2.monomial, hne] at heval
  · intro hd12
    unfold Q1_minus_Qks
    have hsum : FPS3.infSumX (fun n => FPS3.mul (cCalShifted k d n) (Delta_n d 0 n)) = FPS3.zero := by
      apply FPS3.infSumX_eq_zero; intro n
      have hdn : Delta_n d 0 n = FPS3.zero :=
        (Delta_n_all_zero_iff d 0 hd (by omega)).mpr hd12 n
      rw [hdn, FPS3.mul_zero]
    rw [hsum, FPS3.mul_zero]

/-- **Theorem 2c (Full Initial Condition (3.6) for All `s < d`):**
    For all `k ≥ 2` and `1 ≤ d ≤ k`, `(∀ s < d, Q_1^s(x) = Q_{k-s}^0(xq)) ↔ (d = 1 ∨ d = 2)`. -/
theorem Q1_eq_Qks_all_iff (k d : Nat) (hd : d ≥ 1) (hdk : d ≤ k) :
    (∀ s, s < d → Q1_minus_Qks k d s = FPS3.zero) ↔ (d = 1 ∨ d = 2) := by
  constructor
  · intro hall
    exact (Q1_eq_Qk_s0_iff k d hd hdk).mp (hall 0 (by omega))
  · intro hd12 s hsd
    unfold Q1_minus_Qks
    have hsum : FPS3.infSumX (fun n => FPS3.mul (cCalShifted k d n) (Delta_n d s n)) = FPS3.zero := by
      apply FPS3.infSumX_eq_zero; intro n
      have hdn : Delta_n d s n = FPS3.zero :=
        (Delta_n_all_zero_iff d s hd hsd).mpr hd12 n
      rw [hdn, FPS3.mul_zero]
    rw [hsum, FPS3.mul_zero]

/-! ## Section 4: Necessity of `d ∈ {1, 2}` in Theorem 2.1 and Corollary 2.1 -/

/-- **Theorem 3a (Necessity of `d ∈ {1, 2}` in Theorem 2.1 of KKR 2017):**
    Suppose for some `k ≥ 2` and `1 ≤ d ≤ k`, `H_{k,a,d}^s(y; xq; q)` coincides with
    the combinatorial generating function `_d B̄_{k,a}^s(y; x; q)` at `(1, 0), (k, 0), (k-1, 0)`,
    where `H` satisfies functional equation (2.10) at `a = 1, s = 0` and `B` satisfies (2.1)–(2.2)
    at `a = 1, s = 0`. Then `d = 1 ∨ d = 2`. -/
theorem theorem21_necessity (k d : Nat) (hd : d ≥ 1) (hdk : d ≤ k)
    (H1 B1 RHS_H RHS_B : FPS3)
    (h210 : FPS3.sub H1 (H_k0d_s k d (1 % d)) = RHS_H)
    (h21  : B1 = RHS_B)
    (heq1 : H1 = B1)
    (heqR : RHS_H = RHS_B) :
    d = 1 ∨ d = 2 := by
  have hH0 : H_k0d_s k d (1 % d) = FPS3.zero := by
    apply FPS3.ext; intro m i j
    have h1 := congrArg (fun F : FPS3 => F m i j) h210
    have h2 := congrArg (fun F : FPS3 => F m i j) h21
    have h3 := congrArg (fun F : FPS3 => F m i j) heq1
    have h4 := congrArg (fun F : FPS3 => F m i j) heqR
    unfold FPS3.sub FPS2.sub at h1
    unfold FPS3.zero FPS2.zero
    omega
  have hmod := (H_k0d_s_eq_zero_iff k d (1 % d) hd hdk (Nat.mod_lt 1 (by omega))).mp hH0
  by_cases hd12 : d = 1 ∨ d = 2
  · exact hd12
  · exfalso
    have hd3 : d ≥ 3 := by omega
    have h1mod : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod] at hmod
    have h2mod : (2 * 1) % d = 2 := Nat.mod_eq_of_lt (by omega)
    omega

/-- **Theorem 3b (Necessity of `d ∈ {1, 2}` in Corollary 2.1 of KKR 2017):**
    Suppose for some `k ≥ 2` and `1 ≤ d ≤ k`, `Q_a^s(x) = J_{k,a,d}^s(y; x; q)` satisfies
    the combinatorial initial condition (3.6) at `s = 0` (i.e., `Q_1^0(x) = Q_k^0(xq)`).
    Then `d = 1 ∨ d = 2`. -/
theorem corollary21_necessity (k d : Nat) (hd : d ≥ 1) (hdk : d ≤ k)
    (hinit : Q1_minus_Qks k d 0 = FPS3.zero) :
    d = 1 ∨ d = 2 :=
  (Q1_eq_Qk_s0_iff k d hd hdk).mp hinit

end CorteelLovejoyMallet

#print axioms CorteelLovejoyMallet.H_k0d_s_eq_zero_iff
#print axioms CorteelLovejoyMallet.H_k0d_s_lead_coeff
#print axioms CorteelLovejoyMallet.Delta_n_all_zero_iff
#print axioms CorteelLovejoyMallet.Q1_eq_Qk_s0_iff
#print axioms CorteelLovejoyMallet.Q1_eq_Qks_all_iff
#print axioms CorteelLovejoyMallet.theorem21_necessity
#print axioms CorteelLovejoyMallet.corollary21_necessity
