/-
  Complete Resolution of Open Problem 19 from:
    A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
    "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
    Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37-42, 2022,
    DOI: 10.54216/jnfs.030204.

  Open Problem 19 (p. 39):
    "Find an algorithm to compute GCD in the n-cyclic refined neutrosophic ring of integers?"

  Main Result (Sharp Dichotomy for all n >= 1):
    1. For n = 1: Z_1(I) is a Bezout ring and a GCD ring. Every pair (x, y) in Z_1(I)
       has a greatest common divisor computed explicitly by
         d_0 = gcd(x_0, y_0),  d_1 = gcd(x_0 + x_1, y_0 + y_1) - gcd(x_0, y_0),
       together with Bezout coefficients u*x + v*y = d.
    2. For every n >= 2: Z_n(I) is NOT a GCD ring (and hence NOT a Bezout ring).
       The explicit pair of regular (non-zero-divisor) elements
         X_n = n^3,   Y_n = n^3 - n*(n - 1)*(I_1 + ... + I_n)
       has NO greatest common divisor in Z_n(I). In particular, no total algorithm
       computing GCDs in Z_n(I) can exist for any n >= 2.

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace CyclicRefinedNeutrosophicGCD

/-! ## Section 1: Elementary Finite Sums over Nat -/

def sumUpTo (f : Nat → Int) : Nat → Int
  | 0 => 0
  | k + 1 => sumUpTo f k + f k

theorem sumUpTo_congr {f g : Nat → Int} {m : Nat} (h : ∀ i, i < m → f i = g i) :
    sumUpTo f m = sumUpTo g m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumUpTo_zero (m : Nat) : sumUpTo (fun _ => 0) m = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo, ih, Int.add_zero]

theorem sumUpTo_add (f g : Nat → Int) (m : Nat) :
    sumUpTo (fun i => f i + g i) m = sumUpTo f m + sumUpTo g m := by
  induction m with
  | zero => simp [sumUpTo]
  | succ k ih =>
    simp only [sumUpTo, ih]
    omega

theorem sumUpTo_neg (f : Nat → Int) (m : Nat) :
    sumUpTo (fun i => -f i) m = -sumUpTo f m := by
  induction m with
  | zero => simp [sumUpTo]
  | succ k ih =>
    simp only [sumUpTo, ih]
    omega

theorem sumUpTo_const (c : Int) (m : Nat) :
    sumUpTo (fun _ => c) m = (m : Int) * c := by
  induction m with
  | zero => simp [sumUpTo]
  | succ k ih =>
    simp only [sumUpTo, ih]
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, Int.add_mul, Int.one_mul]

theorem sumUpTo_mul_left (c : Int) (f : Nat → Int) (m : Nat) :
    sumUpTo (fun i => c * f i) m = c * sumUpTo f m := by
  induction m with
  | zero => simp [sumUpTo]
  | succ k ih =>
    simp only [sumUpTo, ih, Int.mul_add]

theorem sumUpTo_mul_right (f : Nat → Int) (c : Int) (m : Nat) :
    sumUpTo (fun i => f i * c) m = sumUpTo f m * c := by
  induction m with
  | zero => simp [sumUpTo]
  | succ k ih =>
    simp only [sumUpTo, ih, Int.add_mul]

theorem sumUpTo_swap (F : Nat → Nat → Int) (m1 m2 : Nat) :
    sumUpTo (fun i => sumUpTo (fun j => F i j) m2) m1 =
      sumUpTo (fun j => sumUpTo (fun i => F i j) m1) m2 := by
  induction m1 with
  | zero =>
    simp only [sumUpTo]
    symm
    exact sumUpTo_zero m2
  | succ k ih =>
    simp only [sumUpTo, ih]
    rw [← sumUpTo_add]

theorem sumUpTo_split (f : Nat → Int) {a b : Nat} (h : a ≤ b) :
    sumUpTo f b = sumUpTo f a + sumUpTo (fun i => f (a + i)) (b - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => simp [sumUpTo]
  | succ k ih =>
    have h1 : a + (k + 1) = (a + k) + 1 := by omega
    rw [h1]
    simp only [sumUpTo]
    rw [ih]
    omega

theorem sumUpTo_single (f : Nat → Int) {k m : Nat} (hk : k < m)
    (hzero : ∀ i, i < m → i ≠ k → f i = 0) :
    sumUpTo f m = f k := by
  induction m with
  | zero => omega
  | succ j ih =>
    simp only [sumUpTo]
    by_cases hkj : k = j
    · subst hkj
      have hprev : sumUpTo f k = 0 := by
        rw [sumUpTo_congr (g := fun _ => 0) (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (by omega))]
        exact sumUpTo_zero k
      rw [hprev, Int.zero_add]
    · have hklt : k < j := by omega
      have hfj : f j = 0 := hzero j (Nat.lt_succ_self j) (fun h => hkj h.symm)
      rw [ih hklt (fun i hi hne => hzero i (Nat.lt_succ_of_lt hi) hne), hfj, Int.add_zero]

theorem sumUpTo_rev (f : Nat → Int) (m : Nat) :
    sumUpTo (fun i => f (m - 1 - i)) m = sumUpTo f m := by
  induction m generalizing f with
  | zero => rfl
  | succ k ih =>
    have hsplit := sumUpTo_split (fun i => f (k - i)) (a := 1) (b := k + 1) (by omega)
    have hlhs : sumUpTo (fun i => f (k + 1 - 1 - i)) (k + 1) =
        sumUpTo (fun i => f (k - i)) (k + 1) := by
      apply sumUpTo_congr
      intro i _
      rfl
    rw [hlhs, hsplit]
    have h1 : sumUpTo (fun i => f (k - i)) 1 = f k := by
      simp [sumUpTo]
    have h2 : k + 1 - 1 = k := by omega
    rw [h1, h2]
    have h3 : sumUpTo (fun i => f (k - (1 + i))) k =
        sumUpTo (fun i => f (k - 1 - i)) k := by
      apply sumUpTo_congr
      intro i _
      have : k - (1 + i) = k - 1 - i := by omega
      rw [this]
    rw [h3, ih f]
    simp only [sumUpTo]
    omega

theorem sumUpTo_cyclic_shift_sub (f : Nat → Int) {n k : Nat} (hk : k < n) :
    sumUpTo (fun i => f ((k + n - i) % n)) n = sumUpTo f n := by
  have h1 := sumUpTo_split (fun i => f ((k + n - i) % n)) (a := k + 1) (b := n) (by omega)
  rw [h1]
  have hpart1 : sumUpTo (fun i => f ((k + n - i) % n)) (k + 1) = sumUpTo f (k + 1) := by
    have hcongr : sumUpTo (fun i => f ((k + n - i) % n)) (k + 1) =
        sumUpTo (fun i => f (k + 1 - 1 - i)) (k + 1) := by
      apply sumUpTo_congr
      intro i hi
      have hmod : (k + n - i) % n = k - i := by
        have : k + n - i = (k - i) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have : k + 1 - 1 - i = k - i := by omega
      rw [this]
    rw [hcongr, sumUpTo_rev]
  have hpart2 : sumUpTo (fun i => f ((k + n - (k + 1 + i)) % n)) (n - (k + 1)) =
      sumUpTo (fun i => f ((k + 1) + i)) (n - (k + 1)) := by
    have hcongr : sumUpTo (fun i => f ((k + n - (k + 1 + i)) % n)) (n - (k + 1)) =
        sumUpTo (fun i => f ((k + 1) + ((n - (k + 1)) - 1 - i))) (n - (k + 1)) := by
      apply sumUpTo_congr
      intro i hi
      have hlt : k + n - (k + 1 + i) < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have heq : k + n - (k + 1 + i) = (k + 1) + ((n - (k + 1)) - 1 - i) := by omega
      rw [heq]
    rw [hcongr]
    exact sumUpTo_rev (fun j => f ((k + 1) + j)) (n - (k + 1))
  rw [hpart1, hpart2, ← sumUpTo_split f (a := k + 1) (b := n) (by omega)]

theorem sumUpTo_cyclic_shift_add (f : Nat → Int) {n k : Nat} (hk : k < n) :
    sumUpTo (fun i => f ((i + k) % n)) n = sumUpTo f n := by
  have h1 := sumUpTo_split (fun i => f ((i + k) % n)) (a := n - k) (b := n) (by omega)
  rw [h1]
  have hpart1 : sumUpTo (fun i => f ((i + k) % n)) (n - k) =
      sumUpTo (fun i => f (k + i)) (n - k) := by
    apply sumUpTo_congr
    intro i hi
    have hlt : i + k < n := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.add_comm]
  have hpart2 : sumUpTo (fun i => f (((n - k) + i + k) % n)) (n - (n - k)) =
      sumUpTo f k := by
    have hlen : n - (n - k) = k := by omega
    rw [hlen]
    apply sumUpTo_congr
    intro i hi
    have heq : (n - k) + i + k = i + n := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hpart1, hpart2]
  have hsplit := sumUpTo_split f (a := k) (b := n) (by omega)
  rw [hsplit]
  omega

/-! ## Section 2: Cyclic Group Ring Z[C_n] -/

structure CyclicGroupRing (n : Nat) where
  coeff : Fin n → Int

namespace CyclicGroupRing

@[ext]
theorem ext {n : Nat} {a b : CyclicGroupRing n}
    (h : ∀ k : Fin n, a.coeff k = b.coeff k) : a = b := by
  cases a
  cases b
  congr
  funext k
  exact h k

def zero (n : Nat) : CyclicGroupRing n := ⟨fun _ => 0⟩

def one (n : Nat) : CyclicGroupRing n :=
  ⟨fun k => if k.val = 0 then 1 else 0⟩

def add {n : Nat} (a b : CyclicGroupRing n) : CyclicGroupRing n :=
  ⟨fun k => a.coeff k + b.coeff k⟩

def neg {n : Nat} (a : CyclicGroupRing n) : CyclicGroupRing n :=
  ⟨fun k => -a.coeff k⟩

def sub {n : Nat} (a b : CyclicGroupRing n) : CyclicGroupRing n :=
  ⟨fun k => a.coeff k - b.coeff k⟩

def smul {n : Nat} (c : Int) (a : CyclicGroupRing n) : CyclicGroupRing n :=
  ⟨fun k => c * a.coeff k⟩

def getCoeff {n : Nat} (a : CyclicGroupRing n) (i : Nat) : Int :=
  if h : i < n then a.coeff ⟨i, h⟩ else 0

def mul {n : Nat} (a b : CyclicGroupRing n) : CyclicGroupRing n :=
  ⟨fun k => sumUpTo (fun i => getCoeff a i * getCoeff b ((k.val + n - i) % n)) n⟩

def norm (n : Nat) : CyclicGroupRing n := ⟨fun _ => 1⟩

def aug {n : Nat} (a : CyclicGroupRing n) : Int :=
  sumUpTo (fun i => getCoeff a i) n

theorem add_comm {n : Nat} (a b : CyclicGroupRing n) : add a b = add b a := by
  ext k; simp [add, Int.add_comm]

theorem add_assoc {n : Nat} (a b c : CyclicGroupRing n) :
    add (add a b) c = add a (add b c) := by
  ext k; simp [add, Int.add_assoc]

theorem zero_add {n : Nat} (a : CyclicGroupRing n) : add (zero n) a = a := by
  ext k; simp [add, zero]

theorem add_neg {n : Nat} (a : CyclicGroupRing n) : add a (neg a) = zero n := by
  ext k; simp only [add, neg, zero]; omega

theorem smul_add {n : Nat} (c : Int) (a b : CyclicGroupRing n) :
    smul c (add a b) = add (smul c a) (smul c b) := by
  ext k; simp [smul, add, Int.mul_add]

theorem add_smul {n : Nat} (c d : Int) (a : CyclicGroupRing n) :
    smul (c + d) a = add (smul c a) (smul d a) := by
  ext k; simp [smul, add, Int.add_mul]

theorem smul_smul {n : Nat} (c d : Int) (a : CyclicGroupRing n) :
    smul c (smul d a) = smul (c * d) a := by
  ext k; simp [smul, Int.mul_assoc]

theorem one_smul {n : Nat} (a : CyclicGroupRing n) : smul 1 a = a := by
  ext k; simp [smul]

theorem mul_comm {n : Nat} (a b : CyclicGroupRing n) : mul a b = mul b a := by
  ext k
  simp only [mul]
  have hshift := sumUpTo_cyclic_shift_sub
    (fun j => getCoeff b j * getCoeff a ((k.val + n - j) % n)) k.isLt
  rw [← hshift]
  apply sumUpTo_congr
  intro i hi
  have hinv : (k.val + n - (k.val + n - i) % n) % n = i := by
    by_cases hik : i ≤ k.val
    · have h1 : (k.val + n - i) % n = k.val - i := by
        have : k.val + n - i = (k.val - i) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : k.val + n - (k.val - i) = i + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · have h1 : (k.val + n - i) % n = k.val + n - i :=
        Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have : k.val + n - (k.val + n - i) = i := by omega
      rw [this, Nat.mod_eq_of_lt hi]
  rw [hinv, Int.mul_comm]

theorem mul_add {n : Nat} (a b c : CyclicGroupRing n) :
    mul a (add b c) = add (mul a b) (mul a c) := by
  ext k
  simp only [mul, add]
  rw [← sumUpTo_add]
  apply sumUpTo_congr
  intro i hi
  have hmod : (k.val + n - i) % n < n := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  simp only [getCoeff, hi, hmod, ↓reduceDIte, Int.mul_add]

theorem add_mul {n : Nat} (a b c : CyclicGroupRing n) :
    mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, mul_add, mul_comm c a, mul_comm c b]

theorem mul_sub {n : Nat} (a b c : CyclicGroupRing n) :
    mul a (sub b c) = sub (mul a b) (mul a c) := by
  ext k
  simp only [mul, sub]
  have hneg : -sumUpTo (fun i => getCoeff a i * getCoeff c ((k.val + n - i) % n)) n =
      sumUpTo (fun i => -(getCoeff a i * getCoeff c ((k.val + n - i) % n))) n :=
    (sumUpTo_neg _ n).symm
  rw [Int.sub_eq_add_neg, hneg, ← sumUpTo_add]
  apply sumUpTo_congr
  intro i hi
  have hmod : (k.val + n - i) % n < n := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  simp only [getCoeff, hi, hmod, ↓reduceDIte, Int.sub_eq_add_neg, Int.mul_add, Int.mul_neg]

theorem sub_mul {n : Nat} (a b c : CyclicGroupRing n) :
    mul (sub a b) c = sub (mul a c) (mul b c) := by
  rw [mul_comm, mul_sub, mul_comm c a, mul_comm c b]

theorem smul_mul {n : Nat} (c : Int) (a b : CyclicGroupRing n) :
    mul (smul c a) b = smul c (mul a b) := by
  ext k
  simp only [mul, smul]
  rw [← sumUpTo_mul_left]
  apply sumUpTo_congr
  intro i hi
  simp only [getCoeff, hi, ↓reduceDIte, Int.mul_assoc]

theorem mul_smul {n : Nat} (c : Int) (a b : CyclicGroupRing n) :
    mul a (smul c b) = smul c (mul a b) := by
  rw [mul_comm, smul_mul, mul_comm]

theorem one_mul {n : Nat} (a : CyclicGroupRing n) : mul (one n) a = a := by
  ext k
  simp only [mul]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have hsingle := sumUpTo_single
    (fun i => getCoeff (one n) i * getCoeff a ((k.val + n - i) % n)) (k := 0) hn
  rw [hsingle]
  · simp only [getCoeff, hn, ↓reduceDIte, one]
    have hmod : (k.val + n - 0) % n = k.val := by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    rw [hmod]
    simp [k.isLt]
  · intro i hi hne
    simp [getCoeff, hi, one, hne]

theorem mul_one {n : Nat} (a : CyclicGroupRing n) : mul a (one n) = a := by
  rw [mul_comm, one_mul]

theorem mul_assoc {n : Nat} (a b c : CyclicGroupRing n) :
    mul (mul a b) c = mul a (mul b c) := by
  ext k
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  change sumUpTo (fun i => getCoeff (mul a b) i * getCoeff c ((k.val + n - i) % n)) n =
    sumUpTo (fun j => getCoeff a j * getCoeff (mul b c) ((k.val + n - j) % n)) n
  have hL : sumUpTo (fun i => getCoeff (mul a b) i * getCoeff c ((k.val + n - i) % n)) n =
      sumUpTo (fun i => sumUpTo (fun j =>
        getCoeff a j * getCoeff b ((i + n - j) % n) * getCoeff c ((k.val + n - i) % n)) n) n := by
    apply sumUpTo_congr
    intro i hi
    simp only [getCoeff, hi, ↓reduceDIte, mul, ← sumUpTo_mul_right]
  have hR : sumUpTo (fun j => getCoeff a j * getCoeff (mul b c) ((k.val + n - j) % n)) n =
      sumUpTo (fun j => sumUpTo (fun m =>
        getCoeff a j * (getCoeff b m * getCoeff c (((k.val + n - j) % n + n - m) % n))) n) n := by
    apply sumUpTo_congr
    intro j hj
    have hkj : (k.val + n - j) % n < n := Nat.mod_lt _ hn
    simp only [getCoeff, hkj, ↓reduceDIte, mul, ← sumUpTo_mul_left]
  rw [hL, hR, sumUpTo_swap]
  apply sumUpTo_congr
  intro j hj
  have hshift := sumUpTo_cyclic_shift_add
    (fun i => getCoeff a j * getCoeff b ((i + n - j) % n) * getCoeff c ((k.val + n - i) % n)) hj
  rw [← hshift]
  apply sumUpTo_congr
  intro m hm
  have hm1 : ((m + j) % n + n - j) % n = m := by
    by_cases hmj : m + j < n
    · rw [Nat.mod_eq_of_lt hmj]
      have : m + j + n - j = m + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
    · have hmod : (m + j) % n = m + j - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      have : m + j - n + n - j = m := by omega
      rw [this, Nat.mod_eq_of_lt hm]
  have hm2 : (k.val + n - (m + j) % n) % n = ((k.val + n - j) % n + n - m) % n := by
    have hklt := k.isLt
    by_cases hmj : m + j < n
    · rw [Nat.mod_eq_of_lt hmj]
      by_cases hjk : j ≤ k.val
      · have h1 : (k.val + n - j) % n = k.val - j := by
          have : k.val + n - j = (k.val - j) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : k.val - j + n - m = k.val + n - (m + j) := by omega
        rw [this]
      · have h1 : (k.val + n - j) % n = k.val + n - j := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have : k.val + n - j + n - m = (k.val + n - (m + j)) + n := by omega
        rw [this, Nat.add_mod_right]
    · have hmod : (m + j) % n = m + j - n := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmod]
      by_cases hjk : j ≤ k.val
      · have h1 : (k.val + n - j) % n = k.val - j := by
          have : k.val + n - j = (k.val - j) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : k.val + n - (m + j - n) = (k.val - j + n - m) + n := by omega
        rw [this, Nat.add_mod_right]
      · have h1 : (k.val + n - j) % n = k.val + n - j := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have : k.val + n - j + n - m = k.val + n - (m + j - n) := by omega
        rw [this]
  rw [hm1, hm2, Int.mul_assoc]

theorem mul_norm {n : Nat} (a : CyclicGroupRing n) :
    mul a (norm n) = smul (aug a) (norm n) := by
  ext k
  simp only [mul, smul, norm, aug, Int.mul_one]
  apply sumUpTo_congr
  intro i hi
  have hmod : (k.val + n - i) % n < n := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
  simp [getCoeff, hmod]

theorem norm_mul {n : Nat} (a : CyclicGroupRing n) :
    mul (norm n) a = smul (aug a) (norm n) := by
  rw [mul_comm, mul_norm]

theorem aug_add {n : Nat} (a b : CyclicGroupRing n) :
    aug (add a b) = aug a + aug b := by
  simp only [aug, ← sumUpTo_add]
  apply sumUpTo_congr
  intro i hi
  simp [getCoeff, hi, add]

theorem aug_sub {n : Nat} (a b : CyclicGroupRing n) :
    aug (sub a b) = aug a - aug b := by
  simp only [aug]
  have hneg : -sumUpTo (fun i => getCoeff b i) n =
      sumUpTo (fun i => -getCoeff b i) n := (sumUpTo_neg _ n).symm
  rw [Int.sub_eq_add_neg, hneg, ← sumUpTo_add]
  apply sumUpTo_congr
  intro i hi
  simp [getCoeff, hi, sub, Int.sub_eq_add_neg]

theorem aug_smul {n : Nat} (c : Int) (a : CyclicGroupRing n) :
    aug (smul c a) = c * aug a := by
  simp only [aug, ← sumUpTo_mul_left]
  apply sumUpTo_congr
  intro i hi
  simp [getCoeff, hi, smul]

theorem aug_one {n : Nat} (hn : 0 < n) : aug (one n) = 1 := by
  simp only [aug]
  rw [sumUpTo_single (fun i => getCoeff (one n) i) (k := 0) hn]
  · simp [getCoeff, hn, one]
  · intro i hi hne
    simp [getCoeff, hi, one, hne]

theorem aug_norm (n : Nat) : aug (norm n) = (n : Int) := by
  simp only [aug]
  rw [sumUpTo_congr (g := fun _ => 1) (fun i hi => by simp [getCoeff, hi, norm])]
  rw [sumUpTo_const, Int.mul_one]

theorem aug_mul {n : Nat} (a b : CyclicGroupRing n) :
    aug (mul a b) = aug a * aug b := by
  simp only [aug]
  have h1 : sumUpTo (fun k => getCoeff (mul a b) k) n =
      sumUpTo (fun k => sumUpTo (fun i =>
        getCoeff a i * getCoeff b ((k + n - i) % n)) n) n := by
    apply sumUpTo_congr
    intro k hk
    simp [getCoeff, hk, mul]
  rw [h1, sumUpTo_swap, ← sumUpTo_mul_right]
  apply sumUpTo_congr
  intro i hi
  rw [sumUpTo_mul_left]
  congr 1
  by_cases hi0 : i = 0
  · subst hi0
    apply sumUpTo_congr
    intro k hk
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hlt : n - i < n := by omega
    have hs := sumUpTo_cyclic_shift_add (fun k => getCoeff b k) hlt
    rw [← hs]
    apply sumUpTo_congr
    intro k hk
    have : k + n - i = k + (n - i) := by omega
    rw [this]

theorem smul_cancel {n : Nat} {c : Int} (hc : c ≠ 0) {a b : CyclicGroupRing n}
    (h : smul c a = smul c b) : a = b := by
  ext k
  have hk := congrArg (fun x => x.coeff k) h
  simp only [smul] at hk
  exact Int.eq_of_mul_eq_mul_left hc hk

end CyclicGroupRing

/-! ## Section 3: The n-Cyclic Refined Neutrosophic Ring of Integers Z_n(I) -/

/--
  Verbatim Definition [20] of Basheer, Ahmad, & Ali (JNFS 3(2), 2022, p. 37-38):
    Z_n(I) = { a_0 + a_1 I_1 + ... + a_n I_n : a_i in Z }
  with cyclic sub-indeterminacy multiplication I_i * I_j = I_{(i + j) mod n},
  where residue 0 mod n is represented by index n (so I_n is the idempotent
  identity of {I_1, ..., I_n}).

  In `Fin n` indexing:
    - `k.val = 0` represents the coefficient of `I_n` (since n ≡ 0 mod n),
    - `k.val = 1, ..., n - 1` represent the coefficients of `I_1, ..., I_{n-1}`.
-/
structure CyclicRefinedInt (n : Nat) where
  a0 : Int
  ind : Fin n → Int

namespace CyclicRefinedInt

@[ext]
theorem ext {n : Nat} {x y : CyclicRefinedInt n}
    (h0 : x.a0 = y.a0) (hi : ∀ k : Fin n, x.ind k = y.ind k) : x = y := by
  cases x
  cases y
  congr
  funext k
  exact hi k

def zero (n : Nat) : CyclicRefinedInt n := ⟨0, fun _ => 0⟩

def one (n : Nat) : CyclicRefinedInt n := ⟨1, fun _ => 0⟩

def ofInt (n : Nat) (c : Int) : CyclicRefinedInt n := ⟨c, fun _ => 0⟩

def add {n : Nat} (x y : CyclicRefinedInt n) : CyclicRefinedInt n :=
  ⟨x.a0 + y.a0, fun k => x.ind k + y.ind k⟩

def neg {n : Nat} (x : CyclicRefinedInt n) : CyclicRefinedInt n :=
  ⟨-x.a0, fun k => -x.ind k⟩

def sub {n : Nat} (x y : CyclicRefinedInt n) : CyclicRefinedInt n :=
  ⟨x.a0 - y.a0, fun k => x.ind k - y.ind k⟩

def getInd {n : Nat} (x : CyclicRefinedInt n) (i : Nat) : Int :=
  if h : i < n then x.ind ⟨i, h⟩ else 0

/-- Multiplication on Z_n(I) per Definition [20] of Basheer, Ahmad, & Ali (2022). -/
def mul {n : Nat} (x y : CyclicRefinedInt n) : CyclicRefinedInt n :=
  ⟨x.a0 * y.a0,
   fun k =>
     x.a0 * y.ind k + x.ind k * y.a0 +
     sumUpTo (fun i => getInd x i * getInd y ((k.val + n - i) % n)) n⟩

/-- Projection pi_1 : Z_n(I) -> Z[C_n] sending a_0 + sum a_k I_k to (a_0 + a_n) g^0 + sum_{k=1}^{n-1} a_k g^k. -/
def pi1 {n : Nat} (x : CyclicRefinedInt n) : CyclicGroupRing n :=
  CyclicGroupRing.add ⟨x.ind⟩ (CyclicGroupRing.smul x.a0 (CyclicGroupRing.one n))

/-- Splitting isomorphism Phi : Z_n(I) -> Z x Z[C_n]. -/
def Phi {n : Nat} (x : CyclicRefinedInt n) : Int × CyclicGroupRing n :=
  (x.a0, pi1 x)

/-- Inverse of Phi : Z x Z[C_n] -> Z_n(I). -/
def PhiInv {n : Nat} (p : Int × CyclicGroupRing n) : CyclicRefinedInt n :=
  ⟨p.1, fun k => if k.val = 0 then p.2.coeff k - p.1 else p.2.coeff k⟩

theorem PhiInv_Phi {n : Nat} (x : CyclicRefinedInt n) : PhiInv (Phi x) = x := by
  ext k
  · rfl
  · simp only [PhiInv, Phi, pi1, CyclicGroupRing.add, CyclicGroupRing.smul, CyclicGroupRing.one]
    by_cases hk : k.val = 0 <;> simp [hk]

theorem Phi_PhiInv {n : Nat} (p : Int × CyclicGroupRing n) : Phi (PhiInv p) = p := by
  rcases p with ⟨a0, f⟩
  simp only [Phi, PhiInv, Prod.mk.injEq, true_and]
  ext k
  simp only [pi1, CyclicGroupRing.add, CyclicGroupRing.smul, CyclicGroupRing.one]
  by_cases hk : k.val = 0 <;> simp [hk]

theorem Phi_injective {n : Nat} {x y : CyclicRefinedInt n} (h : Phi x = Phi y) : x = y := by
  have h1 := congrArg PhiInv h
  rw [PhiInv_Phi, PhiInv_Phi] at h1
  exact h1

theorem pi1_zero (n : Nat) : pi1 (zero n) = CyclicGroupRing.zero n := by
  ext k
  simp only [pi1, zero, CyclicGroupRing.add, CyclicGroupRing.smul, CyclicGroupRing.one,
    CyclicGroupRing.zero]
  by_cases hk : k.val = 0 <;> simp [hk]

theorem pi1_one (n : Nat) : pi1 (one n) = CyclicGroupRing.one n := by
  ext k
  simp only [pi1, one, CyclicGroupRing.add, CyclicGroupRing.smul, CyclicGroupRing.one]
  by_cases hk : k.val = 0 <;> simp [hk]

theorem pi1_add {n : Nat} (x y : CyclicRefinedInt n) :
    pi1 (add x y) = CyclicGroupRing.add (pi1 x) (pi1 y) := by
  ext k
  simp only [pi1, add, CyclicGroupRing.add, CyclicGroupRing.smul, CyclicGroupRing.one]
  by_cases hk : k.val = 0 <;> simp [hk] <;> omega

theorem pi1_neg {n : Nat} (x : CyclicRefinedInt n) :
    pi1 (neg x) = CyclicGroupRing.neg (pi1 x) := by
  ext k
  simp only [pi1, neg, CyclicGroupRing.add, CyclicGroupRing.smul, CyclicGroupRing.one,
    CyclicGroupRing.neg]
  by_cases hk : k.val = 0 <;> simp [hk] <;> omega

theorem pi1_mul {n : Nat} (x y : CyclicRefinedInt n) :
    pi1 (mul x y) = CyclicGroupRing.mul (pi1 x) (pi1 y) := by
  unfold pi1
  rw [CyclicGroupRing.mul_add, CyclicGroupRing.add_mul, CyclicGroupRing.add_mul]
  rw [CyclicGroupRing.mul_smul, CyclicGroupRing.mul_one]
  rw [CyclicGroupRing.smul_mul, CyclicGroupRing.one_mul]
  rw [CyclicGroupRing.smul_mul, CyclicGroupRing.mul_smul, CyclicGroupRing.one_mul]
  rw [CyclicGroupRing.smul_smul]
  ext k
  simp only [mul, CyclicGroupRing.add, CyclicGroupRing.smul, CyclicGroupRing.one,
    CyclicGroupRing.mul]
  have hconv : sumUpTo (fun i => getInd x i * getInd y ((k.val + n - i) % n)) n =
      sumUpTo (fun i => CyclicGroupRing.getCoeff ⟨x.ind⟩ i *
        CyclicGroupRing.getCoeff ⟨y.ind⟩ ((k.val + n - i) % n)) n := by
    apply sumUpTo_congr
    intro i hi
    have hmod : (k.val + n - i) % n < n := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
    simp [getInd, CyclicGroupRing.getCoeff, hi, hmod]
  rw [hconv]
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte, Int.mul_one]
    have hcomm : x.ind k * y.a0 = y.a0 * x.ind k := Int.mul_comm _ _
    omega
  · simp only [hk, ↓reduceIte, Int.mul_zero, Int.add_zero]
    have hcomm : x.ind k * y.a0 = y.a0 * x.ind k := Int.mul_comm _ _
    omega

/-! ### Commutative Unital Ring Laws for Z_n(I) -/

theorem add_comm {n : Nat} (x y : CyclicRefinedInt n) : add x y = add y x := by
  ext k
  · exact Int.add_comm x.a0 y.a0
  · exact Int.add_comm (x.ind k) (y.ind k)

theorem add_assoc {n : Nat} (x y z : CyclicRefinedInt n) :
    add (add x y) z = add x (add y z) := by
  ext k
  · exact Int.add_assoc x.a0 y.a0 z.a0
  · exact Int.add_assoc (x.ind k) (y.ind k) (z.ind k)

theorem zero_add {n : Nat} (x : CyclicRefinedInt n) : add (zero n) x = x := by
  ext k
  · exact Int.zero_add x.a0
  · exact Int.zero_add (x.ind k)

theorem add_neg {n : Nat} (x : CyclicRefinedInt n) : add x (neg x) = zero n := by
  ext k
  · simp only [add, neg, zero]; omega
  · simp only [add, neg, zero]; omega

theorem mul_comm {n : Nat} (x y : CyclicRefinedInt n) : mul x y = mul y x := by
  apply Phi_injective
  simp only [Phi, pi1_mul, Prod.mk.injEq]
  exact ⟨Int.mul_comm x.a0 y.a0, CyclicGroupRing.mul_comm (pi1 x) (pi1 y)⟩

theorem mul_assoc {n : Nat} (x y z : CyclicRefinedInt n) :
    mul (mul x y) z = mul x (mul y z) := by
  apply Phi_injective
  simp only [Phi, pi1_mul, Prod.mk.injEq]
  exact ⟨Int.mul_assoc x.a0 y.a0 z.a0, CyclicGroupRing.mul_assoc (pi1 x) (pi1 y) (pi1 z)⟩

theorem one_mul {n : Nat} (x : CyclicRefinedInt n) : mul (one n) x = x := by
  apply Phi_injective
  simp only [Phi, pi1_mul, pi1_one, Prod.mk.injEq]
  exact ⟨Int.one_mul x.a0, CyclicGroupRing.one_mul (pi1 x)⟩

theorem mul_one {n : Nat} (x : CyclicRefinedInt n) : mul x (one n) = x := by
  rw [mul_comm, one_mul]

theorem mul_add {n : Nat} (x y z : CyclicRefinedInt n) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  apply Phi_injective
  simp only [Phi, pi1_mul, pi1_add, Prod.mk.injEq]
  exact ⟨Int.mul_add x.a0 y.a0 z.a0, CyclicGroupRing.mul_add (pi1 x) (pi1 y) (pi1 z)⟩

/-! ### Explicit Verification of Example (c) on Page 2 of Basheer, Ahmad, & Ali (2022) -/

/--
  In Z_2(I), representing a + b I_1 + c I_2 with `ind 0 = c` (I_2) and `ind 1 = b` (I_1):
    (a + b I_1 + c I_2)(m + n I_1 + t I_2)
      = am + (an + bm + bt + cn) I_1 + (at + bn + cm + ct) I_2.
-/
def mkZ2 (a b c : Int) : CyclicRefinedInt 2 :=
  ⟨a, fun k => if k.val = 0 then c else b⟩

theorem example_Z2_mul (a b c m n t : Int) :
    mul (mkZ2 a b c) (mkZ2 m n t) =
      mkZ2 (a * m) (a * n + b * m + b * t + c * n) (a * t + b * n + c * m + c * t) := by
  ext k
  · rfl
  · have hk : k.val = 0 ∨ k.val = 1 := by omega
    rcases hk with h0 | h1
    · have hk0 : k = ⟨0, by decide⟩ := Fin.ext h0
      rw [hk0]
      simp [mul, mkZ2, sumUpTo, getInd]
      omega
    · have hk1 : k = ⟨1, by decide⟩ := Fin.ext h1
      rw [hk1]
      simp [mul, mkZ2, sumUpTo, getInd]
      omega

/-! ## Section 4: Divisibility, Regular Elements, GCD, and Bezout Rings -/

/-- Ring divisibility in Z_n(I): a | b iff there exists q with a * q = b. -/
def Divides {n : Nat} (a b : CyclicRefinedInt n) : Prop :=
  ∃ q : CyclicRefinedInt n, mul a q = b

/-- Standard ring-theoretic GCD (matching Ibrahim & Abobala 2021, Ref [25]). -/
def IsGCD {n : Nat} (a b d : CyclicRefinedInt n) : Prop :=
  Divides d a ∧ Divides d b ∧ ∀ c : CyclicRefinedInt n, Divides c a → Divides c b → Divides c d

/-- Z_n(I) is a GCD ring iff every pair of elements has a greatest common divisor. -/
def IsGCDRing (n : Nat) : Prop :=
  ∀ a b : CyclicRefinedInt n, ∃ d : CyclicRefinedInt n, IsGCD a b d

/-- Z_n(I) is a Bezout ring iff every pair has a GCD expressible as a linear combination. -/
def IsBezoutRing (n : Nat) : Prop :=
  ∀ a b : CyclicRefinedInt n,
    ∃ d u v : CyclicRefinedInt n, IsGCD a b d ∧ add (mul u a) (mul v b) = d

/-- An element a in Z_n(I) is regular (a non-zero-divisor) iff a * q = 0 implies q = 0. -/
def IsRegular {n : Nat} (a : CyclicRefinedInt n) : Prop :=
  ∀ q : CyclicRefinedInt n, mul a q = zero n → q = zero n

theorem isGCDRing_of_isBezoutRing {n : Nat} (h : IsBezoutRing n) : IsGCDRing n := by
  intro a b
  obtain ⟨d, _, _, hgcd, _⟩ := h a b
  exact ⟨d, hgcd⟩

/-! ## Section 5: Positive Part (n = 1) — Explicit GCD Algorithm and Bezout Property -/

/-- Extended Euclidean algorithm on Nat returning Bezout coefficients (u, v) with u*a + v*b = gcd a b. -/
def extGcdNat : Nat → Nat → Int × Int
  | 0, _ => (0, 1)
  | a + 1, b =>
    let r := b % (a + 1)
    let q := b / (a + 1)
    let (u, v) := extGcdNat r (a + 1)
    (v - (q : Int) * u, u)
termination_by a _ => a
decreasing_by
  exact Nat.mod_lt b (Nat.succ_pos a)

theorem extGcdNat_spec (a b : Nat) :
    let uv := extGcdNat a b
    uv.1 * (a : Int) + uv.2 * (b : Int) = (Nat.gcd a b : Int) := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    cases a with
    | zero =>
      simp [extGcdNat]
    | succ a' =>
      rw [extGcdNat.eq_def]
      simp only
      have hlt : b % (a' + 1) < a' + 1 := Nat.mod_lt b (Nat.succ_pos a')
      have hrec := ih (b % (a' + 1)) hlt (a' + 1)
      let uv := extGcdNat (b % (a' + 1)) (a' + 1)
      have hdiv : (b : Int) = ((b / (a' + 1) : Nat) : Int) * ((a' + 1 : Nat) : Int) +
          ((b % (a' + 1) : Nat) : Int) := by
        have hnat : (a' + 1) * (b / (a' + 1)) + b % (a' + 1) = b := Nat.div_add_mod b (a' + 1)
        have hcast : (((a' + 1) * (b / (a' + 1)) : Nat) : Int) =
            ((a' + 1 : Nat) : Int) * ((b / (a' + 1) : Nat) : Int) := Int.natCast_mul _ _
        have hcomm0 : ((a' + 1 : Nat) : Int) * ((b / (a' + 1) : Nat) : Int) =
            ((b / (a' + 1) : Nat) : Int) * ((a' + 1 : Nat) : Int) := Int.mul_comm _ _
        omega
      have hgcd : Nat.gcd (a' + 1) b = Nat.gcd (b % (a' + 1)) (a' + 1) := by
        rw [Nat.gcd_rec]
      rw [hgcd, ← hrec]
      change (uv.2 - ((b / (a' + 1) : Nat) : Int) * uv.1) * ((a' + 1 : Nat) : Int) +
          uv.1 * (b : Int) =
          uv.1 * ((b % (a' + 1) : Nat) : Int) + uv.2 * ((a' + 1 : Nat) : Int)
      rw [hdiv, Int.sub_mul, Int.mul_add]
      have hcomm : uv.1 * (((b / (a' + 1) : Nat) : Int) * ((a' + 1 : Nat) : Int)) =
          ((b / (a' + 1) : Nat) : Int) * uv.1 * ((a' + 1 : Nat) : Int) := by
        rw [← Int.mul_assoc, Int.mul_comm uv.1]
      rw [hcomm]
      omega

/-- Extended Euclidean algorithm on Int returning (u, v) with u*x + v*y = (Int.gcd x y : Int). -/
def extGcdInt (x y : Int) : Int × Int :=
  let (u, v) := extGcdNat x.natAbs y.natAbs
  (if x < 0 then -u else u, if y < 0 then -v else v)

theorem extGcdInt_spec (x y : Int) :
    let uv := extGcdInt x y
    uv.1 * x + uv.2 * y = (Int.gcd x y : Int) := by
  simp only [extGcdInt, Int.gcd]
  have hspec := extGcdNat_spec x.natAbs y.natAbs
  dsimp only at hspec
  let uv := extGcdNat x.natAbs y.natAbs
  have hx : (if x < 0 then -uv.1 else uv.1) * x = uv.1 * (x.natAbs : Int) := by
    by_cases h : x < 0
    · simp only [h, ↓reduceIte, Int.neg_mul]
      have : (x.natAbs : Int) = -x := by omega
      rw [this, Int.mul_neg]
    · simp only [h, ↓reduceIte]
      have : (x.natAbs : Int) = x := by omega
      rw [this]
  have hy : (if y < 0 then -uv.2 else uv.2) * y = uv.2 * (y.natAbs : Int) := by
    by_cases h : y < 0
    · simp only [h, ↓reduceIte, Int.neg_mul]
      have : (y.natAbs : Int) = -y := by omega
      rw [this, Int.mul_neg]
    · simp only [h, ↓reduceIte]
      have : (y.natAbs : Int) = y := by omega
      rw [this]
  change (if x < 0 then -uv.1 else uv.1) * x + (if y < 0 then -uv.2 else uv.2) * y = _
  rw [hx, hy]
  exact hspec

theorem int_gcd_dvd_left (x y : Int) : ∃ q : Int, (Int.gcd x y : Int) * q = x := by
  have hnat : Nat.gcd x.natAbs y.natAbs ∣ x.natAbs := Nat.gcd_dvd_left _ _
  obtain ⟨k, hk⟩ := hnat
  have hmul : (Nat.gcd x.natAbs y.natAbs : Int) * (k : Int) = (x.natAbs : Int) := by
    rw [← Int.natCast_mul, ← hk]
  by_cases h : x < 0
  · refine ⟨-(k : Int), ?_⟩
    simp only [Int.gcd, Int.mul_neg]
    omega
  · refine ⟨(k : Int), ?_⟩
    simp only [Int.gcd]
    omega

theorem int_gcd_dvd_right (x y : Int) : ∃ q : Int, (Int.gcd x y : Int) * q = y := by
  have h := int_gcd_dvd_left y x
  rw [Int.gcd_comm] at h
  exact h

/-- Explicit closed-form GCD algorithm in Z_1(I). -/
def gcdZ1 (x y : CyclicRefinedInt 1) : CyclicRefinedInt 1 :=
  let g0 : Int := (Int.gcd x.a0 y.a0 : Int)
  let g1 : Int := (Int.gcd (x.a0 + x.ind ⟨0, by omega⟩) (y.a0 + y.ind ⟨0, by omega⟩) : Int)
  ⟨g0, fun _ => g1 - g0⟩

/-- Explicit Bezout witnesses (u, v) in Z_1(I) satisfying u*x + v*y = gcdZ1 x y. -/
def bezoutZ1 (x y : CyclicRefinedInt 1) : CyclicRefinedInt 1 × CyclicRefinedInt 1 :=
  let (u0, v0) := extGcdInt x.a0 y.a0
  let (u1, v1) := extGcdInt (x.a0 + x.ind ⟨0, by omega⟩) (y.a0 + y.ind ⟨0, by omega⟩)
  (⟨u0, fun _ => u1 - u0⟩, ⟨v0, fun _ => v1 - v0⟩)

theorem mul_Z1_eval (x y : CyclicRefinedInt 1) :
    (mul x y).a0 = x.a0 * y.a0 ∧
    (mul x y).a0 + (mul x y).ind ⟨0, by omega⟩ =
      (x.a0 + x.ind ⟨0, by omega⟩) * (y.a0 + y.ind ⟨0, by omega⟩) := by
  constructor
  · rfl
  · simp only [mul, sumUpTo, getInd]
    have h0 : 0 < 1 := by omega
    have hm : (0 + 1 - 0) % 1 = 0 := by decide
    simp only [h0, ↓reduceDIte, hm, Int.zero_add]
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega

theorem bezoutZ1_eq (x y : CyclicRefinedInt 1) :
    let uv := bezoutZ1 x y
    add (mul uv.1 x) (mul uv.2 y) = gcdZ1 x y := by
  have h0 := extGcdInt_spec x.a0 y.a0
  have h1 := extGcdInt_spec (x.a0 + x.ind ⟨0, by omega⟩) (y.a0 + y.ind ⟨0, by omega⟩)
  dsimp only at h0 h1
  simp only [bezoutZ1, gcdZ1]
  let uv0 := extGcdInt x.a0 y.a0
  let uv1 := extGcdInt (x.a0 + x.ind ⟨0, by omega⟩) (y.a0 + y.ind ⟨0, by omega⟩)
  ext k
  · simp only [add, mul]
    exact h0
  · have hk : k = ⟨0, by decide⟩ := Fin.ext (by omega)
    rw [hk]
    have hm1 := (mul_Z1_eval ⟨uv0.1, fun _ => uv1.1 - uv0.1⟩ x).2
    have hm2 := (mul_Z1_eval ⟨uv0.2, fun _ => uv1.2 - uv0.2⟩ y).2
    have he1 : uv0.1 + (uv1.1 - uv0.1) = uv1.1 := by omega
    have he2 : uv0.2 + (uv1.2 - uv0.2) = uv1.2 := by omega
    rw [he1] at hm1
    rw [he2] at hm2
    have hsum : (mul ⟨uv0.1, fun _ => uv1.1 - uv0.1⟩ x).a0 +
        (mul ⟨uv0.1, fun _ => uv1.1 - uv0.1⟩ x).ind ⟨0, by omega⟩ +
        ((mul ⟨uv0.2, fun _ => uv1.2 - uv0.2⟩ y).a0 +
        (mul ⟨uv0.2, fun _ => uv1.2 - uv0.2⟩ y).ind ⟨0, by omega⟩) =
        (Int.gcd (x.a0 + x.ind ⟨0, by omega⟩) (y.a0 + y.ind ⟨0, by omega⟩) : Int) := by
      rw [hm1, hm2]
      exact h1
    simp only [add]
    have ha0 : (mul ⟨uv0.1, fun _ => uv1.1 - uv0.1⟩ x).a0 +
        (mul ⟨uv0.2, fun _ => uv1.2 - uv0.2⟩ y).a0 = (Int.gcd x.a0 y.a0 : Int) := h0
    dsimp only [uv0, uv1] at hsum ha0
    omega

theorem gcdZ1_isGCD (x y : CyclicRefinedInt 1) : IsGCD x y (gcdZ1 x y) := by
  refine ⟨?_, ?_, ?_⟩
  · -- gcdZ1 x y | x
    obtain ⟨q0, hq0⟩ := int_gcd_dvd_left x.a0 y.a0
    obtain ⟨q1, hq1⟩ := int_gcd_dvd_left (x.a0 + x.ind ⟨0, by omega⟩) (y.a0 + y.ind ⟨0, by omega⟩)
    refine ⟨⟨q0, fun _ => q1 - q0⟩, ?_⟩
    have hm := (mul_Z1_eval (gcdZ1 x y) ⟨q0, fun _ => q1 - q0⟩).2
    have he1 : (gcdZ1 x y).a0 + (gcdZ1 x y).ind ⟨0, by omega⟩ =
        (Int.gcd (x.a0 + x.ind ⟨0, by omega⟩) (y.a0 + y.ind ⟨0, by omega⟩) : Int) := by
      simp only [gcdZ1]; omega
    have he2 : q0 + (q1 - q0) = q1 := by omega
    rw [he1, he2, hq1] at hm
    ext k
    · exact hq0
    · have hk : k = ⟨0, by decide⟩ := Fin.ext (by omega)
      rw [hk]
      have ha0 : (mul (gcdZ1 x y) ⟨q0, fun _ => q1 - q0⟩).a0 = x.a0 := hq0
      omega
  · -- gcdZ1 x y | y
    obtain ⟨q0, hq0⟩ := int_gcd_dvd_right x.a0 y.a0
    obtain ⟨q1, hq1⟩ := int_gcd_dvd_right (x.a0 + x.ind ⟨0, by omega⟩) (y.a0 + y.ind ⟨0, by omega⟩)
    refine ⟨⟨q0, fun _ => q1 - q0⟩, ?_⟩
    have hm := (mul_Z1_eval (gcdZ1 x y) ⟨q0, fun _ => q1 - q0⟩).2
    have he1 : (gcdZ1 x y).a0 + (gcdZ1 x y).ind ⟨0, by omega⟩ =
        (Int.gcd (x.a0 + x.ind ⟨0, by omega⟩) (y.a0 + y.ind ⟨0, by omega⟩) : Int) := by
      simp only [gcdZ1]; omega
    have he2 : q0 + (q1 - q0) = q1 := by omega
    rw [he1, he2, hq1] at hm
    ext k
    · exact hq0
    · have hk : k = ⟨0, by decide⟩ := Fin.ext (by omega)
      rw [hk]
      have ha0 : (mul (gcdZ1 x y) ⟨q0, fun _ => q1 - q0⟩).a0 = y.a0 := hq0
      omega
  · -- Any common divisor c divides gcdZ1 x y via Bezout's identity
    intro c ⟨qa, hqa⟩ ⟨qb, hqb⟩
    let uv := bezoutZ1 x y
    refine ⟨add (mul uv.1 qa) (mul uv.2 qb), ?_⟩
    rw [mul_add, ← mul_assoc, mul_comm c uv.1, mul_assoc, hqa]
    rw [← mul_assoc, mul_comm c uv.2, mul_assoc, hqb]
    exact bezoutZ1_eq x y

theorem isBezoutRing_one : IsBezoutRing 1 := by
  intro x y
  exact ⟨gcdZ1 x y, (bezoutZ1 x y).1, (bezoutZ1 x y).2, gcdZ1_isGCD x y, bezoutZ1_eq x y⟩

theorem isGCDRing_one : IsGCDRing 1 :=
  isGCDRing_of_isBezoutRing isBezoutRing_one

/-! ## Section 6: Negative Part (n >= 2) — Explicit Regular Pair with No GCD -/

/-- First counterexample element: X_n = n^3 in Z_n(I). -/
def counterX (n : Nat) : CyclicRefinedInt n :=
  ofInt n ((n : Int) * (n : Int) * (n : Int))

/-- Second counterexample element: Y_n = n^3 - n*(n - 1)*(I_1 + ... + I_n) in Z_n(I). -/
def counterY (n : Nat) : CyclicRefinedInt n :=
  ⟨(n : Int) * (n : Int) * (n : Int),
   fun _ => -((n : Int) * ((n : Int) - 1))⟩

/-- First common divisor: C_1 = n in Z_n(I). -/
def commonDiv1 (n : Nat) : CyclicRefinedInt n :=
  ofInt n (n : Int)

/-- Second common divisor: C_2 = n^2 - (n - 1)*(I_1 + ... + I_n) in Z_n(I). -/
def commonDiv2 (n : Nat) : CyclicRefinedInt n :=
  ⟨(n : Int) * (n : Int), fun _ => -((n : Int) - 1)⟩

/-- Cofactor C_2' = n + (n - 1)*(I_1 + ... + I_n) satisfying C_2 * C_2' = n^3. -/
def commonDiv2Cofactor (n : Nat) : CyclicRefinedInt n :=
  ⟨(n : Int), fun _ => (n : Int) - 1⟩

theorem pi1_ofInt (n : Nat) (c : Int) :
    pi1 (ofInt n c) = CyclicGroupRing.smul c (CyclicGroupRing.one n) := by
  ext k
  simp [pi1, ofInt, CyclicGroupRing.add, CyclicGroupRing.smul, CyclicGroupRing.one]

theorem pi1_counterX (n : Nat) :
    pi1 (counterX n) =
      CyclicGroupRing.smul ((n : Int) * (n : Int) * (n : Int)) (CyclicGroupRing.one n) :=
  pi1_ofInt n _

theorem pi1_commonDiv1 (n : Nat) :
    pi1 (commonDiv1 n) = CyclicGroupRing.smul (n : Int) (CyclicGroupRing.one n) :=
  pi1_ofInt n _

theorem pi1_commonDiv2 (n : Nat) :
    pi1 (commonDiv2 n) =
      CyclicGroupRing.sub
        (CyclicGroupRing.smul ((n : Int) * (n : Int)) (CyclicGroupRing.one n))
        (CyclicGroupRing.smul ((n : Int) - 1) (CyclicGroupRing.norm n)) := by
  ext k
  simp only [pi1, commonDiv2, CyclicGroupRing.add, CyclicGroupRing.sub,
    CyclicGroupRing.smul, CyclicGroupRing.one, CyclicGroupRing.norm, Int.mul_one]
  by_cases hk : k.val = 0 <;> simp [hk] <;> omega

theorem pi1_counterY (n : Nat) :
    pi1 (counterY n) = CyclicGroupRing.smul (n : Int) (pi1 (commonDiv2 n)) := by
  rw [pi1_commonDiv2]
  ext k
  simp only [pi1, counterY, CyclicGroupRing.add, CyclicGroupRing.sub,
    CyclicGroupRing.smul, CyclicGroupRing.one, CyclicGroupRing.norm, Int.mul_one]
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte, Int.mul_one, Int.mul_sub, Int.mul_assoc]
    omega
  · simp only [hk, ↓reduceIte, Int.mul_zero, Int.add_zero, Int.mul_sub, Int.zero_sub, Int.mul_neg]

theorem pi1_commonDiv2Cofactor (n : Nat) :
    pi1 (commonDiv2Cofactor n) =
      CyclicGroupRing.add
        (CyclicGroupRing.smul (n : Int) (CyclicGroupRing.one n))
        (CyclicGroupRing.smul ((n : Int) - 1) (CyclicGroupRing.norm n)) := by
  ext k
  simp only [pi1, commonDiv2Cofactor, CyclicGroupRing.add,
    CyclicGroupRing.smul, CyclicGroupRing.one, CyclicGroupRing.norm, Int.mul_one]
  by_cases hk : k.val = 0 <;> simp [hk] <;> omega

theorem commonDiv2_mul_cofactor (n : Nat) :
    mul (commonDiv2 n) (commonDiv2Cofactor n) = counterX n := by
  apply Phi_injective
  simp only [Phi, pi1_mul, Prod.mk.injEq]
  constructor
  · rfl
  · rw [pi1_commonDiv2, pi1_commonDiv2Cofactor, pi1_counterX]
    rw [CyclicGroupRing.sub_mul, CyclicGroupRing.mul_add, CyclicGroupRing.mul_add]
    rw [CyclicGroupRing.smul_mul, CyclicGroupRing.mul_smul, CyclicGroupRing.one_mul]
    rw [CyclicGroupRing.smul_mul, CyclicGroupRing.mul_smul, CyclicGroupRing.one_mul]
    rw [CyclicGroupRing.smul_mul, CyclicGroupRing.mul_smul, CyclicGroupRing.mul_one]
    rw [CyclicGroupRing.smul_mul, CyclicGroupRing.mul_smul, CyclicGroupRing.mul_norm]
    rw [CyclicGroupRing.aug_norm]
    ext k
    simp only [CyclicGroupRing.sub, CyclicGroupRing.add, CyclicGroupRing.smul,
      CyclicGroupRing.one, CyclicGroupRing.norm, Int.mul_one]
    have hcoeff : ((n : Int) * (n : Int)) * ((n : Int) - 1) -
        ((n : Int) - 1) * (n : Int) -
        ((n : Int) - 1) * (((n : Int) - 1) * (n : Int)) = 0 := by
      have h1 : ((n : Int) * (n : Int)) * ((n : Int) - 1) =
          (n : Int) * (n : Int) * (n : Int) - (n : Int) * (n : Int) := by
        rw [Int.mul_sub, Int.mul_one]
      have h2 : ((n : Int) - 1) * (n : Int) = (n : Int) * (n : Int) - (n : Int) := by
        rw [Int.sub_mul, Int.one_mul]
      have h3 : ((n : Int) - 1) * (((n : Int) - 1) * (n : Int)) =
          (n : Int) * (n : Int) * (n : Int) - 2 * ((n : Int) * (n : Int)) + (n : Int) := by
        rw [h2, Int.sub_mul, Int.one_mul, Int.mul_sub]
        have : (n : Int) * ((n : Int) * (n : Int)) = (n : Int) * (n : Int) * (n : Int) :=
          (Int.mul_assoc _ _ _).symm
        rw [this]
        omega
      rw [h1, h3, h2]
      omega
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte, Int.mul_one]
      omega
    · simp only [hk, ↓reduceIte, Int.mul_zero, Int.zero_add]
      omega

theorem commonDiv1_mul_commonDiv2 (n : Nat) :
    mul (commonDiv1 n) (commonDiv2 n) = counterY n := by
  apply Phi_injective
  simp only [Phi, pi1_mul, Prod.mk.injEq]
  constructor
  · exact (Int.mul_assoc (n : Int) (n : Int) (n : Int)).symm
  · rw [pi1_commonDiv1, pi1_counterY, CyclicGroupRing.smul_mul, CyclicGroupRing.one_mul]

theorem commonDiv1_dvd_counterX (n : Nat) : Divides (commonDiv1 n) (counterX n) := by
  refine ⟨ofInt n ((n : Int) * (n : Int)), ?_⟩
  apply Phi_injective
  simp only [Phi, pi1_mul, Prod.mk.injEq]
  constructor
  · exact (Int.mul_assoc _ _ _).symm
  · rw [pi1_commonDiv1, pi1_ofInt, pi1_counterX, CyclicGroupRing.smul_mul,
      CyclicGroupRing.mul_smul, CyclicGroupRing.one_mul, CyclicGroupRing.smul_smul, Int.mul_assoc]

theorem commonDiv1_dvd_counterY (n : Nat) : Divides (commonDiv1 n) (counterY n) :=
  ⟨commonDiv2 n, commonDiv1_mul_commonDiv2 n⟩

theorem commonDiv2_dvd_counterX (n : Nat) : Divides (commonDiv2 n) (counterX n) :=
  ⟨commonDiv2Cofactor n, commonDiv2_mul_cofactor n⟩

theorem commonDiv2_dvd_counterY (n : Nat) : Divides (commonDiv2 n) (counterY n) := by
  refine ⟨commonDiv1 n, ?_⟩
  rw [mul_comm]
  exact commonDiv1_mul_commonDiv2 n

theorem mul_zero {n : Nat} (a : CyclicRefinedInt n) : mul a (zero n) = zero n := by
  apply Phi_injective
  simp only [Phi, pi1_mul, pi1_zero, Prod.mk.injEq]
  constructor
  · exact Int.mul_zero a.a0
  · ext k
    simp only [CyclicGroupRing.mul, CyclicGroupRing.zero]
    rw [sumUpTo_congr (g := fun _ => 0) (fun i hi => by
      have hmod : (k.val + n - i) % n < n := Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
      simp [CyclicGroupRing.getCoeff, hmod])]
    exact sumUpTo_zero n

/-- Both X_n and Y_n are regular (non-zero-divisors) in Z_n(I) for every n >= 2. -/
theorem counterX_isRegular {n : Nat} (hn : 2 ≤ n) : IsRegular (counterX n) := by
  intro q hq
  have hn3 : (n : Int) * (n : Int) * (n : Int) ≠ 0 := by
    have hne : (n : Int) ≠ 0 := by omega
    exact Int.mul_ne_zero (Int.mul_ne_zero hne hne) hne
  apply Phi_injective
  have hphi := congrArg Phi hq
  simp only [Phi, pi1_mul, pi1_zero, Prod.mk.injEq] at hphi ⊢
  constructor
  · exact Int.eq_of_mul_eq_mul_left hn3 (by simp only [zero, Int.mul_zero]; exact hphi.1)
  · rw [pi1_counterX, CyclicGroupRing.smul_mul, CyclicGroupRing.one_mul] at hphi
    have hzero : CyclicGroupRing.smul ((n : Int) * (n : Int) * (n : Int)) (CyclicGroupRing.zero n) =
        CyclicGroupRing.zero n := by
      ext k; simp [CyclicGroupRing.smul, CyclicGroupRing.zero]
    rw [← hzero] at hphi
    exact CyclicGroupRing.smul_cancel hn3 hphi.2

theorem counterY_isRegular {n : Nat} (hn : 2 ≤ n) : IsRegular (counterY n) := by
  intro q hq
  -- Multiply Y_n * q = 0 by C_2' to get n * n^3 * q = 0
  have h1 : mul (commonDiv2Cofactor n) (mul (counterY n) q) = zero n := by
    rw [hq, mul_zero]
  rw [← commonDiv1_mul_commonDiv2, ← mul_assoc,
    mul_comm (commonDiv2Cofactor n) (mul (commonDiv1 n) (commonDiv2 n)),
    mul_assoc (commonDiv1 n), commonDiv2_mul_cofactor, mul_assoc] at h1
  have hne : (n : Int) ≠ 0 := by omega
  have hXq : mul (counterX n) q = zero n := by
    apply Phi_injective
    have hphi := congrArg Phi h1
    simp only [Phi, pi1_mul, pi1_zero, Prod.mk.injEq] at hphi ⊢
    constructor
    · exact Int.eq_of_mul_eq_mul_left hne (by simp only [zero, Int.mul_zero]; exact hphi.1)
    · rw [pi1_commonDiv1, CyclicGroupRing.smul_mul, CyclicGroupRing.one_mul] at hphi
      have hzero : CyclicGroupRing.smul (n : Int) (CyclicGroupRing.zero n) =
          CyclicGroupRing.zero n := by
        ext k; simp [CyclicGroupRing.smul, CyclicGroupRing.zero]
      rw [← hzero] at hphi
      exact CyclicGroupRing.smul_cancel hne hphi.2
  exact counterX_isRegular hn q hXq

/--
  Core algebraic obstruction in Z[C_n] for every n >= 2:
  The pair (n^3, n * c_2) where c_2 = n^2 - (n - 1) * N has NO GCD in Z[C_n].
-/
theorem counter_no_gcd {n : Nat} (hn : 2 ≤ n) :
    ¬ ∃ d : CyclicRefinedInt n, IsGCD (counterX n) (counterY n) d := by
  intro ⟨D, hDX, hDY, hmax⟩
  have h1D : Divides (commonDiv1 n) D :=
    hmax (commonDiv1 n) (commonDiv1_dvd_counterX n) (commonDiv1_dvd_counterY n)
  have h2D : Divides (commonDiv2 n) D :=
    hmax (commonDiv2 n) (commonDiv2_dvd_counterX n) (commonDiv2_dvd_counterY n)
  obtain ⟨U, hU⟩ := h1D
  obtain ⟨V, hV⟩ := h2D
  obtain ⟨W, hW⟩ := hDX
  obtain ⟨Z, hZ⟩ := hDY
  let d := pi1 D
  let u := pi1 U
  let v := pi1 V
  let w := pi1 W
  let z := pi1 Z
  let c2 := pi1 (commonDiv2 n)
  have hn0 : (n : Int) ≠ 0 := by omega
  have hnpos : 0 < n := by omega
  have hd_u : CyclicGroupRing.smul (n : Int) u = d := by
    have h := congrArg pi1 hU
    rw [pi1_mul, pi1_commonDiv1, CyclicGroupRing.smul_mul, CyclicGroupRing.one_mul] at h
    exact h
  have hd_v : CyclicGroupRing.mul c2 v = d := by
    have h := congrArg pi1 hV
    rw [pi1_mul] at h
    exact h
  have hx_w : CyclicGroupRing.mul d w =
      CyclicGroupRing.smul ((n : Int) * (n : Int) * (n : Int)) (CyclicGroupRing.one n) := by
    have h := congrArg pi1 hW
    rw [pi1_mul, pi1_counterX] at h
    exact h
  have hy_z : CyclicGroupRing.mul d z = CyclicGroupRing.smul (n : Int) c2 := by
    have h := congrArg pi1 hZ
    rw [pi1_mul, pi1_counterY] at h
    exact h
  -- Step 1: Cancel n to obtain u * w = n^2 * 1 and u * z = c2
  have huw : CyclicGroupRing.mul u w =
      CyclicGroupRing.smul ((n : Int) * (n : Int)) (CyclicGroupRing.one n) := by
    apply CyclicGroupRing.smul_cancel hn0
    rw [← CyclicGroupRing.smul_mul, hd_u, hx_w, CyclicGroupRing.smul_smul, Int.mul_assoc]
  have huz : CyclicGroupRing.mul u z = c2 := by
    apply CyclicGroupRing.smul_cancel hn0
    rw [← CyclicGroupRing.smul_mul, hd_u, hy_z]
  -- Step 2: Expand n * u = c2 * v = n^2 * v - (n - 1) * aug(v) * N
  have hnu : CyclicGroupRing.smul (n : Int) u =
      CyclicGroupRing.sub
        (CyclicGroupRing.smul ((n : Int) * (n : Int)) v)
        (CyclicGroupRing.smul (((n : Int) - 1) * CyclicGroupRing.aug v) (CyclicGroupRing.norm n)) := by
    rw [hd_u, ← hd_v]
    change CyclicGroupRing.mul (pi1 (commonDiv2 n)) v = _
    rw [pi1_commonDiv2, CyclicGroupRing.sub_mul]
    rw [CyclicGroupRing.smul_mul, CyclicGroupRing.one_mul]
    rw [CyclicGroupRing.smul_mul, CyclicGroupRing.norm_mul, CyclicGroupRing.smul_smul]
  -- Extract g^0-coefficient to deduce n | aug(v)
  have hcoeff0 := congrArg (fun x => x.coeff ⟨0, hnpos⟩) hnu
  simp only [CyclicGroupRing.smul, CyclicGroupRing.sub, CyclicGroupRing.norm,
    Int.mul_one] at hcoeff0
  let k : Int := u.coeff ⟨0, hnpos⟩ - (n : Int) * v.coeff ⟨0, hnpos⟩ + CyclicGroupRing.aug v
  have haug_v : CyclicGroupRing.aug v = (n : Int) * k := by
    have hmul : (n : Int) * k = (n : Int) * u.coeff ⟨0, hnpos⟩ -
        (n : Int) * ((n : Int) * v.coeff ⟨0, hnpos⟩) + (n : Int) * CyclicGroupRing.aug v := by
      simp only [k, Int.mul_add, Int.mul_sub]
    have hdist : ((n : Int) - 1) * CyclicGroupRing.aug v =
        (n : Int) * CyclicGroupRing.aug v - CyclicGroupRing.aug v := by
      rw [Int.sub_mul, Int.one_mul]
    have hassoc : (n : Int) * (n : Int) * v.coeff ⟨0, hnpos⟩ =
        (n : Int) * ((n : Int) * v.coeff ⟨0, hnpos⟩) := Int.mul_assoc _ _ _
    rw [hdist, hassoc] at hcoeff0
    omega
  -- Cancel n from hnu to get u = n * v - (n - 1) * k * N
  have hu_eq : u = CyclicGroupRing.sub
      (CyclicGroupRing.smul (n : Int) v)
      (CyclicGroupRing.smul (((n : Int) - 1) * k) (CyclicGroupRing.norm n)) := by
    apply CyclicGroupRing.smul_cancel hn0
    rw [hnu, haug_v]
    ext j
    simp only [CyclicGroupRing.smul, CyclicGroupRing.sub, CyclicGroupRing.norm, Int.mul_one]
    rw [Int.mul_sub]
    have h1 : (n : Int) * ((n : Int) * v.coeff j) = (n : Int) * (n : Int) * v.coeff j :=
      (Int.mul_assoc _ _ _).symm
    have h2 : (n : Int) * (((n : Int) - 1) * k) = ((n : Int) - 1) * ((n : Int) * k) := by
      rw [← Int.mul_assoc, Int.mul_comm (n : Int) ((n : Int) - 1), Int.mul_assoc]
    rw [h1, h2]
  -- Compute aug(u) = n * k and aug(c2) = n
  have haug_u : CyclicGroupRing.aug u = (n : Int) * k := by
    rw [hu_eq, CyclicGroupRing.aug_sub, CyclicGroupRing.aug_smul, CyclicGroupRing.aug_smul,
      haug_v, CyclicGroupRing.aug_norm]
    have h1 : ((n : Int) - 1) * k * (n : Int) = (n : Int) * ((n : Int) * k) - (n : Int) * k := by
      rw [Int.sub_mul, Int.one_mul, Int.sub_mul]
      have ha : (n : Int) * k * (n : Int) = (n : Int) * ((n : Int) * k) := by
        rw [Int.mul_comm ((n : Int) * k) (n : Int)]
      have hb : k * (n : Int) = (n : Int) * k := Int.mul_comm k (n : Int)
      rw [ha, hb]
    omega
  have haug_c2 : CyclicGroupRing.aug c2 = (n : Int) := by
    change CyclicGroupRing.aug (pi1 (commonDiv2 n)) = (n : Int)
    rw [pi1_commonDiv2, CyclicGroupRing.aug_sub, CyclicGroupRing.aug_smul,
      CyclicGroupRing.aug_smul, CyclicGroupRing.aug_one hnpos, CyclicGroupRing.aug_norm,
      Int.mul_one]
    have h1 : ((n : Int) - 1) * (n : Int) = (n : Int) * (n : Int) - (n : Int) := by
      rw [Int.sub_mul, Int.one_mul]
    omega
  -- Step 3: Apply aug to u * z = c2 to get k * aug(z) = 1, hence v * z = n * 1
  have hkz : k * CyclicGroupRing.aug z = 1 := by
    have h := congrArg CyclicGroupRing.aug huz
    rw [CyclicGroupRing.aug_mul, haug_u, haug_c2, Int.mul_assoc] at h
    have h1 : (n : Int) * (k * CyclicGroupRing.aug z) = (n : Int) * 1 := by
      rw [Int.mul_one]; exact h
    exact Int.eq_of_mul_eq_mul_left hn0 h1
  have hvz : CyclicGroupRing.mul v z = CyclicGroupRing.smul (n : Int) (CyclicGroupRing.one n) := by
    have h := huz
    rw [hu_eq, CyclicGroupRing.sub_mul, CyclicGroupRing.smul_mul, CyclicGroupRing.smul_mul,
      CyclicGroupRing.norm_mul, CyclicGroupRing.smul_smul, Int.mul_assoc, hkz, Int.mul_one] at h
    have hc2_eq : c2 = CyclicGroupRing.sub
        (CyclicGroupRing.smul ((n : Int) * (n : Int)) (CyclicGroupRing.one n))
        (CyclicGroupRing.smul ((n : Int) - 1) (CyclicGroupRing.norm n)) := pi1_commonDiv2 n
    rw [hc2_eq] at h
    apply CyclicGroupRing.smul_cancel hn0
    ext j
    have hj := congrArg (fun x => x.coeff j) h
    simp only [CyclicGroupRing.sub, CyclicGroupRing.smul] at hj ⊢
    rw [← Int.mul_assoc]
    omega
  -- Step 4: Apply aug to u * w = n^2 * 1 to get k * aug(w) = n, hence v * w = n * 1 + (n - 1) * N
  have hkw : k * CyclicGroupRing.aug w = (n : Int) := by
    have h := congrArg CyclicGroupRing.aug huw
    rw [CyclicGroupRing.aug_mul, haug_u, CyclicGroupRing.aug_smul,
      CyclicGroupRing.aug_one hnpos, Int.mul_one, Int.mul_assoc] at h
    exact Int.eq_of_mul_eq_mul_left hn0 h
  have hvw : CyclicGroupRing.mul v w =
      CyclicGroupRing.add
        (CyclicGroupRing.smul (n : Int) (CyclicGroupRing.one n))
        (CyclicGroupRing.smul ((n : Int) - 1) (CyclicGroupRing.norm n)) := by
    have h := huw
    rw [hu_eq, CyclicGroupRing.sub_mul, CyclicGroupRing.smul_mul, CyclicGroupRing.smul_mul,
      CyclicGroupRing.norm_mul, CyclicGroupRing.smul_smul, Int.mul_assoc, hkw] at h
    apply CyclicGroupRing.smul_cancel hn0
    ext j
    have hj := congrArg (fun x => x.coeff j) h
    simp only [CyclicGroupRing.sub, CyclicGroupRing.add, CyclicGroupRing.smul, Int.mul_add] at hj ⊢
    have h1 : (n : Int) * ((n : Int) * (CyclicGroupRing.one n).coeff j) =
        (n : Int) * (n : Int) * (CyclicGroupRing.one n).coeff j :=
      (Int.mul_assoc _ _ _).symm
    have h2 : (n : Int) * (((n : Int) - 1) * (CyclicGroupRing.norm n).coeff j) =
        ((n : Int) - 1) * (n : Int) * (CyclicGroupRing.norm n).coeff j := by
      rw [← Int.mul_assoc, Int.mul_comm (n : Int) ((n : Int) - 1)]
    rw [h1, h2]
    omega
  -- Step 5: Compute (v * w) * z = (v * z) * w to derive n | 1, contradicting n >= 2
  have hassoc_vwz : CyclicGroupRing.mul (CyclicGroupRing.mul v w) z =
      CyclicGroupRing.mul (CyclicGroupRing.mul v z) w := by
    rw [CyclicGroupRing.mul_assoc, CyclicGroupRing.mul_comm w z, ← CyclicGroupRing.mul_assoc]
  rw [hvw, hvz] at hassoc_vwz
  rw [CyclicGroupRing.add_mul, CyclicGroupRing.smul_mul, CyclicGroupRing.one_mul,
    CyclicGroupRing.smul_mul, CyclicGroupRing.norm_mul, CyclicGroupRing.smul_smul,
    CyclicGroupRing.smul_mul, CyclicGroupRing.one_mul] at hassoc_vwz
  have h0 := congrArg (fun x => x.coeff ⟨0, hnpos⟩) hassoc_vwz
  simp only [CyclicGroupRing.add, CyclicGroupRing.smul, CyclicGroupRing.norm,
    Int.mul_one] at h0
  have hmulk : k * ((n : Int) * z.coeff ⟨0, hnpos⟩ + ((n : Int) - 1) * CyclicGroupRing.aug z) =
      k * ((n : Int) * w.coeff ⟨0, hnpos⟩) := by
    rw [h0]
  rw [Int.mul_add] at hmulk
  have hterm : k * (((n : Int) - 1) * CyclicGroupRing.aug z) = (n : Int) - 1 := by
    rw [← Int.mul_assoc, Int.mul_comm k ((n : Int) - 1), Int.mul_assoc, hkz, Int.mul_one]
  rw [hterm] at hmulk
  let q : Int := 1 + k * z.coeff ⟨0, hnpos⟩ - k * w.coeff ⟨0, hnpos⟩
  have hdiv1 : (n : Int) * q = 1 := by
    have h1 : (n : Int) * (k * z.coeff ⟨0, hnpos⟩) = k * ((n : Int) * z.coeff ⟨0, hnpos⟩) := by
      rw [← Int.mul_assoc, Int.mul_comm (n : Int) k, Int.mul_assoc]
    have h2 : (n : Int) * (k * w.coeff ⟨0, hnpos⟩) = k * ((n : Int) * w.coeff ⟨0, hnpos⟩) := by
      rw [← Int.mul_assoc, Int.mul_comm (n : Int) k, Int.mul_assoc]
    simp only [q, Int.mul_sub, Int.mul_add, Int.mul_one]
    rw [h1, h2]
    omega
  -- Impossible since n >= 2
  by_cases hq_pos : 1 ≤ q
  · have hprod_ge : (n : Int) * 1 ≤ (n : Int) * q :=
      Int.mul_le_mul_of_nonneg_left hq_pos (by omega)
    omega
  · have hq0 : q ≤ 0 := by omega
    have hprod : (n : Int) * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hq0
    omega

theorem not_isGCDRing_of_two_le {n : Nat} (hn : 2 ≤ n) : ¬ IsGCDRing n := by
  intro hgcd
  exact counter_no_gcd hn (hgcd (counterX n) (counterY n))

theorem not_isBezoutRing_of_two_le {n : Nat} (hn : 2 ≤ n) : ¬ IsBezoutRing n := by
  intro hbez
  exact not_isGCDRing_of_two_le hn (isGCDRing_of_isBezoutRing hbez)

/-! ## Section 7: Complete Resolution of Open Problem 19 (Sharp Dichotomy) -/

/--
  Main Theorem 1 (GCD-Ring Dichotomy for Open Problem 19):
  For every integer n >= 1, the n-cyclic refined neutrosophic ring of integers Z_n(I)
  is a GCD ring if and only if n = 1.
-/
theorem open_problem_19_gcd_dichotomy (n : Nat) (hn : 1 ≤ n) :
    IsGCDRing n ↔ n = 1 := by
  constructor
  · intro hgcd
    by_cases h1 : n = 1
    · exact h1
    · exfalso
      exact not_isGCDRing_of_two_le (by omega) hgcd
  · intro h1
    subst h1
    exact isGCDRing_one

/--
  Main Theorem 2 (Bezout-Ring Dichotomy):
  For every integer n >= 1, Z_n(I) is a Bezout ring if and only if n = 1.
-/
theorem open_problem_19_bezout_dichotomy (n : Nat) (hn : 1 ≤ n) :
    IsBezoutRing n ↔ n = 1 := by
  constructor
  · intro hbez
    exact (open_problem_19_gcd_dichotomy n hn).mp (isGCDRing_of_isBezoutRing hbez)
  · intro h1
    subst h1
    exact isBezoutRing_one

/--
  Main Theorem 3 (Non-existence of any total GCD algorithm for n >= 2):
  For every n >= 2, there is no function alg : Z_n(I) -> Z_n(I) -> Z_n(I)
  computing a greatest common divisor for all pairs of elements in Z_n(I),
  even when restricted to pairs of regular (non-zero-divisor) elements.
-/
theorem open_problem_19_no_total_gcd_algorithm {n : Nat} (hn : 2 ≤ n) :
    ¬ ∃ alg : CyclicRefinedInt n → CyclicRefinedInt n → CyclicRefinedInt n,
      ∀ a b : CyclicRefinedInt n, IsRegular a → IsRegular b → IsGCD a b (alg a b) := by
  intro ⟨alg, halg⟩
  exact counter_no_gcd hn ⟨alg (counterX n) (counterY n),
    halg (counterX n) (counterY n) (counterX_isRegular hn) (counterY_isRegular hn)⟩

end CyclicRefinedInt

end CyclicRefinedNeutrosophicGCD

#print axioms CyclicRefinedNeutrosophicGCD.CyclicRefinedInt.example_Z2_mul
#print axioms CyclicRefinedNeutrosophicGCD.CyclicRefinedInt.gcdZ1_isGCD
#print axioms CyclicRefinedNeutrosophicGCD.CyclicRefinedInt.isBezoutRing_one
#print axioms CyclicRefinedNeutrosophicGCD.CyclicRefinedInt.counterX_isRegular
#print axioms CyclicRefinedNeutrosophicGCD.CyclicRefinedInt.counterY_isRegular
#print axioms CyclicRefinedNeutrosophicGCD.CyclicRefinedInt.counter_no_gcd
#print axioms CyclicRefinedNeutrosophicGCD.CyclicRefinedInt.open_problem_19_gcd_dichotomy
#print axioms CyclicRefinedNeutrosophicGCD.CyclicRefinedInt.open_problem_19_bezout_dichotomy
#print axioms CyclicRefinedNeutrosophicGCD.CyclicRefinedInt.open_problem_19_no_total_gcd_algorithm
