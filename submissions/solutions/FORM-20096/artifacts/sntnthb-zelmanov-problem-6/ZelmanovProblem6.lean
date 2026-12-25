/-
  Disproof of Zelmanov (2007) Problem 6 in Characteristic 2
  and Proof of Petrogradsky (2024) Conjecture 6(2)

  Reference:
  - Efim Zelmanov, "Some open problems in the theory of infinite dimensional algebras",
    J. Korean Math. Soc. 44(5) (2007), 1185-1195, Problem 6.
  - Victor Petrogradsky, "Fibonacci Lie algebra revisited",
    arXiv:2410.08832 (2024), Section 8.3, Conjecture 6(2).

  Over any commutative ring (in particular, any field) K of characteristic 2,
  let T = K[t_0, t_1, t_2, ... | t_i^2 = 0] be the truncated polynomial algebra
  in countably many variables, and let v_1, v_2 in Der_K(T) be the
  Petrogradsky-Shestakov-Zelmanov derivations:
    v_1 = d_1 + t_0 d_2 + t_0 t_1 d_3 + t_0 t_1 t_2 d_4 + ...
    v_2 = d_2 + t_1 d_3 + t_1 t_2 d_4 + t_1 t_2 t_3 d_5 + ...
  Let A = Assoc<v_1, v_2> subset End_K(T) be the associative K-subalgebra generated
  by v_1 and v_2.

  We prove unconditionally that the explicit element
    x = (v_1 v_2)^2 + v_2^2  in  A
  is NOT nilpotent: for every k >= 1,
    coeff_0(x^{F_{3k}}(t_{3k+4})) = t_{3k+1} != 0,
  where F_0 = F_1 = 1, F_{n+2} = F_{n+1} + F_n.
  Hence x^n != 0 for all n in Nat, so A is NOT a nil algebra.
-/

namespace ZelmanovProblem6

/-! ## Section 1: Characteristic-2 Commutative Rings -/

class CharTwoRing (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_self : ∀ a : K, add a a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero

section RingLemmas
variable {K : Type} [CharTwoRing K]

def kZero : K := CharTwoRing.zero
def kOne : K := CharTwoRing.one
def kAdd (a b : K) : K := CharTwoRing.add a b
def kMul (a b : K) : K := CharTwoRing.mul a b

theorem kAdd_assoc (a b c : K) : kAdd (kAdd a b) c = kAdd a (kAdd b c) :=
  CharTwoRing.add_assoc a b c

theorem kAdd_comm (a b : K) : kAdd a b = kAdd b a :=
  CharTwoRing.add_comm a b

theorem kZero_add (a : K) : kAdd kZero a = a :=
  CharTwoRing.zero_add a

theorem kAdd_zero (a : K) : kAdd a kZero = a := by
  rw [kAdd_comm, kZero_add]

theorem kAdd_self (a : K) : kAdd a a = kZero :=
  CharTwoRing.add_self a

theorem kAdd_left_comm (a b c : K) : kAdd a (kAdd b c) = kAdd b (kAdd a c) := by
  rw [← kAdd_assoc, kAdd_comm a b, kAdd_assoc]

theorem kAdd_right_comm (a b c : K) : kAdd (kAdd a b) c = kAdd (kAdd a c) b := by
  rw [kAdd_assoc, kAdd_comm b c, ← kAdd_assoc]

theorem kAdd_cancel_left (a b : K) : kAdd a (kAdd a b) = b := by
  rw [← kAdd_assoc, kAdd_self, kZero_add]

theorem kAdd_cancel_right (a b : K) : kAdd (kAdd a b) b = a := by
  rw [kAdd_assoc, kAdd_self, kAdd_zero]

theorem kMul_assoc (a b c : K) : kMul (kMul a b) c = kMul a (kMul b c) :=
  CharTwoRing.mul_assoc a b c

theorem kMul_comm (a b : K) : kMul a b = kMul b a :=
  CharTwoRing.mul_comm a b

theorem kOne_mul (a : K) : kMul kOne a = a :=
  CharTwoRing.one_mul a

theorem kMul_one (a : K) : kMul a kOne = a := by
  rw [kMul_comm, kOne_mul]

theorem kLeft_distrib (a b c : K) : kMul a (kAdd b c) = kAdd (kMul a b) (kMul a c) :=
  CharTwoRing.left_distrib a b c

theorem kRight_distrib (a b c : K) : kMul (kAdd a b) c = kAdd (kMul a c) (kMul b c) := by
  rw [kMul_comm, kLeft_distrib, kMul_comm c a, kMul_comm c b]

theorem kMul_zero (a : K) : kMul a kZero = kZero := by
  have h : kAdd (kMul a kZero) (kMul a kZero) = kMul a kZero := by
    rw [← kLeft_distrib, kZero_add]
  rw [kAdd_self] at h
  exact h.symm

theorem kZero_mul (a : K) : kMul kZero a = kZero := by
  rw [kMul_comm, kMul_zero]

theorem kOne_ne_zero : (kOne : K) ≠ kZero :=
  CharTwoRing.one_ne_zero

theorem kIte_xor (p q : Bool) (x : K) :
    (if xor p q then x else kZero) =
    kAdd (if p then x else kZero) (if q then x else kZero) := by
  cases p <;> cases q <;> simp [kZero_add, kAdd_zero, kAdd_self]

/-- F_2 as a CharTwoRing instance. -/
instance : CharTwoRing Bool where
  zero := false
  one := true
  add := xor
  mul := and
  add_assoc := by decide
  add_comm := by decide
  zero_add := by decide
  add_self := by decide
  mul_assoc := by decide
  mul_comm := by decide
  one_mul := by decide
  left_distrib := by decide
  one_ne_zero := by decide

/-- Finite sum in K over 0..n-1. -/
def kSum (n : Nat) (g : Nat → K) : K :=
  match n with
  | 0 => kZero
  | n + 1 => kAdd (kSum n g) (g n)

theorem kSum_zero_fn (n : Nat) : kSum n (fun _ => kZero) = (kZero : K) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [kSum, ih, kZero_add]

theorem kSum_congr {n : Nat} {g₁ g₂ : Nat → K} (h : ∀ i, i < n → g₁ i = g₂ i) :
    kSum n g₁ = kSum n g₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [kSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem kSum_add (n : Nat) (g₁ g₂ : Nat → K) :
    kSum n (fun i => kAdd (g₁ i) (g₂ i)) = kAdd (kSum n g₁) (kSum n g₂) := by
  induction n with
  | zero => simp [kSum, kZero_add]
  | succ n ih =>
    simp only [kSum]
    rw [ih, kAdd_assoc, kAdd_assoc, kAdd_left_comm (kSum n g₂)]

theorem kSum_smul (n : Nat) (c : K) (g : Nat → K) :
    kSum n (fun i => kMul c (g i)) = kMul c (kSum n g) := by
  induction n with
  | zero => simp [kSum, kMul_zero]
  | succ n ih =>
    simp only [kSum]
    rw [ih, kLeft_distrib]

theorem kSum_ext_zero {n m : Nat} (hnm : n ≤ m) (g : Nat → K)
    (hz : ∀ i, n ≤ i → i < m → g i = kZero) :
    kSum m g = kSum n g := by
  induction m with
  | zero =>
    have : n = 0 := Nat.eq_zero_of_le_zero hnm
    subst this; rfl
  | succ m ih =>
    by_cases h : n = m + 1
    · subst h; rfl
    · have hle : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hnm h)
      simp only [kSum]
      rw [hz m hle (Nat.lt_succ_self m), kAdd_zero]
      exact ih hle (fun i hi1 hi2 => hz i hi1 (Nat.lt_succ_of_lt hi2))

end RingLemmas

/-! ## Section 2: Bitwise Helpers and Truncated Polynomial Algebra T -/

theorem eq_of_testBit_eq {a b : Nat} (h : ∀ j, Nat.testBit a j = Nat.testBit b j) : a = b :=
  Nat.eq_of_testBit_eq h

theorem add_eq_or_of_and_eq_zero : ∀ {a b : Nat}, a &&& b = 0 → a + b = a ||| b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    by_cases ha : a = 0
    · subst ha; simp
    · have ha2 : a / 2 < a := Nat.div_lt_self (Nat.pos_of_ne_zero ha) (by omega)
      have hdiv : (a / 2) &&& (b / 2) = 0 := by
        apply eq_of_testBit_eq; intro j
        have hj := congrArg (fun x => Nat.testBit x (j + 1)) h
        rw [Nat.testBit_and, Nat.zero_testBit] at hj
        rw [Nat.testBit_and, Nat.testBit_div_two, Nat.testBit_div_two, Nat.zero_testBit]
        exact hj
      have hrec := ih (a / 2) ha2 hdiv
      have h0 := congrArg (fun x => Nat.testBit x 0) h
      rw [Nat.testBit_and, Nat.zero_testBit] at h0
      have hor_div : (a ||| b) / 2 = (a / 2) ||| (b / 2) := by
        apply eq_of_testBit_eq; intro j
        rw [Nat.testBit_div_two, Nat.testBit_or, Nat.testBit_or,
            Nat.testBit_div_two, Nat.testBit_div_two]
      have hor_mod : (a ||| b) % 2 = a % 2 + b % 2 := by
        have hmod : ∀ x : Nat, Nat.testBit x 0 = decide (x % 2 = 1) := by
          intro x
          have h1 : Nat.testBit x 0 = ((x % 2) == 1) := by
            simp [Nat.testBit, Nat.shiftRight_zero]
          rw [h1]
          cases h2 : (x % 2 == 1)
          · have : x % 2 ≠ 1 := beq_eq_false_iff_ne.mp h2
            simp [this]
          · have : x % 2 = 1 := beq_iff_eq.mp h2
            simp [this]
        have hmo : Nat.testBit (a ||| b) 0 = (Nat.testBit a 0 || Nat.testBit b 0) :=
          Nat.testBit_or a b 0
        rw [hmod, hmod] at h0
        rw [hmod, hmod, hmod] at hmo
        have ha2' : a % 2 < 2 := Nat.mod_lt a (by omega)
        have hb2' : b % 2 < 2 := Nat.mod_lt b (by omega)
        have ho2' : (a ||| b) % 2 < 2 := Nat.mod_lt _ (by omega)
        by_cases ha1 : a % 2 = 1 <;> by_cases hb1 : b % 2 = 1
        · rw [decide_eq_true ha1, decide_eq_true hb1] at h0; cases h0
        · rw [decide_eq_true ha1, decide_eq_false hb1] at hmo
          have ho1 : (a ||| b) % 2 = 1 := of_decide_eq_true hmo
          omega
        · rw [decide_eq_false ha1, decide_eq_true hb1] at hmo
          have ho1 : (a ||| b) % 2 = 1 := of_decide_eq_true hmo
          omega
        · rw [decide_eq_false ha1, decide_eq_false hb1] at hmo
          have ho0 : ¬((a ||| b) % 2 = 1) := of_decide_eq_false hmo
          omega
      have hda := Nat.div_add_mod a 2
      have hdb := Nat.div_add_mod b 2
      have hdo := Nat.div_add_mod (a ||| b) 2
      rw [hor_div, hor_mod, ← hrec] at hdo
      omega

theorem testBit_one_shiftLeft (i j : Nat) :
    Nat.testBit (1 <<< i) j = decide (i = j) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem testBit_xor_one_shiftLeft (m i j : Nat) :
    Nat.testBit (m ^^^ (1 <<< i)) j =
    if j = i then !Nat.testBit m j else Nat.testBit m j := by
  rw [Nat.testBit_xor, testBit_one_shiftLeft]
  by_cases h : j = i
  · subst h; simp
  · have h' : ¬(i = j) := fun he => h he.symm
    simp [h, h']

theorem testBit_or_one_shiftLeft (m i j : Nat) :
    Nat.testBit (m ||| (1 <<< i)) j =
    if j = i then true else Nat.testBit m j := by
  rw [Nat.testBit_or, testBit_one_shiftLeft]
  by_cases h : j = i
  · subst h; simp
  · have h' : ¬(i = j) := fun he => h he.symm
    simp [h, h']

theorem le_or_one_shiftLeft (m i : Nat) : m ≤ m ||| (1 <<< i) := by
  by_cases h : Nat.testBit m i = true
  · have heq : m ||| (1 <<< i) = m := by
      apply eq_of_testBit_eq; intro j
      rw [testBit_or_one_shiftLeft]
      split
      · next hj => subst hj; exact h.symm
      · rfl
    rw [heq]; exact Nat.le_refl m
  · have hf : Nat.testBit m i = false := by cases hb : Nat.testBit m i <;> simp_all
    have hdisj : m &&& (1 <<< i) = 0 := by
      apply eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
      by_cases hj : i = j
      · subst hj; simp [hf]
      · simp [hj]
    have hadd : m + (1 <<< i) = m ||| (1 <<< i) := add_eq_or_of_and_eq_zero hdisj
    rw [← hadd]
    exact Nat.le_add_right m (1 <<< i)

theorem xor_one_shiftLeft_add_ge (m i : Nat) : m ≤ (m ^^^ (1 <<< i)) + (1 <<< i) := by
  by_cases h : Nat.testBit m i = true
  · have hf : Nat.testBit (m ^^^ (1 <<< i)) i = false := by
      rw [testBit_xor_one_shiftLeft]; simp [h]
    have hdisj : (m ^^^ (1 <<< i)) &&& (1 <<< i) = 0 := by
      apply eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
      by_cases hj : i = j
      · subst hj; simp [hf]
      · simp [hj]
    have hadd : (m ^^^ (1 <<< i)) + (1 <<< i) = (m ^^^ (1 <<< i)) ||| (1 <<< i) :=
      add_eq_or_of_and_eq_zero hdisj
    have heq : (m ^^^ (1 <<< i)) ||| (1 <<< i) = m := by
      apply eq_of_testBit_eq; intro j
      rw [testBit_or_one_shiftLeft, testBit_xor_one_shiftLeft]
      split
      · next hj => subst hj; exact h.symm
      · rfl
    rw [hadd, heq]; exact Nat.le_refl m
  · have hf : Nat.testBit m i = false := by cases hb : Nat.testBit m i <;> simp_all
    have hdisj : m &&& (1 <<< i) = 0 := by
      apply eq_of_testBit_eq; intro j
      rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
      by_cases hj : i = j
      · subst hj; simp [hf]
      · simp [hj]
    have hadd : m + (1 <<< i) = m ^^^ (1 <<< i) := by
      rw [add_eq_or_of_and_eq_zero hdisj]
      apply eq_of_testBit_eq; intro j
      rw [testBit_or_one_shiftLeft, testBit_xor_one_shiftLeft]
      split
      · next hj => subst hj; simp [hf]
      · rfl
    have hle : m ≤ m + (1 <<< i) := Nat.le_add_right m (1 <<< i)
    rw [hadd] at hle
    exact Nat.le_trans hle (Nat.le_add_right _ _)

/-- Low-bit mask: bits a, a+1, ..., b-1 are 1 (0 if b <= a). -/
def rangeMask (a b : Nat) : Nat :=
  if b ≤ a then 0 else ((1 <<< (b - a)) - 1) <<< a

theorem testBit_two_pow_sub_one (k j : Nat) :
    Nat.testBit ((1 <<< k) - 1) j = decide (j < k) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.testBit_two_pow_sub_one k j

theorem testBit_rangeMask (a b j : Nat) :
    Nat.testBit (rangeMask a b) j = decide (a ≤ j ∧ j < b) := by
  unfold rangeMask
  by_cases hba : b ≤ a
  · simp only [hba, ↓reduceIte, Nat.zero_testBit]
    have : ¬(a ≤ j ∧ j < b) := by omega
    simp [this]
  · simp only [hba, ↓reduceIte, Nat.testBit_shiftLeft]
    by_cases haj : a ≤ j
    · simp only [haj, decide_true, Bool.true_and]
      rw [testBit_two_pow_sub_one]
      by_cases hlt : j - a < b - a
      · have h2 : j < b := by omega
        simp [hlt, h2]
      · have h2 : ¬(j < b) := by omega
        simp [hlt, h2]
    · have h2 : ¬(a ≤ j ∧ j < b) := by omega
      rw [decide_eq_false haj, decide_eq_false h2]
      rfl

theorem rangeMask_self (a : Nat) : rangeMask a a = 0 := by
  unfold rangeMask; simp

theorem testBit_zero_of_ge {m i : Nat} (h : m < 1 <<< i) : Nat.testBit m i = false := by
  rw [Nat.shiftLeft_eq, Nat.one_mul] at h
  exact Nat.testBit_lt_two_pow h

theorem lt_one_shiftLeft_succ (m : Nat) : m < 1 <<< (m + 1) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  have h := Nat.lt_two_pow_self (n := m + 1)
  omega

/-- The truncated polynomial algebra T = K[t_0, t_1, ... | t_i^2 = 0].
    Monomials are encoded as Nat (bit i = exponent of t_i in {0, 1}). -/
structure TruncPoly (K : Type) [CharTwoRing K] where
  coeff : Nat → K
  finSupp : ∃ B : Nat, ∀ m : Nat, B ≤ m → coeff m = kZero

section TruncPolyOps
variable {K : Type} [CharTwoRing K]

theorem TruncPoly.ext {f g : TruncPoly K} (h : ∀ m, f.coeff m = g.coeff m) : f = g := by
  cases f; cases g; simp only [TruncPoly.mk.injEq]; funext m; exact h m

def tpZero : TruncPoly K where
  coeff := fun _ => kZero
  finSupp := ⟨0, fun _ _ => rfl⟩

def tpAdd (f g : TruncPoly K) : TruncPoly K where
  coeff := fun m => kAdd (f.coeff m) (g.coeff m)
  finSupp := by
    rcases f.finSupp with ⟨Bf, hBf⟩
    rcases g.finSupp with ⟨Bg, hBg⟩
    refine ⟨max Bf Bg, fun m hm => ?_⟩
    rw [hBf m (Nat.le_trans (Nat.le_max_left Bf Bg) hm),
        hBg m (Nat.le_trans (Nat.le_max_right Bf Bg) hm), kZero_add]

def tpSmul (c : K) (f : TruncPoly K) : TruncPoly K where
  coeff := fun m => kMul c (f.coeff m)
  finSupp := by
    rcases f.finSupp with ⟨Bf, hBf⟩
    exact ⟨Bf, fun m hm => by rw [hBf m hm, kMul_zero]⟩

/-- Monomial basis element t^m. -/
def tpMon (m : Nat) : TruncPoly K where
  coeff := fun n => if n = m then kOne else kZero
  finSupp := ⟨m + 1, fun n hn => by
    have : n ≠ m := by omega
    simp [this]⟩

/-- Generator variable t_i. -/
def tpVar (i : Nat) : TruncPoly K := tpMon (1 <<< i)

theorem tpAdd_assoc (f g h : TruncPoly K) : tpAdd (tpAdd f g) h = tpAdd f (tpAdd g h) := by
  apply TruncPoly.ext; intro m; exact kAdd_assoc _ _ _

theorem tpAdd_comm (f g : TruncPoly K) : tpAdd f g = tpAdd g f := by
  apply TruncPoly.ext; intro m; exact kAdd_comm _ _

theorem tpZero_add (f : TruncPoly K) : tpAdd tpZero f = f := by
  apply TruncPoly.ext; intro m; exact kZero_add _

theorem tpAdd_zero (f : TruncPoly K) : tpAdd f tpZero = f := by
  apply TruncPoly.ext; intro m; exact kAdd_zero _

theorem tpAdd_self (f : TruncPoly K) : tpAdd f f = tpZero := by
  apply TruncPoly.ext; intro m; exact kAdd_self _

theorem tpAdd_left_comm (f g h : TruncPoly K) : tpAdd f (tpAdd g h) = tpAdd g (tpAdd f h) := by
  apply TruncPoly.ext; intro m; exact kAdd_left_comm _ _ _

theorem tpAdd_right_comm (f g h : TruncPoly K) : tpAdd (tpAdd f g) h = tpAdd (tpAdd f h) g := by
  apply TruncPoly.ext; intro m; exact kAdd_right_comm _ _ _

theorem tpSmul_add (c : K) (f g : TruncPoly K) :
    tpSmul c (tpAdd f g) = tpAdd (tpSmul c f) (tpSmul c g) := by
  apply TruncPoly.ext; intro m; exact kLeft_distrib _ _ _

theorem tpSmul_zero (c : K) : tpSmul c (tpZero : TruncPoly K) = tpZero := by
  apply TruncPoly.ext; intro m; exact kMul_zero _

theorem tpVar_ne_zero (i : Nat) : (tpVar i : TruncPoly K) ≠ tpZero := by
  intro h
  have hc := congrArg (fun p => p.coeff (1 <<< i)) h
  simp [tpVar, tpMon, tpZero] at hc
  exact kOne_ne_zero hc

/-- Multiplication by a single generator t_i. -/
def mulVar (i : Nat) (f : TruncPoly K) : TruncPoly K where
  coeff := fun m => if Nat.testBit m i then f.coeff (m ^^^ (1 <<< i)) else kZero
  finSupp := by
    rcases f.finSupp with ⟨B, hB⟩
    refine ⟨B + (1 <<< i), fun m hm => ?_⟩
    split
    · apply hB
      have hle := xor_one_shiftLeft_add_ge m i
      omega
    · rfl

/-- Partial derivative d_i = d / dt_i. -/
def deriv (i : Nat) (f : TruncPoly K) : TruncPoly K where
  coeff := fun m => if Nat.testBit m i then kZero else f.coeff (m ||| (1 <<< i))
  finSupp := by
    rcases f.finSupp with ⟨B, hB⟩
    refine ⟨B, fun m hm => ?_⟩
    split
    · rfl
    · exact hB _ (Nat.le_trans hm (le_or_one_shiftLeft m i))

/-- Algebra multiplication on T = K[t_0, t_1, ... | t_i^2 = 0]. -/
def tpMul (f g : TruncPoly K) : TruncPoly K where
  coeff := fun m =>
    kSum (m + 1) (fun a => if (a &&& m) == a then kMul (f.coeff a) (g.coeff (m ^^^ a)) else kZero)
  finSupp := by
    rcases f.finSupp with ⟨Bf, hBf⟩
    rcases g.finSupp with ⟨Bg, hBg⟩
    refine ⟨Bf + Bg, fun m hm => ?_⟩
    have hzero : ∀ a, a < m + 1 →
        (if (a &&& m) == a then kMul (f.coeff a) (g.coeff (m ^^^ a)) else kZero) = kZero := by
      intro a _
      split
      · next hsub =>
        have ha_eq : a &&& m = a := beq_iff_eq.mp hsub
        have hdisj : a &&& (m ^^^ a) = 0 := by
          apply eq_of_testBit_eq; intro j
          have hj := congrArg (fun x => Nat.testBit x j) ha_eq
          rw [Nat.testBit_and] at hj
          rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
          cases h1 : Nat.testBit a j <;> cases h2 : Nat.testBit m j <;> simp_all
        have hor : a ||| (m ^^^ a) = m := by
          apply eq_of_testBit_eq; intro j
          have hj := congrArg (fun x => Nat.testBit x j) ha_eq
          rw [Nat.testBit_and] at hj
          rw [Nat.testBit_or, Nat.testBit_xor]
          cases h1 : Nat.testBit a j <;> cases h2 : Nat.testBit m j <;> simp_all
        have hsum : a + (m ^^^ a) = m := by
          rw [add_eq_or_of_and_eq_zero hdisj, hor]
        by_cases h1 : Bf ≤ a
        · rw [hBf a h1, kZero_mul]
        · have h2 : Bg ≤ m ^^^ a := by omega
          rw [hBg _ h2, kMul_zero]
      · rfl
    rw [kSum_congr hzero, kSum_zero_fn]

theorem mulVar_add (i : Nat) (f g : TruncPoly K) :
    mulVar i (tpAdd f g) = tpAdd (mulVar i f) (mulVar i g) := by
  apply TruncPoly.ext; intro m; simp only [mulVar, tpAdd]
  split <;> simp [kZero_add]

theorem mulVar_zero (i : Nat) : mulVar i (tpZero : TruncPoly K) = tpZero := by
  apply TruncPoly.ext; intro m; simp [mulVar, tpZero]

theorem mulVar_smul (i : Nat) (c : K) (f : TruncPoly K) :
    mulVar i (tpSmul c f) = tpSmul c (mulVar i f) := by
  apply TruncPoly.ext; intro m; simp only [mulVar, tpSmul]
  split <;> simp [kMul_zero]

theorem mulVar_self (i : Nat) (f : TruncPoly K) : mulVar i (mulVar i f) = tpZero := by
  apply TruncPoly.ext; intro m; simp only [mulVar, tpZero]
  split
  · next h =>
    have hf : Nat.testBit (m ^^^ (1 <<< i)) i = false := by
      rw [testBit_xor_one_shiftLeft]; simp [h]
    simp [hf]
  · rfl

theorem mulVar_comm (i j : Nat) (f : TruncPoly K) :
    mulVar i (mulVar j f) = mulVar j (mulVar i f) := by
  apply TruncPoly.ext; intro m; simp only [mulVar]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := fun h => hij h.symm
    have hb1 : Nat.testBit (m ^^^ (1 <<< i)) j = Nat.testBit m j := by
      rw [testBit_xor_one_shiftLeft]; simp [hji]
    have hb2 : Nat.testBit (m ^^^ (1 <<< j)) i = Nat.testBit m i := by
      rw [testBit_xor_one_shiftLeft]; simp [hij]
    rw [hb1, hb2]
    cases Nat.testBit m i <;> cases Nat.testBit m j <;> simp
    have hxor : (m ^^^ (1 <<< i)) ^^^ (1 <<< j) = (m ^^^ (1 <<< j)) ^^^ (1 <<< i) := by
      apply eq_of_testBit_eq; intro k
      simp only [Nat.testBit_xor]
      cases Nat.testBit m k <;> cases Nat.testBit (1 <<< i) k <;> cases Nat.testBit (1 <<< j) k <;> rfl
    rw [hxor]

theorem deriv_add (i : Nat) (f g : TruncPoly K) :
    deriv i (tpAdd f g) = tpAdd (deriv i f) (deriv i g) := by
  apply TruncPoly.ext; intro m; simp only [deriv, tpAdd]
  split <;> simp [kZero_add]

theorem deriv_zero (i : Nat) : deriv i (tpZero : TruncPoly K) = tpZero := by
  apply TruncPoly.ext; intro m; simp [deriv, tpZero]

theorem deriv_smul (i : Nat) (c : K) (f : TruncPoly K) :
    deriv i (tpSmul c f) = tpSmul c (deriv i f) := by
  apply TruncPoly.ext; intro m; simp only [deriv, tpSmul]
  split <;> simp [kMul_zero]

theorem deriv_self (i : Nat) (f : TruncPoly K) : deriv i (deriv i f) = tpZero := by
  apply TruncPoly.ext; intro m; simp only [deriv, tpZero]
  split
  · rfl
  · have ht : Nat.testBit (m ||| (1 <<< i)) i = true := by
      rw [testBit_or_one_shiftLeft]; simp
    simp [ht]

theorem deriv_comm (i j : Nat) (f : TruncPoly K) :
    deriv i (deriv j f) = deriv j (deriv i f) := by
  apply TruncPoly.ext; intro m; simp only [deriv]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := fun h => hij h.symm
    have hb1 : Nat.testBit (m ||| (1 <<< i)) j = Nat.testBit m j := by
      rw [testBit_or_one_shiftLeft]; simp [hji]
    have hb2 : Nat.testBit (m ||| (1 <<< j)) i = Nat.testBit m i := by
      rw [testBit_or_one_shiftLeft]; simp [hij]
    rw [hb1, hb2]
    cases Nat.testBit m i <;> cases Nat.testBit m j <;> simp
    have hor : (m ||| (1 <<< i)) ||| (1 <<< j) = (m ||| (1 <<< j)) ||| (1 <<< i) := by
      apply eq_of_testBit_eq; intro k
      simp only [Nat.testBit_or]
      cases Nat.testBit m k <;> cases Nat.testBit (1 <<< i) k <;> cases Nat.testBit (1 <<< j) k <;> rfl
    rw [hor]

theorem deriv_mulVar_ne {i j : Nat} (hij : i ≠ j) (f : TruncPoly K) :
    deriv i (mulVar j f) = mulVar j (deriv i f) := by
  apply TruncPoly.ext; intro m; simp only [deriv, mulVar]
  have hji : j ≠ i := fun h => hij h.symm
  have hb1 : Nat.testBit (m ||| (1 <<< i)) j = Nat.testBit m j := by
    rw [testBit_or_one_shiftLeft]; simp [hji]
  have hb2 : Nat.testBit (m ^^^ (1 <<< j)) i = Nat.testBit m i := by
    rw [testBit_xor_one_shiftLeft]; simp [hij]
  rw [hb1, hb2]
  cases Nat.testBit m i <;> cases Nat.testBit m j <;> simp
  have heq : (m ||| (1 <<< i)) ^^^ (1 <<< j) = (m ^^^ (1 <<< j)) ||| (1 <<< i) := by
    apply eq_of_testBit_eq; intro k
    rw [testBit_xor_one_shiftLeft, testBit_or_one_shiftLeft,
        testBit_or_one_shiftLeft, testBit_xor_one_shiftLeft]
    by_cases hk1 : k = j
    · subst hk1; simp [hji]
    · by_cases hk2 : k = i
      · subst hk2; simp [hij]
      · simp [hk1, hk2]
  rw [heq]

/-- Predicate: f has no occurrence of t_i. -/
def NoVar (i : Nat) (f : TruncPoly K) : Prop :=
  ∀ m : Nat, Nat.testBit m i = true → f.coeff m = kZero

/-- Predicate: f lies in T^{(r)} = K[t_r, t_{r+1}, ...]. -/
def NoVarsBelow (r : Nat) (f : TruncPoly K) : Prop :=
  ∀ j : Nat, j < r → NoVar j f

theorem deriv_eq_zero_of_noVar {i : Nat} {f : TruncPoly K} (h : NoVar i f) :
    deriv i f = tpZero := by
  apply TruncPoly.ext; intro m; simp only [deriv, tpZero]
  split
  · rfl
  · exact h _ (by rw [testBit_or_one_shiftLeft]; simp)

theorem deriv_mulVar_eq {i : Nat} {f : TruncPoly K} (h : NoVar i f) :
    deriv i (mulVar i f) = f := by
  apply TruncPoly.ext; intro m; simp only [deriv, mulVar]
  cases hb : Nat.testBit m i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have ht : Nat.testBit (m ||| (1 <<< i)) i = true := by
      rw [testBit_or_one_shiftLeft]; simp
    simp only [ht, ↓reduceIte]
    have heq : (m ||| (1 <<< i)) ^^^ (1 <<< i) = m := by
      apply eq_of_testBit_eq; intro k
      rw [testBit_xor_one_shiftLeft, testBit_or_one_shiftLeft]
      split
      · next hk => subst hk; simp [hb]
      · rfl
    rw [heq]
  · simp only [↓reduceIte]
    exact (h m hb).symm

theorem deriv_mulVar_comm (i : Nat) (f : TruncPoly K) :
    tpAdd (deriv i (mulVar i f)) (mulVar i (deriv i f)) = f := by
  apply TruncPoly.ext; intro m; simp only [tpAdd, deriv, mulVar]
  cases hb : Nat.testBit m i
  · simp only [Bool.false_eq_true, ↓reduceIte, kAdd_zero]
    have ht : Nat.testBit (m ||| (1 <<< i)) i = true := by
      rw [testBit_or_one_shiftLeft]; simp
    simp only [ht, ↓reduceIte]
    have heq : (m ||| (1 <<< i)) ^^^ (1 <<< i) = m := by
      apply eq_of_testBit_eq; intro k
      rw [testBit_xor_one_shiftLeft, testBit_or_one_shiftLeft]
      split
      · next hk => subst hk; simp [hb]
      · rfl
    rw [heq]
  · simp only [↓reduceIte, kZero_add]
    have hf : Nat.testBit (m ^^^ (1 <<< i)) i = false := by
      rw [testBit_xor_one_shiftLeft]; simp [hb]
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have heq : (m ^^^ (1 <<< i)) ||| (1 <<< i) = m := by
      apply eq_of_testBit_eq; intro k
      rw [testBit_or_one_shiftLeft, testBit_xor_one_shiftLeft]
      split
      · next hk => subst hk; simp [hb]
      · rfl
    rw [heq]

/-! ## Section 3: The Petrogradsky-Shestakov-Zelmanov Derivations v_n -/

/-- Single term (t_{n-1} ... t_{i-2}) d_i(f) evaluated at monomial m (for n >= 1, i >= n). -/
def vTerm (n i : Nat) (f : TruncPoly K) (m : Nat) : K :=
  if i < n then kZero
  else if Nat.testBit m i then kZero
  else if (m &&& rangeMask (n - 1) (i - 1)) == rangeMask (n - 1) (i - 1) then
    f.coeff ((m ^^^ rangeMask (n - 1) (i - 1)) ||| (1 <<< i))
  else kZero

theorem vTerm_gt_zero {n i : Nat} {f : TruncPoly K} {m : Nat}
    (hn : 1 ≤ n) (hi1 : m + 2 < i) (hi2 : n < i) :
    vTerm n i f m = kZero := by
  unfold vTerm
  have hlt : ¬(i < n) := by omega
  simp only [hlt, ↓reduceIte]
  cases hbi : Nat.testBit m i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hmask : ((m &&& rangeMask (n - 1) (i - 1)) == rangeMask (n - 1) (i - 1)) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      let k := max (m + 1) (n - 1)
      have hj : Nat.testBit (m &&& rangeMask (n - 1) (i - 1)) k =
                Nat.testBit (rangeMask (n - 1) (i - 1)) k :=
        congrArg (fun x => Nat.testBit x k) heq
      rw [Nat.testBit_and, testBit_rangeMask] at hj
      have hm_lt_k : m < 1 <<< k := by
        have h1 := lt_one_shiftLeft_succ m
        have h2 : 1 <<< (m + 1) ≤ 1 <<< k := by
          simp only [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
        omega
      have hlt_m : Nat.testBit m k = false := testBit_zero_of_ge hm_lt_k
      have hrange : n - 1 ≤ k ∧ k < i - 1 := by omega
      rw [hlt_m, decide_eq_true hrange] at hj
      cases hj
    simp [hmask]
  · rfl

theorem vTerm_src_gt {n i m : Nat} (hn : 1 ≤ n) (hin : n ≤ i)
    (hbi : Nat.testBit m i = false)
    (hmask : (m &&& rangeMask (n - 1) (i - 1)) = rangeMask (n - 1) (i - 1)) :
    m < (m ^^^ rangeMask (n - 1) (i - 1)) ||| (1 <<< i) := by
  let rm := rangeMask (n - 1) (i - 1)
  have hmask' : m &&& rm = rm := hmask
  have hrm_lt : rm < 1 <<< i := by
    have hrm_le : rm < 1 <<< (i - 1) := by
      change rangeMask (n - 1) (i - 1) < 1 <<< (i - 1)
      unfold rangeMask
      by_cases h : i - 1 ≤ n - 1
      · simp only [h, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.two_pow_pos (i - 1)
      · simp only [h, ↓reduceIte, Nat.shiftLeft_eq, Nat.one_mul]
        have hsub : (2 ^ (i - 1 - (n - 1)) - 1) * 2 ^ (n - 1) < 2 ^ (i - 1 - (n - 1)) * 2 ^ (n - 1) := by
          apply Nat.mul_lt_mul_of_pos_right
          · have := Nat.two_pow_pos (i - 1 - (n - 1)); omega
          · exact Nat.two_pow_pos (n - 1)
        rw [← Nat.pow_add] at hsub
        have he : i - 1 - (n - 1) + (n - 1) = i - 1 := by omega
        rw [he] at hsub; exact hsub
    have hpow : 1 <<< (i - 1) ≤ 1 <<< i := by
      simp only [Nat.shiftLeft_eq, Nat.one_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hdisj1 : (m ^^^ rm) &&& rm = 0 := by
    apply eq_of_testBit_eq; intro j
    have hj := congrArg (fun x => Nat.testBit x j) hmask'
    rw [Nat.testBit_and] at hj
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases h1 : Nat.testBit m j <;> cases h2 : Nat.testBit rm j <;> simp_all
  have hor1 : (m ^^^ rm) ||| rm = m := by
    apply eq_of_testBit_eq; intro j
    have hj := congrArg (fun x => Nat.testBit x j) hmask'
    rw [Nat.testBit_and] at hj
    rw [Nat.testBit_or, Nat.testBit_xor]
    cases h1 : Nat.testBit m j <;> cases h2 : Nat.testBit rm j <;> simp_all
  have hsum1 : (m ^^^ rm) + rm = m := by
    rw [add_eq_or_of_and_eq_zero hdisj1, hor1]
  have hbit_rm : Nat.testBit rm i = false := testBit_zero_of_ge hrm_lt
  have hbit_s : Nat.testBit (m ^^^ rm) i = false := by
    rw [Nat.testBit_xor, hbi, hbit_rm]; rfl
  have hdisj2 : (m ^^^ rm) &&& (1 <<< i) = 0 := by
    apply eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
    by_cases hj : i = j
    · subst hj; simp [hbit_s]
    · simp [hj]
  have hsum2 : (m ^^^ rm) + (1 <<< i) = (m ^^^ rm) ||| (1 <<< i) :=
    add_eq_or_of_and_eq_zero hdisj2
  change m < (m ^^^ rm) ||| (1 <<< i)
  omega

/-- The Petrogradsky-Shestakov-Zelmanov derivation v_n (for n >= 1):
    v_n(f) = d_n(f) + sum_{i >= n+1} (t_{n-1} ... t_{i-2}) d_i(f). -/
def vOp (n : Nat) (f : TruncPoly K) : TruncPoly K where
  coeff := fun m => kSum (max (m + 3) (n + 1)) (fun i => vTerm n i f m)
  finSupp := by
    rcases f.finSupp with ⟨B, hB⟩
    refine ⟨B, fun m hm => ?_⟩
    by_cases hn : 1 ≤ n
    · have hzero : ∀ i, i < max (m + 3) (n + 1) → vTerm n i f m = kZero := by
        intro i _
        unfold vTerm
        by_cases hlt : i < n
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          cases hbi : Nat.testBit m i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split
            · next hmask =>
              apply hB
              have hgt := vTerm_src_gt hn (Nat.le_of_not_lt hlt) hbi (beq_iff_eq.mp hmask)
              omega
            · rfl
          · rfl
      rw [kSum_congr hzero, kSum_zero_fn]
    · have hn0 : n = 0 := by omega
      subst hn0
      have hzero : ∀ i, i < max (m + 3) (0 + 1) → vTerm 0 i f m = kZero := by
        intro i _
        unfold vTerm
        simp only [Nat.not_lt_zero, ↓reduceIte]
        cases hbi : Nat.testBit m i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · next hmask =>
            apply hB
            by_cases hi0 : i = 0
            · subst hi0
              rw [rangeMask_self, Nat.xor_zero]
              exact Nat.le_trans hm (le_or_one_shiftLeft m 0)
            · have hmask1 : m &&& rangeMask (1 - 1) (i - 1) = rangeMask (1 - 1) (i - 1) :=
                beq_iff_eq.mp hmask
              have hgt := vTerm_src_gt (n := 1) (by omega) (by omega) hbi hmask1
              exact Nat.le_trans hm (Nat.le_of_lt hgt)
          · rfl
        · rfl
      rw [kSum_congr hzero, kSum_zero_fn]

theorem vOp_add (n : Nat) (f g : TruncPoly K) :
    vOp n (tpAdd f g) = tpAdd (vOp n f) (vOp n g) := by
  apply TruncPoly.ext; intro m
  simp only [vOp, tpAdd]
  rw [← kSum_add]
  apply kSum_congr; intro i _
  unfold vTerm
  split
  · simp [kZero_add]
  · split
    · simp [kZero_add]
    · split
      · rfl
      · simp [kZero_add]

theorem vOp_zero (n : Nat) : vOp n (tpZero : TruncPoly K) = tpZero := by
  apply TruncPoly.ext; intro m
  change kSum (max (m + 3) (n + 1)) (fun i => vTerm n i (tpZero : TruncPoly K) m) = kZero
  have h : ∀ i, i < max (m + 3) (n + 1) → vTerm n i (tpZero : TruncPoly K) m = kZero := by
    intro i _; unfold vTerm
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · rfl
  rw [kSum_congr h, kSum_zero_fn]

theorem vOp_smul (n : Nat) (c : K) (f : TruncPoly K) :
    vOp n (tpSmul c f) = tpSmul c (vOp n f) := by
  apply TruncPoly.ext; intro m
  simp only [vOp, tpSmul]
  rw [← kSum_smul]
  apply kSum_congr; intro i _
  unfold vTerm
  split
  · simp [kMul_zero]
  · split
    · simp [kMul_zero]
    · split
      · rfl
      · simp [kMul_zero]

theorem kSum_single {M n : Nat} (hnM : n < M) (v : K) :
    kSum M (fun i => if i = n then v else kZero) = v := by
  induction M with
  | zero => omega
  | succ M ih =>
    simp only [kSum]
    by_cases h : M = n
    · subst h
      simp only [↓reduceIte]
      have hz : ∀ i, i < M → (if i = M then v else kZero) = kZero := by
        intro i hi
        have hne : i ≠ M := by omega
        simp [hne]
      rw [kSum_congr hz, kSum_zero_fn, kZero_add]
    · simp only [h, ↓reduceIte, kAdd_zero]
      exact ih (by omega)

/-- Key self-similar recursion: v_n(f) = d_n(f) + t_{n-1} v_{n+1}(f) for all n >= 1. -/
theorem vOp_rec {n : Nat} (hn : 1 ≤ n) (f : TruncPoly K) :
    vOp n f = tpAdd (deriv n f) (mulVar (n - 1) (vOp (n + 1) f)) := by
  apply TruncPoly.ext; intro m
  simp only [vOp, tpAdd, deriv, mulVar]
  let M := max (m + 3) (n + 2)
  have hlhs : kSum (max (m + 3) (n + 1)) (fun i => vTerm n i f m) = kSum M (fun i => vTerm n i f m) :=
    (kSum_ext_zero (by omega) _ (fun i hi _ => vTerm_gt_zero hn (by omega) (by omega))).symm
  rw [hlhs]
  have hterm_n : vTerm n n f m = (if Nat.testBit m n then kZero else f.coeff (m ||| (1 <<< n))) := by
    unfold vTerm
    simp only [Nat.lt_irrefl, ↓reduceIte, rangeMask_self, Nat.and_zero, beq_self_eq_true,
               Nat.xor_zero]
  have hsplit : kSum M (fun i => vTerm n i f m) =
      kAdd (vTerm n n f m) (kSum M (fun i => if i = n then kZero else vTerm n i f m)) := by
    have hcomb : ∀ i, i < M → vTerm n i f m =
        kAdd (if i = n then vTerm n n f m else kZero)
             (if i = n then kZero else vTerm n i f m) := by
      intro i _
      by_cases hi : i = n
      · subst hi; simp [kAdd_zero]
      · simp [hi, kZero_add]
    rw [kSum_congr hcomb, kSum_add, kSum_single (by omega)]
  rw [hsplit, hterm_n]
  congr 1
  cases hbit : Nat.testBit m (n - 1)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hzero : ∀ i, i < M → (if i = n then kZero else vTerm n i f m) = kZero := by
      intro i _
      by_cases hi : i = n
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        unfold vTerm
        by_cases hlt : i < n
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          cases hbi : Nat.testBit m i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hnm : ((m &&& rangeMask (n - 1) (i - 1)) == rangeMask (n - 1) (i - 1)) = false := by
              rw [beq_eq_false_iff_ne]
              intro heq
              have hj := congrArg (fun x => Nat.testBit x (n - 1)) heq
              rw [Nat.testBit_and, testBit_rangeMask] at hj
              have hrg : n - 1 ≤ n - 1 ∧ n - 1 < i - 1 := by omega
              rw [hbit, decide_eq_true hrg] at hj
              cases hj
            simp [hnm]
          · rfl
    rw [kSum_congr hzero, kSum_zero_fn]
  · simp only [↓reduceIte]
    let m' := m ^^^ (1 <<< (n - 1))
    have hm'_lt : m' < m := by
      have hbf : Nat.testBit m' (n - 1) = false := by
        change Nat.testBit (m ^^^ (1 <<< (n - 1))) (n - 1) = false
        rw [testBit_xor_one_shiftLeft]; simp [hbit]
      have hdisj : m' &&& (1 <<< (n - 1)) = 0 := by
        apply eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
        by_cases hj : n - 1 = j
        · subst hj; simp [hbf]
        · simp [hj]
      have hor : m' ||| (1 <<< (n - 1)) = m := by
        apply eq_of_testBit_eq; intro j
        change Nat.testBit ((m ^^^ (1 <<< (n - 1))) ||| (1 <<< (n - 1))) j = Nat.testBit m j
        rw [testBit_or_one_shiftLeft, testBit_xor_one_shiftLeft]
        split
        · next hj => subst hj; simp [hbit]
        · rfl
      have hadd : m' + (1 <<< (n - 1)) = m := by
        rw [add_eq_or_of_and_eq_zero hdisj, hor]
      have hpos : 0 < 1 <<< (n - 1) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
      omega
    have hrhs : kSum (max (m' + 3) (n + 1 + 1)) (fun i => vTerm (n + 1) i f m') =
                kSum M (fun i => vTerm (n + 1) i f m') :=
      (kSum_ext_zero (by omega) _ (fun i hi _ => vTerm_gt_zero (by omega) (by omega) (by omega))).symm
    change kSum M (fun i => if i = n then kZero else vTerm n i f m) =
           kSum (max (m' + 3) (n + 1 + 1)) (fun i => vTerm (n + 1) i f m')
    rw [hrhs]
    apply kSum_congr; intro i _
    by_cases hle : i ≤ n
    · by_cases hi : i = n
      · subst hi
        simp only [↓reduceIte]
        unfold vTerm; simp
      · have hlt : i < n := by omega
        have hlt1 : i < n + 1 := by omega
        simp only [hi, ↓reduceIte]
        unfold vTerm; simp [hlt, hlt1]
    · have hne : i ≠ n := by omega
      have hnot1 : ¬(i < n) := by omega
      have hnot2 : ¬(i < n + 1) := by omega
      simp only [hne, ↓reduceIte]
      unfold vTerm
      simp only [hnot1, hnot2, ↓reduceIte]
      have hbi : Nat.testBit m' i = Nat.testBit m i := by
        change Nat.testBit (m ^^^ (1 <<< (n - 1))) i = Nat.testBit m i
        rw [testBit_xor_one_shiftLeft]
        have hne' : i ≠ n - 1 := by omega
        simp [hne']
      rw [hbi]
      cases Nat.testBit m i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub_iff : ((m &&& rangeMask (n - 1) (i - 1)) == rangeMask (n - 1) (i - 1)) =
                        ((m' &&& rangeMask (n + 1 - 1) (i - 1)) == rangeMask (n + 1 - 1) (i - 1)) := by
          apply Bool.eq_iff_iff.mpr
          simp only [beq_iff_eq]
          have hn1 : n + 1 - 1 = n := by omega
          rw [hn1]
          constructor
          · intro h
            apply eq_of_testBit_eq; intro j
            have hj := congrArg (fun x => Nat.testBit x j) h
            rw [Nat.testBit_and, testBit_rangeMask] at hj
            change Nat.testBit ((m ^^^ (1 <<< (n - 1))) &&& rangeMask n (i - 1)) j =
                   Nat.testBit (rangeMask n (i - 1)) j
            rw [Nat.testBit_and, testBit_rangeMask, testBit_xor_one_shiftLeft]
            by_cases hrg : n ≤ j ∧ j < i - 1
            · have hrg' : n - 1 ≤ j ∧ j < i - 1 := by omega
              have hjne : j ≠ n - 1 := by omega
              rw [decide_eq_true hrg] at ⊢
              rw [decide_eq_true hrg'] at hj
              simp [hjne] at hj ⊢; exact hj
            · rw [decide_eq_false hrg]; simp
          · intro h
            apply eq_of_testBit_eq; intro j
            have hj := congrArg (fun x => Nat.testBit x j) h
            change Nat.testBit ((m ^^^ (1 <<< (n - 1))) &&& rangeMask n (i - 1)) j =
                   Nat.testBit (rangeMask n (i - 1)) j at hj
            rw [Nat.testBit_and, testBit_rangeMask, testBit_xor_one_shiftLeft] at hj
            rw [Nat.testBit_and, testBit_rangeMask]
            by_cases hrg' : n - 1 ≤ j ∧ j < i - 1
            · rw [decide_eq_true hrg']
              by_cases hjeq : j = n - 1
              · subst hjeq; simp [hbit]
              · have hrg : n ≤ j ∧ j < i - 1 := by omega
                rw [decide_eq_true hrg] at hj
                simp [hjeq] at hj ⊢; exact hj
            · rw [decide_eq_false hrg']; simp
        rw [hsub_iff]
        split
        · congr 1
          apply eq_of_testBit_eq; intro j
          have hn1 : n + 1 - 1 = n := by omega
          rw [hn1]
          change Nat.testBit ((m ^^^ rangeMask (n - 1) (i - 1)) ||| (1 <<< i)) j =
                 Nat.testBit (((m ^^^ (1 <<< (n - 1))) ^^^ rangeMask n (i - 1)) ||| (1 <<< i)) j
          rw [testBit_or_one_shiftLeft, testBit_or_one_shiftLeft,
              Nat.testBit_xor, Nat.testBit_xor, testBit_xor_one_shiftLeft,
              testBit_rangeMask, testBit_rangeMask]
          by_cases hji : j = i
          · simp [hji]
          · simp only [hji, ↓reduceIte]
            by_cases hj0 : j = n - 1
            · subst hj0
              have h1 : n - 1 ≤ n - 1 ∧ n - 1 < i - 1 := by omega
              have h2 : ¬(n ≤ n - 1 ∧ n - 1 < i - 1) := by omega
              rw [decide_eq_true h1, decide_eq_false h2]; simp
            · simp only [hj0, ↓reduceIte]
              by_cases hc : n ≤ j ∧ j < i - 1
              · have hc' : n - 1 ≤ j ∧ j < i - 1 := by omega
                rw [decide_eq_true hc, decide_eq_true hc']
              · have hc' : ¬(n - 1 ≤ j ∧ j < i - 1) := by omega
                rw [decide_eq_false hc, decide_eq_false hc']
        · rfl
      · rfl

theorem vOp_mulVar_below {n j : Nat} (hn : 1 ≤ n) (hj : j + 1 < n) (f : TruncPoly K) :
    vOp n (mulVar j f) = mulVar j (vOp n f) := by
  apply TruncPoly.ext; intro m
  simp only [vOp, mulVar]
  cases hbm : Nat.testBit m j
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hzero : ∀ i, i < max (m + 3) (n + 1) → vTerm n i (mulVar j f) m = kZero := by
      intro i _
      unfold vTerm
      by_cases hlt : i < n
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        split
        · rfl
        · split
          · simp only [mulVar]
            have hbit : Nat.testBit ((m ^^^ rangeMask (n - 1) (i - 1)) ||| (1 <<< i)) j = false := by
              rw [testBit_or_one_shiftLeft, Nat.testBit_xor, testBit_rangeMask]
              have h1 : j ≠ i := by omega
              have h2 : ¬(n - 1 ≤ j ∧ j < i - 1) := by omega
              rw [decide_eq_false h2]; simp [h1, hbm]
            simp [hbit]
          · rfl
    change kSum (max (m + 3) (n + 1)) (fun i => vTerm n i (mulVar j f) m) = kZero
    rw [kSum_congr hzero, kSum_zero_fn]
  · simp only [↓reduceIte]
    let m' := m ^^^ (1 <<< j)
    have hm'_lt : m' < m := by
      have hbf : Nat.testBit m' j = false := by
        change Nat.testBit (m ^^^ (1 <<< j)) j = false
        rw [testBit_xor_one_shiftLeft]; simp [hbm]
      have hdisj : m' &&& (1 <<< j) = 0 := by
        apply eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, testBit_one_shiftLeft, Nat.zero_testBit]
        by_cases hk : j = k
        · subst hk; simp [hbf]
        · simp [hk]
      have hor : m' ||| (1 <<< j) = m := by
        apply eq_of_testBit_eq; intro k
        change Nat.testBit ((m ^^^ (1 <<< j)) ||| (1 <<< j)) k = Nat.testBit m k
        rw [testBit_or_one_shiftLeft, testBit_xor_one_shiftLeft]
        split
        · next hk => subst hk; simp [hbm]
        · rfl
      have hadd : m' + (1 <<< j) = m := by rw [add_eq_or_of_and_eq_zero hdisj, hor]
      have hpos : 0 < 1 <<< j := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
      omega
    have hrhs : kSum (max (m' + 3) (n + 1)) (fun i => vTerm n i f m') =
                kSum (max (m + 3) (n + 1)) (fun i => vTerm n i f m') :=
      (kSum_ext_zero (by omega) _ (fun i hi _ => vTerm_gt_zero hn (by omega) (by omega))).symm
    change kSum (max (m + 3) (n + 1)) (fun i => vTerm n i (mulVar j f) m) =
           kSum (max (m' + 3) (n + 1)) (fun i => vTerm n i f m')
    rw [hrhs]
    apply kSum_congr; intro i _
    unfold vTerm
    by_cases hlt : i < n
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hbi : Nat.testBit m' i = Nat.testBit m i := by
        change Nat.testBit (m ^^^ (1 <<< j)) i = Nat.testBit m i
        rw [testBit_xor_one_shiftLeft]
        have hne : i ≠ j := by omega
        simp [hne]
      rw [hbi]
      cases Nat.testBit m i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hsub : ((m &&& rangeMask (n - 1) (i - 1)) == rangeMask (n - 1) (i - 1)) =
                    ((m' &&& rangeMask (n - 1) (i - 1)) == rangeMask (n - 1) (i - 1)) := by
          apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
          have hbit_rm : Nat.testBit (rangeMask (n - 1) (i - 1)) j = false := by
            rw [testBit_rangeMask]
            have hnr : ¬(n - 1 ≤ j ∧ j < i - 1) := by omega
            rw [decide_eq_false hnr]
          have hsame : m &&& rangeMask (n - 1) (i - 1) = m' &&& rangeMask (n - 1) (i - 1) := by
            apply eq_of_testBit_eq; intro k
            change Nat.testBit (m &&& rangeMask (n - 1) (i - 1)) k =
                   Nat.testBit ((m ^^^ (1 <<< j)) &&& rangeMask (n - 1) (i - 1)) k
            rw [Nat.testBit_and, Nat.testBit_and, testBit_xor_one_shiftLeft]
            by_cases hk : k = j
            · subst k; simp [hbit_rm]
            · simp [hk]
          rw [hsame]
        rw [hsub]
        split
        · simp only [mulVar]
          have hbt : Nat.testBit ((m ^^^ rangeMask (n - 1) (i - 1)) ||| (1 <<< i)) j = true := by
            rw [testBit_or_one_shiftLeft, Nat.testBit_xor, testBit_rangeMask]
            have h1 : j ≠ i := by omega
            have h2 : ¬(n - 1 ≤ j ∧ j < i - 1) := by omega
            rw [decide_eq_false h2]; simp [h1, hbm]
          simp only [hbt, ↓reduceIte]
          congr 1
          apply eq_of_testBit_eq; intro k
          change Nat.testBit (((m ^^^ rangeMask (n - 1) (i - 1)) ||| (1 <<< i)) ^^^ (1 <<< j)) k =
                 Nat.testBit (((m ^^^ (1 <<< j)) ^^^ rangeMask (n - 1) (i - 1)) ||| (1 <<< i)) k
          rw [testBit_xor_one_shiftLeft, testBit_or_one_shiftLeft, testBit_or_one_shiftLeft,
              Nat.testBit_xor, Nat.testBit_xor, testBit_xor_one_shiftLeft]
          by_cases hkj : k = j
          · subst k
            have h1 : j ≠ i := by omega
            have h2 : Nat.testBit (rangeMask (n - 1) (i - 1)) j = false := by
              rw [testBit_rangeMask]
              have hnr : ¬(n - 1 ≤ j ∧ j < i - 1) := by omega
              rw [decide_eq_false hnr]
            simp [h1, h2]
          · simp [hkj]
        · rfl
      · rfl

theorem vOp_mulVar_prev {n : Nat} (hn : 1 ≤ n) (f : TruncPoly K) :
    vOp n (mulVar (n - 1) f) = mulVar (n - 1) (deriv n f) := by
  rw [vOp_rec hn]
  have hne : n ≠ n - 1 := by omega
  rw [deriv_mulVar_ne hne]
  rw [vOp_mulVar_below (by omega) (by omega), mulVar_self, tpAdd_zero]

theorem vOp_deriv_comm {n : Nat} (hn : 1 ≤ n) (f : TruncPoly K) :
    vOp (n + 1) (deriv n f) = tpAdd (deriv n (vOp (n + 1) f)) (vOp (n + 2) f) := by
  have hcomm_v : ∀ g : TruncPoly K, deriv n (vOp (n + 2) g) = vOp (n + 2) (deriv n g) := by
    intro g
    apply TruncPoly.ext; intro m
    simp only [deriv, vOp]
    cases hbm : Nat.testBit m n
    · simp only [Bool.false_eq_true, ↓reduceIte]
      let m' := m ||| (1 <<< n)
      have hm'_ge : m ≤ m' := le_or_one_shiftLeft m n
      have hlhs : kSum (max (m + 3) (n + 2 + 1)) (fun i => vTerm (n + 2) i (deriv n g) m) =
                  kSum (max (m' + 3) (n + 2 + 1)) (fun i => vTerm (n + 2) i (deriv n g) m) :=
        (kSum_ext_zero (by omega) _ (fun i hi _ => vTerm_gt_zero (by omega) (by omega) (by omega))).symm
      change kSum (max (m' + 3) (n + 2 + 1)) (fun i => vTerm (n + 2) i g m') =
             kSum (max (m + 3) (n + 2 + 1)) (fun i => vTerm (n + 2) i (deriv n g) m)
      rw [hlhs]
      apply kSum_congr; intro i _
      unfold vTerm
      by_cases hlt : i < n + 2
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        have hbi : Nat.testBit m' i = Nat.testBit m i := by
          change Nat.testBit (m ||| (1 <<< n)) i = Nat.testBit m i
          rw [testBit_or_one_shiftLeft]
          have hne : i ≠ n := by omega
          simp [hne]
        rw [hbi]
        cases Nat.testBit m i
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have hn2 : n + 2 - 1 = n + 1 := by omega
          rw [hn2]
          have hbit_rm : Nat.testBit (rangeMask (n + 1) (i - 1)) n = false := by
            rw [testBit_rangeMask]
            have hnr : ¬(n + 1 ≤ n ∧ n < i - 1) := by omega
            rw [decide_eq_false hnr]
          have hsame : m' &&& rangeMask (n + 1) (i - 1) = m &&& rangeMask (n + 1) (i - 1) := by
            apply eq_of_testBit_eq; intro k
            change Nat.testBit ((m ||| (1 <<< n)) &&& rangeMask (n + 1) (i - 1)) k =
                   Nat.testBit (m &&& rangeMask (n + 1) (i - 1)) k
            rw [Nat.testBit_and, Nat.testBit_and, testBit_or_one_shiftLeft]
            by_cases hk : k = n
            · subst k; simp [hbit_rm]
            · simp [hk]
          rw [hsame]
          split
          · simp only [deriv]
            have hbf : Nat.testBit ((m ^^^ rangeMask (n + 1) (i - 1)) ||| (1 <<< i)) n = false := by
              rw [testBit_or_one_shiftLeft, Nat.testBit_xor, hbit_rm]
              have hni : n ≠ i := by omega
              simp [hni, hbm]
            simp only [hbf, Bool.false_eq_true, ↓reduceIte]
            congr 1
            apply eq_of_testBit_eq; intro k
            change Nat.testBit (((m ||| (1 <<< n)) ^^^ rangeMask (n + 1) (i - 1)) ||| (1 <<< i)) k =
                   Nat.testBit (((m ^^^ rangeMask (n + 1) (i - 1)) ||| (1 <<< i)) ||| (1 <<< n)) k
            rw [testBit_or_one_shiftLeft, testBit_or_one_shiftLeft, testBit_or_one_shiftLeft,
                Nat.testBit_xor, Nat.testBit_xor, testBit_or_one_shiftLeft]
            by_cases hkn : k = n
            · subst k
              have h1 : n ≠ i := by omega
              simp [h1, hbit_rm]
            · simp [hkn]
          · rfl
        · rfl
    · simp only [↓reduceIte]
      have hzero : ∀ i, i < max (m + 3) (n + 2 + 1) → vTerm (n + 2) i (deriv n g) m = kZero := by
        intro i _
        unfold vTerm
        by_cases hlt : i < n + 2
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          split
          · rfl
          · split
            · simp only [deriv]
              have hbt : Nat.testBit ((m ^^^ rangeMask (n + 2 - 1) (i - 1)) ||| (1 <<< i)) n = true := by
                rw [testBit_or_one_shiftLeft, Nat.testBit_xor, testBit_rangeMask]
                have h1 : n ≠ i := by omega
                have h2 : ¬(n + 2 - 1 ≤ n ∧ n < i - 1) := by omega
                rw [decide_eq_false h2]; simp [h1, hbm]
              simp only [hbt, ↓reduceIte]
            · rfl
      change kZero = kSum (max (m + 3) (n + 2 + 1)) (fun i => vTerm (n + 2) i (deriv n g) m)
      rw [kSum_congr hzero, kSum_zero_fn]
  rw [vOp_rec (by omega) (deriv n f), vOp_rec (by omega) f, deriv_add, deriv_comm (n + 1) n]
  have hn1 : n + 1 - 1 = n := by omega
  have hn2 : n + 1 + 1 = n + 2 := by omega
  rw [hn1, hn2, ← hcomm_v f]
  have hc := deriv_mulVar_comm n (vOp (n + 2) f)
  have hrew : mulVar n (deriv n (vOp (n + 2) f)) =
      tpAdd (deriv n (mulVar n (vOp (n + 2) f))) (vOp (n + 2) f) := by
    have h1 := congrArg (tpAdd (deriv n (mulVar n (vOp (n + 2) f)))) hc
    rw [← tpAdd_assoc, tpAdd_self, tpZero_add] at h1
    exact h1
  rw [hrew, tpAdd_assoc]

theorem vOp_sq {n : Nat} (hn : 1 ≤ n) (f : TruncPoly K) :
    vOp n (vOp n f) = mulVar (n - 1) (vOp (n + 2) f) := by
  rw [vOp_rec hn f, vOp_add, vOp_mulVar_prev hn]
  rw [vOp_rec hn (deriv n f), deriv_self, tpZero_add]
  rw [vOp_deriv_comm hn f, mulVar_add, tpAdd_comm (mulVar (n - 1) (deriv n (vOp (n + 1) f))),
      tpAdd_assoc, tpAdd_self, tpAdd_zero]

theorem noVar_deriv {i j : Nat} {f : TruncPoly K} (h : NoVar j f) : NoVar j (deriv i f) := by
  intro m hm
  simp only [deriv]
  split
  · rfl
  · apply h
    rw [testBit_or_one_shiftLeft]
    split
    · rfl
    · exact hm

theorem noVar_mulVar {i j : Nat} (hij : j ≠ i) {f : TruncPoly K} (h : NoVar j f) :
    NoVar j (mulVar i f) := by
  intro m hm
  simp only [mulVar]
  split
  · apply h
    rw [testBit_xor_one_shiftLeft]
    simp [hij, hm]
  · rfl

theorem noVar_vOp {n j : Nat} (hn : 1 ≤ n) (hj : j + 1 < n) {f : TruncPoly K} (h : NoVar j f) :
    NoVar j (vOp n f) := by
  intro m hm
  simp only [vOp]
  have hzero : ∀ i, i < max (m + 3) (n + 1) → vTerm n i f m = kZero := by
    intro i _
    unfold vTerm
    by_cases hlt : i < n
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      split
      · rfl
      · split
        · apply h
          rw [testBit_or_one_shiftLeft, Nat.testBit_xor, testBit_rangeMask]
          have h1 : j ≠ i := by omega
          have h2 : ¬(n - 1 ≤ j ∧ j < i - 1) := by omega
          rw [decide_eq_false h2]; simp [h1, hm]
        · rfl
  rw [kSum_congr hzero, kSum_zero_fn]

theorem noVarsBelow_add {r : Nat} {f g : TruncPoly K}
    (hf : NoVarsBelow r f) (hg : NoVarsBelow r g) : NoVarsBelow r (tpAdd f g) := by
  intro j hj m hm
  simp only [tpAdd]
  rw [hf j hj m hm, hg j hj m hm, kZero_add]

theorem noVarsBelow_deriv {r i : Nat} {f : TruncPoly K} (hf : NoVarsBelow r f) :
    NoVarsBelow r (deriv i f) :=
  fun j hj => noVar_deriv (hf j hj)

theorem noVarsBelow_vOp {r n : Nat} (hn : 1 ≤ n) (hr : r < n) {f : TruncPoly K}
    (hf : NoVarsBelow r f) : NoVarsBelow r (vOp n f) :=
  fun j hj => noVar_vOp hn (by omega) (hf j hj)

theorem noVarsBelow_mono {r₁ r₂ : Nat} (h : r₁ ≤ r₂) {f : TruncPoly K}
    (hf : NoVarsBelow r₂ f) : NoVarsBelow r₁ f :=
  fun j hj => hf j (Nat.lt_of_lt_of_le hj h)

theorem noVarsBelow_tpVar {r i : Nat} (h : r ≤ i) : NoVarsBelow r (tpVar i : TruncPoly K) := by
  intro j hj m hm
  simp only [tpVar, tpMon]
  split
  · next heq =>
    subst heq
    rw [testBit_one_shiftLeft] at hm
    have : i ≠ j := by omega
    simp [this] at hm
  · rfl

theorem vOp_tpVar_eq {n : Nat} (hn : 1 ≤ n) : vOp n (tpVar n : TruncPoly K) = tpMon 0 := by
  rw [vOp_rec hn]
  have hd : deriv n (tpVar n : TruncPoly K) = tpMon 0 := by
    apply TruncPoly.ext; intro m
    simp only [deriv, tpVar, tpMon]
    cases hbm : Nat.testBit m n
    · simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hne : m ||| (1 <<< n) ≠ 1 <<< n := by
          intro heq
          apply hm0
          apply eq_of_testBit_eq; intro k
          have hk := congrArg (fun x => Nat.testBit x k) heq
          rw [testBit_or_one_shiftLeft, testBit_one_shiftLeft] at hk
          rw [Nat.zero_testBit]
          by_cases hkn : k = n
          · subst hkn; exact hbm
          · have hnk : n ≠ k := fun h => hkn h.symm
            simp [hkn, hnk] at hk; exact hk
        simp [hm0, hne]
    · simp only [↓reduceIte]
      have hm0 : m ≠ 0 := by intro h; subst h; simp at hbm
      simp [hm0]
  have hv : vOp (n + 1) (tpVar n : TruncPoly K) = tpZero := by
    apply TruncPoly.ext; intro m
    simp only [vOp, tpZero]
    have hzero : ∀ i, i < max (m + 3) (n + 1 + 1) → vTerm (n + 1) i (tpVar n : TruncPoly K) m = kZero := by
      intro i _
      unfold vTerm
      by_cases hlt : i < n + 1
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        split
        · rfl
        · split
          · simp only [tpVar, tpMon]
            have hne : (m ^^^ rangeMask (n + 1 - 1) (i - 1)) ||| (1 <<< i) ≠ 1 <<< n := by
              intro heq
              have hi := congrArg (fun x => Nat.testBit x i) heq
              rw [testBit_or_one_shiftLeft, testBit_one_shiftLeft] at hi
              have hni : n ≠ i := by omega
              simp [hni] at hi
            simp only [hne, ↓reduceIte]
          · rfl
    rw [kSum_congr hzero, kSum_zero_fn]
  rw [hd, hv, mulVar_zero, tpAdd_zero]

theorem mulVar_tpMon_zero (i : Nat) : mulVar i (tpMon 0 : TruncPoly K) = tpVar i := by
  apply TruncPoly.ext; intro m
  simp only [mulVar, tpVar, tpMon]
  cases hbm : Nat.testBit m i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : m ≠ 1 <<< i := by
      intro h; subst h; rw [testBit_one_shiftLeft] at hbm; simp at hbm
    simp [hne]
  · simp only [↓reduceIte]
    have hiff : (m ^^^ (1 <<< i) = 0) ↔ (m = 1 <<< i) := by
      constructor
      · intro h
        apply eq_of_testBit_eq; intro k
        have hk := congrArg (fun x => Nat.testBit x k) h
        rw [Nat.testBit_xor, Nat.zero_testBit] at hk
        cases a : Nat.testBit m k <;> cases b : Nat.testBit (1 <<< i) k <;> simp_all
      · intro h; subst h; exact Nat.xor_self _
    by_cases h : m = 1 <<< i
    · simp [h]
    · have h2 : m ^^^ (1 <<< i) ≠ 0 := fun hc => h (hiff.mp hc)
      simp [h, h2]

end TruncPolyOps

/-! ## Section 4: End_K(T), Assoc<v_1, v_2>, Projection coeff0, and XOp -/

section EndAlgebra
variable {K : Type} [CharTwoRing K]

/-- K-linear endomorphisms of T = K[t_0, t_1, ... | t_i^2 = 0]. -/
structure LinEnd (K : Type) [CharTwoRing K] where
  toFun : TruncPoly K → TruncPoly K
  map_add : ∀ f g, toFun (tpAdd f g) = tpAdd (toFun f) (toFun g)
  map_smul : ∀ c f, toFun (tpSmul c f) = tpSmul c (toFun f)

theorem LinEnd.ext {a b : LinEnd K} (h : ∀ f, a.toFun f = b.toFun f) : a = b := by
  cases a; cases b; simp only [LinEnd.mk.injEq]; funext f; exact h f

def leZero (K : Type) [CharTwoRing K] : LinEnd K where
  toFun := fun _ => tpZero
  map_add := fun _ _ => (tpZero_add tpZero).symm
  map_smul := fun c _ => (tpSmul_zero c).symm

def leId (K : Type) [CharTwoRing K] : LinEnd K where
  toFun := fun f => f
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def leAdd (a b : LinEnd K) : LinEnd K where
  toFun := fun f => tpAdd (a.toFun f) (b.toFun f)
  map_add := fun f g => by
    rw [a.map_add, b.map_add, tpAdd_assoc, tpAdd_assoc, tpAdd_left_comm (a.toFun g)]
  map_smul := fun c f => by
    rw [a.map_smul, b.map_smul, tpSmul_add]

def leSmul (c : K) (a : LinEnd K) : LinEnd K where
  toFun := fun f => tpSmul c (a.toFun f)
  map_add := fun f g => by rw [a.map_add, tpSmul_add]
  map_smul := fun d f => by
    rw [a.map_smul]
    apply TruncPoly.ext; intro m; simp only [tpSmul]
    rw [← kMul_assoc, kMul_comm c d, kMul_assoc]

def leMul (a b : LinEnd K) : LinEnd K where
  toFun := fun f => a.toFun (b.toFun f)
  map_add := fun f g => by rw [b.map_add, a.map_add]
  map_smul := fun c f => by rw [b.map_smul, a.map_smul]

/-- Powers a^n in End_K(T). -/
def powEnd (a : LinEnd K) : Nat → LinEnd K
  | 0 => leId K
  | n + 1 => leMul a (powEnd a n)

theorem powEnd_add (a : LinEnd K) (m n : Nat) :
    powEnd a (m + n) = leMul (powEnd a m) (powEnd a n) := by
  induction m with
  | zero =>
    rw [Nat.zero_add]; apply LinEnd.ext; intro f; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    apply LinEnd.ext; intro f
    change a.toFun ((powEnd a (m + n)).toFun f) = a.toFun ((powEnd a m).toFun ((powEnd a n).toFun f))
    rw [ih]; rfl

/-- The generator v_n as an element of End_K(T). -/
def vEnd (K : Type) [CharTwoRing K] (n : Nat) : LinEnd K where
  toFun := vOp n
  map_add := vOp_add n
  map_smul := vOp_smul n

/-- Membership in the associative K-subalgebra A = Assoc<v_1, v_2> subset End_K(T). -/
inductive InAssocSubalg (K : Type) [CharTwoRing K] : LinEnd K → Prop where
  | gen1 : InAssocSubalg K (vEnd K 1)
  | gen2 : InAssocSubalg K (vEnd K 2)
  | add {a b} : InAssocSubalg K a → InAssocSubalg K b → InAssocSubalg K (leAdd a b)
  | smul (c : K) {a} : InAssocSubalg K a → InAssocSubalg K (leSmul c a)
  | mul {a b} : InAssocSubalg K a → InAssocSubalg K b → InAssocSubalg K (leMul a b)

/-- Our explicit non-nilpotent witness x = (v_1 v_2)^2 + v_2^2 in A = Assoc<v_1, v_2>. -/
def xElem (K : Type) [CharTwoRing K] : LinEnd K :=
  leAdd
    (leMul (leMul (vEnd K 1) (vEnd K 2)) (leMul (vEnd K 1) (vEnd K 2)))
    (leMul (vEnd K 2) (vEnd K 2))

theorem xElem_in_subalg (K : Type) [CharTwoRing K] : InAssocSubalg K (xElem K) :=
  InAssocSubalg.add
    (InAssocSubalg.mul
      (InAssocSubalg.mul InAssocSubalg.gen1 InAssocSubalg.gen2)
      (InAssocSubalg.mul InAssocSubalg.gen1 InAssocSubalg.gen2))
    (InAssocSubalg.mul InAssocSubalg.gen2 InAssocSubalg.gen2)

/-- Projection coeff0 : T -> T^{(1)} setting t_0 = 0. -/
def coeff0 (f : TruncPoly K) : TruncPoly K where
  coeff := fun m => if Nat.testBit m 0 then kZero else f.coeff m
  finSupp := by
    rcases f.finSupp with ⟨B, hB⟩
    refine ⟨B, fun m hm => ?_⟩
    split
    · rfl
    · exact hB m hm

theorem coeff0_add (f g : TruncPoly K) :
    coeff0 (tpAdd f g) = tpAdd (coeff0 f) (coeff0 g) := by
  apply TruncPoly.ext; intro m; simp only [coeff0, tpAdd]
  split <;> simp [kZero_add]

theorem coeff0_zero : coeff0 (tpZero : TruncPoly K) = tpZero := by
  apply TruncPoly.ext; intro m; simp [coeff0, tpZero]

theorem coeff0_mulVar0 (f : TruncPoly K) : coeff0 (mulVar 0 f) = tpZero := by
  apply TruncPoly.ext; intro m; simp only [coeff0, mulVar, tpZero]
  cases Nat.testBit m 0 <;> rfl

theorem coeff0_deriv {i : Nat} (hi : 1 ≤ i) (f : TruncPoly K) :
    coeff0 (deriv i f) = deriv i (coeff0 f) := by
  apply TruncPoly.ext; intro m; simp only [coeff0, deriv]
  have hb : Nat.testBit (m ||| (1 <<< i)) 0 = Nat.testBit m 0 := by
    rw [testBit_or_one_shiftLeft]
    have hne : (0 : Nat) ≠ i := by omega
    simp [hne]
  rw [hb]
  cases Nat.testBit m 0 <;> cases Nat.testBit m i <;> rfl

theorem coeff0_vOp2 (f : TruncPoly K) : coeff0 (vOp 2 f) = vOp 2 (coeff0 f) := by
  apply TruncPoly.ext; intro m; simp only [coeff0, vOp]
  cases hbm : Nat.testBit m 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply kSum_congr; intro i _
    unfold vTerm
    by_cases hlt : i < 2
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      split
      · rfl
      · split
        · have hb0 : Nat.testBit ((m ^^^ rangeMask (2 - 1) (i - 1)) ||| (1 <<< i)) 0 = false := by
            rw [testBit_or_one_shiftLeft, Nat.testBit_xor, testBit_rangeMask]
            have h1 : (0 : Nat) ≠ i := by omega
            have h2 : ¬(2 - 1 ≤ 0 ∧ 0 < i - 1) := by omega
            rw [decide_eq_false h2]; simp [h1, hbm]
          simp only [hb0, Bool.false_eq_true, ↓reduceIte]
        · rfl
  · simp only [↓reduceIte]
    have hzero : ∀ i, i < max (m + 3) (2 + 1) → vTerm 2 i (coeff0 f) m = kZero := by
      intro i _
      unfold vTerm
      by_cases hlt : i < 2
      · simp [hlt]
      · simp only [hlt, ↓reduceIte]
        split
        · rfl
        · split
          · simp only [coeff0]
            have hb0 : Nat.testBit ((m ^^^ rangeMask (2 - 1) (i - 1)) ||| (1 <<< i)) 0 = true := by
              rw [testBit_or_one_shiftLeft, Nat.testBit_xor, testBit_rangeMask]
              have h1 : (0 : Nat) ≠ i := by omega
              have h2 : ¬(2 - 1 ≤ 0 ∧ 0 < i - 1) := by omega
              rw [decide_eq_false h2]; simp [h1, hbm]
            simp only [hb0, ↓reduceIte]
          · rfl
    change kZero = kSum (max (m + 3) (2 + 1)) (fun i => vTerm 2 i (coeff0 f) m)
    rw [kSum_congr hzero, kSum_zero_fn]

theorem coeff0_vOp1 (f : TruncPoly K) : coeff0 (vOp 1 f) = deriv 1 (coeff0 f) := by
  rw [vOp_rec (by omega), coeff0_add, coeff0_mulVar0, tpAdd_zero, coeff0_deriv (by omega)]

theorem coeff0_tpVar {i : Nat} (hi : 1 ≤ i) : coeff0 (tpVar i : TruncPoly K) = tpVar i := by
  apply TruncPoly.ext; intro m; simp only [coeff0, tpVar, tpMon]
  cases hbm : Nat.testBit m 0
  · rfl
  · simp only [↓reduceIte]
    have hne : m ≠ 1 <<< i := by
      intro heq; subst heq
      rw [testBit_one_shiftLeft] at hbm
      have : i ≠ 0 := by omega
      simp [this] at hbm
    simp [hne]

/-- The projected operator X = (d_1 v_2)^2 + v_2^2 on T^{(1)}. -/
def XOp (f : TruncPoly K) : TruncPoly K :=
  tpAdd (deriv 1 (vOp 2 (deriv 1 (vOp 2 f)))) (vOp 2 (vOp 2 f))

theorem XOp_add (f g : TruncPoly K) : XOp (tpAdd f g) = tpAdd (XOp f) (XOp g) := by
  unfold XOp
  rw [vOp_add, deriv_add, vOp_add, deriv_add, vOp_add]
  rw [tpAdd_assoc, tpAdd_assoc, tpAdd_left_comm (deriv 1 (vOp 2 (deriv 1 (vOp 2 g))))]

theorem XOp_zero : XOp (tpZero : TruncPoly K) = tpZero := by
  unfold XOp
  rw [vOp_zero, deriv_zero, vOp_zero, deriv_zero, tpZero_add]

/-- Iterated power X^n. -/
def XOpPow : Nat → TruncPoly K → TruncPoly K
  | 0, f => f
  | n + 1, f => XOp (XOpPow n f)

theorem XOpPow_add (m n : Nat) (f : TruncPoly K) :
    XOpPow (m + n) f = XOpPow m (XOpPow n f) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.succ_add]; simp only [XOpPow, ih]

theorem XOpPow_add_poly (n : Nat) (f g : TruncPoly K) :
    XOpPow n (tpAdd f g) = tpAdd (XOpPow n f) (XOpPow n g) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [XOpPow, ih, XOp_add]

theorem XOpPow_zero_poly (n : Nat) : XOpPow n (tpZero : TruncPoly K) = tpZero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [XOpPow, ih, XOp_zero]

theorem coeff0_xElem (f : TruncPoly K) :
    coeff0 ((xElem K).toFun f) = XOp (coeff0 f) := by
  change coeff0 (tpAdd (vOp 1 (vOp 2 (vOp 1 (vOp 2 f)))) (vOp 2 (vOp 2 f))) = XOp (coeff0 f)
  rw [coeff0_add, coeff0_vOp1, coeff0_vOp2, coeff0_vOp1, coeff0_vOp2, coeff0_vOp2, coeff0_vOp2]
  rfl

theorem coeff0_xElem_pow (n : Nat) (f : TruncPoly K) :
    coeff0 ((powEnd (xElem K) n).toFun f) = XOpPow n (coeff0 f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change coeff0 ((xElem K).toFun ((powEnd (xElem K) n).toFun f)) = XOp (XOpPow n (coeff0 f))
    rw [coeff0_xElem, ih]

/-- Key formula 1 for XOp: for f in T^{(2)}, XOp f = t_2 v_5(f) + t_1 v_4(f). -/
theorem XOp_noVarsBelow2 {f : TruncPoly K} (hf : NoVarsBelow 2 f) :
    XOp f = tpAdd (mulVar 2 (vOp 5 f)) (mulVar 1 (vOp 4 f)) := by
  have hf1 : NoVar 1 f := hf 1 (by omega)
  have hd1v2 : ∀ g : TruncPoly K, NoVar 1 g → deriv 1 (vOp 2 g) = vOp 3 g := by
    intro g hg
    rw [vOp_rec (by omega), deriv_add, deriv_eq_zero_of_noVar (noVar_deriv hg), tpZero_add]
    exact deriv_mulVar_eq (noVar_vOp (by omega) (by omega) hg)
  unfold XOp
  rw [hd1v2 f hf1]
  rw [hd1v2 (vOp 3 f) (noVar_vOp (by omega) (by omega) hf1)]
  rw [vOp_sq (by omega), vOp_sq (by omega)]

/-- Key formula 2 for XOp: for f in T^{(2)}, XOp (t_1 f) = v_3 (d_2 f). -/
theorem XOp_mulVar1 {f : TruncPoly K} (hf : NoVarsBelow 2 f) :
    XOp (mulVar 1 f) = vOp 3 (deriv 2 f) := by
  have hf1 : NoVar 1 f := hf 1 (by omega)
  unfold XOp
  rw [vOp_mulVar_prev (by omega)]
  have h1 : deriv 1 (mulVar 1 (deriv 2 f)) = deriv 2 f :=
    deriv_mulVar_eq (noVar_deriv hf1)
  have h2 : vOp 2 (mulVar 1 (deriv 2 f)) = tpZero := by
    rw [vOp_mulVar_prev (by omega), deriv_self, mulVar_zero]
  rw [h1, h2, tpAdd_zero]
  rw [vOp_rec (by omega), deriv_add, deriv_eq_zero_of_noVar (noVar_deriv (noVar_deriv hf1)), tpZero_add]
  exact deriv_mulVar_eq (noVar_vOp (by omega) (by omega) (noVar_deriv hf1))

end EndAlgebra

/-! ## Section 5: Verified Symbolic Evaluator (SymExpr) -/

section SymbolicEval
variable {K : Type} [CharTwoRing K]

/-- Finite sum in TruncPoly K over 0..n-1. -/
def tpSum (n : Nat) (g : Nat → TruncPoly K) : TruncPoly K :=
  match n with
  | 0 => tpZero
  | n + 1 => tpAdd (tpSum n g) (g n)

theorem tpSum_zero_fn (n : Nat) : tpSum n (fun _ => (tpZero : TruncPoly K)) = tpZero := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tpSum, ih, tpZero_add]

theorem tpSum_congr {n : Nat} {g₁ g₂ : Nat → TruncPoly K} (h : ∀ i, i < n → g₁ i = g₂ i) :
    tpSum n g₁ = tpSum n g₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [tpSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem tpSum_add (n : Nat) (g₁ g₂ : Nat → TruncPoly K) :
    tpSum n (fun i => tpAdd (g₁ i) (g₂ i)) = tpAdd (tpSum n g₁) (tpSum n g₂) := by
  induction n with
  | zero => simp [tpSum, tpZero_add]
  | succ n ih =>
    simp only [tpSum]
    rw [ih, tpAdd_assoc, tpAdd_assoc, tpAdd_left_comm (tpSum n g₂)]

theorem tpSum_map (F : TruncPoly K → TruncPoly K)
    (hadd : ∀ a b, F (tpAdd a b) = tpAdd (F a) (F b))
    (hzero : F tpZero = tpZero) (n : Nat) (g : Nat → TruncPoly K) :
    F (tpSum n g) = tpSum n (fun i => F (g i)) := by
  induction n with
  | zero => exact hzero
  | succ n ih => simp only [tpSum, hadd, ih]

theorem tpSum_add_split (a b : Nat) (g : Nat → TruncPoly K) :
    tpSum (a + b) g = tpAdd (tpSum a g) (tpSum b (fun i => g (a + i))) := by
  induction b with
  | zero => simp [tpSum, tpAdd_zero]
  | succ b ih =>
    rw [Nat.add_succ]
    simp only [tpSum]
    rw [ih, tpAdd_assoc]

theorem tpSum_pow2_xor : ∀ (n b : Nat), b < n → ∀ (g : Nat → TruncPoly K),
    tpSum (2 ^ n) (fun m => g (m ^^^ (1 <<< b))) = tpSum (2 ^ n) g := by
  intro n
  induction n with
  | zero => intro b hb; omega
  | succ n ih =>
    intro b hb g
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [h2, tpSum_add_split, tpSum_add_split]
    by_cases hbn : b = n
    · subst hbn
      have h1 : ∀ i, i < 2 ^ b → i ^^^ (1 <<< b) = 2 ^ b + i := by
        intro i hi
        have hbi : Nat.testBit i b = false := Nat.testBit_lt_two_pow hi
        have hdisj : (2 ^ b) &&& i = 0 := by
          apply eq_of_testBit_eq; intro j
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hj : b = j
          · subst hj; simp [hbi]
          · simp [hj]
        rw [add_eq_or_of_and_eq_zero hdisj]
        apply eq_of_testBit_eq; intro j
        rw [Nat.testBit_xor, Nat.testBit_or, testBit_one_shiftLeft, Nat.testBit_two_pow]
        by_cases hj : b = j
        · subst hj; simp [hbi]
        · simp [hj]
      have h2' : ∀ i, i < 2 ^ b → (2 ^ b + i) ^^^ (1 <<< b) = i := by
        intro i hi
        rw [← h1 i hi, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
      have hs1 : tpSum (2 ^ b) (fun m => g (m ^^^ (1 <<< b))) = tpSum (2 ^ b) (fun i => g (2 ^ b + i)) :=
        tpSum_congr (fun i hi => by rw [h1 i hi])
      have hs2 : tpSum (2 ^ b) (fun i => g ((2 ^ b + i) ^^^ (1 <<< b))) = tpSum (2 ^ b) g :=
        tpSum_congr (fun i hi => by rw [h2' i hi])
      rw [hs1, hs2, tpAdd_comm]
    · have hblt : b < n := by omega
      have hshift : ∀ i, i < 2 ^ n → (2 ^ n + i) ^^^ (1 <<< b) = 2 ^ n + (i ^^^ (1 <<< b)) := by
        intro i hi
        have hbi : Nat.testBit i n = false := Nat.testBit_lt_two_pow hi
        have hdisj1 : (2 ^ n) &&& i = 0 := by
          apply eq_of_testBit_eq; intro j
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hj : n = j
          · subst hj; simp [hbi]
          · simp [hj]
        have hi_lt2 : i ^^^ (1 <<< b) < 2 ^ n := by
          have h1 : 1 <<< b < 2 ^ n := by
            rw [Nat.shiftLeft_eq, Nat.one_mul]
            exact Nat.pow_lt_pow_right (by omega) hblt
          exact Nat.xor_lt_two_pow hi h1
        have hbi2 : Nat.testBit (i ^^^ (1 <<< b)) n = false := Nat.testBit_lt_two_pow hi_lt2
        have hdisj2 : (2 ^ n) &&& (i ^^^ (1 <<< b)) = 0 := by
          apply eq_of_testBit_eq; intro j
          rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hj : n = j
          · subst hj; simp [hbi2]
          · simp [hj]
        rw [add_eq_or_of_and_eq_zero hdisj1, add_eq_or_of_and_eq_zero hdisj2]
        apply eq_of_testBit_eq; intro j
        rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_or, Nat.testBit_xor,
            Nat.testBit_two_pow, testBit_one_shiftLeft]
        by_cases hjn : n = j
        · subst hjn
          have hbn' : b ≠ n := by omega
          simp [hbn', hbi]
        · simp [hjn]
      have hs2 : tpSum (2 ^ n) (fun i => g ((2 ^ n + i) ^^^ (1 <<< b))) =
                 tpSum (2 ^ n) (fun i => g (2 ^ n + (i ^^^ (1 <<< b)))) :=
        tpSum_congr (fun i hi => by rw [hshift i hi])
      rw [ih b hblt g, hs2, ih b hblt (fun i => g (2 ^ n + i))]

theorem tpSum_128_xor {b : Nat} (hb : b < 7) (g : Nat → TruncPoly K) :
    tpSum 128 (fun m => g (m ^^^ (1 <<< b))) = tpSum 128 g :=
  tpSum_pow2_xor 7 b hb g

theorem tpIte_xor (p q : Bool) (x : TruncPoly K) :
    (if xor p q then x else tpZero) =
    tpAdd (if p then x else tpZero) (if q then x else tpZero) := by
  cases p <;> cases q <;> simp [tpZero_add, tpAdd_zero, tpAdd_self]

/-- Symbolic expression: 6 bitmasks (each < 2^128) for the 6 tail operators
    (id, d_r, v_{r+1}, d_r v_{r+1}, v_{r+2}, v_{r+1}^2). -/
structure SymExpr where
  c_id : Nat
  c_d  : Nat
  c_v  : Nat
  c_dv : Nat
  c_w  : Nat
  c_vv : Nat
deriving DecidableEq

def symZero : SymExpr := ⟨0, 0, 0, 0, 0, 0⟩

def symSingle (m : Nat) : SymExpr := ⟨1 <<< m, 0, 0, 0, 0, 0⟩

def symAdd (e₁ e₂ : SymExpr) : SymExpr :=
  ⟨e₁.c_id ^^^ e₂.c_id, e₁.c_d ^^^ e₂.c_d, e₁.c_v ^^^ e₂.c_v,
   e₁.c_dv ^^^ e₂.c_dv, e₁.c_w ^^^ e₂.c_w, e₁.c_vv ^^^ e₂.c_vv⟩

/-- Bitmask of all m in 0..127 whose bit b is 0. -/
def zeroBitMask : Nat → Nat
  | 0 => 0x55555555555555555555555555555555
  | 1 => 0x33333333333333333333333333333333
  | 2 => 0x0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F
  | 3 => 0x00FF00FF00FF00FF00FF00FF00FF00FF
  | 4 => 0x0000FFFF0000FFFF0000FFFF0000FFFF
  | 5 => 0x00000000FFFFFFFF00000000FFFFFFFF
  | _ => 0x0000000000000000FFFFFFFFFFFFFFFF

theorem testBit_zeroBitMask :
    ∀ b : Fin 7, ∀ m : Fin 128,
      Nat.testBit (zeroBitMask b.val) m.val = !Nat.testBit m.val b.val := by
  decide

theorem testBit_zeroBitMask' {b m : Nat} (hb : b < 7) (hm : m < 128) :
    Nat.testBit (zeroBitMask b) m = !Nat.testBit m b :=
  testBit_zeroBitMask ⟨b, hb⟩ ⟨m, hm⟩

def maskMulBit (b c : Nat) : Nat := (c &&& zeroBitMask b) <<< (1 <<< b)

def maskDBit (b c : Nat) : Nat := (c >>> (1 <<< b)) &&& zeroBitMask b

theorem testBit_maskMulBit {b m : Nat} (hb : b < 7) (hm : m < 128) (c : Nat) :
    Nat.testBit (maskMulBit b c) m =
    (Nat.testBit m b && Nat.testBit c (m ^^^ (1 <<< b))) := by
  unfold maskMulBit
  rw [Nat.testBit_shiftLeft]
  cases hmb : Nat.testBit m b
  · simp only [Bool.false_and]
    by_cases hge : 1 <<< b ≤ m
    · simp only [hge, decide_true, Bool.true_and, Nat.testBit_and]
      have hlt : m - (1 <<< b) < 128 := Nat.lt_of_le_of_lt (Nat.sub_le m _) hm
      rw [testBit_zeroBitMask' hb hlt]
      -- Since bit b of m is 0 and 2^b <= m, bit b of m - 2^b is 1!
      have hbit_sub : Nat.testBit (m - (1 <<< b)) b = true := by
        have h : ∀ b' : Fin 7, ∀ m' : Fin 128,
            Nat.testBit m'.val b'.val = false → 1 <<< b'.val ≤ m'.val →
            Nat.testBit (m'.val - (1 <<< b'.val)) b'.val = true := by decide
        exact h ⟨b, hb⟩ ⟨m, hm⟩ hmb hge
      rw [hbit_sub]; simp
    · simp [hge]
  · simp only [Bool.true_and]
    have hge : 1 <<< b ≤ m := by
      have h : ∀ b' : Fin 7, ∀ m' : Fin 128,
          Nat.testBit m'.val b'.val = true → 1 <<< b'.val ≤ m'.val := by decide
      exact h ⟨b, hb⟩ ⟨m, hm⟩ hmb
    have hsub : m - (1 <<< b) = m ^^^ (1 <<< b) := by
      have h : ∀ b' : Fin 7, ∀ m' : Fin 128,
          Nat.testBit m'.val b'.val = true → m'.val - (1 <<< b'.val) = m'.val ^^^ (1 <<< b'.val) := by
        decide
      exact h ⟨b, hb⟩ ⟨m, hm⟩ hmb
    simp only [hge, decide_true, Bool.true_and, Nat.testBit_and, hsub]
    have hlt : m ^^^ (1 <<< b) < 128 := by
      have h1 : 1 <<< b < 128 := by
        have : ∀ b' : Fin 7, 1 <<< b'.val < 128 := by decide
        exact this ⟨b, hb⟩
      exact Nat.xor_lt_two_pow (n := 7) hm h1
    rw [testBit_zeroBitMask' hb hlt, testBit_xor_one_shiftLeft]
    simp [hmb]

theorem testBit_maskDBit {b m : Nat} (hb : b < 7) (hm : m < 128) (c : Nat) :
    Nat.testBit (maskDBit b c) m =
    (!Nat.testBit m b && Nat.testBit c (m ^^^ (1 <<< b))) := by
  unfold maskDBit
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_zeroBitMask' hb hm]
  cases hmb : Nat.testBit m b
  · simp only [Bool.not_false, Bool.true_and, Bool.and_true]
    have hadd : (1 <<< b) + m = m ^^^ (1 <<< b) := by
      have h : ∀ b' : Fin 7, ∀ m' : Fin 128,
          Nat.testBit m'.val b'.val = false → (1 <<< b'.val) + m'.val = m'.val ^^^ (1 <<< b'.val) := by
        decide
      exact h ⟨b, hb⟩ ⟨m, hm⟩ hmb
    rw [hadd]
  · simp

def symMulBit (b : Nat) (e : SymExpr) : SymExpr :=
  ⟨maskMulBit b e.c_id, maskMulBit b e.c_d, maskMulBit b e.c_v,
   maskMulBit b e.c_dv, maskMulBit b e.c_w, maskMulBit b e.c_vv⟩

def symDBit (b : Nat) (e : SymExpr) : SymExpr :=
  ⟨maskDBit b e.c_id, maskDBit b e.c_d, maskDBit b e.c_v,
   maskDBit b e.c_dv, maskDBit b e.c_w, maskDBit b e.c_vv⟩

def symD (e : SymExpr) : SymExpr :=
  ⟨0, e.c_id, 0, e.c_v, 0, 0⟩

def symV (e : SymExpr) : SymExpr :=
  ⟨0, 0, e.c_id, e.c_d, e.c_d, e.c_v⟩

def symSplitBit0_0 (e : SymExpr) : SymExpr :=
  ⟨e.c_id &&& zeroBitMask 0, e.c_d &&& zeroBitMask 0, e.c_v &&& zeroBitMask 0,
   e.c_dv &&& zeroBitMask 0, e.c_w &&& zeroBitMask 0, e.c_vv &&& zeroBitMask 0⟩

def symSplitBit0_1 (e : SymExpr) : SymExpr :=
  symDBit 0 e

def blk0Mask : Nat := 0x00010001000100010001000100010001

theorem testBit_blk0Mask :
    ∀ m : Fin 128, Nat.testBit blk0Mask m.val = decide (m.val &&& 15 = 0) := by
  decide

def maskExtractBlk (blk c : Nat) : Nat := (c >>> blk) &&& blk0Mask

def symExtractBlk (blk : Nat) (e : SymExpr) : SymExpr :=
  ⟨maskExtractBlk blk e.c_id, maskExtractBlk blk e.c_d, maskExtractBlk blk e.c_v,
   maskExtractBlk blk e.c_dv, maskExtractBlk blk e.c_w, maskExtractBlk blk e.c_vv⟩

/-- Action of 7 commuting square-zero linear operators on TruncPoly K. -/
structure LocalOps (K : Type) [CharTwoRing K] where
  op : Nat → TruncPoly K → TruncPoly K
  op_add : ∀ b f g, op b (tpAdd f g) = tpAdd (op b f) (op b g)
  op_zero : ∀ b, op b tpZero = tpZero
  op_comm : ∀ b₁ b₂ f, op b₁ (op b₂ f) = op b₂ (op b₁ f)
  op_self : ∀ b, b < 7 → ∀ f, op b (op b f) = tpZero

/-- Apply the product of op b for all b < n with testBit mask b = true. -/
def applyMonAux (L : LocalOps K) (mask : Nat) : Nat → TruncPoly K → TruncPoly K
  | 0, g => g
  | n + 1, g =>
    let rest := applyMonAux L mask n g
    if Nat.testBit mask n then L.op n rest else rest

def applyMon (L : LocalOps K) (mask : Nat) (g : TruncPoly K) : TruncPoly K :=
  applyMonAux L mask 7 g

theorem applyMonAux_add (L : LocalOps K) (mask n : Nat) (g₁ g₂ : TruncPoly K) :
    applyMonAux L mask n (tpAdd g₁ g₂) = tpAdd (applyMonAux L mask n g₁) (applyMonAux L mask n g₂) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [applyMonAux]
    cases Nat.testBit mask n
    · exact ih
    · simp only [↓reduceIte, ih, L.op_add]

theorem applyMon_add (L : LocalOps K) (mask : Nat) (g₁ g₂ : TruncPoly K) :
    applyMon L mask (tpAdd g₁ g₂) = tpAdd (applyMon L mask g₁) (applyMon L mask g₂) :=
  applyMonAux_add L mask 7 g₁ g₂

theorem applyMonAux_zero (L : LocalOps K) (mask n : Nat) :
    applyMonAux L mask n (tpZero : TruncPoly K) = tpZero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [applyMonAux]
    cases Nat.testBit mask n
    · exact ih
    · simp only [↓reduceIte, ih, L.op_zero]

theorem applyMon_zero (L : LocalOps K) (mask : Nat) :
    applyMon L mask (tpZero : TruncPoly K) = tpZero :=
  applyMonAux_zero L mask 7

theorem applyMonAux_comm_op (L : LocalOps K) (F : TruncPoly K → TruncPoly K)
    (n : Nat) (hcomm : ∀ b, b < n → ∀ g, F (L.op b g) = L.op b (F g))
    (mask : Nat) (g : TruncPoly K) :
    F (applyMonAux L mask n g) = applyMonAux L mask n (F g) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [applyMonAux]
    have ih' := ih (fun b hb => hcomm b (Nat.lt_succ_of_lt hb))
    cases Nat.testBit mask n
    · exact ih'
    · simp only [↓reduceIte, hcomm n (Nat.lt_succ_self n), ih']

theorem applyMon_comm_op (L : LocalOps K) (F : TruncPoly K → TruncPoly K)
    (hcomm : ∀ b, b < 7 → ∀ g, F (L.op b g) = L.op b (F g))
    (mask : Nat) (g : TruncPoly K) :
    F (applyMon L mask g) = applyMon L mask (F g) :=
  applyMonAux_comm_op L F 7 hcomm mask g

theorem applyMonAux_congr_mask (L : LocalOps K) {m₁ m₂ : Nat} (n : Nat)
    (h : ∀ b, b < n → Nat.testBit m₁ b = Nat.testBit m₂ b) (g : TruncPoly K) :
    applyMonAux L m₁ n g = applyMonAux L m₂ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [applyMonAux]
    rw [h n (Nat.lt_succ_self n), ih (fun b hb => h b (Nat.lt_succ_of_lt hb))]

theorem op_applyMonAux (L : LocalOps K) {b n : Nat} (hb : b < n) (hb7 : b < 7)
    (mask : Nat) (g : TruncPoly K) :
    L.op b (applyMonAux L mask n g) =
    if Nat.testBit mask b then tpZero else applyMonAux L (mask ^^^ (1 <<< b)) n g := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [applyMonAux]
    by_cases hbn : b = n
    · subst hbn
      have hcongr : applyMonAux L (mask ^^^ (1 <<< b)) b g = applyMonAux L mask b g := by
        apply applyMonAux_congr_mask; intro j hj
        rw [testBit_xor_one_shiftLeft]
        have hne : j ≠ b := by omega
        simp [hne]
      rw [testBit_xor_one_shiftLeft]
      simp only [↓reduceIte, hcongr]
      cases Nat.testBit mask b
      · simp
      · simp only [↓reduceIte, L.op_self b hb7]
    · have hblt : b < n := by omega
      have hne : n ≠ b := by omega
      rw [testBit_xor_one_shiftLeft]
      simp only [hne, ↓reduceIte]
      cases hmn : Nat.testBit mask n
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hblt
      · simp only [↓reduceIte]
        rw [L.op_comm b n, ih hblt]
        cases Nat.testBit mask b
        · rfl
        · simp only [↓reduceIte, L.op_zero]

theorem op_applyMon (L : LocalOps K) {b : Nat} (hb : b < 7) (mask : Nat) (g : TruncPoly K) :
    L.op b (applyMon L mask g) =
    if Nat.testBit mask b then tpZero else applyMon L (mask ^^^ (1 <<< b)) g :=
  op_applyMonAux L hb hb mask g

/-- Evaluate a single bitmask c multiplying tail g. -/
def evalMask (L : LocalOps K) (c : Nat) (g : TruncPoly K) : TruncPoly K :=
  tpSum 128 (fun m => if Nat.testBit c m then applyMon L m g else tpZero)

theorem evalMask_eq_of_testBit (L : LocalOps K) {c₁ c₂ : Nat}
    (h : ∀ m, m < 128 → Nat.testBit c₁ m = Nat.testBit c₂ m) (g : TruncPoly K) :
    evalMask L c₁ g = evalMask L c₂ g := by
  unfold evalMask
  apply tpSum_congr; intro m hm; rw [h m hm]

theorem evalMask_zero (L : LocalOps K) (g : TruncPoly K) : evalMask L 0 g = tpZero := by
  unfold evalMask
  have h : ∀ m, m < 128 → (if Nat.testBit 0 m then applyMon L m g else tpZero) = tpZero := by
    intro m _; simp
  rw [tpSum_congr h, tpSum_zero_fn]

theorem evalMask_add_c (L : LocalOps K) (c₁ c₂ : Nat) (g : TruncPoly K) :
    evalMask L (c₁ ^^^ c₂) g = tpAdd (evalMask L c₁ g) (evalMask L c₂ g) := by
  unfold evalMask
  rw [← tpSum_add]
  apply tpSum_congr; intro m _
  rw [Nat.testBit_xor, tpIte_xor]

theorem evalMask_add_g (L : LocalOps K) (c : Nat) (g₁ g₂ : TruncPoly K) :
    evalMask L c (tpAdd g₁ g₂) = tpAdd (evalMask L c g₁) (evalMask L c g₂) := by
  unfold evalMask
  rw [← tpSum_add]
  apply tpSum_congr; intro m _
  cases Nat.testBit c m
  · simp [tpZero_add]
  · simp [applyMon_add]

theorem evalMask_zero_g (L : LocalOps K) (c : Nat) : evalMask L c tpZero = tpZero := by
  unfold evalMask
  have h : ∀ m, m < 128 → (if Nat.testBit c m then applyMon L m (tpZero : TruncPoly K) else tpZero) = tpZero := by
    intro m _; cases Nat.testBit c m
    · rfl
    · exact applyMon_zero L m
  rw [tpSum_congr h, tpSum_zero_fn]

theorem evalMask_comm_op (L : LocalOps K) (F : TruncPoly K → TruncPoly K)
    (hadd : ∀ a b, F (tpAdd a b) = tpAdd (F a) (F b))
    (hzero : F tpZero = tpZero)
    (hcomm : ∀ b, b < 7 → ∀ g, F (L.op b g) = L.op b (F g))
    (c : Nat) (g : TruncPoly K) :
    F (evalMask L c g) = evalMask L c (F g) := by
  unfold evalMask
  rw [tpSum_map F hadd hzero]
  apply tpSum_congr; intro m _
  cases Nat.testBit c m
  · simp [hzero]
  · simp [applyMon_comm_op L F hcomm]

theorem evalMask_mulBit (L : LocalOps K) {b : Nat} (hb : b < 7) (c : Nat) (g : TruncPoly K) :
    L.op b (evalMask L c g) = evalMask L (maskMulBit b c) g := by
  unfold evalMask
  rw [tpSum_map (L.op b) (L.op_add b) (L.op_zero b)]
  rw [← tpSum_128_xor hb (fun m => if Nat.testBit (maskMulBit b c) m then applyMon L m g else tpZero)]
  apply tpSum_congr; intro m hm
  have hlt : m ^^^ (1 <<< b) < 128 := by
    have h1 : 1 <<< b < 128 := by
      have : ∀ b' : Fin 7, 1 <<< b'.val < 128 := by decide
      exact this ⟨b, hb⟩
    exact Nat.xor_lt_two_pow (n := 7) hm h1
  rw [testBit_maskMulBit hb hlt c, testBit_xor_one_shiftLeft]
  simp only [↓reduceIte, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  cases hcm : Nat.testBit c m <;> cases hmb : Nat.testBit m b
  · simp [L.op_zero]
  · simp [L.op_zero]
  · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
    rw [op_applyMon L hb m g, hmb]; rfl
  · simp only [Bool.not_true, Bool.false_and, ↓reduceIte, Bool.false_eq_true]
    rw [op_applyMon L hb m g, hmb]; rfl

theorem deriv_applyMonAux (L : LocalOps K) {b idx n : Nat} (hb : b < n) (hn7 : n ≤ 7)
    (h_op_b : ∀ g, L.op b g = mulVar idx g)
    (h_comm_ne : ∀ b', b' < 7 → b' ≠ b → ∀ g, deriv idx (L.op b' g) = L.op b' (deriv idx g))
    (h_noVar_op : ∀ b', b' < 7 → b' ≠ b → ∀ g, NoVar idx g → NoVar idx (L.op b' g))
    (mask : Nat) (g : TruncPoly K) (hg : NoVar idx g) :
    deriv idx (applyMonAux L mask n g) =
    if Nat.testBit mask b then applyMonAux L (mask ^^^ (1 <<< b)) n g else tpZero := by
  have h_noVar_below : ∀ k, k ≤ b → NoVar idx (applyMonAux L mask k g) := by
    intro k hk
    induction k with
    | zero => exact hg
    | succ k ihk =>
      simp only [applyMonAux]
      cases Nat.testBit mask k
      · exact ihk (by omega)
      · exact h_noVar_op k (by omega) (by omega) _ (ihk (by omega))
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [applyMonAux]
    by_cases hbn : b = n
    · subst hbn
      have hcongr : applyMonAux L (mask ^^^ (1 <<< b)) b g = applyMonAux L mask b g := by
        apply applyMonAux_congr_mask; intro j hj
        rw [testBit_xor_one_shiftLeft]
        have hne : j ≠ b := by omega
        simp [hne]
      rw [testBit_xor_one_shiftLeft]
      simp only [↓reduceIte, hcongr]
      have hnv : NoVar idx (applyMonAux L mask b g) := h_noVar_below b (Nat.le_refl b)
      cases Nat.testBit mask b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact deriv_eq_zero_of_noVar hnv
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, h_op_b]
        exact deriv_mulVar_eq hnv
    · have hblt : b < n := by omega
      have hne : n ≠ b := by omega
      rw [testBit_xor_one_shiftLeft]
      simp only [hne, ↓reduceIte]
      cases Nat.testBit mask n
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hblt (by omega)
      · simp only [↓reduceIte]
        rw [h_comm_ne n (by omega) hne, ih hblt (by omega)]
        cases Nat.testBit mask b
        · simp only [Bool.false_eq_true, ↓reduceIte, L.op_zero]
        · rfl

/-- Evaluate a SymExpr with local ops L, tail index r, and tail polynomial f. -/
def evalSym (L : LocalOps K) (r : Nat) (f : TruncPoly K) (e : SymExpr) : TruncPoly K :=
  tpAdd (evalMask L e.c_id f)
    (tpAdd (evalMask L e.c_d (deriv r f))
      (tpAdd (evalMask L e.c_v (vOp (r + 1) f))
        (tpAdd (evalMask L e.c_dv (deriv r (vOp (r + 1) f)))
          (tpAdd (evalMask L e.c_w (vOp (r + 2) f))
                 (evalMask L e.c_vv (vOp (r + 1) (vOp (r + 1) f)))))))

theorem evalSym_zero (L : LocalOps K) (r : Nat) (f : TruncPoly K) :
    evalSym L r f symZero = tpZero := by
  unfold evalSym symZero
  simp [evalMask_zero, tpZero_add]

theorem evalSym_single (L : LocalOps K) (r : Nat) (f : TruncPoly K) {m : Nat} (hm : m < 128) :
    evalSym L r f (symSingle m) = applyMon L m f := by
  unfold evalSym symSingle
  simp only [evalMask_zero, tpAdd_zero]
  unfold evalMask
  have h1 : ∀ i, i < 128 →
      (if Nat.testBit (1 <<< m) i then applyMon L i f else tpZero) =
      (if i = m then applyMon L m f else tpZero) := by
    intro i _
    rw [testBit_one_shiftLeft]
    by_cases h : i = m
    · subst h; simp
    · have h' : ¬(m = i) := fun hc => h hc.symm
      simp [h, h']
  rw [tpSum_congr h1]
  have hsingle : ∀ (N : Nat), m < N →
      tpSum N (fun i => if i = m then applyMon L m f else tpZero) = applyMon L m f := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      simp only [tpSum]
      by_cases h : N = m
      · subst h
        simp only [↓reduceIte]
        have hz : ∀ i, i < N → (if i = N then applyMon L N f else tpZero) = tpZero := by
          intro i hi
          have hne : i ≠ N := by omega
          simp [hne]
        rw [tpSum_congr hz, tpSum_zero_fn, tpZero_add]
      · simp only [h, ↓reduceIte, tpAdd_zero]
        exact ih (by omega)
  exact hsingle 128 hm

theorem evalSym_add (L : LocalOps K) (r : Nat) (f : TruncPoly K) (e₁ e₂ : SymExpr) :
    evalSym L r f (symAdd e₁ e₂) = tpAdd (evalSym L r f e₁) (evalSym L r f e₂) := by
  unfold evalSym symAdd
  simp only [evalMask_add_c]
  have h4 : ∀ a₁ a₂ b₁ b₂ : TruncPoly K,
      tpAdd (tpAdd a₁ a₂) (tpAdd b₁ b₂) = tpAdd (tpAdd a₁ b₁) (tpAdd a₂ b₂) := by
    intro a₁ a₂ b₁ b₂
    rw [tpAdd_assoc, tpAdd_left_comm a₂ b₁, ← tpAdd_assoc]
  rw [h4 (evalMask L e₁.c_w _), h4 (evalMask L e₁.c_dv _), h4 (evalMask L e₁.c_v _),
      h4 (evalMask L e₁.c_d _), h4 (evalMask L e₁.c_id _)]

theorem evalSym_mulBit (L : LocalOps K) (r : Nat) (f : TruncPoly K) {b : Nat} (hb : b < 7)
    (e : SymExpr) :
    L.op b (evalSym L r f e) = evalSym L r f (symMulBit b e) := by
  unfold evalSym symMulBit
  simp only [L.op_add, evalMask_mulBit L hb]

theorem evalSym_dBit (L : LocalOps K) (r : Nat) (f : TruncPoly K)
    {b idx : Nat} (hb : b < 7)
    (h_op_b : ∀ g, L.op b g = mulVar idx g)
    (h_comm_ne : ∀ b', b' < 7 → b' ≠ b → ∀ g, deriv idx (L.op b' g) = L.op b' (deriv idx g))
    (h_noVar_op : ∀ b', b' < 7 → b' ≠ b → ∀ g, NoVar idx g → NoVar idx (L.op b' g))
    (h_noVar_f : NoVar idx f)
    (h_noVar_v1 : NoVar idx (vOp (r + 1) f))
    (h_noVar_v2 : NoVar idx (vOp (r + 2) f))
    (h_noVar_vv : NoVar idx (vOp (r + 1) (vOp (r + 1) f)))
    (e : SymExpr) :
    deriv idx (evalSym L r f e) = evalSym L r f (symDBit b e) := by
  have hmask : ∀ (c : Nat) (g : TruncPoly K), NoVar idx g →
      deriv idx (evalMask L c g) = evalMask L (maskDBit b c) g := by
    intro c g hg
    unfold evalMask
    rw [tpSum_map (deriv idx) (deriv_add idx) (deriv_zero idx)]
    rw [← tpSum_128_xor hb (fun m => if Nat.testBit (maskDBit b c) m then applyMon L m g else tpZero)]
    apply tpSum_congr; intro m hm
    have hlt : m ^^^ (1 <<< b) < 128 := by
      have h1 : 1 <<< b < 128 := by
        have : ∀ b' : Fin 7, 1 <<< b'.val < 128 := by decide
        exact this ⟨b, hb⟩
      exact Nat.xor_lt_two_pow (n := 7) hm h1
    rw [testBit_maskDBit hb hlt c, testBit_xor_one_shiftLeft]
    simp only [↓reduceIte, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have hdm := deriv_applyMonAux L hb (Nat.le_refl 7) h_op_b h_comm_ne h_noVar_op m g hg
    cases hcm : Nat.testBit c m <;> cases hmb : Nat.testBit m b
    · simp [deriv_zero]
    · simp [deriv_zero]
    · simp only [Bool.not_false, ↓reduceIte]
      exact hdm.trans (by simp [hmb])
    · simp only [Bool.not_true, ↓reduceIte]
      exact hdm.trans (by simp [hmb]; rfl)
  unfold evalSym symDBit
  simp only [deriv_add]
  rw [hmask e.c_id f h_noVar_f,
      hmask e.c_d (deriv r f) (noVar_deriv h_noVar_f),
      hmask e.c_v (vOp (r + 1) f) h_noVar_v1,
      hmask e.c_dv (deriv r (vOp (r + 1) f)) (noVar_deriv h_noVar_v1),
      hmask e.c_w (vOp (r + 2) f) h_noVar_v2,
      hmask e.c_vv (vOp (r + 1) (vOp (r + 1) f)) h_noVar_vv]

theorem evalSym_D (L : LocalOps K) (r : Nat) (f : TruncPoly K)
    (hcomm : ∀ b, b < 7 → ∀ g, deriv r (L.op b g) = L.op b (deriv r g))
    (e : SymExpr) (hw : e.c_w = 0) (hvv : e.c_vv = 0) :
    deriv r (evalSym L r f e) = evalSym L r f (symD e) := by
  unfold evalSym symD
  rw [hw, hvv]
  simp only [deriv_add, evalMask_comm_op L (deriv r) (deriv_add r) (deriv_zero r) hcomm,
             deriv_self, evalMask_zero, evalMask_zero_g, tpZero_add, tpAdd_zero]

theorem evalSym_V (L : LocalOps K) {r : Nat} (hr : 1 ≤ r) (f : TruncPoly K)
    (hcomm : ∀ b, b < 7 → ∀ g, vOp (r + 1) (L.op b g) = L.op b (vOp (r + 1) g))
    (e : SymExpr) (hdv : e.c_dv = 0) (hw : e.c_w = 0) (hvv : e.c_vv = 0) :
    vOp (r + 1) (evalSym L r f e) = evalSym L r f (symV e) := by
  unfold evalSym symV
  rw [hdv, hw, hvv]
  simp only [vOp_add, evalMask_comm_op L (vOp (r + 1)) (vOp_add (r + 1)) (vOp_zero (r + 1)) hcomm,
             vOp_deriv_comm hr f, evalMask_add_g, evalMask_zero,
             tpZero_add, tpAdd_zero]
  rw [tpAdd_assoc]

theorem evalSym_splitBit0 (L : LocalOps K) (r : Nat) (f : TruncPoly K) (e : SymExpr) :
    evalSym L r f e =
    tpAdd (evalSym L r f (symSplitBit0_0 e)) (L.op 0 (evalSym L r f (symSplitBit0_1 e))) := by
  rw [evalSym_mulBit L r f (by omega), ← evalSym_add]
  have hmask_eq : ∀ (c : Nat) (g : TruncPoly K),
      evalMask L c g = evalMask L ((c &&& zeroBitMask 0) ^^^ maskMulBit 0 (maskDBit 0 c)) g := by
    intro c g
    apply evalMask_eq_of_testBit; intro m hm
    rw [Nat.testBit_xor, Nat.testBit_and, testBit_zeroBitMask' (by omega) hm,
        testBit_maskMulBit (by omega) hm]
    cases hm0 : Nat.testBit m 0
    · simp
    · have hlt : m ^^^ (1 <<< 0) < 128 := by
        have : ∀ m' : Fin 128, m'.val ^^^ 1 < 128 := by decide
        exact this ⟨m, hm⟩
      rw [testBit_maskDBit (by omega) hlt c, testBit_xor_one_shiftLeft]
      simp [hm0, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  unfold evalSym symAdd symSplitBit0_0 symSplitBit0_1 symMulBit symDBit
  rw [hmask_eq e.c_id, hmask_eq e.c_d, hmask_eq e.c_v,
      hmask_eq e.c_dv, hmask_eq e.c_w, hmask_eq e.c_vv]

theorem evalMask_noVarsBelow (L : LocalOps K) {j : Nat}
    (h_op : ∀ b, b < 7 → ∀ g, NoVar j g → NoVar j (L.op b g))
    (c : Nat) (g : TruncPoly K) (hg : NoVar j g) :
    NoVar j (evalMask L c g) := by
  have hmon : ∀ mask n, n ≤ 7 → NoVar j (applyMonAux L mask n g) := by
    intro mask n hn
    induction n with
    | zero => exact hg
    | succ n ih =>
      simp only [applyMonAux]
      cases Nat.testBit mask n
      · exact ih (by omega)
      · exact h_op n (by omega) _ (ih (by omega))
  unfold evalMask
  have hsum : ∀ N, (∀ m, m < N → NoVar j (if Nat.testBit c m then applyMon L m g else tpZero)) →
      NoVar j (tpSum N (fun m => if Nat.testBit c m then applyMon L m g else tpZero)) := by
    intro N hN
    induction N with
    | zero => intro s _; rfl
    | succ N ih =>
      intro s hs
      simp only [tpSum, tpAdd]
      rw [ih (fun m hm => hN m (Nat.lt_succ_of_lt hm)) s hs,
          hN N (Nat.lt_succ_self N) s hs, kZero_add]
  apply hsum; intro m _
  cases Nat.testBit c m
  · intro s _; rfl
  · exact hmon m 7 (Nat.le_refl 7)

/-- Mask-filtered NoVar: if c only has bits with testBit m b = false, then L.op b is never applied. -/
theorem evalMask_noVar_skipBit (L : LocalOps K) {b j : Nat} (hb : b < 7)
    (h_op : ∀ b', b' < 7 → b' ≠ b → ∀ g, NoVar j g → NoVar j (L.op b' g))
    (c : Nat) (hc : ∀ m, m < 128 → Nat.testBit c m = true → Nat.testBit m b = false)
    (g : TruncPoly K) (hg : NoVar j g) :
    NoVar j (evalMask L c g) := by
  have hmon : ∀ mask, Nat.testBit mask b = false → ∀ n, n ≤ 7 → NoVar j (applyMonAux L mask n g) := by
    intro mask hmb n hn
    induction n with
    | zero => exact hg
    | succ n ih =>
      simp only [applyMonAux]
      by_cases hbn : n = b
      · subst hbn; simp [hmb]; exact ih (by omega)
      · cases Nat.testBit mask n
        · exact ih (by omega)
        · exact h_op n (by omega) hbn _ (ih (by omega))
  unfold evalMask
  have hsum : ∀ N, N ≤ 128 →
      NoVar j (tpSum N (fun m => if Nat.testBit c m then applyMon L m g else tpZero)) := by
    intro N hN
    induction N with
    | zero => intro s _; rfl
    | succ N ih =>
      intro s hs
      simp only [tpSum, tpAdd]
      rw [ih (by omega) s hs, kZero_add]
      cases hcm : Nat.testBit c N
      · rfl
      · exact hmon N (hc N (by omega) hcm) 7 (Nat.le_refl 7) s hs
  exact hsum 128 (Nat.le_refl 128)

/-- Applying a block prefix (bits 0..3) to a mask supported on blk0Mask (bits 0..3 = 0). -/
def symMulBlk (blk : Nat) (e : SymExpr) : SymExpr :=
  let e0 := if Nat.testBit blk 0 then symMulBit 0 e else e
  let e1 := if Nat.testBit blk 1 then symMulBit 1 e0 else e0
  let e2 := if Nat.testBit blk 2 then symMulBit 2 e1 else e1
  if Nat.testBit blk 3 then symMulBit 3 e2 else e2

theorem evalSym_mulBlk (L : LocalOps K) (r : Nat) (f : TruncPoly K) (blk : Nat) (e : SymExpr) :
    evalSym L r f (symMulBlk blk e) =
    applyMonAux L blk 4 (evalSym L r f e) := by
  unfold symMulBlk
  simp only [applyMonAux]
  cases Nat.testBit blk 0 <;> cases Nat.testBit blk 1 <;>
  cases Nat.testBit blk 2 <;> cases Nat.testBit blk 3 <;>
  simp only [↓reduceIte, Bool.false_eq_true,
             evalSym_mulBit L r f (b := 0) (by omega),
             evalSym_mulBit L r f (b := 1) (by omega),
             evalSym_mulBit L r f (b := 2) (by omega),
             evalSym_mulBit L r f (b := 3) (by omega)]

theorem testBit_maskExtractBlk {blk m : Nat} (hm : m < 128) (c : Nat) :
    Nat.testBit (maskExtractBlk blk c) m =
    (decide (m &&& 15 = 0) && Nat.testBit c (m + blk)) := by
  unfold maskExtractBlk
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_blk0Mask ⟨m, hm⟩, Bool.and_comm]
  rw [Nat.add_comm]

theorem testBit_mulBlk_extract {blk m : Nat} (hblk : blk < 16) (hm : m < 128) (c : Nat) :
    Nat.testBit (symMulBlk blk ⟨maskExtractBlk blk c, 0, 0, 0, 0, 0⟩).c_id m =
    (decide (m &&& 15 = blk) && Nat.testBit c m) := by
  -- Helper: c_id of symMulBlk blk ⟨x, ...⟩ is obtained by applying maskMulBit for bits 0,1,2,3
  have h1 : ∀ (b' : Fin 16) (m' : Fin 128),
      (let e0 := if Nat.testBit b'.val 0 then maskMulBit 0 (maskExtractBlk b'.val c) else maskExtractBlk b'.val c
       let e1 := if Nat.testBit b'.val 1 then maskMulBit 1 e0 else e0
       let e2 := if Nat.testBit b'.val 2 then maskMulBit 2 e1 else e1
       let e3 := if Nat.testBit b'.val 3 then maskMulBit 3 e2 else e2
       Nat.testBit e3 m'.val) =
      (decide (m'.val &&& 15 = b'.val) && Nat.testBit c m'.val) := by
    intro b' m'
    have hstep : ∀ (x : Nat) (bit : Nat) (hbit : bit < 7) (k : Nat) (hk : k < 128),
        Nat.testBit (if Nat.testBit b'.val bit then maskMulBit bit x else x) k =
        if Nat.testBit b'.val bit then (Nat.testBit k bit && Nat.testBit x (k ^^^ (1 <<< bit)))
        else Nat.testBit x k := by
      intro x bit hbit k hk
      cases Nat.testBit b'.val bit <;> simp [testBit_maskMulBit hbit hk]
    have hxor_lt : ∀ (k bit : Nat), k < 128 → bit < 7 → k ^^^ (1 <<< bit) < 128 := by
      intro k bit hk hbit
      have h2 : 1 <<< bit < 128 := by
        have : ∀ j : Fin 7, 1 <<< j.val < 128 := by decide
        exact this ⟨bit, hbit⟩
      exact Nat.xor_lt_two_pow (n := 7) hk h2
    -- Pure-Nat verification for all 16 x 128 cases:
    have hshift_eq : ∀ (b0 : Fin 16) (k0 : Fin 128),
        (let s3 := if Nat.testBit b0.val 3 then k0.val ^^^ (1 <<< 3) else k0.val
         let s2 := if Nat.testBit b0.val 2 then s3 ^^^ (1 <<< 2) else s3
         let s1 := if Nat.testBit b0.val 1 then s2 ^^^ (1 <<< 1) else s2
         let s0 := if Nat.testBit b0.val 0 then s1 ^^^ (1 <<< 0) else s1
         let ok :=
           (if Nat.testBit b0.val 3 then Nat.testBit k0.val 3 else true) &&
           (if Nat.testBit b0.val 2 then Nat.testBit s3 2 else true) &&
           (if Nat.testBit b0.val 1 then Nat.testBit s2 1 else true) &&
           (if Nat.testBit b0.val 0 then Nat.testBit s1 0 else true)
         (ok && decide (s0 &&& 15 = 0)) = decide (k0.val &&& 15 = b0.val) ∧
         (k0.val &&& 15 = b0.val → s0 + b0.val = k0.val) ∧
         s0 < 128) := by decide
    have hf := hshift_eq b' m'
    dsimp only
    rw [hstep _ 3 (by omega) m'.val m'.isLt]
    cases hb3 : Nat.testBit b'.val 3
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hstep _ 2 (by omega) m'.val m'.isLt]
      cases hb2 : Nat.testBit b'.val 2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hstep _ 1 (by omega) m'.val m'.isLt]
        cases hb1 : Nat.testBit b'.val 1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hstep _ 0 (by omega) m'.val m'.isLt]
          cases hb0 : Nat.testBit b'.val 0
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c, hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c, ← Bool.and_assoc, hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
        · simp only [↓reduceIte]
          rw [hstep _ 0 (by omega) _ (hxor_lt m'.val 1 m'.isLt (by omega))]
          cases hb0 : Nat.testBit b'.val 0
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c, ← Bool.and_assoc, hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c]
            simp only [← Bool.and_assoc]; rw [hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
      · simp only [↓reduceIte]
        rw [hstep _ 1 (by omega) _ (hxor_lt m'.val 2 m'.isLt (by omega))]
        cases hb1 : Nat.testBit b'.val 1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hstep _ 0 (by omega) _ (hxor_lt m'.val 2 m'.isLt (by omega))]
          cases hb0 : Nat.testBit b'.val 0
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c, ← Bool.and_assoc, hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c]
            simp only [← Bool.and_assoc]; rw [hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
        · simp only [↓reduceIte]
          rw [hstep _ 0 (by omega) _ (hxor_lt _ 1 (hxor_lt m'.val 2 m'.isLt (by omega)) (by omega))]
          cases hb0 : Nat.testBit b'.val 0
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.true_and, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c]
            simp only [← Bool.and_assoc]; rw [hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.true_and] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c]
            simp only [← Bool.and_assoc]; rw [hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
    · simp only [↓reduceIte]
      rw [hstep _ 2 (by omega) _ (hxor_lt m'.val 3 m'.isLt (by omega))]
      cases hb2 : Nat.testBit b'.val 2
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hstep _ 1 (by omega) _ (hxor_lt m'.val 3 m'.isLt (by omega))]
        cases hb1 : Nat.testBit b'.val 1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hstep _ 0 (by omega) _ (hxor_lt m'.val 3 m'.isLt (by omega))]
          cases hb0 : Nat.testBit b'.val 0
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c, ← Bool.and_assoc, hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c]
            simp only [← Bool.and_assoc]; rw [hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
        · simp only [↓reduceIte]
          rw [hstep _ 0 (by omega) _ (hxor_lt _ 1 (hxor_lt m'.val 3 m'.isLt (by omega)) (by omega))]
          cases hb0 : Nat.testBit b'.val 0
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c]
            simp only [← Bool.and_assoc]; rw [hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c]
            simp only [← Bool.and_assoc]; rw [hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
      · simp only [↓reduceIte]
        rw [hstep _ 1 (by omega) _ (hxor_lt _ 2 (hxor_lt m'.val 3 m'.isLt (by omega)) (by omega))]
        cases hb1 : Nat.testBit b'.val 1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hstep _ 0 (by omega) _ (hxor_lt _ 2 (hxor_lt m'.val 3 m'.isLt (by omega)) (by omega))]
          cases hb0 : Nat.testBit b'.val 0
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c]
            simp only [← Bool.and_assoc]; rw [hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c]
            simp only [← Bool.and_assoc]; rw [hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
        · simp only [↓reduceIte]
          rw [hstep _ 0 (by omega) _ (hxor_lt _ 1 (hxor_lt _ 2 (hxor_lt m'.val 3 m'.isLt (by omega)) (by omega)) (by omega))]
          cases hb0 : Nat.testBit b'.val 0
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte, Bool.false_eq_true, Bool.and_true] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c]
            simp only [← Bool.and_assoc]; rw [hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
          · simp only [hb3, hb2, hb1, hb0, ↓reduceIte] at hf ⊢
            rw [testBit_maskExtractBlk hf.2.2 c]
            simp only [← Bool.and_assoc]; rw [hf.1]
            by_cases hkb : m'.val &&& 15 = b'.val
            · rw [hf.2.1 hkb]
            · simp [hkb]
  have h2 := h1 ⟨blk, hblk⟩ ⟨m, hm⟩
  unfold symMulBlk symMulBit
  cases hb0 : Nat.testBit blk 0 <;> cases hb1 : Nat.testBit blk 1 <;>
  cases hb2 : Nat.testBit blk 2 <;> cases hb3 : Nat.testBit blk 3 <;>
  simp only [hb0, hb1, hb2, hb3, ↓reduceIte, Bool.false_eq_true] at h2 ⊢ <;> exact h2

end SymbolicEval

/-! ## Section 6: Fibonacci Induction and Resolution of Zelmanov (2007) Problem 6 -/

section MainProof
variable {K : Type} [CharTwoRing K]

/-- Fibonacci sequence: F_0 = 1, F_1 = 1, F_2 = 2, F_3 = 3, F_4 = 5, F_5 = 8, F_6 = 13, F_7 = 21, ... -/
def fib : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_pos (n : Nat) : 1 ≤ fib n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | n + 2 =>
      unfold fib
      have h1 := ih (n + 1) (by omega)
      have h2 := ih n (by omega)
      omega

theorem fib_3_succ (k : Nat) :
    fib (3 * (k + 1)) = fib (3 * k + 1) + (fib (3 * k + 1) + fib (3 * k)) := by
  have h1 : 3 * (k + 1) = (3 * k + 1) + 2 := by omega
  rw [h1, fib]
  have h2 : 3 * k + 1 + 1 = 3 * k + 2 := by omega
  rw [h2, fib]
  omega

theorem fib_3_succ_1 (k : Nat) :
    fib (3 * (k + 1) + 1) =
    fib (3 * k + 1) + (fib (3 * k + 1) + (fib (3 * k) + (fib (3 * k + 1) + fib (3 * k)))) := by
  have h2 : 3 * (k + 1) + 1 = (3 * k + 2) + 2 := by omega
  rw [h2, fib]
  have h3 : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
  rw [h3, fib_3_succ]
  have h4 : 3 * k + 2 = (3 * k) + 2 := by omega
  rw [h4, fib]
  omega

theorem fib_3_ge (k : Nat) : k ≤ fib (3 * k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [fib_3_succ]
    have h1 := fib_pos (3 * k + 1)
    omega

/-- The 6 + 11 inductive invariants for A_k = X^{F_{3k}} and B_k = X^{F_{3k+1}}
    on T^{(3k+4)} (with m = 3k + 1, z_k = t_{m-2} t_{m-1}). -/
structure IndProp (K : Type) [CharTwoRing K] (k : Nat) : Prop where
  a0 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k)) f =
    tpAdd (mulVar (3 * k + 1) (vOp (3 * k + 4) f))
          (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 1) (mulVar (3 * k + 2) (vOp (3 * k + 5) f)))))
  a1 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k)) (mulVar (3 * k + 1) (mulVar (3 * k + 2) f)) =
    mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 1) (mulVar (3 * k + 2) (vOp (3 * k + 4) f))))
  a2 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k)) (mulVar (3 * k + 2) (mulVar (3 * k + 3) f)) =
    tpAdd (mulVar (3 * k - 1) (mulVar (3 * k) f))
      (tpAdd (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 2) (mulVar (3 * k + 3) (deriv (3 * k + 4) f)))))
             (mulVar (3 * k + 1) (mulVar (3 * k + 2) (mulVar (3 * k + 3) (deriv (3 * k + 4) f)))))
  a3 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k)) (mulVar (3 * k + 1) (mulVar (3 * k + 2) (mulVar (3 * k + 3) f))) =
    tpAdd (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 1) f)))
          (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 1) (mulVar (3 * k + 2) (mulVar (3 * k + 3) (deriv (3 * k + 4) f))))))
  a4 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k)) (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 2) f))) = tpZero
  a5 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k)) (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 2) (mulVar (3 * k + 3) f)))) = tpZero
  b0 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k + 1)) f = mulVar (3 * k + 2) (vOp (3 * k + 5) f)
  b1 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k + 1)) (mulVar (3 * k + 1) f) = tpZero
  b2 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k + 1)) (mulVar (3 * k + 1) (mulVar (3 * k + 2) f)) =
    mulVar (3 * k + 2) (vOp (3 * k + 4) f)
  b3 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k + 1)) (mulVar (3 * k + 1) (mulVar (3 * k + 3) f)) = tpZero
  b4 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k + 1)) (mulVar (3 * k + 1) (mulVar (3 * k + 2) (mulVar (3 * k + 3) f))) =
    tpAdd f (mulVar (3 * k + 2) (mulVar (3 * k + 3) (deriv (3 * k + 4) f)))
  b5 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k + 1)) (mulVar (3 * k - 1) (mulVar (3 * k) f)) = tpZero
  b6 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k + 1)) (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 1) f))) =
    tpAdd (mulVar (3 * k + 1) (vOp (3 * k + 4) f))
          (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 1) (mulVar (3 * k + 2) (vOp (3 * k + 5) f)))))
  b7 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k + 1)) (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 2) f))) = tpZero
  b8 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k + 1)) (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 1) (mulVar (3 * k + 2) f)))) =
    tpAdd (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 2) (vOp (3 * k + 4) f))))
          (mulVar (3 * k + 1) (mulVar (3 * k + 2) (vOp (3 * k + 4) f)))
  b9 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k + 1)) (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 2) (mulVar (3 * k + 3) f)))) = tpZero
  b10 : ∀ f : TruncPoly K, NoVarsBelow (3 * k + 4) f →
    XOpPow (fib (3 * k + 1)) (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 1) (mulVar (3 * k + 2) (mulVar (3 * k + 3) f))))) =
    tpAdd (mulVar (3 * k - 1) (mulVar (3 * k) f))
      (tpAdd (mulVar (3 * k - 1) (mulVar (3 * k) (mulVar (3 * k + 2) (mulVar (3 * k + 3) (deriv (3 * k + 4) f)))))
             (mulVar (3 * k + 1) (mulVar (3 * k + 2) (mulVar (3 * k + 3) (deriv (3 * k + 4) f)))))

/-! ### Part 6A: Base Case k = 1 (A_1 = X^3, B_1 = X^5) -/

def baseLocalOps (K : Type) [CharTwoRing K] : LocalOps K where
  op := fun b => match b with
    | 0 => mulVar 1
    | 1 => mulVar 2
    | 2 => mulVar 3
    | 3 => mulVar 4
    | 4 => mulVar 5
    | 5 => mulVar 6
    | _ => mulVar 0
  op_add := fun b f g => by
    match b with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact mulVar_add _ f g
  op_zero := fun b => by
    match b with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact mulVar_zero _
  op_comm := fun b₁ b₂ f => by
    match b₁, b₂ with
    | 0, 0 | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, _ + 6
    | 1, 0 | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, _ + 6
    | 2, 0 | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, _ + 6
    | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, _ + 6
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, _ + 6
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, _ + 6
    | _ + 6, 0 | _ + 6, 1 | _ + 6, 2 | _ + 6, 3 | _ + 6, 4 | _ + 6, 5 | _ + 6, _ + 6 =>
      exact mulVar_comm _ _ f
  op_self := fun b _ f => by
    match b with | 0 | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact mulVar_self _ f

def symV7 (e : SymExpr) : SymExpr := symAdd (symD e) (symMulBit 5 (symV e))
def symV6 (e : SymExpr) : SymExpr := symAdd (symDBit 5 e) (symMulBit 4 (symV7 e))
def symV5 (e : SymExpr) : SymExpr := symAdd (symDBit 4 e) (symMulBit 3 (symV6 e))
def symV4 (e : SymExpr) : SymExpr := symAdd (symDBit 3 e) (symMulBit 2 (symV5 e))
def symV3 (e : SymExpr) : SymExpr := symAdd (symDBit 2 e) (symMulBit 1 (symV4 e))

def baseX (e : SymExpr) : SymExpr :=
  let h0 := symSplitBit0_0 e
  let h1 := symSplitBit0_1 e
  symAdd (symAdd (symMulBit 1 (symV5 h0)) (symMulBit 0 (symV4 h0))) (symV3 (symDBit 1 h1))

def baseNoBit6 (e : SymExpr) : Bool :=
  (e.c_id &&& zeroBitMask 6 == e.c_id) &&
  (e.c_d &&& zeroBitMask 6 == e.c_d) &&
  (e.c_v &&& zeroBitMask 6 == e.c_v) &&
  (e.c_dv &&& zeroBitMask 6 == e.c_dv) &&
  (e.c_w &&& zeroBitMask 6 == e.c_w) &&
  (e.c_vv &&& zeroBitMask 6 == e.c_vv)

def symV7_ok (e : SymExpr) : Bool :=
  (e.c_dv == 0) && (e.c_w == 0) && (e.c_vv == 0)

def baseX_ok (e : SymExpr) : Bool :=
  let h0 := symSplitBit0_0 e
  let h1 := symSplitBit0_1 e
  baseNoBit6 e && symV7_ok h0 && symV7_ok (symDBit 1 h1)

theorem eval_symV7 {f : TruncPoly K} (_hf : NoVarsBelow 7 f) (e : SymExpr)
    (hok : symV7_ok e = true) :
    vOp 7 (evalSym (baseLocalOps K) 7 f e) = evalSym (baseLocalOps K) 7 f (symV7 e) := by
  unfold symV7_ok at hok
  have hdv : e.c_dv = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).1).1
  have hw  : e.c_w = 0  := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).1).2
  have hvv : e.c_vv = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hok).2
  rw [vOp_rec (by omega)]
  have hcommD : ∀ b, b < 7 → ∀ g : TruncPoly K, deriv 7 ((baseLocalOps K).op b g) = (baseLocalOps K).op b (deriv 7 g) := by
    intro b hb g
    match b with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => exact deriv_mulVar_ne (by omega) g
    | _ + 7 => omega
  have hcommV : ∀ b, b < 7 → ∀ g : TruncPoly K, vOp 8 ((baseLocalOps K).op b g) = (baseLocalOps K).op b (vOp 8 g) := by
    intro b hb g
    match b with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => exact vOp_mulVar_below (by omega) (by omega) g
    | _ + 7 => omega
  rw [evalSym_D (baseLocalOps K) 7 f hcommD e hw hvv]
  rw [evalSym_V (baseLocalOps K) (by omega) f hcommV e hdv hw hvv]
  change tpAdd (evalSym (baseLocalOps K) 7 f (symD e)) ((baseLocalOps K).op 5 (evalSym (baseLocalOps K) 7 f (symV e))) = _
  rw [evalSym_mulBit (baseLocalOps K) 7 f (by omega), ← evalSym_add]
  rfl

theorem eval_base_dBit {f : TruncPoly K} (hf : NoVarsBelow 7 f)
    {b idx : Nat} (hb : b < 6) (hidx : idx = b + 1) (e : SymExpr) :
    deriv idx (evalSym (baseLocalOps K) 7 f e) = evalSym (baseLocalOps K) 7 f (symDBit b e) := by
  subst hidx
  have h_op_b : ∀ g : TruncPoly K, (baseLocalOps K).op b g = mulVar (b + 1) g := by
    intro g; match b with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | _ + 6 => omega
  have h_comm : ∀ b', b' < 7 → b' ≠ b → ∀ g : TruncPoly K,
      deriv (b + 1) ((baseLocalOps K).op b' g) = (baseLocalOps K).op b' (deriv (b + 1) g) := by
    intro b' hb' hne g
    match b, b' with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => exact absurd rfl hne
    | _ + 6, _ => omega
    | _, _ + 7 => omega
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6
    | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
    | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6
    | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 => exact deriv_mulVar_ne (by omega) g
  have h_nv : ∀ b', b' < 7 → b' ≠ b → ∀ g : TruncPoly K, NoVar (b + 1) g → NoVar (b + 1) ((baseLocalOps K).op b' g) := by
    intro b' hb' hne g hg
    match b, b' with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => exact absurd rfl hne
    | _ + 6, _ => omega
    | _, _ + 7 => omega
    | 0, 1 | 0, 2 | 0, 3 | 0, 4 | 0, 5 | 0, 6
    | 1, 0 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, 6
    | 2, 0 | 2, 1 | 2, 3 | 2, 4 | 2, 5 | 2, 6
    | 3, 0 | 3, 1 | 3, 2 | 3, 4 | 3, 5 | 3, 6
    | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6
    | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6 => exact noVar_mulVar (by omega) hg
  have hf_nv : NoVar (b + 1) f := hf (b + 1) (by omega)
  have hv1 : NoVar (b + 1) (vOp 8 f) := noVar_vOp (by omega) (by omega) hf_nv
  have hv2 : NoVar (b + 1) (vOp 9 f) := noVar_vOp (by omega) (by omega) hf_nv
  have hvv : NoVar (b + 1) (vOp 8 (vOp 8 f)) := noVar_vOp (by omega) (by omega) hv1
  exact evalSym_dBit (baseLocalOps K) 7 f (by omega) h_op_b h_comm h_nv hf_nv hv1 hv2 hvv e

theorem eval_symV6 {f : TruncPoly K} (hf : NoVarsBelow 7 f) (e : SymExpr) (hok : symV7_ok e = true) :
    vOp 6 (evalSym (baseLocalOps K) 7 f e) = evalSym (baseLocalOps K) 7 f (symV6 e) := by
  rw [vOp_rec (by omega), eval_base_dBit hf (b := 5) (by omega) rfl, eval_symV7 hf e hok]
  change tpAdd _ ((baseLocalOps K).op 4 _) = _
  rw [evalSym_mulBit (baseLocalOps K) 7 f (by omega), ← evalSym_add]; rfl

theorem eval_symV5 {f : TruncPoly K} (hf : NoVarsBelow 7 f) (e : SymExpr) (hok : symV7_ok e = true) :
    vOp 5 (evalSym (baseLocalOps K) 7 f e) = evalSym (baseLocalOps K) 7 f (symV5 e) := by
  rw [vOp_rec (by omega), eval_base_dBit hf (b := 4) (by omega) rfl, eval_symV6 hf e hok]
  change tpAdd _ ((baseLocalOps K).op 3 _) = _
  rw [evalSym_mulBit (baseLocalOps K) 7 f (by omega), ← evalSym_add]; rfl

theorem eval_symV4 {f : TruncPoly K} (hf : NoVarsBelow 7 f) (e : SymExpr) (hok : symV7_ok e = true) :
    vOp 4 (evalSym (baseLocalOps K) 7 f e) = evalSym (baseLocalOps K) 7 f (symV4 e) := by
  rw [vOp_rec (by omega), eval_base_dBit hf (b := 3) (by omega) rfl, eval_symV5 hf e hok]
  change tpAdd _ ((baseLocalOps K).op 2 _) = _
  rw [evalSym_mulBit (baseLocalOps K) 7 f (by omega), ← evalSym_add]; rfl

theorem eval_symV3 {f : TruncPoly K} (hf : NoVarsBelow 7 f) (e : SymExpr) (hok : symV7_ok e = true) :
    vOp 3 (evalSym (baseLocalOps K) 7 f e) = evalSym (baseLocalOps K) 7 f (symV3 e) := by
  rw [vOp_rec (by omega), eval_base_dBit hf (b := 2) (by omega) rfl, eval_symV4 hf e hok]
  change tpAdd _ ((baseLocalOps K).op 1 _) = _
  rw [evalSym_mulBit (baseLocalOps K) 7 f (by omega), ← evalSym_add]; rfl

theorem evalSym_base_noVarsBelow2 {f : TruncPoly K} (hf : NoVarsBelow 7 f) (e : SymExpr)
    (hnb0 : (e.c_id &&& zeroBitMask 0 == e.c_id) && (e.c_d &&& zeroBitMask 0 == e.c_d) &&
            (e.c_v &&& zeroBitMask 0 == e.c_v) && (e.c_dv &&& zeroBitMask 0 == e.c_dv) &&
            (e.c_w &&& zeroBitMask 0 == e.c_w) && (e.c_vv &&& zeroBitMask 0 == e.c_vv) = true)
    (hnb6 : baseNoBit6 e = true) :
    NoVarsBelow 2 (evalSym (baseLocalOps K) 7 f e) := by
  have hskip : ∀ (b c : Nat), b < 7 → (c &&& zeroBitMask b = c) →
      ∀ m, m < 128 → Nat.testBit c m = true → Nat.testBit m b = false := by
    intro b c hb hc m hm hcm
    have h1 := congrArg (fun x => Nat.testBit x m) hc
    rw [Nat.testBit_and, testBit_zeroBitMask' hb hm, hcm, Bool.true_and] at h1
    cases hmb : Nat.testBit m b
    · rfl
    · rw [hmb] at h1; cases h1
  have h_nv0 : ∀ b', b' < 7 → b' ≠ 6 → ∀ g : TruncPoly K, NoVar 0 g → NoVar 0 ((baseLocalOps K).op b' g) := by
    intro b' hb' hne g hg
    match b' with
    | 0 | 1 | 2 | 3 | 4 | 5 => exact noVar_mulVar (by omega) hg
    | 6 => exact absurd rfl hne
    | _ + 7 => omega
  have h_nv1 : ∀ b', b' < 7 → b' ≠ 0 → ∀ g : TruncPoly K, NoVar 1 g → NoVar 1 ((baseLocalOps K).op b' g) := by
    intro b' hb' hne g hg
    match b' with
    | 0 => exact absurd rfl hne
    | 1 | 2 | 3 | 4 | 5 | 6 => exact noVar_mulVar (by omega) hg
    | _ + 7 => omega
  have hb6_all :
      (e.c_id &&& zeroBitMask 6 = e.c_id) ∧ (e.c_d &&& zeroBitMask 6 = e.c_d) ∧
      (e.c_v &&& zeroBitMask 6 = e.c_v) ∧ (e.c_dv &&& zeroBitMask 6 = e.c_dv) ∧
      (e.c_w &&& zeroBitMask 6 = e.c_w) ∧ (e.c_vv &&& zeroBitMask 6 = e.c_vv) := by
    unfold baseNoBit6 at hnb6
    simp only [Bool.and_eq_true, beq_iff_eq] at hnb6
    exact ⟨hnb6.1.1.1.1.1, hnb6.1.1.1.1.2, hnb6.1.1.1.2, hnb6.1.1.2, hnb6.1.2, hnb6.2⟩
  have hb0_all :
      (e.c_id &&& zeroBitMask 0 = e.c_id) ∧ (e.c_d &&& zeroBitMask 0 = e.c_d) ∧
      (e.c_v &&& zeroBitMask 0 = e.c_v) ∧ (e.c_dv &&& zeroBitMask 0 = e.c_dv) ∧
      (e.c_w &&& zeroBitMask 0 = e.c_w) ∧ (e.c_vv &&& zeroBitMask 0 = e.c_vv) := by
    simp only [Bool.and_eq_true, beq_iff_eq] at hnb0
    exact ⟨hnb0.1.1.1.1.1, hnb0.1.1.1.1.2, hnb0.1.1.1.2, hnb0.1.1.2, hnb0.1.2, of_decide_eq_true hnb0.2⟩
  have hadd_nv : ∀ j (a b : TruncPoly K), NoVar j a → NoVar j b → NoVar j (tpAdd a b) := by
    intro j a b ha hb m hm; simp only [tpAdd]; rw [ha m hm, hb m hm, kZero_add]
  intro j hj
  have hj01 : j = 0 ∨ j = 1 := by omega
  rcases hj01 with rfl | rfl
  · have h0 := hf 0 (by omega)
    have h0v : NoVar 0 (vOp 8 f) := noVar_vOp (by omega) (by omega) h0
    unfold evalSym
    refine hadd_nv 0 _ _ (evalMask_noVar_skipBit (baseLocalOps K) (b := 6) (by omega) h_nv0 _ (hskip 6 _ (by omega) hb6_all.1) _ h0) ?_
    refine hadd_nv 0 _ _ (evalMask_noVar_skipBit (baseLocalOps K) (b := 6) (by omega) h_nv0 _ (hskip 6 _ (by omega) hb6_all.2.1) _ (noVar_deriv h0)) ?_
    refine hadd_nv 0 _ _ (evalMask_noVar_skipBit (baseLocalOps K) (b := 6) (by omega) h_nv0 _ (hskip 6 _ (by omega) hb6_all.2.2.1) _ h0v) ?_
    refine hadd_nv 0 _ _ (evalMask_noVar_skipBit (baseLocalOps K) (b := 6) (by omega) h_nv0 _ (hskip 6 _ (by omega) hb6_all.2.2.2.1) _ (noVar_deriv h0v)) ?_
    refine hadd_nv 0 _ _ (evalMask_noVar_skipBit (baseLocalOps K) (b := 6) (by omega) h_nv0 _ (hskip 6 _ (by omega) hb6_all.2.2.2.2.1) _ (noVar_vOp (by omega) (by omega) h0)) ?_
    exact evalMask_noVar_skipBit (baseLocalOps K) (b := 6) (by omega) h_nv0 _ (hskip 6 _ (by omega) hb6_all.2.2.2.2.2) _ (noVar_vOp (by omega) (by omega) h0v)
  · have h1 := hf 1 (by omega)
    have h1v : NoVar 1 (vOp 8 f) := noVar_vOp (by omega) (by omega) h1
    unfold evalSym
    refine hadd_nv 1 _ _ (evalMask_noVar_skipBit (baseLocalOps K) (b := 0) (by omega) h_nv1 _ (hskip 0 _ (by omega) hb0_all.1) _ h1) ?_
    refine hadd_nv 1 _ _ (evalMask_noVar_skipBit (baseLocalOps K) (b := 0) (by omega) h_nv1 _ (hskip 0 _ (by omega) hb0_all.2.1) _ (noVar_deriv h1)) ?_
    refine hadd_nv 1 _ _ (evalMask_noVar_skipBit (baseLocalOps K) (b := 0) (by omega) h_nv1 _ (hskip 0 _ (by omega) hb0_all.2.2.1) _ h1v) ?_
    refine hadd_nv 1 _ _ (evalMask_noVar_skipBit (baseLocalOps K) (b := 0) (by omega) h_nv1 _ (hskip 0 _ (by omega) hb0_all.2.2.2.1) _ (noVar_deriv h1v)) ?_
    refine hadd_nv 1 _ _ (evalMask_noVar_skipBit (baseLocalOps K) (b := 0) (by omega) h_nv1 _ (hskip 0 _ (by omega) hb0_all.2.2.2.2.1) _ (noVar_vOp (by omega) (by omega) h1)) ?_
    exact evalMask_noVar_skipBit (baseLocalOps K) (b := 0) (by omega) h_nv1 _ (hskip 0 _ (by omega) hb0_all.2.2.2.2.2) _ (noVar_vOp (by omega) (by omega) h1v)

theorem eval_baseX {f : TruncPoly K} (hf : NoVarsBelow 7 f) (e : SymExpr) (hok : baseX_ok e = true) :
    XOp (evalSym (baseLocalOps K) 7 f e) = evalSym (baseLocalOps K) 7 f (baseX e) := by
  unfold baseX_ok at hok
  simp only [Bool.and_eq_true] at hok
  have hnb6 : baseNoBit6 e = true := hok.1.1
  have hok0 : symV7_ok (symSplitBit0_0 e) = true := hok.1.2
  have hok1 : symV7_ok (symDBit 1 (symSplitBit0_1 e)) = true := hok.2
  have h_and_idem : ∀ c m : Nat, (c &&& m) &&& m = c &&& m := by
    intro c m; apply eq_of_testBit_eq; intro k
    simp only [Nat.testBit_and]; cases Nat.testBit c k <;> cases Nat.testBit m k <;> rfl
  have h_and_comm_6 : ∀ c, c &&& zeroBitMask 6 = c → (c &&& zeroBitMask 0) &&& zeroBitMask 6 = c &&& zeroBitMask 0 := by
    intro c hc; apply eq_of_testBit_eq; intro k
    have hk := congrArg (fun x => Nat.testBit x k) hc
    simp only [Nat.testBit_and] at hk ⊢
    cases h1 : Nat.testBit c k <;> cases h2 : Nat.testBit (zeroBitMask 0) k <;> cases h3 : Nat.testBit (zeroBitMask 6) k <;> simp_all
  have h_d0_6 : ∀ c, c &&& zeroBitMask 6 = c → maskDBit 0 c &&& zeroBitMask 6 = maskDBit 0 c := by
    intro c hc; apply eq_of_testBit_eq; intro k
    unfold maskDBit
    have hk := congrArg (fun x => Nat.testBit x (k + 1)) hc
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_zero] at hk ⊢
    by_cases hlt : k < 64
    · have ht1 : Nat.testBit (zeroBitMask 6) k = true := by
        have h : ∀ k' : Fin 64, Nat.testBit (zeroBitMask 6) k'.val = true := by decide
        exact h ⟨k, hlt⟩
      rw [ht1, Bool.and_true]
    · have hf1 : Nat.testBit (zeroBitMask 6) (k + 1) = false := by
        have h : zeroBitMask 6 < 2 ^ 64 := by decide
        have hle : 64 ≤ k + 1 := by omega
        have h2 : zeroBitMask 6 < 2 ^ (k + 1) := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hle)
        exact Nat.testBit_lt_two_pow h2
      rw [hf1, Bool.and_false] at hk
      rw [Nat.add_comm 1 k, ← hk]; simp
  have hnb6_all :
      (e.c_id &&& zeroBitMask 6 = e.c_id) ∧ (e.c_d &&& zeroBitMask 6 = e.c_d) ∧
      (e.c_v &&& zeroBitMask 6 = e.c_v) ∧ (e.c_dv &&& zeroBitMask 6 = e.c_dv) ∧
      (e.c_w &&& zeroBitMask 6 = e.c_w) ∧ (e.c_vv &&& zeroBitMask 6 = e.c_vv) := by
    unfold baseNoBit6 at hnb6; simp only [Bool.and_eq_true, beq_iff_eq] at hnb6
    exact ⟨hnb6.1.1.1.1.1, hnb6.1.1.1.1.2, hnb6.1.1.1.2, hnb6.1.1.2, hnb6.1.2, hnb6.2⟩
  have hnv0 : NoVarsBelow 2 (evalSym (baseLocalOps K) 7 f (symSplitBit0_0 e)) := by
    apply evalSym_base_noVarsBelow2 hf
    · simp [symSplitBit0_0, h_and_idem]
    · unfold baseNoBit6 symSplitBit0_0
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨h_and_comm_6 _ hnb6_all.1, h_and_comm_6 _ hnb6_all.2.1⟩,
                 h_and_comm_6 _ hnb6_all.2.2.1⟩, h_and_comm_6 _ hnb6_all.2.2.2.1⟩,
                 h_and_comm_6 _ hnb6_all.2.2.2.2.1⟩, h_and_comm_6 _ hnb6_all.2.2.2.2.2⟩
  have hnv1 : NoVarsBelow 2 (evalSym (baseLocalOps K) 7 f (symSplitBit0_1 e)) := by
    apply evalSym_base_noVarsBelow2 hf
    · simp [symSplitBit0_1, symDBit, maskDBit, h_and_idem]
    · unfold baseNoBit6 symSplitBit0_1 symDBit
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨⟨⟨⟨h_d0_6 _ hnb6_all.1, h_d0_6 _ hnb6_all.2.1⟩,
                 h_d0_6 _ hnb6_all.2.2.1⟩, h_d0_6 _ hnb6_all.2.2.2.1⟩,
                 h_d0_6 _ hnb6_all.2.2.2.2.1⟩, h_d0_6 _ hnb6_all.2.2.2.2.2⟩
  rw [evalSym_splitBit0 (baseLocalOps K) 7 f e, XOp_add]
  change tpAdd (XOp (evalSym (baseLocalOps K) 7 f (symSplitBit0_0 e)))
               (XOp (mulVar 1 (evalSym (baseLocalOps K) 7 f (symSplitBit0_1 e)))) = _
  rw [XOp_noVarsBelow2 hnv0, XOp_mulVar1 hnv1]
  rw [eval_symV5 hf _ hok0, eval_symV4 hf _ hok0]
  rw [eval_base_dBit hf (b := 1) (by omega) rfl, eval_symV3 hf _ hok1]
  change tpAdd (tpAdd ((baseLocalOps K).op 1 _) ((baseLocalOps K).op 0 _)) _ = _
  rw [evalSym_mulBit (baseLocalOps K) 7 f (by omega),
      evalSym_mulBit (baseLocalOps K) 7 f (by omega),
      ← evalSym_add, ← evalSym_add]
  rfl

theorem eval_baseX3 {f : TruncPoly K} (hf : NoVarsBelow 7 f) (e : SymExpr)
    (h1 : baseX_ok e = true) (h2 : baseX_ok (baseX e) = true) (h3 : baseX_ok (baseX (baseX e)) = true) :
    XOpPow 3 (evalSym (baseLocalOps K) 7 f e) = evalSym (baseLocalOps K) 7 f (baseX (baseX (baseX e))) := by
  simp only [XOpPow]
  rw [eval_baseX hf e h1, eval_baseX hf _ h2, eval_baseX hf _ h3]

theorem eval_baseX5 {f : TruncPoly K} (hf : NoVarsBelow 7 f) (e : SymExpr)
    (h1 : baseX_ok e = true) (h2 : baseX_ok (baseX e) = true)
    (h3 : baseX_ok (baseX (baseX e)) = true) (h4 : baseX_ok (baseX (baseX (baseX e))) = true)
    (h5 : baseX_ok (baseX (baseX (baseX (baseX e)))) = true) :
    XOpPow 5 (evalSym (baseLocalOps K) 7 f e) =
    evalSym (baseLocalOps K) 7 f (baseX (baseX (baseX (baseX (baseX e))))) := by
  simp only [XOpPow]
  rw [eval_baseX hf e h1, eval_baseX hf _ h2, eval_baseX hf _ h3, eval_baseX hf _ h4, eval_baseX hf _ h5]

/-- Base case k = 1: all 6 + 11 invariants hold for X^3 and X^5 on T^{(7)}. -/
theorem indProp_base : IndProp K 1 := by
  let L := baseLocalOps K
  have hsingle : ∀ (f : TruncPoly K) (m : Nat), m < 128 →
      applyMon L m f = evalSym L 7 f (symSingle m) := fun f m hm => (evalSym_single L 7 f hm).symm
  have hv7 : ∀ (f : TruncPoly K), NoVarsBelow 7 f →
      vOp 7 f = evalSym L 7 f (symV7 (symSingle 0)) := by
    intro f hf; rw [← eval_symV7 hf (symSingle 0) (by decide), evalSym_single L 7 f (by omega)]; rfl
  have hv8 : ∀ (f : TruncPoly K), NoVarsBelow 7 f →
      vOp 8 f = evalSym L 7 f (symV (symSingle 0)) := by
    intro f hf
    have hcommV : ∀ b, b < 7 → ∀ g : TruncPoly K, vOp 8 (L.op b g) = L.op b (vOp 8 g) := by
      intro b hb g; match b with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => exact vOp_mulVar_below (by omega) (by omega) g | _ + 7 => omega
    rw [← evalSym_V L (by omega) f hcommV (symSingle 0) rfl rfl rfl, evalSym_single L 7 f (by omega)]; rfl
  have hd7 : ∀ (f : TruncPoly K), NoVarsBelow 7 f →
      deriv 7 f = evalSym L 7 f (symD (symSingle 0)) := by
    intro f hf
    have hcommD : ∀ b, b < 7 → ∀ g : TruncPoly K, deriv 7 (L.op b g) = L.op b (deriv 7 g) := by
      intro b hb g; match b with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => exact deriv_mulVar_ne (by omega) g | _ + 7 => omega
    rw [← evalSym_D L 7 f hcommD (symSingle 0) rfl rfl, evalSym_single L 7 f (by omega)]; rfl
  have hmul : ∀ (f : TruncPoly K) (b : Nat), b < 7 → ∀ e : SymExpr,
      L.op b (evalSym L 7 f e) = evalSym L 7 f (symMulBit b e) := fun f b hb e => evalSym_mulBit L 7 f hb e
  have hadd : ∀ (f : TruncPoly K) (e₁ e₂ : SymExpr),
      tpAdd (evalSym L 7 f e₁) (evalSym L 7 f e₂) = evalSym L 7 f (symAdd e₁ e₂) :=
    fun f e₁ e₂ => (evalSym_add L 7 f e₁ e₂).symm
  constructor
  -- a0: f -> t4 v7 f + t2 t3 t4 t5 v8 f
  · intro f hf
    change XOpPow 3 (applyMon L 0 f) =
      tpAdd (L.op 3 (vOp 7 f)) (L.op 1 (L.op 2 (L.op 3 (L.op 4 (vOp 8 f)))))
    rw [hsingle f 0 (by omega), eval_baseX3 hf _ (by decide) (by decide) (by decide)]
    rw [hv7 f hf, hv8 f hf, hmul f 3 (by omega), hmul f 4 (by omega), hmul f 3 (by omega),
        hmul f 2 (by omega), hmul f 1 (by omega), hadd]
    exact congrArg (evalSym L 7 f) (by decide)
  -- a1: t4 t5 f -> t2 t3 t4 t5 v7 f
  · intro f hf
    rw [mulVar_comm 4 5]
    change XOpPow 3 (applyMon L 24 f) = L.op 1 (L.op 2 (L.op 3 (L.op 4 (vOp 7 f))))
    rw [hsingle f 24 (by omega), eval_baseX3 hf _ (by decide) (by decide) (by decide)]
    rw [hv7 f hf, hmul f 4 (by omega), hmul f 3 (by omega), hmul f 2 (by omega), hmul f 1 (by omega)]
    exact congrArg (evalSym L 7 f) (by decide)
  -- a2: t5 t6 f -> t2 t3 f + (t2 t3 t5 t6 d7 f + t4 t5 t6 d7 f)
  · intro f hf
    have hlhs : mulVar 5 (mulVar 6 f) = applyMon L 48 f := mulVar_comm 5 6 f
    rw [hlhs]
    change XOpPow 3 (applyMon L 48 f) =
      tpAdd (L.op 1 (L.op 2 (applyMon L 0 f)))
        (tpAdd (L.op 1 (L.op 2 (L.op 4 (L.op 5 (deriv 7 f)))))
               (L.op 3 (L.op 4 (L.op 5 (deriv 7 f)))))
    rw [hsingle f 48 (by omega), eval_baseX3 hf _ (by decide) (by decide) (by decide)]
    rw [hsingle f 0 (by omega), hd7 f hf]
    simp only [hmul f 1 (by omega), hmul f 2 (by omega), hmul f 3 (by omega),
               hmul f 4 (by omega), hmul f 5 (by omega), hadd]
    exact congrArg (evalSym L 7 f) (by decide)
  -- a3: t4 t5 t6 f -> t2 t3 t4 f + t2 t3 t4 t5 t6 d7 f
  · intro f hf
    rw [mulVar_comm 5 6, mulVar_comm 4 6, mulVar_comm 4 5]
    change XOpPow 3 (applyMon L 56 f) =
      tpAdd (L.op 1 (L.op 2 (L.op 3 (applyMon L 0 f))))
            (L.op 1 (L.op 2 (L.op 3 (L.op 4 (L.op 5 (deriv 7 f))))))
    rw [hsingle f 56 (by omega), eval_baseX3 hf _ (by decide) (by decide) (by decide)]
    rw [hsingle f 0 (by omega), hd7 f hf]
    rw [hmul f 3 (by omega), hmul f 2 (by omega), hmul f 1 (by omega),
        hmul f 5 (by omega), hmul f 4 (by omega), hmul f 3 (by omega),
        hmul f 2 (by omega), hmul f 1 (by omega), hadd]
    exact congrArg (evalSym L 7 f) (by decide)
  -- a4: t2 t3 t5 f -> 0
  · intro f hf
    rw [mulVar_comm 3 5, mulVar_comm 2 5, mulVar_comm 2 3]
    change XOpPow 3 (applyMon L 22 f) = tpZero
    rw [hsingle f 22 (by omega), eval_baseX3 hf _ (by decide) (by decide) (by decide), ← evalSym_zero L 7 f]
    exact congrArg (evalSym L 7 f) (by decide)
  -- a5: t2 t3 t5 t6 f -> 0
  · intro f hf
    rw [mulVar_comm 5 6, mulVar_comm 3 6, mulVar_comm 3 5, mulVar_comm 2 6, mulVar_comm 2 5, mulVar_comm 2 3]
    change XOpPow 3 (applyMon L 54 f) = tpZero
    rw [hsingle f 54 (by omega), eval_baseX3 hf _ (by decide) (by decide) (by decide), ← evalSym_zero L 7 f]
    exact congrArg (evalSym L 7 f) (by decide)
  -- b0: f -> t5 v8 f
  · intro f hf
    change XOpPow 5 (applyMon L 0 f) = L.op 4 (vOp 8 f)
    rw [hsingle f 0 (by omega), eval_baseX5 hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hv8 f hf, hmul f 4 (by omega)]
    exact congrArg (evalSym L 7 f) (by decide)
  -- b1: t4 f -> 0
  · intro f hf
    change XOpPow 5 (applyMon L 8 f) = tpZero
    rw [hsingle f 8 (by omega), eval_baseX5 hf _ (by decide) (by decide) (by decide) (by decide) (by decide), ← evalSym_zero L 7 f]
    exact congrArg (evalSym L 7 f) (by decide)
  -- b2: t4 t5 f -> t5 v7 f
  · intro f hf
    rw [mulVar_comm 4 5]
    change XOpPow 5 (applyMon L 24 f) = L.op 4 (vOp 7 f)
    rw [hsingle f 24 (by omega), eval_baseX5 hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hv7 f hf, hmul f 4 (by omega)]
    exact congrArg (evalSym L 7 f) (by decide)
  -- b3: t4 t6 f -> 0
  · intro f hf
    rw [mulVar_comm 4 6]
    change XOpPow 5 (applyMon L 40 f) = tpZero
    rw [hsingle f 40 (by omega), eval_baseX5 hf _ (by decide) (by decide) (by decide) (by decide) (by decide), ← evalSym_zero L 7 f]
    exact congrArg (evalSym L 7 f) (by decide)
  -- b4: t4 t5 t6 f -> f + t5 t6 d7 f
  · intro f hf
    rw [mulVar_comm 5 6, mulVar_comm 4 6, mulVar_comm 4 5]
    change XOpPow 5 (applyMon L 56 f) = tpAdd (applyMon L 0 f) (L.op 4 (L.op 5 (deriv 7 f)))
    rw [hsingle f 56 (by omega), eval_baseX5 hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hsingle f 0 (by omega), hd7 f hf, hmul f 5 (by omega), hmul f 4 (by omega), hadd]
    exact congrArg (evalSym L 7 f) (by decide)
  -- b5: t2 t3 f -> 0
  · intro f hf
    rw [mulVar_comm 2 3]
    change XOpPow 5 (applyMon L 6 f) = tpZero
    rw [hsingle f 6 (by omega), eval_baseX5 hf _ (by decide) (by decide) (by decide) (by decide) (by decide), ← evalSym_zero L 7 f]
    exact congrArg (evalSym L 7 f) (by decide)
  -- b6: t2 t3 t4 f -> t4 v7 f + t2 t3 t4 t5 v8 f
  · intro f hf
    rw [mulVar_comm 3 4, mulVar_comm 2 4, mulVar_comm 2 3]
    change XOpPow 5 (applyMon L 14 f) =
      tpAdd (L.op 3 (vOp 7 f)) (L.op 1 (L.op 2 (L.op 3 (L.op 4 (vOp 8 f)))))
    rw [hsingle f 14 (by omega), eval_baseX5 hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hv7 f hf, hv8 f hf, hmul f 3 (by omega), hmul f 4 (by omega), hmul f 3 (by omega),
        hmul f 2 (by omega), hmul f 1 (by omega), hadd]
    exact congrArg (evalSym L 7 f) (by decide)
  -- b7: t2 t3 t5 f -> 0
  · intro f hf
    rw [mulVar_comm 3 5, mulVar_comm 2 5, mulVar_comm 2 3]
    change XOpPow 5 (applyMon L 22 f) = tpZero
    rw [hsingle f 22 (by omega), eval_baseX5 hf _ (by decide) (by decide) (by decide) (by decide) (by decide), ← evalSym_zero L 7 f]
    exact congrArg (evalSym L 7 f) (by decide)
  -- b8: t2 t3 t4 t5 f -> t2 t3 t5 v7 f + t4 t5 v7 f
  · intro f hf
    have hlhs : mulVar 2 (mulVar 3 (mulVar 4 (mulVar 5 f))) = applyMon L 30 f := by
      rw [mulVar_comm 4 5, mulVar_comm 3 5, mulVar_comm 3 4, mulVar_comm 2 5, mulVar_comm 2 4, mulVar_comm 2 3]; rfl
    rw [hlhs]
    change XOpPow 5 (applyMon L 30 f) =
      tpAdd (L.op 1 (L.op 2 (L.op 4 (vOp 7 f)))) (L.op 3 (L.op 4 (vOp 7 f)))
    rw [hsingle f 30 (by omega), eval_baseX5 hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hv7 f hf]
    simp only [hmul f 1 (by omega), hmul f 2 (by omega), hmul f 3 (by omega), hmul f 4 (by omega), hadd]
    exact congrArg (evalSym L 7 f) (by decide)
  -- b9: t2 t3 t5 t6 f -> 0
  · intro f hf
    have hlhs : mulVar 2 (mulVar 3 (mulVar 5 (mulVar 6 f))) = applyMon L 54 f := by
      rw [mulVar_comm 5 6, mulVar_comm 3 6, mulVar_comm 3 5, mulVar_comm 2 6, mulVar_comm 2 5, mulVar_comm 2 3]; rfl
    rw [hlhs]
    change XOpPow 5 (applyMon L 54 f) = tpZero
    rw [hsingle f 54 (by omega), eval_baseX5 hf _ (by decide) (by decide) (by decide) (by decide) (by decide), ← evalSym_zero L 7 f]
    exact congrArg (evalSym L 7 f) (by decide)
  -- b10: t2 t3 t4 t5 t6 f -> t2 t3 f + (t2 t3 t5 t6 d7 f + t4 t5 t6 d7 f)
  · intro f hf
    have hlhs : mulVar 2 (mulVar 3 (mulVar 4 (mulVar 5 (mulVar 6 f)))) = applyMon L 62 f := by
      rw [mulVar_comm 5 6, mulVar_comm 4 6, mulVar_comm 4 5, mulVar_comm 3 6, mulVar_comm 3 5,
          mulVar_comm 3 4, mulVar_comm 2 6, mulVar_comm 2 5, mulVar_comm 2 4, mulVar_comm 2 3]; rfl
    rw [hlhs]
    change XOpPow 5 (applyMon L 62 f) =
      tpAdd (L.op 1 (L.op 2 (applyMon L 0 f)))
        (tpAdd (L.op 1 (L.op 2 (L.op 4 (L.op 5 (deriv 7 f)))))
               (L.op 3 (L.op 4 (L.op 5 (deriv 7 f)))))
    rw [hsingle f 62 (by omega), eval_baseX5 hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hsingle f 0 (by omega), hd7 f hf]
    simp only [hmul f 1 (by omega), hmul f 2 (by omega), hmul f 3 (by omega),
               hmul f 4 (by omega), hmul f 5 (by omega), hadd]
    exact congrArg (evalSym L 7 f) (by decide)

/-! ### Part 6B: Inductive Step IndProp K k -> IndProp K (k + 1) -/

def indLocalOps (K : Type) [CharTwoRing K] (m : Nat) : LocalOps K where
  op := fun b => match b with
    | 0 => fun g => mulVar (m - 2) (mulVar (m - 1) g)
    | 1 => mulVar m
    | 2 => mulVar (m + 1)
    | 3 => mulVar (m + 2)
    | 4 => mulVar (m + 3)
    | 5 => mulVar (m + 4)
    | _ => mulVar (m + 5)
  op_add := fun b f g => by
    match b with
    | 0 => simp only [mulVar_add]
    | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact mulVar_add _ f g
  op_zero := fun b => by
    match b with
    | 0 => simp only [mulVar_zero]
    | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact mulVar_zero _
  op_comm := fun b₁ b₂ f => by
    match b₁, b₂ with
    | 0, 0 => rfl
    | 0, 1 => simp only []; rw [mulVar_comm (m - 1) m, mulVar_comm (m - 2) m]
    | 0, 2 => simp only []; rw [mulVar_comm (m - 1) (m + 1), mulVar_comm (m - 2) (m + 1)]
    | 0, 3 => simp only []; rw [mulVar_comm (m - 1) (m + 2), mulVar_comm (m - 2) (m + 2)]
    | 0, 4 => simp only []; rw [mulVar_comm (m - 1) (m + 3), mulVar_comm (m - 2) (m + 3)]
    | 0, 5 => simp only []; rw [mulVar_comm (m - 1) (m + 4), mulVar_comm (m - 2) (m + 4)]
    | 0, _ + 6 => simp only []; rw [mulVar_comm (m - 1) (m + 5), mulVar_comm (m - 2) (m + 5)]
    | 1, 0 => simp only []; rw [mulVar_comm m (m - 2), mulVar_comm m (m - 1)]
    | 2, 0 => simp only []; rw [mulVar_comm (m + 1) (m - 2), mulVar_comm (m + 1) (m - 1)]
    | 3, 0 => simp only []; rw [mulVar_comm (m + 2) (m - 2), mulVar_comm (m + 2) (m - 1)]
    | 4, 0 => simp only []; rw [mulVar_comm (m + 3) (m - 2), mulVar_comm (m + 3) (m - 1)]
    | 5, 0 => simp only []; rw [mulVar_comm (m + 4) (m - 2), mulVar_comm (m + 4) (m - 1)]
    | _ + 6, 0 => simp only []; rw [mulVar_comm (m + 5) (m - 2), mulVar_comm (m + 5) (m - 1)]
    | 1, 1 | 1, 2 | 1, 3 | 1, 4 | 1, 5 | 1, _ + 6
    | 2, 1 | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 2, _ + 6
    | 3, 1 | 3, 2 | 3, 3 | 3, 4 | 3, 5 | 3, _ + 6
    | 4, 1 | 4, 2 | 4, 3 | 4, 4 | 4, 5 | 4, _ + 6
    | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 | 5, _ + 6
    | _ + 6, 1 | _ + 6, 2 | _ + 6, 3 | _ + 6, 4 | _ + 6, 5 | _ + 6, _ + 6 =>
      exact mulVar_comm _ _ f
  op_self := fun b _ f => by
    match b with
    | 0 =>
      simp only []
      rw [mulVar_comm (m - 1) (m - 2), mulVar_self (m - 2)]
    | 1 | 2 | 3 | 4 | 5 | _ + 6 => exact mulVar_self _ f

def indV6 (e : SymExpr) : SymExpr := symAdd (symD e) (symMulBit 6 (symV e))
def indV5 (e : SymExpr) : SymExpr := symAdd (symDBit 6 e) (symMulBit 5 (indV6 e))
def indV4 (e : SymExpr) : SymExpr := symAdd (symDBit 5 e) (symMulBit 4 (indV5 e))
def indV3 (e : SymExpr) : SymExpr := symAdd (symDBit 4 e) (symMulBit 3 (indV4 e))

def allowedAkMask : Nat := 0x70617061706170617061706170617061
def allowedBkMask : Nat := 0xE4EFE4EFE4EFE4EFE4EFE4EFE4EFE4EF

def symMaskSubset (e : SymExpr) (M : Nat) : Bool :=
  (e.c_id &&& M == e.c_id) && (e.c_d &&& M == e.c_d) &&
  (e.c_v &&& M == e.c_v) && (e.c_dv &&& M == e.c_dv) &&
  (e.c_w &&& M == e.c_w) && (e.c_vv &&& M == e.c_vv)

def indAk (e : SymExpr) : SymExpr :=
  let f0 := symExtractBlk 0 e
  let f6 := symExtractBlk 6 e
  let f12 := symExtractBlk 12 e
  let f14 := symExtractBlk 14 e
  let r0 := symAdd (symMulBit 1 (indV3 f0)) (symMulBit 0 (symMulBit 1 (symMulBit 2 (indV4 f0))))
  let r6 := symMulBit 0 (symMulBit 1 (symMulBit 2 (indV3 f6)))
  let d12 := symDBit 4 f12
  let r12 := symAdd (symMulBit 0 f12) (symAdd (symMulBit 0 (symMulBit 2 (symMulBit 3 d12))) (symMulBit 1 (symMulBit 2 (symMulBit 3 d12))))
  let d14 := symDBit 4 f14
  let r14 := symAdd (symMulBit 0 (symMulBit 1 f14)) (symMulBit 0 (symMulBit 1 (symMulBit 2 (symMulBit 3 d14))))
  symAdd r0 (symAdd r6 (symAdd r12 r14))

def indBk (e : SymExpr) : SymExpr :=
  let f0 := symExtractBlk 0 e
  let f6 := symExtractBlk 6 e
  let f14 := symExtractBlk 14 e
  let f3 := symExtractBlk 3 e
  let f7 := symExtractBlk 7 e
  let f15 := symExtractBlk 15 e
  let r0 := symMulBit 2 (indV4 f0)
  let r6 := symMulBit 2 (indV3 f6)
  let r14 := symAdd f14 (symMulBit 2 (symMulBit 3 (symDBit 4 f14)))
  let r3 := symAdd (symMulBit 1 (indV3 f3)) (symMulBit 0 (symMulBit 1 (symMulBit 2 (indV4 f3))))
  let v7 := indV3 f7
  let r7 := symAdd (symMulBit 0 (symMulBit 2 v7)) (symMulBit 1 (symMulBit 2 v7))
  let d15 := symDBit 4 f15
  let r15 := symAdd (symMulBit 0 f15) (symAdd (symMulBit 0 (symMulBit 2 (symMulBit 3 d15))) (symMulBit 1 (symMulBit 2 (symMulBit 3 d15))))
  symAdd r0 (symAdd r6 (symAdd r14 (symAdd r3 (symAdd r7 r15))))

def indAk_ok (e : SymExpr) : Bool :=
  symMaskSubset e allowedAkMask &&
  symV7_ok (symExtractBlk 0 e) &&
  symV7_ok (symExtractBlk 6 e)

def indBk_ok (e : SymExpr) : Bool :=
  symMaskSubset e allowedBkMask &&
  symV7_ok (symExtractBlk 0 e) &&
  symV7_ok (symExtractBlk 6 e) &&
  symV7_ok (symExtractBlk 3 e) &&
  symV7_ok (symExtractBlk 7 e)

theorem eval_indV6 {m : Nat} (hm : 4 ≤ m) {f : TruncPoly K} (_hf : NoVarsBelow (m + 6) f)
    (e : SymExpr) (hok : symV7_ok e = true) :
    vOp (m + 6) (evalSym (indLocalOps K m) (m + 6) f e) =
    evalSym (indLocalOps K m) (m + 6) f (indV6 e) := by
  unfold symV7_ok at hok
  have hdv : e.c_dv = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).1).1
  have hw  : e.c_w = 0  := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hok).1).2
  have hvv : e.c_vv = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hok).2
  rw [vOp_rec (by omega)]
  have hcommD : ∀ b, b < 7 → ∀ g : TruncPoly K,
      deriv (m + 6) ((indLocalOps K m).op b g) = (indLocalOps K m).op b (deriv (m + 6) g) := by
    intro b hb g
    match b with
    | 0 => simp only [indLocalOps]; rw [deriv_mulVar_ne (by omega), deriv_mulVar_ne (by omega)]
    | 1 | 2 | 3 | 4 | 5 | 6 => exact deriv_mulVar_ne (by omega) g
    | _ + 7 => omega
  have hcommV : ∀ b, b < 7 → ∀ g : TruncPoly K,
      vOp (m + 7) ((indLocalOps K m).op b g) = (indLocalOps K m).op b (vOp (m + 7) g) := by
    intro b hb g
    match b with
    | 0 => simp only [indLocalOps]; rw [vOp_mulVar_below (by omega) (by omega), vOp_mulVar_below (by omega) (by omega)]
    | 1 | 2 | 3 | 4 | 5 | 6 => exact vOp_mulVar_below (by omega) (by omega) g
    | _ + 7 => omega
  rw [evalSym_D (indLocalOps K m) (m + 6) f hcommD e hw hvv]
  have hm6 : m + 6 - 1 = m + 5 := by omega
  rw [hm6, evalSym_V (indLocalOps K m) (by omega) f hcommV e hdv hw hvv]
  change tpAdd (evalSym (indLocalOps K m) (m + 6) f (symD e))
               ((indLocalOps K m).op 6 (evalSym (indLocalOps K m) (m + 6) f (symV e))) = _
  rw [evalSym_mulBit (indLocalOps K m) (m + 6) f (by omega), ← evalSym_add]; rfl

theorem eval_ind_dBit {m : Nat} (hm : 4 ≤ m) {f : TruncPoly K} (hf : NoVarsBelow (m + 6) f)
    {b : Nat} (hb1 : 4 ≤ b) (hb2 : b < 7) (e : SymExpr) :
    deriv (m + b - 1) (evalSym (indLocalOps K m) (m + 6) f e) =
    evalSym (indLocalOps K m) (m + 6) f (symDBit b e) := by
  have h_op_b : ∀ g : TruncPoly K, (indLocalOps K m).op b g = mulVar (m + b - 1) g := by
    intro g
    match b with
    | 4 | 5 | 6 => simp only [indLocalOps]; congr 1
    | 0 | 1 | 2 | 3 | _ + 7 => omega
  have h_comm : ∀ b', b' < 7 → b' ≠ b → ∀ g : TruncPoly K,
      deriv (m + b - 1) ((indLocalOps K m).op b' g) = (indLocalOps K m).op b' (deriv (m + b - 1) g) := by
    intro b' hb' hne g
    match b, b' with
    | 4, 4 | 5, 5 | 6, 6 => exact absurd rfl hne
    | 0, _ | 1, _ | 2, _ | 3, _ | _ + 7, _ => omega
    | _, _ + 7 => omega
    | 4, 0 | 5, 0 | 6, 0 =>
      simp only [indLocalOps]; rw [deriv_mulVar_ne (by omega), deriv_mulVar_ne (by omega)]
    | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6
    | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6
    | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 => exact deriv_mulVar_ne (by omega) g
  have h_nv : ∀ b', b' < 7 → b' ≠ b → ∀ g : TruncPoly K,
      NoVar (m + b - 1) g → NoVar (m + b - 1) ((indLocalOps K m).op b' g) := by
    intro b' hb' hne g hg
    match b, b' with
    | 4, 4 | 5, 5 | 6, 6 => exact absurd rfl hne
    | 0, _ | 1, _ | 2, _ | 3, _ | _ + 7, _ => omega
    | _, _ + 7 => omega
    | 4, 0 | 5, 0 | 6, 0 =>
      simp only [indLocalOps]; exact noVar_mulVar (by omega) (noVar_mulVar (by omega) hg)
    | 4, 1 | 4, 2 | 4, 3 | 4, 5 | 4, 6
    | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 6
    | 6, 1 | 6, 2 | 6, 3 | 6, 4 | 6, 5 => exact noVar_mulVar (by omega) hg
  have hf_nv : NoVar (m + b - 1) f := hf (m + b - 1) (by omega)
  have hv1 : NoVar (m + b - 1) (vOp (m + 6 + 1) f) := noVar_vOp (by omega) (by omega) hf_nv
  have hv2 : NoVar (m + b - 1) (vOp (m + 6 + 2) f) := noVar_vOp (by omega) (by omega) hf_nv
  have hvv : NoVar (m + b - 1) (vOp (m + 6 + 1) (vOp (m + 6 + 1) f)) := noVar_vOp (by omega) (by omega) hv1
  exact evalSym_dBit (indLocalOps K m) (m + 6) f hb2 h_op_b h_comm h_nv hf_nv hv1 hv2 hvv e

theorem eval_indV5 {m : Nat} (hm : 4 ≤ m) {f : TruncPoly K} (hf : NoVarsBelow (m + 6) f)
    (e : SymExpr) (hok : symV7_ok e = true) :
    vOp (m + 5) (evalSym (indLocalOps K m) (m + 6) f e) =
    evalSym (indLocalOps K m) (m + 6) f (indV5 e) := by
  rw [vOp_rec (by omega)]
  have h5 : m + 5 = m + 6 - 1 := by omega
  have h4 : m + 5 - 1 = m + 4 := by omega
  rw [h4]
  have hd := eval_ind_dBit hm hf (b := 6) (by omega) (by omega) e
  rw [← h5] at hd; rw [hd, eval_indV6 hm hf e hok]
  change tpAdd _ ((indLocalOps K m).op 5 _) = _
  rw [evalSym_mulBit (indLocalOps K m) (m + 6) f (by omega), ← evalSym_add]; rfl

theorem eval_indV4 {m : Nat} (hm : 4 ≤ m) {f : TruncPoly K} (hf : NoVarsBelow (m + 6) f)
    (e : SymExpr) (hok : symV7_ok e = true) :
    vOp (m + 4) (evalSym (indLocalOps K m) (m + 6) f e) =
    evalSym (indLocalOps K m) (m + 6) f (indV4 e) := by
  rw [vOp_rec (by omega)]
  have h4 : m + 4 = m + 5 - 1 := by omega
  have h3 : m + 4 - 1 = m + 3 := by omega
  rw [h3]
  have hd := eval_ind_dBit hm hf (b := 5) (by omega) (by omega) e
  rw [← h4] at hd; rw [hd, eval_indV5 hm hf e hok]
  change tpAdd _ ((indLocalOps K m).op 4 _) = _
  rw [evalSym_mulBit (indLocalOps K m) (m + 6) f (by omega), ← evalSym_add]; rfl

theorem eval_indV3 {m : Nat} (hm : 4 ≤ m) {f : TruncPoly K} (hf : NoVarsBelow (m + 6) f)
    (e : SymExpr) (hok : symV7_ok e = true) :
    vOp (m + 3) (evalSym (indLocalOps K m) (m + 6) f e) =
    evalSym (indLocalOps K m) (m + 6) f (indV3 e) := by
  rw [vOp_rec (by omega)]
  have h3 : m + 3 = m + 4 - 1 := by omega
  have h2 : m + 3 - 1 = m + 2 := by omega
  rw [h2]
  have hd := eval_ind_dBit hm hf (b := 4) (by omega) (by omega) e
  rw [← h3] at hd; rw [hd, eval_indV4 hm hf e hok]
  change tpAdd _ ((indLocalOps K m).op 3 _) = _
  rw [evalSym_mulBit (indLocalOps K m) (m + 6) f (by omega), ← evalSym_add]; rfl

theorem evalSym_extract_noVarsBelow {m : Nat} (hm : 4 ≤ m) {f : TruncPoly K}
    (hf : NoVarsBelow (m + 6) f) (blk : Nat) (e : SymExpr) :
    NoVarsBelow (m + 3) (evalSym (indLocalOps K m) (m + 6) f (symExtractBlk blk e)) := by
  have hmask : ∀ (c : Nat) (g : TruncPoly K), NoVarsBelow (m + 3) g →
      NoVarsBelow (m + 3) (evalMask (indLocalOps K m) (maskExtractBlk blk c) g) := by
    intro c g hg j hj
    have hmon : ∀ mask, mask &&& 15 = 0 → ∀ n, n ≤ 7 →
        NoVar j (applyMonAux (indLocalOps K m) mask n g) := by
      intro mask h0 n hn
      induction n with
      | zero => exact hg j hj
      | succ n ih =>
        simp only [applyMonAux]
        by_cases hn4 : n < 4
        · have hf_bit : Nat.testBit mask n = false := by
            have h := congrArg (fun x => Nat.testBit x n) h0
            rw [Nat.testBit_and, Nat.zero_testBit] at h
            have h15 : Nat.testBit 15 n = true := by
              have : ∀ n' : Fin 4, Nat.testBit 15 n'.val = true := by decide
              exact this ⟨n, hn4⟩
            rw [h15, Bool.and_true] at h; exact h
          rw [hf_bit]; exact ih (by omega)
        · cases Nat.testBit mask n
          · exact ih (by omega)
          · match n with
            | 4 | 5 | 6 => exact noVar_mulVar (by omega) (ih (by omega))
            | 0 | 1 | 2 | 3 | _ + 7 => omega
    unfold evalMask
    have hsum : ∀ N, N ≤ 128 →
        NoVar j (tpSum N (fun s => if Nat.testBit (maskExtractBlk blk c) s then applyMon (indLocalOps K m) s g else tpZero)) := by
      intro N hN
      induction N with
      | zero => intro s _; rfl
      | succ N ih =>
        intro s hs
        simp only [tpSum, tpAdd]
        rw [ih (by omega) s hs, kZero_add]
        cases hcN : Nat.testBit (maskExtractBlk blk c) N
        · rfl
        · unfold maskExtractBlk at hcN
          rw [Nat.testBit_and, testBit_blk0Mask ⟨N, by omega⟩] at hcN
          have h0 : N &&& 15 = 0 := of_decide_eq_true (Bool.and_eq_true_iff.mp hcN).2
          exact hmon N h0 7 (Nat.le_refl 7) s hs
    exact hsum 128 (Nat.le_refl 128)
  have hf3 : NoVarsBelow (m + 3) f := noVarsBelow_mono (by omega) hf
  have hv1 : NoVarsBelow (m + 3) (vOp (m + 6 + 1) f) := noVarsBelow_vOp (by omega) (by omega) hf3
  have hv2 : NoVarsBelow (m + 3) (vOp (m + 6 + 2) f) := noVarsBelow_vOp (by omega) (by omega) hf3
  have hvv : NoVarsBelow (m + 3) (vOp (m + 6 + 1) (vOp (m + 6 + 1) f)) := noVarsBelow_vOp (by omega) (by omega) hv1
  unfold evalSym symExtractBlk
  exact noVarsBelow_add (hmask _ f hf3)
    (noVarsBelow_add (hmask _ (deriv (m + 6) f) (noVarsBelow_deriv hf3))
      (noVarsBelow_add (hmask _ _ hv1)
        (noVarsBelow_add (hmask _ _ (noVarsBelow_deriv hv1))
          (noVarsBelow_add (hmask _ _ hv2) (hmask _ _ hvv)))))

theorem evalSym_decomp_Ak {m : Nat} {f : TruncPoly K} (e : SymExpr)
    (hsub : symMaskSubset e allowedAkMask = true) :
    evalSym (indLocalOps K m) (m + 6) f e =
    evalSym (indLocalOps K m) (m + 6) f
      (symAdd (symMulBlk 0 (symExtractBlk 0 e))
        (symAdd (symMulBlk 6 (symExtractBlk 6 e))
          (symAdd (symMulBlk 12 (symExtractBlk 12 e))
            (symAdd (symMulBlk 14 (symExtractBlk 14 e))
              (symAdd (symMulBlk 5 (symExtractBlk 5 e))
                      (symMulBlk 13 (symExtractBlk 13 e))))))) := by
  have hmask : ∀ (c : Nat) (g : TruncPoly K), c &&& allowedAkMask = c →
      evalMask (indLocalOps K m) c g =
      evalMask (indLocalOps K m)
        ((symMulBlk 0 ⟨maskExtractBlk 0 c, 0, 0, 0, 0, 0⟩).c_id ^^^
         ((symMulBlk 6 ⟨maskExtractBlk 6 c, 0, 0, 0, 0, 0⟩).c_id ^^^
          ((symMulBlk 12 ⟨maskExtractBlk 12 c, 0, 0, 0, 0, 0⟩).c_id ^^^
           ((symMulBlk 14 ⟨maskExtractBlk 14 c, 0, 0, 0, 0, 0⟩).c_id ^^^
            ((symMulBlk 5 ⟨maskExtractBlk 5 c, 0, 0, 0, 0, 0⟩).c_id ^^^
             (symMulBlk 13 ⟨maskExtractBlk 13 c, 0, 0, 0, 0, 0⟩).c_id))))) g := by
    intro c g hc
    apply evalMask_eq_of_testBit; intro s hs
    simp only [Nat.testBit_xor,
      testBit_mulBlk_extract (blk := 0) (by omega) hs c,
      testBit_mulBlk_extract (blk := 6) (by omega) hs c,
      testBit_mulBlk_extract (blk := 12) (by omega) hs c,
      testBit_mulBlk_extract (blk := 14) (by omega) hs c,
      testBit_mulBlk_extract (blk := 5) (by omega) hs c,
      testBit_mulBlk_extract (blk := 13) (by omega) hs c]
    have hbit := congrArg (fun x => Nat.testBit x s) hc
    rw [Nat.testBit_and] at hbit
    have hallow : ∀ s' : Fin 128,
        Nat.testBit allowedAkMask s'.val =
        (decide (s'.val &&& 15 = 0) || decide (s'.val &&& 15 = 6) ||
         decide (s'.val &&& 15 = 12) || decide (s'.val &&& 15 = 14) ||
         decide (s'.val &&& 15 = 5) || decide (s'.val &&& 15 = 13)) := by decide
    have ha := hallow ⟨s, hs⟩
    have hlt16 : s &&& 15 < 16 := by
      have : ∀ s' : Fin 128, s'.val &&& 15 < 16 := by decide
      exact this ⟨s, hs⟩
    have hmod : s &&& 15 = 0 ∨ s &&& 15 = 1 ∨ s &&& 15 = 2 ∨ s &&& 15 = 3 ∨
                s &&& 15 = 4 ∨ s &&& 15 = 5 ∨ s &&& 15 = 6 ∨ s &&& 15 = 7 ∨
                s &&& 15 = 8 ∨ s &&& 15 = 9 ∨ s &&& 15 = 10 ∨ s &&& 15 = 11 ∨
                s &&& 15 = 12 ∨ s &&& 15 = 13 ∨ s &&& 15 = 14 ∨ s &&& 15 = 15 := by omega
    rcases hmod with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [h] at ha ⊢
      rw [ha] at hbit
      simp_all
  unfold symMaskSubset at hsub; simp only [Bool.and_eq_true, beq_iff_eq] at hsub
  unfold evalSym symAdd symExtractBlk symMulBlk symMulBit
  -- Match each of the 6 fields with hmask!
  have hfld : ∀ (c : Nat),
      (symMulBlk 0 ⟨maskExtractBlk 0 c, 0, 0, 0, 0, 0⟩).c_id = maskExtractBlk 0 c := fun _ => rfl
  -- Direct field-by-field rewrite:
  congr 1
  · exact hmask e.c_id f hsub.1.1.1.1.1
  · congr 1
    · exact hmask e.c_d _ hsub.1.1.1.1.2
    · congr 1
      · exact hmask e.c_v _ hsub.1.1.1.2
      · congr 1
        · exact hmask e.c_dv _ hsub.1.1.2
        · congr 1
          · exact hmask e.c_w _ hsub.1.2
          · exact hmask e.c_vv _ hsub.2

theorem evalSym_decomp_Bk {m : Nat} {f : TruncPoly K} (e : SymExpr)
    (hsub : symMaskSubset e allowedBkMask = true) :
    evalSym (indLocalOps K m) (m + 6) f e =
    evalSym (indLocalOps K m) (m + 6) f
      (symAdd (symMulBlk 0 (symExtractBlk 0 e))
        (symAdd (symMulBlk 2 (symExtractBlk 2 e))
          (symAdd (symMulBlk 6 (symExtractBlk 6 e))
            (symAdd (symMulBlk 10 (symExtractBlk 10 e))
              (symAdd (symMulBlk 14 (symExtractBlk 14 e))
                (symAdd (symMulBlk 1 (symExtractBlk 1 e))
                  (symAdd (symMulBlk 3 (symExtractBlk 3 e))
                    (symAdd (symMulBlk 5 (symExtractBlk 5 e))
                      (symAdd (symMulBlk 7 (symExtractBlk 7 e))
                        (symAdd (symMulBlk 13 (symExtractBlk 13 e))
                                (symMulBlk 15 (symExtractBlk 15 e)))))))))))) := by
  have hmask : ∀ (c : Nat) (g : TruncPoly K), c &&& allowedBkMask = c →
      evalMask (indLocalOps K m) c g =
      evalMask (indLocalOps K m)
        ((symMulBlk 0 ⟨maskExtractBlk 0 c, 0, 0, 0, 0, 0⟩).c_id ^^^
         ((symMulBlk 2 ⟨maskExtractBlk 2 c, 0, 0, 0, 0, 0⟩).c_id ^^^
          ((symMulBlk 6 ⟨maskExtractBlk 6 c, 0, 0, 0, 0, 0⟩).c_id ^^^
           ((symMulBlk 10 ⟨maskExtractBlk 10 c, 0, 0, 0, 0, 0⟩).c_id ^^^
            ((symMulBlk 14 ⟨maskExtractBlk 14 c, 0, 0, 0, 0, 0⟩).c_id ^^^
             ((symMulBlk 1 ⟨maskExtractBlk 1 c, 0, 0, 0, 0, 0⟩).c_id ^^^
              ((symMulBlk 3 ⟨maskExtractBlk 3 c, 0, 0, 0, 0, 0⟩).c_id ^^^
               ((symMulBlk 5 ⟨maskExtractBlk 5 c, 0, 0, 0, 0, 0⟩).c_id ^^^
                ((symMulBlk 7 ⟨maskExtractBlk 7 c, 0, 0, 0, 0, 0⟩).c_id ^^^
                 ((symMulBlk 13 ⟨maskExtractBlk 13 c, 0, 0, 0, 0, 0⟩).c_id ^^^
                  (symMulBlk 15 ⟨maskExtractBlk 15 c, 0, 0, 0, 0, 0⟩).c_id)))))))))) g := by
    intro c g hc
    apply evalMask_eq_of_testBit; intro s hs
    simp only [Nat.testBit_xor,
      testBit_mulBlk_extract (blk := 0) (by omega) hs c,
      testBit_mulBlk_extract (blk := 2) (by omega) hs c,
      testBit_mulBlk_extract (blk := 6) (by omega) hs c,
      testBit_mulBlk_extract (blk := 10) (by omega) hs c,
      testBit_mulBlk_extract (blk := 14) (by omega) hs c,
      testBit_mulBlk_extract (blk := 1) (by omega) hs c,
      testBit_mulBlk_extract (blk := 3) (by omega) hs c,
      testBit_mulBlk_extract (blk := 5) (by omega) hs c,
      testBit_mulBlk_extract (blk := 7) (by omega) hs c,
      testBit_mulBlk_extract (blk := 13) (by omega) hs c,
      testBit_mulBlk_extract (blk := 15) (by omega) hs c]
    have hbit := congrArg (fun x => Nat.testBit x s) hc
    rw [Nat.testBit_and] at hbit
    have hallow : ∀ s' : Fin 128,
        Nat.testBit allowedBkMask s'.val =
        (decide (s'.val &&& 15 = 0) || decide (s'.val &&& 15 = 2) ||
         decide (s'.val &&& 15 = 6) || decide (s'.val &&& 15 = 10) ||
         decide (s'.val &&& 15 = 14) || decide (s'.val &&& 15 = 1) ||
         decide (s'.val &&& 15 = 3) || decide (s'.val &&& 15 = 5) ||
         decide (s'.val &&& 15 = 7) || decide (s'.val &&& 15 = 13) ||
         decide (s'.val &&& 15 = 15)) := by decide
    have ha := hallow ⟨s, hs⟩
    have hlt16 : s &&& 15 < 16 := by
      have : ∀ s' : Fin 128, s'.val &&& 15 < 16 := by decide
      exact this ⟨s, hs⟩
    have hmod : s &&& 15 = 0 ∨ s &&& 15 = 1 ∨ s &&& 15 = 2 ∨ s &&& 15 = 3 ∨
                s &&& 15 = 4 ∨ s &&& 15 = 5 ∨ s &&& 15 = 6 ∨ s &&& 15 = 7 ∨
                s &&& 15 = 8 ∨ s &&& 15 = 9 ∨ s &&& 15 = 10 ∨ s &&& 15 = 11 ∨
                s &&& 15 = 12 ∨ s &&& 15 = 13 ∨ s &&& 15 = 14 ∨ s &&& 15 = 15 := by omega
    rcases hmod with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [h] at ha ⊢
      rw [ha] at hbit
      simp_all
  unfold symMaskSubset at hsub; simp only [Bool.and_eq_true, beq_iff_eq] at hsub
  unfold evalSym symAdd symExtractBlk symMulBlk symMulBit
  congr 1
  · exact hmask e.c_id f hsub.1.1.1.1.1
  · congr 1
    · exact hmask e.c_d _ hsub.1.1.1.1.2
    · congr 1
      · exact hmask e.c_v _ hsub.1.1.1.2
      · congr 1
        · exact hmask e.c_dv _ hsub.1.1.2
        · congr 1
          · exact hmask e.c_w _ hsub.1.2
          · exact hmask e.c_vv _ hsub.2

theorem eval_indAk {k : Nat} (hk : 1 ≤ k) (ih : IndProp K k)
    {f : TruncPoly K} (hf : NoVarsBelow (3 * k + 7) f)
    (e : SymExpr) (hok : indAk_ok e = true) :
    XOpPow (fib (3 * k)) (evalSym (indLocalOps K (3 * k + 1)) (3 * k + 7) f e) =
    evalSym (indLocalOps K (3 * k + 1)) (3 * k + 7) f (indAk e) := by
  let m := 3 * k + 1
  have hm : 4 ≤ m := by omega
  have hm6 : m + 6 = 3 * k + 7 := by omega
  have hm3 : m + 3 = 3 * k + 4 := by omega
  have hm4 : m + 4 = 3 * k + 5 := by omega
  have hm2 : m - 2 = 3 * k - 1 := by omega
  have hm1 : m - 1 = 3 * k := by omega
  have hmp1 : m + 1 = 3 * k + 2 := by omega
  have hmp2 : m + 2 = 3 * k + 3 := by omega
  unfold indAk_ok at hok; simp only [Bool.and_eq_true] at hok
  have hsub := hok.1.1
  have hok0 := hok.1.2
  have hok6 := hok.2
  let L := indLocalOps K m
  change XOpPow (fib (3 * k)) (evalSym L (m + 6) f e) = evalSym L (m + 6) f (indAk e)
  have hf' : NoVarsBelow (m + 6) f := by rw [hm6]; exact hf
  rw [evalSym_decomp_Ak e hsub]
  simp only [evalSym_add, XOpPow_add_poly, evalSym_mulBlk]
  -- Evaluate each of the 6 blocks using ih!
  have hnv : ∀ blk, NoVarsBelow (3 * k + 4) (evalSym L (m + 6) f (symExtractBlk blk e)) :=
    fun blk => by rw [← hm3]; exact evalSym_extract_noVarsBelow hm hf' blk e
  have hmp0 : m = 3 * k + 1 := rfl
  have h0 : XOpPow (fib (3 * k)) (applyMonAux L 0 4 (evalSym L (m + 6) f (symExtractBlk 0 e))) =
      evalSym L (m + 6) f (symAdd (symMulBit 1 (indV3 (symExtractBlk 0 e)))
        (symMulBit 0 (symMulBit 1 (symMulBit 2 (indV4 (symExtractBlk 0 e)))))) := by
    change XOpPow (fib (3 * k)) (evalSym L (m + 6) f (symExtractBlk 0 e)) = _
    rw [ih.a0 _ (hnv 0), ← hm3, ← hm4, eval_indV3 hm hf' _ hok0, eval_indV4 hm hf' _ hok0]
    rw [← hmp1, ← hmp0, ← hm2, ← hm1]
    change tpAdd (L.op 1 (evalSym L (m + 6) f _)) (L.op 0 (L.op 1 (L.op 2 (evalSym L (m + 6) f _)))) = _
    rw [evalSym_mulBit L (m + 6) f (b := 1) (by omega),
        evalSym_mulBit L (m + 6) f (b := 2) (by omega),
        evalSym_mulBit L (m + 6) f (b := 1) (by omega),
        evalSym_mulBit L (m + 6) f (b := 0) (by omega), ← evalSym_add]
  have h6 : XOpPow (fib (3 * k)) (applyMonAux L 6 4 (evalSym L (m + 6) f (symExtractBlk 6 e))) =
      evalSym L (m + 6) f (symMulBit 0 (symMulBit 1 (symMulBit 2 (indV3 (symExtractBlk 6 e))))) := by
    change XOpPow (fib (3 * k)) (mulVar (m + 1) (mulVar m (evalSym L (m + 6) f (symExtractBlk 6 e)))) = _
    rw [mulVar_comm (m + 1) m, hmp1, ih.a1 _ (hnv 6), ← hm3, eval_indV3 hm hf' _ hok6]
    rw [← hmp1, ← hmp0, ← hm2, ← hm1]
    change L.op 0 (L.op 1 (L.op 2 (evalSym L (m + 6) f _))) = _
    rw [evalSym_mulBit L (m + 6) f (b := 2) (by omega),
        evalSym_mulBit L (m + 6) f (b := 1) (by omega),
        evalSym_mulBit L (m + 6) f (b := 0) (by omega)]
  have h12 : XOpPow (fib (3 * k)) (applyMonAux L 12 4 (evalSym L (m + 6) f (symExtractBlk 12 e))) =
      evalSym L (m + 6) f (symAdd (symMulBit 0 (symExtractBlk 12 e))
        (symAdd (symMulBit 0 (symMulBit 2 (symMulBit 3 (symDBit 4 (symExtractBlk 12 e)))))
                (symMulBit 1 (symMulBit 2 (symMulBit 3 (symDBit 4 (symExtractBlk 12 e))))))) := by
    change XOpPow (fib (3 * k)) (mulVar (m + 2) (mulVar (m + 1) (evalSym L (m + 6) f (symExtractBlk 12 e)))) = _
    rw [mulVar_comm (m + 2) (m + 1), hmp1, hmp2, ih.a2 _ (hnv 12)]
    have hd := eval_ind_dBit hm hf' (b := 4) (by omega) (by omega) (symExtractBlk 12 e)
    have hm3' : m + 4 - 1 = 3 * k + 4 := by omega
    rw [hm3'] at hd; rw [hd, ← hmp2, ← hmp1, ← hmp0, ← hm2, ← hm1]
    change tpAdd (L.op 0 (evalSym L (m + 6) f _))
      (tpAdd (L.op 0 (L.op 2 (L.op 3 (evalSym L (m + 6) f _))))
             (L.op 1 (L.op 2 (L.op 3 (evalSym L (m + 6) f _))))) = _
    rw [evalSym_mulBit L (m + 6) f (b := 0) (by omega),
        evalSym_mulBit L (m + 6) f (b := 3) (by omega),
        evalSym_mulBit L (m + 6) f (b := 2) (by omega),
        evalSym_mulBit L (m + 6) f (b := 0) (by omega),
        evalSym_mulBit L (m + 6) f (b := 1) (by omega), ← evalSym_add, ← evalSym_add]
  have h14 : XOpPow (fib (3 * k)) (applyMonAux L 14 4 (evalSym L (m + 6) f (symExtractBlk 14 e))) =
      evalSym L (m + 6) f (symAdd (symMulBit 0 (symMulBit 1 (symExtractBlk 14 e)))
        (symMulBit 0 (symMulBit 1 (symMulBit 2 (symMulBit 3 (symDBit 4 (symExtractBlk 14 e))))))) := by
    change XOpPow (fib (3 * k)) (mulVar (m + 2) (mulVar (m + 1) (mulVar m (evalSym L (m + 6) f (symExtractBlk 14 e))))) = _
    rw [mulVar_comm (m + 1) m, mulVar_comm (m + 2) m, mulVar_comm (m + 2) (m + 1), hmp1, hmp2, ih.a3 _ (hnv 14)]
    have hd := eval_ind_dBit hm hf' (b := 4) (by omega) (by omega) (symExtractBlk 14 e)
    have hm3' : m + 4 - 1 = 3 * k + 4 := by omega
    rw [hm3'] at hd; rw [hd, ← hmp2, ← hmp1, ← hmp0, ← hm2, ← hm1]
    change tpAdd (L.op 0 (L.op 1 (evalSym L (m + 6) f _)))
                 (L.op 0 (L.op 1 (L.op 2 (L.op 3 (evalSym L (m + 6) f _))))) = _
    rw [evalSym_mulBit L (m + 6) f (b := 1) (by omega),
        evalSym_mulBit L (m + 6) f (b := 0) (by omega),
        evalSym_mulBit L (m + 6) f (b := 3) (by omega),
        evalSym_mulBit L (m + 6) f (b := 2) (by omega),
        evalSym_mulBit L (m + 6) f (b := 1) (by omega),
        evalSym_mulBit L (m + 6) f (b := 0) (by omega), ← evalSym_add]
  have h5 : XOpPow (fib (3 * k)) (applyMonAux L 5 4 (evalSym L (m + 6) f (symExtractBlk 5 e))) = tpZero := by
    change XOpPow (fib (3 * k)) (mulVar (m + 1) (mulVar (m - 2) (mulVar (m - 1) (evalSym L (m + 6) f (symExtractBlk 5 e))))) = _
    rw [mulVar_comm (m + 1) (m - 2), mulVar_comm (m + 1) (m - 1), hm2, hm1, hmp1]
    exact ih.a4 _ (hnv 5)
  have h13 : XOpPow (fib (3 * k)) (applyMonAux L 13 4 (evalSym L (m + 6) f (symExtractBlk 13 e))) = tpZero := by
    change XOpPow (fib (3 * k)) (mulVar (m + 2) (mulVar (m + 1) (mulVar (m - 2) (mulVar (m - 1) (evalSym L (m + 6) f (symExtractBlk 13 e)))))) = _
    rw [mulVar_comm (m + 1) (m - 2), mulVar_comm (m + 1) (m - 1),
        mulVar_comm (m + 2) (m - 2), mulVar_comm (m + 2) (m - 1), mulVar_comm (m + 2) (m + 1),
        hm2, hm1, hmp1, hmp2]
    exact ih.a5 _ (hnv 13)
  rw [h0, h6, h12, h14, h5, h13, tpAdd_zero, tpAdd_zero]
  unfold indAk
  simp only [evalSym_add]

theorem eval_indBk {k : Nat} (hk : 1 ≤ k) (ih : IndProp K k)
    {f : TruncPoly K} (hf : NoVarsBelow (3 * k + 7) f)
    (e : SymExpr) (hok : indBk_ok e = true) :
    XOpPow (fib (3 * k + 1)) (evalSym (indLocalOps K (3 * k + 1)) (3 * k + 7) f e) =
    evalSym (indLocalOps K (3 * k + 1)) (3 * k + 7) f (indBk e) := by
  let m := 3 * k + 1
  have hm : 4 ≤ m := by omega
  have hm6 : m + 6 = 3 * k + 7 := by omega
  have hm3 : m + 3 = 3 * k + 4 := by omega
  have hm4 : m + 4 = 3 * k + 5 := by omega
  have hm2 : m - 2 = 3 * k - 1 := by omega
  have hm1 : m - 1 = 3 * k := by omega
  have hmp1 : m + 1 = 3 * k + 2 := by omega
  have hmp2 : m + 2 = 3 * k + 3 := by omega
  unfold indBk_ok at hok; simp only [Bool.and_eq_true] at hok
  have hsub := hok.1.1.1.1
  have hok0 := hok.1.1.1.2
  have hok6 := hok.1.1.2
  have hok3 := hok.1.2
  have hok7 := hok.2
  let L := indLocalOps K m
  change XOpPow (fib (3 * k + 1)) (evalSym L (m + 6) f e) = evalSym L (m + 6) f (indBk e)
  have hf' : NoVarsBelow (m + 6) f := by rw [hm6]; exact hf
  rw [evalSym_decomp_Bk e hsub]
  simp only [evalSym_add, XOpPow_add_poly, evalSym_mulBlk]
  have hnv : ∀ blk, NoVarsBelow (3 * k + 4) (evalSym L (m + 6) f (symExtractBlk blk e)) :=
    fun blk => by rw [← hm3]; exact evalSym_extract_noVarsBelow hm hf' blk e
  have h0 : XOpPow (fib (3 * k + 1)) (applyMonAux L 0 4 (evalSym L (m + 6) f (symExtractBlk 0 e))) =
      evalSym L (m + 6) f (symMulBit 2 (indV4 (symExtractBlk 0 e))) := by
    change XOpPow (fib (3 * k + 1)) (evalSym L (m + 6) f (symExtractBlk 0 e)) = _
    rw [ih.b0 _ (hnv 0), ← hm4, eval_indV4 hm hf' _ hok0, ← hmp1]
    change L.op 2 _ = _; rw [evalSym_mulBit L (m + 6) f (by omega)]
  have h2 : XOpPow (fib (3 * k + 1)) (applyMonAux L 2 4 (evalSym L (m + 6) f (symExtractBlk 2 e))) = tpZero :=
    ih.b1 _ (hnv 2)
  have h6 : XOpPow (fib (3 * k + 1)) (applyMonAux L 6 4 (evalSym L (m + 6) f (symExtractBlk 6 e))) =
      evalSym L (m + 6) f (symMulBit 2 (indV3 (symExtractBlk 6 e))) := by
    change XOpPow (fib (3 * k + 1)) (mulVar (m + 1) (mulVar m (evalSym L (m + 6) f (symExtractBlk 6 e)))) = _
    rw [mulVar_comm (m + 1) m, hmp1, ih.b2 _ (hnv 6), ← hm3, eval_indV3 hm hf' _ hok6, ← hmp1]
    change L.op 2 _ = _; rw [evalSym_mulBit L (m + 6) f (by omega)]
  have h10 : XOpPow (fib (3 * k + 1)) (applyMonAux L 10 4 (evalSym L (m + 6) f (symExtractBlk 10 e))) = tpZero := by
    change XOpPow (fib (3 * k + 1)) (mulVar (m + 2) (mulVar m (evalSym L (m + 6) f (symExtractBlk 10 e)))) = _
    rw [mulVar_comm (m + 2) m, hmp2]; exact ih.b3 _ (hnv 10)
  have h14 : XOpPow (fib (3 * k + 1)) (applyMonAux L 14 4 (evalSym L (m + 6) f (symExtractBlk 14 e))) =
      evalSym L (m + 6) f (symAdd (symExtractBlk 14 e) (symMulBit 2 (symMulBit 3 (symDBit 4 (symExtractBlk 14 e))))) := by
    change XOpPow (fib (3 * k + 1)) (mulVar (m + 2) (mulVar (m + 1) (mulVar m (evalSym L (m + 6) f (symExtractBlk 14 e))))) = _
    rw [mulVar_comm (m + 1) m, mulVar_comm (m + 2) m, mulVar_comm (m + 2) (m + 1), hmp1, hmp2, ih.b4 _ (hnv 14)]
    have hd := eval_ind_dBit hm hf' (b := 4) (by omega) (by omega) (symExtractBlk 14 e)
    have hm3' : m + 4 - 1 = 3 * k + 4 := by omega
    rw [hm3'] at hd; rw [hd, ← hmp2, ← hmp1]
    change tpAdd _ (L.op 2 (L.op 3 (evalSym L (m + 6) f _))) = _
    rw [evalSym_mulBit L (m + 6) f (b := 3) (by omega),
        evalSym_mulBit L (m + 6) f (b := 2) (by omega), ← evalSym_add]
  have hmp0 : m = 3 * k + 1 := rfl
  have h1 : XOpPow (fib (3 * k + 1)) (applyMonAux L 1 4 (evalSym L (m + 6) f (symExtractBlk 1 e))) = tpZero := by
    change XOpPow (fib (3 * k + 1)) (mulVar (m - 2) (mulVar (m - 1) (evalSym L (m + 6) f (symExtractBlk 1 e)))) = _
    rw [hm2, hm1]; exact ih.b5 _ (hnv 1)
  have h3 : XOpPow (fib (3 * k + 1)) (applyMonAux L 3 4 (evalSym L (m + 6) f (symExtractBlk 3 e))) =
      evalSym L (m + 6) f (symAdd (symMulBit 1 (indV3 (symExtractBlk 3 e)))
        (symMulBit 0 (symMulBit 1 (symMulBit 2 (indV4 (symExtractBlk 3 e)))))) := by
    change XOpPow (fib (3 * k + 1)) (mulVar m (mulVar (m - 2) (mulVar (m - 1) (evalSym L (m + 6) f (symExtractBlk 3 e))))) = _
    rw [mulVar_comm m (m - 2), mulVar_comm m (m - 1), hm2, hm1, ih.b6 _ (hnv 3),
        ← hm3, ← hm4, eval_indV3 hm hf' _ hok3, eval_indV4 hm hf' _ hok3, ← hmp1, ← hmp0, ← hm2, ← hm1]
    change tpAdd (L.op 1 (evalSym L (m + 6) f _)) (L.op 0 (L.op 1 (L.op 2 (evalSym L (m + 6) f _)))) = _
    rw [evalSym_mulBit L (m + 6) f (b := 1) (by omega),
        evalSym_mulBit L (m + 6) f (b := 2) (by omega),
        evalSym_mulBit L (m + 6) f (b := 1) (by omega),
        evalSym_mulBit L (m + 6) f (b := 0) (by omega), ← evalSym_add]
  have h5 : XOpPow (fib (3 * k + 1)) (applyMonAux L 5 4 (evalSym L (m + 6) f (symExtractBlk 5 e))) = tpZero := by
    change XOpPow (fib (3 * k + 1)) (mulVar (m + 1) (mulVar (m - 2) (mulVar (m - 1) (evalSym L (m + 6) f (symExtractBlk 5 e))))) = _
    rw [mulVar_comm (m + 1) (m - 2), mulVar_comm (m + 1) (m - 1), hm2, hm1, hmp1]
    exact ih.b7 _ (hnv 5)
  have h7 : XOpPow (fib (3 * k + 1)) (applyMonAux L 7 4 (evalSym L (m + 6) f (symExtractBlk 7 e))) =
      evalSym L (m + 6) f (symAdd (symMulBit 0 (symMulBit 2 (indV3 (symExtractBlk 7 e))))
        (symMulBit 1 (symMulBit 2 (indV3 (symExtractBlk 7 e))))) := by
    change XOpPow (fib (3 * k + 1)) (mulVar (m + 1) (mulVar m (mulVar (m - 2) (mulVar (m - 1) (evalSym L (m + 6) f (symExtractBlk 7 e)))))) = _
    rw [mulVar_comm m (m - 2), mulVar_comm m (m - 1),
        mulVar_comm (m + 1) (m - 2), mulVar_comm (m + 1) (m - 1), mulVar_comm (m + 1) m,
        hm2, hm1, hmp1, ih.b8 _ (hnv 7), ← hm3, eval_indV3 hm hf' _ hok7, ← hmp1, ← hmp0, ← hm2, ← hm1]
    change tpAdd (L.op 0 (L.op 2 (evalSym L (m + 6) f _))) (L.op 1 (L.op 2 (evalSym L (m + 6) f _))) = _
    rw [evalSym_mulBit L (m + 6) f (b := 2) (by omega),
        evalSym_mulBit L (m + 6) f (b := 0) (by omega),
        evalSym_mulBit L (m + 6) f (b := 1) (by omega), ← evalSym_add]
  have h13 : XOpPow (fib (3 * k + 1)) (applyMonAux L 13 4 (evalSym L (m + 6) f (symExtractBlk 13 e))) = tpZero := by
    change XOpPow (fib (3 * k + 1)) (mulVar (m + 2) (mulVar (m + 1) (mulVar (m - 2) (mulVar (m - 1) (evalSym L (m + 6) f (symExtractBlk 13 e)))))) = _
    rw [mulVar_comm (m + 1) (m - 2), mulVar_comm (m + 1) (m - 1),
        mulVar_comm (m + 2) (m - 2), mulVar_comm (m + 2) (m - 1), mulVar_comm (m + 2) (m + 1),
        hm2, hm1, hmp1, hmp2]
    exact ih.b9 _ (hnv 13)
  have h15 : XOpPow (fib (3 * k + 1)) (applyMonAux L 15 4 (evalSym L (m + 6) f (symExtractBlk 15 e))) =
      evalSym L (m + 6) f (symAdd (symMulBit 0 (symExtractBlk 15 e))
        (symAdd (symMulBit 0 (symMulBit 2 (symMulBit 3 (symDBit 4 (symExtractBlk 15 e)))))
                (symMulBit 1 (symMulBit 2 (symMulBit 3 (symDBit 4 (symExtractBlk 15 e))))))) := by
    change XOpPow (fib (3 * k + 1)) (mulVar (m + 2) (mulVar (m + 1) (mulVar m (mulVar (m - 2) (mulVar (m - 1) (evalSym L (m + 6) f (symExtractBlk 15 e))))))) = _
    rw [mulVar_comm m (m - 2), mulVar_comm m (m - 1),
        mulVar_comm (m + 1) (m - 2), mulVar_comm (m + 1) (m - 1), mulVar_comm (m + 1) m,
        mulVar_comm (m + 2) (m - 2), mulVar_comm (m + 2) (m - 1), mulVar_comm (m + 2) m, mulVar_comm (m + 2) (m + 1),
        hm2, hm1, hmp1, hmp2, ih.b10 _ (hnv 15)]
    have hd := eval_ind_dBit hm hf' (b := 4) (by omega) (by omega) (symExtractBlk 15 e)
    have hm3' : m + 4 - 1 = 3 * k + 4 := by omega
    rw [hm3'] at hd; rw [hd, ← hmp2, ← hmp1, ← hmp0, ← hm2, ← hm1]
    change tpAdd (L.op 0 (evalSym L (m + 6) f _))
      (tpAdd (L.op 0 (L.op 2 (L.op 3 (evalSym L (m + 6) f _))))
             (L.op 1 (L.op 2 (L.op 3 (evalSym L (m + 6) f _))))) = _
    rw [evalSym_mulBit L (m + 6) f (b := 0) (by omega),
        evalSym_mulBit L (m + 6) f (b := 3) (by omega),
        evalSym_mulBit L (m + 6) f (b := 2) (by omega),
        evalSym_mulBit L (m + 6) f (b := 0) (by omega),
        evalSym_mulBit L (m + 6) f (b := 1) (by omega), ← evalSym_add, ← evalSym_add]
  rw [h0, h2, h6, h10, h14, h1, h3, h5, h7, h13, h15]
  simp only [tpZero_add]
  unfold indBk
  simp only [evalSym_add]

theorem eval_indAk1 {k : Nat} (hk : 1 ≤ k) (ih : IndProp K k)
    {f : TruncPoly K} (hf : NoVarsBelow (3 * k + 7) f) (e : SymExpr)
    (h1 : indAk_ok e = true) (h2 : indBk_ok (indAk e) = true) (h3 : indBk_ok (indBk (indAk e)) = true) :
    XOpPow (fib (3 * (k + 1))) (evalSym (indLocalOps K (3 * k + 1)) (3 * k + 7) f e) =
    evalSym (indLocalOps K (3 * k + 1)) (3 * k + 7) f (indBk (indBk (indAk e))) := by
  rw [fib_3_succ, XOpPow_add, XOpPow_add]
  rw [eval_indAk hk ih hf e h1, eval_indBk hk ih hf _ h2, eval_indBk hk ih hf _ h3]

theorem eval_indBk1 {k : Nat} (hk : 1 ≤ k) (ih : IndProp K k)
    {f : TruncPoly K} (hf : NoVarsBelow (3 * k + 7) f) (e : SymExpr)
    (h1 : indAk_ok e = true) (h2 : indBk_ok (indAk e) = true)
    (h3 : indAk_ok (indBk (indAk e)) = true) (h4 : indBk_ok (indAk (indBk (indAk e))) = true)
    (h5 : indBk_ok (indBk (indAk (indBk (indAk e)))) = true) :
    XOpPow (fib (3 * (k + 1) + 1)) (evalSym (indLocalOps K (3 * k + 1)) (3 * k + 7) f e) =
    evalSym (indLocalOps K (3 * k + 1)) (3 * k + 7) f (indBk (indBk (indAk (indBk (indAk e))))) := by
  rw [fib_3_succ_1, XOpPow_add, XOpPow_add, XOpPow_add, XOpPow_add]
  rw [eval_indAk hk ih hf e h1, eval_indBk hk ih hf _ h2,
      eval_indAk hk ih hf _ h3, eval_indBk hk ih hf _ h4, eval_indBk hk ih hf _ h5]

/-- Inductive step: IndProp K k -> IndProp K (k + 1) for all k >= 1. -/
theorem indProp_step {k : Nat} (hk : 1 ≤ k) (ih : IndProp K k) : IndProp K (k + 1) := by
  let m := 3 * k + 1
  have hm : 4 ≤ m := by omega
  let L := indLocalOps K m
  have hsingle : ∀ (f : TruncPoly K) (s : Nat), s < 128 →
      applyMon L s f = evalSym L (m + 6) f (symSingle s) := fun f s hs => (evalSym_single L (m + 6) f hs).symm
  have hv6 : ∀ (f : TruncPoly K), NoVarsBelow (m + 6) f →
      vOp (m + 6) f = evalSym L (m + 6) f (indV6 (symSingle 0)) := by
    intro f hf; rw [← eval_indV6 hm hf (symSingle 0) (by decide), evalSym_single L (m + 6) f (by omega)]; rfl
  have hv7 : ∀ (f : TruncPoly K), NoVarsBelow (m + 6) f →
      vOp (m + 7) f = evalSym L (m + 6) f (symV (symSingle 0)) := by
    intro f hf
    have hcommV : ∀ b, b < 7 → ∀ g : TruncPoly K, vOp (m + 7) (L.op b g) = L.op b (vOp (m + 7) g) := by
      intro b hb g
      match b with
      | 0 => simp only [L, indLocalOps]; rw [vOp_mulVar_below (by omega) (by omega), vOp_mulVar_below (by omega) (by omega)]
      | 1 | 2 | 3 | 4 | 5 | 6 => exact vOp_mulVar_below (by omega) (by omega) g
      | _ + 7 => omega
    rw [← evalSym_V L (by omega) f hcommV (symSingle 0) rfl rfl rfl, evalSym_single L (m + 6) f (by omega)]; rfl
  have hd6 : ∀ (f : TruncPoly K), NoVarsBelow (m + 6) f →
      deriv (m + 6) f = evalSym L (m + 6) f (symD (symSingle 0)) := by
    intro f hf
    have hcommD : ∀ b, b < 7 → ∀ g : TruncPoly K, deriv (m + 6) (L.op b g) = L.op b (deriv (m + 6) g) := by
      intro b hb g
      match b with
      | 0 => simp only [L, indLocalOps]; rw [deriv_mulVar_ne (by omega), deriv_mulVar_ne (by omega)]
      | 1 | 2 | 3 | 4 | 5 | 6 => exact deriv_mulVar_ne (by omega) g
      | _ + 7 => omega
    rw [← evalSym_D L (m + 6) f hcommD (symSingle 0) rfl rfl, evalSym_single L (m + 6) f (by omega)]; rfl
  have hmul : ∀ (f : TruncPoly K) (b : Nat), b < 7 → ∀ e : SymExpr,
      L.op b (evalSym L (m + 6) f e) = evalSym L (m + 6) f (symMulBit b e) := fun f b hb e => evalSym_mulBit L (m + 6) f hb e
  have hadd : ∀ (f : TruncPoly K) (e₁ e₂ : SymExpr),
      tpAdd (evalSym L (m + 6) f e₁) (evalSym L (m + 6) f e₂) = evalSym L (m + 6) f (symAdd e₁ e₂) :=
    fun f e₁ e₂ => (evalSym_add L (m + 6) f e₁ e₂).symm
  -- Helper arithmetic equalities for 3*(k+1) + ... (never rewriting inside fib!)
  have e_m2 : 3 * (k + 1) - 1 = m + 1 := by omega
  have e_m1 : ∀ g : TruncPoly K, mulVar (3 * (k + 1)) g = mulVar (m + 2) g := fun g => by congr 1
  have e_p1 : 3 * (k + 1) + 1 = m + 3 := by omega
  have e_p2 : 3 * (k + 1) + 2 = m + 4 := by omega
  have e_p3 : 3 * (k + 1) + 3 = m + 5 := by omega
  have e_p4 : 3 * (k + 1) + 4 = m + 6 := by omega
  have e_p5 : 3 * (k + 1) + 5 = m + 7 := by omega
  constructor
  -- a0: 0 -> T3 v6 + Z1 T3 T4 v7 (where Z1 = T1 T2 = op 2 ∘ op 3)
  · intro f hf; rw [e_p4] at hf; rw [e_p5, e_p4, e_p2, e_p1, e_m2, e_m1]
    change XOpPow (fib (3 * (k + 1))) (applyMon L 0 f) =
      tpAdd (L.op 4 (vOp (m + 6) f)) (L.op 2 (L.op 3 (L.op 4 (L.op 5 (vOp (m + 7) f)))))
    rw [hsingle f 0 (by omega), eval_indAk1 hk ih hf _ (by decide) (by decide) (by decide)]
    rw [hv6 f hf, hv7 f hf]
    simp only [hmul f 2 (by omega), hmul f 3 (by omega), hmul f 4 (by omega), hmul f 5 (by omega), hadd]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- a1: T3 T4 (48) -> Z1 T3 T4 v6
  · intro f hf; rw [e_p4] at hf; rw [e_p4, e_p2, e_p1, e_m2, e_m1]
    have hlhs : mulVar (m + 3) (mulVar (m + 4) f) = applyMon L 48 f := mulVar_comm (m + 3) (m + 4) f
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1))) (applyMon L 48 f) =
      L.op 2 (L.op 3 (L.op 4 (L.op 5 (vOp (m + 6) f))))
    rw [hsingle f 48 (by omega), eval_indAk1 hk ih hf _ (by decide) (by decide) (by decide)]
    rw [hv6 f hf]
    simp only [hmul f 2 (by omega), hmul f 3 (by omega), hmul f 4 (by omega), hmul f 5 (by omega)]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- a2: T4 T5 (96) -> Z1 f + (Z1 T4 T5 d6 + T3 T4 T5 d6)
  · intro f hf; rw [e_p4] at hf; rw [e_p4, e_p3, e_p2, e_p1, e_m2, e_m1, e_m1]
    have hlhs : mulVar (m + 4) (mulVar (m + 5) f) = applyMon L 96 f := mulVar_comm (m + 4) (m + 5) f
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1))) (applyMon L 96 f) =
      tpAdd (L.op 2 (L.op 3 (applyMon L 0 f)))
        (tpAdd (L.op 2 (L.op 3 (L.op 5 (L.op 6 (deriv (m + 6) f)))))
               (L.op 4 (L.op 5 (L.op 6 (deriv (m + 6) f)))))
    rw [hsingle f 96 (by omega), eval_indAk1 hk ih hf _ (by decide) (by decide) (by decide)]
    rw [hsingle f 0 (by omega), hd6 f hf]
    simp only [hmul f 2 (by omega), hmul f 3 (by omega), hmul f 4 (by omega),
               hmul f 5 (by omega), hmul f 6 (by omega), hadd]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- a3: T3 T4 T5 (112) -> Z1 T3 f + Z1 T3 T4 T5 d6
  · intro f hf; rw [e_p4] at hf; rw [e_p4, e_p3, e_p2, e_p1, e_m2, e_m1, e_m1]
    have hlhs : mulVar (m + 3) (mulVar (m + 4) (mulVar (m + 5) f)) = applyMon L 112 f := by
      rw [mulVar_comm (m + 4) (m + 5), mulVar_comm (m + 3) (m + 5), mulVar_comm (m + 3) (m + 4)]; rfl
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1))) (applyMon L 112 f) =
      tpAdd (L.op 2 (L.op 3 (L.op 4 (applyMon L 0 f))))
            (L.op 2 (L.op 3 (L.op 4 (L.op 5 (L.op 6 (deriv (m + 6) f))))))
    rw [hsingle f 112 (by omega), eval_indAk1 hk ih hf _ (by decide) (by decide) (by decide)]
    rw [hsingle f 0 (by omega), hd6 f hf]
    simp only [hmul f 2 (by omega), hmul f 3 (by omega), hmul f 4 (by omega),
               hmul f 5 (by omega), hmul f 6 (by omega), hadd]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- a4: Z1 T4 (44) -> 0
  · intro f hf; rw [e_p4] at hf; rw [e_p2, e_m2, e_m1]
    have hlhs : mulVar (m + 1) (mulVar (m + 2) (mulVar (m + 4) f)) = applyMon L 44 f := by
      rw [mulVar_comm (m + 2) (m + 4), mulVar_comm (m + 1) (m + 4), mulVar_comm (m + 1) (m + 2)]; rfl
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1))) (applyMon L 44 f) = tpZero
    rw [hsingle f 44 (by omega), eval_indAk1 hk ih hf _ (by decide) (by decide) (by decide), ← evalSym_zero L (m + 6) f]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- a5: Z1 T4 T5 (108) -> 0
  · intro f hf; rw [e_p4] at hf; rw [e_p3, e_p2, e_m2, e_m1]
    have hlhs : mulVar (m + 1) (mulVar (m + 2) (mulVar (m + 4) (mulVar (m + 5) f))) = applyMon L 108 f := by
      rw [mulVar_comm (m + 4) (m + 5), mulVar_comm (m + 2) (m + 5), mulVar_comm (m + 2) (m + 4),
          mulVar_comm (m + 1) (m + 5), mulVar_comm (m + 1) (m + 4), mulVar_comm (m + 1) (m + 2)]; rfl
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1))) (applyMon L 108 f) = tpZero
    rw [hsingle f 108 (by omega), eval_indAk1 hk ih hf _ (by decide) (by decide) (by decide), ← evalSym_zero L (m + 6) f]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- b0: 0 -> T4 v7
  · intro f hf; rw [e_p4] at hf; rw [e_p5, e_p2]
    change XOpPow (fib (3 * (k + 1) + 1)) (applyMon L 0 f) = L.op 5 (vOp (m + 7) f)
    rw [hsingle f 0 (by omega), eval_indBk1 hk ih hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hv7 f hf, hmul f 5 (by omega)]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- b1: T3 (16) -> 0
  · intro f hf; rw [e_p4] at hf; rw [e_p1]
    change XOpPow (fib (3 * (k + 1) + 1)) (applyMon L 16 f) = tpZero
    rw [hsingle f 16 (by omega), eval_indBk1 hk ih hf _ (by decide) (by decide) (by decide) (by decide) (by decide), ← evalSym_zero L (m + 6) f]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- b2: T3 T4 (48) -> T4 v6
  · intro f hf; rw [e_p4] at hf; rw [e_p4, e_p2, e_p1]
    have hlhs : mulVar (m + 3) (mulVar (m + 4) f) = applyMon L 48 f := mulVar_comm (m + 3) (m + 4) f
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1) + 1)) (applyMon L 48 f) = L.op 5 (vOp (m + 6) f)
    rw [hsingle f 48 (by omega), eval_indBk1 hk ih hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hv6 f hf, hmul f 5 (by omega)]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- b3: T3 T5 (80) -> 0
  · intro f hf; rw [e_p4] at hf; rw [e_p3, e_p1]
    have hlhs : mulVar (m + 3) (mulVar (m + 5) f) = applyMon L 80 f := mulVar_comm (m + 3) (m + 5) f
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1) + 1)) (applyMon L 80 f) = tpZero
    rw [hsingle f 80 (by omega), eval_indBk1 hk ih hf _ (by decide) (by decide) (by decide) (by decide) (by decide), ← evalSym_zero L (m + 6) f]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- b4: T3 T4 T5 (112) -> f + T4 T5 d6
  · intro f hf; rw [e_p4] at hf; rw [e_p4, e_p3, e_p2, e_p1]
    have hlhs : mulVar (m + 3) (mulVar (m + 4) (mulVar (m + 5) f)) = applyMon L 112 f := by
      rw [mulVar_comm (m + 4) (m + 5), mulVar_comm (m + 3) (m + 5), mulVar_comm (m + 3) (m + 4)]; rfl
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1) + 1)) (applyMon L 112 f) =
      tpAdd (applyMon L 0 f) (L.op 5 (L.op 6 (deriv (m + 6) f)))
    rw [hsingle f 112 (by omega), eval_indBk1 hk ih hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hsingle f 0 (by omega), hd6 f hf, hmul f 6 (by omega), hmul f 5 (by omega), hadd]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- b5: Z1 (12) -> 0
  · intro f hf; rw [e_p4] at hf; rw [e_m2, e_m1]
    have hlhs : mulVar (m + 1) (mulVar (m + 2) f) = applyMon L 12 f := mulVar_comm (m + 1) (m + 2) f
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1) + 1)) (applyMon L 12 f) = tpZero
    rw [hsingle f 12 (by omega), eval_indBk1 hk ih hf _ (by decide) (by decide) (by decide) (by decide) (by decide), ← evalSym_zero L (m + 6) f]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- b6: Z1 T3 (28) -> T3 v6 + Z1 T3 T4 v7
  · intro f hf; rw [e_p4] at hf; rw [e_p5, e_p4, e_p2, e_p1, e_m2, e_m1, e_m1]
    have hlhs : mulVar (m + 1) (mulVar (m + 2) (mulVar (m + 3) f)) = applyMon L 28 f := by
      rw [mulVar_comm (m + 2) (m + 3), mulVar_comm (m + 1) (m + 3), mulVar_comm (m + 1) (m + 2)]; rfl
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1) + 1)) (applyMon L 28 f) =
      tpAdd (L.op 4 (vOp (m + 6) f)) (L.op 2 (L.op 3 (L.op 4 (L.op 5 (vOp (m + 7) f)))))
    rw [hsingle f 28 (by omega), eval_indBk1 hk ih hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hv6 f hf, hv7 f hf]
    simp only [hmul f 2 (by omega), hmul f 3 (by omega), hmul f 4 (by omega), hmul f 5 (by omega), hadd]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- b7: Z1 T4 (44) -> 0
  · intro f hf; rw [e_p4] at hf; rw [e_p2, e_m2, e_m1]
    have hlhs : mulVar (m + 1) (mulVar (m + 2) (mulVar (m + 4) f)) = applyMon L 44 f := by
      rw [mulVar_comm (m + 2) (m + 4), mulVar_comm (m + 1) (m + 4), mulVar_comm (m + 1) (m + 2)]; rfl
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1) + 1)) (applyMon L 44 f) = tpZero
    rw [hsingle f 44 (by omega), eval_indBk1 hk ih hf _ (by decide) (by decide) (by decide) (by decide) (by decide), ← evalSym_zero L (m + 6) f]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- b8: Z1 T3 T4 (60) -> Z1 T4 v6 + T3 T4 v6
  · intro f hf; rw [e_p4] at hf; rw [e_p4, e_p2, e_p1, e_m2, e_m1, e_m1]
    have hlhs : mulVar (m + 1) (mulVar (m + 2) (mulVar (m + 3) (mulVar (m + 4) f))) = applyMon L 60 f := by
      rw [mulVar_comm (m + 3) (m + 4), mulVar_comm (m + 2) (m + 4), mulVar_comm (m + 2) (m + 3),
          mulVar_comm (m + 1) (m + 4), mulVar_comm (m + 1) (m + 3), mulVar_comm (m + 1) (m + 2)]; rfl
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1) + 1)) (applyMon L 60 f) =
      tpAdd (L.op 2 (L.op 3 (L.op 5 (vOp (m + 6) f)))) (L.op 4 (L.op 5 (vOp (m + 6) f)))
    rw [hsingle f 60 (by omega), eval_indBk1 hk ih hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hv6 f hf]
    simp only [hmul f 2 (by omega), hmul f 3 (by omega), hmul f 4 (by omega), hmul f 5 (by omega), hadd]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- b9: Z1 T4 T5 (108) -> 0
  · intro f hf; rw [e_p4] at hf; rw [e_p3, e_p2, e_m2, e_m1]
    have hlhs : mulVar (m + 1) (mulVar (m + 2) (mulVar (m + 4) (mulVar (m + 5) f))) = applyMon L 108 f := by
      rw [mulVar_comm (m + 4) (m + 5), mulVar_comm (m + 2) (m + 5), mulVar_comm (m + 2) (m + 4),
          mulVar_comm (m + 1) (m + 5), mulVar_comm (m + 1) (m + 4), mulVar_comm (m + 1) (m + 2)]; rfl
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1) + 1)) (applyMon L 108 f) = tpZero
    rw [hsingle f 108 (by omega), eval_indBk1 hk ih hf _ (by decide) (by decide) (by decide) (by decide) (by decide), ← evalSym_zero L (m + 6) f]
    exact congrArg (evalSym L (m + 6) f) (by decide)
  -- b10: Z1 T3 T4 T5 (124) -> Z1 f + (Z1 T4 T5 d6 + T3 T4 T5 d6)
  · intro f hf; rw [e_p4] at hf; rw [e_p4, e_p3, e_p2, e_p1, e_m2, e_m1, e_m1, e_m1]
    have hlhs : mulVar (m + 1) (mulVar (m + 2) (mulVar (m + 3) (mulVar (m + 4) (mulVar (m + 5) f)))) = applyMon L 124 f := by
      rw [mulVar_comm (m + 4) (m + 5), mulVar_comm (m + 3) (m + 5), mulVar_comm (m + 3) (m + 4),
          mulVar_comm (m + 2) (m + 5), mulVar_comm (m + 2) (m + 4), mulVar_comm (m + 2) (m + 3),
          mulVar_comm (m + 1) (m + 5), mulVar_comm (m + 1) (m + 4), mulVar_comm (m + 1) (m + 3),
          mulVar_comm (m + 1) (m + 2)]; rfl
    rw [hlhs]
    change XOpPow (fib (3 * (k + 1) + 1)) (applyMon L 124 f) =
      tpAdd (L.op 2 (L.op 3 (applyMon L 0 f)))
        (tpAdd (L.op 2 (L.op 3 (L.op 5 (L.op 6 (deriv (m + 6) f)))))
               (L.op 4 (L.op 5 (L.op 6 (deriv (m + 6) f)))))
    rw [hsingle f 124 (by omega), eval_indBk1 hk ih hf _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    rw [hsingle f 0 (by omega), hd6 f hf]
    simp only [hmul f 2 (by omega), hmul f 3 (by omega), hmul f 4 (by omega),
               hmul f 5 (by omega), hmul f 6 (by omega), hadd]
    exact congrArg (evalSym L (m + 6) f) (by decide)

/-! ### Part 6C: Conclusion — Main Resolution Theorems -/

theorem indProp_all : ∀ k : Nat, 1 ≤ k → IndProp K k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact indProp_base
    · exact indProp_step (by omega) (ih (by omega))

theorem vOp_tpVar_gt {n i : Nat} (h : i < n) : vOp n (tpVar i : TruncPoly K) = tpZero := by
  apply TruncPoly.ext; intro m
  change kSum (max (m + 3) (n + 1)) (fun j => vTerm n j (tpVar i : TruncPoly K) m) = kZero
  have hzero : ∀ j, j < max (m + 3) (n + 1) → vTerm n j (tpVar i : TruncPoly K) m = kZero := by
    intro j _
    unfold vTerm
    by_cases hlt : j < n
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      split
      · rfl
      · split
        · simp only [tpVar, tpMon]
          have hne : (m ^^^ rangeMask (n - 1) (j - 1)) ||| (1 <<< j) ≠ 1 <<< i := by
            intro heq
            have hj := congrArg (fun x => Nat.testBit x j) heq
            rw [testBit_or_one_shiftLeft, testBit_one_shiftLeft] at hj
            have hij : i ≠ j := by omega
            simp [hij] at hj
          simp only [hne, ↓reduceIte]
        · rfl
  rw [kSum_congr hzero, kSum_zero_fn]

theorem XOpPow_fib_var (k : Nat) (hk : 1 ≤ k) :
    XOpPow (fib (3 * k)) (tpVar (3 * k + 4) : TruncPoly K) = tpVar (3 * k + 1) := by
  have h := (indProp_all (K := K) k hk).a0 (tpVar (3 * k + 4)) (noVarsBelow_tpVar (Nat.le_refl _))
  rw [vOp_tpVar_eq (by omega), vOp_tpVar_gt (by omega)] at h
  simp only [mulVar_zero, tpAdd_zero, mulVar_tpMon_zero] at h
  exact h

/-- Main Theorem 1: For every commutative ring (in particular, every field) K of
    characteristic 2, the explicit element x = (v_1 v_2)^2 + v_2^2 in A = Assoc<v_1, v_2>
    is NOT nilpotent (x^n != 0 for all n in Nat). -/
theorem zelmanov_problem6_char2_not_nil (K : Type) [CharTwoRing K] :
    ∃ x : LinEnd K, InAssocSubalg K x ∧ ∀ n : Nat, powEnd x n ≠ leZero K := by
  refine ⟨xElem K, xElem_in_subalg K, fun n hn => ?_⟩
  let k := n + 1
  have hk : 1 ≤ k := by omega
  have hle : n ≤ fib (3 * k) := Nat.le_trans (by omega) (fib_3_ge k)
  have hpow0 : powEnd (xElem K) (fib (3 * k)) = leZero K := by
    have hsplit : fib (3 * k) = (fib (3 * k) - n) + n := by omega
    rw [hsplit, powEnd_add, hn]
    apply LinEnd.ext; intro f
    change (powEnd (xElem K) (fib (3 * k) - n)).toFun tpZero = tpZero
    have hlin : ∀ r, (powEnd (xElem K) r).toFun tpZero = tpZero := by
      intro r
      have h := (powEnd (xElem K) r).map_smul kZero tpZero
      have hzl : ∀ g : TruncPoly K, tpSmul kZero g = tpZero := by
        intro g; apply TruncPoly.ext; intro m; exact kZero_mul _
      rw [tpSmul_zero, hzl] at h; exact h
    exact hlin _
  have hval : coeff0 ((powEnd (xElem K) (fib (3 * k))).toFun (tpVar (3 * k + 4))) = tpZero := by
    rw [hpow0]; exact coeff0_zero
  rw [coeff0_xElem_pow, coeff0_tpVar (by omega), XOpPow_fib_var k hk] at hval
  exact tpVar_ne_zero (3 * k + 1) hval

/-- Main Theorem 2 (Disproof of Zelmanov 2007 Problem 6 in characteristic 2,
    and Proof of Petrogradsky 2024 Conjecture 6(2)):
    A = Assoc<v_1, v_2> subset End_K(T) is NOT a nil algebra over any field K of char 2. -/
theorem zelmanov_problem6_char2_disproved (K : Type) [CharTwoRing K] :
    ¬ (∀ x : LinEnd K, InAssocSubalg K x → ∃ n : Nat, powEnd x n = leZero K) := by
  intro hall
  rcases zelmanov_problem6_char2_not_nil K with ⟨x, hxin, hne⟩
  rcases hall x hxin with ⟨n, hn⟩
  exact hne n hn

end MainProof

end ZelmanovProblem6

#print axioms ZelmanovProblem6.zelmanov_problem6_char2_not_nil
#print axioms ZelmanovProblem6.zelmanov_problem6_char2_disproved

