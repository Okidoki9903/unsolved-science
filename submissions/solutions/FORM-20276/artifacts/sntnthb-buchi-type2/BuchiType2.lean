/-
  Resolution of Two Open Problems from Pasten, Pheidas, and Vidaux (2010),
  "A survey on Büchi's problem: new presentations and open problems",
  Zap. Nauchn. Sem. POMI 377 (2010), pp. 111–140 (J. Math. Sci. 171:6, pp. 765–781):

    1. Section 13, Problem 6 (p. 139):
       Construct a commutative ring R with unit (of characteristic 0) for which
       Büchi's problem B²(R) has a negative answer, yet no infinite non-trivial
       Büchi sequence exists (a ring of Type 2).

    2. Open Problem 5.1 (2) (p. 122):
       Construct a commutative ring C with unit of characteristic 0 and unital
       subrings A, B ⊆ C of Type 1 whose intersection A ∩ B is of Type 2.

  Construction:
    - For every odd prime p, every p-term (hence every infinite) Büchi sequence
      in Z / p²Z is trivial, while x_n = n + p * (2n)⁻¹ mod p² (1 ≤ n ≤ p - 1)
      is a non-trivial (p - 1)-term Büchi sequence in Z / p²Z.
    - R = ∏_{p ≥ 3 prime} (Z / p²Z) has characteristic 0 and is of Type 2.
    - C = R × (Z / 4Z) × (Z / 2Z) × (Z / 2Z) has characteristic 0;
      A = { (r, z, u, z mod 2) } and B = { (r, z, z mod 2, v) } are unital
      subrings of C of Type 1 whose intersection A ∩ B ≅ R × (Z / 4Z) is Type 2.

  Self-contained pure Lean 4 (v4.36.0), Init-only, standalone.
-/

namespace BuchiType2

-- ============================================================================
-- Section 1: Commutative Rings with Unit, Subrings, and Characteristic 0
-- ============================================================================

class CommRing (A : Type u) where
  zero : A
  one : A
  add : A → A → A
  neg : A → A
  mul : A → A → A
  add_assoc : ∀ a b c : A, add (add a b) c = add a (add b c)
  zero_add : ∀ a : A, add zero a = a
  add_zero : ∀ a : A, add a zero = a
  add_left_neg : ∀ a : A, add (neg a) a = zero
  add_comm : ∀ a b : A, add a b = add b a
  mul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : A, mul one a = a
  mul_one : ∀ a : A, mul a one = a
  mul_comm : ∀ a b : A, mul a b = mul b a
  left_distrib : ∀ a b c : A, mul a (add b c) = add (mul a b) (mul a c)

section RingBasics

variable {A : Type u} [CommRing A]

def rsub (a b : A) : A := CommRing.add a (CommRing.neg b)
def rsq (a : A) : A := CommRing.mul a a

def ofNat : Nat → A
  | 0 => CommRing.zero
  | n + 1 => CommRing.add (ofNat n) CommRing.one

theorem right_distrib (a b c : A) :
    CommRing.mul (CommRing.add a b) c = CommRing.add (CommRing.mul a c) (CommRing.mul b c) := by
  rw [CommRing.mul_comm, CommRing.left_distrib, CommRing.mul_comm c a, CommRing.mul_comm c b]

theorem add_right_neg (a : A) : CommRing.add a (CommRing.neg a) = CommRing.zero := by
  rw [CommRing.add_comm, CommRing.add_left_neg]

theorem add_left_cancel {a b c : A} (h : CommRing.add a b = CommRing.add a c) : b = c := by
  have h1 := congrArg (CommRing.add (CommRing.neg a)) h
  rw [← CommRing.add_assoc, ← CommRing.add_assoc, CommRing.add_left_neg,
      CommRing.zero_add, CommRing.zero_add] at h1
  exact h1

theorem mul_zero (a : A) : CommRing.mul a CommRing.zero = CommRing.zero := by
  have h : CommRing.add (CommRing.mul a CommRing.zero) (CommRing.mul a CommRing.zero) =
           CommRing.add (CommRing.mul a CommRing.zero) CommRing.zero := by
    rw [← CommRing.left_distrib, CommRing.add_zero, CommRing.add_zero]
  exact add_left_cancel h

theorem zero_mul (a : A) : CommRing.mul CommRing.zero a = CommRing.zero := by
  rw [CommRing.mul_comm, mul_zero]

theorem neg_mul (a b : A) : CommRing.mul (CommRing.neg a) b = CommRing.neg (CommRing.mul a b) := by
  apply add_left_cancel (a := CommRing.mul a b)
  rw [← right_distrib, add_right_neg, zero_mul, add_right_neg]

theorem mul_neg (a b : A) : CommRing.mul a (CommRing.neg b) = CommRing.neg (CommRing.mul a b) := by
  rw [CommRing.mul_comm, neg_mul, CommRing.mul_comm]

theorem neg_add (a b : A) :
    CommRing.neg (CommRing.add a b) = CommRing.add (CommRing.neg a) (CommRing.neg b) := by
  apply add_left_cancel (a := CommRing.add a b)
  rw [add_right_neg]
  have h : CommRing.add (CommRing.add a b) (CommRing.add (CommRing.neg a) (CommRing.neg b)) =
           CommRing.add (CommRing.add a (CommRing.neg a)) (CommRing.add b (CommRing.neg b)) := by
    rw [CommRing.add_assoc, CommRing.add_assoc]
    congr 1
    rw [← CommRing.add_assoc b, CommRing.add_comm b (CommRing.neg a), CommRing.add_assoc]
  rw [h, add_right_neg, add_right_neg, CommRing.add_zero]

theorem neg_neg (a : A) : CommRing.neg (CommRing.neg a) = a := by
  apply add_left_cancel (a := CommRing.neg a)
  rw [add_right_neg, CommRing.add_left_neg]

theorem ofNat_add (m n : Nat) :
    ofNat (A := A) (m + n) = CommRing.add (ofNat m) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, CommRing.add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [ofNat, ih, CommRing.add_assoc]

end RingBasics

def HasCharZero (A : Type u) [CommRing A] : Prop :=
  ∀ n : Nat, n ≥ 1 → ofNat (A := A) n ≠ CommRing.zero

structure Subring (A : Type u) [CommRing A] where
  mem : A → Prop
  zero_mem : mem CommRing.zero
  one_mem : mem CommRing.one
  add_mem : ∀ {a b : A}, mem a → mem b → mem (CommRing.add a b)
  neg_mem : ∀ {a : A}, mem a → mem (CommRing.neg a)
  mul_mem : ∀ {a b : A}, mem a → mem b → mem (CommRing.mul a b)

def Subring.inter {A : Type u} [CommRing A] (S T : Subring A) : Subring A where
  mem x := S.mem x ∧ T.mem x
  zero_mem := ⟨S.zero_mem, T.zero_mem⟩
  one_mem := ⟨S.one_mem, T.one_mem⟩
  add_mem ha hb := ⟨S.add_mem ha.1 hb.1, T.add_mem ha.2 hb.2⟩
  neg_mem ha := ⟨S.neg_mem ha.1, T.neg_mem ha.2⟩
  mul_mem ha hb := ⟨S.mul_mem ha.1 hb.1, T.mul_mem ha.2 hb.2⟩

instance instCommRingSubring {A : Type u} [CommRing A] (S : Subring A) : CommRing (Subtype S.mem) where
  zero := ⟨CommRing.zero, S.zero_mem⟩
  one := ⟨CommRing.one, S.one_mem⟩
  add a b := ⟨CommRing.add a.1 b.1, S.add_mem a.2 b.2⟩
  neg a := ⟨CommRing.neg a.1, S.neg_mem a.2⟩
  mul a b := ⟨CommRing.mul a.1 b.1, S.mul_mem a.2 b.2⟩
  add_assoc a b c := Subtype.ext (CommRing.add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (CommRing.zero_add a.1)
  add_zero a := Subtype.ext (CommRing.add_zero a.1)
  add_left_neg a := Subtype.ext (CommRing.add_left_neg a.1)
  add_comm a b := Subtype.ext (CommRing.add_comm a.1 b.1)
  mul_assoc a b c := Subtype.ext (CommRing.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (CommRing.one_mul a.1)
  mul_one a := Subtype.ext (CommRing.mul_one a.1)
  mul_comm a b := Subtype.ext (CommRing.mul_comm a.1 b.1)
  left_distrib a b c := Subtype.ext (CommRing.left_distrib a.1 b.1 c.1)

theorem subring_ofNat_val {A : Type u} [CommRing A] (S : Subring A) (n : Nat) :
    (ofNat (A := Subtype S.mem) n).val = ofNat (A := A) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change CommRing.add (ofNat (A := Subtype S.mem) n).val CommRing.one =
           CommRing.add (ofNat (A := A) n) CommRing.one
    rw [ih]

theorem subring_hasCharZero {A : Type u} [CommRing A] (hA : HasCharZero A) (S : Subring A) :
    HasCharZero (Subtype S.mem) := by
  intro n hn heq
  apply hA n hn
  have hval := congrArg Subtype.val heq
  rw [subring_ofNat_val] at hval
  exact hval

-- ============================================================================
-- Section 2: Büchi's Problem B²(A), Type 1 Rings, and Type 2 Rings
-- (Verbatim definitions from Pasten, Pheidas, Vidaux 2010, Sections 3 & 5)
-- ============================================================================

/-- An M-term Büchi sequence (x_n)_{1 ≤ n ≤ M} in a commutative ring A:
    x_{n+2}² - 2 x_{n+1}² + x_n² = 2 for all 1 ≤ n ≤ M - 2. -/
def IsBuchiSeqFin {A : Type u} [CommRing A] (M : Nat) (x : Nat → A) : Prop :=
  ∀ n : Nat, 1 ≤ n → n + 2 ≤ M →
    CommRing.add (rsub (rsq (x (n + 2))) (CommRing.mul (ofNat 2) (rsq (x (n + 1))))) (rsq (x n)) =
    ofNat 2

/-- An M-term Büchi sequence is trivial if ∃ c ∈ A such that x_n² = (c + n)² for 1 ≤ n ≤ M. -/
def IsTrivialFin {A : Type u} [CommRing A] (M : Nat) (x : Nat → A) : Prop :=
  ∃ c : A, ∀ n : Nat, 1 ≤ n → n ≤ M → rsq (x n) = rsq (CommRing.add c (ofNat n))

/-- An infinite Büchi sequence (x_n)_{n ≥ 1} in A. -/
def IsBuchiSeqInf {A : Type u} [CommRing A] (x : Nat → A) : Prop :=
  ∀ n : Nat, 1 ≤ n →
    CommRing.add (rsub (rsq (x (n + 2))) (CommRing.mul (ofNat 2) (rsq (x (n + 1))))) (rsq (x n)) =
    ofNat 2

/-- An infinite Büchi sequence is trivial if ∃ c ∈ A such that x_n² = (c + n)² for all n ≥ 1. -/
def IsTrivialInf {A : Type u} [CommRing A] (x : Nat → A) : Prop :=
  ∃ c : A, ∀ n : Nat, 1 ≤ n → rsq (x n) = rsq (CommRing.add c (ofNat n))

/-- B²(A) has a positive answer: there exists M ≥ 1 such that every Büchi sequence
    of length N ≥ M is trivial. -/
def BuchiPositive (A : Type u) [CommRing A] : Prop :=
  ∃ M : Nat, M ≥ 1 ∧ ∀ N : Nat, N ≥ M → ∀ x : Nat → A, IsBuchiSeqFin N x → IsTrivialFin N x

/-- Type 1 (p. 121): rings for which there exists an infinite non-trivial Büchi sequence. -/
def IsType1 (A : Type u) [CommRing A] : Prop :=
  ∃ x : Nat → A, IsBuchiSeqInf x ∧ ¬ IsTrivialInf x

/-- Type 2 (p. 121 & Section 13.6): rings for which there exist non-trivial Büchi
    sequences of every length M ≥ 2, but no infinite non-trivial Büchi sequence exists. -/
def IsType2 (A : Type u) [CommRing A] : Prop :=
  (∀ M : Nat, M ≥ 2 → ∃ x : Nat → A, IsBuchiSeqFin M x ∧ ¬ IsTrivialFin M x) ∧
  (∀ x : Nat → A, IsBuchiSeqInf x → IsTrivialInf x)

theorem isType2_not_buchiPositive {A : Type u} [CommRing A] (h : IsType2 A) :
    ¬ BuchiPositive A := by
  rintro ⟨M, _, hM⟩
  have hN : max M 2 ≥ 2 := Nat.le_max_right M 2
  obtain ⟨x, hxB, hxNT⟩ := h.1 (max M 2) hN
  exact hxNT (hM (max M 2) (Nat.le_max_left M 2) x hxB)

-- ============================================================================
-- Section 3: Elementary Number Theory & Finite Pigeonhole Principle
-- ============================================================================

def IsPrime (p : Nat) : Prop :=
  p ≥ 2 ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsOddPrime (p : Nat) : Prop :=
  IsPrime p ∧ p ≥ 3

theorem oddPrime_mod_two {p : Nat} (hp : IsOddPrime p) : p % 2 = 1 := by
  by_cases h : p % 2 = 0
  · have h2 : 2 ∣ p := Nat.dvd_of_mod_eq_zero h
    rcases hp.1.2 2 h2 with h1 | h3
    · omega
    · have := hp.2; omega
  · omega

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : fact n ≥ 1 := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih =>
    unfold fact
    exact Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) ih

theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold fact
    by_cases h : k = n + 1
    · rw [h]; exact Nat.dvd_mul_right (n + 1) (fact n)
    · have hle : k ≤ n := by omega
      exact Nat.dvd_trans (ih hle) (Nat.dvd_mul_left (fact n) (n + 1))

/-- Every integer n ≥ 2 has a prime divisor. -/
theorem exists_prime_dvd (n : Nat) (hn : n ≥ 2) : ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  refine Nat.strongRecOn (motive := fun n => n ≥ 2 → ∃ p : Nat, IsPrime p ∧ p ∣ n) n ?_ hn
  intro n ih hn
  by_cases hp : IsPrime n
  · exact ⟨n, hp, Nat.dvd_refl n⟩
  · unfold IsPrime at hp
    have hex : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro hno
      apply hp
      refine ⟨hn, fun d hd => ?_⟩
      apply Classical.byContradiction
      intro hne
      exact hno ⟨d, hd, fun h1 => hne (Or.inl h1), fun h2 => hne (Or.inr h2)⟩
    obtain ⟨d, hd, hd1, hdn⟩ := hex
    have hd_pos : d ≥ 1 := by
      rcases hd with ⟨k, hk⟩
      cases d with
      | zero => simp at hk; omega
      | succ _ => omega
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hd
    have hd_lt : d < n := by omega
    have hd_ge2 : d ≥ 2 := by omega
    obtain ⟨p, hp_prime, hp_dvd⟩ := ih d hd_lt hd_ge2
    exact ⟨p, hp_prime, Nat.dvd_trans hp_dvd hd⟩

/-- Euclid's theorem: for every N, there exists an odd prime p > N. -/
theorem exists_oddPrime_gt (N : Nat) : ∃ p : Nat, p > N ∧ IsOddPrime p := by
  let m := max N 2
  let q := 2 * fact m + 1
  have hq : q ≥ 2 := by
    have hf := fact_pos m
    omega
  obtain ⟨p, hp, hpq⟩ := exists_prime_dvd q hq
  have hp_gt : p > m := by
    apply Classical.byContradiction
    intro hle
    have hp_le : p ≤ m := by omega
    have hpf : p ∣ fact m := dvd_fact (by have := hp.1; omega) hp_le
    have hp2f : p ∣ 2 * fact m := Nat.dvd_trans hpf (Nat.dvd_mul_left (fact m) 2)
    have hp1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hpq hp2f
      have h1 : q - 2 * fact m = 1 := by omega
      rw [h1] at hsub
      exact hsub
    have := Nat.le_of_dvd (by omega) hp1
    have := hp.1
    omega
  have hp_gt_N : p > N := by
    have : N ≤ m := Nat.le_max_left N 2
    omega
  have hp_ge3 : p ≥ 3 := by
    have : 2 ≤ m := Nat.le_max_right N 2
    omega
  exact ⟨p, hp_gt_N, hp, hp_ge3⟩

/-- Bézout's identity in Int for Nat.gcd. -/
theorem bezout (a b : Nat) : ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int) := by
  refine Nat.strongRecOn (motive := fun a => ∀ b : Nat, ∃ x y : Int, (Nat.gcd a b : Int) = x * (a : Int) + y * (b : Int)) a ?_ b
  intro a ih b
  cases a with
  | zero =>
    refine ⟨0, 1, ?_⟩
    simp
  | succ a' =>
    let a := a' + 1
    have hlt : b % a < a := Nat.mod_lt b (Nat.succ_pos a')
    obtain ⟨x, y, hxy⟩ := ih (b % a) hlt a
    have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := Nat.gcd_rec a b
    rw [hgcd, hxy]
    have hdiv : ((b % a : Nat) : Int) = (b : Int) - ((b / a : Nat) : Int) * (a : Int) := by
      have hnat : a * (b / a) + b % a = b := Nat.div_add_mod b a
      have hcomm : a * (b / a) = (b / a) * a := Nat.mul_comm a (b / a)
      rw [hcomm] at hnat
      omega
    refine ⟨y - x * ((b / a : Nat) : Int), x, ?_⟩
    change x * ((b % a : Nat) : Int) + y * (a : Int) =
           (y - x * ((b / a : Nat) : Int)) * (a : Int) + x * (b : Int)
    rw [hdiv, Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    omega

/-- Modular inverse modulo a prime p for any a not divisible by p. -/
theorem exists_mod_inv {p a : Nat} (hp : IsPrime p) (hndvd : ¬ (p ∣ a)) :
    ∃ u : Nat, (a * u) % p = 1 := by
  have hgcd : Nat.gcd p a = 1 := by
    have hd : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    rcases hp.2 (Nat.gcd p a) hd with h1 | h2
    · exact h1
    · exfalso
      apply hndvd
      rw [← h2]
      exact Nat.gcd_dvd_right p a
  obtain ⟨x, y, hxy⟩ := bezout p a
  rw [hgcd] at hxy
  let yp : Int := (y % (p : Int) + (p : Int)) % (p : Int)
  have hp_pos : (p : Int) > 0 := by have := hp.1; omega
  have hyp_nn : 0 ≤ yp := Int.emod_nonneg _ (by omega : (p : Int) ≠ 0)
  let u : Nat := yp.toNat
  have hu_int : (u : Int) = yp := Int.toNat_of_nonneg hyp_nn
  refine ⟨u, ?_⟩
  have hmod : ((a : Int) * (u : Int)) % (p : Int) = 1 := by
    rw [hu_int]
    have h1 : ((a : Int) * yp) % (p : Int) = ((a : Int) * y) % (p : Int) := by
      dsimp only [yp]
      rw [Int.mul_emod, Int.emod_emod, Int.add_emod, Int.emod_self, Int.add_zero,
          Int.emod_emod, ← Int.mul_emod, Int.mul_emod (a : Int) (y % (p : Int)),
          Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : (a : Int) * y = 1 - x * (p : Int) := by
      have : (a : Int) * y = y * (a : Int) := Int.mul_comm _ _
      omega
    rw [h2]
    have h3 : (1 - x * (p : Int)) % (p : Int) = 1 % (p : Int) := by
      have : 1 - x * (p : Int) = 1 + (-x) * (p : Int) := by
        rw [Int.neg_mul]; omega
      rw [this, Int.add_mul_emod_self_right]
    rw [h3]
    have hp2 : (p : Int) ≥ 2 := by have := hp.1; omega
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hnat : ((a * u % p : Nat) : Int) = ((a : Int) * (u : Int)) % (p : Int) := by
    rw [Int.natCast_emod, Int.natCast_mul]
  omega

/-- Euclid's lemma: if p is prime and p ∣ a * b, then p ∣ a or p ∣ b. -/
theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    obtain ⟨u, hu⟩ := exists_mod_inv hp ha
    have h1 : (a * u * b) % p = b % p := by
      rw [Nat.mul_mod, hu, Nat.one_mul, Nat.mod_mod]
    have h2 : (a * u * b) % p = 0 := by
      have hcomm : a * u * b = (a * b) * u := Nat.mul_right_comm a u b
      rw [hcomm, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h, Nat.zero_mul, Nat.zero_mod]
    exact Nat.dvd_of_mod_eq_zero (h1.symm.trans h2)

/-- No function Fin n → Fin (n + 1) can be surjective. -/
theorem not_surj_fin_succ : ∀ n : Nat, ∀ g : Fin n → Fin (n + 1), ¬ (∀ y : Fin (n + 1), ∃ x : Fin n, g x = y)
  | 0, g, hsurj => by
    obtain ⟨x, _⟩ := hsurj ⟨0, Nat.succ_pos 0⟩
    exact Nat.not_lt_zero x.val x.isLt
  | n + 1, g, hsurj => by
    obtain ⟨x0, hx0⟩ := hsurj ⟨n + 1, Nat.lt_succ_self (n + 1)⟩
    let skip : Fin n → Fin (n + 1) := fun i =>
      if i.val < x0.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self n)⟩
      else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    let g' : Fin n → Fin (n + 1) := fun i =>
      let v := g (skip i)
      if hv : v.val < n + 1 then ⟨v.val, hv⟩
      else ⟨0, Nat.succ_pos n⟩
    apply not_surj_fin_succ n g'
    intro y
    have hy_lt : y.val < n + 2 := Nat.lt_trans y.isLt (Nat.lt_succ_self (n + 1))
    obtain ⟨x, hx⟩ := hsurj ⟨y.val, hy_lt⟩
    have hx_ne : x.val ≠ x0.val := by
      intro heq
      have hxeq : x = x0 := Fin.ext heq
      rw [hxeq] at hx
      have hv : (g x0).val = y.val := congrArg Fin.val hx
      have hv0 : (g x0).val = n + 1 := congrArg Fin.val hx0
      have := y.isLt
      omega
    by_cases hlt : x.val < x0.val
    · refine ⟨⟨x.val, by omega⟩, ?_⟩
      have hskip : skip ⟨x.val, by omega⟩ = x := by
        apply Fin.ext; dsimp only [skip]; simp only [hlt, ite_true]
      have hgv : (g (skip ⟨x.val, by omega⟩)).val = y.val := by
        rw [hskip, hx]
      apply Fin.ext
      dsimp only [g']
      simp only [hgv, y.isLt, dite_true]
    · refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
      have hnot : ¬ (x.val - 1 < x0.val) := by omega
      have hskip : skip ⟨x.val - 1, by omega⟩ = x := by
        apply Fin.ext; dsimp only [skip]; simp only [hnot, ite_false]; omega
      have hgv : (g (skip ⟨x.val - 1, by omega⟩)).val = y.val := by
        rw [hskip, hx]
      apply Fin.ext
      dsimp only [g']
      simp only [hgv, y.isLt, dite_true]

/-- Finite pigeonhole principle: a surjective map Fin p → Fin p is injective. -/
theorem surj_imp_inj_fin {p : Nat} {f : Fin p → Fin p}
    (hsurj : ∀ y : Fin p, ∃ x : Fin p, f x = y) :
    ∀ a b : Fin p, f a = f b → a = b := by
  intro a b hab
  apply Classical.byContradiction
  intro hne
  cases p with
  | zero => exact Nat.not_lt_zero a.val a.isLt
  | succ m =>
    let skip : Fin m → Fin (m + 1) := fun i =>
      if i.val < b.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩
      else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
    apply not_surj_fin_succ m (fun i => f (skip i))
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    let x' : Fin (m + 1) := if x = b then a else x
    have hx' : f x' = y := by
      dsimp only [x']
      split
      · rename_i hxb; rw [hab, ← hxb, hx]
      · exact hx
    have hx'_ne : x'.val ≠ b.val := by
      dsimp only [x']
      split
      · intro h; exact hne (Fin.ext h)
      · rename_i hxb; intro h; exact hxb (Fin.ext h)
    by_cases hlt : x'.val < b.val
    · refine ⟨⟨x'.val, by omega⟩, ?_⟩
      dsimp only [skip]
      simp only [hlt, ite_true]
      have heq : (⟨x'.val, Nat.lt_trans (by omega : x'.val < m) (Nat.lt_succ_self m)⟩ : Fin (m + 1)) = x' := Fin.ext rfl
      rw [heq, hx']
    · refine ⟨⟨x'.val - 1, by omega⟩, ?_⟩
      dsimp only [skip]
      have hnot : ¬ (x'.val - 1 < b.val) := by omega
      simp only [hnot, ite_false]
      have heq : (⟨x'.val - 1 + 1, Nat.succ_lt_succ (by omega : x'.val - 1 < m)⟩ : Fin (m + 1)) = x' := by
        apply Fin.ext; dsimp; omega
      rw [heq, hx']

-- ============================================================================
-- Section 4: The Rings Z / mZ (for m ≥ 2) and Their CommRing Structure
-- ============================================================================

abbrev ZMod (m : Nat) : Type := Fin m

@[instance_reducible] def mkCommRingZMod (m : Nat) (hm : m ≥ 2) : CommRing (ZMod m) where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(m - a.val % m) % m, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % m, Nat.mod_lt _ (by omega)⟩
  add_assoc a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    apply Fin.ext; dsimp
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero a := by
    apply Fin.ext; dsimp
    exact Nat.mod_eq_of_lt a.isLt
  add_left_neg a := by
    apply Fin.ext; dsimp
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_add_mod]
    have h : m - a.val + a.val = m := by have := a.isLt; omega
    rw [h, Nat.mod_self]
  add_comm a b := by
    apply Fin.ext; dsimp; rw [Nat.add_comm]
  mul_assoc a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  one_mul a := by
    apply Fin.ext; dsimp
    rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_one a := by
    apply Fin.ext; dsimp
    rw [Nat.mul_one, Nat.mod_eq_of_lt a.isLt]
  mul_comm a b := by
    apply Fin.ext; dsimp; rw [Nat.mul_comm]
  left_distrib a b c := by
    apply Fin.ext; dsimp
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]

theorem zmod_ofNat_val (m : Nat) (hm : m ≥ 2) (n : Nat) :
    letI : CommRing (ZMod m) := mkCommRingZMod m hm
    (ofNat (A := ZMod m) n).val = n % m := by
  letI : CommRing (ZMod m) := mkCommRingZMod m hm
  induction n with
  | zero =>
    change 0 = 0 % m
    rw [Nat.zero_mod]
  | succ n ih =>
    change ((ofNat (A := ZMod m) n).val + 1) % m = (n + 1) % m
    rw [ih, Nat.mod_add_mod]

/-- Helper for ZMod m arithmetic: equality of two elements in ZMod m from congruence in Int. -/
theorem zmod_eq_of_int_mod {m : Nat} {a b : ZMod m}
    (h : (a.val : Int) % (m : Int) = (b.val : Int) % (m : Int)) : a = b := by
  apply Fin.ext
  have ha : (a.val : Int) % (m : Int) = (a.val : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg a.val) (Int.ofNat_lt.mpr a.isLt)
  have hb : (b.val : Int) % (m : Int) = (b.val : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg b.val) (Int.ofNat_lt.mpr b.isLt)
  rw [ha, hb] at h
  exact Int.ofNat.inj h

-- ============================================================================
-- Section 5: Büchi Sequences in Z / p²Z for Odd Primes p
-- ============================================================================

theorem oddPrime_sq_ge2 {p : Nat} (hp : IsOddPrime p) : p * p ≥ 2 := by
  have h := hp.2
  have : 3 * 3 ≤ p * p := Nat.mul_le_mul h h
  omega

/-- Helper: in any CommRing, if x_{n+2}² - 2 x_{n+1}² + x_n² = 2, then
    x_{n+2}² = 2 x_{n+1}² - x_n² + 2. -/
theorem buchi_step_solve {A : Type u} [CommRing A] {u v w : A}
    (h : CommRing.add (rsub w (CommRing.mul (ofNat 2) v)) u = ofNat 2) :
    w = CommRing.add (rsub (CommRing.mul (ofNat 2) v) u) (ofNat 2) := by
  have h1 := congrArg (fun t => CommRing.add t (CommRing.add (CommRing.mul (ofNat 2) v) (CommRing.neg u))) h
  -- Simplify LHS: ((w + -(2v)) + u) + (2v + -u) = w
  have hlhs : CommRing.add (CommRing.add (rsub w (CommRing.mul (ofNat 2) v)) u)
                (CommRing.add (CommRing.mul (ofNat 2) v) (CommRing.neg u)) = w := by
    unfold rsub
    rw [CommRing.add_assoc, ← CommRing.add_assoc u, CommRing.add_comm u (CommRing.mul (ofNat 2) v),
        CommRing.add_assoc (CommRing.mul (ofNat 2) v), add_right_neg, CommRing.add_zero,
        CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero]
  rw [hlhs] at h1
  rw [h1, CommRing.add_comm]
  rfl

/-- Every infinite Büchi sequence in Z / p²Z (for odd prime p) is trivial. -/
theorem zmodsq_inf_trivial {p : Nat} (hp : IsOddPrime p) :
    letI : CommRing (ZMod (p * p)) := mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)
    ∀ x : Nat → ZMod (p * p), IsBuchiSeqInf x → IsTrivialInf x := by
  letI : CommRing (ZMod (p * p)) := mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)
  have hm : p * p ≥ 2 := oddPrime_sq_ge2 hp
  have hp_pos : p ≥ 3 := hp.2
  have hp_odd : p % 2 = 1 := oddPrime_mod_two hp
  have hpp_odd : (p * p) % 2 = 1 := by
    rw [Nat.mul_mod, hp_odd]
  intro x hx
  -- Step 1: 2 is invertible in Z / p²Z via h2 = (p² + 1) / 2
  let h2 : ZMod (p * p) := ⟨((p * p + 1) / 2) % (p * p), Nat.mod_lt _ (by omega)⟩
  have h2_mul : CommRing.mul (ofNat 2) h2 = CommRing.one := by
    apply Fin.ext
    change ((ofNat (A := ZMod (p * p)) 2).val * (((p * p + 1) / 2) % (p * p))) % (p * p) = 1
    rw [zmod_ofNat_val (p * p) hm 2, Nat.mul_mod_mod, Nat.mod_mul_mod]
    have h2div : 2 * ((p * p + 1) / 2) = p * p + 1 := by omega
    rw [h2div, Nat.add_mod_left (p * p) 1, Nat.mod_eq_of_lt (by omega)]
  -- Step 2: Define ν = h2 * (x₂² - x₁² - 3) and a = x₁² - (ν + 1)²
  let nu : ZMod (p * p) := CommRing.mul h2 (rsub (rsub (rsq (x 2)) (rsq (x 1))) (ofNat 3))
  let a : ZMod (p * p) := rsub (rsq (x 1)) (rsq (CommRing.add nu (ofNat 1)))
  have h2nu : CommRing.mul (ofNat 2) nu = rsub (rsub (rsq (x 2)) (rsq (x 1))) (ofNat 3) := by
    dsimp only [nu]
    rw [← CommRing.mul_assoc, h2_mul, CommRing.one_mul]
  -- Helper identity in ZMod (p * p): (ν + n + 2)² - 2(ν + n + 1)² + (ν + n)² = 2
  -- Equivalently: 2((ν+n+1)² + a) - ((ν+n)² + a) + 2 = (ν+n+2)² + a
  have hquad_step : ∀ n : Nat,
      CommRing.add
        (rsub (CommRing.mul (ofNat 2) (CommRing.add (rsq (CommRing.add nu (ofNat (n + 1)))) a))
              (CommRing.add (rsq (CommRing.add nu (ofNat n))) a))
        (ofNat 2) =
      CommRing.add (rsq (CommRing.add nu (ofNat (n + 2)))) a := by
    intro n
    have hstep_ring :
        CommRing.add (rsq (CommRing.add nu (ofNat (n + 2)))) (rsq (CommRing.add nu (ofNat n))) =
        CommRing.add (CommRing.mul (ofNat 2) (rsq (CommRing.add nu (ofNat (n + 1))))) (ofNat 2) := by
      apply Fin.ext
      change (((nu.val + (ofNat (A := ZMod (p * p)) (n + 2)).val) % (p * p) *
               ((nu.val + (ofNat (A := ZMod (p * p)) (n + 2)).val) % (p * p))) % (p * p) +
              ((nu.val + (ofNat (A := ZMod (p * p)) n).val) % (p * p) *
               ((nu.val + (ofNat (A := ZMod (p * p)) n).val) % (p * p))) % (p * p)) % (p * p) =
             (((ofNat (A := ZMod (p * p)) 2).val *
               (((nu.val + (ofNat (A := ZMod (p * p)) (n + 1)).val) % (p * p) *
                 ((nu.val + (ofNat (A := ZMod (p * p)) (n + 1)).val) % (p * p))) % (p * p))) % (p * p) +
              (ofNat (A := ZMod (p * p)) 2).val) % (p * p)
      rw [zmod_ofNat_val _ hm (n + 2), zmod_ofNat_val _ hm n,
          zmod_ofNat_val _ hm (n + 1), zmod_ofNat_val _ hm 2]
      simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
      have hpoly : (nu.val + (n + 2)) * (nu.val + (n + 2)) + (nu.val + n) * (nu.val + n) =
                   2 * ((nu.val + (n + 1)) * (nu.val + (n + 1))) + 2 := by
        have h1 : (nu.val + (n + 2)) * (nu.val + (n + 2)) =
                  (nu.val + n) * (nu.val + n) + 4 * (nu.val + n) + 4 := by
          have : nu.val + (n + 2) = (nu.val + n) + 2 := by omega
          rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h2 : (nu.val + (n + 1)) * (nu.val + (n + 1)) =
                  (nu.val + n) * (nu.val + n) + 2 * (nu.val + n) + 1 := by
          have : nu.val + (n + 1) = (nu.val + n) + 1 := by omega
          rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        rw [h1, h2]; omega
      rw [hpoly]
    have h2a : CommRing.mul (ofNat 2) a = CommRing.add a a := by
      change CommRing.mul (CommRing.add (CommRing.add CommRing.zero CommRing.one) CommRing.one) a =
             CommRing.add a a
      rw [CommRing.zero_add, right_distrib, CommRing.one_mul]
    rw [CommRing.left_distrib, h2a]
    unfold rsub
    rw [neg_add]
    let u0 := rsq (CommRing.add nu (ofNat n))
    let u1 := rsq (CommRing.add nu (ofNat (n + 1)))
    let u2 := rsq (CommRing.add nu (ofNat (n + 2)))
    change CommRing.add
             (CommRing.add (CommRing.add (CommRing.mul (ofNat 2) u1) (CommRing.add a a))
                           (CommRing.add (CommRing.neg u0) (CommRing.neg a)))
             (ofNat 2) =
           CommRing.add u2 a
    have hre1 : CommRing.add
                  (CommRing.add (CommRing.add (CommRing.mul (ofNat 2) u1) (CommRing.add a a))
                                (CommRing.add (CommRing.neg u0) (CommRing.neg a)))
                  (ofNat 2) =
                CommRing.add (CommRing.add (CommRing.add (CommRing.mul (ofNat 2) u1) (ofNat 2))
                                           (CommRing.neg u0)) a := by
      have hca : CommRing.add (CommRing.add a a) (CommRing.neg a) = a := by
        rw [CommRing.add_assoc, add_right_neg, CommRing.add_zero]
      have hstep1 : CommRing.add (CommRing.add (CommRing.mul (ofNat 2) u1) (CommRing.add a a))
                                 (CommRing.add (CommRing.neg u0) (CommRing.neg a)) =
                    CommRing.add (CommRing.add (CommRing.mul (ofNat 2) u1) (CommRing.neg u0)) a := by
        rw [CommRing.add_assoc, ← CommRing.add_assoc (CommRing.add a a),
            CommRing.add_comm (CommRing.add a a) (CommRing.neg u0),
            CommRing.add_assoc (CommRing.neg u0), hca, ← CommRing.add_assoc]
      rw [hstep1, CommRing.add_assoc, CommRing.add_comm a (ofNat 2), ← CommRing.add_assoc,
          CommRing.add_assoc (CommRing.mul (ofNat 2) u1), CommRing.add_comm (CommRing.neg u0) (ofNat 2),
          ← CommRing.add_assoc]
    rw [hre1, ← hstep_ring, CommRing.add_assoc u2 u0 (CommRing.neg u0), add_right_neg, CommRing.add_zero]
  -- Step 3: Prove x_n² = (ν + n)² + a for all n ≥ 1 by strong induction
  have hquad : ∀ n : Nat, 1 ≤ n →
      rsq (x n) = CommRing.add (rsq (CommRing.add nu (ofNat n))) a := by
    intro n
    refine Nat.strongRecOn (motive := fun n => 1 ≤ n → rsq (x n) = CommRing.add (rsq (CommRing.add nu (ofNat n))) a) n ?_
    intro n ih hn
    match n with
    | 0 => omega
    | 1 =>
      dsimp only [a, rsub]
      rw [CommRing.add_comm (rsq (CommRing.add nu (ofNat 1))),
          CommRing.add_assoc, CommRing.add_left_neg, CommRing.add_zero]
    | 2 =>
      have hsq2 : rsq (CommRing.add nu (ofNat 2)) =
                  CommRing.add (rsq (CommRing.add nu (ofNat 1)))
                               (CommRing.add (CommRing.mul (ofNat 2) nu) (ofNat 3)) := by
        apply Fin.ext
        change ((nu.val + (ofNat (A := ZMod (p * p)) 2).val) % (p * p) *
                ((nu.val + (ofNat (A := ZMod (p * p)) 2).val) % (p * p))) % (p * p) =
               (((nu.val + (ofNat (A := ZMod (p * p)) 1).val) % (p * p) *
                 ((nu.val + (ofNat (A := ZMod (p * p)) 1).val) % (p * p))) % (p * p) +
                (((ofNat (A := ZMod (p * p)) 2).val * nu.val) % (p * p) +
                 (ofNat (A := ZMod (p * p)) 3).val) % (p * p)) % (p * p)
        rw [zmod_ofNat_val _ hm 2, zmod_ofNat_val _ hm 1, zmod_ofNat_val _ hm 3]
        simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
        have hval2 : (nu.val + 2) * (nu.val + 2) =
                     (nu.val + 1) * (nu.val + 1) + (2 * nu.val + 3) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        rw [hval2]
      rw [hsq2, h2nu]
      dsimp only [a, rsub]
      -- Simplify: ((ν+1)² + (((x₂² + -x₁²) + -3) + 3)) + (x₁² + -(ν+1)²) = x₂²
      rw [CommRing.add_assoc (CommRing.add (rsq (x 2)) (CommRing.neg (rsq (x 1)))) (CommRing.neg (ofNat 3)) (ofNat 3),
          CommRing.add_left_neg, CommRing.add_zero]
      let s1 := rsq (CommRing.add nu (ofNat 1))
      change rsq (x 2) = CommRing.add (CommRing.add s1 (CommRing.add (rsq (x 2)) (CommRing.neg (rsq (x 1)))))
                                      (CommRing.add (rsq (x 1)) (CommRing.neg s1))
      rw [CommRing.add_comm s1, CommRing.add_assoc, ← CommRing.add_assoc s1,
          CommRing.add_comm s1 (rsq (x 1)), CommRing.add_assoc (rsq (x 1)),
          add_right_neg, CommRing.add_zero, CommRing.add_assoc,
          CommRing.add_left_neg, CommRing.add_zero]
    | k + 3 =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hk2 : 1 ≤ k + 2 := by omega
      have ih1 := ih (k + 1) (by omega) hk1
      have ih2 := ih (k + 2) (by omega) hk2
      have hstep := buchi_step_solve (hx (k + 1) hk1)
      rw [hstep, ih1, ih2]
      exact hquad_step (k + 1)
  -- Step 4: Prove p ∣ a.val (Hensley / Proposition 12.1 argument mod p)
  have hpa : p ∣ a.val := by
    apply Classical.byContradiction
    intro hndvd
    -- For every k ∈ Nat, k² + a.val is a square modulo p
    have hshift : ∀ k : Nat, ∃ y : Nat, (k * k + a.val) % p = (y * y) % p := by
      intro k
      -- Choose n ∈ {1, ..., p} with (nu.val + n) ≡ k (mod p)
      let r := (k % p + p - (nu.val % p)) % p
      let n := if r = 0 then p else r
      have hn1 : 1 ≤ n := by
        dsimp only [n]
        split
        · omega
        · omega
      have hcongr : (nu.val + n) % p = k % p := by
        have hnr : n % p = r % p := by
          dsimp only [n]
          split
          · rename_i hr0; rw [hr0, Nat.mod_self, Nat.zero_mod]
          · rfl
        rw [Nat.add_mod, hnr]
        dsimp only [r]
        rw [Nat.mod_mod]
        have h1 : nu.val % p + (k % p + p - nu.val % p) = k % p + p := by
          have := Nat.mod_lt nu.val (by omega : p > 0)
          omega
        rw [Nat.add_mod_mod, h1, Nat.add_mod_right, Nat.mod_mod]
      have hq := hquad n hn1
      have hqval : ((rsq (x n)).val) % p = (CommRing.add (rsq (CommRing.add nu (ofNat n))) a).val % p :=
        congrArg (fun z : ZMod (p * p) => z.val % p) hq
      -- Simplify both sides mod p (using p ∣ p * p)
      have hmod_pp : ∀ t : Nat, (t % (p * p)) % p = t % p := fun t =>
        Nat.mod_mod_of_dvd t (Nat.dvd_mul_right p p)
      have hlhs : (rsq (x n)).val % p = ((x n).val * (x n).val) % p := by
        change ((x n).val * (x n).val % (p * p)) % p = _
        exact hmod_pp _
      have hrhs : (CommRing.add (rsq (CommRing.add nu (ofNat n))) a).val % p =
                  (k * k + a.val) % p := by
        change ((((nu.val + (ofNat (A := ZMod (p * p)) n).val) % (p * p) *
                  ((nu.val + (ofNat (A := ZMod (p * p)) n).val) % (p * p))) % (p * p) + a.val) % (p * p)) % p = _
        rw [zmod_ofNat_val _ hm n, hmod_pp]
        rw [Nat.add_mod, hmod_pp, Nat.mul_mod, hmod_pp]
        have hinner : (nu.val + n % (p * p)) % p = k % p := by
          rw [Nat.add_mod, hmod_pp, ← Nat.add_mod, hcongr]
        rw [hinner, ← Nat.mul_mod, ← Nat.add_mod]
      rw [hlhs, hrhs] at hqval
      exact ⟨(x n).val, hqval.symm⟩
    -- By induction on m, m * a.val is a square mod p for all m
    have hma_sq : ∀ m : Nat, ∃ y : Nat, (m * a.val) % p = (y * y) % p := by
      intro m
      induction m with
      | zero => exact ⟨0, by simp⟩
      | succ m ih =>
        obtain ⟨y, hy⟩ := ih
        obtain ⟨z, hz⟩ := hshift y
        refine ⟨z, ?_⟩
        rw [Nat.succ_mul, Nat.add_mod, hy, ← Nat.add_mod, hz]
    -- Since p ∤ a.val, squaring f : Fin p → Fin p is surjective
    obtain ⟨u, hu⟩ := exists_mod_inv hp.1 hndvd
    let f : Fin p → Fin p := fun y => ⟨(y.val * y.val) % p, Nat.mod_lt _ (by omega)⟩
    have hsurj : ∀ r : Fin p, ∃ y : Fin p, f y = r := by
      intro r
      obtain ⟨y, hy⟩ := hma_sq (r.val * u)
      refine ⟨⟨y % p, Nat.mod_lt _ (by omega)⟩, ?_⟩
      apply Fin.ext
      dsimp only [f]
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← hy]
      have h1 : r.val * u * a.val = r.val * (a.val * u) := by
        rw [Nat.mul_assoc, Nat.mul_comm u a.val]
      rw [h1, Nat.mul_mod, hu, Nat.mul_one, Nat.mod_mod, Nat.mod_eq_of_lt r.isLt]
    -- By finite pigeonhole, f is injective, contradicting f(1) = f(p - 1)
    have hinj := surj_imp_inj_fin hsurj
    have h1eq : f ⟨1, by omega⟩ = f ⟨p - 1, by omega⟩ := by
      apply Fin.ext
      dsimp only [f]
      have hpm1 : (p - 1) * (p - 1) + 2 * p = p * p + 1 := by
        rw [Nat.mul_sub_left_distrib, Nat.sub_mul, Nat.sub_mul, Nat.one_mul, Nat.mul_one]
        have : p * p ≥ p := Nat.le_mul_of_pos_right p (by omega)
        have : p * p ≥ 2 * p := by
          have : 2 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
          exact this
        omega
      have hmod1 : ((p - 1) * (p - 1)) % p = ((p - 1) * (p - 1) + 2 * p) % p := by
        rw [Nat.add_mul_mod_self_right]
      rw [hmod1, hpm1, Nat.mul_comm p p, Nat.add_comm (p * p) 1, Nat.add_mul_mod_self_right]
    have hcontra := congrArg Fin.val (hinj ⟨1, by omega⟩ ⟨p - 1, by omega⟩ h1eq)
    dsimp at hcontra
    omega
  -- Step 5: Prove p² ∣ a.val (so a = 0 in Z / p²Z)
  have ha0 : a = CommRing.zero := by
    let n0 : Nat := p - (nu.val % p)
    have hn0_ge1 : 1 ≤ n0 := by
      have := Nat.mod_lt nu.val (by omega : p > 0)
      omega
    have hdiv_nu : p ∣ (nu.val + n0) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod]
      have hlt : nu.val % p < p := Nat.mod_lt nu.val (by omega : p > 0)
      by_cases h0 : nu.val % p = 0
      · dsimp only [n0]; rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
      · have hn0_lt : n0 < p := by omega
        rw [Nat.mod_eq_of_lt hn0_lt]
        have hsum : nu.val % p + n0 = p := by omega
        rw [hsum, Nat.mod_self]
    have hdiv_sq : p * p ∣ (nu.val + n0) * (nu.val + n0) := by
      rcases hdiv_nu with ⟨k, hk⟩
      exact ⟨k * k, by rw [hk]; rw [Nat.mul_assoc, Nat.mul_left_comm k p k, ← Nat.mul_assoc]⟩
    have hnu_sq_zero : rsq (CommRing.add nu (ofNat n0)) = CommRing.zero := by
      apply Fin.ext
      change ((nu.val + (ofNat (A := ZMod (p * p)) n0).val) % (p * p) *
              ((nu.val + (ofNat (A := ZMod (p * p)) n0).val) % (p * p))) % (p * p) = 0
      rw [zmod_ofNat_val _ hm n0, Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
      exact Nat.mod_eq_zero_of_dvd hdiv_sq
    have hqn0 := hquad n0 hn0_ge1
    rw [hnu_sq_zero, CommRing.zero_add] at hqn0
    -- So (x n0)² = a in Z / p²Z, hence p ∣ (x n0).val²
    have hpx2 : p ∣ (x n0).val * (x n0).val := by
      have hval : ((x n0).val * (x n0).val) % (p * p) = a.val := congrArg Fin.val hqn0
      have hmodp : ((x n0).val * (x n0).val) % p = 0 := by
        have := Nat.mod_mod_of_dvd ((x n0).val * (x n0).val) (Nat.dvd_mul_right p p)
        rw [hval] at this
        rw [← this, Nat.mod_eq_zero_of_dvd hpa]
      exact Nat.dvd_of_mod_eq_zero hmodp
    have hpx : p ∣ (x n0).val := by
      rcases prime_dvd_mul hp.1 hpx2 with h | h <;> exact h
    have hpp_x2 : p * p ∣ (x n0).val * (x n0).val := by
      rcases hpx with ⟨k, hk⟩
      exact ⟨k * k, by rw [hk, Nat.mul_assoc, Nat.mul_left_comm k p k, ← Nat.mul_assoc]⟩
    have hxn0_zero : rsq (x n0) = CommRing.zero := by
      apply Fin.ext
      change ((x n0).val * (x n0).val) % (p * p) = 0
      exact Nat.mod_eq_zero_of_dvd hpp_x2
    rw [← hqn0, hxn0_zero]
  -- Step 6: Conclude x_n² = (ν + n)² for all n ≥ 1
  refine ⟨nu, fun n hn => ?_⟩
  rw [hquad n hn, ha0, CommRing.add_zero]

/-- For every odd prime p and every M with 2 ≤ M ≤ p - 1, there exists a non-trivial
    M-term Büchi sequence in Z / p²Z. -/
theorem zmodsq_fin_nontrivial {p M : Nat} (hp : IsOddPrime p) (hM2 : 2 ≤ M) (hMp : M ≤ p - 1) :
    letI : CommRing (ZMod (p * p)) := mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)
    ∃ x : Nat → ZMod (p * p), IsBuchiSeqFin M x ∧ ¬ IsTrivialFin M x := by
  letI : CommRing (ZMod (p * p)) := mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)
  have hm : p * p ≥ 2 := oddPrime_sq_ge2 hp
  have hp_pos : p ≥ 3 := hp.2
  -- For each n with 1 ≤ n ≤ p - 1, p ∤ 2n, so pick u_n with (2n * u_n) % p = 1
  have hinv : ∀ n : Nat, 1 ≤ n → n ≤ p - 1 → ∃ u : Nat, (2 * n * u) % p = 1 := by
    intro n hn1 hnp
    apply exists_mod_inv hp.1
    intro hdvd
    rcases prime_dvd_mul hp.1 hdvd with h2 | hn
    · have := Nat.le_of_dvd (by omega) h2; omega
    · have := Nat.le_of_dvd (by omega) hn; omega
  let x : Nat → ZMod (p * p) := fun n =>
    if h : 1 ≤ n ∧ n ≤ p - 1 then
      let u := Classical.choose (hinv n h.1 h.2)
      ⟨(n + p * u) % (p * p), Nat.mod_lt _ (by omega)⟩
    else CommRing.zero
  -- Key property: for 1 ≤ n ≤ p - 1, (x n)² = (n² + p) mod p²
  have hx_sq : ∀ n : Nat, 1 ≤ n → n ≤ p - 1 →
      (rsq (x n)).val = (n * n + p) % (p * p) := by
    intro n hn1 hnp
    have hcond : 1 ≤ n ∧ n ≤ p - 1 := ⟨hn1, hnp⟩
    have hu : (2 * n * Classical.choose (hinv n hn1 hnp)) % p = 1 :=
      Classical.choose_spec (hinv n hn1 hnp)
    let u := Classical.choose (hinv n hn1 hnp)
    have hu' : (2 * n * u) % p = 1 := hu
    have hxv : (x n).val = (n + p * u) % (p * p) := by
      dsimp only [x]
      split
      · rfl
      · contradiction
    change ((x n).val * (x n).val) % (p * p) = (n * n + p) % (p * p)
    rw [hxv, Nat.mod_mul_mod, Nat.mul_mod_mod]
    have hexp : (n + p * u) * (n + p * u) = n * n + p * (2 * n * u) + (u * u) * (p * p) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h1 : n * (p * u) + (p * u) * n = p * (2 * n * u) := by
        have ha : (p * u) * n = n * (p * u) := Nat.mul_comm _ _
        rw [ha]
        have hb : n * (p * u) + n * (p * u) = 2 * (n * (p * u)) := by omega
        rw [hb, Nat.mul_left_comm n p u, ← Nat.mul_assoc 2 p (n * u),
            Nat.mul_comm 2 p, Nat.mul_assoc p 2 (n * u), ← Nat.mul_assoc 2 n u]
      have h2 : (p * u) * (p * u) = (u * u) * (p * p) := by
        rw [Nat.mul_assoc p u (p * u), Nat.mul_left_comm u p u, ← Nat.mul_assoc p p (u * u),
            Nat.mul_comm (p * p) (u * u)]
      omega
    rw [hexp, Nat.add_mul_mod_self_right]
    have hdiv := Nat.div_add_mod (2 * n * u) p
    rw [hu'] at hdiv
    let q := (2 * n * u) / p
    have h2nu : 2 * n * u = p * q + 1 := hdiv.symm
    rw [h2nu, Nat.mul_add, Nat.mul_one]
    have hre : n * n + (p * (p * q) + p) = (n * n + p) + q * (p * p) := by
      have : p * (p * q) = q * (p * p) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (p * p) q]
      omega
    rw [hre, Nat.add_mul_mod_self_right]
  refine ⟨x, ?_, ?_⟩
  · -- Verify IsBuchiSeqFin M x
    intro n hn1 hn2
    have h1 : n ≤ p - 1 := by omega
    have h2 : n + 1 ≤ p - 1 := by omega
    have h3 : n + 2 ≤ p - 1 := by omega
    -- Show x_{n+2}² + x_n² = 2 * x_{n+1}² + 2, then rearrange
    have heq : CommRing.add (rsq (x (n + 2))) (rsq (x n)) =
               CommRing.add (CommRing.mul (ofNat 2) (rsq (x (n + 1)))) (ofNat 2) := by
      apply Fin.ext
      change ((rsq (x (n + 2))).val + (rsq (x n)).val) % (p * p) =
             (((ofNat (A := ZMod (p * p)) 2).val * (rsq (x (n + 1))).val) % (p * p) +
              (ofNat (A := ZMod (p * p)) 2).val) % (p * p)
      rw [hx_sq (n + 2) (by omega) h3, hx_sq n hn1 h1, hx_sq (n + 1) (by omega) h2,
          zmod_ofNat_val _ hm 2]
      simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
      have hpoly : (n + 2) * (n + 2) + p + (n * n + p) =
                   2 * ((n + 1) * (n + 1) + p) + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add 2 ((n + 1) * (n + 1)) p,
            Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      rw [hpoly]
    unfold rsub
    rw [CommRing.add_assoc, CommRing.add_comm (CommRing.neg (CommRing.mul (ofNat 2) (rsq (x (n + 1))))),
        ← CommRing.add_assoc, heq, CommRing.add_comm (CommRing.mul (ofNat 2) (rsq (x (n + 1)))),
        CommRing.add_assoc, add_right_neg, CommRing.add_zero]
  · -- Verify ¬ IsTrivialFin M x
    rintro ⟨c, hc⟩
    have hc1 := congrArg Fin.val (hc 1 (by omega) (by omega))
    have hc2 := congrArg Fin.val (hc 2 (by omega) (by omega))
    rw [hx_sq 1 (by omega) (by omega)] at hc1
    rw [hx_sq 2 (by omega) (by omega)] at hc2
    -- Convert hc1, hc2 to Int congruences mod p²:
    -- (c + 1)² ≡ 1 + p (mod p²) and (c + 2)² ≡ 4 + p (mod p²)
    have hmod1 : ((c.val + 1) * (c.val + 1)) % (p * p) = (1 + p) % (p * p) := by
      have h1 : (rsq (CommRing.add c (ofNat 1))).val = ((c.val + 1) * (c.val + 1)) % (p * p) := by
        change ((c.val + (ofNat (A := ZMod (p * p)) 1).val) % (p * p) *
                ((c.val + (ofNat (A := ZMod (p * p)) 1).val) % (p * p))) % (p * p) = _
        rw [zmod_ofNat_val _ hm 1]
        simp only [Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
      rw [← h1, ← hc1]
    have hmod2 : ((c.val + 2) * (c.val + 2)) % (p * p) = (4 + p) % (p * p) := by
      have h2 : (rsq (CommRing.add c (ofNat 2))).val = ((c.val + 2) * (c.val + 2)) % (p * p) := by
        change ((c.val + (ofNat (A := ZMod (p * p)) 2).val) % (p * p) *
                ((c.val + (ofNat (A := ZMod (p * p)) 2).val) % (p * p))) % (p * p) = _
        rw [zmod_ofNat_val _ hm 2]
        simp only [Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
      rw [← h2, ← hc2]
    -- Subtract: (c + 2)² = (c + 1)² + 2c + 3, so (1 + p + 2c + 3) ≡ 4 + p (mod p²), hence 2c ≡ 0 (mod p²)
    have h2c_mod : (2 * c.val) % (p * p) = 0 := by
      have hexp : (c.val + 2) * (c.val + 2) = (c.val + 1) * (c.val + 1) + (2 * c.val + 3) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have h3 : (1 + p + (2 * c.val + 3)) % (p * p) = (4 + p) % (p * p) := by
        rw [Nat.add_mod (1 + p), ← hmod1, ← Nat.add_mod, ← hexp, hmod2]
      have h4 : ((4 + p) + 2 * c.val) % (p * p) = (4 + p) % (p * p) := by
        have : 1 + p + (2 * c.val + 3) = (4 + p) + 2 * c.val := by omega
        rw [← this, h3]
      -- Cancel (4 + p) mod p² via Int
      let pp : Nat := p * p
      have h4' : ((4 + p) + 2 * c.val) % pp = (4 + p) % pp := h4
      have hint : (((4 + p : Nat) : Int) + ((2 * c.val : Nat) : Int)) % (pp : Int) =
                  ((4 + p : Nat) : Int) % (pp : Int) := by
        rw [← Int.natCast_add, ← Int.natCast_emod, ← Int.natCast_emod, h4']
      have hdiff : ((2 * c.val : Nat) : Int) % (pp : Int) = 0 := by
        have hsub := congrArg (fun t : Int => (t - ((4 + p : Nat) : Int)) % (pp : Int)) hint
        have hl : ((((4 + p : Nat) : Int) + ((2 * c.val : Nat) : Int)) % (pp : Int) - ((4 + p : Nat) : Int)) % (pp : Int) =
                  ((2 * c.val : Nat) : Int) % (pp : Int) := by
          rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
          have : ((4 + p : Nat) : Int) + ((2 * c.val : Nat) : Int) - ((4 + p : Nat) : Int) =
                 ((2 * c.val : Nat) : Int) := by omega
          rw [this]
        have hr : (((4 + p : Nat) : Int) % (pp : Int) - ((4 + p : Nat) : Int)) % (pp : Int) = 0 := by
          rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, Int.sub_self, Int.zero_emod]
        rw [hl, hr] at hsub
        exact hsub
      rw [← Int.natCast_emod] at hdiff
      exact Int.ofNat.inj hdiff
    -- Since p² is odd and c.val < p², 2 * c.val % p² = 0 forces c.val = 0
    have hc0 : c.val = 0 := by
      have hp_odd : p % 2 = 1 := oddPrime_mod_two hp
      have hpp_odd : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hp_odd]
      have hlt : c.val < p * p := c.isLt
      have h2lt : 2 * c.val < 2 * (p * p) := by omega
      rcases Nat.dvd_of_mod_eq_zero h2c_mod with ⟨k, hk⟩
      match k with
      | 0 => omega
      | 1 =>
        have : 2 * c.val = p * p := by omega
        omega
      | k + 2 =>
        have : (p * p) * (k + 2) ≥ 2 * (p * p) := by
          rw [Nat.mul_add, Nat.mul_comm (p * p) 2]; omega
        omega
    -- Substitute c.val = 0 into hmod1: 1 % p² = (1 + p) % p², impossible since 1 + p < p²
    rw [hc0] at hmod1
    have hlt1 : 1 < p * p := by omega
    have hlt1p : 1 + p < p * p := by
      have : 3 * p ≤ p * p := Nat.mul_le_mul_right p hp_pos
      omega
    rw [Nat.zero_add, Nat.mul_one, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt1p] at hmod1
    omega

-- ============================================================================
-- Section 6: The Type 2 Ring R = ∏_{p ≥ 3 prime} (Z / p²Z)
-- Resolution of Section 13, Problem 6 (p. 139)
-- ============================================================================

def Type2Ring : Type := (p : Nat) → IsOddPrime p → ZMod (p * p)

instance instCommRingType2Ring : CommRing Type2Ring where
  zero := fun p hp => (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).zero
  one := fun p hp => (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).one
  add a b := fun p hp => (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).add (a p hp) (b p hp)
  neg a := fun p hp => (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).neg (a p hp)
  mul a b := fun p hp => (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).mul (a p hp) (b p hp)
  add_assoc a b c := funext fun p => funext fun hp =>
    (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).add_assoc (a p hp) (b p hp) (c p hp)
  zero_add a := funext fun p => funext fun hp =>
    (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).zero_add (a p hp)
  add_zero a := funext fun p => funext fun hp =>
    (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).add_zero (a p hp)
  add_left_neg a := funext fun p => funext fun hp =>
    (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).add_left_neg (a p hp)
  add_comm a b := funext fun p => funext fun hp =>
    (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).add_comm (a p hp) (b p hp)
  mul_assoc a b c := funext fun p => funext fun hp =>
    (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).mul_assoc (a p hp) (b p hp) (c p hp)
  one_mul a := funext fun p => funext fun hp =>
    (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).one_mul (a p hp)
  mul_one a := funext fun p => funext fun hp =>
    (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).mul_one (a p hp)
  mul_comm a b := funext fun p => funext fun hp =>
    (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).mul_comm (a p hp) (b p hp)
  left_distrib a b c := funext fun p => funext fun hp =>
    (mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)).left_distrib (a p hp) (b p hp) (c p hp)

theorem type2Ring_ofNat_coord (n : Nat) (p : Nat) (hp : IsOddPrime p) :
    letI : CommRing (ZMod (p * p)) := mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)
    ofNat (A := Type2Ring) n p hp = ofNat (A := ZMod (p * p)) n := by
  letI : CommRing (ZMod (p * p)) := mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)
  induction n with
  | zero => rfl
  | succ n ih =>
    change CommRing.add (ofNat (A := Type2Ring) n p hp) CommRing.one =
           CommRing.add (ofNat (A := ZMod (p * p)) n) CommRing.one
    rw [ih]

theorem type2Ring_hasCharZero : HasCharZero Type2Ring := by
  intro n hn heq
  obtain ⟨p, hp_gt, hp⟩ := exists_oddPrime_gt n
  have hc := congrFun (congrFun heq p) hp
  rw [type2Ring_ofNat_coord n p hp] at hc
  have hval := congrArg Fin.val hc
  rw [zmod_ofNat_val (p * p) (oddPrime_sq_ge2 hp) n] at hval
  have hlt : n < p * p := by
    have : p ≤ p * p := Nat.le_mul_of_pos_right p (by have := hp.2; omega)
    omega
  rw [Nat.mod_eq_of_lt hlt] at hval
  change n = 0 at hval
  omega

theorem type2Ring_isType2 : IsType2 Type2Ring := by
  constructor
  · -- For every M ≥ 2, there is a non-trivial M-term Büchi sequence in Type2Ring
    intro M hM2
    obtain ⟨p0, hp0_gt, hp0⟩ := exists_oddPrime_gt M
    have hMp0 : M ≤ p0 - 1 := by omega
    obtain ⟨y, hyB, hyNT⟩ := zmodsq_fin_nontrivial hp0 hM2 hMp0
    -- Embed y at coordinate p0 and put the trivial sequence (n) at all other coordinates
    let x : Nat → Type2Ring := fun n p hp =>
      if h : p = p0 then
        h ▸ y n
      else
        letI : CommRing (ZMod (p * p)) := mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)
        ofNat (A := ZMod (p * p)) n
    refine ⟨x, ?_, ?_⟩
    · -- Verify IsBuchiSeqFin M x coordinatewise
      intro n hn1 hn2
      funext p hp
      letI : CommRing (ZMod (p * p)) := mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)
      by_cases h : p = p0
      · subst h
        have hx_eq : ∀ k : Nat, x k p hp = y k := fun k => by
          dsimp only [x]; simp only [dite_true]
        change CommRing.add (rsub (rsq (x (n + 2) p hp))
                (CommRing.mul (ofNat (A := Type2Ring) 2 p hp) (rsq (x (n + 1) p hp))))
                (rsq (x n p hp)) = ofNat (A := Type2Ring) 2 p hp
        rw [hx_eq, hx_eq, hx_eq, type2Ring_ofNat_coord]
        exact hyB n hn1 hn2
      · have hx_eq : ∀ k : Nat, x k p hp = ofNat (A := ZMod (p * p)) k := fun k => by
          dsimp only [x]; simp only [h, dite_false]
        change CommRing.add (rsub (rsq (x (n + 2) p hp))
                (CommRing.mul (ofNat (A := Type2Ring) 2 p hp) (rsq (x (n + 1) p hp))))
                (rsq (x n p hp)) = ofNat (A := Type2Ring) 2 p hp
        rw [hx_eq, hx_eq, hx_eq, type2Ring_ofNat_coord]
        -- Trivial sequence (n) satisfies (n+2)² - 2(n+1)² + n² = 2 in ZMod (p*p)
        have htriv : CommRing.add (rsq (ofNat (A := ZMod (p * p)) (n + 2)))
                                  (rsq (ofNat (A := ZMod (p * p)) n)) =
                     CommRing.add (CommRing.mul (ofNat (A := ZMod (p * p)) 2)
                                                (rsq (ofNat (A := ZMod (p * p)) (n + 1))))
                                  (ofNat (A := ZMod (p * p)) 2) := by
          apply Fin.ext
          have hm := oddPrime_sq_ge2 hp
          change (((ofNat (A := ZMod (p * p)) (n + 2)).val * (ofNat (A := ZMod (p * p)) (n + 2)).val) % (p * p) +
                  ((ofNat (A := ZMod (p * p)) n).val * (ofNat (A := ZMod (p * p)) n).val) % (p * p)) % (p * p) =
                 (((ofNat (A := ZMod (p * p)) 2).val *
                   (((ofNat (A := ZMod (p * p)) (n + 1)).val * (ofNat (A := ZMod (p * p)) (n + 1)).val) % (p * p))) % (p * p) +
                  (ofNat (A := ZMod (p * p)) 2).val) % (p * p)
          rw [zmod_ofNat_val _ hm (n + 2), zmod_ofNat_val _ hm n,
              zmod_ofNat_val _ hm (n + 1), zmod_ofNat_val _ hm 2]
          simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
          have hpoly : (n + 2) * (n + 2) + n * n = 2 * ((n + 1) * (n + 1)) + 2 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          rw [hpoly]
        unfold rsub
        rw [CommRing.add_assoc,
            CommRing.add_comm (CommRing.neg (CommRing.mul (ofNat (A := ZMod (p * p)) 2) (rsq (ofNat (A := ZMod (p * p)) (n + 1))))),
            ← CommRing.add_assoc, htriv,
            CommRing.add_comm (CommRing.mul (ofNat (A := ZMod (p * p)) 2) (rsq (ofNat (A := ZMod (p * p)) (n + 1)))),
            CommRing.add_assoc, add_right_neg, CommRing.add_zero]
    · -- Verify ¬ IsTrivialFin M x by projecting to coordinate p0
      rintro ⟨c, hc⟩
      apply hyNT
      letI : CommRing (ZMod (p0 * p0)) := mkCommRingZMod (p0 * p0) (oddPrime_sq_ge2 hp0)
      refine ⟨c p0 hp0, fun n hn1 hnM => ?_⟩
      have hcn := congrFun (congrFun (hc n hn1 hnM) p0) hp0
      have hxn : x n p0 hp0 = y n := by dsimp only [x]; simp only [dite_true]
      change rsq (x n p0 hp0) = rsq (CommRing.add (c p0 hp0) (ofNat (A := Type2Ring) n p0 hp0)) at hcn
      rw [hxn, type2Ring_ofNat_coord] at hcn
      exact hcn
  · -- Every infinite Büchi sequence in Type2Ring is trivial
    intro x hx
    have hcoord : ∀ p : Nat, ∀ hp : IsOddPrime p,
        letI : CommRing (ZMod (p * p)) := mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)
        IsTrivialInf (fun n => x n p hp) := by
      intro p hp
      apply zmodsq_inf_trivial hp
      intro n hn
      letI : CommRing (ZMod (p * p)) := mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)
      have hxn := congrFun (congrFun (hx n hn) p) hp
      change CommRing.add (rsub (rsq (x (n + 2) p hp))
              (CommRing.mul (ofNat (A := Type2Ring) 2 p hp) (rsq (x (n + 1) p hp))))
              (rsq (x n p hp)) = ofNat (A := Type2Ring) 2 p hp at hxn
      rw [type2Ring_ofNat_coord] at hxn
      exact hxn
    -- Assemble c ∈ Type2Ring coordinatewise via Classical.choose
    let c : Type2Ring := fun p hp => Classical.choose (hcoord p hp)
    refine ⟨c, fun n hn => ?_⟩
    funext p hp
    letI : CommRing (ZMod (p * p)) := mkCommRingZMod (p * p) (oddPrime_sq_ge2 hp)
    change rsq (x n p hp) = rsq (CommRing.add (c p hp) (ofNat (A := Type2Ring) n p hp))
    rw [type2Ring_ofNat_coord]
    exact Classical.choose_spec (hcoord p hp) n hn

/-- Main Theorem 1: Complete resolution of Section 13, Problem 6 (p. 139) of
    Pasten–Pheidas–Vidaux (2010): Type2Ring is a characteristic-0 commutative
    ring with unit of Type 2 (so B²(Type2Ring) has a negative answer, yet
    no infinite non-trivial Büchi sequence exists). -/
theorem section_13_problem_6 :
    HasCharZero Type2Ring ∧ IsType2 Type2Ring ∧ ¬ BuchiPositive Type2Ring :=
  ⟨type2Ring_hasCharZero, type2Ring_isType2, isType2_not_buchiPositive type2Ring_isType2⟩

-- ============================================================================
-- Section 7: Open Problem 5.1 (2) — Two Type 1 Rings Whose Intersection Is Type 2
-- ============================================================================

instance instCommRingZMod4 : CommRing (ZMod 4) := mkCommRingZMod 4 (by omega)
instance instCommRingZMod2 : CommRing (ZMod 2) := mkCommRingZMod 2 (by omega)

/-- Every infinite Büchi sequence in Z / 4Z is trivial (cf. Pasten–Pheidas–Vidaux p. 122). -/
theorem zmod4_inf_trivial (z : Nat → ZMod 4) (hz : IsBuchiSeqInf z) : IsTrivialInf z := by
  -- Squares in Z / 4Z are 0 and 1
  have hsq_cases : ∀ a : ZMod 4, (rsq a).val = 0 ∨ (rsq a).val = 1 := by
    intro ⟨v, hv⟩
    change (v * v) % 4 = 0 ∨ (v * v) % 4 = 1
    match v with
    | 0 => left; rfl
    | 1 => right; rfl
    | 2 => left; rfl
    | 3 => right; rfl
  -- Recurrence in Z / 4Z: (z_{n+2}² + z_n²) % 4 = (2 * z_{n+1}² + 2) % 4
  have hstep : ∀ n : Nat, 1 ≤ n →
      ((rsq (z (n + 2))).val + (rsq (z n)).val) % 4 = (2 * (rsq (z (n + 1))).val + 2) % 4 := by
    intro n hn
    have h := buchi_step_solve (hz n hn)
    have hval := congrArg Fin.val h
    have h0 : (rsq (z n)).val < 4 := (rsq (z n)).isLt
    have h1 : (rsq (z (n + 1))).val < 4 := (rsq (z (n + 1))).isLt
    have h2 : (rsq (z (n + 2))).val < 4 := (rsq (z (n + 2))).isLt
    -- Check directly from hz n hn
    have hraw := congrArg Fin.val (hz n hn)
    change (((((rsq (z (n + 2))).val + (4 - (2 * (rsq (z (n + 1))).val) % 4 % 4) % 4) % 4) +
            (rsq (z n)).val) % 4) = 2 at hraw
    omega
  -- Prove by induction that for every n ≥ 1, z_n² alternates between 0 and 1
  rcases hsq_cases (z 1) with hz1 | hz1
  · -- z₁² = 0 forces z₂² = 1 (else z₃² ≡ 2 mod 4, impossible), and z_n² = (1 + n)²
    have hz2 : (rsq (z 2)).val = 1 := by
      rcases hsq_cases (z 2) with h2 | h2
      · exfalso
        have h3 := hstep 1 (by omega)
        change ((rsq (z 3)).val + (rsq (z 1)).val) % 4 = (2 * (rsq (z 2)).val + 2) % 4 at h3
        rw [hz1, h2] at h3
        rcases hsq_cases (z 3) with h3v | h3v <;> omega
      · exact h2
    refine ⟨⟨1, by omega⟩, fun n hn => ?_⟩
    have hind : ∀ n : Nat, 1 ≤ n → (rsq (z n)).val = ((1 + n) * (1 + n)) % 4 := by
      intro n
      refine Nat.strongRecOn (motive := fun n => 1 ≤ n → (rsq (z n)).val = ((1 + n) * (1 + n)) % 4) n ?_
      intro n ih hn
      match n with
      | 0 => omega
      | 1 => exact hz1
      | 2 => exact hz2
      | k + 3 =>
        have ih1 := ih (k + 1) (by omega) (by omega)
        have ih2 := ih (k + 2) (by omega) (by omega)
        have hs := hstep (k + 1) (by omega)
        change ((rsq (z (k + 3))).val + (rsq (z (k + 1))).val) % 4 =
               (2 * (rsq (z (k + 2))).val + 2) % 4 at hs
        rw [ih1, ih2] at hs
        have h3c := hsq_cases (z (k + 3))
        have hsq_par : ∀ m : Nat, (m * m) % 4 = if m % 2 = 0 then 0 else 1 := by
          intro m
          by_cases hm2 : m % 2 = 0
          · simp only [hm2, ite_true]
            have : m = 2 * (m / 2) := by omega
            rw [this]
            have : 2 * (m / 2) * (2 * (m / 2)) = 4 * ((m / 2) * (m / 2)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (m / 2) 2 (m / 2), ← Nat.mul_assoc]
            rw [this, Nat.mul_mod_right]
          · simp only [hm2, ite_false]
            have : m = 2 * (m / 2) + 1 := by omega
            rw [this]
            have : (2 * (m / 2) + 1) * (2 * (m / 2) + 1) =
                   4 * ((m / 2) * (m / 2) + (m / 2)) + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
              have : 2 * (m / 2) * (2 * (m / 2)) = 4 * ((m / 2) * (m / 2)) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (m / 2) 2 (m / 2), ← Nat.mul_assoc]
              omega
            rw [this, Nat.mul_add_mod]
        rw [hsq_par (1 + (k + 1)), hsq_par (1 + (k + 2))] at hs
        rw [hsq_par (1 + (k + 3))]
        by_cases hk : k % 2 = 0
        · have h1p : (1 + (k + 1)) % 2 = 0 := by omega
          have h2p : (1 + (k + 2)) % 2 ≠ 0 := by omega
          have h3p : (1 + (k + 3)) % 2 = 0 := by omega
          simp only [h1p, h2p, h3p, ite_true, ite_false] at hs ⊢
          rcases h3c with h3 | h3 <;> omega
        · have h1p : (1 + (k + 1)) % 2 ≠ 0 := by omega
          have h2p : (1 + (k + 2)) % 2 = 0 := by omega
          have h3p : (1 + (k + 3)) % 2 ≠ 0 := by omega
          simp only [h1p, h2p, h3p, ite_true, ite_false] at hs ⊢
          rcases h3c with h3 | h3 <;> omega
    apply Fin.ext
    rw [hind n hn]
    change ((1 + n) * (1 + n)) % 4 =
           (((1 + (ofNat (A := ZMod 4) n).val) % 4) * ((1 + (ofNat (A := ZMod 4) n).val) % 4)) % 4
    rw [zmod_ofNat_val 4 (by omega) n]
    simp only [Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
  · -- z₁² = 1 forces z₂² = 0 (else z₃² ≡ 3 mod 4, impossible), and z_n² = (0 + n)²
    have hz2 : (rsq (z 2)).val = 0 := by
      rcases hsq_cases (z 2) with h2 | h2
      · exact h2
      · exfalso
        have h3 := hstep 1 (by omega)
        change ((rsq (z 3)).val + (rsq (z 1)).val) % 4 = (2 * (rsq (z 2)).val + 2) % 4 at h3
        rw [hz1, h2] at h3
        rcases hsq_cases (z 3) with h3v | h3v <;> omega
    refine ⟨⟨0, by omega⟩, fun n hn => ?_⟩
    have hind : ∀ n : Nat, 1 ≤ n → (rsq (z n)).val = (n * n) % 4 := by
      intro n
      refine Nat.strongRecOn (motive := fun n => 1 ≤ n → (rsq (z n)).val = (n * n) % 4) n ?_
      intro n ih hn
      match n with
      | 0 => omega
      | 1 => exact hz1
      | 2 => exact hz2
      | k + 3 =>
        have ih1 := ih (k + 1) (by omega) (by omega)
        have ih2 := ih (k + 2) (by omega) (by omega)
        have hs := hstep (k + 1) (by omega)
        change ((rsq (z (k + 3))).val + (rsq (z (k + 1))).val) % 4 =
               (2 * (rsq (z (k + 2))).val + 2) % 4 at hs
        rw [ih1, ih2] at hs
        have h3c := hsq_cases (z (k + 3))
        have hsq_par : ∀ m : Nat, (m * m) % 4 = if m % 2 = 0 then 0 else 1 := by
          intro m
          by_cases hm2 : m % 2 = 0
          · simp only [hm2, ite_true]
            have : m = 2 * (m / 2) := by omega
            rw [this]
            have : 2 * (m / 2) * (2 * (m / 2)) = 4 * ((m / 2) * (m / 2)) := by
              rw [Nat.mul_assoc, Nat.mul_left_comm (m / 2) 2 (m / 2), ← Nat.mul_assoc]
            rw [this, Nat.mul_mod_right]
          · simp only [hm2, ite_false]
            have : m = 2 * (m / 2) + 1 := by omega
            rw [this]
            have : (2 * (m / 2) + 1) * (2 * (m / 2) + 1) =
                   4 * ((m / 2) * (m / 2) + (m / 2)) + 1 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
              have : 2 * (m / 2) * (2 * (m / 2)) = 4 * ((m / 2) * (m / 2)) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (m / 2) 2 (m / 2), ← Nat.mul_assoc]
              omega
            rw [this, Nat.mul_add_mod]
        rw [hsq_par (k + 1), hsq_par (k + 2)] at hs
        rw [hsq_par (k + 3)]
        by_cases hk : k % 2 = 0
        · have h1p : (k + 1) % 2 ≠ 0 := by omega
          have h2p : (k + 2) % 2 = 0 := by omega
          have h3p : (k + 3) % 2 ≠ 0 := by omega
          simp only [h1p, h2p, h3p, ite_true, ite_false] at hs ⊢
          rcases h3c with h3 | h3 <;> omega
        · have h1p : (k + 1) % 2 = 0 := by omega
          have h2p : (k + 2) % 2 ≠ 0 := by omega
          have h3p : (k + 3) % 2 = 0 := by omega
          simp only [h1p, h2p, h3p, ite_true, ite_false] at hs ⊢
          rcases h3c with h3 | h3 <;> omega
    apply Fin.ext
    rw [hind n hn]
    change (n * n) % 4 =
           (((0 + (ofNat (A := ZMod 4) n).val) % 4) * ((0 + (ofNat (A := ZMod 4) n).val) % 4)) % 4
    rw [zmod_ofNat_val 4 (by omega) n]
    simp only [Nat.zero_add, Nat.mod_mul_mod, Nat.mul_mod_mod]

/-- Ambient ring C = Type2Ring × (Z / 4Z) × (Z / 2Z) × (Z / 2Z). -/
structure AmbientRing where
  r : Type2Ring
  z : ZMod 4
  u : ZMod 2
  v : ZMod 2

theorem AmbientRing.ext {a b : AmbientRing}
    (hr : a.r = b.r) (hz : a.z = b.z) (hu : a.u = b.u) (hv : a.v = b.v) : a = b := by
  cases a; cases b; simp_all

instance instCommRingAmbientRing : CommRing AmbientRing where
  zero := ⟨CommRing.zero, CommRing.zero, CommRing.zero, CommRing.zero⟩
  one := ⟨CommRing.one, CommRing.one, CommRing.one, CommRing.one⟩
  add a b := ⟨CommRing.add a.r b.r, CommRing.add a.z b.z, CommRing.add a.u b.u, CommRing.add a.v b.v⟩
  neg a := ⟨CommRing.neg a.r, CommRing.neg a.z, CommRing.neg a.u, CommRing.neg a.v⟩
  mul a b := ⟨CommRing.mul a.r b.r, CommRing.mul a.z b.z, CommRing.mul a.u b.u, CommRing.mul a.v b.v⟩
  add_assoc _ _ _ := AmbientRing.ext
    (CommRing.add_assoc _ _ _) (CommRing.add_assoc _ _ _)
    (CommRing.add_assoc _ _ _) (CommRing.add_assoc _ _ _)
  zero_add _ := AmbientRing.ext
    (CommRing.zero_add _) (CommRing.zero_add _) (CommRing.zero_add _) (CommRing.zero_add _)
  add_zero _ := AmbientRing.ext
    (CommRing.add_zero _) (CommRing.add_zero _) (CommRing.add_zero _) (CommRing.add_zero _)
  add_left_neg _ := AmbientRing.ext
    (CommRing.add_left_neg _) (CommRing.add_left_neg _)
    (CommRing.add_left_neg _) (CommRing.add_left_neg _)
  add_comm _ _ := AmbientRing.ext
    (CommRing.add_comm _ _) (CommRing.add_comm _ _)
    (CommRing.add_comm _ _) (CommRing.add_comm _ _)
  mul_assoc _ _ _ := AmbientRing.ext
    (CommRing.mul_assoc _ _ _) (CommRing.mul_assoc _ _ _)
    (CommRing.mul_assoc _ _ _) (CommRing.mul_assoc _ _ _)
  one_mul _ := AmbientRing.ext
    (CommRing.one_mul _) (CommRing.one_mul _) (CommRing.one_mul _) (CommRing.one_mul _)
  mul_one _ := AmbientRing.ext
    (CommRing.mul_one _) (CommRing.mul_one _) (CommRing.mul_one _) (CommRing.mul_one _)
  mul_comm _ _ := AmbientRing.ext
    (CommRing.mul_comm _ _) (CommRing.mul_comm _ _)
    (CommRing.mul_comm _ _) (CommRing.mul_comm _ _)
  left_distrib _ _ _ := AmbientRing.ext
    (CommRing.left_distrib _ _ _) (CommRing.left_distrib _ _ _)
    (CommRing.left_distrib _ _ _) (CommRing.left_distrib _ _ _)

theorem ambientRing_ofNat (n : Nat) :
    ofNat (A := AmbientRing) n = ⟨ofNat n, ofNat n, ofNat n, ofNat n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change CommRing.add (ofNat (A := AmbientRing) n) CommRing.one = _
    rw [ih]
    rfl

theorem ambientRing_hasCharZero : HasCharZero AmbientRing := by
  intro n hn heq
  rw [ambientRing_ofNat] at heq
  have hr : ofNat (A := Type2Ring) n = CommRing.zero := congrArg AmbientRing.r heq
  exact type2Ring_hasCharZero n hn hr

/-- Unital subring A = { (r, z, u, z mod 2) } ⊆ C. -/
def SubringA : Subring AmbientRing where
  mem a := a.v.val = a.z.val % 2
  zero_mem := rfl
  one_mem := rfl
  add_mem {a b} ha hb := by
    change (a.v.val + b.v.val) % 2 = ((a.z.val + b.z.val) % 4) % 2
    rw [ha, hb, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), ← Nat.add_mod]
  neg_mem {a} ha := by
    change (2 - a.v.val % 2) % 2 = ((4 - a.z.val % 4) % 4) % 2
    have hza : a.z.val < 4 := a.z.isLt
    have hva : a.v.val < 2 := a.v.isLt
    omega
  mul_mem {a b} ha hb := by
    change (a.v.val * b.v.val) % 2 = ((a.z.val * b.z.val) % 4) % 2
    rw [ha, hb, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), ← Nat.mul_mod]

/-- Unital subring B = { (r, z, z mod 2, v) } ⊆ C. -/
def SubringB : Subring AmbientRing where
  mem a := a.u.val = a.z.val % 2
  zero_mem := rfl
  one_mem := rfl
  add_mem {a b} ha hb := by
    change (a.u.val + b.u.val) % 2 = ((a.z.val + b.z.val) % 4) % 2
    rw [ha, hb, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), ← Nat.add_mod]
  neg_mem {a} ha := by
    change (2 - a.u.val % 2) % 2 = ((4 - a.z.val % 4) % 4) % 2
    have hza : a.z.val < 4 := a.z.isLt
    have hua : a.u.val < 2 := a.u.isLt
    omega
  mul_mem {a b} ha hb := by
    change (a.u.val * b.u.val) % 2 = ((a.z.val * b.z.val) % 4) % 2
    rw [ha, hb, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), ← Nat.mul_mod]

/-- Helper: in any CommRing, the trivial sequence x_n = ofNat n satisfies the Büchi equation. -/
theorem ofNat_buchi_eq {A : Type u} [CommRing A] (n : Nat) :
    CommRing.add (rsub (rsq (ofNat (A := A) (n + 2)))
                       (CommRing.mul (ofNat (A := A) 2) (rsq (ofNat (A := A) (n + 1)))))
                 (rsq (ofNat (A := A) n)) = ofNat (A := A) 2 := by
  have htwo : ofNat (A := A) 2 = CommRing.add CommRing.one CommRing.one := by
    change CommRing.add (CommRing.add CommRing.zero CommRing.one) CommRing.one = _
    rw [CommRing.zero_add]
  let a : A := ofNat n
  have ha1 : ofNat (A := A) (n + 1) = CommRing.add a CommRing.one := rfl
  have ha2 : ofNat (A := A) (n + 2) = CommRing.add (CommRing.add a CommRing.one) CommRing.one := rfl
  have hsq_add : ∀ u v : A, rsq (CommRing.add u v) =
      CommRing.add (CommRing.add (rsq u) (CommRing.mul (ofNat 2) (CommRing.mul u v))) (rsq v) := by
    intro u v
    unfold rsq
    rw [CommRing.left_distrib, right_distrib, right_distrib, htwo, right_distrib,
        CommRing.one_mul, CommRing.mul_comm v u, ← CommRing.add_assoc]
    congr 1
    rw [CommRing.add_assoc]
  have hsq1 : rsq (CommRing.add a CommRing.one) =
      CommRing.add (CommRing.add (rsq a) (CommRing.mul (ofNat 2) a)) CommRing.one := by
    rw [hsq_add, CommRing.mul_one]
    have : rsq (CommRing.one (A := A)) = CommRing.one := CommRing.one_mul _
    rw [this]
  have hsq2 : rsq (CommRing.add (CommRing.add a CommRing.one) CommRing.one) =
      CommRing.add (CommRing.add (rsq (CommRing.add a CommRing.one))
                                 (CommRing.mul (ofNat 2) (CommRing.add a CommRing.one)))
                   CommRing.one := by
    rw [hsq_add, CommRing.mul_one]
    have : rsq (CommRing.one (A := A)) = CommRing.one := CommRing.one_mul _
    rw [this]
  have hsum : CommRing.add (rsq (ofNat (A := A) (n + 2))) (rsq (ofNat (A := A) n)) =
              CommRing.add (CommRing.mul (ofNat 2) (rsq (ofNat (A := A) (n + 1)))) (ofNat 2) := by
    rw [ha2, ha1, hsq2, CommRing.left_distrib (ofNat 2) a CommRing.one, CommRing.mul_one]
    rw [htwo, right_distrib CommRing.one CommRing.one (rsq (CommRing.add a CommRing.one)),
        CommRing.one_mul, ← htwo]
    let s1 := rsq (CommRing.add a CommRing.one)
    let t2a := CommRing.mul (ofNat 2) a
    change CommRing.add (CommRing.add (CommRing.add s1 (CommRing.add t2a (ofNat 2))) CommRing.one) (rsq a) =
           CommRing.add (CommRing.add s1 s1) (ofNat 2)
    have hrhs_eq : CommRing.add (CommRing.add s1 s1) (ofNat 2) =
                   CommRing.add (CommRing.add s1 (CommRing.add (CommRing.add (rsq a) t2a) CommRing.one)) (ofNat 2) := by
      congr 1; congr 1
    rw [hrhs_eq]
    rw [CommRing.add_assoc s1 (CommRing.add t2a (ofNat 2)) CommRing.one,
        CommRing.add_assoc s1 _ (rsq a),
        CommRing.add_assoc s1 (CommRing.add (CommRing.add (rsq a) t2a) CommRing.one) (ofNat 2)]
    congr 1
    rw [CommRing.add_assoc t2a (ofNat 2) CommRing.one,
        CommRing.add_comm (ofNat 2) CommRing.one,
        ← CommRing.add_assoc t2a CommRing.one (ofNat 2),
        CommRing.add_assoc (CommRing.add t2a CommRing.one) (ofNat 2) (rsq a),
        CommRing.add_comm (ofNat 2) (rsq a),
        ← CommRing.add_assoc (CommRing.add t2a CommRing.one) (rsq a) (ofNat 2)]
    congr 1
    rw [CommRing.add_assoc t2a CommRing.one (rsq a),
        CommRing.add_comm CommRing.one (rsq a),
        ← CommRing.add_assoc t2a (rsq a) CommRing.one,
        CommRing.add_comm t2a (rsq a)]
  unfold rsub
  rw [CommRing.add_assoc,
      CommRing.add_comm (CommRing.neg (CommRing.mul (ofNat 2) (rsq (ofNat (n + 1))))),
      ← CommRing.add_assoc, hsum,
      CommRing.add_comm (CommRing.mul (ofNat 2) (rsq (ofNat (n + 1)))),
      CommRing.add_assoc, add_right_neg, CommRing.add_zero]

/-- In Z / 2Z, the constant sequence (0, 0, 0, ...) is an infinite non-trivial Büchi sequence. -/
theorem zmod2_const_zero_buchi :
    IsBuchiSeqInf (A := ZMod 2) (fun _ => CommRing.zero) ∧
    ¬ IsTrivialInf (A := ZMod 2) (fun _ => CommRing.zero) := by
  constructor
  · intro _ _
    have h0 : rsq (CommRing.zero (A := ZMod 2)) = CommRing.zero := zero_mul _
    have h2 : ofNat (A := ZMod 2) 2 = CommRing.zero := by
      apply Fin.ext; rw [zmod_ofNat_val 2 (by omega) 2]; rfl
    change CommRing.add (rsub (rsq (CommRing.zero (A := ZMod 2)))
                              (CommRing.mul (ofNat 2) (rsq (CommRing.zero (A := ZMod 2)))))
                        (rsq (CommRing.zero (A := ZMod 2))) = ofNat 2
    rw [h0, h2, mul_zero, CommRing.add_zero]
    exact add_right_neg CommRing.zero
  · rintro ⟨c, hc⟩
    have h1 := congrArg Fin.val (hc 1 (by omega))
    have h2 := congrArg Fin.val (hc 2 (by omega))
    rcases c with ⟨cv, hcv⟩
    match cv with
    | 0 => cases h1
    | 1 => cases h2

theorem subringA_isType1 : IsType1 (Subtype SubringA.mem) := by
  have hmem : ∀ n : Nat, SubringA.mem ⟨ofNat n, ofNat n, CommRing.zero, ofNat n⟩ := by
    intro n
    change (ofNat (A := ZMod 2) n).val = (ofNat (A := ZMod 4) n).val % 2
    rw [zmod_ofNat_val 2 (by omega) n, zmod_ofNat_val 4 (by omega) n,
        Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  let x : Nat → Subtype SubringA.mem := fun n =>
    ⟨⟨ofNat n, ofNat n, CommRing.zero, ofNat n⟩, hmem n⟩
  refine ⟨x, ?_, ?_⟩
  · intro n hn
    apply Subtype.ext
    apply AmbientRing.ext
    · exact ofNat_buchi_eq (A := Type2Ring) n
    · exact ofNat_buchi_eq (A := ZMod 4) n
    · exact zmod2_const_zero_buchi.1 n hn
    · exact ofNat_buchi_eq (A := ZMod 2) n
  · rintro ⟨⟨c, _⟩, hc⟩
    apply zmod2_const_zero_buchi.2
    refine ⟨c.u, fun n hn => ?_⟩
    have hcn := congrArg (fun a : Subtype SubringA.mem => a.val.u) (hc n hn)
    change rsq (CommRing.zero (A := ZMod 2)) =
           rsq (CommRing.add c.u (ofNat (A := Subtype SubringA.mem) n).val.u) at hcn
    rw [subring_ofNat_val, ambientRing_ofNat] at hcn
    exact hcn

theorem subringB_isType1 : IsType1 (Subtype SubringB.mem) := by
  have hmem : ∀ n : Nat, SubringB.mem ⟨ofNat n, ofNat n, ofNat n, CommRing.zero⟩ := by
    intro n
    change (ofNat (A := ZMod 2) n).val = (ofNat (A := ZMod 4) n).val % 2
    rw [zmod_ofNat_val 2 (by omega) n, zmod_ofNat_val 4 (by omega) n,
        Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
  let y : Nat → Subtype SubringB.mem := fun n =>
    ⟨⟨ofNat n, ofNat n, ofNat n, CommRing.zero⟩, hmem n⟩
  refine ⟨y, ?_, ?_⟩
  · intro n hn
    apply Subtype.ext
    apply AmbientRing.ext
    · exact ofNat_buchi_eq (A := Type2Ring) n
    · exact ofNat_buchi_eq (A := ZMod 4) n
    · exact ofNat_buchi_eq (A := ZMod 2) n
    · exact zmod2_const_zero_buchi.1 n hn
  · rintro ⟨⟨c, _⟩, hc⟩
    apply zmod2_const_zero_buchi.2
    refine ⟨c.v, fun n hn => ?_⟩
    have hcn := congrArg (fun a : Subtype SubringB.mem => a.val.v) (hc n hn)
    change rsq (CommRing.zero (A := ZMod 2)) =
           rsq (CommRing.add c.v (ofNat (A := Subtype SubringB.mem) n).val.v) at hcn
    rw [subring_ofNat_val, ambientRing_ofNat] at hcn
    exact hcn

theorem inter_isType2 : IsType2 (Subtype (Subring.inter SubringA SubringB).mem) := by
  constructor
  · intro M hM2
    obtain ⟨rx, hrxB, hrxNT⟩ := type2Ring_isType2.1 M hM2
    have hmem : ∀ n : Nat, (Subring.inter SubringA SubringB).mem ⟨rx n, ofNat n, ofNat n, ofNat n⟩ := by
      intro n
      have heq : (ofNat (A := ZMod 2) n).val = (ofNat (A := ZMod 4) n).val % 2 := by
        rw [zmod_ofNat_val 2 (by omega) n, zmod_ofNat_val 4 (by omega) n,
            Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
      exact ⟨heq, heq⟩
    let w : Nat → Subtype (Subring.inter SubringA SubringB).mem := fun n =>
      ⟨⟨rx n, ofNat n, ofNat n, ofNat n⟩, hmem n⟩
    refine ⟨w, ?_, ?_⟩
    · intro n hn1 hn2
      apply Subtype.ext
      apply AmbientRing.ext
      · exact hrxB n hn1 hn2
      · exact ofNat_buchi_eq (A := ZMod 4) n
      · exact ofNat_buchi_eq (A := ZMod 2) n
      · exact ofNat_buchi_eq (A := ZMod 2) n
    · rintro ⟨⟨c, _⟩, hc⟩
      apply hrxNT
      refine ⟨c.r, fun n hn1 hnM => ?_⟩
      have hcn := congrArg (fun a : Subtype (Subring.inter SubringA SubringB).mem => a.val.r) (hc n hn1 hnM)
      change rsq (rx n) =
             rsq (CommRing.add c.r (ofNat (A := Subtype (Subring.inter SubringA SubringB).mem) n).val.r) at hcn
      rw [subring_ofNat_val, ambientRing_ofNat] at hcn
      exact hcn
  · intro w hw
    have hr_inf : IsBuchiSeqInf (fun n => (w n).val.r) := fun n hn =>
      congrArg (fun a : Subtype (Subring.inter SubringA SubringB).mem => a.val.r) (hw n hn)
    have hz_inf : IsBuchiSeqInf (fun n => (w n).val.z) := fun n hn =>
      congrArg (fun a : Subtype (Subring.inter SubringA SubringB).mem => a.val.z) (hw n hn)
    obtain ⟨cr, hcr⟩ := type2Ring_isType2.2 (fun n => (w n).val.r) hr_inf
    obtain ⟨cz, hcz⟩ := zmod4_inf_trivial (fun n => (w n).val.z) hz_inf
    let c2 : ZMod 2 := ⟨cz.val % 2, Nat.mod_lt _ (by omega)⟩
    have hc_mem : (Subring.inter SubringA SubringB).mem ⟨cr, cz, c2, c2⟩ := ⟨rfl, rfl⟩
    refine ⟨⟨⟨cr, cz, c2, c2⟩, hc_mem⟩, fun n hn => ?_⟩
    apply Subtype.ext
    apply AmbientRing.ext
    · change rsq (w n).val.r =
             rsq (CommRing.add cr (ofNat (A := Subtype (Subring.inter SubringA SubringB).mem) n).val.r)
      rw [subring_ofNat_val, ambientRing_ofNat]
      exact hcr n hn
    · change rsq (w n).val.z =
             rsq (CommRing.add cz (ofNat (A := Subtype (Subring.inter SubringA SubringB).mem) n).val.z)
      rw [subring_ofNat_val, ambientRing_ofNat]
      exact hcz n hn
    · have hwu : (w n).val.u.val = (w n).val.z.val % 2 := (w n).property.2
      have hzn := congrArg Fin.val (hcz n hn)
      change rsq (w n).val.u =
             rsq (CommRing.add c2 (ofNat (A := Subtype (Subring.inter SubringA SubringB).mem) n).val.u)
      rw [subring_ofNat_val, ambientRing_ofNat]
      apply Fin.ext
      change ((w n).val.u.val * (w n).val.u.val) % 2 =
             (((c2.val + (ofNat (A := ZMod 2) n).val) % 2) *
              ((c2.val + (ofNat (A := ZMod 2) n).val) % 2)) % 2
      rw [hwu, zmod_ofNat_val 2 (by omega) n]
      have hl : ((w n).val.z.val % 2 * ((w n).val.z.val % 2)) % 2 =
                (((w n).val.z.val * (w n).val.z.val) % 4) % 2 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), ← Nat.mul_mod]
      rw [hl]
      change ((rsq (w n).val.z).val) % 2 = _
      rw [hzn]
      change ((((cz.val + (ofNat (A := ZMod 4) n).val) % 4) *
               ((cz.val + (ofNat (A := ZMod 4) n).val) % 4)) % 4) % 2 = _
      rw [zmod_ofNat_val 4 (by omega) n, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
      dsimp only [c2]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
      have harg : ((cz.val + n % 4) % 4) % 2 = (cz.val % 2 + n % 2) % 2 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), Nat.add_mod,
            Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
      rw [Nat.mul_mod, harg, ← Nat.mul_mod]
    · have hwv : (w n).val.v.val = (w n).val.z.val % 2 := (w n).property.1
      have hzn := congrArg Fin.val (hcz n hn)
      change rsq (w n).val.v =
             rsq (CommRing.add c2 (ofNat (A := Subtype (Subring.inter SubringA SubringB).mem) n).val.v)
      rw [subring_ofNat_val, ambientRing_ofNat]
      apply Fin.ext
      change ((w n).val.v.val * (w n).val.v.val) % 2 =
             (((c2.val + (ofNat (A := ZMod 2) n).val) % 2) *
              ((c2.val + (ofNat (A := ZMod 2) n).val) % 2)) % 2
      rw [hwv, zmod_ofNat_val 2 (by omega) n]
      have hl : ((w n).val.z.val % 2 * ((w n).val.z.val % 2)) % 2 =
                (((w n).val.z.val * (w n).val.z.val) % 4) % 2 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), ← Nat.mul_mod]
      rw [hl]
      change ((rsq (w n).val.z).val) % 2 = _
      rw [hzn]
      change ((((cz.val + (ofNat (A := ZMod 4) n).val) % 4) *
               ((cz.val + (ofNat (A := ZMod 4) n).val) % 4)) % 4) % 2 = _
      rw [zmod_ofNat_val 4 (by omega) n, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
      dsimp only [c2]
      simp only [Nat.mod_mul_mod, Nat.mul_mod_mod]
      have harg : ((cz.val + n % 4) % 4) % 2 = (cz.val % 2 + n % 2) % 2 := by
        rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), Nat.add_mod,
            Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)]
      rw [Nat.mul_mod, harg, ← Nat.mul_mod]

/-- Main Theorem 2: Complete resolution of Open Problem 5.1 (2) (p. 122) of
    Pasten–Pheidas–Vidaux (2010): there exist a characteristic-0 commutative
    ring C with unit and unital subrings A, B ⊆ C of Type 1 whose intersection
    A ∩ B is of Type 2. -/
theorem open_problem_5_1_part_2 :
    HasCharZero AmbientRing ∧
    HasCharZero (Subtype SubringA.mem) ∧
    HasCharZero (Subtype SubringB.mem) ∧
    HasCharZero (Subtype (Subring.inter SubringA SubringB).mem) ∧
    IsType1 (Subtype SubringA.mem) ∧
    IsType1 (Subtype SubringB.mem) ∧
    IsType2 (Subtype (Subring.inter SubringA SubringB).mem) ∧
    ¬ BuchiPositive (Subtype (Subring.inter SubringA SubringB).mem) :=
  ⟨ambientRing_hasCharZero,
   subring_hasCharZero ambientRing_hasCharZero SubringA,
   subring_hasCharZero ambientRing_hasCharZero SubringB,
   subring_hasCharZero ambientRing_hasCharZero (Subring.inter SubringA SubringB),
   subringA_isType1,
   subringB_isType1,
   inter_isType2,
   isType2_not_buchiPositive inter_isType2⟩

end BuchiType2

#print axioms BuchiType2.section_13_problem_6
#print axioms BuchiType2.open_problem_5_1_part_2
