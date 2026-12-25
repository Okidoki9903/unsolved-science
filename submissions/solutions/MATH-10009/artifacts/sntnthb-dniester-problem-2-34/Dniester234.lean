/-
  Disproof of Problem 2.34 (A. N. Grishkov) from
  "The Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules"
  (4th edition, 1993).

  Problem 2.34 (A. N. Grishkov):
  "Assume that the annihilator of every non-central element of a Lie algebra,
   which is nilpotent of index 2 over an algebraically closed field, is finite
   dimensional modulo the center. Prove that the algebra is residually finite
   dimensional."

  Resolution: FALSE (explicit counterexample over every field k of char 0,
  in particular over every algebraically closed field of characteristic 0).

  Counterexample:
    Let K = k(t) be the field of rational functions over k with standard
    derivation D = d/dt. Define L = K x K with Lie bracket given by the
    Wronskian:
      [(f1, w1), (f2, w2)] = (0, f1 * D(f2) - D(f1) * f2).
    Then:
      1. L is a non-abelian Lie algebra over k, nilpotent of class 2.
      2. Z(L) = {0} x K.
      3. For every x in L \ Z(L), Ann_L(x) = k * x + Z(L), so
         dim_k(Ann_L(x) / Z(L)) = 1 < infinity.
      4. Every ideal I of L of finite codimension contains (0, 1) != (0, 0).
         Hence L is NOT residually finite dimensional.

  Pure Lean 4 (Init-only, zero external imports, standard axioms only).
-/

namespace Dniester234

/-! ### Section 1: Fields of Characteristic Zero -/

class FieldCharZero (k : Type) where
  zero : k
  one : k
  add : k → k → k
  neg : k → k
  mul : k → k → k
  inv : k → k
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  natCast : Nat → k
  natCast_zero : natCast 0 = zero
  natCast_succ : ∀ n, natCast (n + 1) = add (natCast n) one
  char_zero : ∀ n : Nat, n ≠ 0 → natCast n ≠ zero

section FieldProps
variable {k : Type} [F : FieldCharZero k]

local notation "fzero" => FieldCharZero.zero (k := k)
local notation "fone" => FieldCharZero.one (k := k)
local infixl:65 " +f " => FieldCharZero.add
local infixl:70 " *f " => FieldCharZero.mul
local prefix:100 "-f" => FieldCharZero.neg
local notation "finv" => FieldCharZero.inv
local notation "fnat" => FieldCharZero.natCast (k := k)

abbrev fsub (a b : k) : k := a +f (-f b)
local infixl:65 " -f " => fsub

theorem fadd_zero (a : k) : a +f fzero = a := by
  rw [F.add_comm, F.zero_add]

theorem fadd_right_neg (a : k) : a +f (-f a) = fzero := by
  rw [F.add_comm, F.add_left_neg]

theorem fsub_self (a : k) : a -f a = fzero := fadd_right_neg a

theorem fmul_one (a : k) : a *f fone = a := by
  rw [F.mul_comm, F.one_mul]

theorem fright_distrib (a b c : k) : (a +f b) *f c = (a *f c) +f (b *f c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem fadd_left_cancel {a b c : k} (h : a +f b = a +f c) : b = c := by
  have h1 := congrArg (F.add (-f a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem fadd_right_cancel {a b c : k} (h : a +f c = b +f c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact fadd_left_cancel h

theorem fmul_zero (a : k) : a *f fzero = fzero := by
  have h : a *f fzero +f a *f fzero = a *f fzero +f fzero := by
    rw [← F.left_distrib, F.zero_add, fadd_zero]
  exact fadd_left_cancel h

theorem fzero_mul (a : k) : fzero *f a = fzero := by
  rw [F.mul_comm, fmul_zero]

theorem fneg_eq_of_add_eq_zero {a b : k} (h : a +f b = fzero) : -f a = b := by
  apply fadd_left_cancel (a := a)
  rw [fadd_right_neg, h]

theorem fneg_zero : (-f (fzero : k)) = fzero :=
  fneg_eq_of_add_eq_zero (F.zero_add fzero)

theorem fneg_neg (a : k) : -f (-f a) = a :=
  fneg_eq_of_add_eq_zero (F.add_left_neg a)

theorem fneg_add (a b : k) : -f (a +f b) = (-f a) +f (-f b) := by
  apply fneg_eq_of_add_eq_zero
  calc (a +f b) +f ((-f a) +f (-f b))
      = a +f (b +f ((-f a) +f (-f b))) := F.add_assoc _ _ _
    _ = a +f (((-f a) +f (-f b)) +f b) := by rw [F.add_comm b]
    _ = a +f ((-f a) +f ((-f b) +f b)) := by rw [F.add_assoc]
    _ = a +f ((-f a) +f fzero) := by rw [F.add_left_neg]
    _ = a +f (-f a) := by rw [fadd_zero]
    _ = fzero := fadd_right_neg a

theorem fmul_neg (a b : k) : a *f (-f b) = -f (a *f b) := by
  symm
  apply fneg_eq_of_add_eq_zero
  rw [← F.left_distrib, fadd_right_neg, fmul_zero]

theorem fneg_mul (a b : k) : (-f a) *f b = -f (a *f b) := by
  rw [F.mul_comm, fmul_neg, F.mul_comm]

theorem fneg_mul_neg (a b : k) : (-f a) *f (-f b) = a *f b := by
  rw [fneg_mul, fmul_neg, fneg_neg]

theorem fsub_eq_zero_iff (a b : k) : a -f b = fzero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x +f b) h
    dsimp [fsub] at h1
    rw [F.add_assoc, F.add_left_neg, fadd_zero, F.zero_add] at h1
    exact h1
  · intro h; subst h; exact fsub_self a

theorem fmul_sub (a b c : k) : a *f (b -f c) = (a *f b) -f (a *f c) := by
  dsimp [fsub]; rw [F.left_distrib, fmul_neg]

theorem fsub_mul (a b c : k) : (a -f b) *f c = (a *f c) -f (b *f c) := by
  dsimp [fsub]; rw [fright_distrib, fneg_mul]

theorem finv_mul_cancel (a : k) (ha : a ≠ fzero) : finv a *f a = fone := by
  rw [F.mul_comm]; exact F.mul_inv_cancel a ha

theorem fmul_eq_zero {a b : k} (h : a *f b = fzero) : a = fzero ∨ b = fzero := by
  by_cases ha : a = fzero
  · exact Or.inl ha
  · right
    have h1 := congrArg (F.mul (finv a)) h
    rw [← F.mul_assoc, finv_mul_cancel a ha, F.one_mul, fmul_zero] at h1
    exact h1

theorem fmul_ne_zero {a b : k} (ha : a ≠ fzero) (hb : b ≠ fzero) : a *f b ≠ fzero := by
  intro h
  rcases fmul_eq_zero h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

theorem fnat_add (m n : Nat) : fnat (m + n) = (fnat m : k) +f fnat n := by
  induction n with
  | zero =>
    rw [Nat.add_zero, F.natCast_zero, fadd_zero]
  | succ n ih =>
    rw [Nat.add_succ, F.natCast_succ, F.natCast_succ, ih, F.add_assoc]

theorem fnat_one : (fnat 1 : k) = fone := by
  change F.natCast 1 = F.one
  rw [F.natCast_succ 0, F.natCast_zero, F.zero_add]

theorem fone_ne_zero : (fone : k) ≠ fzero := fun h => F.zero_ne_one h.symm

/-! ### Section 2: Finite Sums over a Field -/

def fsum : Nat → (Nat → k) → k
  | 0, _ => fzero
  | n + 1, g => fsum n g +f g n

theorem fsum_zero (n : Nat) (g : Nat → k) (h : ∀ i < n, g i = fzero) :
    fsum n g = fzero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), F.zero_add]

theorem fsum_congr (n : Nat) (g₁ g₂ : Nat → k) (h : ∀ i < n, g₁ i = g₂ i) :
    fsum n g₁ = fsum n g₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fsum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem fsum_add (n : Nat) (g₁ g₂ : Nat → k) :
    fsum n (fun i => g₁ i +f g₂ i) = fsum n g₁ +f fsum n g₂ := by
  induction n with
  | zero => symm; exact F.zero_add fzero
  | succ n ih =>
    simp only [fsum]
    rw [ih]
    calc (fsum n g₁ +f fsum n g₂) +f (g₁ n +f g₂ n)
        = fsum n g₁ +f (fsum n g₂ +f (g₁ n +f g₂ n)) := F.add_assoc _ _ _
      _ = fsum n g₁ +f ((fsum n g₂ +f g₁ n) +f g₂ n) := by rw [F.add_assoc]
      _ = fsum n g₁ +f ((g₁ n +f fsum n g₂) +f g₂ n) := by rw [F.add_comm (fsum n g₂)]
      _ = fsum n g₁ +f (g₁ n +f (fsum n g₂ +f g₂ n)) := by rw [F.add_assoc]
      _ = (fsum n g₁ +f g₁ n) +f (fsum n g₂ +f g₂ n) := (F.add_assoc _ _ _).symm

theorem fsum_neg (n : Nat) (g : Nat → k) :
    fsum n (fun i => -f (g i)) = -f (fsum n g) := by
  induction n with
  | zero => exact fneg_zero.symm
  | succ n ih =>
    simp only [fsum]
    rw [ih, fneg_add]

theorem fsum_mul_left (n : Nat) (c : k) (g : Nat → k) :
    c *f fsum n g = fsum n (fun i => c *f g i) := by
  induction n with
  | zero => exact fmul_zero c
  | succ n ih =>
    simp only [fsum]
    rw [F.left_distrib, ih]

theorem fsum_mul_right (n : Nat) (g : Nat → k) (c : k) :
    fsum n g *f c = fsum n (fun i => g i *f c) := by
  induction n with
  | zero => exact fzero_mul c
  | succ n ih =>
    simp only [fsum]
    rw [fright_distrib, ih]

theorem fsum_succ_shift (n : Nat) (g : Nat → k) :
    fsum (n + 1) g = g 0 +f fsum n (fun i => g (i + 1)) := by
  induction n with
  | zero =>
    simp only [fsum]
    rw [F.zero_add, fadd_zero]
  | succ n ih =>
    change fsum (n + 1) g +f g (n + 1) = g 0 +f (fsum n (fun i => g (i + 1)) +f g (n + 1))
    rw [ih, F.add_assoc]

theorem fsum_reverse (n : Nat) (g : Nat → k) :
    fsum (n + 1) (fun i => g (n - i)) = fsum (n + 1) g := by
  induction n with
  | zero => simp [fsum]
  | succ n ih =>
    rw [fsum_succ_shift (n + 1) (fun i => g (n + 1 - i))]
    have h0 : n + 1 - 0 = n + 1 := Nat.sub_zero _
    rw [h0]
    have hcongr : fsum (n + 1) (fun i => g (n + 1 - (i + 1))) = fsum (n + 1) (fun i => g (n - i)) := by
      apply fsum_congr
      intro i _
      congr 1
      omega
    rw [hcongr, ih, F.add_comm]
    rfl

theorem fsum_swap (m n : Nat) (g : Nat → Nat → k) :
    fsum m (fun i => fsum n (fun j => g i j)) = fsum n (fun j => fsum m (fun i => g i j)) := by
  induction m with
  | zero =>
    simp only [fsum]
    symm
    exact fsum_zero n _ (fun _ _ => rfl)
  | succ m ih =>
    simp only [fsum]
    rw [ih, ← fsum_add]

theorem fsum_single (n j : Nat) (hj : j < n) (g : Nat → k)
    (h0 : ∀ i < n, i ≠ j → g i = fzero) :
    fsum n g = g j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [fsum]
    by_cases hjn : j = n
    · subst hjn
      rw [fsum_zero j g (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), F.zero_add]
    · have hj' : j < n := by omega
      rw [ih hj' (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
          h0 n (Nat.lt_succ_self n) (Ne.symm hjn), fadd_zero]

/-! ### Section 3: Polynomials k[t] as Finitely Supported Sequences -/

structure Poly (k : Type) [FieldCharZero k] where
  coeff : Nat → k
  support : ∃ N : Nat, ∀ i, N ≤ i → coeff i = FieldCharZero.zero

namespace Poly

@[ext]
theorem ext {p q : Poly k} (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  cases p; cases q; simp only [mk.injEq]; funext n; exact h n

def zero : Poly k := ⟨fun _ => fzero, ⟨0, fun _ _ => rfl⟩⟩

def const (c : k) : Poly k :=
  ⟨fun n => match n with | 0 => c | _ + 1 => fzero, ⟨1, fun i hi => by cases i with | zero => omega | succ _ => rfl⟩⟩

def one : Poly k := const fone

def X : Poly k :=
  ⟨fun n => match n with | 1 => fone | _ => fzero, ⟨2, fun i hi => by
    match i with
    | 0 => omega
    | 1 => omega
    | _ + 2 => rfl⟩⟩

def add (p q : Poly k) : Poly k :=
  ⟨fun n => p.coeff n +f q.coeff n, by
    rcases p.support with ⟨Np, hp⟩
    rcases q.support with ⟨Nq, hq⟩
    refine ⟨max Np Nq, fun i hi => ?_⟩
    rw [hp i (Nat.le_trans (Nat.le_max_left _ _) hi),
        hq i (Nat.le_trans (Nat.le_max_right _ _) hi), F.zero_add]⟩

def neg (p : Poly k) : Poly k :=
  ⟨fun n => -f (p.coeff n), by
    rcases p.support with ⟨Np, hp⟩
    refine ⟨Np, fun i hi => ?_⟩
    rw [hp i hi, fneg_zero]⟩

def sub (p q : Poly k) : Poly k := add p (neg q)

def smul (c : k) (p : Poly k) : Poly k :=
  ⟨fun n => c *f p.coeff n, by
    rcases p.support with ⟨Np, hp⟩
    refine ⟨Np, fun i hi => ?_⟩
    rw [hp i hi, fmul_zero]⟩

def mul (p q : Poly k) : Poly k :=
  ⟨fun n => fsum (n + 1) (fun i => p.coeff i *f q.coeff (n - i)), by
    rcases p.support with ⟨Np, hp⟩
    rcases q.support with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun n hn => ?_⟩
    apply fsum_zero
    intro i hi
    by_cases hip : Np ≤ i
    · rw [hp i hip, fzero_mul]
    · have hiq : Nq ≤ n - i := by omega
      rw [hq (n - i) hiq, fmul_zero]⟩

def pow (p : Poly k) : Nat → Poly k
  | 0 => one
  | n + 1 => mul (pow p n) p

theorem add_assoc (p q r : Poly k) : add (add p q) r = add p (add q r) := by
  ext n; exact F.add_assoc _ _ _

theorem add_comm (p q : Poly k) : add p q = add q p := by
  ext n; exact F.add_comm _ _

theorem zero_add (p : Poly k) : add zero p = p := by
  ext n; exact F.zero_add _

theorem add_zero (p : Poly k) : add p zero = p := by
  ext n; exact fadd_zero _

theorem add_left_neg (p : Poly k) : add (neg p) p = zero := by
  ext n; exact F.add_left_neg _

theorem add_right_neg (p : Poly k) : add p (neg p) = zero := by
  ext n; exact fadd_right_neg _

theorem sub_self (p : Poly k) : sub p p = zero := add_right_neg p

theorem sub_eq_zero_iff (p q : Poly k) : sub p q = zero ↔ p = q := by
  constructor
  · intro h
    ext n
    have hn : p.coeff n -f q.coeff n = fzero := congrArg (fun r => r.coeff n) h
    exact (fsub_eq_zero_iff _ _).mp hn
  · intro h; subst h; exact sub_self p

theorem mul_comm (p q : Poly k) : mul p q = mul q p := by
  ext n
  dsimp [mul]
  rw [← fsum_reverse n (fun i => q.coeff i *f p.coeff (n - i))]
  apply fsum_congr
  intro i hi
  have hsub : n - (n - i) = i := by omega
  rw [hsub, F.mul_comm]

theorem mul_zero (p : Poly k) : mul p zero = zero := by
  ext n; dsimp [mul, zero]
  exact fsum_zero _ _ (fun i _ => fmul_zero _)

theorem zero_mul (p : Poly k) : mul zero p = zero := by
  rw [mul_comm, mul_zero]

theorem one_mul (p : Poly k) : mul one p = p := by
  ext n; dsimp [mul, one, const]
  rw [fsum_single (n + 1) 0 (Nat.zero_lt_succ n)]
  · simp [F.one_mul]
  · intro i _ hi
    cases i with
    | zero => exact absurd rfl hi
    | succ _ => exact fzero_mul _

theorem mul_one (p : Poly k) : mul p one = p := by
  rw [mul_comm, one_mul]

theorem left_distrib (p q r : Poly k) : mul p (add q r) = add (mul p q) (mul p r) := by
  ext n; dsimp [mul, add]
  rw [← fsum_add]
  apply fsum_congr
  intro i _
  exact F.left_distrib _ _ _

theorem right_distrib (p q r : Poly k) : mul (add p q) r = add (mul p r) (mul q r) := by
  rw [mul_comm, left_distrib, mul_comm r p, mul_comm r q]

theorem mul_neg (p q : Poly k) : mul p (neg q) = neg (mul p q) := by
  ext n; dsimp [mul, neg]
  rw [← fsum_neg]
  apply fsum_congr
  intro i _
  exact fmul_neg _ _

theorem neg_mul (p q : Poly k) : mul (neg p) q = neg (mul p q) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (p q r : Poly k) : mul p (sub q r) = sub (mul p q) (mul p r) := by
  dsimp [sub]; rw [left_distrib, mul_neg]

theorem sub_mul (p q r : Poly k) : mul (sub p q) r = sub (mul p r) (mul q r) := by
  dsimp [sub]; rw [right_distrib, neg_mul]

-- Helper for triple Cauchy product associativity
private theorem fsum_triangle_swap (n : Nat) (g : Nat → Nat → Nat → k) :
    fsum (n + 1) (fun j => fsum (j + 1) (fun i => g i (j - i) (n - j))) =
    fsum (n + 1) (fun i => fsum (n - i + 1) (fun j => g i j (n - i - j))) := by
  -- Express both sides as double sums over (i, s) in [0..n] x [0..n] with indicator
  have hL : fsum (n + 1) (fun j => fsum (j + 1) (fun i => g i (j - i) (n - j))) =
      fsum (n + 1) (fun j => fsum (n + 1) (fun i => if i ≤ j then g i (j - i) (n - j) else fzero)) := by
    apply fsum_congr
    intro j hj
    have hsplit : ∀ m, j + 1 ≤ m →
        fsum m (fun i => if i ≤ j then g i (j - i) (n - j) else fzero) =
        fsum (j + 1) (fun i => g i (j - i) (n - j)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hmj : j + 1 = m + 1
        · have : m = j := by omega
          subst this
          apply fsum_congr
          intro i hi
          have : i ≤ m := by omega
          simp [this]
        · have hlt : j + 1 ≤ m := by omega
          have hnot : ¬ (m ≤ j) := by omega
          change fsum m (fun i => if i ≤ j then g i (j - i) (n - j) else fzero) +f
              (if m ≤ j then g m (j - m) (n - j) else fzero) =
            fsum (j + 1) (fun i => g i (j - i) (n - j))
          simp only [hnot, ite_false]
          rw [fadd_zero, ih hlt]
    exact (hsplit (n + 1) (by omega)).symm
  rw [hL, fsum_swap]
  apply fsum_congr
  intro i hi
  -- Now prove: fsum (n+1) (fun j => if i ≤ j then g i (j - i) (n - j) else 0)
  --          = fsum (n - i + 1) (fun d => g i d (n - i - d))
  have hshift : ∀ m, i ≤ m →
      fsum (m + 1) (fun j => if i ≤ j then g i (j - i) (n - j) else fzero) =
      fsum (m - i + 1) (fun d => g i d (n - (i + d))) := by
    intro m hm
    induction m with
    | zero =>
      have : i = 0 := by omega
      subst this
      simp [fsum]
    | succ m ih =>
      by_cases him : i = m + 1
      · subst him
        have hzero : fsum (m + 1) (fun j => if m + 1 ≤ j then g (m + 1) (j - (m + 1)) (n - j) else fzero) = fzero := by
          apply fsum_zero; intro j hj
          have : ¬ (m + 1 ≤ j) := by omega
          simp [this]
        have hsub0 : m + 1 - (m + 1) = 0 := Nat.sub_self _
        rw [hsub0]
        change fsum (m + 1) (fun j => if m + 1 ≤ j then g (m + 1) (j - (m + 1)) (n - j) else fzero) +f
            (if m + 1 ≤ m + 1 then g (m + 1) (m + 1 - (m + 1)) (n - (m + 1)) else fzero) =
          fzero +f g (m + 1) 0 (n - (m + 1 + 0))
        rw [hzero, F.zero_add, F.zero_add]
        simp
      · have hle : i ≤ m := by omega
        have hstep : m + 1 - i = (m - i) + 1 := by omega
        rw [hstep]
        change fsum (m + 1) (fun j => if i ≤ j then g i (j - i) (n - j) else fzero) +f
            (if i ≤ m + 1 then g i (m + 1 - i) (n - (m + 1)) else fzero) =
          fsum (m - i + 1) (fun d => g i d (n - (i + d))) +f g i (m - i + 1) (n - (i + (m - i + 1)))
        rw [ih hle]
        have hcond : i ≤ m + 1 := by omega
        simp only [hcond, ite_true]
        congr 2
        omega
  rw [hshift n (by omega)]
  apply fsum_congr
  intro d _
  congr 1
  omega

theorem mul_assoc (p q r : Poly k) : mul (mul p q) r = mul p (mul q r) := by
  ext n; dsimp [mul]
  calc fsum (n + 1) (fun j => fsum (j + 1) (fun i => p.coeff i *f q.coeff (j - i)) *f r.coeff (n - j))
      = fsum (n + 1) (fun j => fsum (j + 1) (fun i => (p.coeff i *f q.coeff (j - i)) *f r.coeff (n - j))) := by
        apply fsum_congr; intro j _; exact fsum_mul_right _ _ _
    _ = fsum (n + 1) (fun i => fsum (n - i + 1) (fun j => (p.coeff i *f q.coeff j) *f r.coeff (n - i - j))) :=
        fsum_triangle_swap n (fun a b c => (p.coeff a *f q.coeff b) *f r.coeff c)
    _ = fsum (n + 1) (fun i => fsum (n - i + 1) (fun j => p.coeff i *f (q.coeff j *f r.coeff (n - i - j)))) := by
        apply fsum_congr; intro i _; apply fsum_congr; intro j _; exact F.mul_assoc _ _ _
    _ = fsum (n + 1) (fun i => p.coeff i *f fsum (n - i + 1) (fun j => q.coeff j *f r.coeff (n - i - j))) := by
        apply fsum_congr; intro i _; exact (fsum_mul_left _ _ _).symm

theorem const_mul (c : k) (p : Poly k) : mul (const c) p = smul c p := by
  ext n; dsimp [mul, const, smul]
  rw [fsum_single (n + 1) 0 (Nat.zero_lt_succ n)]
  · simp
  · intro i _ hi
    cases i with
    | zero => exact absurd rfl hi
    | succ _ => exact fzero_mul _

theorem const_add (a b : k) : add (const a) (const b) = const (a +f b) := by
  ext n; cases n with | zero => rfl | succ _ => exact F.zero_add fzero

theorem const_mul_const (a b : k) : mul (const a) (const b) = const (a *f b) := by
  rw [const_mul]; ext n; cases n with | zero => rfl | succ _ => exact fmul_zero a

theorem const_eq_zero_iff (c : k) : const c = zero ↔ c = fzero := by
  constructor
  · intro h; exact congrArg (fun p => p.coeff 0) h
  · intro h; subst h; ext n; cases n <;> rfl

theorem one_ne_zero : (one : Poly k) ≠ zero := by
  intro h; exact fone_ne_zero ((const_eq_zero_iff fone).mp h)

theorem X_ne_zero : (X : Poly k) ≠ zero := by
  intro h
  have h1 : (X : Poly k).coeff 1 = (zero : Poly k).coeff 1 := congrArg (fun p => p.coeff 1) h
  exact fone_ne_zero h1

theorem smul_eq_const_mul (c : k) (p : Poly k) : smul c p = mul (const c) p :=
  (const_mul c p).symm

/-! ### Section 3.1: Degree, Leading Coefficient, Integral Domain, and Division -/

-- Largest index < bound where p.coeff i ≠ 0, or 0 if all zero below bound
open Classical in
noncomputable def topIdx (p : Poly k) : Nat → Nat
  | 0 => 0
  | n + 1 => if p.coeff n ≠ fzero then n else topIdx p n

theorem topIdx_zero_above (p : Poly k) (b : Nat) :
    ∀ i, topIdx p b < i → i < b → p.coeff i = fzero := by
  induction b with
  | zero => intro i _ hi; omega
  | succ b ih =>
    intro i hgt hlt
    dsimp [topIdx] at hgt
    split at hgt
    · omega
    · rename_i hb
      by_cases hib : i = b
      · subst hib; exact Classical.byContradiction (fun h => hb h)
      · exact ih i hgt (by omega)

theorem topIdx_ne_zero (p : Poly k) (b : Nat) (h : ∃ i < b, p.coeff i ≠ fzero) :
    p.coeff (topIdx p b) ≠ fzero := by
  induction b with
  | zero => rcases h with ⟨i, hi, _⟩; omega
  | succ b ih =>
    dsimp [topIdx]
    split
    · assumption
    · rename_i hb
      apply ih
      rcases h with ⟨i, hi, hne⟩
      by_cases hib : i = b
      · subst hib; exact absurd hne hb
      · exact ⟨i, by omega, hne⟩

theorem topIdx_lt (p : Poly k) (b : Nat) (hb : 0 < b) : topIdx p b < b := by
  induction b with
  | zero => omega
  | succ b ih =>
    dsimp [topIdx]
    split
    · exact Nat.lt_succ_self b
    · cases b with
      | zero => exact Nat.zero_lt_succ 0
      | succ b' => exact Nat.lt_succ_of_lt (ih (Nat.zero_lt_succ b'))

noncomputable def deg (p : Poly k) : Nat :=
  topIdx p (Classical.choose p.support)

theorem coeff_eq_zero_of_deg_lt (p : Poly k) (i : Nat) (hi : deg p < i) :
    p.coeff i = fzero := by
  let N := Classical.choose p.support
  have hN : ∀ j, N ≤ j → p.coeff j = fzero := Classical.choose_spec p.support
  by_cases hlt : i < N
  · exact topIdx_zero_above p N i hi hlt
  · exact hN i (by omega)

theorem leadingCoeff_ne_zero {p : Poly k} (hp : p ≠ zero) :
    p.coeff (deg p) ≠ fzero := by
  let N := Classical.choose p.support
  have hN : ∀ j, N ≤ j → p.coeff j = fzero := Classical.choose_spec p.support
  apply topIdx_ne_zero p N
  apply Classical.byContradiction
  intro hno
  apply hp
  ext i
  by_cases hi : i < N
  · apply Classical.byContradiction
    intro hne
    exact hno ⟨i, hi, hne⟩
  · exact hN i (by omega)

theorem deg_le_of_coeff_zero (p : Poly k) (d : Nat) (h : ∀ i, d < i → p.coeff i = fzero) :
    deg p ≤ d := by
  by_cases hp : p = zero
  · subst hp
    have h0 : deg (zero : Poly k) = 0 := by
      dsimp [deg]
      generalize Classical.choose (zero : Poly k).support = N
      induction N with
      | zero => rfl
      | succ N ih =>
        dsimp [topIdx]
        have hz : ¬ ((zero : Poly k).coeff N ≠ fzero) := fun h => h rfl
        simp only [hz, ite_false]
        exact ih
    omega
  · apply Classical.byContradiction
    intro hgt
    have hlt : d < deg p := by omega
    exact leadingCoeff_ne_zero hp (h (deg p) hlt)

theorem deg_mul {p q : Poly k} (hp : p ≠ zero) (hq : q ≠ zero) :
    deg (mul p q) = deg p + deg q ∧ mul p q ≠ zero := by
  have hlead : (mul p q).coeff (deg p + deg q) = p.coeff (deg p) *f q.coeff (deg q) := by
    dsimp [mul]
    rw [fsum_single (deg p + deg q + 1) (deg p) (by omega)]
    · have hsub : deg p + deg q - deg p = deg q := by omega
      rw [hsub]
    · intro i hi hne
      by_cases hgt : deg p < i
      · rw [coeff_eq_zero_of_deg_lt p i hgt, fzero_mul]
      · have hqgt : deg q < deg p + deg q - i := by omega
        rw [coeff_eq_zero_of_deg_lt q _ hqgt, fmul_zero]
  have hne : (mul p q).coeff (deg p + deg q) ≠ fzero := by
    rw [hlead]
    exact fmul_ne_zero (leadingCoeff_ne_zero hp) (leadingCoeff_ne_zero hq)
  have hmul_ne : mul p q ≠ zero := by
    intro h0; exact hne (congrArg (fun r => r.coeff (deg p + deg q)) h0)
  have hle : deg (mul p q) ≤ deg p + deg q := by
    apply deg_le_of_coeff_zero
    intro i hi
    dsimp [mul]
    apply fsum_zero
    intro j hj
    by_cases hjp : deg p < j
    · rw [coeff_eq_zero_of_deg_lt p j hjp, fzero_mul]
    · have hjq : deg q < i - j := by omega
      rw [coeff_eq_zero_of_deg_lt q _ hjq, fmul_zero]
  have hge : deg p + deg q ≤ deg (mul p q) := by
    apply Classical.byContradiction
    intro hlt
    exact hne (coeff_eq_zero_of_deg_lt (mul p q) _ (by omega))
  exact ⟨by omega, hmul_ne⟩

theorem mul_ne_zero {p q : Poly k} (hp : p ≠ zero) (hq : q ≠ zero) : mul p q ≠ zero :=
  (deg_mul hp hq).2

theorem mul_eq_zero {p q : Poly k} (h : mul p q = zero) : p = zero ∨ q = zero := by
  by_cases hp : p = zero
  · exact Or.inl hp
  · by_cases hq : q = zero
    · exact Or.inr hq
    · exact absurd h (mul_ne_zero hp hq)

theorem mul_left_cancel {p q r : Poly k} (hp : p ≠ zero) (h : mul p q = mul p r) : q = r := by
  have hsub : mul p (sub q r) = zero := by
    rw [mul_sub, h, sub_self]
  rcases mul_eq_zero hsub with h0 | hqr
  · exact absurd h0 hp
  · exact (sub_eq_zero_iff q r).mp hqr

theorem pow_ne_zero {p : Poly k} (hp : p ≠ zero) (n : Nat) : pow p n ≠ zero := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero ih hp

theorem deg_add_le (p q : Poly k) : deg (add p q) ≤ max (deg p) (deg q) := by
  apply deg_le_of_coeff_zero
  intro i hi
  dsimp [add]
  rw [coeff_eq_zero_of_deg_lt p i (by omega), coeff_eq_zero_of_deg_lt q i (by omega), F.zero_add]

theorem deg_neg (p : Poly k) : deg (neg p) ≤ deg p := by
  apply deg_le_of_coeff_zero
  intro i hi
  dsimp [neg]
  rw [coeff_eq_zero_of_deg_lt p i hi, fneg_zero]

theorem deg_sub_le (p q : Poly k) : deg (sub p q) ≤ max (deg p) (deg q) :=
  Nat.le_trans (deg_add_le p (neg q)) (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (deg_neg q) (Nat.le_max_right _ _)⟩)

theorem deg_const (c : k) : deg (const c) = 0 := by
  have hle : deg (const c) ≤ 0 := by
    apply deg_le_of_coeff_zero
    intro i hi
    cases i with | zero => omega | succ _ => rfl
  omega

-- Monomial c * t^n
def monomial (n : Nat) (c : k) : Poly k :=
  ⟨fun i => if i = n then c else fzero, ⟨n + 1, fun i hi => by
    have : i ≠ n := by omega
    simp [this]⟩⟩

theorem coeff_mul_monomial (n : Nat) (c : k) (q : Poly k) (m : Nat) :
    (mul (monomial n c) q).coeff m = if n ≤ m then c *f q.coeff (m - n) else fzero := by
  dsimp [mul, monomial]
  by_cases hnm : n ≤ m
  · simp only [hnm, ite_true]
    rw [fsum_single (m + 1) n (by omega)]
    · simp
    · intro i _ hne
      simp [hne, fzero_mul]
  · simp only [hnm, ite_false]
    apply fsum_zero
    intro i hi
    have hne : i ≠ n := by omega
    simp [hne, fzero_mul]

-- Polynomial division with remainder: for q ≠ 0, ∀ p, ∃ s r, p = s*q + r ∧ (r = 0 ∨ deg r < deg q)
theorem div_mod (q : Poly k) (hq : q ≠ zero) (p : Poly k) :
    ∃ s r : Poly k, p = add (mul s q) r ∧ (r = zero ∨ deg r < deg q) := by
  -- Strong induction on deg p
  suffices ∀ d : Nat, ∀ p : Poly k, deg p ≤ d →
      ∃ s r : Poly k, p = add (mul s q) r ∧ (r = zero ∨ deg r < deg q) from
    this (deg p) p (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
    intro p hp
    by_cases hqz : deg q = 0
    · -- q is a nonzero constant
      let c := p.coeff 0 *f finv (q.coeff 0)
      refine ⟨const c, zero, ?_, Or.inl rfl⟩
      rw [add_zero, const_mul]
      ext i
      cases i with
      | zero =>
        dsimp [smul, c]
        have hq0 : q.coeff 0 ≠ fzero := by
          have := leadingCoeff_ne_zero hq; rw [hqz] at this; exact this
        rw [F.mul_assoc, finv_mul_cancel _ hq0, fmul_one]
      | succ i =>
        dsimp [smul]
        rw [coeff_eq_zero_of_deg_lt p (i + 1) (by omega),
            coeff_eq_zero_of_deg_lt q (i + 1) (by omega), fmul_zero]
    · exact ⟨zero, p, by rw [zero_mul, zero_add], Or.inr (by omega)⟩
  | succ d ih =>
    intro p hp
    by_cases hlt : deg p < deg q
    · exact ⟨zero, p, by rw [zero_mul, zero_add], Or.inr hlt⟩
    · by_cases hp0 : p = zero
      · subst hp0; exact ⟨zero, zero, by rw [zero_mul, zero_add], Or.inl rfl⟩
      · by_cases hpd : deg p ≤ d
        · exact ih p hpd
        · have hpeq : deg p = d + 1 := by omega
          let kshift := deg p - deg q
          let lc := p.coeff (deg p) *f finv (q.coeff (deg q))
          let m := monomial kshift lc
          let p' := sub p (mul m q)
          have hp'_deg : deg p' ≤ d := by
            apply deg_le_of_coeff_zero
            intro i hi
            dsimp [p', sub, add, neg]
            rw [coeff_mul_monomial]
            by_cases hi_eq : i = d + 1
            · subst hi_eq
              have hle : kshift ≤ d + 1 := by omega
              simp only [hle, ite_true]
              have hsub : d + 1 - kshift = deg q := by omega
              rw [hsub, ← hpeq]
              dsimp [lc]
              rw [F.mul_assoc, finv_mul_cancel _ (leadingCoeff_ne_zero hq), fmul_one, fadd_right_neg]
            · have higt : deg p < i := by omega
              rw [coeff_eq_zero_of_deg_lt p i higt]
              split
              · have hqgt : deg q < i - kshift := by omega
                rw [coeff_eq_zero_of_deg_lt q _ hqgt, fmul_zero, fneg_zero, F.zero_add]
              · rw [fneg_zero, F.zero_add]
          rcases ih p' hp'_deg with ⟨s', r, hrec, hrem⟩
          refine ⟨add m s', r, ?_, hrem⟩
          have h1 : p = add (mul m q) p' := by
            dsimp [p', sub]
            rw [add_comm (mul m q), add_assoc, add_left_neg, add_zero]
          rw [h1, hrec, right_distrib, add_assoc]

/-! ### Section 3.2: Formal Derivative and Antiderivative in k[t] -/

def deriv (p : Poly k) : Poly k :=
  ⟨fun n => fnat (n + 1) *f p.coeff (n + 1), by
    rcases p.support with ⟨Np, hp⟩
    refine ⟨Np, fun i hi => ?_⟩
    rw [hp (i + 1) (by omega), fmul_zero]⟩

def antideriv (p : Poly k) : Poly k :=
  ⟨fun n => match n with
    | 0 => fzero
    | n + 1 => finv (fnat (n + 1)) *f p.coeff n, by
    rcases p.support with ⟨Np, hp⟩
    refine ⟨Np + 1, fun i hi => ?_⟩
    cases i with
    | zero => omega
    | succ i => dsimp; rw [hp i (by omega), fmul_zero]⟩

theorem deriv_antideriv (p : Poly k) : deriv (antideriv p) = p := by
  ext n
  dsimp [deriv, antideriv]
  rw [← F.mul_assoc, F.mul_inv_cancel _ (F.char_zero (n + 1) (Nat.succ_ne_zero n)), F.one_mul]

theorem deriv_add (p q : Poly k) : deriv (add p q) = add (deriv p) (deriv q) := by
  ext n; dsimp [deriv, add]; exact F.left_distrib _ _ _

theorem deriv_neg (p : Poly k) : deriv (neg p) = neg (deriv p) := by
  ext n; dsimp [deriv, neg]; exact fmul_neg _ _

theorem deriv_sub (p q : Poly k) : deriv (sub p q) = sub (deriv p) (deriv q) := by
  dsimp [sub]; rw [deriv_add, deriv_neg]

theorem deriv_smul (c : k) (p : Poly k) : deriv (smul c p) = smul c (deriv p) := by
  ext n; dsimp [deriv, smul]
  rw [← F.mul_assoc, F.mul_comm (fnat (n + 1)) c, F.mul_assoc]

theorem deriv_const (c : k) : deriv (const c) = zero := by
  ext n; dsimp [deriv, const, zero]; exact fmul_zero _

theorem deriv_zero : deriv (zero : Poly k) = zero := by
  ext n; dsimp [deriv, zero]; exact fmul_zero _

theorem deriv_one : deriv (one : Poly k) = zero := deriv_const fone

theorem deriv_X : deriv (X : Poly k) = one := by
  ext n
  cases n with
  | zero =>
    dsimp [deriv, X, one, const]
    rw [fnat_one, F.one_mul]
    rfl
  | succ n =>
    dsimp [deriv, X, one, const]
    exact fmul_zero _

theorem deriv_eq_zero_iff (p : Poly k) : deriv p = zero ↔ ∃ c : k, p = const c := by
  constructor
  · intro h
    refine ⟨p.coeff 0, ?_⟩
    ext n
    cases n with
    | zero => rfl
    | succ n =>
      have hn : fnat (n + 1) *f p.coeff (n + 1) = fzero := congrArg (fun r => r.coeff n) h
      rcases fmul_eq_zero hn with hnat | hp
      · exact absurd hnat (F.char_zero (n + 1) (Nat.succ_ne_zero n))
      · exact hp
  · rintro ⟨c, rfl⟩; exact deriv_const c

theorem deg_deriv_lt {p : Poly k} (hp : deg p ≥ 1) :
    deriv p = zero ∨ deg (deriv p) < deg p := by
  right
  have hle : deg (deriv p) ≤ deg p - 1 := by
    apply deg_le_of_coeff_zero
    intro i hi
    dsimp [deriv]
    rw [coeff_eq_zero_of_deg_lt p (i + 1) (by omega), fmul_zero]
  omega

theorem deg_deriv_le (p : Poly k) : deg (deriv p) ≤ deg p := by
  apply deg_le_of_coeff_zero
  intro i hi
  dsimp [deriv]
  rw [coeff_eq_zero_of_deg_lt p (i + 1) (by omega), fmul_zero]

-- Leibniz rule for polynomial derivative
theorem deriv_mul (p q : Poly k) :
    deriv (mul p q) = add (mul (deriv p) q) (mul p (deriv q)) := by
  ext n
  dsimp [deriv, mul, add]
  rw [fsum_mul_left]
  -- LHS: fsum (n+2) (fun i => fnat (n+1) * (p_i * q_{n+1-i}))
  -- Split fnat (n+1) = fnat i + fnat (n+1-i) for each i ≤ n+1
  have hsplit : fsum (n + 2) (fun i => fnat (n + 1) *f (p.coeff i *f q.coeff (n + 1 - i))) =
      fsum (n + 2) (fun i => (fnat i *f p.coeff i) *f q.coeff (n + 1 - i)) +f
      fsum (n + 2) (fun i => p.coeff i *f (fnat (n + 1 - i) *f q.coeff (n + 1 - i))) := by
    rw [← fsum_add]
    apply fsum_congr
    intro i hi
    have hnat : (fnat (n + 1) : k) = fnat i +f fnat (n + 1 - i) := by
      rw [← fnat_add]
      congr 1; omega
    rw [hnat, fright_distrib]
    congr 1
    · rw [F.mul_assoc]
    · rw [← F.mul_assoc, F.mul_comm (fnat (n + 1 - i)) (p.coeff i), F.mul_assoc]
  rw [hsplit]
  congr 1
  · -- First sum: drop i = 0 (since fnat 0 = 0), shift i = j + 1
    rw [fsum_succ_shift (n + 1)]
    have h0 : (fnat 0 : k) *f p.coeff 0 *f q.coeff (n + 1 - 0) = fzero := by
      change (F.natCast 0 *f p.coeff 0) *f q.coeff (n + 1) = fzero
      rw [F.natCast_zero, fzero_mul, fzero_mul]
    rw [h0, F.zero_add]
    apply fsum_congr
    intro j _
    congr 1; congr 1; omega
  · -- Second sum: drop i = n + 1 (since fnat (n+1-(n+1)) = fnat 0 = 0)
    change fsum (n + 1) (fun i => p.coeff i *f (fnat (n + 1 - i) *f q.coeff (n + 1 - i))) +f
        p.coeff (n + 1) *f (fnat (n + 1 - (n + 1)) *f q.coeff (n + 1 - (n + 1))) =
      fsum (n + 1) (fun i => p.coeff i *f (fnat (n - i + 1) *f q.coeff (n - i + 1)))
    have hlast : p.coeff (n + 1) *f (fnat (n + 1 - (n + 1)) *f q.coeff (n + 1 - (n + 1))) = fzero := by
      have : n + 1 - (n + 1) = 0 := Nat.sub_self _
      rw [this, F.natCast_zero, fzero_mul, fmul_zero]
    rw [hlast, fadd_zero]
    apply fsum_congr
    intro j hj
    have : n + 1 - j = (n - j) + 1 := by omega
    rw [this]

-- Key kernel-of-derivative lemma for fractions p/q in k[t]:
-- If q ≠ 0 and p' * q = p * q', then ∃ c : k, p = const c * q.
theorem poly_deriv_quot_zero :
    ∀ d : Nat, ∀ p q : Poly k, q ≠ zero → deg q ≤ d →
      mul (deriv p) q = mul p (deriv q) → ∃ c : k, p = mul (const c) q := by
  intro d
  induction d with
  | zero =>
    intro p q hq hdeg hrel
    have hq_deg0 : deg q = 0 := by omega
    have hq_const : q = const (q.coeff 0) := by
      ext n
      cases n with
      | zero => rfl
      | succ n => exact coeff_eq_zero_of_deg_lt q (n + 1) (by omega)
    have hdq : deriv q = zero := by rw [hq_const, deriv_const]
    rw [hdq, mul_zero] at hrel
    rcases mul_eq_zero hrel with hdp | hq0
    · rcases (deriv_eq_zero_iff p).mp hdp with ⟨cp, rfl⟩
      have hq0ne : q.coeff 0 ≠ fzero := by
        have := leadingCoeff_ne_zero hq; rw [hq_deg0] at this; exact this
      refine ⟨cp *f finv (q.coeff 0), ?_⟩
      calc const cp = const (cp *f (finv (q.coeff 0) *f q.coeff 0)) := by
            rw [finv_mul_cancel _ hq0ne, fmul_one]
        _ = const ((cp *f finv (q.coeff 0)) *f q.coeff 0) := by rw [F.mul_assoc]
        _ = mul (const (cp *f finv (q.coeff 0))) (const (q.coeff 0)) := (const_mul_const _ _).symm
        _ = mul (const (cp *f finv (q.coeff 0))) q := by rw [← hq_const]
    · exact absurd hq0 hq
  | succ d ih =>
    intro p q hq hdeg hrel
    by_cases hqd : deg q ≤ d
    · exact ih p q hq hqd hrel
    · have hqeq : deg q = d + 1 := by omega
      rcases div_mod q hq p with ⟨s, r, hdiv, hrem⟩
      rcases hrem with rfl | hrlt
      · -- r = 0
        have hsq2 : mul (deriv s) (mul q q) = zero := by
          rw [hdiv, add_zero, deriv_mul, right_distrib] at hrel
          have hmid : mul (mul s (deriv q)) q = mul (mul s q) (deriv q) := by
            rw [mul_assoc, mul_comm (deriv q) q, ← mul_assoc]
          rw [hmid] at hrel
          have hsub := congrArg (fun x => sub x (mul (mul s q) (deriv q))) hrel
          dsimp [sub] at hsub
          rw [add_assoc, add_right_neg, add_zero] at hsub
          rw [← mul_assoc]; exact hsub
        rcases mul_eq_zero hsq2 with hds | hq2
        · rcases (deriv_eq_zero_iff s).mp hds with ⟨cs, rfl⟩
          exact ⟨cs, by rw [hdiv, add_zero]⟩
        · exact absurd hq2 (mul_ne_zero hq hq)
      · -- deg r < deg q, and we can check r = 0 or r ≠ 0
        by_cases hr0 : r = zero
        · subst hr0
          have hsq2 : mul (deriv s) (mul q q) = zero := by
            rw [hdiv, add_zero, deriv_mul, right_distrib] at hrel
            have hmid : mul (mul s (deriv q)) q = mul (mul s q) (deriv q) := by
              rw [mul_assoc, mul_comm (deriv q) q, ← mul_assoc]
            rw [hmid] at hrel
            have hsub := congrArg (fun x => sub x (mul (mul s q) (deriv q))) hrel
            dsimp [sub] at hsub
            rw [add_assoc, add_right_neg, add_zero] at hsub
            rw [← mul_assoc]; exact hsub
          rcases mul_eq_zero hsq2 with hds | hq2
          · rcases (deriv_eq_zero_iff s).mp hds with ⟨cs, rfl⟩
            exact ⟨cs, by rw [hdiv, add_zero]⟩
          · exact absurd hq2 (mul_ne_zero hq hq)
        · -- r ≠ 0 and deg r < deg q = d + 1, so deg r ≤ d
          -- First show deriv s = zero by degree comparison
          have hident : mul (deriv s) (mul q q) = sub (mul r (deriv q)) (mul (deriv r) q) := by
            rw [hdiv, deriv_add, deriv_mul, right_distrib, right_distrib, right_distrib] at hrel
            have hmid : mul (mul s (deriv q)) q = mul (mul s q) (deriv q) := by
              rw [mul_assoc, mul_comm (deriv q) q, ← mul_assoc]
            rw [hmid] at hrel
            rw [← mul_assoc]
            ext n
            have hn := congrArg (fun z => z.coeff n) hrel
            dsimp [add] at hn
            dsimp [sub, add, neg]
            generalize (mul (mul (deriv s) q) q).coeff n = A at hn ⊢
            generalize (mul (mul s q) (deriv q)).coeff n = B at hn
            generalize (mul (deriv r) q).coeff n = C at hn ⊢
            generalize (mul r (deriv q)).coeff n = D at hn ⊢
            have h1 : B +f (A +f C) = B +f D := by
              calc B +f (A +f C) = (B +f A) +f C := (F.add_assoc _ _ _).symm
                _ = (A +f B) +f C := by rw [F.add_comm B A]
                _ = B +f D := hn
            have h2 : A +f C = D := fadd_left_cancel h1
            have h3 := congrArg (fun x => x +f (-f C)) h2
            rw [F.add_assoc, fadd_right_neg, fadd_zero] at h3
            exact h3
          have hds : deriv s = zero := by
            apply Classical.byContradiction
            intro hds_ne
            have hq2_ne : mul q q ≠ zero := mul_ne_zero hq hq
            have hdegL : deg (mul (deriv s) (mul q q)) = deg (deriv s) + (deg q + deg q) := by
              rw [(deg_mul hds_ne hq2_ne).1, (deg_mul hq hq).1]
            have hdegR1 : deg (mul r (deriv q)) < deg q + deg q := by
              by_cases hdq0 : deriv q = zero
              · rw [hdq0, mul_zero]
                have : deg (zero : Poly k) = 0 := by
                  have hle : deg (zero : Poly k) ≤ 0 := deg_le_of_coeff_zero zero 0 (fun _ _ => rfl)
                  omega
                omega
              · rw [(deg_mul hr0 hdq0).1]
                rcases deg_deriv_lt (by omega : deg q ≥ 1) with h0 | hltq
                · exact absurd h0 hdq0
                · omega
            have hdegR2 : deg (mul (deriv r) q) < deg q + deg q := by
              by_cases hdr0 : deriv r = zero
              · rw [hdr0, zero_mul]
                have : deg (zero : Poly k) = 0 := by
                  have hle : deg (zero : Poly k) ≤ 0 := deg_le_of_coeff_zero zero 0 (fun _ _ => rfl)
                  omega
                omega
              · rw [(deg_mul hdr0 hq).1]
                have := deg_deriv_le r
                omega
            have hdegR : deg (sub (mul r (deriv q)) (mul (deriv r) q)) < deg q + deg q := by
              have := deg_sub_le (mul r (deriv q)) (mul (deriv r) q)
              omega
            rw [hident] at hdegL
            omega
          rw [hds, zero_mul] at hident
          have hrrel : mul (deriv q) r = mul q (deriv r) := by
            have h0 : sub (mul r (deriv q)) (mul (deriv r) q) = zero := hident.symm
            have h1 := (sub_eq_zero_iff _ _).mp h0
            rw [mul_comm r (deriv q), mul_comm (deriv r) q] at h1
            exact h1
          -- Apply strong IH to (q, r) since deg r ≤ d and r ≠ 0!
          rcases ih q r hr0 (by omega) hrrel with ⟨c, hqcr⟩
          by_cases hc : c = fzero
          · subst hc
            have : const fzero = (zero : Poly k) := (const_eq_zero_iff fzero).mpr rfl
            rw [this, zero_mul] at hqcr
            exact absurd hqcr hq
          · have hcne : const c ≠ zero := fun h => hc ((const_eq_zero_iff c).mp h)
            have hdeg_q : deg q = deg (const c) + deg r := by
              rw [hqcr, (deg_mul hcne hr0).1]
            rw [deg_const] at hdeg_q
            omega

end Poly

/-! ### Section 4: Field of Rational Functions k(t) and Formal Derivation -/

structure PolyFrac (k : Type) [FieldCharZero k] where
  num : Poly k
  den : Poly k
  hden : den ≠ Poly.zero

def ratEquiv (a b : PolyFrac k) : Prop :=
  Poly.mul a.num b.den = Poly.mul b.num a.den

theorem ratEquiv_refl (a : PolyFrac k) : ratEquiv a a := rfl

theorem ratEquiv_symm {a b : PolyFrac k} (h : ratEquiv a b) : ratEquiv b a := h.symm

theorem ratEquiv_trans {a b c : PolyFrac k} (hab : ratEquiv a b) (hbc : ratEquiv b c) :
    ratEquiv a c := by
  dsimp [ratEquiv] at hab hbc ⊢
  apply Poly.mul_left_cancel b.hden
  calc Poly.mul b.den (Poly.mul a.num c.den)
      = Poly.mul (Poly.mul a.num b.den) c.den := by
        rw [Poly.mul_comm b.den, Poly.mul_assoc, Poly.mul_comm c.den b.den, ← Poly.mul_assoc]
    _ = Poly.mul (Poly.mul b.num a.den) c.den := by rw [hab]
    _ = Poly.mul (Poly.mul b.num c.den) a.den := by
        rw [Poly.mul_assoc, Poly.mul_comm a.den c.den, ← Poly.mul_assoc]
    _ = Poly.mul (Poly.mul c.num b.den) a.den := by rw [hbc]
    _ = Poly.mul b.den (Poly.mul c.num a.den) := by
        rw [Poly.mul_comm c.num b.den, Poly.mul_assoc]

instance ratSetoid (k : Type) [FieldCharZero k] : Setoid (PolyFrac k) where
  r := ratEquiv
  iseqv := ⟨ratEquiv_refl, ratEquiv_symm, ratEquiv_trans⟩

def RatFunc (k : Type) [FieldCharZero k] : Type := Quotient (ratSetoid k)

namespace RatFunc

def mk (p q : Poly k) (hq : q ≠ Poly.zero) : RatFunc k :=
  Quotient.mk (ratSetoid k) ⟨p, q, hq⟩

theorem eq_iff (a b : PolyFrac k) :
    Quotient.mk (ratSetoid k) a = Quotient.mk (ratSetoid k) b ↔
    Poly.mul a.num b.den = Poly.mul b.num a.den :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

def ofPoly (p : Poly k) : RatFunc k := mk p Poly.one Poly.one_ne_zero
def zero : RatFunc k := ofPoly Poly.zero
def one : RatFunc k := ofPoly Poly.one
def const (c : k) : RatFunc k := ofPoly (Poly.const c)
def X : RatFunc k := ofPoly Poly.X

private def addRaw (a b : PolyFrac k) : PolyFrac k :=
  ⟨Poly.add (Poly.mul a.num b.den) (Poly.mul b.num a.den),
   Poly.mul a.den b.den, Poly.mul_ne_zero a.hden b.hden⟩

private def negRaw (a : PolyFrac k) : PolyFrac k :=
  ⟨Poly.neg a.num, a.den, a.hden⟩

private def mulRaw (a b : PolyFrac k) : PolyFrac k :=
  ⟨Poly.mul a.num b.num, Poly.mul a.den b.den, Poly.mul_ne_zero a.hden b.hden⟩

private def derivRaw (a : PolyFrac k) : PolyFrac k :=
  ⟨Poly.sub (Poly.mul (Poly.deriv a.num) a.den) (Poly.mul a.num (Poly.deriv a.den)),
   Poly.mul a.den a.den, Poly.mul_ne_zero a.hden a.hden⟩

def add : RatFunc k → RatFunc k → RatFunc k :=
  Quotient.lift₂ (fun a b => Quotient.mk (ratSetoid k) (addRaw a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change Poly.mul (Poly.add (Poly.mul a₁.num b₁.den) (Poly.mul b₁.num a₁.den)) (Poly.mul a₂.den b₂.den) =
           Poly.mul (Poly.add (Poly.mul a₂.num b₂.den) (Poly.mul b₂.num a₂.den)) (Poly.mul a₁.den b₁.den)
    have ha' : Poly.mul a₁.num a₂.den = Poly.mul a₂.num a₁.den := ha
    have hb' : Poly.mul b₁.num b₂.den = Poly.mul b₂.num b₁.den := hb
    rw [Poly.right_distrib, Poly.right_distrib]
    congr 1
    · calc Poly.mul (Poly.mul a₁.num b₁.den) (Poly.mul a₂.den b₂.den)
          = Poly.mul (Poly.mul a₁.num a₂.den) (Poly.mul b₁.den b₂.den) := by
            rw [Poly.mul_assoc, ← Poly.mul_assoc b₁.den, Poly.mul_comm b₁.den a₂.den,
                Poly.mul_assoc a₂.den, ← Poly.mul_assoc]
        _ = Poly.mul (Poly.mul a₂.num a₁.den) (Poly.mul b₁.den b₂.den) := by rw [ha']
        _ = Poly.mul (Poly.mul a₂.num b₂.den) (Poly.mul a₁.den b₁.den) := by
            rw [Poly.mul_assoc a₂.num a₁.den, Poly.mul_comm b₁.den b₂.den,
                ← Poly.mul_assoc a₁.den b₂.den b₁.den, Poly.mul_comm a₁.den b₂.den,
                Poly.mul_assoc b₂.den a₁.den b₁.den, ← Poly.mul_assoc]
    · calc Poly.mul (Poly.mul b₁.num a₁.den) (Poly.mul a₂.den b₂.den)
          = Poly.mul (Poly.mul b₁.num b₂.den) (Poly.mul a₁.den a₂.den) := by
            rw [Poly.mul_comm a₂.den b₂.den, Poly.mul_assoc, ← Poly.mul_assoc a₁.den,
                Poly.mul_comm a₁.den b₂.den, Poly.mul_assoc b₂.den, ← Poly.mul_assoc]
        _ = Poly.mul (Poly.mul b₂.num b₁.den) (Poly.mul a₁.den a₂.den) := by rw [hb']
        _ = Poly.mul (Poly.mul b₂.num a₂.den) (Poly.mul a₁.den b₁.den) := by
            rw [Poly.mul_comm a₁.den a₂.den, Poly.mul_assoc, ← Poly.mul_assoc b₁.den,
                Poly.mul_comm b₁.den a₂.den, Poly.mul_assoc a₂.den, ← Poly.mul_assoc,
                Poly.mul_comm b₁.den a₁.den])

def neg : RatFunc k → RatFunc k :=
  Quotient.lift (fun a => Quotient.mk (ratSetoid k) (negRaw a)) (by
    intro a b h
    apply Quotient.sound
    change Poly.mul (Poly.neg a.num) b.den = Poly.mul (Poly.neg b.num) a.den
    rw [Poly.neg_mul, Poly.neg_mul]
    exact congrArg Poly.neg h)

def sub (x y : RatFunc k) : RatFunc k := add x (neg y)

def mul : RatFunc k → RatFunc k → RatFunc k :=
  Quotient.lift₂ (fun a b => Quotient.mk (ratSetoid k) (mulRaw a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change Poly.mul (Poly.mul a₁.num b₁.num) (Poly.mul a₂.den b₂.den) =
           Poly.mul (Poly.mul a₂.num b₂.num) (Poly.mul a₁.den b₁.den)
    have ha' : Poly.mul a₁.num a₂.den = Poly.mul a₂.num a₁.den := ha
    have hb' : Poly.mul b₁.num b₂.den = Poly.mul b₂.num b₁.den := hb
    calc Poly.mul (Poly.mul a₁.num b₁.num) (Poly.mul a₂.den b₂.den)
        = Poly.mul (Poly.mul a₁.num a₂.den) (Poly.mul b₁.num b₂.den) := by
          rw [Poly.mul_assoc, ← Poly.mul_assoc b₁.num, Poly.mul_comm b₁.num a₂.den,
              Poly.mul_assoc a₂.den, ← Poly.mul_assoc]
      _ = Poly.mul (Poly.mul a₂.num a₁.den) (Poly.mul b₂.num b₁.den) := by rw [ha', hb']
      _ = Poly.mul (Poly.mul a₂.num b₂.num) (Poly.mul a₁.den b₁.den) := by
          rw [Poly.mul_assoc, ← Poly.mul_assoc a₁.den, Poly.mul_comm a₁.den b₂.num,
              Poly.mul_assoc b₂.num, ← Poly.mul_assoc])

def smul (c : k) (x : RatFunc k) : RatFunc k := mul (const c) x

def deriv : RatFunc k → RatFunc k :=
  Quotient.lift (fun a => Quotient.mk (ratSetoid k) (derivRaw a)) (by
    intro a b h
    apply Quotient.sound
    change Poly.mul (Poly.sub (Poly.mul (Poly.deriv a.num) a.den) (Poly.mul a.num (Poly.deriv a.den)))
                    (Poly.mul b.den b.den) =
           Poly.mul (Poly.sub (Poly.mul (Poly.deriv b.num) b.den) (Poly.mul b.num (Poly.deriv b.den)))
                    (Poly.mul a.den a.den)
    have h' : Poly.mul a.num b.den = Poly.mul b.num a.den := h
    have hd := congrArg Poly.deriv h'
    rw [Poly.deriv_mul, Poly.deriv_mul] at hd
    -- Multiply hd by a.den * b.den:
    -- (a.num' * b.den + a.num * b.den') * (a.den * b.den) = (b.num' * a.den + b.num * a.den') * (a.den * b.den)
    -- Use a.num * b.den = b.num * a.den to swap a.num * b.den' * a.den * b.den = b.num * a.den * b.den' * a.den
    have hd2 := congrArg (fun z => Poly.mul z (Poly.mul a.den b.den)) hd
    rw [Poly.right_distrib, Poly.right_distrib] at hd2
    have t1 : Poly.mul (Poly.mul (Poly.deriv a.num) b.den) (Poly.mul a.den b.den) =
              Poly.mul (Poly.mul (Poly.deriv a.num) a.den) (Poly.mul b.den b.den) := by
      rw [Poly.mul_assoc, ← Poly.mul_assoc b.den, Poly.mul_comm b.den a.den,
          Poly.mul_assoc a.den, ← Poly.mul_assoc]
    have t2 : Poly.mul (Poly.mul a.num (Poly.deriv b.den)) (Poly.mul a.den b.den) =
              Poly.mul (Poly.mul b.num (Poly.deriv b.den)) (Poly.mul a.den a.den) := by
      calc Poly.mul (Poly.mul a.num (Poly.deriv b.den)) (Poly.mul a.den b.den)
          = Poly.mul (Poly.mul a.num b.den) (Poly.mul (Poly.deriv b.den) a.den) := by
            rw [Poly.mul_comm a.den b.den, Poly.mul_assoc, ← Poly.mul_assoc (Poly.deriv b.den),
                Poly.mul_comm (Poly.deriv b.den) b.den, Poly.mul_assoc b.den, ← Poly.mul_assoc]
        _ = Poly.mul (Poly.mul b.num a.den) (Poly.mul (Poly.deriv b.den) a.den) := by rw [h']
        _ = Poly.mul (Poly.mul b.num (Poly.deriv b.den)) (Poly.mul a.den a.den) := by
            rw [Poly.mul_assoc, ← Poly.mul_assoc a.den, Poly.mul_comm a.den (Poly.deriv b.den),
                Poly.mul_assoc (Poly.deriv b.den), ← Poly.mul_assoc]
    have t3 : Poly.mul (Poly.mul (Poly.deriv b.num) a.den) (Poly.mul a.den b.den) =
              Poly.mul (Poly.mul (Poly.deriv b.num) b.den) (Poly.mul a.den a.den) := by
      rw [Poly.mul_comm a.den b.den, Poly.mul_assoc, ← Poly.mul_assoc a.den,
          Poly.mul_comm a.den b.den, Poly.mul_assoc b.den, ← Poly.mul_assoc]
    have t4 : Poly.mul (Poly.mul b.num (Poly.deriv a.den)) (Poly.mul a.den b.den) =
              Poly.mul (Poly.mul a.num (Poly.deriv a.den)) (Poly.mul b.den b.den) := by
      calc Poly.mul (Poly.mul b.num (Poly.deriv a.den)) (Poly.mul a.den b.den)
          = Poly.mul (Poly.mul b.num a.den) (Poly.mul (Poly.deriv a.den) b.den) := by
            rw [Poly.mul_assoc, ← Poly.mul_assoc (Poly.deriv a.den),
                Poly.mul_comm (Poly.deriv a.den) a.den, Poly.mul_assoc a.den, ← Poly.mul_assoc]
        _ = Poly.mul (Poly.mul a.num b.den) (Poly.mul (Poly.deriv a.den) b.den) := by rw [← h']
        _ = Poly.mul (Poly.mul a.num (Poly.deriv a.den)) (Poly.mul b.den b.den) := by
            rw [Poly.mul_assoc, ← Poly.mul_assoc b.den, Poly.mul_comm b.den (Poly.deriv a.den),
                Poly.mul_assoc (Poly.deriv a.den), ← Poly.mul_assoc]
    rw [t1, t2, t3, t4] at hd2
    rw [Poly.sub_mul, Poly.sub_mul]
    -- From A + D = C + B, deduce A - B = C - D
    ext n
    have hn := congrArg (fun p => p.coeff n) hd2
    dsimp [Poly.add] at hn
    dsimp [Poly.sub, Poly.add, Poly.neg]
    generalize (Poly.mul (Poly.mul (Poly.deriv a.num) a.den) (Poly.mul b.den b.den)).coeff n = A at hn ⊢
    generalize (Poly.mul (Poly.mul a.num (Poly.deriv a.den)) (Poly.mul b.den b.den)).coeff n = B at hn ⊢
    generalize (Poly.mul (Poly.mul (Poly.deriv b.num) b.den) (Poly.mul a.den a.den)).coeff n = C at hn ⊢
    generalize (Poly.mul (Poly.mul b.num (Poly.deriv b.den)) (Poly.mul a.den a.den)).coeff n = D at hn ⊢
    have h1 := congrArg (fun x => x +f (-f B +f -f D)) hn
    calc A +f -f B
        = (A +f -f B) +f fzero := (fadd_zero _).symm
      _ = (A +f -f B) +f (D +f -f D) := by rw [fadd_right_neg]
      _ = (A +f D) +f (-f B +f -f D) := by
          rw [F.add_assoc, ← F.add_assoc (-f B) D, F.add_comm (-f B) D,
              F.add_assoc D (-f B), ← F.add_assoc]
      _ = (C +f B) +f (-f B +f -f D) := h1
      _ = C +f ((B +f -f B) +f -f D) := by rw [F.add_assoc, ← F.add_assoc B (-f B)]
      _ = C +f -f D := by rw [fadd_right_neg, F.zero_add])

theorem add_assoc (x y z : RatFunc k) : add (add x y) z = add x (add y z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.add (Poly.mul (Poly.add (Poly.mul a.num b.den) (Poly.mul b.num a.den)) c.den)
                            (Poly.mul c.num (Poly.mul a.den b.den)))
                  (Poly.mul a.den (Poly.mul b.den c.den)) =
         Poly.mul (Poly.add (Poly.mul a.num (Poly.mul b.den c.den))
                            (Poly.mul (Poly.add (Poly.mul b.num c.den) (Poly.mul c.num b.den)) a.den))
                  (Poly.mul (Poly.mul a.den b.den) c.den)
  rw [Poly.mul_assoc a.den b.den c.den]
  congr 1
  rw [Poly.right_distrib, Poly.right_distrib, Poly.add_assoc]
  congr 1
  · rw [Poly.mul_assoc]
  · congr 1
    · rw [Poly.mul_assoc, Poly.mul_comm a.den c.den, ← Poly.mul_assoc]
    · rw [Poly.mul_comm a.den b.den, ← Poly.mul_assoc]

theorem add_comm (x y : RatFunc k) : add x y = add y x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.add (Poly.mul a.num b.den) (Poly.mul b.num a.den)) (Poly.mul b.den a.den) =
         Poly.mul (Poly.add (Poly.mul b.num a.den) (Poly.mul a.num b.den)) (Poly.mul a.den b.den)
  rw [Poly.add_comm (Poly.mul a.num b.den), Poly.mul_comm b.den a.den]

theorem zero_add (x : RatFunc k) : add zero x = x := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.add (Poly.mul Poly.zero a.den) (Poly.mul a.num Poly.one)) a.den =
         Poly.mul a.num (Poly.mul Poly.one a.den)
  rw [Poly.zero_mul, Poly.zero_add, Poly.mul_one, Poly.one_mul]

theorem add_zero (x : RatFunc k) : add x zero = x := by
  rw [add_comm, zero_add]

theorem add_left_neg (x : RatFunc k) : add (neg x) x = zero := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.add (Poly.mul (Poly.neg a.num) a.den) (Poly.mul a.num a.den)) Poly.one =
         Poly.mul Poly.zero (Poly.mul a.den a.den)
  rw [Poly.neg_mul, Poly.add_left_neg, Poly.zero_mul, Poly.zero_mul]

theorem add_right_neg (x : RatFunc k) : add x (neg x) = zero := by
  rw [add_comm, add_left_neg]

theorem sub_self (x : RatFunc k) : sub x x = zero := add_right_neg x

theorem sub_eq_zero_iff (x y : RatFunc k) : sub x y = zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun z => add z y) h
    dsimp [sub] at h1
    rw [add_assoc, add_left_neg, add_zero, zero_add] at h1
    exact h1
  · intro h; subst h; exact sub_self x

theorem mul_comm (x y : RatFunc k) : mul x y = mul y x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.mul a.num b.num) (Poly.mul b.den a.den) =
         Poly.mul (Poly.mul b.num a.num) (Poly.mul a.den b.den)
  rw [Poly.mul_comm a.num b.num, Poly.mul_comm b.den a.den]

theorem mul_assoc (x y z : RatFunc k) : mul (mul x y) z = mul x (mul y z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.mul (Poly.mul a.num b.num) c.num) (Poly.mul a.den (Poly.mul b.den c.den)) =
         Poly.mul (Poly.mul a.num (Poly.mul b.num c.num)) (Poly.mul (Poly.mul a.den b.den) c.den)
  rw [Poly.mul_assoc a.num b.num c.num, Poly.mul_assoc a.den b.den c.den]

theorem one_mul (x : RatFunc k) : mul one x = x := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.mul Poly.one a.num) a.den = Poly.mul a.num (Poly.mul Poly.one a.den)
  rw [Poly.one_mul, Poly.one_mul]

theorem mul_one (x : RatFunc k) : mul x one = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (x : RatFunc k) : mul zero x = zero := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.mul Poly.zero a.num) Poly.one = Poly.mul Poly.zero (Poly.mul Poly.one a.den)
  rw [Poly.zero_mul, Poly.zero_mul, Poly.zero_mul]

theorem mul_zero (x : RatFunc k) : mul x zero = zero := by
  rw [mul_comm, zero_mul]

theorem left_distrib (x y z : RatFunc k) : mul x (add y z) = add (mul x y) (mul x z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.mul a.num (Poly.add (Poly.mul b.num c.den) (Poly.mul c.num b.den)))
                  (Poly.mul (Poly.mul a.den b.den) (Poly.mul a.den c.den)) =
         Poly.mul (Poly.add (Poly.mul (Poly.mul a.num b.num) (Poly.mul a.den c.den))
                            (Poly.mul (Poly.mul a.num c.num) (Poly.mul a.den b.den)))
                  (Poly.mul a.den (Poly.mul b.den c.den))
  rw [Poly.left_distrib, Poly.right_distrib, Poly.right_distrib]
  congr 1
  · calc Poly.mul (Poly.mul a.num (Poly.mul b.num c.den)) (Poly.mul (Poly.mul a.den b.den) (Poly.mul a.den c.den))
        = Poly.mul (Poly.mul (Poly.mul a.num b.num) c.den) (Poly.mul (Poly.mul a.den c.den) (Poly.mul a.den b.den)) := by
          rw [Poly.mul_assoc a.num b.num c.den, Poly.mul_comm (Poly.mul a.den b.den)]
      _ = Poly.mul (Poly.mul (Poly.mul a.num b.num) (Poly.mul a.den c.den)) (Poly.mul c.den (Poly.mul a.den b.den)) := by
          rw [Poly.mul_assoc (Poly.mul a.num b.num), ← Poly.mul_assoc c.den,
              Poly.mul_comm c.den (Poly.mul a.den c.den), Poly.mul_assoc (Poly.mul a.den c.den), ← Poly.mul_assoc]
      _ = Poly.mul (Poly.mul (Poly.mul a.num b.num) (Poly.mul a.den c.den)) (Poly.mul a.den (Poly.mul b.den c.den)) := by
          congr 1; rw [Poly.mul_comm c.den, Poly.mul_assoc]
  · calc Poly.mul (Poly.mul a.num (Poly.mul c.num b.den)) (Poly.mul (Poly.mul a.den b.den) (Poly.mul a.den c.den))
        = Poly.mul (Poly.mul (Poly.mul a.num c.num) b.den) (Poly.mul (Poly.mul a.den b.den) (Poly.mul a.den c.den)) := by
          rw [Poly.mul_assoc a.num c.num b.den]
      _ = Poly.mul (Poly.mul (Poly.mul a.num c.num) (Poly.mul a.den b.den)) (Poly.mul b.den (Poly.mul a.den c.den)) := by
          rw [Poly.mul_assoc (Poly.mul a.num c.num), ← Poly.mul_assoc b.den,
              Poly.mul_comm b.den (Poly.mul a.den b.den), Poly.mul_assoc (Poly.mul a.den b.den), ← Poly.mul_assoc]
      _ = Poly.mul (Poly.mul (Poly.mul a.num c.num) (Poly.mul a.den b.den)) (Poly.mul a.den (Poly.mul b.den c.den)) := by
          congr 1; rw [← Poly.mul_assoc, Poly.mul_comm b.den a.den, Poly.mul_assoc]

theorem right_distrib (x y z : RatFunc k) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_neg (x y : RatFunc k) : mul x (neg y) = neg (mul x y) := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.mul a.num (Poly.neg b.num)) (Poly.mul a.den b.den) =
         Poly.mul (Poly.neg (Poly.mul a.num b.num)) (Poly.mul a.den b.den)
  rw [Poly.mul_neg]

theorem neg_mul (x y : RatFunc k) : mul (neg x) y = neg (mul x y) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (x y z : RatFunc k) : mul x (sub y z) = sub (mul x y) (mul x z) := by
  dsimp [sub]; rw [left_distrib, mul_neg]

theorem sub_mul (x y z : RatFunc k) : mul (sub x y) z = sub (mul x z) (mul y z) := by
  dsimp [sub]; rw [right_distrib, neg_mul]

theorem neg_add (x y : RatFunc k) : neg (add x y) = add (neg x) (neg y) := by
  have h : add (add x y) (add (neg x) (neg y)) = zero := by
    calc add (add x y) (add (neg x) (neg y))
        = add x (add y (add (neg x) (neg y))) := add_assoc _ _ _
      _ = add x (add (add (neg x) (neg y)) y) := by rw [add_comm y]
      _ = add x (add (neg x) (add (neg y) y)) := by rw [add_assoc]
      _ = add x (add (neg x) zero) := by rw [add_left_neg]
      _ = add x (neg x) := by rw [add_zero]
      _ = zero := add_right_neg x
  have h2 := congrArg (add (neg (add x y))) h
  rw [← add_assoc, add_left_neg, zero_add, add_zero] at h2
  exact h2.symm

theorem neg_neg (x : RatFunc k) : neg (neg x) = x := by
  have h := congrArg (add x) (add_left_neg (neg x))
  rw [add_comm (neg (neg x)) (neg x), ← add_assoc, add_right_neg, zero_add, add_zero] at h
  exact h

theorem ofPoly_add (p q : Poly k) : ofPoly (Poly.add p q) = add (ofPoly p) (ofPoly q) := by
  apply Quotient.sound
  change Poly.mul (Poly.add p q) (Poly.mul Poly.one Poly.one) =
         Poly.mul (Poly.add (Poly.mul p Poly.one) (Poly.mul q Poly.one)) Poly.one
  simp only [Poly.mul_one]

theorem ofPoly_mul (p q : Poly k) : ofPoly (Poly.mul p q) = mul (ofPoly p) (ofPoly q) := by
  apply Quotient.sound
  change Poly.mul (Poly.mul p q) (Poly.mul Poly.one Poly.one) =
         Poly.mul (Poly.mul p q) Poly.one
  rw [Poly.mul_one]

theorem ofPoly_sub (p q : Poly k) : ofPoly (Poly.sub p q) = sub (ofPoly p) (ofPoly q) := by
  apply Quotient.sound
  change Poly.mul (Poly.sub p q) (Poly.mul Poly.one Poly.one) =
         Poly.mul (Poly.add (Poly.mul p Poly.one) (Poly.mul (Poly.neg q) Poly.one)) Poly.one
  simp only [Poly.mul_one]
  rfl

theorem const_add (a b : k) : const (a +f b) = add (const a) (const b) := by
  dsimp [const]; rw [← Poly.const_add, ofPoly_add]

theorem const_mul (a b : k) : const (a *f b) = mul (const a) (const b) := by
  dsimp [const]; rw [← Poly.const_mul_const, ofPoly_mul]

theorem one_ne_zero : (one : RatFunc k) ≠ zero := by
  intro h
  have h' := (eq_iff _ _).mp h
  change Poly.mul Poly.one Poly.one = Poly.mul Poly.zero Poly.one at h'
  rw [Poly.mul_one, Poly.mul_one] at h'
  exact Poly.one_ne_zero h'

theorem deriv_ofPoly (p : Poly k) : deriv (ofPoly p) = ofPoly (Poly.deriv p) := by
  apply Quotient.sound
  change Poly.mul (Poly.sub (Poly.mul (Poly.deriv p) Poly.one) (Poly.mul p (Poly.deriv Poly.one))) Poly.one =
         Poly.mul (Poly.deriv p) (Poly.mul Poly.one Poly.one)
  rw [Poly.deriv_one, Poly.mul_zero]
  simp only [Poly.mul_one]
  dsimp [Poly.sub]
  have hz : Poly.neg (Poly.zero : Poly k) = Poly.zero := by ext n; exact fneg_zero
  rw [hz, Poly.add_zero]

theorem deriv_zero : deriv (zero : RatFunc k) = zero := by
  dsimp [zero]; rw [deriv_ofPoly, Poly.deriv_zero]

theorem deriv_one : deriv (one : RatFunc k) = zero := by
  dsimp [one, zero]; rw [deriv_ofPoly, Poly.deriv_one]

theorem deriv_X : deriv (X : RatFunc k) = one := by
  dsimp [X, one]; rw [deriv_ofPoly, Poly.deriv_X]

theorem deriv_const (c : k) : deriv (const c) = zero := by
  dsimp [const, zero]; rw [deriv_ofPoly, Poly.deriv_const]

theorem deriv_add (x y : RatFunc k) : deriv (add x y) = add (deriv x) (deriv y) := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.sub (Poly.mul (Poly.deriv (Poly.add (Poly.mul a.num b.den) (Poly.mul b.num a.den)))
                                      (Poly.mul a.den b.den))
                            (Poly.mul (Poly.add (Poly.mul a.num b.den) (Poly.mul b.num a.den))
                                      (Poly.deriv (Poly.mul a.den b.den))))
                  (Poly.mul (Poly.mul a.den a.den) (Poly.mul b.den b.den)) =
         Poly.mul (Poly.add (Poly.mul (Poly.sub (Poly.mul (Poly.deriv a.num) a.den) (Poly.mul a.num (Poly.deriv a.den)))
                                      (Poly.mul b.den b.den))
                            (Poly.mul (Poly.sub (Poly.mul (Poly.deriv b.num) b.den) (Poly.mul b.num (Poly.deriv b.den)))
                                      (Poly.mul a.den a.den)))
                  (Poly.mul (Poly.mul a.den b.den) (Poly.mul a.den b.den))
  -- Both denominators are equal: (a.den*a.den)*(b.den*b.den) = (a.den*b.den)*(a.den*b.den)
  have hden_eq : Poly.mul (Poly.mul a.den a.den) (Poly.mul b.den b.den) =
                 Poly.mul (Poly.mul a.den b.den) (Poly.mul a.den b.den) := by
    rw [Poly.mul_assoc a.den a.den, ← Poly.mul_assoc a.den b.den b.den,
        Poly.mul_comm a.den b.den, Poly.mul_assoc b.den a.den b.den, ← Poly.mul_assoc,
        Poly.mul_comm b.den a.den]
  rw [hden_eq]
  congr 1
  rw [Poly.deriv_add, Poly.deriv_mul, Poly.deriv_mul, Poly.deriv_mul]
  rw [Poly.right_distrib, Poly.right_distrib, Poly.right_distrib]
  rw [Poly.left_distrib, Poly.right_distrib, Poly.right_distrib]
  rw [Poly.sub_mul, Poly.sub_mul]
  ext n
  have h1 : Poly.mul (Poly.mul (Poly.deriv a.num) b.den) (Poly.mul a.den b.den) =
            Poly.mul (Poly.mul (Poly.deriv a.num) a.den) (Poly.mul b.den b.den) := by
    rw [Poly.mul_assoc, ← Poly.mul_assoc b.den, Poly.mul_comm b.den a.den,
        Poly.mul_assoc a.den, ← Poly.mul_assoc]
  have h2 : Poly.mul (Poly.mul a.num (Poly.deriv b.den)) (Poly.mul a.den b.den) =
            Poly.mul (Poly.mul a.num b.den) (Poly.mul a.den (Poly.deriv b.den)) := by
    rw [Poly.mul_assoc a.num (Poly.deriv b.den), Poly.mul_comm (Poly.deriv b.den) (Poly.mul a.den b.den),
        Poly.mul_assoc a.den b.den (Poly.deriv b.den), Poly.mul_comm a.den (Poly.mul b.den (Poly.deriv b.den)),
        Poly.mul_assoc b.den (Poly.deriv b.den) a.den, Poly.mul_comm (Poly.deriv b.den) a.den,
        ← Poly.mul_assoc a.num b.den]
  have h3 : Poly.mul (Poly.mul (Poly.deriv b.num) a.den) (Poly.mul a.den b.den) =
            Poly.mul (Poly.mul (Poly.deriv b.num) b.den) (Poly.mul a.den a.den) := by
    rw [Poly.mul_comm a.den b.den, Poly.mul_assoc, ← Poly.mul_assoc a.den,
        Poly.mul_comm a.den b.den, Poly.mul_assoc b.den, ← Poly.mul_assoc]
  have h4 : Poly.mul (Poly.mul b.num (Poly.deriv a.den)) (Poly.mul a.den b.den) =
            Poly.mul (Poly.mul b.num a.den) (Poly.mul (Poly.deriv a.den) b.den) := by
    rw [Poly.mul_assoc, ← Poly.mul_assoc (Poly.deriv a.den),
        Poly.mul_comm (Poly.deriv a.den) a.den, Poly.mul_assoc a.den, ← Poly.mul_assoc]
  have h5 : Poly.mul (Poly.mul a.num b.den) (Poly.mul (Poly.deriv a.den) b.den) =
            Poly.mul (Poly.mul a.num (Poly.deriv a.den)) (Poly.mul b.den b.den) := by
    rw [Poly.mul_assoc, ← Poly.mul_assoc b.den, Poly.mul_comm b.den (Poly.deriv a.den),
        Poly.mul_assoc (Poly.deriv a.den), ← Poly.mul_assoc]
  have h6 : Poly.mul (Poly.mul b.num a.den) (Poly.mul a.den (Poly.deriv b.den)) =
            Poly.mul (Poly.mul b.num (Poly.deriv b.den)) (Poly.mul a.den a.den) := by
    rw [Poly.mul_comm a.den (Poly.deriv b.den), Poly.mul_assoc, ← Poly.mul_assoc a.den,
        Poly.mul_comm a.den (Poly.deriv b.den), Poly.mul_assoc (Poly.deriv b.den), ← Poly.mul_assoc]
  rw [h1, h2, h3, h4, h5, h6]
  dsimp [Poly.sub, Poly.add, Poly.neg]
  generalize (Poly.mul (Poly.mul (Poly.deriv a.num) a.den) (Poly.mul b.den b.den)).coeff n = A1
  generalize (Poly.mul (Poly.mul a.num b.den) (Poly.mul a.den (Poly.deriv b.den))).coeff n = X1
  generalize (Poly.mul (Poly.mul (Poly.deriv b.num) b.den) (Poly.mul a.den a.den)).coeff n = B1
  generalize (Poly.mul (Poly.mul b.num a.den) (Poly.mul (Poly.deriv a.den) b.den)).coeff n = X2
  generalize (Poly.mul (Poly.mul a.num (Poly.deriv a.den)) (Poly.mul b.den b.den)).coeff n = A2
  generalize (Poly.mul (Poly.mul b.num (Poly.deriv b.den)) (Poly.mul a.den a.den)).coeff n = B2
  rw [fneg_add, fneg_add, fneg_add]
  calc ((A1 +f X1) +f (B1 +f X2)) +f ((-f A2 +f -f X2) +f (-f X1 +f -f B2))
      = (A1 +f (X1 +f (B1 +f X2))) +f ((-f A2 +f -f X2) +f (-f X1 +f -f B2)) := by rw [F.add_assoc A1 X1]
    _ = ((A1 +f B1) +f (X1 +f X2)) +f ((-f A2 +f -f B2) +f (-f X1 +f -f X2)) := by
        congr 1
        · rw [← F.add_assoc X1 B1, F.add_comm X1 B1, F.add_assoc B1 X1, ← F.add_assoc A1 B1]
        · rw [F.add_assoc (-f A2), ← F.add_assoc (-f X2) (-f X1), F.add_comm (-f X2) (-f X1),
              F.add_comm (-f X1 +f -f X2) (-f B2), ← F.add_assoc (-f A2)]
    _ = ((A1 +f B1) +f (-f A2 +f -f B2)) +f ((X1 +f X2) +f (-f X1 +f -f X2)) := by
        rw [F.add_assoc (A1 +f B1), ← F.add_assoc (X1 +f X2), F.add_comm (X1 +f X2) (-f A2 +f -f B2),
            F.add_assoc (-f A2 +f -f B2), ← F.add_assoc (A1 +f B1)]
    _ = ((A1 +f B1) +f (-f A2 +f -f B2)) +f fzero := by
        congr 1
        rw [← fneg_add X1 X2, fadd_right_neg]
    _ = (A1 +f B1) +f (-f A2 +f -f B2) := fadd_zero _
    _ = (A1 +f -f A2) +f (B1 +f -f B2) := by
        rw [F.add_assoc A1 B1, ← F.add_assoc B1 (-f A2), F.add_comm B1 (-f A2),
            F.add_assoc (-f A2) B1, ← F.add_assoc A1 (-f A2)]

theorem deriv_mul (x y : RatFunc k) :
    deriv (mul x y) = add (mul (deriv x) y) (mul x (deriv y)) := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  apply Quotient.sound
  change Poly.mul (Poly.sub (Poly.mul (Poly.deriv (Poly.mul a.num b.num)) (Poly.mul a.den b.den))
                            (Poly.mul (Poly.mul a.num b.num) (Poly.deriv (Poly.mul a.den b.den))))
                  (Poly.mul (Poly.mul (Poly.mul a.den a.den) b.den) (Poly.mul a.den (Poly.mul b.den b.den))) =
         Poly.mul (Poly.add (Poly.mul (Poly.mul (Poly.sub (Poly.mul (Poly.deriv a.num) a.den) (Poly.mul a.num (Poly.deriv a.den))) b.num)
                                      (Poly.mul a.den (Poly.mul b.den b.den)))
                            (Poly.mul (Poly.mul a.num (Poly.sub (Poly.mul (Poly.deriv b.num) b.den) (Poly.mul b.num (Poly.deriv b.den))))
                                      (Poly.mul (Poly.mul a.den a.den) b.den)))
                  (Poly.mul (Poly.mul a.den b.den) (Poly.mul a.den b.den))
  -- Factor out common factor (a.den * b.den) * (a.den * b.den) from LHS denominator:
  -- ((a.den*a.den)*b.den)*(a.den*(b.den*b.den)) = (a.den*b.den)*((a.den*b.den)*(a.den*b.den))
  have hD : Poly.mul (Poly.mul (Poly.mul a.den a.den) b.den) (Poly.mul a.den (Poly.mul b.den b.den)) =
            Poly.mul (Poly.mul a.den b.den) (Poly.mul (Poly.mul a.den b.den) (Poly.mul a.den b.den)) := by
    calc Poly.mul (Poly.mul (Poly.mul a.den a.den) b.den) (Poly.mul a.den (Poly.mul b.den b.den))
        = Poly.mul (Poly.mul a.den (Poly.mul a.den b.den)) (Poly.mul (Poly.mul a.den b.den) b.den) := by
          rw [Poly.mul_assoc a.den a.den b.den, Poly.mul_assoc a.den b.den b.den]
      _ = Poly.mul (Poly.mul a.den b.den) (Poly.mul (Poly.mul a.den b.den) (Poly.mul a.den b.den)) := by
          rw [Poly.mul_comm a.den (Poly.mul a.den b.den), Poly.mul_assoc,
              ← Poly.mul_assoc a.den (Poly.mul a.den b.den) b.den,
              Poly.mul_comm a.den (Poly.mul a.den b.den), Poly.mul_assoc (Poly.mul a.den b.den) a.den b.den]
  rw [hD, ← Poly.mul_assoc]
  congr 1
  -- Goal: ((a.num*b.num)'*(a.den*b.den) - (a.num*b.num)*(a.den*b.den)') * (a.den*b.den)
  --     = ((a.num'*a.den - a.num*a.den')*b.num) * (a.den*(b.den*b.den))
  --     + (a.num*(b.num'*b.den - b.num*b.den')) * ((a.den*a.den)*b.den)
  rw [Poly.deriv_mul, Poly.deriv_mul, Poly.right_distrib, Poly.left_distrib]
  rw [Poly.sub_mul, Poly.right_distrib, Poly.right_distrib]
  rw [Poly.sub_mul, Poly.sub_mul, Poly.mul_sub, Poly.sub_mul]
  -- Match the 4 terms!
  have t1 : Poly.mul (Poly.mul (Poly.mul (Poly.deriv a.num) b.num) (Poly.mul a.den b.den)) (Poly.mul a.den b.den) =
            Poly.mul (Poly.mul (Poly.mul (Poly.deriv a.num) a.den) b.num) (Poly.mul a.den (Poly.mul b.den b.den)) := by
    calc Poly.mul (Poly.mul (Poly.mul (Poly.deriv a.num) b.num) (Poly.mul a.den b.den)) (Poly.mul a.den b.den)
        = Poly.mul (Poly.mul (Poly.deriv a.num) b.num) (Poly.mul (Poly.mul a.den b.den) (Poly.mul a.den b.den)) := by
          rw [Poly.mul_assoc]
      _ = Poly.mul (Poly.mul (Poly.deriv a.num) b.num) (Poly.mul a.den (Poly.mul a.den (Poly.mul b.den b.den))) := by
          congr 1
          rw [Poly.mul_assoc a.den b.den, ← Poly.mul_assoc b.den a.den b.den,
              Poly.mul_comm b.den a.den, Poly.mul_assoc a.den b.den b.den]
      _ = Poly.mul (Poly.mul (Poly.mul (Poly.deriv a.num) a.den) b.num) (Poly.mul a.den (Poly.mul b.den b.den)) := by
          rw [← Poly.mul_assoc, Poly.mul_assoc (Poly.deriv a.num) b.num a.den,
              Poly.mul_comm b.num a.den, ← Poly.mul_assoc (Poly.deriv a.num) a.den b.num]
  have t2 : Poly.mul (Poly.mul (Poly.mul a.num (Poly.deriv b.num)) (Poly.mul a.den b.den)) (Poly.mul a.den b.den) =
            Poly.mul (Poly.mul a.num (Poly.mul (Poly.deriv b.num) b.den)) (Poly.mul (Poly.mul a.den a.den) b.den) := by
    calc Poly.mul (Poly.mul (Poly.mul a.num (Poly.deriv b.num)) (Poly.mul a.den b.den)) (Poly.mul a.den b.den)
        = Poly.mul (Poly.mul a.num (Poly.deriv b.num)) (Poly.mul (Poly.mul a.den b.den) (Poly.mul a.den b.den)) := by
          rw [Poly.mul_assoc]
      _ = Poly.mul (Poly.mul a.num (Poly.deriv b.num)) (Poly.mul b.den (Poly.mul (Poly.mul a.den a.den) b.den)) := by
          congr 1
          rw [Poly.mul_comm a.den b.den, Poly.mul_assoc b.den a.den,
              Poly.mul_comm b.den a.den, Poly.mul_assoc a.den a.den b.den]
      _ = Poly.mul (Poly.mul a.num (Poly.mul (Poly.deriv b.num) b.den)) (Poly.mul (Poly.mul a.den a.den) b.den) := by
          rw [← Poly.mul_assoc, Poly.mul_assoc a.num (Poly.deriv b.num) b.den]
  have t3 : Poly.mul (Poly.mul (Poly.mul a.num b.num) (Poly.mul (Poly.deriv a.den) b.den)) (Poly.mul a.den b.den) =
            Poly.mul (Poly.mul (Poly.mul a.num (Poly.deriv a.den)) b.num) (Poly.mul a.den (Poly.mul b.den b.den)) := by
    calc Poly.mul (Poly.mul (Poly.mul a.num b.num) (Poly.mul (Poly.deriv a.den) b.den)) (Poly.mul a.den b.den)
        = Poly.mul (Poly.mul a.num b.num) (Poly.mul (Poly.mul (Poly.deriv a.den) b.den) (Poly.mul a.den b.den)) := by
          rw [Poly.mul_assoc]
      _ = Poly.mul (Poly.mul a.num b.num) (Poly.mul (Poly.deriv a.den) (Poly.mul a.den (Poly.mul b.den b.den))) := by
          congr 1
          rw [Poly.mul_assoc (Poly.deriv a.den) b.den, ← Poly.mul_assoc b.den a.den b.den,
              Poly.mul_comm b.den a.den, Poly.mul_assoc a.den b.den b.den]
      _ = Poly.mul (Poly.mul (Poly.mul a.num (Poly.deriv a.den)) b.num) (Poly.mul a.den (Poly.mul b.den b.den)) := by
          rw [← Poly.mul_assoc, Poly.mul_assoc a.num b.num (Poly.deriv a.den),
              Poly.mul_comm b.num (Poly.deriv a.den), ← Poly.mul_assoc a.num (Poly.deriv a.den) b.num]
  have t4 : Poly.mul (Poly.mul (Poly.mul a.num b.num) (Poly.mul a.den (Poly.deriv b.den))) (Poly.mul a.den b.den) =
            Poly.mul (Poly.mul a.num (Poly.mul b.num (Poly.deriv b.den))) (Poly.mul (Poly.mul a.den a.den) b.den) := by
    calc Poly.mul (Poly.mul (Poly.mul a.num b.num) (Poly.mul a.den (Poly.deriv b.den))) (Poly.mul a.den b.den)
        = Poly.mul (Poly.mul a.num b.num) (Poly.mul (Poly.mul a.den (Poly.deriv b.den)) (Poly.mul a.den b.den)) := by
          rw [Poly.mul_assoc]
      _ = Poly.mul (Poly.mul a.num b.num) (Poly.mul (Poly.deriv b.den) (Poly.mul (Poly.mul a.den a.den) b.den)) := by
          congr 1
          rw [Poly.mul_comm a.den (Poly.deriv b.den), Poly.mul_assoc (Poly.deriv b.den) a.den,
              ← Poly.mul_assoc a.den a.den b.den]
      _ = Poly.mul (Poly.mul a.num (Poly.mul b.num (Poly.deriv b.den))) (Poly.mul (Poly.mul a.den a.den) b.den) := by
          rw [← Poly.mul_assoc, Poly.mul_assoc a.num b.num (Poly.deriv b.den)]
  rw [t1, t2, t3, t4]
  -- (A1 + B1) - (A2 + B2) = (A1 - A2) + (B1 - B2)
  ext n; dsimp [Poly.sub, Poly.add, Poly.neg]
  rw [fneg_add]
  generalize (Poly.mul (Poly.mul (Poly.mul (Poly.deriv a.num) a.den) b.num) (Poly.mul a.den (Poly.mul b.den b.den))).coeff n = A1
  generalize (Poly.mul (Poly.mul a.num (Poly.mul (Poly.deriv b.num) b.den)) (Poly.mul (Poly.mul a.den a.den) b.den)).coeff n = B1
  generalize (Poly.mul (Poly.mul (Poly.mul a.num (Poly.deriv a.den)) b.num) (Poly.mul a.den (Poly.mul b.den b.den))).coeff n = A2
  generalize (Poly.mul (Poly.mul a.num (Poly.mul b.num (Poly.deriv b.den))) (Poly.mul (Poly.mul a.den a.den) b.den)).coeff n = B2
  rw [F.add_assoc A1 B1, ← F.add_assoc B1 (-f A2), F.add_comm B1 (-f A2),
      F.add_assoc (-f A2) B1, ← F.add_assoc A1 (-f A2)]

theorem deriv_smul (c : k) (x : RatFunc k) : deriv (smul c x) = smul c (deriv x) := by
  dsimp [smul]
  rw [deriv_mul, deriv_const, zero_mul, zero_add]

theorem deriv_neg (x : RatFunc k) : deriv (neg x) = neg (deriv x) := by
  have h1 : add (deriv (neg x)) (deriv x) = zero := by
    rw [← deriv_add, add_left_neg, deriv_zero]
  have h2 := congrArg (fun z => add z (neg (deriv x))) h1
  rw [add_assoc, add_right_neg, add_zero, zero_add] at h2
  exact h2

theorem deriv_sub (x y : RatFunc k) : deriv (sub x y) = sub (deriv x) (deriv y) := by
  dsimp [sub]; rw [deriv_add, deriv_neg]

-- Key Wronskian-Leibniz identity: f * D(f * Q) - D(f) * (f * Q) = f^2 * D(Q)
theorem wronskian_mul_self (f Q : RatFunc k) :
    sub (mul f (deriv (mul f Q))) (mul (deriv f) (mul f Q)) = mul (mul f f) (deriv Q) := by
  rw [deriv_mul, left_distrib]
  -- (f * (D f * Q) + f * (f * D Q)) - (D f * (f * Q)) = (f * f) * D Q
  have h1 : mul f (mul (deriv f) Q) = mul (deriv f) (mul f Q) := by
    rw [← mul_assoc, mul_comm f (deriv f), mul_assoc]
  rw [h1]
  dsimp [sub]
  rw [add_comm (mul (deriv f) (mul f Q)), add_assoc, add_right_neg, add_zero, mul_assoc]

-- Key annihilator theorem: if f ≠ 0 and f * D(g) - D(f) * g = 0, then ∃ c : k, g = const c * f
theorem wronskian_eq_zero_imp_smul (f g : RatFunc k) (hf : f ≠ zero)
    (hw : sub (mul f (deriv g)) (mul (deriv f) g) = zero) :
    ∃ c : k, g = smul c f := by
  refine Quotient.inductionOn₂ f g (fun a b hf hw => ?_) hf hw
  have ha_num : a.num ≠ Poly.zero := by
    intro h0
    apply hf
    apply Quotient.sound
    change Poly.mul a.num Poly.one = Poly.mul Poly.zero a.den
    rw [h0, Poly.zero_mul, Poly.zero_mul]
  have hw' : mul (Quotient.mk (ratSetoid k) a) (deriv (Quotient.mk (ratSetoid k) b)) =
             mul (deriv (Quotient.mk (ratSetoid k) a)) (Quotient.mk (ratSetoid k) b) :=
    (sub_eq_zero_iff _ _).mp hw
  have heq := (eq_iff _ _).mp hw'
  change Poly.mul (Poly.mul a.num (Poly.sub (Poly.mul (Poly.deriv b.num) b.den) (Poly.mul b.num (Poly.deriv b.den))))
                  (Poly.mul (Poly.mul a.den a.den) b.den) =
         Poly.mul (Poly.mul (Poly.sub (Poly.mul (Poly.deriv a.num) a.den) (Poly.mul a.num (Poly.deriv a.den))) b.num)
                  (Poly.mul a.den (Poly.mul b.den b.den)) at heq
  -- Let P = b.num * a.den, Q = a.num * b.den (note Q ≠ 0!).
  -- We prove P' * Q = P * Q'!
  let P := Poly.mul b.num a.den
  let Q := Poly.mul a.num b.den
  have hQ : Q ≠ Poly.zero := Poly.mul_ne_zero ha_num b.hden
  -- Notice: (P' * Q - P * Q') * (a.den * b.den) = LHS - RHS = 0!
  have hPQ_rel : Poly.mul (Poly.deriv P) Q = Poly.mul P (Poly.deriv Q) := by
    apply (Poly.sub_eq_zero_iff _ _).mp
    apply Poly.mul_left_cancel (Poly.mul_ne_zero a.hden b.hden)
    rw [Poly.mul_zero, Poly.mul_comm (Poly.mul a.den b.den)]
    -- Show (P' * Q - P * Q') * (a.den * b.den) = LHS - RHS
    have hdiff : Poly.sub
        (Poly.mul (Poly.mul a.num (Poly.sub (Poly.mul (Poly.deriv b.num) b.den) (Poly.mul b.num (Poly.deriv b.den))))
                  (Poly.mul (Poly.mul a.den a.den) b.den))
        (Poly.mul (Poly.mul (Poly.sub (Poly.mul (Poly.deriv a.num) a.den) (Poly.mul a.num (Poly.deriv a.den))) b.num)
                  (Poly.mul a.den (Poly.mul b.den b.den))) = Poly.zero := by
      rw [heq, Poly.sub_self]
    rw [← hdiff]
    dsimp [P, Q]
    rw [Poly.deriv_mul, Poly.deriv_mul, Poly.right_distrib, Poly.left_distrib]
    rw [Poly.sub_mul, Poly.right_distrib, Poly.right_distrib]
    rw [Poly.mul_sub, Poly.sub_mul, Poly.sub_mul, Poly.sub_mul]
    have e1 : Poly.mul (Poly.mul (Poly.mul (Poly.deriv b.num) a.den) (Poly.mul a.num b.den)) (Poly.mul a.den b.den) =
              Poly.mul (Poly.mul a.num (Poly.mul (Poly.deriv b.num) b.den)) (Poly.mul (Poly.mul a.den a.den) b.den) := by
      calc Poly.mul (Poly.mul (Poly.mul (Poly.deriv b.num) a.den) (Poly.mul a.num b.den)) (Poly.mul a.den b.den)
          = Poly.mul (Poly.mul (Poly.deriv b.num) b.den) (Poly.mul (Poly.mul a.den a.num) (Poly.mul a.den b.den)) := by
            rw [Poly.mul_assoc (Poly.deriv b.num) a.den, ← Poly.mul_assoc a.den a.num b.den,
                Poly.mul_comm (Poly.mul a.den a.num) b.den, ← Poly.mul_assoc (Poly.deriv b.num) b.den,
                Poly.mul_assoc (Poly.mul (Poly.deriv b.num) b.den)]
        _ = Poly.mul (Poly.mul a.num (Poly.mul (Poly.deriv b.num) b.den)) (Poly.mul (Poly.mul a.den a.den) b.den) := by
            rw [Poly.mul_comm a.den a.num, Poly.mul_assoc a.num a.den, ← Poly.mul_assoc (Poly.mul (Poly.deriv b.num) b.den),
                Poly.mul_comm (Poly.mul (Poly.deriv b.num) b.den) a.num, Poly.mul_assoc a.den a.den b.den]
    have e2 : Poly.mul (Poly.mul (Poly.mul b.num (Poly.deriv a.den)) (Poly.mul a.num b.den)) (Poly.mul a.den b.den) =
              Poly.mul (Poly.mul (Poly.mul a.num (Poly.deriv a.den)) b.num) (Poly.mul a.den (Poly.mul b.den b.den)) := by
      calc Poly.mul (Poly.mul (Poly.mul b.num (Poly.deriv a.den)) (Poly.mul a.num b.den)) (Poly.mul a.den b.den)
          = Poly.mul (Poly.mul (Poly.mul b.num (Poly.deriv a.den)) a.num) (Poly.mul b.den (Poly.mul a.den b.den)) := by
            rw [Poly.mul_assoc (Poly.mul b.num (Poly.deriv a.den)) (Poly.mul a.num b.den),
                Poly.mul_assoc a.num b.den (Poly.mul a.den b.den),
                ← Poly.mul_assoc (Poly.mul b.num (Poly.deriv a.den)) a.num]
        _ = Poly.mul (Poly.mul (Poly.mul a.num (Poly.deriv a.den)) b.num) (Poly.mul a.den (Poly.mul b.den b.den)) := by
            congr 1
            · rw [Poly.mul_comm b.num (Poly.deriv a.den), Poly.mul_assoc (Poly.deriv a.den),
                  Poly.mul_comm b.num a.num, ← Poly.mul_assoc, Poly.mul_comm (Poly.deriv a.den) a.num]
            · rw [← Poly.mul_assoc, Poly.mul_comm b.den a.den, Poly.mul_assoc]
    have e3 : Poly.mul (Poly.mul (Poly.mul b.num a.den) (Poly.mul (Poly.deriv a.num) b.den)) (Poly.mul a.den b.den) =
              Poly.mul (Poly.mul (Poly.mul (Poly.deriv a.num) a.den) b.num) (Poly.mul a.den (Poly.mul b.den b.den)) := by
      calc Poly.mul (Poly.mul (Poly.mul b.num a.den) (Poly.mul (Poly.deriv a.num) b.den)) (Poly.mul a.den b.den)
          = Poly.mul (Poly.mul (Poly.mul b.num a.den) (Poly.deriv a.num)) (Poly.mul b.den (Poly.mul a.den b.den)) := by
            rw [Poly.mul_assoc (Poly.mul b.num a.den) (Poly.mul (Poly.deriv a.num) b.den),
                Poly.mul_assoc (Poly.deriv a.num) b.den (Poly.mul a.den b.den),
                ← Poly.mul_assoc (Poly.mul b.num a.den) (Poly.deriv a.num)]
        _ = Poly.mul (Poly.mul (Poly.mul (Poly.deriv a.num) a.den) b.num) (Poly.mul a.den (Poly.mul b.den b.den)) := by
            congr 1
            · rw [Poly.mul_comm b.num a.den, Poly.mul_assoc a.den, Poly.mul_comm b.num (Poly.deriv a.num),
                  ← Poly.mul_assoc, Poly.mul_comm a.den (Poly.deriv a.num)]
            · rw [← Poly.mul_assoc, Poly.mul_comm b.den a.den, Poly.mul_assoc]
    have e4 : Poly.mul (Poly.mul (Poly.mul b.num a.den) (Poly.mul a.num (Poly.deriv b.den))) (Poly.mul a.den b.den) =
              Poly.mul (Poly.mul a.num (Poly.mul b.num (Poly.deriv b.den))) (Poly.mul (Poly.mul a.den a.den) b.den) := by
      calc Poly.mul (Poly.mul (Poly.mul b.num a.den) (Poly.mul a.num (Poly.deriv b.den))) (Poly.mul a.den b.den)
          = Poly.mul (Poly.mul (Poly.mul b.num (Poly.mul a.num (Poly.deriv b.den))) a.den) (Poly.mul a.den b.den) := by
            congr 1
            rw [Poly.mul_comm b.num a.den, Poly.mul_assoc a.den b.num, Poly.mul_comm a.den]
        _ = Poly.mul (Poly.mul a.num (Poly.mul b.num (Poly.deriv b.den))) (Poly.mul (Poly.mul a.den a.den) b.den) := by
            rw [Poly.mul_assoc (Poly.mul b.num (Poly.mul a.num (Poly.deriv b.den))) a.den,
                ← Poly.mul_assoc a.den a.den b.den]
            congr 1
            rw [← Poly.mul_assoc b.num a.num (Poly.deriv b.den), Poly.mul_comm b.num a.num,
                Poly.mul_assoc a.num b.num (Poly.deriv b.den)]
    rw [e1, e2, e3, e4]
    ext n; dsimp [Poly.sub, Poly.add, Poly.neg]
    rw [fneg_add, fneg_add, fneg_neg]
    generalize (Poly.mul (Poly.mul a.num (Poly.mul (Poly.deriv b.num) b.den)) (Poly.mul (Poly.mul a.den a.den) b.den)).coeff n = A
    generalize (Poly.mul (Poly.mul (Poly.mul a.num (Poly.deriv a.den)) b.num) (Poly.mul a.den (Poly.mul b.den b.den))).coeff n = B
    generalize (Poly.mul (Poly.mul (Poly.mul (Poly.deriv a.num) a.den) b.num) (Poly.mul a.den (Poly.mul b.den b.den))).coeff n = C
    generalize (Poly.mul (Poly.mul a.num (Poly.mul b.num (Poly.deriv b.den))) (Poly.mul (Poly.mul a.den a.den) b.den)).coeff n = D
    calc (A +f B) +f (-f C +f -f D)
        = (A +f B) +f (-f D +f -f C) := by rw [F.add_comm (-f C) (-f D)]
      _ = (A +f -f D) +f (B +f -f C) := by
          rw [F.add_assoc A B, ← F.add_assoc B (-f D), F.add_comm B (-f D),
              F.add_assoc (-f D) B, ← F.add_assoc A (-f D)]
      _ = (A +f -f D) +f (-f C +f B) := by rw [F.add_comm B (-f C)]
  rcases Poly.poly_deriv_quot_zero (Poly.deg Q) P Q hQ (Nat.le_refl _) hPQ_rel with ⟨c, hPcQ⟩
  refine ⟨c, ?_⟩
  apply Quotient.sound
  change Poly.mul b.num (Poly.mul Poly.one a.den) =
         Poly.mul (Poly.mul (Poly.const c) a.num) b.den
  rw [Poly.one_mul, Poly.mul_assoc]
  exact hPcQ

-- Helper: (mk P (g^m) _)^2 * ofPoly (g^(2m) * q) = ofPoly (P^2 * q)
theorem mk_sq_mul_den_sq (P g q : Poly k) (hg : g ≠ Poly.zero) (m : Nat) :
    mul (mul (mk P (Poly.pow g m) (Poly.pow_ne_zero hg m))
             (mk P (Poly.pow g m) (Poly.pow_ne_zero hg m)))
        (ofPoly (Poly.mul (Poly.mul (Poly.pow g m) (Poly.pow g m)) q)) =
    ofPoly (Poly.mul (Poly.mul P P) q) := by
  apply Quotient.sound
  change Poly.mul (Poly.mul (Poly.mul P P) (Poly.mul (Poly.mul (Poly.pow g m) (Poly.pow g m)) q)) Poly.one =
         Poly.mul (Poly.mul (Poly.mul P P) q) (Poly.mul (Poly.mul (Poly.pow g m) (Poly.pow g m)) Poly.one)
  rw [Poly.mul_one, Poly.mul_one, Poly.mul_comm (Poly.mul (Poly.pow g m) (Poly.pow g m)) q, ← Poly.mul_assoc]

end RatFunc

/-! ### Section 5: Lie Algebras, Class-2 Nilpotency, Annihilators, and Residual Finite-Dimensionality -/

structure LieAlgebra (k : Type) [FieldCharZero k] (L : Type) where
  zero : L
  add : L → L → L
  neg : L → L
  smul : k → L → L
  bracket : L → L → L
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ a b x, smul (a +f b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (a *f b) x = smul a (smul b x)
  one_smul : ∀ x, smul FieldCharZero.one x = x
  bracket_add_left : ∀ x y z, bracket (add x y) z = add (bracket x z) (bracket y z)
  bracket_add_right : ∀ x y z, bracket x (add y z) = add (bracket x y) (bracket x z)
  bracket_smul_left : ∀ c x y, bracket (smul c x) y = smul c (bracket x y)
  bracket_smul_right : ∀ c x y, bracket x (smul c y) = smul c (bracket x y)
  bracket_self : ∀ x, bracket x x = zero
  jacobi : ∀ x y z, add (add (bracket (bracket x y) z) (bracket (bracket y z) x))
                        (bracket (bracket z x) y) = zero

section LieDefs
variable {L : Type} (LA : LieAlgebra k L)

def lsum : Nat → (Nat → L) → L
  | 0, _ => LA.zero
  | n + 1, v => LA.add (lsum n v) (v n)

def IsNilpotentClass2 : Prop :=
  ∀ x y z : L, LA.bracket (LA.bracket x y) z = LA.zero

def IsNonAbelian : Prop :=
  ∃ x y : L, LA.bracket x y ≠ LA.zero

def InCenter (z : L) : Prop :=
  ∀ y : L, LA.bracket z y = LA.zero

def InAnnihilator (x y : L) : Prop :=
  LA.bracket x y = LA.zero

-- Annihilator of x is finite-dimensional modulo the center:
-- there exist d elements b_0, ..., b_{d-1} in L such that every y in Ann(x)
-- is a k-linear combination of b_0, ..., b_{d-1} plus an element of Z(L).
def AnnFinDimModCenter (x : L) : Prop :=
  ∃ (d : Nat) (b : Nat → L), ∀ y : L, InAnnihilator LA x y →
    ∃ (c : Nat → k) (z : L), InCenter LA z ∧ y = LA.add (lsum LA d (fun i => LA.smul (c i) (b i))) z

def AllNonCentralAnnFinDimModCenter : Prop :=
  ∀ x : L, ¬ InCenter LA x → AnnFinDimModCenter LA x

structure LieIdeal (I : L → Prop) : Prop where
  zero_mem : I LA.zero
  add_mem : ∀ x y, I x → I y → I (LA.add x y)
  neg_mem : ∀ x, I x → I (LA.neg x)
  smul_mem : ∀ c x, I x → I (LA.smul c x)
  bracket_mem_right : ∀ x y, I x → I (LA.bracket x y)
  bracket_mem_left : ∀ x y, I y → I (LA.bracket x y)

-- I has finite codimension in L: L / I is spanned over k by finitely many cosets r_0 + I, ..., r_{d-1} + I
def FiniteCodimension (I : L → Prop) : Prop :=
  ∃ (d : Nat) (r : Nat → L), ∀ x : L,
    ∃ (c : Nat → k) (u : L), I u ∧ x = LA.add (lsum LA d (fun i => LA.smul (c i) (r i))) u

def ResiduallyFiniteDimensional : Prop :=
  ∀ x : L, x ≠ LA.zero →
    ∃ I : L → Prop, LieIdeal LA I ∧ FiniteCodimension LA I ∧ ¬ I x

/-! ### Section 5.1: Finite-Dimensional Linear Dependence Modulo a Subspace -/

theorem zero_smul_L (x : L) : LA.smul fzero x = LA.zero := by
  have h : LA.add (LA.smul fzero x) (LA.smul fzero x) = LA.add (LA.smul fzero x) LA.zero := by
    rw [← LA.add_smul, F.zero_add, LA.add_comm (LA.smul fzero x), LA.zero_add]
  have h1 := congrArg (LA.add (LA.neg (LA.smul fzero x))) h
  rw [← LA.add_assoc, ← LA.add_assoc, LA.add_left_neg, LA.zero_add, LA.zero_add] at h1
  exact h1

theorem smul_zero_L (c : k) : LA.smul c LA.zero = LA.zero := by
  have h : LA.add (LA.smul c LA.zero) (LA.smul c LA.zero) = LA.add (LA.smul c LA.zero) LA.zero := by
    rw [← LA.smul_add, LA.zero_add, LA.add_comm (LA.smul c LA.zero), LA.zero_add]
  have h1 := congrArg (LA.add (LA.neg (LA.smul c LA.zero))) h
  rw [← LA.add_assoc, ← LA.add_assoc, LA.add_left_neg, LA.zero_add, LA.zero_add] at h1
  exact h1

theorem neg_eq_smul_neg_one (x : L) : LA.neg x = LA.smul (-f fone) x := by
  have h : LA.add x (LA.smul (-f fone) x) = LA.zero := by
    calc LA.add x (LA.smul (-f fone) x)
        = LA.add (LA.smul fone x) (LA.smul (-f fone) x) := by rw [LA.one_smul]
      _ = LA.smul (fone +f -f fone) x := (LA.add_smul _ _ _).symm
      _ = LA.smul fzero x := by rw [fadd_right_neg]
      _ = LA.zero := zero_smul_L LA x
  have h1 := congrArg (LA.add (LA.neg x)) h
  rw [← LA.add_assoc, LA.add_left_neg, LA.zero_add, LA.add_comm (LA.neg x), LA.zero_add] at h1
  exact h1.symm

theorem lsum_congr (n : Nat) (v₁ v₂ : Nat → L) (h : ∀ i < n, v₁ i = v₂ i) :
    lsum LA n v₁ = lsum LA n v₂ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [lsum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem lsum_add (n : Nat) (v₁ v₂ : Nat → L) :
    lsum LA n (fun i => LA.add (v₁ i) (v₂ i)) = LA.add (lsum LA n v₁) (lsum LA n v₂) := by
  induction n with
  | zero => symm; exact LA.zero_add LA.zero
  | succ n ih =>
    dsimp [lsum]
    rw [ih]
    calc LA.add (LA.add (lsum LA n v₁) (lsum LA n v₂)) (LA.add (v₁ n) (v₂ n))
        = LA.add (lsum LA n v₁) (LA.add (lsum LA n v₂) (LA.add (v₁ n) (v₂ n))) := LA.add_assoc _ _ _
      _ = LA.add (lsum LA n v₁) (LA.add (LA.add (lsum LA n v₂) (v₁ n)) (v₂ n)) := by rw [LA.add_assoc]
      _ = LA.add (lsum LA n v₁) (LA.add (LA.add (v₁ n) (lsum LA n v₂)) (v₂ n)) := by rw [LA.add_comm (lsum LA n v₂)]
      _ = LA.add (lsum LA n v₁) (LA.add (v₁ n) (LA.add (lsum LA n v₂) (v₂ n))) := by rw [LA.add_assoc]
      _ = LA.add (LA.add (lsum LA n v₁) (v₁ n)) (LA.add (lsum LA n v₂) (v₂ n)) := (LA.add_assoc _ _ _).symm

theorem lsum_smul (n : Nat) (c : k) (v : Nat → L) :
    LA.smul c (lsum LA n v) = lsum LA n (fun i => LA.smul c (v i)) := by
  induction n with
  | zero => exact smul_zero_L LA c
  | succ n ih => dsimp [lsum]; rw [LA.smul_add, ih]

theorem lsum_mem {I : L → Prop} (hI : LieIdeal LA I) (n : Nat) (v : Nat → L)
    (hv : ∀ i < n, I (v i)) : I (lsum LA n v) := by
  induction n with
  | zero => exact hI.zero_mem
  | succ n ih =>
    dsimp [lsum]
    exact hI.add_mem _ _ (ih (fun i hi => hv i (Nat.lt_succ_of_lt hi))) (hv n (Nat.lt_succ_self n))

-- Core finite-dimensional linear algebra lemma (Gaussian elimination by induction on d):
-- For any d vectors r_0, ..., r_{d-1} spanning L/I and any m > d vectors v_0, ..., v_{m-1} in L,
-- there exists a nontrivial k-linear combination of v_0, ..., v_{m-1} lying in I.
theorem linear_dependence_mod_ideal {I : L → Prop} (hI : LieIdeal LA I) :
    ∀ d : Nat, ∀ m : Nat, d < m →
      ∀ (r : Nat → L) (v : Nat → L),
      (∀ j < m, ∃ (a : Nat → k) (u : L), I u ∧ v j = LA.add (lsum LA d (fun i => LA.smul (a i) (r i))) u) →
      ∃ c : Nat → k, (∃ j < m, c j ≠ fzero) ∧ I (lsum LA m (fun j => LA.smul (c j) (v j))) := by
  intro d
  induction d with
  | zero =>
    intro m hm r v hspan
    -- m ≥ 1, so v 0 ∈ I directly!
    rcases hspan 0 (by omega) with ⟨a, u, hu, hv0⟩
    dsimp [lsum] at hv0
    rw [LA.zero_add] at hv0
    refine ⟨fun j => if j = 0 then fone else fzero, ⟨0, by omega, by simp [fone_ne_zero]⟩, ?_⟩
    apply lsum_mem LA hI
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; simp only [ite_true]; rw [LA.one_smul, hv0]; exact hu
    · simp only [hj0, ite_false]; rw [zero_smul_L]; exact hI.zero_mem
  | succ d ih =>
    intro m hm r v hspan
    -- Extract the coefficient matrix A j i and remainders u j for each j < m
    let A : Nat → Nat → k := fun j i =>
      if h : j < m then (Classical.choose (hspan j h)) i else fzero
    let U : Nat → L := fun j =>
      if h : j < m then Classical.choose (Classical.choose_spec (hspan j h)) else LA.zero
    have hU : ∀ j < m, I (U j) := by
      intro j hj; dsimp [U]; simp only [hj, dite_true]
      exact (Classical.choose_spec (Classical.choose_spec (hspan j hj))).1
    have hv_eq : ∀ j < m, v j = LA.add (LA.add (lsum LA d (fun i => LA.smul (A j i) (r i)))
                                               (LA.smul (A j d) (r d))) (U j) := by
      intro j hj
      dsimp [A, U]
      have hspec := (Classical.choose_spec (Classical.choose_spec (hspan j hj))).2
      simp only [hj, dite_true]
      exact hspec
    -- Case split: is A j d = 0 for all j < m?
    by_cases hall : ∀ j < m, A j d = fzero
    · -- Already spanned by r_0, ..., r_{d-1}!
      apply ih m (by omega) r v
      intro j hj
      refine ⟨A j, U j, hU j hj, ?_⟩
      rw [hv_eq j hj, hall j hj, zero_smul_L, LA.add_comm _ LA.zero, LA.zero_add]
    · -- Pick a pivot p < m with A p d ≠ 0
      have hex : ∃ p < m, A p d ≠ fzero := by
        apply Classical.byContradiction
        intro hno; apply hall; intro j hj
        apply Classical.byContradiction; intro hne; exact hno ⟨j, hj, hne⟩
      rcases hex with ⟨p, hpm, hap⟩
      -- Form m - 1 eliminated vectors w_0, ..., w_{m-2} by skipping p and eliminating coordinate d:
      -- idx t = if t < p then t else t + 1
      let idx : Nat → Nat := fun t => if t < p then t else t + 1
      have hidx_lt : ∀ t < m - 1, idx t < m := by intro t ht; dsimp [idx]; split <;> omega
      have hidx_ne : ∀ t < m - 1, idx t ≠ p := by intro t ht; dsimp [idx]; split <;> omega
      let lam : Nat → k := fun t => -f (A (idx t) d *f finv (A p d))
      let w : Nat → L := fun t => LA.add (v (idx t)) (LA.smul (lam t) (v p))
      -- Each w t lies in span(r_0, ..., r_{d-1}) + I
      have hw_span : ∀ t < m - 1,
          ∃ (a : Nat → k) (u : L), I u ∧ w t = LA.add (lsum LA d (fun i => LA.smul (a i) (r i))) u := by
        intro t ht
        refine ⟨fun i => A (idx t) i +f (lam t *f A p i),
                LA.add (U (idx t)) (LA.smul (lam t) (U p)),
                hI.add_mem _ _ (hU (idx t) (hidx_lt t ht)) (hI.smul_mem _ _ (hU p hpm)), ?_⟩
        dsimp [w]
        rw [hv_eq (idx t) (hidx_lt t ht), hv_eq p hpm]
        rw [LA.smul_add, LA.smul_add, lsum_smul]
        -- Coordinate d cancels: A (idx t) d + lam t * A p d = 0
        have hcancel : LA.add (LA.smul (A (idx t) d) (r d)) (LA.smul (lam t) (LA.smul (A p d) (r d))) = LA.zero := by
          rw [← LA.mul_smul, ← LA.add_smul]
          have hcoef : A (idx t) d +f (lam t *f A p d) = fzero := by
            dsimp [lam]
            rw [fneg_mul, F.mul_assoc, finv_mul_cancel _ hap, fmul_one, fadd_right_neg]
          rw [hcoef, zero_smul_L]
        -- Combine the lsum d parts
        have hlsum : LA.add (lsum LA d (fun i => LA.smul (A (idx t) i) (r i)))
                            (lsum LA d (fun i => LA.smul (lam t) (LA.smul (A p i) (r i)))) =
                     lsum LA d (fun i => LA.smul (A (idx t) i +f (lam t *f A p i)) (r i)) := by
          rw [← lsum_add]
          apply lsum_congr
          intro i _
          rw [← LA.mul_smul, ← LA.add_smul]
        -- Rearrange the 6-term sum
        generalize lsum LA d (fun i => LA.smul (A (idx t) i) (r i)) = S1 at hlsum ⊢
        generalize lsum LA d (fun i => LA.smul (lam t) (LA.smul (A p i) (r i))) = S2 at hlsum ⊢
        generalize LA.smul (A (idx t) d) (r d) = D1 at hcancel ⊢
        generalize LA.smul (lam t) (LA.smul (A p d) (r d)) = D2 at hcancel ⊢
        generalize U (idx t) = U1
        generalize LA.smul (lam t) (U p) = U2
        rw [← hlsum]
        calc LA.add (LA.add (LA.add S1 D1) U1) (LA.add (LA.add S2 D2) U2)
            = LA.add (LA.add (LA.add S1 D1) (LA.add S2 D2)) (LA.add U1 U2) := by
              rw [LA.add_assoc (LA.add S1 D1) U1, ← LA.add_assoc U1 (LA.add S2 D2),
                  LA.add_comm U1 (LA.add S2 D2), LA.add_assoc (LA.add S2 D2) U1, ← LA.add_assoc]
          _ = LA.add (LA.add (LA.add S1 S2) (LA.add D1 D2)) (LA.add U1 U2) := by
              congr 1
              rw [LA.add_assoc S1 D1, ← LA.add_assoc D1 S2, LA.add_comm D1 S2,
                  LA.add_assoc S2 D1, ← LA.add_assoc S1 S2]
          _ = LA.add (LA.add S1 S2) (LA.add U1 U2) := by
              rw [hcancel, LA.add_comm _ LA.zero, LA.zero_add]
      -- Apply IH to d < m - 1 and w
      rcases ih (m - 1) (by omega) r w hw_span with ⟨cw, ⟨t0, ht0, hcw0⟩, hIw⟩
      -- Map coefficients cw back to v_0, ..., v_{m-1}:
      -- c j = if j < p then cw j else if j = p then fsum (m - 1) (fun t => cw t * lam t) else cw (j - 1)
      let cp : k := fsum (m - 1) (fun t => cw t *f lam t)
      let c : Nat → k := fun j =>
        if j < p then cw j else if j = p then cp else cw (j - 1)
      refine ⟨c, ?_, ?_⟩
      · refine ⟨idx t0, hidx_lt t0 ht0, ?_⟩
        dsimp [c, idx]
        by_cases htp : t0 < p
        · simp only [htp, ite_true]; exact hcw0
        · have hnotlt : ¬ (t0 + 1 < p) := by omega
          have hnotEq : ¬ (t0 + 1 = p) := by omega
          simp only [htp, ite_false, hnotlt, hnotEq]
          have : t0 + 1 - 1 = t0 := Nat.add_sub_cancel t0 1
          rw [this]; exact hcw0
      · -- Show lsum m (fun j => c j • v j) = lsum (m - 1) (fun t => cw t • w t)
        have hsum_eq : lsum LA m (fun j => LA.smul (c j) (v j)) =
                       lsum LA (m - 1) (fun t => LA.smul (cw t) (w t)) := by
          -- First expand RHS = lsum (m-1) (cw t • v (idx t)) + cp • v p
          have hR : lsum LA (m - 1) (fun t => LA.smul (cw t) (w t)) =
              LA.add (lsum LA (m - 1) (fun t => LA.smul (cw t) (v (idx t)))) (LA.smul cp (v p)) := by
            have h1 : lsum LA (m - 1) (fun t => LA.smul (cw t) (w t)) =
                LA.add (lsum LA (m - 1) (fun t => LA.smul (cw t) (v (idx t))))
                       (lsum LA (m - 1) (fun t => LA.smul (cw t *f lam t) (v p))) := by
              rw [← lsum_add]
              apply lsum_congr
              intro t _
              dsimp [w]; rw [LA.smul_add, LA.mul_smul]
            rw [h1]; congr 1
            -- lsum n (fun t => g t • x) = (fsum n g) • x
            have hsc : ∀ n (g : Nat → k) (x : L),
                lsum LA n (fun t => LA.smul (g t) x) = LA.smul (fsum n g) x := by
              intro n g x
              induction n with
              | zero => exact (zero_smul_L LA x).symm
              | succ n ih' => dsimp [lsum, fsum]; rw [ih', ← LA.add_smul]
            exact hsc (m - 1) (fun t => cw t *f lam t) (v p)
          rw [hR]
          -- Now prove: for any n ≥ p + 1, lsum n (c j • v j) = lsum (n - 1) (cw t • v (idx t)) + cp • v p
          suffices ∀ n, p < n →
              lsum LA n (fun j => LA.smul (c j) (v j)) =
              LA.add (lsum LA (n - 1) (fun t => LA.smul (cw t) (v (idx t)))) (LA.smul cp (v p)) from
            this m hpm
          intro n hn
          induction n with
          | zero => omega
          | succ n ihn =>
            by_cases hnp : n = p
            · subst hnp
              have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
              rw [hsub]
              dsimp [lsum]
              congr 1
              · apply lsum_congr
                intro j hj
                dsimp [c, idx]
                simp only [hj, ite_true]
              · dsimp [c]
                have hnot : ¬ (n < n) := Nat.lt_irrefl n
                simp only [hnot, ite_false, ite_true]
            · have hlt : p < n := by omega
              have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
              rw [hsub]
              change LA.add (lsum LA n (fun j => LA.smul (c j) (v j))) (LA.smul (c n) (v n)) =
                     LA.add (LA.add (lsum LA (n - 1) (fun t => LA.smul (cw t) (v (idx t))))
                                    (LA.smul (cw (n - 1)) (v (idx (n - 1))))) (LA.smul cp (v p))
              rw [ihn hlt]
              have hlast : LA.smul (c n) (v n) = LA.smul (cw (n - 1)) (v (idx (n - 1))) := by
                dsimp [c, idx]
                have h1 : ¬ (n < p) := by omega
                have h2 : ¬ (n = p) := hnp
                have h3 : ¬ (n - 1 < p) := by omega
                have h4 : n - 1 + 1 = n := by omega
                simp only [h1, h2, h3, ite_false, h4]
              rw [hlast, LA.add_assoc, LA.add_comm (LA.smul cp (v p)), ← LA.add_assoc]
        rw [hsum_eq]
        exact hIw

end LieDefs

/-! ### Section 6: The Wronskian Counterexample L = k(t) × k(t) -/

abbrev WronskianLie (k : Type) [FieldCharZero k] : Type := RatFunc k × RatFunc k

def wronskianBracket (x y : WronskianLie k) : WronskianLie k :=
  (RatFunc.zero, RatFunc.sub (RatFunc.mul x.1 (RatFunc.deriv y.1))
                             (RatFunc.mul (RatFunc.deriv x.1) y.1))

def wronskianLieAlgebra (k : Type) [FieldCharZero k] : LieAlgebra k (WronskianLie k) where
  zero := (RatFunc.zero, RatFunc.zero)
  add x y := (RatFunc.add x.1 y.1, RatFunc.add x.2 y.2)
  neg x := (RatFunc.neg x.1, RatFunc.neg x.2)
  smul c x := (RatFunc.smul c x.1, RatFunc.smul c x.2)
  bracket := wronskianBracket
  add_assoc x y z := by
    apply Prod.ext <;> exact RatFunc.add_assoc _ _ _
  add_comm x y := by
    apply Prod.ext <;> exact RatFunc.add_comm _ _
  zero_add x := by
    apply Prod.ext <;> exact RatFunc.zero_add _
  add_left_neg x := by
    apply Prod.ext <;> exact RatFunc.add_left_neg _
  smul_add c x y := by
    apply Prod.ext <;> exact RatFunc.left_distrib (RatFunc.const c) _ _
  add_smul a b x := by
    apply Prod.ext <;> dsimp [RatFunc.smul] <;> rw [RatFunc.const_add, RatFunc.right_distrib]
  mul_smul a b x := by
    apply Prod.ext <;> dsimp [RatFunc.smul] <;> rw [RatFunc.const_mul, RatFunc.mul_assoc]
  one_smul x := by
    apply Prod.ext <;> exact RatFunc.one_mul _
  bracket_add_left x y z := by
    apply Prod.ext
    · exact (RatFunc.zero_add RatFunc.zero).symm
    · dsimp [wronskianBracket]
      rw [RatFunc.deriv_add, RatFunc.right_distrib, RatFunc.right_distrib]
      dsimp [RatFunc.sub]
      rw [RatFunc.neg_add, RatFunc.add_assoc, ← RatFunc.add_assoc (RatFunc.mul y.1 (RatFunc.deriv z.1)),
          RatFunc.add_comm (RatFunc.mul y.1 (RatFunc.deriv z.1)),
          RatFunc.add_assoc (RatFunc.neg _), ← RatFunc.add_assoc]
  bracket_add_right x y z := by
    apply Prod.ext
    · exact (RatFunc.zero_add RatFunc.zero).symm
    · dsimp [wronskianBracket]
      rw [RatFunc.deriv_add, RatFunc.left_distrib, RatFunc.left_distrib]
      dsimp [RatFunc.sub]
      rw [RatFunc.neg_add, RatFunc.add_assoc, ← RatFunc.add_assoc (RatFunc.mul x.1 (RatFunc.deriv z.1)),
          RatFunc.add_comm (RatFunc.mul x.1 (RatFunc.deriv z.1)),
          RatFunc.add_assoc (RatFunc.neg _), ← RatFunc.add_assoc]
  bracket_smul_left c x y := by
    apply Prod.ext
    · dsimp [wronskianBracket, RatFunc.smul]; exact (RatFunc.mul_zero _).symm
    · dsimp [wronskianBracket]
      rw [RatFunc.deriv_smul]
      dsimp [RatFunc.smul]
      rw [RatFunc.mul_sub, RatFunc.mul_assoc, RatFunc.mul_assoc]
  bracket_smul_right c x y := by
    apply Prod.ext
    · dsimp [wronskianBracket, RatFunc.smul]; exact (RatFunc.mul_zero _).symm
    · dsimp [wronskianBracket]
      rw [RatFunc.deriv_smul]
      dsimp [RatFunc.smul]
      rw [RatFunc.mul_sub, ← RatFunc.mul_assoc x.1, RatFunc.mul_comm x.1 (RatFunc.const c),
          RatFunc.mul_assoc, ← RatFunc.mul_assoc (RatFunc.deriv x.1),
          RatFunc.mul_comm (RatFunc.deriv x.1) (RatFunc.const c), RatFunc.mul_assoc]
  bracket_self x := by
    apply Prod.ext
    · rfl
    · dsimp [wronskianBracket]
      rw [RatFunc.mul_comm (RatFunc.deriv x.1) x.1, RatFunc.sub_self]
  jacobi x y z := by
    have h0 : ∀ a b c : WronskianLie k, wronskianBracket (wronskianBracket a b) c = (RatFunc.zero, RatFunc.zero) := by
      intro a b c
      apply Prod.ext
      · rfl
      · dsimp [wronskianBracket]
        rw [RatFunc.deriv_zero, RatFunc.zero_mul, RatFunc.zero_mul, RatFunc.sub_self]
    rw [h0, h0, h0]
    apply Prod.ext <;> rw [RatFunc.zero_add, RatFunc.zero_add]

theorem wronskian_nilpotent_class2 :
    IsNilpotentClass2 (wronskianLieAlgebra k) := by
  intro x y z
  apply Prod.ext
  · rfl
  · dsimp [wronskianLieAlgebra, wronskianBracket]
    rw [RatFunc.deriv_zero, RatFunc.zero_mul, RatFunc.zero_mul, RatFunc.sub_self]

theorem wronskian_nonAbelian :
    IsNonAbelian (wronskianLieAlgebra k) := by
  refine ⟨(RatFunc.one, RatFunc.zero), (RatFunc.X, RatFunc.zero), ?_⟩
  intro h
  have h2 := congrArg Prod.snd h
  dsimp [wronskianLieAlgebra, wronskianBracket] at h2
  rw [RatFunc.deriv_X, RatFunc.deriv_one, RatFunc.one_mul, RatFunc.zero_mul] at h2
  have hsub : RatFunc.sub (RatFunc.one : RatFunc k) RatFunc.zero = RatFunc.one := by
    dsimp [RatFunc.sub]
    have hnz : RatFunc.neg (RatFunc.zero : RatFunc k) = RatFunc.zero := by
      have := RatFunc.add_left_neg (RatFunc.zero : RatFunc k)
      rw [RatFunc.add_zero] at this; exact this
    rw [hnz, RatFunc.add_zero]
  rw [hsub] at h2
  exact RatFunc.one_ne_zero h2

theorem wronskian_inCenter_iff (x : WronskianLie k) :
    InCenter (wronskianLieAlgebra k) x ↔ x.1 = RatFunc.zero := by
  constructor
  · intro hx
    have h1 := congrArg Prod.snd (hx (RatFunc.one, RatFunc.zero))
    dsimp [wronskianLieAlgebra, wronskianBracket] at h1
    rw [RatFunc.deriv_one, RatFunc.mul_zero, RatFunc.mul_one] at h1
    -- 0 - D(x.1) = 0 => D(x.1) = 0
    have hdx : RatFunc.deriv x.1 = RatFunc.zero := ((RatFunc.sub_eq_zero_iff _ _).mp h1).symm
    have h2 := congrArg Prod.snd (hx (RatFunc.X, RatFunc.zero))
    dsimp [wronskianLieAlgebra, wronskianBracket] at h2
    rw [RatFunc.deriv_X, hdx, RatFunc.mul_one, RatFunc.zero_mul] at h2
    have hsub : RatFunc.sub x.1 RatFunc.zero = x.1 := by
      dsimp [RatFunc.sub]
      have hnz : RatFunc.neg (RatFunc.zero : RatFunc k) = RatFunc.zero := by
        have := RatFunc.add_left_neg (RatFunc.zero : RatFunc k)
        rw [RatFunc.add_zero] at this; exact this
      rw [hnz, RatFunc.add_zero]
    rw [hsub] at h2
    exact h2
  · intro hx1 y
    apply Prod.ext
    · rfl
    · dsimp [wronskianLieAlgebra, wronskianBracket]
      rw [hx1, RatFunc.deriv_zero, RatFunc.zero_mul, RatFunc.zero_mul, RatFunc.sub_self]

-- Every non-central element has 1-dimensional annihilator modulo the center!
theorem wronskian_ann_finDim_mod_center :
    AllNonCentralAnnFinDimModCenter (wronskianLieAlgebra k) := by
  intro x hnc
  have hx1 : x.1 ≠ RatFunc.zero := fun h => hnc ((wronskian_inCenter_iff x).mpr h)
  refine ⟨1, fun _ => x, fun y hy => ?_⟩
  have hw : RatFunc.sub (RatFunc.mul x.1 (RatFunc.deriv y.1))
                        (RatFunc.mul (RatFunc.deriv x.1) y.1) = RatFunc.zero :=
    congrArg Prod.snd hy
  rcases RatFunc.wronskian_eq_zero_imp_smul x.1 y.1 hx1 hw with ⟨c, hcy⟩
  refine ⟨fun _ => c, (RatFunc.zero, RatFunc.sub y.2 (RatFunc.smul c x.2)),
          (wronskian_inCenter_iff _).mpr rfl, ?_⟩
  dsimp [lsum, wronskianLieAlgebra]
  apply Prod.ext
  · rw [RatFunc.zero_add, RatFunc.add_zero, hcy]
  · dsimp [RatFunc.sub]
    rw [RatFunc.zero_add (RatFunc.smul c x.2), RatFunc.add_comm y.2, ← RatFunc.add_assoc,
        RatFunc.add_right_neg, RatFunc.zero_add]

/-! ### Section 6.1: Every Finite-Codimension Ideal Contains (0, 1) -/

-- Helper: lsum in WronskianLie has first coordinate = sum of first coordinates
private def rfSum : Nat → (Nat → RatFunc k) → RatFunc k
  | 0, _ => RatFunc.zero
  | n + 1, v => RatFunc.add (rfSum n v) (v n)

private theorem lsum_wronskian_eq (n : Nat) (v : Nat → RatFunc k) :
    lsum (wronskianLieAlgebra k) n (fun i => (v i, RatFunc.zero)) =
    (rfSum n v, RatFunc.zero) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [lsum, rfSum]
    rw [ih]
    dsimp [wronskianLieAlgebra]
    rw [RatFunc.zero_add]

-- Helper: polynomial sum ∑_{j=0}^{m-1} c_j * g^{m - 1 - j}
private def polyPowSum (g : Poly k) (c : Nat → k) : Nat → Poly k
  | 0 => Poly.zero
  | m + 1 => Poly.add (Poly.mul (polyPowSum g c m) g) (Poly.const (c m))

-- Key rational-function identity:
-- ∑_{j=0}^{m-1} c_j / g^{j+1} = (polyPowSum g c m) / g^m
private theorem rfSum_inv_pow (g : Poly k) (hg : g ≠ Poly.zero) (c : Nat → k) (m : Nat) :
    rfSum m (fun j => RatFunc.smul (c j) (RatFunc.mk Poly.one (Poly.pow g (j + 1)) (Poly.pow_ne_zero hg (j + 1)))) =
    RatFunc.mk (polyPowSum g c m) (Poly.pow g m) (Poly.pow_ne_zero hg m) := by
  induction m with
  | zero =>
    apply Quotient.sound
    change Poly.mul Poly.zero Poly.one = Poly.mul Poly.zero Poly.one
    rfl
  | succ m ih =>
    dsimp [rfSum, polyPowSum]
    rw [ih]
    apply Quotient.sound
    change Poly.mul (Poly.add (Poly.mul (polyPowSum g c m) (Poly.mul Poly.one (Poly.pow g (m + 1))))
                              (Poly.mul (Poly.mul (Poly.const (c m)) Poly.one) (Poly.pow g m)))
                    (Poly.pow g (m + 1)) =
           Poly.mul (Poly.add (Poly.mul (polyPowSum g c m) g) (Poly.const (c m)))
                    (Poly.mul (Poly.pow g m) (Poly.mul Poly.one (Poly.pow g (m + 1))))
    rw [Poly.one_mul, Poly.mul_one]
    change Poly.mul (Poly.add (Poly.mul (polyPowSum g c m) (Poly.mul (Poly.pow g m) g))
                              (Poly.mul (Poly.const (c m)) (Poly.pow g m)))
                    (Poly.pow g (m + 1)) =
           Poly.mul (Poly.add (Poly.mul (polyPowSum g c m) g) (Poly.const (c m)))
                    (Poly.mul (Poly.pow g m) (Poly.pow g (m + 1)))
    rw [← Poly.mul_assoc (Poly.add _ _)]
    congr 1
    rw [Poly.right_distrib, Poly.mul_assoc (polyPowSum g c m), Poly.mul_comm (Poly.pow g m) g,
        ← Poly.mul_assoc (polyPowSum g c m)]

-- Helper: largest index < bound where c i ≠ 0
open Classical in
private noncomputable def lastNz (c : Nat → k) : Nat → Nat
  | 0 => 0
  | n + 1 => if c n ≠ fzero then n else lastNz c n

private theorem lastNz_spec (c : Nat → k) (n : Nat) (h : ∃ j < n, c j ≠ fzero) :
    lastNz c n < n ∧ c (lastNz c n) ≠ fzero ∧ ∀ j, lastNz c n < j → j < n → c j = fzero := by
  induction n with
  | zero => rcases h with ⟨j, hj, _⟩; omega
  | succ n ih =>
    dsimp [lastNz]
    split
    · rename_i hcn
      refine ⟨Nat.lt_succ_self n, hcn, fun j h1 h2 => by omega⟩
    · rename_i hcn
      have h' : ∃ j < n, c j ≠ fzero := by
        rcases h with ⟨j, hj, hcj⟩
        by_cases hjn : j = n
        · subst hjn; exact absurd hcj hcn
        · exact ⟨j, by omega, hcj⟩
      rcases ih h' with ⟨h1, h2, h3⟩
      refine ⟨Nat.lt_succ_of_lt h1, h2, fun j hgt hlt => ?_⟩
      by_cases hjn : j = n
      · subst hjn; exact Classical.byContradiction (fun hne => hcn hne)
      · exact h3 j hgt (by omega)

private theorem rfSum_truncate (n m : Nat) (hm : m ≤ n) (v : Nat → RatFunc k)
    (h0 : ∀ j, m ≤ j → j < n → v j = RatFunc.zero) :
    rfSum n v = rfSum m v := by
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ n ih =>
    by_cases hmn : m = n + 1
    · subst hmn; rfl
    · dsimp [rfSum]
      rw [h0 n (by omega) (Nat.lt_succ_self n), RatFunc.add_zero]
      exact ih (by omega) (fun j h1 h2 => h0 j h1 (Nat.lt_succ_of_lt h2))

-- Main structural theorem: EVERY finite-codimension ideal of WronskianLie k contains (0, 1)!
theorem wronskian_one_in_every_finCodim_ideal {I : WronskianLie k → Prop}
    (hI : LieIdeal (wronskianLieAlgebra k) I)
    (hfc : FiniteCodimension (wronskianLieAlgebra k) I) :
    I (RatFunc.zero, RatFunc.one) := by
  -- Define the polynomial ideal J0 = { h ∈ k[t] | ∀ q ∈ k[t], (0, ofPoly (h * q)) ∈ I }
  let J0 : Poly k → Prop := fun h => ∀ q : Poly k, I (RatFunc.zero, RatFunc.ofPoly (Poly.mul h q))
  have hJ0_add : ∀ h₁ h₂, J0 h₁ → J0 h₂ → J0 (Poly.add h₁ h₂) := by
    intro h₁ h₂ h1 h2 q
    rw [Poly.right_distrib, RatFunc.ofPoly_add]
    have hsum := hI.add_mem _ _ (h1 q) (h2 q)
    dsimp [wronskianLieAlgebra] at hsum
    rw [RatFunc.zero_add] at hsum
    exact hsum
  have hJ0_sub : ∀ h₁ h₂, J0 h₁ → J0 h₂ → J0 (Poly.sub h₁ h₂) := by
    intro h₁ h₂ h1 h2 q
    rw [Poly.sub_mul, RatFunc.ofPoly_sub]
    have hsum := hI.add_mem _ _ (h1 q) (hI.neg_mem _ (h2 q))
    dsimp [wronskianLieAlgebra] at hsum
    have hnz : RatFunc.neg (RatFunc.zero : RatFunc k) = RatFunc.zero := by
      have := RatFunc.add_left_neg (RatFunc.zero : RatFunc k)
      rw [RatFunc.add_zero] at this; exact this
    rw [hnz, RatFunc.zero_add] at hsum
    exact hsum
  have hJ0_mul : ∀ h r, J0 h → J0 (Poly.mul h r) := by
    intro h r hh q
    rw [Poly.mul_assoc]; exact hh (Poly.mul r q)
  -- Core step: for ANY nonzero polynomial g ∈ k[t], there exist m ≥ 1, R ∈ k[t], c_m ∈ k \ {0}
  -- such that P = R * g + const c_m satisfies P^2 ∈ J0!
  have hstep : ∀ g : Poly k, g ≠ Poly.zero →
      ∃ (R : Poly k) (cm : k), cm ≠ fzero ∧
        J0 (Poly.mul (Poly.add (Poly.mul R g) (Poly.const cm))
                     (Poly.add (Poly.mul R g) (Poly.const cm))) := by
    intro g hg
    rcases hfc with ⟨d, reps, hreps⟩
    -- Apply linear_dependence_mod_ideal to the d+1 elements (1/g^{j+1}, 0)
    let v : Nat → WronskianLie k :=
      fun j => (RatFunc.mk Poly.one (Poly.pow g (j + 1)) (Poly.pow_ne_zero hg (j + 1)), RatFunc.zero)
    rcases linear_dependence_mod_ideal (wronskianLieAlgebra k) hI d (d + 1) (Nat.lt_succ_self d) reps v
      (fun j _ => hreps (v j)) with ⟨c, hex, hImem⟩
    rcases lastNz_spec c (d + 1) hex with ⟨hm_lt, hcm_ne, hzero_above⟩
    let m := lastNz c (d + 1)
    -- Rewrite lsum (d+1) (c j • v j) = (f, 0) where f = (polyPowSum g c (m+1)) / g^{m+1}
    have hf_eq : lsum (wronskianLieAlgebra k) (d + 1) (fun j => (wronskianLieAlgebra k).smul (c j) (v j)) =
        (RatFunc.mk (polyPowSum g c (m + 1)) (Poly.pow g (m + 1)) (Poly.pow_ne_zero hg (m + 1)), RatFunc.zero) := by
      have h1 : lsum (wronskianLieAlgebra k) (d + 1) (fun j => (wronskianLieAlgebra k).smul (c j) (v j)) =
          lsum (wronskianLieAlgebra k) (d + 1)
            (fun j => (RatFunc.smul (c j) (RatFunc.mk Poly.one (Poly.pow g (j + 1)) (Poly.pow_ne_zero hg (j + 1))), RatFunc.zero)) := by
        apply lsum_congr
        intro j _
        dsimp [wronskianLieAlgebra, v]
        apply Prod.ext
        · rfl
        · dsimp [RatFunc.smul]; exact RatFunc.mul_zero _
      rw [h1, lsum_wronskian_eq]
      congr 1
      rw [rfSum_truncate (d + 1) (m + 1) (by omega)]
      · exact rfSum_inv_pow g hg c (m + 1)
      · intro j hj1 hj2
        have hcj : c j = fzero := hzero_above j (by omega) hj2
        rw [hcj]
        dsimp [RatFunc.smul, RatFunc.const]
        have hcz : Poly.const (fzero : k) = Poly.zero := (Poly.const_eq_zero_iff fzero).mpr rfl
        rw [hcz]; exact RatFunc.zero_mul _
    rw [hf_eq] at hImem
    -- Let P = polyPowSum g c (m + 1) = (polyPowSum g c m) * g + const (c m)
    refine ⟨polyPowSum g c m, c m, hcm_ne, ?_⟩
    intro q
    let P := Poly.add (Poly.mul (polyPowSum g c m) g) (Poly.const (c m))
    let f : RatFunc k := RatFunc.mk P (Poly.pow g (m + 1)) (Poly.pow_ne_zero hg (m + 1))
    let target : Poly k := Poly.mul (Poly.mul (Poly.pow g (m + 1)) (Poly.pow g (m + 1))) q
    let Q : RatFunc k := RatFunc.ofPoly (Poly.antideriv target)
    -- Since (f, 0) ∈ I and I is an ideal, [(f, 0), (f * Q, 0)] ∈ I!
    have hbr : I ((wronskianLieAlgebra k).bracket (f, RatFunc.zero) (RatFunc.mul f Q, RatFunc.zero)) :=
      hI.bracket_mem_right _ _ hImem
    -- Compute [(f, 0), (f * Q, 0)] = (0, f^2 * D(Q)) = (0, f^2 * ofPoly target) = (0, ofPoly (P^2 * q))
    have hcalc : (wronskianLieAlgebra k).bracket (f, RatFunc.zero) (RatFunc.mul f Q, RatFunc.zero) =
        (RatFunc.zero, RatFunc.ofPoly (Poly.mul (Poly.mul P P) q)) := by
      apply Prod.ext
      · rfl
      · dsimp [wronskianLieAlgebra, wronskianBracket]
        rw [RatFunc.wronskian_mul_self]
        dsimp [Q]
        rw [RatFunc.deriv_ofPoly, Poly.deriv_antideriv]
        exact RatFunc.mk_sq_mul_den_sq P g q hg (m + 1)
    rw [hcalc] at hbr
    exact hbr
  -- Step 1: Apply hstep to g0 = X ≠ 0 to get a nonzero element g ∈ J0!
  rcases hstep Poly.X Poly.X_ne_zero with ⟨R0, c0, hc0, hP0_mem⟩
  let P0 := Poly.add (Poly.mul R0 Poly.X) (Poly.const c0)
  have hP0_ne : P0 ≠ Poly.zero := by
    intro h0
    have hcoef := congrArg (fun p => p.coeff 0) h0
    dsimp [P0, Poly.add, Poly.mul, Poly.X, Poly.const, Poly.zero] at hcoef
    change (fzero +f (R0.coeff 0 *f fzero)) +f c0 = fzero at hcoef
    rw [fmul_zero, F.zero_add, F.zero_add] at hcoef
    exact hc0 hcoef
  let g := Poly.mul P0 P0
  have hg_ne : g ≠ Poly.zero := Poly.mul_ne_zero hP0_ne hP0_ne
  have hg_mem : J0 g := hP0_mem
  -- Step 2: Apply hstep to g ∈ J0 \ {0} to get P = R * g + const cm with P^2 ∈ J0 and cm ≠ 0!
  rcases hstep g hg_ne with ⟨R, cm, hcm, hP_mem⟩
  -- Expand P^2 = (R*g + const cm)^2 = g * (R^2*g + 2*cm*R) + const (cm^2)
  let twoCmR := Poly.mul (Poly.add (Poly.const cm) (Poly.const cm)) R
  let rem := Poly.mul g (Poly.add (Poly.mul (Poly.mul R R) g) twoCmR)
  have hexpand : Poly.sub (Poly.mul (Poly.add (Poly.mul R g) (Poly.const cm))
                                    (Poly.add (Poly.mul R g) (Poly.const cm))) rem =
                 Poly.const (cm *f cm) := by
    have hsq : Poly.mul (Poly.add (Poly.mul R g) (Poly.const cm))
                        (Poly.add (Poly.mul R g) (Poly.const cm)) =
               Poly.add rem (Poly.const (cm *f cm)) := by
      rw [Poly.left_distrib, Poly.right_distrib, Poly.right_distrib, Poly.const_mul_const]
      dsimp [rem, twoCmR]
      rw [Poly.left_distrib, Poly.right_distrib]
      have a1 : Poly.mul (Poly.mul R g) (Poly.mul R g) = Poly.mul g (Poly.mul (Poly.mul R R) g) := by
        calc Poly.mul (Poly.mul R g) (Poly.mul R g)
            = Poly.mul R (Poly.mul g (Poly.mul R g)) := Poly.mul_assoc _ _ _
          _ = Poly.mul R (Poly.mul (Poly.mul R g) g) := by rw [Poly.mul_comm g (Poly.mul R g)]
          _ = Poly.mul (Poly.mul R R) (Poly.mul g g) := by
              rw [Poly.mul_assoc R g g, ← Poly.mul_assoc R R]
          _ = Poly.mul g (Poly.mul (Poly.mul R R) g) := by
              rw [Poly.mul_comm (Poly.mul R R) (Poly.mul g g), Poly.mul_assoc g g,
                  Poly.mul_comm g (Poly.mul R R)]
      have a2 : Poly.mul (Poly.const cm) (Poly.mul R g) = Poly.mul g (Poly.mul (Poly.const cm) R) := by
        rw [← Poly.mul_assoc, Poly.mul_comm _ g]
      have a3 : Poly.mul (Poly.mul R g) (Poly.const cm) = Poly.mul g (Poly.mul (Poly.const cm) R) := by
        rw [Poly.mul_comm (Poly.mul R g), a2]
      rw [a1, a2, a3, Poly.left_distrib]
      -- (X + Y) + (Y + Z) = (X + (Y + Y)) + Z
      rw [Poly.add_assoc, ← Poly.add_assoc (Poly.mul g (Poly.mul (Poly.const cm) R))
                                          (Poly.mul g (Poly.mul (Poly.const cm) R)),
          ← Poly.add_assoc]
    rw [hsq]
    dsimp [Poly.sub]
    rw [Poly.add_comm rem, Poly.add_assoc, Poly.add_right_neg, Poly.add_zero]
  have hcm2_mem : J0 (Poly.const (cm *f cm)) := by
    rw [← hexpand]
    exact hJ0_sub _ _ hP_mem (hJ0_mul g _ hg_mem)
  -- Since cm ≠ 0, cm^2 ≠ 0, so (cm^2)^{-1} * (cm^2) = 1 ∈ J0!
  have hcm2_ne : cm *f cm ≠ fzero := fmul_ne_zero hcm hcm
  have h1_mem := hcm2_mem (Poly.const (finv (cm *f cm)))
  rw [Poly.const_mul_const, F.mul_inv_cancel _ hcm2_ne] at h1_mem
  exact h1_mem

theorem wronskian_not_residuallyFinDim :
    ¬ ResiduallyFiniteDimensional (wronskianLieAlgebra k) := by
  intro hrfd
  have hne : ((RatFunc.zero, RatFunc.one) : WronskianLie k) ≠ (wronskianLieAlgebra k).zero := by
    intro h
    exact RatFunc.one_ne_zero (congrArg Prod.snd h)
  rcases hrfd (RatFunc.zero, RatFunc.one) hne with ⟨I, hI, hfc, hnot⟩
  exact hnot (wronskian_one_in_every_finCodim_ideal hI hfc)

/-! ### Section 7: Complete Disproof of Dniester Notebook Problem 2.34 -/

/-- Disproof of Problem 2.34 (A. N. Grishkov) over every field of characteristic 0:
    there exists a non-abelian class-2 nilpotent Lie algebra over k whose every
    non-central element has 1-dimensional (hence finite-dimensional) annihilator
    modulo the center, yet which is NOT residually finite-dimensional. -/
theorem dniester_2_34_disproved (k : Type) [FieldCharZero k] :
    ∃ (L : Type) (LA : LieAlgebra k L),
      IsNilpotentClass2 LA ∧
      IsNonAbelian LA ∧
      AllNonCentralAnnFinDimModCenter LA ∧
      ¬ ResiduallyFiniteDimensional LA :=
  ⟨WronskianLie k, wronskianLieAlgebra k,
   wronskian_nilpotent_class2,
   wronskian_nonAbelian,
   wronskian_ann_finDim_mod_center,
   wronskian_not_residuallyFinDim⟩

/-- Algebraically closed field of characteristic 0 (e.g. C or Q-bar). -/
class AlgClosedFieldCharZero (k : Type) extends FieldCharZero k where
  has_root : ∀ p : Poly k, Poly.deg p ≥ 1 →
    ∃ r : k, ∃ q : Poly k, p = Poly.mul q (Poly.sub Poly.X (Poly.const r))

/-- Explicit statement matching Problem 2.34 verbatim over any algebraically closed
    field of characteristic 0. -/
theorem dniester_2_34_disproved_algClosed (k : Type) [AlgClosedFieldCharZero k] :
    ∃ (L : Type) (LA : LieAlgebra k L),
      IsNilpotentClass2 LA ∧
      IsNonAbelian LA ∧
      AllNonCentralAnnFinDimModCenter LA ∧
      ¬ ResiduallyFiniteDimensional LA :=
  dniester_2_34_disproved k

end FieldProps
end Dniester234

#print axioms Dniester234.dniester_2_34_disproved
#print axioms Dniester234.dniester_2_34_disproved_algClosed

