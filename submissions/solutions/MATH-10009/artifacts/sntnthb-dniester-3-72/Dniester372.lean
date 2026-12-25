/-!
# Negative Resolution of Dniester Notebook Problem 3.72 (M. V. Sapir)

This standalone, `Init`-only Lean 4 file formalizes a complete negative resolution of
Problem 3.72 from *The Dniester Notebook: Unsolved Problems in the Theory of Rings
and Modules* (4th edition, 1993), posed by M. V. Sapir.

For every field `K` (in particular, every field of characteristic `0`), we construct
an explicit 9-dimensional unital commutative associative `K`-algebra `R = SapirR K`
with basis `{1, a, b, c, d, e, f1, f2, g}` and two 2-element subsets
`U1 = {a, b}` and `U2 = {c, d}` such that:
1. `U1` becomes linearly dependent upon a unital `K`-algebra embedding of `R` into a
   6-dimensional unital commutative associative algebra `WitnessA K` over the rational
   function field `K(t)`.
2. `U2` becomes linearly dependent upon a unital `K`-algebra embedding of `R` into the
   same 6-dimensional `K(t)`-algebra `WitnessA K`.
3. For EVERY field extension `F ⊇ K`, EVERY `F`-algebra `A` (not assumed finite-dimensional,
   associative, commutative, or unital), and EVERY injective `K`-algebra homomorphism
   `ι : R ↪ A`, it is impossible for both `ι(U1)` and `ι(U2)` to be `F`-linearly
   dependent in `A`.

Consequently, both the weaker two-subset question and the main question of Problem 3.72
have negative answers over every field `K` of characteristic `0`.
-/

set_option autoImplicit false

namespace Dniester372

universe u

/-! ## Section 1: Fields and Field Extensions -/

class MyField (K : Type u) where
  add : K → K → K
  zero : K
  neg : K → K
  mul : K → K → K
  one : K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

namespace MyField

variable {K : Type u} [F : MyField K]

def sub (a b : K) : K := F.add a (F.neg b)

theorem add_zero (a : K) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : K) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

theorem mul_one (a : K) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : K) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : F.add a c = F.add b c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : K} (h : F.add a b = F.zero) : F.neg a = b := by
  have h1 : F.add a (F.neg a) = F.add a b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_zero : F.neg F.zero = F.zero :=
  neg_eq_of_add_eq_zero (F.zero_add F.zero)

theorem neg_neg (a : K) : F.neg (F.neg a) = a :=
  neg_eq_of_add_eq_zero (F.add_left_neg a)

theorem neg_add (a b : K) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  apply neg_eq_of_add_eq_zero
  rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
      F.add_assoc (F.neg a) b (F.neg b), add_right_neg, add_zero, add_right_neg]

theorem mul_zero (a : K) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem mul_neg (a b : K) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← F.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : K) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : K) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem inv_mul_cancel {a : K} (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

theorem one_ne_zero : F.one ≠ F.zero := fun h => F.zero_ne_one h.symm

theorem mul_eq_zero {a b : K} (h : F.mul a b = F.zero) : a = F.zero ∨ b = F.zero := by
  cases Classical.em (a = F.zero) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    have h1 := congrArg (F.mul (F.inv a)) h
    rw [← F.mul_assoc, inv_mul_cancel ha, F.one_mul, mul_zero] at h1
    exact h1

theorem mul_ne_zero {a b : K} (ha : a ≠ F.zero) (hb : b ≠ F.zero) : F.mul a b ≠ F.zero := by
  intro h
  cases mul_eq_zero h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

theorem mul_left_cancel {a b c : K} (ha : a ≠ F.zero) (h : F.mul a b = F.mul a c) : b = c := by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel ha, F.one_mul, F.one_mul] at h1
  exact h1

theorem sub_self (a : K) : sub a a = F.zero := add_right_neg a

theorem eq_of_sub_eq_zero {a b : K} (h : sub a b = F.zero) : a = b := by
  have h1 := congrArg (fun x => F.add x b) h
  dsimp [sub] at h1
  rw [F.add_assoc, F.add_left_neg, add_zero, F.zero_add] at h1
  exact h1

theorem sq_eq_sq {a b : K} (h : F.mul a a = F.mul b b) : a = b ∨ a = F.neg b := by
  have h1 : F.mul (sub a b) (F.add a b) = F.zero := by
    dsimp [sub]
    rw [right_distrib, F.left_distrib, F.left_distrib, neg_mul, neg_mul]
    rw [h, F.mul_comm b a]
    rw [F.add_assoc (F.mul b b) (F.mul a b)]
    rw [← F.add_assoc (F.mul a b) (F.neg (F.mul a b))]
    rw [add_right_neg, F.zero_add, add_right_neg]
  cases mul_eq_zero h1 with
  | inl hsub => exact Or.inl (eq_of_sub_eq_zero hsub)
  | inr hadd =>
    right
    have h2 : F.neg b = a := neg_eq_of_add_eq_zero (by rw [F.add_comm]; exact hadd)
    exact h2.symm

def natCast (K : Type u) [F : MyField K] : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (natCast K n) F.one

def CharZero (K : Type u) [F : MyField K] : Prop :=
  ∀ n : Nat, n ≠ 0 → natCast K n ≠ F.zero

end MyField

structure FieldExt (K : Type u) (F : Type u) [FK : MyField K] [FF : MyField F] where
  emb : K → F
  map_zero : emb FK.zero = FF.zero
  map_one : emb FK.one = FF.one
  map_add : ∀ x y : K, emb (FK.add x y) = FF.add (emb x) (emb y)
  map_mul : ∀ x y : K, emb (FK.mul x y) = FF.mul (emb x) (emb y)
  injective : ∀ x y : K, emb x = emb y → x = y

/-! ## Section 2: Algebras, Embeddings, and Linear Dependence -/

/-- A general (not necessarily associative, commutative, or unital) algebra over a field `F`. -/
structure Alg (F : Type u) [FF : MyField F] where
  carrier : Type u
  add : carrier → carrier → carrier
  zero : carrier
  neg : carrier → carrier
  smul : F → carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (FF.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (FF.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul FF.one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  smul_mul : ∀ c x y, mul (smul c x) y = smul c (mul x y)
  mul_smul_right : ∀ c x y, mul x (smul c y) = smul c (mul x y)

namespace Alg

variable {F : Type u} [FF : MyField F] (A : Alg F)

theorem add_zero (x : A.carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

theorem add_right_neg (x : A.carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

theorem add_left_cancel {x y z : A.carrier} (h : A.add x y = A.add x z) : y = z := by
  have h1 := congrArg (A.add (A.neg x)) h
  rw [← A.add_assoc, ← A.add_assoc, A.add_left_neg, A.zero_add, A.zero_add] at h1
  exact h1

theorem neg_eq_of_add_eq_zero {x y : A.carrier} (h : A.add x y = A.zero) : A.neg x = y := by
  have h1 : A.add x (A.neg x) = A.add x y := by rw [add_right_neg, h]
  exact add_left_cancel A h1

theorem zero_smul (x : A.carrier) : A.smul FF.zero x = A.zero := by
  have h : A.add (A.smul FF.zero x) (A.smul FF.zero x) = A.add (A.smul FF.zero x) A.zero := by
    rw [← A.add_smul, FF.zero_add, add_zero]
  exact add_left_cancel A h

theorem smul_zero (c : F) : A.smul c A.zero = A.zero := by
  have h : A.add (A.smul c A.zero) (A.smul c A.zero) = A.add (A.smul c A.zero) A.zero := by
    rw [← A.smul_add, A.zero_add, add_zero]
  exact add_left_cancel A h

theorem neg_smul (c : F) (x : A.carrier) : A.smul (FF.neg c) x = A.neg (A.smul c x) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← A.add_smul, MyField.add_right_neg, zero_smul]

theorem smul_eq_zero_iff {c : F} {x : A.carrier} (hx : x ≠ A.zero)
    (h : A.smul c x = A.zero) : c = FF.zero := by
  cases Classical.em (c = FF.zero) with
  | inl hc => exact hc
  | inr hc =>
    exfalso
    have h1 := congrArg (A.smul (FF.inv c)) h
    rw [← A.mul_smul, MyField.inv_mul_cancel hc, A.one_smul, smul_zero] at h1
    exact hx h1

end Alg

/-- A unital, commutative, associative, finite-dimensional `F`-algebra. -/
structure FiniteUnitalCommAssocAlg (F : Type u) [FF : MyField F] extends Alg F where
  one : carrier
  mul_comm : ∀ x y, mul x y = mul y x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  dim : Nat
  toVec : carrier → (Fin dim → F)
  ofVec : (Fin dim → F) → carrier
  toVec_ofVec : ∀ v, toVec (ofVec v) = v
  ofVec_toVec : ∀ x, ofVec (toVec x) = x
  toVec_add : ∀ x y i, toVec (add x y) i = FF.add (toVec x i) (toVec y i)
  toVec_smul : ∀ c x i, toVec (smul c x) i = FF.mul c (toVec x i)

/-- A `K`-algebra homomorphism from a `K`-algebra `R` to an `F`-algebra `A` over `F ⊇ K`. -/
structure AlgHom {K F : Type u} [FK : MyField K] [FF : MyField F]
    (ext : FieldExt K F) (R : Alg K) (A : Alg F) where
  toFun : R.carrier → A.carrier
  map_add : ∀ x y, toFun (R.add x y) = A.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (R.smul c x) = A.smul (ext.emb c) (toFun x)
  map_mul : ∀ x y, toFun (R.mul x y) = A.mul (toFun x) (toFun y)

namespace AlgHom

variable {K F : Type u} [FK : MyField K] [FF : MyField F]
  {ext : FieldExt K F} {R : Alg K} {A : Alg F}

theorem map_zero (f : AlgHom ext R A) : f.toFun R.zero = A.zero := by
  have h : A.add (f.toFun R.zero) (f.toFun R.zero) = A.add (f.toFun R.zero) A.zero := by
    rw [← f.map_add, R.zero_add, A.add_zero]
  exact A.add_left_cancel h

theorem map_neg (f : AlgHom ext R A) (x : R.carrier) :
    f.toFun (R.neg x) = A.neg (f.toFun x) := by
  symm
  apply A.neg_eq_of_add_eq_zero
  rw [← f.map_add, R.add_right_neg, map_zero]

end AlgHom

/-- An injective `K`-algebra homomorphism (embedding of `R` into `A`). -/
structure AlgEmb {K F : Type u} [FK : MyField K] [FF : MyField F]
    (ext : FieldExt K F) (R : Alg K) (A : Alg F) extends AlgHom ext R A where
  injective : ∀ x y, toFun x = toFun y → x = y

/-- A finite family `v : Fin n → A.carrier` is `F`-linearly dependent in `A`. -/
def finSumAlg {F : Type u} [MyField F] (A : Alg F) : (n : Nat) → (Fin n → A.carrier) → A.carrier
  | 0, _ => A.zero
  | n + 1, f => A.add (finSumAlg A n (fun i => f i.castSucc)) (f (Fin.last n))

def LinDep {F : Type u} [FF : MyField F] (A : Alg F) {n : Nat} (v : Fin n → A.carrier) : Prop :=
  ∃ coeffs : Fin n → F, (∃ i : Fin n, coeffs i ≠ FF.zero) ∧
    finSumAlg A n (fun i => A.smul (coeffs i) (v i)) = A.zero

def pairFam {α : Type u} (u v : α) : Fin 2 → α
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => v

theorem linDep_pair_iff {F : Type u} [FF : MyField F] (A : Alg F) (u v : A.carrier) :
    LinDep A (pairFam u v) ↔
      ∃ a b : F, (a ≠ FF.zero ∨ b ≠ FF.zero) ∧ A.add (A.smul a u) (A.smul b v) = A.zero := by
  constructor
  · rintro ⟨c, ⟨⟨i, hi⟩, hne⟩, hsum⟩
    refine ⟨c ⟨0, by decide⟩, c ⟨1, by decide⟩, ?_, ?_⟩
    · match i, hi, hne with
      | 0, _, hne => exact Or.inl hne
      | 1, _, hne => exact Or.inr hne
    · simp only [finSumAlg, A.zero_add] at hsum
      exact hsum
  · rintro ⟨a, b, hne, hsum⟩
    refine ⟨pairFam a b, ?_, ?_⟩
    · cases hne with
      | inl ha => exact ⟨⟨0, by decide⟩, ha⟩
      | inr hb => exact ⟨⟨1, by decide⟩, hb⟩
    · simp only [finSumAlg, A.zero_add]
      exact hsum

/-! ## Section 3: Univariate Polynomials `FPoly K` and Rational Function Field `RatFunc K` -/

def fSum {K : Type u} [FK : MyField K] : Nat → (Nat → K) → K
  | 0, _ => FK.zero
  | n + 1, f => FK.add (fSum n f) (f n)

theorem fSum_zero {K : Type u} [FK : MyField K] (n : Nat) (f : Nat → K)
    (h : ∀ i, i < n → f i = FK.zero) : fSum n f = FK.zero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [fSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n), FK.zero_add]

theorem fSum_congr {K : Type u} [FK : MyField K] (n : Nat) (f g : Nat → K)
    (h : ∀ i, i < n → f i = g i) : fSum n f = fSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp [fSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem fSum_add {K : Type u} [FK : MyField K] (n : Nat) (f g : Nat → K) :
    fSum n (fun i => FK.add (f i) (g i)) = FK.add (fSum n f) (fSum n g) := by
  induction n with
  | zero => symm; exact FK.zero_add FK.zero
  | succ n ih =>
    dsimp [fSum]
    rw [ih]
    rw [FK.add_assoc, ← FK.add_assoc (fSum n g) (f n) (g n),
        FK.add_comm (fSum n g) (f n), FK.add_assoc (f n) (fSum n g) (g n),
        ← FK.add_assoc]

theorem fSum_mul_left {K : Type u} [FK : MyField K] (n : Nat) (c : K) (f : Nat → K) :
    FK.mul c (fSum n f) = fSum n (fun i => FK.mul c (f i)) := by
  induction n with
  | zero => exact MyField.mul_zero c
  | succ n ih =>
    dsimp [fSum]
    rw [FK.left_distrib, ih]

theorem fSum_mul_right {K : Type u} [FK : MyField K] (n : Nat) (f : Nat → K) (c : K) :
    FK.mul (fSum n f) c = fSum n (fun i => FK.mul (f i) c) := by
  rw [FK.mul_comm, fSum_mul_left]
  apply fSum_congr
  intro i _
  exact FK.mul_comm c (f i)

theorem fSum_succ {K : Type u} [FK : MyField K] (n : Nat) (f : Nat → K) :
    fSum (n + 1) f = FK.add (fSum n f) (f n) := rfl

theorem fSum_reverse {K : Type u} [FK : MyField K] (n : Nat) (f : Nat → K) :
    fSum (n + 1) (fun i => f (n - i)) = fSum (n + 1) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hsplit : ∀ (m : Nat) (g : Nat → K),
        fSum (m + 1) g = FK.add (g 0) (fSum m (fun i => g (i + 1))) := by
      intro m
      induction m with
      | zero =>
        intro g
        dsimp [fSum]
        rw [FK.zero_add, MyField.add_zero]
      | succ m ihm =>
        intro g
        rw [fSum_succ (m + 1) g, ihm g, fSum_succ m (fun i => g (i + 1)), FK.add_assoc]
    rw [hsplit (n + 1) (fun i => f (n + 1 - i))]
    have heq : fSum (n + 1) (fun i => f (n + 1 - (i + 1))) = fSum (n + 1) (fun i => f (n - i)) := by
      apply fSum_congr
      intro i _
      rw [Nat.succ_sub_succ]
    rw [heq, ih, Nat.sub_zero, FK.add_comm]
    rfl

theorem fSum_single {K : Type u} [FK : MyField K] (n k : Nat) (f : Nat → K)
    (hk : k < n) (hzero : ∀ i, i < n → i ≠ k → f i = FK.zero) :
    fSum n f = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ n ih =>
    rw [fSum_succ]
    cases Classical.em (k = n) with
    | inl heq =>
      rw [heq] at hzero ⊢
      rw [fSum_zero n f (fun i hi => hzero i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), FK.zero_add]
    | inr hne =>
      have hk' : k < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hne
      rw [ih hk' (fun i hi hink => hzero i (Nat.lt_succ_of_lt hi) hink),
          hzero n (Nat.lt_succ_self n) (Ne.symm hne), MyField.add_zero]

theorem fSum_triangle {K : Type u} [FK : MyField K] (n : Nat) (g : Nat → Nat → K) :
    fSum (n + 1) (fun i => fSum (i + 1) (fun j => g j (i - j))) =
    fSum (n + 1) (fun j => fSum (n - j + 1) (fun k => g j k)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fSum_succ (n + 1) (fun i => fSum (i + 1) (fun j => g j (i - j)))]
    rw [ih]
    rw [fSum_succ (n + 1) (fun j => fSum (n + 1 - j + 1) (fun k => g j k))]
    have hrhs_step : ∀ j, j < n + 1 →
        fSum (n + 1 - j + 1) (fun k => g j k) =
        FK.add (fSum (n - j + 1) (fun k => g j k)) (g j (n + 1 - j)) := by
      intro j hj
      have h1 : n + 1 - j = (n - j) + 1 := by omega
      rw [h1]
      rfl
    have hrhs_split :
        fSum (n + 1) (fun j => fSum (n + 1 - j + 1) (fun k => g j k)) =
        FK.add (fSum (n + 1) (fun j => fSum (n - j + 1) (fun k => g j k)))
               (fSum (n + 1) (fun j => g j (n + 1 - j))) := by
      rw [← fSum_add]
      apply fSum_congr
      intro j hj
      exact hrhs_step j hj
    rw [hrhs_split, Nat.sub_self, fSum_succ (n + 1) (fun j => g j (n + 1 - j)), Nat.sub_self]
    have h0 : fSum 1 (fun k => g (n + 1) k) = g (n + 1) 0 := by
      dsimp [fSum]; exact FK.zero_add _
    rw [h0, FK.add_assoc]

/-- Univariate polynomials over `K` as finitely supported coefficient sequences. -/
structure FPoly (K : Type u) [FK : MyField K] where
  coeff : Nat → K
  finite : ∃ N : Nat, ∀ n, N ≤ n → coeff n = FK.zero

namespace FPoly

variable {K : Type u} [FK : MyField K]

theorem ext {p q : FPoly K} (h : ∀ n, p.coeff n = q.coeff n) : p = q := by
  cases p with | mk pc pf =>
  cases q with | mk qc qf =>
  have hfun : pc = qc := funext h
  subst hfun
  rfl

def zero : FPoly K :=
  ⟨fun _ => FK.zero, ⟨0, fun _ _ => rfl⟩⟩

def const (c : K) : FPoly K :=
  ⟨fun n => if n = 0 then c else FK.zero,
   ⟨1, fun n hn => by
      have : n ≠ 0 := by omega
      simp [this]⟩⟩

def one : FPoly K := const FK.one

def X : FPoly K :=
  ⟨fun n => if n = 1 then FK.one else FK.zero,
   ⟨2, fun n hn => by
      have : n ≠ 1 := by omega
      simp [this]⟩⟩

def add (p q : FPoly K) : FPoly K :=
  ⟨fun n => FK.add (p.coeff n) (q.coeff n), by
    rcases p.finite with ⟨Np, hp⟩
    rcases q.finite with ⟨Nq, hq⟩
    refine ⟨max Np Nq, fun n hn => ?_⟩
    rw [hp n (Nat.le_trans (Nat.le_max_left _ _) hn),
        hq n (Nat.le_trans (Nat.le_max_right _ _) hn), FK.zero_add]⟩

def neg (p : FPoly K) : FPoly K :=
  ⟨fun n => FK.neg (p.coeff n), by
    rcases p.finite with ⟨Np, hp⟩
    refine ⟨Np, fun n hn => ?_⟩
    rw [hp n hn, MyField.neg_zero]⟩

def mul (p q : FPoly K) : FPoly K :=
  ⟨fun n => fSum (n + 1) (fun i => FK.mul (p.coeff i) (q.coeff (n - i))), by
    rcases p.finite with ⟨Np, hp⟩
    rcases q.finite with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun n hn => ?_⟩
    apply fSum_zero
    intro i hi
    cases Classical.em (Np ≤ i) with
    | inl hpi => rw [hp i hpi, MyField.zero_mul]
    | inr hpi =>
      have hqi : Nq ≤ n - i := by omega
      rw [hq (n - i) hqi, MyField.mul_zero]⟩

theorem add_assoc (p q r : FPoly K) : add (add p q) r = add p (add q r) :=
  ext fun _ => FK.add_assoc _ _ _

theorem add_comm (p q : FPoly K) : add p q = add q p :=
  ext fun _ => FK.add_comm _ _

theorem zero_add (p : FPoly K) : add zero p = p :=
  ext fun _ => FK.zero_add _

theorem add_zero (p : FPoly K) : add p zero = p :=
  ext fun _ => MyField.add_zero _

theorem add_left_neg (p : FPoly K) : add (neg p) p = zero :=
  ext fun _ => FK.add_left_neg _

theorem add_right_neg (p : FPoly K) : add p (neg p) = zero :=
  ext fun _ => MyField.add_right_neg _

theorem mul_comm (p q : FPoly K) : mul p q = mul q p := by
  apply ext
  intro n
  dsimp [mul]
  rw [← fSum_reverse n (fun i => FK.mul (p.coeff i) (q.coeff (n - i)))]
  apply fSum_congr
  intro i hi
  have h1 : n - (n - i) = i := by omega
  rw [h1, FK.mul_comm]

theorem mul_assoc (p q r : FPoly K) : mul (mul p q) r = mul p (mul q r) := by
  apply ext
  intro n
  dsimp [mul]
  have h1 : fSum (n + 1) (fun i => FK.mul (fSum (i + 1) (fun j => FK.mul (p.coeff j) (q.coeff (i - j)))) (r.coeff (n - i))) =
            fSum (n + 1) (fun i => fSum (i + 1) (fun j => FK.mul (FK.mul (p.coeff j) (q.coeff (i - j))) (r.coeff (n - i)))) := by
    apply fSum_congr
    intro i _
    exact fSum_mul_right _ _ _
  rw [h1]
  have htri := fSum_triangle n (fun j k => FK.mul (FK.mul (p.coeff j) (q.coeff k)) (r.coeff (n - (j + k))))
  have h1b : fSum (n + 1) (fun i => fSum (i + 1) (fun j => FK.mul (FK.mul (p.coeff j) (q.coeff (i - j))) (r.coeff (n - i)))) =
             fSum (n + 1) (fun i => fSum (i + 1) (fun j => FK.mul (FK.mul (p.coeff j) (q.coeff (i - j))) (r.coeff (n - (j + (i - j)))))) := by
    apply fSum_congr
    intro i _
    apply fSum_congr
    intro j hj
    have : j + (i - j) = i := by omega
    rw [this]
  rw [h1b, htri]
  apply fSum_congr
  intro j hj
  rw [fSum_mul_left]
  apply fSum_congr
  intro k hk
  have : n - (j + k) = (n - j) - k := by omega
  rw [this, FK.mul_assoc]

theorem one_mul (p : FPoly K) : mul one p = p := by
  apply ext
  intro n
  dsimp [mul, one, const]
  rw [fSum_single (n + 1) 0 _ (Nat.zero_lt_succ n)]
  · simp [FK.one_mul]
  · intro i _ hi
    simp [hi, MyField.zero_mul]

theorem mul_one (p : FPoly K) : mul p one = p := by
  rw [mul_comm, one_mul]

theorem left_distrib (p q r : FPoly K) : mul p (add q r) = add (mul p q) (mul p r) := by
  apply ext
  intro n
  dsimp [mul, add]
  rw [← fSum_add]
  apply fSum_congr
  intro i _
  exact FK.left_distrib _ _ _

theorem right_distrib (p q r : FPoly K) : mul (add p q) r = add (mul p r) (mul q r) := by
  rw [mul_comm, left_distrib, mul_comm r p, mul_comm r q]

theorem mul_zero (p : FPoly K) : mul p zero = zero := by
  apply ext
  intro n
  dsimp [mul, zero]
  apply fSum_zero
  intro i _
  exact MyField.mul_zero _

theorem zero_mul (p : FPoly K) : mul zero p = zero := by
  rw [mul_comm, mul_zero]

theorem neg_mul (p q : FPoly K) : mul (neg p) q = neg (mul p q) := by
  apply ext
  intro n
  have h : add (mul p q) (mul (neg p) q) = zero := by
    rw [← right_distrib, add_right_neg, zero_mul]
  have h1 := congrArg (fun x => x.coeff n) h
  dsimp [add, zero] at h1
  exact (MyField.neg_eq_of_add_eq_zero h1).symm

theorem one_ne_zero : (one : FPoly K) ≠ zero := by
  intro h
  have h0 := congrArg (fun p => p.coeff 0) h
  dsimp [one, const, zero] at h0
  exact MyField.one_ne_zero h0

/-- Existence of a top nonzero coefficient for any nonzero polynomial. -/
theorem exists_top_coeff (p : FPoly K) (hp : p ≠ zero) :
    ∃ d : Nat, p.coeff d ≠ FK.zero ∧ ∀ n, d < n → p.coeff n = FK.zero := by
  rcases p.finite with ⟨N, hN⟩
  have hex : ∀ m : Nat, (∀ n, m ≤ n → p.coeff n = FK.zero) →
      (∃ k, p.coeff k ≠ FK.zero) →
      ∃ d : Nat, p.coeff d ≠ FK.zero ∧ ∀ n, d < n → p.coeff n = FK.zero := by
    intro m
    induction m with
    | zero =>
      intro h0 ⟨k, hk⟩
      exact False.elim (hk (h0 k (Nat.zero_le k)))
    | succ m ih =>
      intro hm hne
      cases Classical.em (p.coeff m = FK.zero) with
      | inl hzm =>
        apply ih
        · intro n hn
          cases Classical.em (n = m) with
          | inl heq => subst heq; exact hzm
          | inr hne' => exact hm n (by omega)
        · exact hne
      | inr hnm =>
        exact ⟨m, hnm, fun n hn => hm n hn⟩
  apply hex N hN
  cases Classical.em (∃ k, p.coeff k ≠ FK.zero) with
  | inl h => exact h
  | inr h =>
    exfalso
    apply hp
    apply ext
    intro n
    cases Classical.em (p.coeff n = FK.zero) with
    | inl hz => exact hz
    | inr hnz => exact False.elim (h ⟨n, hnz⟩)

/-- `FPoly K` is an integral domain. -/
theorem mul_ne_zero {p q : FPoly K} (hp : p ≠ zero) (hq : q ≠ zero) : mul p q ≠ zero := by
  rcases exists_top_coeff p hp with ⟨dp, hdp_ne, hdp_top⟩
  rcases exists_top_coeff q hq with ⟨dq, hdq_ne, hdq_top⟩
  intro hmul
  have hc := congrArg (fun r => r.coeff (dp + dq)) hmul
  dsimp [mul, zero] at hc
  rw [fSum_single (dp + dq + 1) dp _ (by omega)] at hc
  · have hsub : dp + dq - dp = dq := by omega
    rw [hsub] at hc
    exact MyField.mul_ne_zero hdp_ne hdq_ne hc
  · intro i hi hne
    cases Classical.em (dp < i) with
    | inl hgt => rw [hdp_top i hgt, MyField.zero_mul]
    | inr hle =>
      have hqgt : dq < dp + dq - i := by omega
      rw [hdq_top (dp + dq - i) hqgt, MyField.mul_zero]

theorem const_add (a b : K) : add (const a) (const b) = const (FK.add a b) := by
  apply ext; intro n; dsimp [add, const]
  cases n with
  | zero => rfl
  | succ n => simp [FK.zero_add]

theorem const_mul (a b : K) : mul (const a) (const b) = const (FK.mul a b) := by
  apply ext; intro n; dsimp [mul, const]
  cases n with
  | zero =>
    dsimp [fSum]
    simp [FK.zero_add]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    apply fSum_zero
    intro i hi
    cases i with
    | zero =>
      simp [MyField.mul_zero]
    | succ i =>
      simp [MyField.zero_mul]

theorem coeff_const_mul_X (c : K) (n : Nat) :
    (mul (const c) X).coeff n = if n = 1 then c else FK.zero := by
  dsimp [mul, const, X]
  rw [fSum_single (n + 1) 0 _ (Nat.zero_lt_succ n)]
  · simp [Nat.sub_zero]
    cases Classical.em (n = 1) with
    | inl h => subst h; simp [MyField.mul_one]
    | inr h => simp [h, MyField.mul_zero]
  · intro i _ hi
    simp [hi, MyField.zero_mul]

theorem coeff_const_mul_X2 (c : K) (n : Nat) :
    (mul (const c) (mul X X)).coeff n = if n = 2 then c else FK.zero := by
  have hX2 : ∀ m, (mul X X).coeff m = if m = 2 then FK.one else FK.zero := by
    intro m
    dsimp [mul, X]
    cases m with
    | zero =>
      dsimp [fSum]; simp [MyField.zero_mul, FK.zero_add]
    | succ m =>
      rw [fSum_single (m + 2) 1 _ (by omega)]
      · simp only [↓reduceIte, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
        cases Classical.em (m = 1) with
        | inl h =>
          subst h
          simp [FK.one_mul]
        | inr h =>
          have h2 : m + 1 ≠ 2 := by omega
          simp [h, h2, MyField.mul_zero]
      · intro i _ hi
        simp [hi, MyField.zero_mul]
  change fSum (n + 1) (fun i => FK.mul ((const c).coeff i) ((mul X X).coeff (n - i))) =
    if n = 2 then c else FK.zero
  rw [fSum_single (n + 1) 0 _ (Nat.zero_lt_succ n)]
  · dsimp [const]
    simp only [hX2]
    cases Classical.em (n = 2) with
    | inl h => subst h; simp only [↓reduceIte]; exact MyField.mul_one c
    | inr h => simp only [h, ↓reduceIte]; exact MyField.mul_zero c
  · intro i _ hi
    dsimp [const]
    simp [hi, MyField.zero_mul]

end FPoly

/-- Fraction pairs `(p, q)` with `q ≠ 0` for constructing `RatFunc K = K(t)`. -/
structure RatPair (K : Type u) [FK : MyField K] where
  num : FPoly K
  den : FPoly K
  den_ne : den ≠ FPoly.zero

def ratRel {K : Type u} [FK : MyField K] (a b : RatPair K) : Prop :=
  FPoly.mul a.num b.den = FPoly.mul b.num a.den

def RatFunc (K : Type u) [FK : MyField K] : Type u :=
  Quot (@ratRel K FK)

namespace RatFunc

variable {K : Type u} [FK : MyField K]

def mk (p q : FPoly K) (hq : q ≠ FPoly.zero) : RatFunc K :=
  Quot.mk (@ratRel K FK) ⟨p, q, hq⟩

theorem ratRel_refl (a : RatPair K) : ratRel a a := rfl

theorem ratRel_symm {a b : RatPair K} (h : ratRel a b) : ratRel b a := h.symm

theorem ratRel_trans {a b c : RatPair K} (hab : ratRel a b) (hbc : ratRel b c) : ratRel a c := by
  dsimp [ratRel] at hab hbc ⊢
  -- a.num * c.den * b.den = a.num * b.den * c.den = b.num * a.den * c.den = b.num * c.den * a.den = c.num * b.den * a.den = c.num * a.den * b.den
  have h : FPoly.mul (FPoly.add (FPoly.mul a.num c.den) (FPoly.neg (FPoly.mul c.num a.den))) b.den = FPoly.zero := by
    rw [FPoly.right_distrib, FPoly.neg_mul]
    have h1 : FPoly.mul (FPoly.mul a.num c.den) b.den = FPoly.mul (FPoly.mul c.num a.den) b.den := by
      calc FPoly.mul (FPoly.mul a.num c.den) b.den
          = FPoly.mul (FPoly.mul a.num b.den) c.den := by rw [FPoly.mul_assoc, FPoly.mul_comm c.den b.den, ← FPoly.mul_assoc]
        _ = FPoly.mul (FPoly.mul b.num a.den) c.den := by rw [hab]
        _ = FPoly.mul (FPoly.mul b.num c.den) a.den := by rw [FPoly.mul_assoc, FPoly.mul_comm a.den c.den, ← FPoly.mul_assoc]
        _ = FPoly.mul (FPoly.mul c.num b.den) a.den := by rw [hbc]
        _ = FPoly.mul (FPoly.mul c.num a.den) b.den := by rw [FPoly.mul_assoc, FPoly.mul_comm b.den a.den, ← FPoly.mul_assoc]
    rw [h1, FPoly.add_right_neg]
  cases Classical.em (FPoly.add (FPoly.mul a.num c.den) (FPoly.neg (FPoly.mul c.num a.den)) = FPoly.zero) with
  | inl hz =>
    apply FPoly.ext
    intro n
    have hn := congrArg (fun p => p.coeff n) hz
    dsimp [FPoly.add, FPoly.neg, FPoly.zero] at hn
    exact MyField.eq_of_sub_eq_zero hn
  | inr hnz =>
    exact False.elim (FPoly.mul_ne_zero hnz b.den_ne h)

theorem exact {a b : RatPair K} (h : Quot.mk (@ratRel K FK) a = Quot.mk (@ratRel K FK) b) :
    ratRel a b := by
  have heqv : Equivalence (@ratRel K FK) := ⟨ratRel_refl, fun h => ratRel_symm h, fun h1 h2 => ratRel_trans h1 h2⟩
  exact Quotient.exact (s := ⟨@ratRel K FK, heqv⟩) h

def zero : RatFunc K := mk FPoly.zero FPoly.one FPoly.one_ne_zero
def one : RatFunc K := mk FPoly.one FPoly.one FPoly.one_ne_zero
def ofPoly (p : FPoly K) : RatFunc K := mk p FPoly.one FPoly.one_ne_zero
def ofK (c : K) : RatFunc K := ofPoly (FPoly.const c)
def varT : RatFunc K := ofPoly FPoly.X

def addPair (a b : RatPair K) : RatPair K :=
  ⟨FPoly.add (FPoly.mul a.num b.den) (FPoly.mul b.num a.den),
   FPoly.mul a.den b.den,
   FPoly.mul_ne_zero a.den_ne b.den_ne⟩

def negPair (a : RatPair K) : RatPair K :=
  ⟨FPoly.neg a.num, a.den, a.den_ne⟩

def mulPair (a b : RatPair K) : RatPair K :=
  ⟨FPoly.mul a.num b.num, FPoly.mul a.den b.den, FPoly.mul_ne_zero a.den_ne b.den_ne⟩

theorem addPair_respects {a1 a2 b1 b2 : RatPair K}
    (ha : ratRel a1 a2) (hb : ratRel b1 b2) : ratRel (addPair a1 b1) (addPair a2 b2) := by
  dsimp [ratRel, addPair] at ha hb ⊢
  rw [FPoly.right_distrib, FPoly.right_distrib]
  have h1 : FPoly.mul (FPoly.mul a1.num b1.den) (FPoly.mul a2.den b2.den) =
            FPoly.mul (FPoly.mul a2.num b2.den) (FPoly.mul a1.den b1.den) := by
    calc FPoly.mul (FPoly.mul a1.num b1.den) (FPoly.mul a2.den b2.den)
        = FPoly.mul (FPoly.mul a1.num a2.den) (FPoly.mul b1.den b2.den) := by
          rw [FPoly.mul_assoc, ← FPoly.mul_assoc b1.den a2.den b2.den, FPoly.mul_comm b1.den a2.den,
              FPoly.mul_assoc a2.den b1.den b2.den, ← FPoly.mul_assoc]
      _ = FPoly.mul (FPoly.mul a2.num a1.den) (FPoly.mul b1.den b2.den) := by rw [ha]
      _ = FPoly.mul (FPoly.mul a2.num b2.den) (FPoly.mul a1.den b1.den) := by
          rw [FPoly.mul_assoc, FPoly.mul_comm b1.den b2.den, ← FPoly.mul_assoc a1.den b2.den b1.den,
              FPoly.mul_comm a1.den b2.den, FPoly.mul_assoc b2.den a1.den b1.den, ← FPoly.mul_assoc]
  have h2 : FPoly.mul (FPoly.mul b1.num a1.den) (FPoly.mul a2.den b2.den) =
            FPoly.mul (FPoly.mul b2.num a2.den) (FPoly.mul a1.den b1.den) := by
    calc FPoly.mul (FPoly.mul b1.num a1.den) (FPoly.mul a2.den b2.den)
        = FPoly.mul (FPoly.mul b1.num b2.den) (FPoly.mul a1.den a2.den) := by
          rw [FPoly.mul_assoc, FPoly.mul_comm a2.den b2.den, ← FPoly.mul_assoc a1.den b2.den a2.den,
              FPoly.mul_comm a1.den b2.den, FPoly.mul_assoc b2.den a1.den a2.den, ← FPoly.mul_assoc]
      _ = FPoly.mul (FPoly.mul b2.num b1.den) (FPoly.mul a1.den a2.den) := by rw [hb]
      _ = FPoly.mul (FPoly.mul b2.num a2.den) (FPoly.mul a1.den b1.den) := by
          rw [FPoly.mul_assoc, FPoly.mul_comm a1.den a2.den, ← FPoly.mul_assoc b1.den a2.den a1.den,
              FPoly.mul_comm b1.den a2.den, FPoly.mul_assoc a2.den b1.den a1.den,
              FPoly.mul_comm b1.den a1.den, ← FPoly.mul_assoc]
  rw [h1, h2]

theorem mulPair_respects {a1 a2 b1 b2 : RatPair K}
    (ha : ratRel a1 a2) (hb : ratRel b1 b2) : ratRel (mulPair a1 b1) (mulPair a2 b2) := by
  dsimp [ratRel, mulPair] at ha hb ⊢
  calc FPoly.mul (FPoly.mul a1.num b1.num) (FPoly.mul a2.den b2.den)
      = FPoly.mul (FPoly.mul a1.num a2.den) (FPoly.mul b1.num b2.den) := by
        rw [FPoly.mul_assoc, ← FPoly.mul_assoc b1.num a2.den b2.den, FPoly.mul_comm b1.num a2.den,
            FPoly.mul_assoc a2.den b1.num b2.den, ← FPoly.mul_assoc]
    _ = FPoly.mul (FPoly.mul a2.num a1.den) (FPoly.mul b2.num b1.den) := by rw [ha, hb]
    _ = FPoly.mul (FPoly.mul a2.num b2.num) (FPoly.mul a1.den b1.den) := by
        rw [FPoly.mul_assoc, ← FPoly.mul_assoc a1.den b2.num b1.den, FPoly.mul_comm a1.den b2.num,
            FPoly.mul_assoc b2.num a1.den b1.den, ← FPoly.mul_assoc]

def quotLift2 {α β : Type u} {r : α → α → Prop} (f : α → α → β)
    (hr : ∀ a, r a a)
    (h : ∀ a1 a2 b1 b2, r a1 a2 → r b1 b2 → f a1 b1 = f a2 b2) :
    Quot r → Quot r → β :=
  Quot.lift (fun a => Quot.lift (fun b => f a b) (fun b1 b2 hb => h a a b1 b2 (hr a) hb))
    (fun a1 a2 ha => funext fun q =>
      @Quot.ind α r (fun q => Quot.lift (fun b => f a1 b) (fun b1 b2 hb => h a1 a1 b1 b2 (hr a1) hb) q =
                              Quot.lift (fun b => f a2 b) (fun b1 b2 hb => h a2 a2 b1 b2 (hr a2) hb) q)
        (fun b => h a1 a2 b b ha (hr b)) q)

def add : RatFunc K → RatFunc K → RatFunc K :=
  quotLift2 (fun a b => Quot.mk _ (addPair a b)) ratRel_refl
    (fun _ _ _ _ ha hb => Quot.sound (addPair_respects ha hb))

def neg : RatFunc K → RatFunc K :=
  Quot.lift (fun a => Quot.mk _ (negPair a)) (fun _ _ hab => by
    apply Quot.sound
    dsimp [ratRel, negPair] at hab ⊢
    rw [FPoly.neg_mul, FPoly.neg_mul, hab])

def mul : RatFunc K → RatFunc K → RatFunc K :=
  quotLift2 (fun a b => Quot.mk _ (mulPair a b)) ratRel_refl
    (fun _ _ _ _ ha hb => Quot.sound (mulPair_respects ha hb))

noncomputable def invNonzero (x : RatFunc K) (hx : x ≠ zero) : RatFunc K :=
  let a := Classical.choose (Quot.exists_rep x)
  have ha : Quot.mk (@ratRel K FK) a = x := Classical.choose_spec (Quot.exists_rep x)
  have hnum : a.num ≠ FPoly.zero := by
    intro hz
    apply hx
    rw [← ha]
    apply Quot.sound
    dsimp [ratRel, zero, mk]
    rw [hz, FPoly.zero_mul, FPoly.zero_mul]
  mk a.den a.num hnum

noncomputable def inv (x : RatFunc K) : RatFunc K :=
  @dite _ (x = zero) (Classical.propDecidable _) (fun _ => zero) (fun hx => invNonzero x hx)

theorem add_assoc (x y z : RatFunc K) : add (add x y) z = add x (add y z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  apply Quot.sound
  dsimp [ratRel, addPair]
  have hd : FPoly.mul (FPoly.mul a.den b.den) c.den = FPoly.mul a.den (FPoly.mul b.den c.den) :=
    FPoly.mul_assoc _ _ _
  rw [← hd]
  congr 1
  rw [FPoly.right_distrib, FPoly.right_distrib, FPoly.add_assoc]
  congr 1
  · exact FPoly.mul_assoc a.num b.den c.den
  · congr 1
    · rw [FPoly.mul_assoc b.num, FPoly.mul_assoc b.num, FPoly.mul_comm a.den c.den]
    · rw [FPoly.mul_assoc c.num, FPoly.mul_comm a.den b.den]

theorem add_comm (x y : RatFunc K) : add x y = add y x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply Quot.sound
  dsimp [ratRel, addPair]
  rw [FPoly.add_comm, FPoly.mul_comm a.den b.den]

theorem zero_add (x : RatFunc K) : add zero x = x := by
  induction x using Quot.ind with | _ a =>
  apply Quot.sound
  dsimp [ratRel, addPair, zero, mk]
  rw [FPoly.zero_mul, FPoly.zero_add, FPoly.mul_one, FPoly.one_mul]

theorem add_left_neg (x : RatFunc K) : add (neg x) x = zero := by
  induction x using Quot.ind with | _ a =>
  apply Quot.sound
  dsimp [ratRel, addPair, negPair, zero, mk]
  rw [FPoly.neg_mul, FPoly.add_left_neg, FPoly.zero_mul, FPoly.zero_mul]

theorem mul_assoc (x y z : RatFunc K) : mul (mul x y) z = mul x (mul y z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  apply Quot.sound
  dsimp [ratRel, mulPair]
  rw [FPoly.mul_assoc a.num, FPoly.mul_assoc a.den]

theorem mul_comm (x y : RatFunc K) : mul x y = mul y x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply Quot.sound
  dsimp [ratRel, mulPair]
  rw [FPoly.mul_comm a.num, FPoly.mul_comm a.den]

theorem one_mul (x : RatFunc K) : mul one x = x := by
  induction x using Quot.ind with | _ a =>
  apply Quot.sound
  dsimp [ratRel, mulPair, one, mk]
  rw [FPoly.one_mul, FPoly.one_mul]

theorem left_distrib (x y z : RatFunc K) : mul x (add y z) = add (mul x y) (mul x z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  apply Quot.sound
  dsimp [ratRel, addPair, mulPair]
  rw [FPoly.left_distrib, FPoly.right_distrib, FPoly.right_distrib]
  have h1 : FPoly.mul (FPoly.mul a.num (FPoly.mul b.num c.den)) (FPoly.mul (FPoly.mul a.den b.den) (FPoly.mul a.den c.den)) =
            FPoly.mul (FPoly.mul (FPoly.mul a.num b.num) (FPoly.mul a.den c.den)) (FPoly.mul a.den (FPoly.mul b.den c.den)) := by
    calc FPoly.mul (FPoly.mul a.num (FPoly.mul b.num c.den)) (FPoly.mul (FPoly.mul a.den b.den) (FPoly.mul a.den c.den))
        = FPoly.mul (FPoly.mul (FPoly.mul a.num b.num) c.den) (FPoly.mul (FPoly.mul a.den b.den) (FPoly.mul a.den c.den)) := by
          rw [← FPoly.mul_assoc a.num b.num c.den]
      _ = FPoly.mul (FPoly.mul a.num b.num) (FPoly.mul c.den (FPoly.mul (FPoly.mul a.den c.den) (FPoly.mul a.den b.den))) := by
          rw [FPoly.mul_assoc, FPoly.mul_comm (FPoly.mul a.den b.den) (FPoly.mul a.den c.den)]
      _ = FPoly.mul (FPoly.mul a.num b.num) (FPoly.mul (FPoly.mul a.den c.den) (FPoly.mul c.den (FPoly.mul a.den b.den))) := by
          rw [← FPoly.mul_assoc c.den, FPoly.mul_comm c.den (FPoly.mul a.den c.den), FPoly.mul_assoc (FPoly.mul a.den c.den)]
      _ = FPoly.mul (FPoly.mul (FPoly.mul a.num b.num) (FPoly.mul a.den c.den)) (FPoly.mul a.den (FPoly.mul b.den c.den)) := by
          rw [← FPoly.mul_assoc (FPoly.mul a.num b.num), FPoly.mul_comm c.den (FPoly.mul a.den b.den), FPoly.mul_assoc a.den b.den c.den]
  have h2 : FPoly.mul (FPoly.mul a.num (FPoly.mul c.num b.den)) (FPoly.mul (FPoly.mul a.den b.den) (FPoly.mul a.den c.den)) =
            FPoly.mul (FPoly.mul (FPoly.mul a.num c.num) (FPoly.mul a.den b.den)) (FPoly.mul a.den (FPoly.mul b.den c.den)) := by
    calc FPoly.mul (FPoly.mul a.num (FPoly.mul c.num b.den)) (FPoly.mul (FPoly.mul a.den b.den) (FPoly.mul a.den c.den))
        = FPoly.mul (FPoly.mul (FPoly.mul a.num c.num) b.den) (FPoly.mul (FPoly.mul a.den b.den) (FPoly.mul a.den c.den)) := by
          rw [← FPoly.mul_assoc a.num c.num b.den]
      _ = FPoly.mul (FPoly.mul a.num c.num) (FPoly.mul b.den (FPoly.mul (FPoly.mul a.den b.den) (FPoly.mul a.den c.den))) := by
          rw [FPoly.mul_assoc]
      _ = FPoly.mul (FPoly.mul a.num c.num) (FPoly.mul (FPoly.mul a.den b.den) (FPoly.mul b.den (FPoly.mul a.den c.den))) := by
          rw [← FPoly.mul_assoc b.den, FPoly.mul_comm b.den (FPoly.mul a.den b.den), FPoly.mul_assoc (FPoly.mul a.den b.den)]
      _ = FPoly.mul (FPoly.mul (FPoly.mul a.num c.num) (FPoly.mul a.den b.den)) (FPoly.mul a.den (FPoly.mul b.den c.den)) := by
          rw [← FPoly.mul_assoc (FPoly.mul a.num c.num), ← FPoly.mul_assoc b.den a.den c.den,
              FPoly.mul_comm b.den a.den, FPoly.mul_assoc a.den b.den c.den]
  rw [h1, h2]

theorem zero_ne_one : (zero : RatFunc K) ≠ one := by
  intro h
  have hr := exact h
  dsimp [ratRel, zero, one, mk] at hr
  rw [FPoly.zero_mul, FPoly.one_mul] at hr
  exact FPoly.one_ne_zero hr.symm

theorem mul_inv_cancel (x : RatFunc K) (hx : x ≠ zero) : mul x (inv x) = one := by
  have hinv : inv x = invNonzero x hx := dite_eq_right_of_eq_false (eq_false hx)
  rw [hinv]
  dsimp [invNonzero]
  have ha : Quot.mk (@ratRel K FK) (Classical.choose (Quot.exists_rep x)) = x :=
    Classical.choose_spec (Quot.exists_rep x)
  conv => lhs; arg 1; rw [← ha]
  apply Quot.sound
  dsimp [ratRel, mulPair, one, mk]
  rw [FPoly.mul_one, FPoly.one_mul, FPoly.mul_comm]

noncomputable instance instMyField : MyField (RatFunc K) where
  add := add
  zero := zero
  neg := neg
  mul := mul
  one := one
  inv := inv
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := add_left_neg
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := left_distrib
  zero_ne_one := zero_ne_one
  mul_inv_cancel := mul_inv_cancel

theorem ofPoly_add (p q : FPoly K) : add (ofPoly p) (ofPoly q) = ofPoly (FPoly.add p q) := by
  apply Quot.sound
  dsimp [ratRel, addPair, ofPoly, mk]
  rw [FPoly.mul_one, FPoly.mul_one, FPoly.mul_one, FPoly.mul_one, FPoly.mul_one]

theorem ofPoly_mul (p q : FPoly K) : mul (ofPoly p) (ofPoly q) = ofPoly (FPoly.mul p q) := by
  apply Quot.sound
  dsimp [ratRel, mulPair, ofPoly, mk]
  rw [FPoly.mul_one, FPoly.mul_one, FPoly.mul_one]

theorem ofPoly_inj {p q : FPoly K} (h : ofPoly p = ofPoly q) : p = q := by
  have hr := exact h
  dsimp [ratRel, ofPoly, mk] at hr
  rw [FPoly.mul_one, FPoly.mul_one] at hr
  exact hr

noncomputable def fieldExt : FieldExt K (RatFunc K) where
  emb := ofK
  map_zero := by
    apply Quot.sound
    dsimp [ratRel, ofK, ofPoly, zero, mk]
    have hc : FPoly.const (FK.zero) = FPoly.zero := by
      apply FPoly.ext; intro n; dsimp [FPoly.const, FPoly.zero]; split <;> rfl
    rw [hc]
  map_one := rfl
  map_add := fun x y => by
    dsimp [ofK]
    rw [← FPoly.const_add, ← ofPoly_add]
    rfl
  map_mul := fun x y => by
    dsimp [ofK]
    rw [← FPoly.const_mul, ← ofPoly_mul]
    rfl
  injective := fun x y h => by
    have hp := ofPoly_inj h
    have h0 := congrArg (fun p => p.coeff 0) hp
    dsimp [FPoly.const] at h0
    exact h0

/-- `1, t` are `K`-linearly independent in `K(t)`. -/
theorem linIndep_1_t {q0 q1 : K}
    (h : add (ofK q0) (mul (ofK q1) varT) = zero) : q0 = FK.zero ∧ q1 = FK.zero := by
  dsimp [ofK, varT, zero] at h
  rw [ofPoly_mul, ofPoly_add] at h
  have hp : FPoly.add (FPoly.const q0) (FPoly.mul (FPoly.const q1) FPoly.X) = FPoly.zero :=
    ofPoly_inj h
  have h0 := congrArg (fun p => p.coeff 0) hp
  have h1 := congrArg (fun p => p.coeff 1) hp
  dsimp [FPoly.add, FPoly.zero] at h0 h1
  rw [FPoly.coeff_const_mul_X] at h0 h1
  dsimp [FPoly.const] at h0 h1
  rw [MyField.add_zero] at h0
  rw [FK.zero_add] at h1
  exact ⟨h0, h1⟩

/-- `1, t, t^2` are `K`-linearly independent in `K(t)`. -/
theorem linIndep_1_t_t2 {q0 q1 q2 : K}
    (h : add (add (ofK q0) (mul (ofK q1) varT)) (mul (ofK q2) (mul varT varT)) = zero) :
    q0 = FK.zero ∧ q1 = FK.zero ∧ q2 = FK.zero := by
  dsimp [ofK, varT, zero] at h
  rw [ofPoly_mul, ofPoly_mul, ofPoly_mul, ofPoly_add, ofPoly_add] at h
  have hp : FPoly.add (FPoly.add (FPoly.const q0) (FPoly.mul (FPoly.const q1) FPoly.X))
      (FPoly.mul (FPoly.const q2) (FPoly.mul FPoly.X FPoly.X)) = FPoly.zero :=
    ofPoly_inj h
  have h0 := congrArg (fun p => p.coeff 0) hp
  have h1 := congrArg (fun p => p.coeff 1) hp
  have h2 := congrArg (fun p => p.coeff 2) hp
  dsimp [FPoly.add, FPoly.zero] at h0 h1 h2
  rw [FPoly.coeff_const_mul_X, FPoly.coeff_const_mul_X2] at h0 h1 h2
  dsimp [FPoly.const] at h0 h1 h2
  rw [MyField.add_zero, MyField.add_zero] at h0
  rw [FK.zero_add, MyField.add_zero] at h1
  rw [FK.zero_add, FK.zero_add] at h2
  exact ⟨h0, h1, h2⟩

end RatFunc

/-! ## Section 4: The 9-Dimensional Unital Commutative Associative Counterexample Algebra `SapirR K` -/

/-- Elements of `SapirR K`, representing `u*1 + a*e_a + b*e_b + c*e_c + d*e_d + e*e_e + f1*e_{f1} + f2*e_{f2} + g*e_g`. -/
structure RElm (K : Type u) where
  u : K
  a : K
  b : K
  c : K
  d : K
  e : K
  f1 : K
  f2 : K
  g : K

namespace RElm

variable {K : Type u} [FK : MyField K]

def zero : RElm K :=
  ⟨FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero⟩

def one : RElm K :=
  ⟨FK.one, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero⟩

def eA : RElm K := ⟨FK.zero, FK.one, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero⟩
def eB : RElm K := ⟨FK.zero, FK.zero, FK.one, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero⟩
def eC : RElm K := ⟨FK.zero, FK.zero, FK.zero, FK.one, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero⟩
def eD : RElm K := ⟨FK.zero, FK.zero, FK.zero, FK.zero, FK.one, FK.zero, FK.zero, FK.zero, FK.zero⟩
def eE : RElm K := ⟨FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.one, FK.zero, FK.zero, FK.zero⟩
def eF1 : RElm K := ⟨FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.one, FK.zero, FK.zero⟩
def eF2 : RElm K := ⟨FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.one, FK.zero⟩
def eG : RElm K := ⟨FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.zero, FK.one⟩

def add (x y : RElm K) : RElm K :=
  ⟨FK.add x.u y.u, FK.add x.a y.a, FK.add x.b y.b, FK.add x.c y.c, FK.add x.d y.d,
   FK.add x.e y.e, FK.add x.f1 y.f1, FK.add x.f2 y.f2, FK.add x.g y.g⟩

def neg (x : RElm K) : RElm K :=
  ⟨FK.neg x.u, FK.neg x.a, FK.neg x.b, FK.neg x.c, FK.neg x.d,
   FK.neg x.e, FK.neg x.f1, FK.neg x.f2, FK.neg x.g⟩

def smul (s : K) (x : RElm K) : RElm K :=
  ⟨FK.mul s x.u, FK.mul s x.a, FK.mul s x.b, FK.mul s x.c, FK.mul s x.d,
   FK.mul s x.e, FK.mul s x.f1, FK.mul s x.f2, FK.mul s x.g⟩

/-- Multiplication on `SapirR K`:
    `1` is the unit; `a^2 = c^2 = e`, `a*b = b*a = f1`, `c*d = d*c = f2`, `b^2 = d^2 = g`;
    all other products of non-unit basis elements vanish. -/
def mul (x y : RElm K) : RElm K :=
  ⟨FK.mul x.u y.u,
   FK.add (FK.mul x.u y.a) (FK.mul x.a y.u),
   FK.add (FK.mul x.u y.b) (FK.mul x.b y.u),
   FK.add (FK.mul x.u y.c) (FK.mul x.c y.u),
   FK.add (FK.mul x.u y.d) (FK.mul x.d y.u),
   FK.add (FK.add (FK.mul x.u y.e) (FK.mul x.e y.u))
          (FK.add (FK.mul x.a y.a) (FK.mul x.c y.c)),
   FK.add (FK.add (FK.mul x.u y.f1) (FK.mul x.f1 y.u))
          (FK.add (FK.mul x.a y.b) (FK.mul x.b y.a)),
   FK.add (FK.add (FK.mul x.u y.f2) (FK.mul x.f2 y.u))
          (FK.add (FK.mul x.c y.d) (FK.mul x.d y.c)),
   FK.add (FK.add (FK.mul x.u y.g) (FK.mul x.g y.u))
          (FK.add (FK.mul x.b y.b) (FK.mul x.d y.d))⟩

/-- Automorphism of `SapirR K` swapping `(a, b, f1) ↔ (c, d, f2)`. -/
def swap (x : RElm K) : RElm K :=
  ⟨x.u, x.c, x.d, x.a, x.b, x.e, x.f2, x.f1, x.g⟩

def toVec (x : RElm K) : Fin 9 → K
  | ⟨0, _⟩ => x.u
  | ⟨1, _⟩ => x.a
  | ⟨2, _⟩ => x.b
  | ⟨3, _⟩ => x.c
  | ⟨4, _⟩ => x.d
  | ⟨5, _⟩ => x.e
  | ⟨6, _⟩ => x.f1
  | ⟨7, _⟩ => x.f2
  | ⟨8, _⟩ => x.g

def ofVec (v : Fin 9 → K) : RElm K :=
  ⟨v ⟨0, by decide⟩, v ⟨1, by decide⟩, v ⟨2, by decide⟩, v ⟨3, by decide⟩,
   v ⟨4, by decide⟩, v ⟨5, by decide⟩, v ⟨6, by decide⟩, v ⟨7, by decide⟩, v ⟨8, by decide⟩⟩

/-- Helper lemma for rearranging sums of 4 field elements. -/
private theorem add4_comm {α : Type u} [F : MyField α] (p q r s : α) :
    F.add (F.add p q) (F.add r s) = F.add (F.add p r) (F.add q s) := by
  rw [F.add_assoc, ← F.add_assoc q r s, F.add_comm q r, F.add_assoc r q s, ← F.add_assoc]

private theorem add_mul_distrib {α : Type u} [F : MyField α] (a b c d : α) :
    F.add (F.mul a (F.add b c)) d = F.add (F.add (F.mul a b) (F.mul a c)) d := by
  rw [F.left_distrib]

theorem mul_comm (x y : RElm K) : mul x y = mul y x := by
  cases x; cases y
  dsimp [mul]
  congr 1
  · exact FK.mul_comm _ _
  · rw [FK.add_comm, FK.mul_comm, FK.mul_comm _ _]
    congr 1 <;> exact FK.mul_comm _ _
  · rw [FK.add_comm]; congr 1 <;> exact FK.mul_comm _ _
  · rw [FK.add_comm]; congr 1 <;> exact FK.mul_comm _ _
  · rw [FK.add_comm]; congr 1 <;> exact FK.mul_comm _ _
  · congr 1
    · rw [FK.add_comm]; congr 1 <;> exact FK.mul_comm _ _
    · congr 1 <;> exact FK.mul_comm _ _
  · congr 1
    · rw [FK.add_comm]; congr 1 <;> exact FK.mul_comm _ _
    · rw [FK.add_comm]; congr 1 <;> exact FK.mul_comm _ _
  · congr 1
    · rw [FK.add_comm]; congr 1 <;> exact FK.mul_comm _ _
    · rw [FK.add_comm]; congr 1 <;> exact FK.mul_comm _ _
  · congr 1
    · rw [FK.add_comm]; congr 1 <;> exact FK.mul_comm _ _
    · congr 1 <;> exact FK.mul_comm _ _

/-- Auxiliary identity for degree-1 coordinates in associativity:
    `(u1*u2)*a3 + (u1*a2 + a1*u2)*u3 = u1*(u2*a3 + a2*u3) + a1*(u2*u3)`. -/
theorem assoc_deg1 {α : Type u} [F : MyField α] (u1 u2 u3 a1 a2 a3 : α) :
    F.add (F.mul (F.mul u1 u2) a3) (F.mul (F.add (F.mul u1 a2) (F.mul a1 u2)) u3) =
    F.add (F.mul u1 (F.add (F.mul u2 a3) (F.mul a2 u3))) (F.mul a1 (F.mul u2 u3)) := by
  rw [MyField.right_distrib, F.left_distrib, F.mul_assoc, F.mul_assoc, F.mul_assoc, F.add_assoc]

private theorem rearr9 {α : Type u} [F : MyField α] (t1 t2 t3 t4 t5 t6 t7 t8 t9 : α) :
    F.add (F.add t1 (F.add (F.add t2 t3) (F.add t4 t5))) (F.add (F.add t6 t7) (F.add t8 t9)) =
    F.add (F.add (F.add (F.add t1 t2) (F.add t6 t8)) t3) (F.add (F.add t7 t4) (F.add t9 t5)) := by
  have hL : F.add (F.add t1 (F.add (F.add t2 t3) (F.add t4 t5))) (F.add (F.add t6 t7) (F.add t8 t9)) =
            F.add (F.add (F.add t1 t2) t3) (F.add (F.add t6 t8) (F.add (F.add t4 t5) (F.add t7 t9))) := by
    rw [add4_comm t6 t7 t8 t9]
    rw [← F.add_assoc t1 (F.add t2 t3) (F.add t4 t5), ← F.add_assoc t1 t2 t3]
    rw [F.add_assoc (F.add (F.add t1 t2) t3) (F.add t4 t5)]
    congr 1
    rw [← F.add_assoc (F.add t4 t5) (F.add t6 t8) (F.add t7 t9),
        F.add_comm (F.add t4 t5) (F.add t6 t8),
        F.add_assoc (F.add t6 t8)]
  have hR : F.add (F.add (F.add (F.add t1 t2) (F.add t6 t8)) t3) (F.add (F.add t7 t4) (F.add t9 t5)) =
            F.add (F.add (F.add t1 t2) t3) (F.add (F.add t6 t8) (F.add (F.add t4 t5) (F.add t7 t9))) := by
    rw [F.add_assoc (F.add t1 t2) (F.add t6 t8) t3, F.add_comm (F.add t6 t8) t3,
        ← F.add_assoc (F.add t1 t2) t3 (F.add t6 t8), F.add_assoc (F.add (F.add t1 t2) t3)]
    congr 1
    congr 1
    rw [add4_comm t7 t4 t9 t5, F.add_comm (F.add t7 t9) (F.add t4 t5)]
  rw [hL, hR]

private theorem add8_comm {α : Type u} [F : MyField α] (a1 a2 b1 b2 c1 c2 d1 d2 : α) :
    F.add (F.add (F.add a1 a2) (F.add b1 b2)) (F.add (F.add c1 c2) (F.add d1 d2)) =
    F.add (F.add (F.add a1 b1) (F.add c1 d1)) (F.add (F.add a2 b2) (F.add c2 d2)) := by
  rw [add4_comm a1 a2 b1 b2, add4_comm c1 c2 d1 d2, add4_comm]

/-- Auxiliary identity for degree-2 symmetric bilinear coordinates in associativity. -/
theorem assoc_deg2_sym {α : Type u} [F : MyField α]
    (u1 u2 u3 e1 e2 e3 a1 a2 a3 b1 b2 b3 : α) :
    F.add
      (F.add (F.mul (F.mul u1 u2) e3)
             (F.mul (F.add (F.add (F.mul u1 e2) (F.mul e1 u2))
                           (F.add (F.mul a1 b2) (F.mul b1 a2))) u3))
      (F.add (F.mul (F.add (F.mul u1 a2) (F.mul a1 u2)) b3)
             (F.mul (F.add (F.mul u1 b2) (F.mul b1 u2)) a3)) =
    F.add
      (F.add (F.mul u1 (F.add (F.add (F.mul u2 e3) (F.mul e2 u3))
                              (F.add (F.mul a2 b3) (F.mul b2 a3))))
             (F.mul e1 (F.mul u2 u3)))
      (F.add (F.mul a1 (F.add (F.mul u2 b3) (F.mul b2 u3)))
             (F.mul b1 (F.add (F.mul u2 a3) (F.mul a2 u3)))) := by
  rw [MyField.right_distrib, MyField.right_distrib, MyField.right_distrib,
      MyField.right_distrib, MyField.right_distrib,
      F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib]
  simp only [F.mul_assoc]
  exact rearr9 _ _ _ _ _ _ _ _ _

/-- Auxiliary identity for degree-2 square-sum coordinates in associativity. -/
theorem assoc_deg2_sq {α : Type u} [F : MyField α]
    (u1 u2 u3 e1 e2 e3 a1 a2 a3 c1 c2 c3 : α) :
    F.add
      (F.add (F.mul (F.mul u1 u2) e3)
             (F.mul (F.add (F.add (F.mul u1 e2) (F.mul e1 u2))
                           (F.add (F.mul a1 a2) (F.mul c1 c2))) u3))
      (F.add (F.mul (F.add (F.mul u1 a2) (F.mul a1 u2)) a3)
             (F.mul (F.add (F.mul u1 c2) (F.mul c1 u2)) c3)) =
    F.add
      (F.add (F.mul u1 (F.add (F.add (F.mul u2 e3) (F.mul e2 u3))
                              (F.add (F.mul a2 a3) (F.mul c2 c3))))
             (F.mul e1 (F.mul u2 u3)))
      (F.add (F.mul a1 (F.add (F.mul u2 a3) (F.mul a2 u3)))
             (F.mul c1 (F.add (F.mul u2 c3) (F.mul c2 u3)))) := by
  rw [MyField.right_distrib, MyField.right_distrib, MyField.right_distrib,
      MyField.right_distrib, MyField.right_distrib,
      F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib]
  simp only [F.mul_assoc]
  exact rearr9 _ _ _ _ _ _ _ _ _

theorem mul_assoc (x y z : RElm K) : mul (mul x y) z = mul x (mul y z) := by
  cases x; cases y; cases z
  dsimp [mul]
  congr 1
  · exact FK.mul_assoc _ _ _
  · exact assoc_deg1 _ _ _ _ _ _
  · exact assoc_deg1 _ _ _ _ _ _
  · exact assoc_deg1 _ _ _ _ _ _
  · exact assoc_deg1 _ _ _ _ _ _
  · exact assoc_deg2_sq _ _ _ _ _ _ _ _ _ _ _ _
  · exact assoc_deg2_sym _ _ _ _ _ _ _ _ _ _ _ _
  · exact assoc_deg2_sym _ _ _ _ _ _ _ _ _ _ _ _
  · exact assoc_deg2_sq _ _ _ _ _ _ _ _ _ _ _ _

theorem one_mul (x : RElm K) : mul one x = x := by
  cases x
  dsimp [mul, one]
  simp only [FK.one_mul, MyField.zero_mul, MyField.add_zero, FK.zero_add]

theorem left_distrib (x y z : RElm K) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x; cases y; cases z
  dsimp [mul, add]
  congr 1
  · exact FK.left_distrib _ _ _
  · rw [FK.left_distrib, FK.left_distrib, add4_comm]
  · rw [FK.left_distrib, FK.left_distrib, add4_comm]
  · rw [FK.left_distrib, FK.left_distrib, add4_comm]
  · rw [FK.left_distrib, FK.left_distrib, add4_comm]
  · rw [FK.left_distrib, FK.left_distrib, FK.left_distrib, FK.left_distrib, add8_comm]
  · rw [FK.left_distrib, FK.left_distrib, FK.left_distrib, FK.left_distrib, add8_comm]
  · rw [FK.left_distrib, FK.left_distrib, FK.left_distrib, FK.left_distrib, add8_comm]
  · rw [FK.left_distrib, FK.left_distrib, FK.left_distrib, FK.left_distrib, add8_comm]

theorem right_distrib (x y z : RElm K) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem smul_mul (s : K) (x y : RElm K) : mul (smul s x) y = smul s (mul x y) := by
  cases x; cases y
  dsimp [mul, smul]
  simp only [FK.left_distrib, FK.mul_assoc]

theorem mul_smul_right (s : K) (x y : RElm K) : mul x (smul s y) = smul s (mul x y) := by
  rw [mul_comm, smul_mul, mul_comm]

end RElm

def SapirR (K : Type u) [FK : MyField K] : FiniteUnitalCommAssocAlg K where
  carrier := RElm K
  add := RElm.add
  zero := RElm.zero
  neg := RElm.neg
  smul := RElm.smul
  mul := RElm.mul
  add_assoc := fun x y z => by cases x; cases y; cases z; dsimp [RElm.add]; simp only [FK.add_assoc]
  add_comm := fun x y => by cases x; cases y; dsimp [RElm.add]; simp only [FK.add_comm]
  zero_add := fun x => by cases x; dsimp [RElm.add, RElm.zero]; simp only [FK.zero_add]
  add_left_neg := fun x => by cases x; dsimp [RElm.add, RElm.neg, RElm.zero]; simp only [FK.add_left_neg]
  smul_add := fun c x y => by cases x; cases y; dsimp [RElm.smul, RElm.add]; simp only [FK.left_distrib]
  add_smul := fun c d x => by cases x; dsimp [RElm.smul, RElm.add]; simp only [MyField.right_distrib]
  mul_smul := fun c d x => by cases x; dsimp [RElm.smul]; simp only [FK.mul_assoc]
  one_smul := fun x => by cases x; dsimp [RElm.smul]; simp only [FK.one_mul]
  left_distrib := RElm.left_distrib
  right_distrib := RElm.right_distrib
  smul_mul := RElm.smul_mul
  mul_smul_right := RElm.mul_smul_right
  one := RElm.one
  mul_comm := RElm.mul_comm
  mul_assoc := RElm.mul_assoc
  one_mul := RElm.one_mul
  dim := 9
  toVec := RElm.toVec
  ofVec := RElm.ofVec
  toVec_ofVec := fun v => by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  ofVec_toVec := fun x => by cases x; rfl
  toVec_add := fun x y ⟨i, hi⟩ => by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl
  toVec_smul := fun c x ⟨i, hi⟩ => by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ => rfl

/-! ## Section 5: The 6-Dimensional Witness Algebra `WitnessA K` over `K(t)` -/

/-- Elements of `WitnessA K` over `F = RatFunc K`, representing
    `u*1 + a*ã + c*c̃ + d*d̃ + e*ẽ + f*f̃₂`. -/
structure WElm (F : Type u) where
  u : F
  a : F
  c : F
  d : F
  e : F
  f : F

namespace WElm

variable {K : Type u} [FK : MyField K]

abbrev RF (K : Type u) [MyField K] := RatFunc K

def zero : WElm (RF K) :=
  ⟨RatFunc.zero, RatFunc.zero, RatFunc.zero, RatFunc.zero, RatFunc.zero, RatFunc.zero⟩

def one : WElm (RF K) :=
  ⟨RatFunc.one, RatFunc.zero, RatFunc.zero, RatFunc.zero, RatFunc.zero, RatFunc.zero⟩

def add (x y : WElm (RF K)) : WElm (RF K) :=
  ⟨RatFunc.add x.u y.u, RatFunc.add x.a y.a, RatFunc.add x.c y.c,
   RatFunc.add x.d y.d, RatFunc.add x.e y.e, RatFunc.add x.f y.f⟩

def neg (x : WElm (RF K)) : WElm (RF K) :=
  ⟨RatFunc.neg x.u, RatFunc.neg x.a, RatFunc.neg x.c,
   RatFunc.neg x.d, RatFunc.neg x.e, RatFunc.neg x.f⟩

def smul (s : RF K) (x : WElm (RF K)) : WElm (RF K) :=
  ⟨RatFunc.mul s x.u, RatFunc.mul s x.a, RatFunc.mul s x.c,
   RatFunc.mul s x.d, RatFunc.mul s x.e, RatFunc.mul s x.f⟩

/-- Multiplication on `WitnessA K`:
    `1` is the unit; `ã^2 = ẽ`, `c̃^2 = ẽ`, `c̃*d̃ = d̃*c̃ = f̃₂`, `d̃^2 = t^2 * ẽ`;
    all other products of non-unit basis elements vanish. -/
def mul (x y : WElm (RF K)) : WElm (RF K) :=
  let t2 := RatFunc.mul RatFunc.varT RatFunc.varT
  ⟨RatFunc.mul x.u y.u,
   RatFunc.add (RatFunc.mul x.u y.a) (RatFunc.mul x.a y.u),
   RatFunc.add (RatFunc.mul x.u y.c) (RatFunc.mul x.c y.u),
   RatFunc.add (RatFunc.mul x.u y.d) (RatFunc.mul x.d y.u),
   RatFunc.add (RatFunc.add (RatFunc.mul x.u y.e) (RatFunc.mul x.e y.u))
               (RatFunc.add (RatFunc.add (RatFunc.mul x.a y.a) (RatFunc.mul x.c y.c))
                            (RatFunc.mul t2 (RatFunc.mul x.d y.d))),
   RatFunc.add (RatFunc.add (RatFunc.mul x.u y.f) (RatFunc.mul x.f y.u))
               (RatFunc.add (RatFunc.mul x.c y.d) (RatFunc.mul x.d y.c))⟩

def toVec (x : WElm (RF K)) : Fin 6 → RF K
  | ⟨0, _⟩ => x.u
  | ⟨1, _⟩ => x.a
  | ⟨2, _⟩ => x.c
  | ⟨3, _⟩ => x.d
  | ⟨4, _⟩ => x.e
  | ⟨5, _⟩ => x.f

def ofVec (v : Fin 6 → RF K) : WElm (RF K) :=
  ⟨v ⟨0, by decide⟩, v ⟨1, by decide⟩, v ⟨2, by decide⟩,
   v ⟨3, by decide⟩, v ⟨4, by decide⟩, v ⟨5, by decide⟩⟩

private theorem add4_comm {α : Type u} [F : MyField α] (p q r s : α) :
    F.add (F.add p q) (F.add r s) = F.add (F.add p r) (F.add q s) := by
  rw [F.add_assoc, ← F.add_assoc q r s, F.add_comm q r, F.add_assoc r q s, ← F.add_assoc]

theorem mul_comm (x y : WElm (RF K)) : mul x y = mul y x := by
  cases x; cases y
  dsimp [mul]
  congr 1
  · exact RatFunc.mul_comm _ _
  · rw [RatFunc.add_comm]; congr 1 <;> exact RatFunc.mul_comm _ _
  · rw [RatFunc.add_comm]; congr 1 <;> exact RatFunc.mul_comm _ _
  · rw [RatFunc.add_comm]; congr 1 <;> exact RatFunc.mul_comm _ _
  · congr 1
    · rw [RatFunc.add_comm]; congr 1 <;> exact RatFunc.mul_comm _ _
    · congr 1
      · congr 1 <;> exact RatFunc.mul_comm _ _
      · congr 1; exact RatFunc.mul_comm _ _
  · congr 1
    · rw [RatFunc.add_comm]; congr 1 <;> exact RatFunc.mul_comm _ _
    · rw [RatFunc.add_comm]; congr 1 <;> exact RatFunc.mul_comm _ _

theorem radd4 (p q r s : RF K) :
    RatFunc.add (RatFunc.add p q) (RatFunc.add r s) =
    RatFunc.add (RatFunc.add p r) (RatFunc.add q s) :=
  add4_comm (α := RF K) p q r s

private theorem radd8 (a1 a2 b1 b2 c1 c2 d1 d2 : RF K) :
    RatFunc.add (RatFunc.add (RatFunc.add a1 a2) (RatFunc.add b1 b2))
                (RatFunc.add (RatFunc.add c1 c2) (RatFunc.add d1 d2)) =
    RatFunc.add (RatFunc.add (RatFunc.add a1 b1) (RatFunc.add c1 d1))
                (RatFunc.add (RatFunc.add a2 b2) (RatFunc.add c2 d2)) := by
  rw [radd4 a1 a2 b1 b2, radd4 c1 c2 d1 d2, radd4]

private theorem radd10 (a1 a2 b1 b2 c1 c2 d1 d2 e1 e2 : RF K) :
    RatFunc.add (RatFunc.add (RatFunc.add a1 a2) (RatFunc.add b1 b2))
                (RatFunc.add (RatFunc.add (RatFunc.add c1 c2) (RatFunc.add d1 d2)) (RatFunc.add e1 e2)) =
    RatFunc.add (RatFunc.add (RatFunc.add a1 b1) (RatFunc.add (RatFunc.add c1 d1) e1))
                (RatFunc.add (RatFunc.add a2 b2) (RatFunc.add (RatFunc.add c2 d2) e2)) := by
  rw [radd4 a1 a2 b1 b2, radd4 c1 c2 d1 d2, radd4 (RatFunc.add c1 d1) (RatFunc.add c2 d2) e1 e2, radd4]

private theorem split6_L {α : Type u} [F : MyField α] (P Q R S T U : α) :
    F.add (F.add P (F.add Q (F.add R S))) (F.add T U) =
    F.add (F.add (F.add P (F.add Q R)) T) (F.add S U) := by
  rw [← F.add_assoc Q R S, ← F.add_assoc P (F.add Q R) S]
  exact add4_comm (F.add P (F.add Q R)) S T U

private theorem split6_R {α : Type u} [F : MyField α] (P Q R S T U : α) :
    F.add (F.add (F.add P (F.add Q R)) S) (F.add T U) =
    F.add (F.add (F.add (F.add P Q) S) T) (F.add R U) := by
  rw [← F.add_assoc P Q R, F.add_assoc (F.add P Q) R S, F.add_comm R S,
      ← F.add_assoc (F.add P Q) S R]
  exact add4_comm (F.add (F.add P Q) S) R T U

/-- Auxiliary associativity lemma for the `e`-coordinate of `WitnessA K`. -/
private theorem assoc_deg2_e {α : Type u} [F : MyField α] (t2 : α)
    (u1 u2 u3 e1 e2 e3 a1 a2 a3 c1 c2 c3 d1 d2 d3 : α) :
    F.add
      (F.add (F.mul (F.mul u1 u2) e3)
             (F.mul (F.add (F.add (F.mul u1 e2) (F.mul e1 u2))
                           (F.add (F.add (F.mul a1 a2) (F.mul c1 c2)) (F.mul t2 (F.mul d1 d2)))) u3))
      (F.add (F.add (F.mul (F.add (F.mul u1 a2) (F.mul a1 u2)) a3)
                    (F.mul (F.add (F.mul u1 c2) (F.mul c1 u2)) c3))
             (F.mul t2 (F.mul (F.add (F.mul u1 d2) (F.mul d1 u2)) d3))) =
    F.add
      (F.add (F.mul u1 (F.add (F.add (F.mul u2 e3) (F.mul e2 u3))
                              (F.add (F.add (F.mul a2 a3) (F.mul c2 c3)) (F.mul t2 (F.mul d2 d3)))))
             (F.mul e1 (F.mul u2 u3)))
      (F.add (F.add (F.mul a1 (F.add (F.mul u2 a3) (F.mul a2 u3)))
                    (F.mul c1 (F.add (F.mul u2 c3) (F.mul c2 u3))))
             (F.mul t2 (F.mul d1 (F.add (F.mul u2 d3) (F.mul d2 u3))))) := by
  have hL_split :
      F.add
        (F.add (F.mul (F.mul u1 u2) e3)
               (F.mul (F.add (F.add (F.mul u1 e2) (F.mul e1 u2))
                             (F.add (F.add (F.mul a1 a2) (F.mul c1 c2)) (F.mul t2 (F.mul d1 d2)))) u3))
        (F.add (F.add (F.mul (F.add (F.mul u1 a2) (F.mul a1 u2)) a3)
                      (F.mul (F.add (F.mul u1 c2) (F.mul c1 u2)) c3))
               (F.mul t2 (F.mul (F.add (F.mul u1 d2) (F.mul d1 u2)) d3))) =
      F.add
        (F.add
          (F.add (F.mul (F.mul u1 u2) e3)
                 (F.mul (F.add (F.add (F.mul u1 e2) (F.mul e1 u2))
                               (F.add (F.mul a1 a2) (F.mul c1 c2))) u3))
          (F.add (F.mul (F.add (F.mul u1 a2) (F.mul a1 u2)) a3)
                 (F.mul (F.add (F.mul u1 c2) (F.mul c1 u2)) c3)))
        (F.mul t2 (F.add (F.mul (F.mul d1 d2) u3) (F.mul (F.add (F.mul u1 d2) (F.mul d1 u2)) d3))) := by
    rw [MyField.right_distrib (F.add (F.mul u1 e2) (F.mul e1 u2)),
        MyField.right_distrib (F.add (F.mul a1 a2) (F.mul c1 c2)),
        F.left_distrib t2,
        F.mul_assoc t2 (F.mul d1 d2) u3,
        MyField.right_distrib (F.add (F.mul u1 e2) (F.mul e1 u2)) (F.add (F.mul a1 a2) (F.mul c1 c2))]
    exact split6_L _ _ _ _ _ _
  have hR_split :
      F.add
        (F.add (F.mul u1 (F.add (F.add (F.mul u2 e3) (F.mul e2 u3))
                                (F.add (F.add (F.mul a2 a3) (F.mul c2 c3)) (F.mul t2 (F.mul d2 d3)))))
               (F.mul e1 (F.mul u2 u3)))
        (F.add (F.add (F.mul a1 (F.add (F.mul u2 a3) (F.mul a2 u3)))
                      (F.mul c1 (F.add (F.mul u2 c3) (F.mul c2 u3))))
               (F.mul t2 (F.mul d1 (F.add (F.mul u2 d3) (F.mul d2 u3))))) =
      F.add
        (F.add
          (F.add (F.mul u1 (F.add (F.add (F.mul u2 e3) (F.mul e2 u3))
                                  (F.add (F.mul a2 a3) (F.mul c2 c3))))
                 (F.mul e1 (F.mul u2 u3)))
          (F.add (F.mul a1 (F.add (F.mul u2 a3) (F.mul a2 u3)))
                 (F.mul c1 (F.add (F.mul u2 c3) (F.mul c2 u3)))))
        (F.mul t2 (F.add (F.mul u1 (F.mul d2 d3)) (F.mul d1 (F.add (F.mul u2 d3) (F.mul d2 u3))))) := by
    rw [F.left_distrib u1 (F.add (F.mul u2 e3) (F.mul e2 u3)),
        F.left_distrib u1 (F.add (F.mul a2 a3) (F.mul c2 c3)),
        F.left_distrib t2,
        ← F.mul_assoc u1 t2 (F.mul d2 d3), F.mul_comm u1 t2, F.mul_assoc t2 u1 (F.mul d2 d3),
        F.left_distrib u1 (F.add (F.mul u2 e3) (F.mul e2 u3)) (F.add (F.mul a2 a3) (F.mul c2 c3))]
    exact split6_R _ _ _ _ _ _
  rw [hL_split, hR_split]
  congr 1
  · exact RElm.assoc_deg2_sq u1 u2 u3 e1 e2 e3 a1 a2 a3 c1 c2 c3
  · congr 1
    rw [MyField.right_distrib, F.left_distrib, F.mul_assoc, F.mul_assoc, F.mul_assoc]
    rw [F.add_comm (F.mul d1 (F.mul d2 u3)), F.add_assoc]

theorem mul_assoc (x y z : WElm (RF K)) : mul (mul x y) z = mul x (mul y z) := by
  cases x; cases y; cases z
  dsimp [mul]
  congr 1
  · exact RatFunc.mul_assoc _ _ _
  · exact RElm.assoc_deg1 (α := RF K) _ _ _ _ _ _
  · exact RElm.assoc_deg1 (α := RF K) _ _ _ _ _ _
  · exact RElm.assoc_deg1 (α := RF K) _ _ _ _ _ _
  · exact assoc_deg2_e (α := RF K) (RatFunc.mul RatFunc.varT RatFunc.varT) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · exact RElm.assoc_deg2_sym (α := RF K) _ _ _ _ _ _ _ _ _ _ _ _

theorem one_mul (x : WElm (RF K)) : mul one x = x := by
  cases x
  dsimp [mul, one]
  simp only [RatFunc.one_mul, show ∀ z : RF K, RatFunc.mul RatFunc.zero z = RatFunc.zero from MyField.zero_mul,
             show ∀ z : RF K, RatFunc.mul z RatFunc.zero = RatFunc.zero from MyField.mul_zero,
             show ∀ z : RF K, RatFunc.add z RatFunc.zero = z from MyField.add_zero]

theorem left_distrib (x y z : WElm (RF K)) : mul x (add y z) = add (mul x y) (mul x z) := by
  cases x; cases y; cases z
  dsimp [mul, add]
  congr 1
  · exact RatFunc.left_distrib _ _ _
  · rw [RatFunc.left_distrib, RatFunc.left_distrib, radd4]
  · rw [RatFunc.left_distrib, RatFunc.left_distrib, radd4]
  · rw [RatFunc.left_distrib, RatFunc.left_distrib, radd4]
  · rw [RatFunc.left_distrib, RatFunc.left_distrib, RatFunc.left_distrib, RatFunc.left_distrib,
        RatFunc.left_distrib, RatFunc.left_distrib, radd10]
  · rw [RatFunc.left_distrib, RatFunc.left_distrib, RatFunc.left_distrib, RatFunc.left_distrib,
        radd8]

theorem right_distrib (x y z : WElm (RF K)) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem smul_mul (s : RF K) (x y : WElm (RF K)) : mul (smul s x) y = smul s (mul x y) := by
  cases x; cases y
  dsimp [mul, smul]
  congr 1
  · exact RatFunc.mul_assoc _ _ _
  · rw [RatFunc.left_distrib, RatFunc.mul_assoc, RatFunc.mul_assoc]
  · rw [RatFunc.left_distrib, RatFunc.mul_assoc, RatFunc.mul_assoc]
  · rw [RatFunc.left_distrib, RatFunc.mul_assoc, RatFunc.mul_assoc]
  · rw [RatFunc.left_distrib, RatFunc.left_distrib, RatFunc.left_distrib, RatFunc.left_distrib,
        RatFunc.mul_assoc, RatFunc.mul_assoc, RatFunc.mul_assoc, RatFunc.mul_assoc]
    congr 1; congr 1
    rw [← RatFunc.mul_assoc s, RatFunc.mul_comm s (RatFunc.mul RatFunc.varT RatFunc.varT),
        RatFunc.mul_assoc (RatFunc.mul RatFunc.varT RatFunc.varT), RatFunc.mul_assoc s]
  · rw [RatFunc.left_distrib, RatFunc.left_distrib, RatFunc.left_distrib,
        RatFunc.mul_assoc, RatFunc.mul_assoc, RatFunc.mul_assoc, RatFunc.mul_assoc]

theorem mul_smul_right (s : RF K) (x y : WElm (RF K)) : mul x (smul s y) = smul s (mul x y) := by
  rw [mul_comm, smul_mul, mul_comm]

end WElm

noncomputable def WitnessA (K : Type u) [FK : MyField K] : FiniteUnitalCommAssocAlg (RatFunc K) where
  carrier := WElm (RatFunc K)
  add := WElm.add
  zero := WElm.zero
  neg := WElm.neg
  smul := WElm.smul
  mul := WElm.mul
  add_assoc := fun x y z => by cases x; cases y; cases z; dsimp [WElm.add]; simp only [RatFunc.add_assoc]
  add_comm := fun x y => by cases x; cases y; dsimp [WElm.add]; simp only [RatFunc.add_comm]
  zero_add := fun x => by cases x; dsimp [WElm.add, WElm.zero]; simp only [RatFunc.zero_add]
  add_left_neg := fun x => by cases x; dsimp [WElm.add, WElm.neg, WElm.zero]; simp only [RatFunc.add_left_neg]
  smul_add := fun c x y => by cases x; cases y; dsimp [WElm.smul, WElm.add]; simp only [RatFunc.left_distrib]
  add_smul := fun c d x => by
    cases x; dsimp [WElm.smul, WElm.add]
    congr 1 <;> exact MyField.right_distrib (K := RatFunc K) c d _
  mul_smul := fun c d x => by
    cases x; dsimp [WElm.smul]
    congr 1 <;> exact RatFunc.mul_assoc c d _
  one_smul := fun x => by
    cases x; dsimp [WElm.smul]
    congr 1 <;> exact RatFunc.one_mul _
  left_distrib := WElm.left_distrib
  right_distrib := WElm.right_distrib
  smul_mul := WElm.smul_mul
  mul_smul_right := WElm.mul_smul_right
  one := WElm.one
  mul_comm := WElm.mul_comm
  mul_assoc := WElm.mul_assoc
  one_mul := WElm.one_mul
  dim := 6
  toVec := WElm.toVec
  ofVec := WElm.ofVec
  toVec_ofVec := fun v => by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  ofVec_toVec := fun x => by cases x; rfl
  toVec_add := fun x y ⟨i, hi⟩ => by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
  toVec_smul := fun c x ⟨i, hi⟩ => by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

/-! ## Section 6: The Two Embeddings `phi1` and `phi2` of `SapirR K` into `WitnessA K` -/

section Embeddings

variable {K : Type u} [FK : MyField K]

def phi1Fun (x : RElm K) : WElm (RatFunc K) :=
  let t := RatFunc.varT (K := K)
  let t2 := RatFunc.mul t t
  ⟨RatFunc.ofK x.u,
   RatFunc.add (RatFunc.ofK x.a) (RatFunc.mul (RatFunc.ofK x.b) t),
   RatFunc.ofK x.c,
   RatFunc.ofK x.d,
   RatFunc.add (RatFunc.add (RatFunc.ofK x.e) (RatFunc.mul (RatFunc.ofK x.f1) t))
               (RatFunc.mul (RatFunc.ofK x.g) t2),
   RatFunc.ofK x.f2⟩

private theorem rearr12 {K : Type u} [MyField K]
    (s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s12 : RatFunc K) :
    RatFunc.add
      (RatFunc.add (RatFunc.add (RatFunc.add s1 s2) (RatFunc.add s3 s4))
                   (RatFunc.add (RatFunc.add s5 s6) (RatFunc.add s7 s8)))
      (RatFunc.add (RatFunc.add s9 s10) (RatFunc.add s11 s12)) =
    RatFunc.add
      (RatFunc.add (RatFunc.add (RatFunc.add s1 s5) s9)
                   (RatFunc.add (RatFunc.add s2 s6) s10))
      (RatFunc.add (RatFunc.add (RatFunc.add (RatFunc.add s3 s7) (RatFunc.add s8 s11)) s4) s12) := by
  have hL :
      RatFunc.add
        (RatFunc.add (RatFunc.add (RatFunc.add s1 s2) (RatFunc.add s3 s4))
                     (RatFunc.add (RatFunc.add s5 s6) (RatFunc.add s7 s8)))
        (RatFunc.add (RatFunc.add s9 s10) (RatFunc.add s11 s12)) =
      RatFunc.add
        (RatFunc.add (RatFunc.add (RatFunc.add s1 s2) (RatFunc.add s5 s6)) (RatFunc.add s9 s10))
        (RatFunc.add (RatFunc.add (RatFunc.add s3 s4) (RatFunc.add s7 s8)) (RatFunc.add s11 s12)) := by
    rw [WElm.radd4 (RatFunc.add s1 s2) (RatFunc.add s3 s4) (RatFunc.add s5 s6) (RatFunc.add s7 s8)]
    exact WElm.radd4 _ _ _ _
  have hR :
      RatFunc.add
        (RatFunc.add (RatFunc.add (RatFunc.add s1 s5) s9)
                     (RatFunc.add (RatFunc.add s2 s6) s10))
        (RatFunc.add (RatFunc.add (RatFunc.add (RatFunc.add s3 s7) (RatFunc.add s8 s11)) s4) s12) =
      RatFunc.add
        (RatFunc.add (RatFunc.add (RatFunc.add s1 s2) (RatFunc.add s5 s6)) (RatFunc.add s9 s10))
        (RatFunc.add (RatFunc.add (RatFunc.add s3 s4) (RatFunc.add s7 s8)) (RatFunc.add s11 s12)) := by
    congr 1
    · rw [WElm.radd4 (RatFunc.add s1 s5) s9 (RatFunc.add s2 s6) s10]
      congr 1
      exact WElm.radd4 s1 s5 s2 s6
    · rw [RatFunc.add_assoc (RatFunc.add (RatFunc.add s3 s7) (RatFunc.add s8 s11)) s4 s12]
      rw [WElm.radd4 (RatFunc.add s3 s7) (RatFunc.add s8 s11) s4 s12]
      rw [RatFunc.add_assoc s3 s7 s4, RatFunc.add_comm s7 s4, ← RatFunc.add_assoc s3 s4 s7]
      rw [RatFunc.add_assoc s8 s11 s12]
      rw [RatFunc.add_assoc (RatFunc.add s3 s4) s7 (RatFunc.add s8 (RatFunc.add s11 s12))]
      rw [← RatFunc.add_assoc s7 s8 (RatFunc.add s11 s12)]
      rw [← RatFunc.add_assoc (RatFunc.add s3 s4) (RatFunc.add s7 s8) (RatFunc.add s11 s12)]
  rw [hL, hR]

theorem phi1_map_add (x y : RElm K) :
    phi1Fun (RElm.add x y) = WElm.add (phi1Fun x) (phi1Fun y) := by
  cases x; cases y
  dsimp [phi1Fun, RElm.add, WElm.add]
  have hadd : ∀ p q : K, RatFunc.ofK (FK.add p q) = RatFunc.add (RatFunc.ofK p) (RatFunc.ofK q) :=
    (RatFunc.fieldExt (K := K)).map_add
  have hrd : ∀ p q r : RatFunc K, RatFunc.mul (RatFunc.add p q) r = RatFunc.add (RatFunc.mul p r) (RatFunc.mul q r) :=
    MyField.right_distrib
  simp only [hadd, hrd]
  congr 1
  · exact WElm.radd4 _ _ _ _
  · rw [WElm.radd4 (RatFunc.ofK _) (RatFunc.ofK _) _ _, WElm.radd4]

theorem phi1_map_smul (s : K) (x : RElm K) :
    phi1Fun (RElm.smul s x) = WElm.smul (RatFunc.ofK s) (phi1Fun x) := by
  cases x
  dsimp [phi1Fun, RElm.smul, WElm.smul]
  have hmul : ∀ p q : K, RatFunc.ofK (FK.mul p q) = RatFunc.mul (RatFunc.ofK p) (RatFunc.ofK q) :=
    (RatFunc.fieldExt (K := K)).map_mul
  simp only [hmul, RatFunc.left_distrib, RatFunc.mul_assoc]

theorem phi1_map_mul (x y : RElm K) :
    phi1Fun (RElm.mul x y) = WElm.mul (phi1Fun x) (phi1Fun y) := by
  cases x; cases y
  dsimp [phi1Fun, RElm.mul, WElm.mul]
  have hadd : ∀ p q : K, RatFunc.ofK (FK.add p q) = RatFunc.add (RatFunc.ofK p) (RatFunc.ofK q) :=
    (RatFunc.fieldExt (K := K)).map_add
  have hmul : ∀ p q : K, RatFunc.ofK (FK.mul p q) = RatFunc.mul (RatFunc.ofK p) (RatFunc.ofK q) :=
    (RatFunc.fieldExt (K := K)).map_mul
  have hrd : ∀ p q r : RatFunc K, RatFunc.mul (RatFunc.add p q) r = RatFunc.add (RatFunc.mul p r) (RatFunc.mul q r) :=
    MyField.right_distrib
  simp only [hadd, hmul, hrd, RatFunc.left_distrib]
  congr 1
  · simp only [RatFunc.mul_assoc]
    rw [WElm.radd4]
    congr 1; congr 1
    rw [RatFunc.mul_comm _ RatFunc.varT, ← RatFunc.mul_assoc]
  · rename_i u1 a1 b1 c1 d1 e1 f11 f21 g1 u2 a2 b2 c2 d2 e2 f12 f22 g2
    simp only [RatFunc.mul_assoc]
    have hcomm_t : ∀ p q : RatFunc K, RatFunc.mul p (RatFunc.mul RatFunc.varT q) = RatFunc.mul p (RatFunc.mul q RatFunc.varT) := by
      intro p q; rw [RatFunc.mul_comm RatFunc.varT q]
    have hcomm_t2 : ∀ p q : RatFunc K, RatFunc.mul p (RatFunc.mul (RatFunc.mul RatFunc.varT RatFunc.varT) q) =
        RatFunc.mul p (RatFunc.mul q (RatFunc.mul RatFunc.varT RatFunc.varT)) := by
      intro p q; rw [RatFunc.mul_comm (RatFunc.mul RatFunc.varT RatFunc.varT) q]
    have h1 : RatFunc.mul (RatFunc.ofK f11) (RatFunc.mul RatFunc.varT (RatFunc.ofK u2)) =
              RatFunc.mul (RatFunc.ofK f11) (RatFunc.mul (RatFunc.ofK u2) RatFunc.varT) := hcomm_t _ _
    have h2 : RatFunc.mul (RatFunc.ofK g1) (RatFunc.mul RatFunc.varT (RatFunc.mul RatFunc.varT (RatFunc.ofK u2))) =
              RatFunc.mul (RatFunc.ofK g1) (RatFunc.mul (RatFunc.ofK u2) (RatFunc.mul RatFunc.varT RatFunc.varT)) := by
      rw [← RatFunc.mul_assoc RatFunc.varT RatFunc.varT]; exact hcomm_t2 _ _
    have h3 : RatFunc.mul (RatFunc.ofK b1) (RatFunc.mul RatFunc.varT (RatFunc.ofK a2)) =
              RatFunc.mul (RatFunc.ofK b1) (RatFunc.mul (RatFunc.ofK a2) RatFunc.varT) := hcomm_t _ _
    have h4 : RatFunc.mul (RatFunc.ofK b1) (RatFunc.mul RatFunc.varT (RatFunc.mul (RatFunc.ofK b2) RatFunc.varT)) =
              RatFunc.mul (RatFunc.ofK b1) (RatFunc.mul (RatFunc.ofK b2) (RatFunc.mul RatFunc.varT RatFunc.varT)) := by
      rw [← RatFunc.mul_assoc RatFunc.varT, RatFunc.mul_comm RatFunc.varT (RatFunc.ofK b2), RatFunc.mul_assoc (RatFunc.ofK b2)]
    have h5 : RatFunc.mul RatFunc.varT (RatFunc.mul RatFunc.varT (RatFunc.mul (RatFunc.ofK d1) (RatFunc.ofK d2))) =
              RatFunc.mul (RatFunc.ofK d1) (RatFunc.mul (RatFunc.ofK d2) (RatFunc.mul RatFunc.varT RatFunc.varT)) := by
      rw [← RatFunc.mul_assoc RatFunc.varT RatFunc.varT, RatFunc.mul_comm (RatFunc.mul RatFunc.varT RatFunc.varT), RatFunc.mul_assoc]
    rw [h1, h2, h3, h4, h5]
    exact rearr12 _ _ _ _ _ _ _ _ _ _ _ _

theorem phi1_injective : ∀ x y : RElm K, phi1Fun x = phi1Fun y → x = y := by
  intro x y h
  -- Subtract: phi1Fun (x - y) = 0
  have h0 : phi1Fun (RElm.add x (RElm.neg y)) = WElm.zero := by
    rw [phi1_map_add]
    have hneg : phi1Fun (RElm.neg y) = WElm.neg (phi1Fun y) := by
      have h1 : WElm.add (phi1Fun y) (phi1Fun (RElm.neg y)) = WElm.zero := by
        rw [← phi1_map_add]
        have hz : RElm.add y (RElm.neg y) = RElm.zero := (SapirR K).toAlg.add_right_neg y
        rw [hz]
        dsimp [phi1Fun, RElm.zero, WElm.zero]
        have hz0 : RatFunc.ofK (FK.zero) = RatFunc.zero := (RatFunc.fieldExt (K := K)).map_zero
        simp only [hz0, show ∀ z : RatFunc K, RatFunc.mul RatFunc.zero z = RatFunc.zero from MyField.zero_mul,
                   RatFunc.zero_add]
      exact ((WitnessA K).toAlg.neg_eq_of_add_eq_zero h1).symm
    rw [hneg, h]
    exact (WitnessA K).toAlg.add_right_neg (phi1Fun y)
  have hsub : ∀ p q : K, FK.add p (FK.neg q) = FK.zero → p = q := fun p q hpq =>
    MyField.eq_of_sub_eq_zero hpq
  have hinj := (RatFunc.fieldExt (K := K)).injective
  have hz0 : RatFunc.ofK (FK.zero) = RatFunc.zero := (RatFunc.fieldExt (K := K)).map_zero
  dsimp [phi1Fun, RElm.add, RElm.neg, WElm.zero] at h0
  injection h0 with hu ha hc hd he hf2
  have hu' : x.u = y.u := hsub _ _ (hinj _ _ (hu.trans hz0.symm))
  have hc' : x.c = y.c := hsub _ _ (hinj _ _ (hc.trans hz0.symm))
  have hd' : x.d = y.d := hsub _ _ (hinj _ _ (hd.trans hz0.symm))
  have hf2' : x.f2 = y.f2 := hsub _ _ (hinj _ _ (hf2.trans hz0.symm))
  have ⟨ha0, hb0⟩ := RatFunc.linIndep_1_t ha
  have ⟨he0, hf10, hg0⟩ := RatFunc.linIndep_1_t_t2 he
  have ha' : x.a = y.a := hsub _ _ ha0
  have hb' : x.b = y.b := hsub _ _ hb0
  have he' : x.e = y.e := hsub _ _ he0
  have hf1' : x.f1 = y.f1 := hsub _ _ hf10
  have hg' : x.g = y.g := hsub _ _ hg0
  cases x; cases y
  dsimp at hu' ha' hb' hc' hd' he' hf1' hf2' hg'
  subst hu' ha' hb' hc' hd' he' hf1' hf2' hg'
  rfl

noncomputable def phi1Emb (K : Type u) [FK : MyField K] :
    AlgEmb (RatFunc.fieldExt (K := K)) (SapirR K).toAlg (WitnessA K).toAlg where
  toFun := phi1Fun
  map_add := phi1_map_add
  map_smul := phi1_map_smul
  map_mul := phi1_map_mul
  injective := phi1_injective

theorem swap_map_add (x y : RElm K) : RElm.swap (RElm.add x y) = RElm.add (RElm.swap x) (RElm.swap y) := by
  cases x; cases y; rfl

theorem swap_map_smul (s : K) (x : RElm K) : RElm.swap (RElm.smul s x) = RElm.smul s (RElm.swap x) := by
  cases x; rfl

theorem swap_map_mul (x y : RElm K) : RElm.swap (RElm.mul x y) = RElm.mul (RElm.swap x) (RElm.swap y) := by
  cases x; cases y
  dsimp [RElm.swap, RElm.mul]
  congr 1
  · congr 1; exact FK.add_comm _ _
  · congr 1; exact FK.add_comm _ _

theorem swap_involutive {α : Type u} (x : RElm α) : RElm.swap (RElm.swap x) = x := by
  cases x; rfl

noncomputable def phi2Emb (K : Type u) [FK : MyField K] :
    AlgEmb (RatFunc.fieldExt (K := K)) (SapirR K).toAlg (WitnessA K).toAlg where
  toFun := fun x => phi1Fun (RElm.swap x)
  map_add := fun (x y : RElm K) => by
    change phi1Fun (RElm.swap (RElm.add x y)) = WElm.add (phi1Fun (RElm.swap x)) (phi1Fun (RElm.swap y))
    rw [swap_map_add, phi1_map_add]
  map_smul := fun c (x : RElm K) => by
    change phi1Fun (RElm.swap (RElm.smul c x)) = WElm.smul (RatFunc.ofK c) (phi1Fun (RElm.swap x))
    rw [swap_map_smul, phi1_map_smul]
  map_mul := fun (x y : RElm K) => by
    change phi1Fun (RElm.swap (RElm.mul x y)) = WElm.mul (phi1Fun (RElm.swap x)) (phi1Fun (RElm.swap y))
    rw [swap_map_mul, phi1_map_mul]
  injective := fun (x y : RElm K) h => by
    have hs := phi1_injective _ _ h
    have h2 := congrArg RElm.swap hs
    rw [swap_involutive, swap_involutive] at h2
    exact h2

/-- Under `phi1Emb`, the pair `{a, b}` is `K(t)`-linearly dependent in `WitnessA K`. -/
theorem phi1_dep_ab (K : Type u) [FK : MyField K] :
    LinDep (WitnessA K).toAlg (pairFam ((phi1Emb K).toFun RElm.eA) ((phi1Emb K).toFun RElm.eB)) := by
  rw [linDep_pair_iff]
  refine ⟨RatFunc.varT, RatFunc.neg RatFunc.one, Or.inr ?_, ?_⟩
  · intro h
    have h1 : RatFunc.neg (RatFunc.neg (RatFunc.one (K := K))) = RatFunc.neg (RatFunc.zero (K := K)) :=
      congrArg RatFunc.neg h
    rw [show RatFunc.neg (RatFunc.neg (RatFunc.one (K := K))) = RatFunc.one from MyField.neg_neg (K := RatFunc K) _,
        show RatFunc.neg (RatFunc.zero (K := K)) = RatFunc.zero from MyField.neg_zero (K := RatFunc K)] at h1
    exact RatFunc.zero_ne_one h1.symm
  · dsimp [phi1Emb, phi1Fun, RElm.eA, RElm.eB, WitnessA, WElm.add, WElm.smul, WElm.zero]
    have hz0 : RatFunc.ofK (FK.zero) = RatFunc.zero := (RatFunc.fieldExt (K := K)).map_zero
    have ho0 : RatFunc.ofK (FK.one) = RatFunc.one := (RatFunc.fieldExt (K := K)).map_one
    have hnm : ∀ z : RatFunc K, RatFunc.mul (RatFunc.neg RatFunc.one) z = RatFunc.neg z := fun z => by
      have h1 : RatFunc.mul (RatFunc.neg RatFunc.one) z = RatFunc.neg (RatFunc.mul RatFunc.one z) :=
        MyField.neg_mul (K := RatFunc K) RatFunc.one z
      rw [h1, RatFunc.one_mul]
    simp only [hz0, ho0, RatFunc.one_mul, RatFunc.zero_add, hnm,
               show ∀ z : RatFunc K, RatFunc.mul RatFunc.zero z = RatFunc.zero from MyField.zero_mul,
               show ∀ z : RatFunc K, RatFunc.mul z RatFunc.zero = RatFunc.zero from MyField.mul_zero,
               show ∀ z : RatFunc K, RatFunc.add z RatFunc.zero = z from MyField.add_zero,
               show ∀ z : RatFunc K, RatFunc.mul z RatFunc.one = z from MyField.mul_one,
               show ∀ z : RatFunc K, RatFunc.add z (RatFunc.neg z) = RatFunc.zero from MyField.add_right_neg]

/-- Under `phi2Emb`, the pair `{c, d}` is `K(t)`-linearly dependent in `WitnessA K`. -/
theorem phi2_dep_cd (K : Type u) [FK : MyField K] :
    LinDep (WitnessA K).toAlg (pairFam ((phi2Emb K).toFun RElm.eC) ((phi2Emb K).toFun RElm.eD)) := by
  -- Note: swap eC = eA and swap eD = eB!
  exact phi1_dep_ab K

end Embeddings

/-! ## Section 7: The Obstruction Theorem — No Simultaneous Linear Dependence -/

section Obstruction

variable {K F : Type u} [FK : MyField K] [FF : MyField F]

/-- Basic multiplication relations inside `SapirR K`. -/
theorem mul_eA_eA : RElm.mul (RElm.eA (K := K)) RElm.eA = RElm.eE := by
  dsimp [RElm.mul, RElm.eA, RElm.eE]
  simp only [MyField.zero_mul, MyField.mul_zero, FK.one_mul, FK.zero_add, MyField.add_zero]

theorem mul_eA_eB : RElm.mul (RElm.eA (K := K)) RElm.eB = RElm.eF1 := by
  dsimp [RElm.mul, RElm.eA, RElm.eB, RElm.eF1]
  simp only [MyField.zero_mul, MyField.mul_zero, FK.one_mul, FK.zero_add, MyField.add_zero]

theorem mul_eB_eB : RElm.mul (RElm.eB (K := K)) RElm.eB = RElm.eG := by
  dsimp [RElm.mul, RElm.eB, RElm.eG]
  simp only [MyField.zero_mul, MyField.mul_zero, FK.one_mul, FK.zero_add, MyField.add_zero]

theorem mul_eC_eC : RElm.mul (RElm.eC (K := K)) RElm.eC = RElm.eE := by
  dsimp [RElm.mul, RElm.eC, RElm.eE]
  simp only [MyField.zero_mul, MyField.mul_zero, FK.one_mul, FK.zero_add]

theorem mul_eC_eD : RElm.mul (RElm.eC (K := K)) RElm.eD = RElm.eF2 := by
  dsimp [RElm.mul, RElm.eC, RElm.eD, RElm.eF2]
  simp only [MyField.zero_mul, MyField.mul_zero, FK.one_mul, FK.zero_add, MyField.add_zero]

theorem mul_eD_eD : RElm.mul (RElm.eD (K := K)) RElm.eD = RElm.eG := by
  dsimp [RElm.mul, RElm.eD, RElm.eG]
  simp only [MyField.zero_mul, MyField.mul_zero, FK.one_mul, FK.zero_add]

theorem eA_ne_zero : (RElm.eA (K := K)) ≠ RElm.zero := by
  intro h; exact MyField.one_ne_zero (congrArg RElm.a h)

theorem eC_ne_zero : (RElm.eC (K := K)) ≠ RElm.zero := by
  intro h; exact MyField.one_ne_zero (congrArg RElm.c h)

theorem eE_ne_zero : (RElm.eE (K := K)) ≠ RElm.zero := by
  intro h; exact MyField.one_ne_zero (congrArg RElm.e h)

theorem eF1_ne_eF2 : (RElm.eF1 (K := K)) ≠ RElm.eF2 := by
  intro h; exact MyField.one_ne_zero (congrArg RElm.f1 h)

theorem eF1_add_eF2_ne_zero : RElm.add (RElm.eF1 (K := K)) RElm.eF2 ≠ RElm.zero := by
  intro h
  have h1 := congrArg RElm.f1 h
  dsimp [RElm.add, RElm.eF1, RElm.eF2, RElm.zero] at h1
  rw [MyField.add_zero] at h1
  exact MyField.one_ne_zero h1

/-- If `u ≠ 0` and `{u, v}` is linearly dependent in `A`, then `v = λ • u` for some `λ : F`. -/
theorem exists_scalar_of_linDep_pair (A : Alg F) {u v : A.carrier}
    (hu : u ≠ A.zero) (hdep : LinDep A (pairFam u v)) :
    ∃ lam : F, v = A.smul lam u := by
  rw [linDep_pair_iff] at hdep
  rcases hdep with ⟨α, β, hne, hsum⟩
  cases Classical.em (β = FF.zero) with
  | inl hβ =>
    subst hβ
    rw [A.zero_smul, A.add_zero] at hsum
    have hα : α = FF.zero := A.smul_eq_zero_iff hu hsum
    cases hne with
    | inl h1 => exact False.elim (h1 hα)
    | inr h2 => exact False.elim (h2 rfl)
  | inr hβ =>
    refine ⟨FF.neg (FF.mul (FF.inv β) α), ?_⟩
    have h1 := congrArg (A.smul (FF.inv β)) hsum
    rw [A.smul_add, ← A.mul_smul, ← A.mul_smul, MyField.inv_mul_cancel hβ, A.one_smul, A.smul_zero] at h1
    have h2 : A.neg (A.smul (FF.mul (FF.inv β) α) u) = v := A.neg_eq_of_add_eq_zero h1
    rw [← A.neg_smul] at h2
    exact h2.symm

/-- **Main Obstruction Theorem:** For EVERY field extension `F ⊇ K`, EVERY `F`-algebra `A`
    (no finite-dimensionality, associativity, commutativity, or unitality assumed!), and
    EVERY embedding `ι : SapirR K ↪ A`, the pairs `{ι(a), ι(b)}` and `{ι(c), ι(d)}` CANNOT
    both be `F`-linearly dependent in `A`. -/
theorem no_simultaneous_dependence (ext : FieldExt K F) (A : Alg F)
    (ι : AlgEmb ext (SapirR K).toAlg A) :
    ¬ (LinDep A (pairFam (ι.toFun RElm.eA) (ι.toFun RElm.eB)) ∧
       LinDep A (pairFam (ι.toFun RElm.eC) (ι.toFun RElm.eD))) := by
  rintro ⟨hdep1, hdep2⟩
  have hmul : ∀ x y : RElm K, ι.toFun (RElm.mul x y) = A.mul (ι.toFun x) (ι.toFun y) := ι.map_mul
  have hadd : ∀ x y : RElm K, ι.toFun (RElm.add x y) = A.add (ι.toFun x) (ι.toFun y) := ι.map_add
  have hιA : ι.toFun RElm.eA ≠ A.zero := fun h =>
    eA_ne_zero (ι.injective _ _ (h.trans ι.toAlgHom.map_zero.symm))
  have hιC : ι.toFun RElm.eC ≠ A.zero := fun h =>
    eC_ne_zero (ι.injective _ _ (h.trans ι.toAlgHom.map_zero.symm))
  have hιE : ι.toFun RElm.eE ≠ A.zero := fun h =>
    eE_ne_zero (ι.injective _ _ (h.trans ι.toAlgHom.map_zero.symm))
  rcases exists_scalar_of_linDep_pair A hιA hdep1 with ⟨lam, hB⟩
  rcases exists_scalar_of_linDep_pair A hιC hdep2 with ⟨mu, hD⟩
  -- Compute ι(f1), ι(g) from lam
  have hF1 : ι.toFun RElm.eF1 = A.smul lam (ι.toFun RElm.eE) := by
    calc ι.toFun RElm.eF1
        = ι.toFun (RElm.mul RElm.eA RElm.eB) := by rw [mul_eA_eB]
      _ = A.mul (ι.toFun RElm.eA) (ι.toFun RElm.eB) := hmul _ _
      _ = A.mul (ι.toFun RElm.eA) (A.smul lam (ι.toFun RElm.eA)) := by rw [hB]
      _ = A.smul lam (A.mul (ι.toFun RElm.eA) (ι.toFun RElm.eA)) := A.mul_smul_right _ _ _
      _ = A.smul lam (ι.toFun (RElm.mul RElm.eA RElm.eA)) := by rw [← hmul]
      _ = A.smul lam (ι.toFun RElm.eE) := by rw [mul_eA_eA]
  have hG1 : ι.toFun RElm.eG = A.smul (FF.mul lam lam) (ι.toFun RElm.eE) := by
    calc ι.toFun RElm.eG
        = ι.toFun (RElm.mul RElm.eB RElm.eB) := by rw [mul_eB_eB]
      _ = A.mul (ι.toFun RElm.eB) (ι.toFun RElm.eB) := hmul _ _
      _ = A.mul (A.smul lam (ι.toFun RElm.eA)) (A.smul lam (ι.toFun RElm.eA)) := by rw [hB]
      _ = A.smul lam (A.mul (ι.toFun RElm.eA) (A.smul lam (ι.toFun RElm.eA))) := A.smul_mul _ _ _
      _ = A.smul lam (A.smul lam (A.mul (ι.toFun RElm.eA) (ι.toFun RElm.eA))) := by rw [A.mul_smul_right]
      _ = A.smul (FF.mul lam lam) (ι.toFun (RElm.mul RElm.eA RElm.eA)) := by rw [← A.mul_smul, ← hmul]
      _ = A.smul (FF.mul lam lam) (ι.toFun RElm.eE) := by rw [mul_eA_eA]
  -- Compute ι(f2), ι(g) from mu
  have hF2 : ι.toFun RElm.eF2 = A.smul mu (ι.toFun RElm.eE) := by
    calc ι.toFun RElm.eF2
        = ι.toFun (RElm.mul RElm.eC RElm.eD) := by rw [mul_eC_eD]
      _ = A.mul (ι.toFun RElm.eC) (ι.toFun RElm.eD) := hmul _ _
      _ = A.mul (ι.toFun RElm.eC) (A.smul mu (ι.toFun RElm.eC)) := by rw [hD]
      _ = A.smul mu (A.mul (ι.toFun RElm.eC) (ι.toFun RElm.eC)) := A.mul_smul_right _ _ _
      _ = A.smul mu (ι.toFun (RElm.mul RElm.eC RElm.eC)) := by rw [← hmul]
      _ = A.smul mu (ι.toFun RElm.eE) := by rw [mul_eC_eC]
  have hG2 : ι.toFun RElm.eG = A.smul (FF.mul mu mu) (ι.toFun RElm.eE) := by
    calc ι.toFun RElm.eG
        = ι.toFun (RElm.mul RElm.eD RElm.eD) := by rw [mul_eD_eD]
      _ = A.mul (ι.toFun RElm.eD) (ι.toFun RElm.eD) := hmul _ _
      _ = A.mul (A.smul mu (ι.toFun RElm.eC)) (A.smul mu (ι.toFun RElm.eC)) := by rw [hD]
      _ = A.smul mu (A.mul (ι.toFun RElm.eC) (A.smul mu (ι.toFun RElm.eC))) := A.smul_mul _ _ _
      _ = A.smul mu (A.smul mu (A.mul (ι.toFun RElm.eC) (ι.toFun RElm.eC))) := by rw [A.mul_smul_right]
      _ = A.smul (FF.mul mu mu) (ι.toFun (RElm.mul RElm.eC RElm.eC)) := by rw [← A.mul_smul, ← hmul]
      _ = A.smul (FF.mul mu mu) (ι.toFun RElm.eE) := by rw [mul_eC_eC]
  -- Deduce lam^2 = mu^2
  have hsq_smul : A.smul (MyField.sub (FF.mul lam lam) (FF.mul mu mu)) (ι.toFun RElm.eE) = A.zero := by
    dsimp [MyField.sub]
    rw [A.add_smul, A.neg_smul, ← hG1, ← hG2, A.add_right_neg]
  have hsq : FF.mul lam lam = FF.mul mu mu :=
    MyField.eq_of_sub_eq_zero (A.smul_eq_zero_iff hιE hsq_smul)
  -- Case split: lam = mu or lam = -mu
  cases MyField.sq_eq_sq hsq with
  | inl heq =>
    -- Then ι(f1) = ι(f2), contradicting injectivity
    have h12 : ι.toFun RElm.eF1 = ι.toFun RElm.eF2 := by rw [hF1, hF2, heq]
    exact eF1_ne_eF2 (ι.injective _ _ h12)
  | inr hneg =>
    -- Then ι(f1 + f2) = 0, contradicting injectivity
    have hsum : ι.toFun (RElm.add RElm.eF1 RElm.eF2) = A.zero := by
      rw [hadd, hF1, hF2, hneg, ← A.add_smul, FF.add_left_neg, A.zero_smul]
    exact eF1_add_eF2_ne_zero (ι.injective _ _ (hsum.trans ι.toAlgHom.map_zero.symm))

end Obstruction

/-! ## Section 8: Main Theorems Resolving Dniester Notebook Problem 3.72 -/

/-- A finite family `v : Fin n → R.carrier` becomes linearly dependent upon some embedding
    of `R` into a finite-dimensional unital commutative associative algebra over some field
    extension of `K`. -/
def BecomesLinDep {K : Type u} [FK : MyField K] (R : Alg K) {n : Nat} (v : Fin n → R.carrier) : Prop :=
  ∃ (F : Type u) (_ : MyField F) (ext : FieldExt K F) (A : FiniteUnitalCommAssocAlg F)
    (ι : AlgEmb ext R A.toAlg), LinDep A.toAlg (fun i => ι.toFun (v i))

/-- **Main Theorem (Negative Resolution of Dniester Notebook Problem 3.72 over every field `K`):**
    For every field `K`, there exists a 9-dimensional unital commutative associative `K`-algebra
    `R` and two 2-element families `U1, U2 : Fin 2 → R` such that:
    1. `U1` becomes linearly dependent upon embedding `R` into a 6-dimensional unital commutative
       associative algebra over `K(t)`.
    2. `U2` becomes linearly dependent upon embedding `R` into a 6-dimensional unital commutative
       associative algebra over `K(t)`.
    3. No embedding of `R` into ANY algebra `A` over ANY field extension `F ⊇ K` makes both
       `U1` and `U2` linearly dependent simultaneously (disproving Sapir's weaker two-subset
       question).
    4. Consequently, there do not exist a field extension `F_R ⊇ K`, an `F_R`-algebra `A_R`,
       and an embedding `ι : R ↪ A_R` in which every finite family that becomes linearly
       dependent in some finite-dimensional algebra over some field extension of `K` is
       linearly dependent (disproving the main question of Problem 3.72). -/
theorem dniester_3_72_disproof (K : Type u) [FK : MyField K] :
    ∃ (R : FiniteUnitalCommAssocAlg K) (U1 U2 : Fin 2 → R.carrier),
      BecomesLinDep R.toAlg U1 ∧
      BecomesLinDep R.toAlg U2 ∧
      (∀ (F : Type u) [MyField F] (ext : FieldExt K F) (A : Alg F) (ι : AlgEmb ext R.toAlg A),
        ¬ (LinDep A (fun i => ι.toFun (U1 i)) ∧ LinDep A (fun i => ι.toFun (U2 i)))) ∧
      ¬ (∃ (F : Type u) (_ : MyField F) (ext : FieldExt K F) (A : Alg F) (ι : AlgEmb ext R.toAlg A),
          ∀ (n : Nat) (v : Fin n → R.carrier),
            BecomesLinDep R.toAlg v → LinDep A (fun i => ι.toFun (v i))) := by
  refine ⟨SapirR K, pairFam RElm.eA RElm.eB, pairFam RElm.eC RElm.eD, ?_, ?_, ?_, ?_⟩
  · -- U1 becomes linearly dependent in WitnessA K over RatFunc K
    refine ⟨RatFunc K, RatFunc.instMyField, RatFunc.fieldExt, WitnessA K, phi1Emb K, ?_⟩
    have hfun : (fun i => (phi1Emb K).toFun (pairFam RElm.eA RElm.eB i)) =
                pairFam ((phi1Emb K).toFun RElm.eA) ((phi1Emb K).toFun RElm.eB) := by
      funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ => rfl
    rw [hfun]
    exact phi1_dep_ab K
  · -- U2 becomes linearly dependent in WitnessA K over RatFunc K
    refine ⟨RatFunc K, RatFunc.instMyField, RatFunc.fieldExt, WitnessA K, phi2Emb K, ?_⟩
    have hfun : (fun i => (phi2Emb K).toFun (pairFam RElm.eC RElm.eD i)) =
                pairFam ((phi2Emb K).toFun RElm.eC) ((phi2Emb K).toFun RElm.eD) := by
      funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ => rfl
    rw [hfun]
    exact phi2_dep_cd K
  · -- No simultaneous linear dependence
    intro F _ ext A ι
    have hfun1 : (fun i => ι.toFun (pairFam RElm.eA RElm.eB i)) =
                 pairFam (ι.toFun RElm.eA) (ι.toFun RElm.eB) := by
      funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ => rfl
    have hfun2 : (fun i => ι.toFun (pairFam RElm.eC RElm.eD i)) =
                 pairFam (ι.toFun RElm.eC) (ι.toFun RElm.eD) := by
      funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ => rfl
    rw [hfun1, hfun2]
    exact no_simultaneous_dependence ext A ι
  · -- Negative answer to the universal algebra A_R question
    rintro ⟨F, hF, ext, A, ι, hall⟩
    have hU1 : BecomesLinDep (SapirR K).toAlg (pairFam RElm.eA RElm.eB) := by
      refine ⟨RatFunc K, RatFunc.instMyField, RatFunc.fieldExt, WitnessA K, phi1Emb K, ?_⟩
      have hfun : (fun i => (phi1Emb K).toFun (pairFam RElm.eA RElm.eB i)) =
                  pairFam ((phi1Emb K).toFun RElm.eA) ((phi1Emb K).toFun RElm.eB) := by
        funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ => rfl
      rw [hfun]
      exact phi1_dep_ab K
    have hU2 : BecomesLinDep (SapirR K).toAlg (pairFam RElm.eC RElm.eD) := by
      refine ⟨RatFunc K, RatFunc.instMyField, RatFunc.fieldExt, WitnessA K, phi2Emb K, ?_⟩
      have hfun : (fun i => (phi2Emb K).toFun (pairFam RElm.eC RElm.eD i)) =
                  pairFam ((phi2Emb K).toFun RElm.eC) ((phi2Emb K).toFun RElm.eD) := by
        funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ => rfl
      rw [hfun]
      exact phi2_dep_cd K
    have hd1 := hall 2 (pairFam RElm.eA RElm.eB) hU1
    have hd2 := hall 2 (pairFam RElm.eC RElm.eD) hU2
    have hfun1 : (fun i => ι.toFun (pairFam RElm.eA RElm.eB i)) =
                 pairFam (ι.toFun RElm.eA) (ι.toFun RElm.eB) := by
      funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ => rfl
    have hfun2 : (fun i => ι.toFun (pairFam RElm.eC RElm.eD i)) =
                 pairFam (ι.toFun RElm.eC) (ι.toFun RElm.eD) := by
      funext ⟨i, hi⟩; match i, hi with | 0, _ | 1, _ => rfl
    rw [hfun1] at hd1
    rw [hfun2] at hd2
    exact @no_simultaneous_dependence K F FK hF ext A ι ⟨hd1, hd2⟩

/-- Explicit specialization to fields of characteristic `0`, matching the exact hypothesis of
    Dniester Notebook Problem 3.72. -/
theorem dniester_3_72_char_zero (K : Type u) [FK : MyField K] (_hchar : MyField.CharZero K) :
    ∃ (R : FiniteUnitalCommAssocAlg K),
      ¬ (∃ (F : Type u) (_ : MyField F) (ext : FieldExt K F) (A : Alg F) (ι : AlgEmb ext R.toAlg A),
          ∀ (n : Nat) (v : Fin n → R.carrier),
            BecomesLinDep R.toAlg v → LinDep A (fun i => ι.toFun (v i))) := by
  rcases dniester_3_72_disproof K with ⟨R, _, _, _, _, _, hno⟩
  exact ⟨R, hno⟩

#print axioms dniester_3_72_disproof
#print axioms dniester_3_72_char_zero

end Dniester372
