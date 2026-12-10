/-
  Formal resolution of Problem 3.105 from the Dniester Notebook (4th ed., 1993):
  (I. P. Shestakov) "Is it true that every nilpotent (not necessarily associative)
  algebra is representable (that is, embeddable in a finite dimensional algebra
  over some extension of the ground field)?"

  Answer: NO.
  Over every field F, there exists a commutative, associative, nilpotent F-algebra A
  of index 3 (satisfying (a * b) * c = 0 and a * (b * c) = 0 for all a, b, c in A)
  that cannot be embedded into any finite-dimensional (not necessarily associative)
  algebra B over any field extension K of F.

  Standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace Dniester3105

/-! ## 1. Algebraic Structures (from first principles) -/

class Field (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

namespace Field

variable {K : Type} [Field K]

def sub (a b : K) : K := Field.add a (Field.neg b)

theorem add_right_neg (a : K) : Field.add a (Field.neg a) = Field.zero := by
  rw [Field.add_comm]; exact Field.add_left_neg a

theorem add_left_cancel {a b c : K} (h : Field.add a b = Field.add a c) : b = c := by
  have h1 : Field.add (Field.neg a) (Field.add a b) = Field.add (Field.neg a) (Field.add a c) :=
    congrArg (Field.add (Field.neg a)) h
  rw [← Field.add_assoc, ← Field.add_assoc, Field.add_left_neg, Field.zero_add, Field.zero_add] at h1
  exact h1

theorem mul_zero (a : K) : Field.mul a Field.zero = Field.zero := by
  have h : Field.add (Field.mul a Field.zero) (Field.mul a Field.zero) =
           Field.add (Field.mul a Field.zero) Field.zero := by
    rw [← Field.left_distrib, Field.add_zero, Field.add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : Field.mul Field.zero a = Field.zero := by
  rw [Field.mul_comm]; exact mul_zero a

theorem inv_mul_cancel (a : K) (ha : a ≠ Field.zero) : Field.mul (Field.inv a) a = Field.one := by
  rw [Field.mul_comm]; exact Field.mul_inv_cancel a ha

theorem neg_eq_of_add_eq_zero {a b : K} (h : Field.add a b = Field.zero) : Field.neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_right_neg, h]

theorem neg_zero : Field.neg (Field.zero : K) = Field.zero := by
  apply neg_eq_of_add_eq_zero; exact Field.add_zero Field.zero

theorem neg_mul (a b : K) : Field.mul (Field.neg a) b = Field.neg (Field.mul a b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← Field.right_distrib, add_right_neg, zero_mul]

theorem mul_neg (a b : K) : Field.mul a (Field.neg b) = Field.neg (Field.mul a b) := by
  rw [Field.mul_comm, neg_mul, Field.mul_comm]

theorem neg_add (a b : K) : Field.neg (Field.add a b) = Field.add (Field.neg a) (Field.neg b) := by
  apply neg_eq_of_add_eq_zero
  calc Field.add (Field.add a b) (Field.add (Field.neg a) (Field.neg b))
      = Field.add a (Field.add b (Field.add (Field.neg a) (Field.neg b))) := Field.add_assoc _ _ _
    _ = Field.add a (Field.add (Field.neg a) (Field.add b (Field.neg b))) := by
        rw [← Field.add_assoc b, Field.add_comm b (Field.neg a), Field.add_assoc]
    _ = Field.add a (Field.add (Field.neg a) Field.zero) := by rw [add_right_neg]
    _ = Field.add a (Field.neg a) := by rw [Field.add_zero]
    _ = Field.zero := add_right_neg a

end Field

/-- A field homomorphism `ι : F → K` (making `K` a field extension of `F`). -/
structure FieldHom (F K : Type) [Field F] [Field K] where
  toFun : F → K
  map_zero : toFun Field.zero = Field.zero
  map_one : toFun Field.one = Field.one
  map_add : ∀ a b, toFun (Field.add a b) = Field.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (Field.mul a b) = Field.mul (toFun a) (toFun b)

/-- A (not necessarily associative) algebra over a field `K`. -/
class NonAssocAlg (K : Type) [Field K] (B : Type) where
  zero : B
  add : B → B → B
  neg : B → B
  smul : K → B → B
  mul : B → B → B
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_add : ∀ c x y, smul c (add x y) = add (smul c x) (smul c y)
  add_smul : ∀ c d x, smul (Field.add c d) x = add (smul c x) (smul d x)
  mul_smul : ∀ c d x, smul (Field.mul c d) x = smul c (smul d x)
  one_smul : ∀ x, smul Field.one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)
  smul_mul : ∀ c x y, mul (smul c x) y = smul c (mul x y)
  mul_smul_right : ∀ c x y, mul x (smul c y) = smul c (mul x y)

namespace NonAssocAlg

variable {K B : Type} [Field K] [NonAssocAlg K B]

theorem add_right_neg (x : B) : NonAssocAlg.add (K := K) x (NonAssocAlg.neg (K := K) x) = NonAssocAlg.zero (K := K) := by
  rw [NonAssocAlg.add_comm]; exact NonAssocAlg.add_left_neg x

theorem add_left_cancel {x y z : B}
    (h : NonAssocAlg.add (K := K) x y = NonAssocAlg.add (K := K) x z) : y = z := by
  have h1 := congrArg (NonAssocAlg.add (K := K) (NonAssocAlg.neg (K := K) x)) h
  rw [← NonAssocAlg.add_assoc, ← NonAssocAlg.add_assoc, NonAssocAlg.add_left_neg,
      NonAssocAlg.zero_add, NonAssocAlg.zero_add] at h1
  exact h1

theorem zero_smul (x : B) : NonAssocAlg.smul (Field.zero : K) x = NonAssocAlg.zero (K := K) := by
  have h : NonAssocAlg.add (K := K) (NonAssocAlg.smul (Field.zero : K) x) (NonAssocAlg.smul (Field.zero : K) x) =
           NonAssocAlg.add (K := K) (NonAssocAlg.smul (Field.zero : K) x) (NonAssocAlg.zero (K := K)) := by
    rw [← NonAssocAlg.add_smul, Field.add_zero, NonAssocAlg.add_zero]
  exact add_left_cancel h

theorem smul_zero (c : K) : NonAssocAlg.smul c (NonAssocAlg.zero (K := K) : B) = NonAssocAlg.zero (K := K) := by
  have h : NonAssocAlg.add (K := K) (NonAssocAlg.smul c (NonAssocAlg.zero (K := K) : B))
                                    (NonAssocAlg.smul c (NonAssocAlg.zero (K := K) : B)) =
           NonAssocAlg.add (K := K) (NonAssocAlg.smul c (NonAssocAlg.zero (K := K) : B))
                                    (NonAssocAlg.zero (K := K)) := by
    rw [← NonAssocAlg.smul_add, NonAssocAlg.add_zero, NonAssocAlg.add_zero]
  exact add_left_cancel h

theorem zero_mul (x : B) : NonAssocAlg.mul (K := K) (NonAssocAlg.zero (K := K)) x = NonAssocAlg.zero (K := K) := by
  have h : NonAssocAlg.add (K := K)
             (NonAssocAlg.mul (K := K) (NonAssocAlg.zero (K := K)) x)
             (NonAssocAlg.mul (K := K) (NonAssocAlg.zero (K := K)) x) =
           NonAssocAlg.add (K := K)
             (NonAssocAlg.mul (K := K) (NonAssocAlg.zero (K := K)) x)
             (NonAssocAlg.zero (K := K)) := by
    rw [← NonAssocAlg.right_distrib, NonAssocAlg.add_zero, NonAssocAlg.add_zero]
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {x y : B}
    (h : NonAssocAlg.add (K := K) x y = NonAssocAlg.zero (K := K)) : NonAssocAlg.neg (K := K) x = y := by
  apply add_left_cancel (K := K) (x := x)
  rw [add_right_neg, h]

theorem neg_smul (c : K) (x : B) :
    NonAssocAlg.smul (Field.neg c) x = NonAssocAlg.neg (K := K) (NonAssocAlg.smul c x) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← NonAssocAlg.add_smul, Field.add_right_neg, zero_smul]

theorem smul_eq_zero_imp {c : K} {x : B} (hc : c ≠ Field.zero)
    (h : NonAssocAlg.smul c x = NonAssocAlg.zero (K := K)) : x = NonAssocAlg.zero (K := K) := by
  have h1 := congrArg (NonAssocAlg.smul (Field.inv c)) h
  rw [← NonAssocAlg.mul_smul, Field.inv_mul_cancel c hc, NonAssocAlg.one_smul, smul_zero] at h1
  exact h1

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)` in `B`. -/
def finSum (K : Type) [Field K] {B : Type} [NonAssocAlg K B] : Nat → (Nat → B) → B
  | 0, _ => NonAssocAlg.zero (K := K)
  | n + 1, f => NonAssocAlg.add (K := K) (finSum K n f) (f n)

theorem finSum_congr (n : Nat) (f g : Nat → B) (h : ∀ i, i < n → f i = g i) :
    finSum K n f = finSum K n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem finSum_add (n : Nat) (f g : Nat → B) :
    finSum K n (fun i => NonAssocAlg.add (K := K) (f i) (g i)) =
    NonAssocAlg.add (K := K) (finSum K n f) (finSum K n g) := by
  induction n with
  | zero => simp only [finSum, NonAssocAlg.add_zero]
  | succ m ih =>
    simp only [finSum, ih]
    calc NonAssocAlg.add (K := K) (NonAssocAlg.add (K := K) (finSum K m f) (finSum K m g))
                                  (NonAssocAlg.add (K := K) (f m) (g m))
        = NonAssocAlg.add (K := K) (finSum K m f)
            (NonAssocAlg.add (K := K) (finSum K m g) (NonAssocAlg.add (K := K) (f m) (g m))) :=
          NonAssocAlg.add_assoc _ _ _
      _ = NonAssocAlg.add (K := K) (finSum K m f)
            (NonAssocAlg.add (K := K) (f m) (NonAssocAlg.add (K := K) (finSum K m g) (g m))) := by
          rw [← NonAssocAlg.add_assoc (finSum K m g), NonAssocAlg.add_comm (finSum K m g) (f m),
              NonAssocAlg.add_assoc]
      _ = NonAssocAlg.add (K := K) (NonAssocAlg.add (K := K) (finSum K m f) (f m))
                                   (NonAssocAlg.add (K := K) (finSum K m g) (g m)) :=
          (NonAssocAlg.add_assoc _ _ _).symm

theorem finSum_smul (n : Nat) (c : K) (f : Nat → B) :
    finSum K n (fun i => NonAssocAlg.smul c (f i)) = NonAssocAlg.smul c (finSum K n f) := by
  induction n with
  | zero => simp only [finSum, smul_zero]
  | succ m ih =>
    simp only [finSum, ih, NonAssocAlg.smul_add]

theorem finSum_mul_right (n : Nat) (f : Nat → B) (y : B) :
    NonAssocAlg.mul (K := K) (finSum K n f) y = finSum K n (fun i => NonAssocAlg.mul (K := K) (f i) y) := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ m ih =>
    simp only [finSum, NonAssocAlg.right_distrib, ih]

theorem finSum_zero (n : Nat) (f : Nat → B) (h : ∀ i, i < n → f i = NonAssocAlg.zero (K := K)) :
    finSum K n f = NonAssocAlg.zero (K := K) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m), NonAssocAlg.add_zero]

theorem finSum_single (n k : Nat) (hk : k < n) (f : Nat → B)
    (h0 : ∀ i, i < n → i ≠ k → f i = NonAssocAlg.zero (K := K)) :
    finSum K n f = f k := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    simp only [finSum]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq =>
      subst heq
      rw [finSum_zero k f (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)),
          NonAssocAlg.zero_add]
    | inr hlt =>
      rw [ih hlt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
          h0 m (Nat.lt_succ_self m) (Nat.ne_of_gt hlt), NonAssocAlg.add_zero]

/-- Splitting `finSum (n + 1) f` at index `p < n + 1` into `f p` plus the sum of the remaining `n` terms. -/
theorem finSum_split (n p : Nat) (hp : p < n + 1) (f : Nat → B) :
    finSum K (n + 1) f =
    NonAssocAlg.add (K := K)
      (finSum K n (fun j => f (if j < p then j else j + 1)))
      (f p) := by
  induction n with
  | zero =>
    have hp0 : p = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hp)
    subst hp0
    simp only [finSum, NonAssocAlg.zero_add]
  | succ m ih =>
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hp) with
    | inl heq =>
      subst heq
      change NonAssocAlg.add (K := K) (finSum K (m + 1) f) (f (m + 1)) =
             NonAssocAlg.add (K := K) (finSum K (m + 1) (fun j => f (if j < m + 1 then j else j + 1))) (f (m + 1))
      congr 1
      apply finSum_congr
      intro j hj
      rw [ite_eq_left hj]
    | inr hlt =>
      have hstep := ih hlt
      change NonAssocAlg.add (K := K) (finSum K (m + 1) f) (f (m + 1)) =
             NonAssocAlg.add (K := K)
               (NonAssocAlg.add (K := K)
                 (finSum K m (fun j => f (if j < p then j else j + 1)))
                 (f (if m < p then m else m + 1)))
               (f p)
      rw [hstep]
      have hlast : (if m < p then m else m + 1) = m + 1 :=
        ite_eq_right (fun h => False.elim (Nat.not_lt.mpr (Nat.le_of_lt_succ hlt) h))
      rw [hlast]
      calc NonAssocAlg.add (K := K)
             (NonAssocAlg.add (K := K) (finSum K m (fun j => f (if j < p then j else j + 1))) (f p))
             (f (m + 1))
          = NonAssocAlg.add (K := K) (finSum K m (fun j => f (if j < p then j else j + 1)))
              (NonAssocAlg.add (K := K) (f p) (f (m + 1))) := NonAssocAlg.add_assoc _ _ _
        _ = NonAssocAlg.add (K := K) (finSum K m (fun j => f (if j < p then j else j + 1)))
              (NonAssocAlg.add (K := K) (f (m + 1)) (f p)) := by rw [NonAssocAlg.add_comm (f p)]
        _ = NonAssocAlg.add (K := K)
              (NonAssocAlg.add (K := K) (finSum K m (fun j => f (if j < p then j else j + 1))) (f (m + 1)))
              (f p) := (NonAssocAlg.add_assoc _ _ _).symm

/-- Scalar finite sum `g 0 + ... + g (n - 1)` in `K`. -/
def fieldSum (K : Type) [Field K] : Nat → (Nat → K) → K
  | 0, _ => Field.zero
  | n + 1, g => Field.add (fieldSum K n g) (g n)

theorem finSum_smul_const (n : Nat) (g : Nat → K) (x : B) :
    finSum K n (fun i => NonAssocAlg.smul (g i) x) = NonAssocAlg.smul (fieldSum K n g) x := by
  induction n with
  | zero => simp only [finSum, fieldSum, zero_smul]
  | succ m ih =>
    simp only [finSum, fieldSum, ih, NonAssocAlg.add_smul]

end NonAssocAlg

/-! ## 2. Fundamental Linear Dependence Theorem (proved from first principles) -/

/-- A `K`-algebra `B` is finite-dimensional if it is spanned over `K` by finitely many vectors. -/
def IsFiniteDim (K : Type) [Field K] (B : Type) [NonAssocAlg K B] : Prop :=
  ∃ (d : Nat) (v : Nat → B), ∀ x : B, ∃ a : Nat → K,
    x = NonAssocAlg.finSum K d (fun i => NonAssocAlg.smul (a i) (v i))

/-- Gaussian elimination / Steinitz dependence lemma:
    If `d + 1` vectors `u 0, ..., u d` lie in the `K`-span of `d` vectors `v 0, ..., v (d - 1)`,
    then `u 0, ..., u d` are `K`-linearly dependent. -/
theorem linear_dependence_of_span {K B : Type} [Field K] [NonAssocAlg K B] :
    ∀ (d : Nat) (v u : Nat → B),
      (∀ j, j < d + 1 → ∃ a : Nat → K,
        u j = NonAssocAlg.finSum K d (fun i => NonAssocAlg.smul (a i) (v i))) →
      ∃ c : Nat → K,
        (∃ k, k < d + 1 ∧ c k ≠ Field.zero) ∧
        NonAssocAlg.finSum K (d + 1) (fun j => NonAssocAlg.smul (c j) (u j)) =
          NonAssocAlg.zero (K := K) := by
  intro d
  induction d with
  | zero =>
    intro v u hu
    obtain ⟨a, ha⟩ := hu 0 (Nat.lt_succ_self 0)
    simp only [NonAssocAlg.finSum] at ha
    refine ⟨fun _ => Field.one, ⟨0, Nat.lt_succ_self 0, fun h => Field.zero_ne_one h.symm⟩, ?_⟩
    simp only [NonAssocAlg.finSum, NonAssocAlg.zero_add, ha, NonAssocAlg.one_smul]
  | succ d ih =>
    intro v u hu
    -- Extract coordinate matrix `a j i` for each `j < d + 2`
    let a : Nat → Nat → K := fun j =>
      if h : j < d + 2 then Classical.choose (hu j h) else fun _ => Field.zero
    have ha : ∀ j (hj : j < d + 2),
        u j = NonAssocAlg.add (K := K)
          (NonAssocAlg.finSum K d (fun i => NonAssocAlg.smul (a j i) (v i)))
          (NonAssocAlg.smul (a j d) (v d)) := by
      intro j hj
      have hspec := Classical.choose_spec (hu j hj)
      have haj : a j = Classical.choose (hu j hj) := dite_eq_left hj
      rw [haj]
      simpa only [NonAssocAlg.finSum] using hspec
    -- Case split on whether all last coordinates `a j d` vanish for `j < d + 2`
    by_cases hall : ∀ j, j < d + 2 → a j d = Field.zero
    · -- All `u 0, ..., u d` already lie in the span of `v 0, ..., v (d - 1)`
      have hu_sub : ∀ j, j < d + 1 → ∃ b : Nat → K,
          u j = NonAssocAlg.finSum K d (fun i => NonAssocAlg.smul (b i) (v i)) := by
        intro j hj
        refine ⟨a j, ?_⟩
        rw [ha j (Nat.lt_succ_of_lt hj), hall j (Nat.lt_succ_of_lt hj),
            NonAssocAlg.zero_smul, NonAssocAlg.add_zero]
      obtain ⟨c, ⟨k, hk, hck⟩, hsum⟩ := ih v u hu_sub
      let c' : Nat → K := fun j => if j < d + 1 then c j else Field.zero
      refine ⟨c', ⟨k, Nat.lt_succ_of_lt hk, by simp only [c', ite_eq_left hk]; exact hck⟩, ?_⟩
      change NonAssocAlg.add (K := K)
               (NonAssocAlg.finSum K (d + 1) (fun j => NonAssocAlg.smul (c' j) (u j)))
               (NonAssocAlg.smul (c' (d + 1)) (u (d + 1))) = NonAssocAlg.zero (K := K)
      have h1 : NonAssocAlg.finSum K (d + 1) (fun j => NonAssocAlg.smul (c' j) (u j)) =
                NonAssocAlg.finSum K (d + 1) (fun j => NonAssocAlg.smul (c j) (u j)) := by
        apply NonAssocAlg.finSum_congr
        intro j hj
        simp only [c', ite_eq_left hj]
      have h2 : c' (d + 1) = Field.zero := by simp only [c', Nat.lt_irrefl, ↓reduceIte]
      rw [h1, hsum, h2, NonAssocAlg.zero_smul, NonAssocAlg.add_zero]
    · -- There exists a pivot `p < d + 2` with `a p d ≠ 0`
      have hex : ∃ p, p < d + 2 ∧ a p d ≠ Field.zero := by
        apply Classical.byContradiction
        intro hno
        apply hall
        intro j hj
        apply Classical.byContradiction
        intro hne
        exact hno ⟨j, hj, hne⟩
      obtain ⟨p, hp, hap⟩ := hex
      let idx : Nat → Nat := fun j => if j < p then j else j + 1
      have hidx_lt : ∀ j, j < d + 1 → idx j < d + 2 := by
        intro j hj
        simp only [idx]
        split
        · exact Nat.lt_succ_of_lt hj
        · exact Nat.succ_lt_succ hj
      -- Eliminated vectors `w j = u (idx j) + (- (a (idx j) d * inv (a p d))) • u p`
      let coeff : Nat → K := fun j => Field.mul (a (idx j) d) (Field.inv (a p d))
      let w : Nat → B := fun j =>
        NonAssocAlg.add (K := K) (u (idx j)) (NonAssocAlg.smul (Field.neg (coeff j)) (u p))
      have hw_span : ∀ j, j < d + 1 → ∃ b : Nat → K,
          w j = NonAssocAlg.finSum K d (fun i => NonAssocAlg.smul (b i) (v i)) := by
        intro j hj
        refine ⟨fun i => Field.add (a (idx j) i) (Field.mul (Field.neg (coeff j)) (a p i)), ?_⟩
        simp only [w]
        rw [ha (idx j) (hidx_lt j hj), ha p hp, NonAssocAlg.smul_add,
            ← NonAssocAlg.mul_smul, ← NonAssocAlg.finSum_smul]
        have hvd : NonAssocAlg.add (K := K)
                     (NonAssocAlg.smul (a (idx j) d) (v d))
                     (NonAssocAlg.smul (Field.mul (Field.neg (coeff j)) (a p d)) (v d)) =
                   NonAssocAlg.zero (K := K) := by
          rw [← NonAssocAlg.add_smul]
          have hscalar : Field.add (a (idx j) d) (Field.mul (Field.neg (coeff j)) (a p d)) = Field.zero := by
            rw [Field.neg_mul]
            have hmul : Field.mul (coeff j) (a p d) = a (idx j) d := by
              simp only [coeff]
              rw [Field.mul_assoc, Field.inv_mul_cancel (a p d) hap, Field.mul_one]
            rw [hmul, Field.add_right_neg]
          rw [hscalar, NonAssocAlg.zero_smul]
        calc NonAssocAlg.add (K := K)
               (NonAssocAlg.add (K := K) (NonAssocAlg.finSum K d (fun i => NonAssocAlg.smul (a (idx j) i) (v i)))
                                         (NonAssocAlg.smul (a (idx j) d) (v d)))
               (NonAssocAlg.add (K := K) (NonAssocAlg.finSum K d (fun i => NonAssocAlg.smul (Field.neg (coeff j)) (NonAssocAlg.smul (a p i) (v i))))
                                         (NonAssocAlg.smul (Field.mul (Field.neg (coeff j)) (a p d)) (v d)))
            = NonAssocAlg.add (K := K)
                (NonAssocAlg.add (K := K) (NonAssocAlg.finSum K d (fun i => NonAssocAlg.smul (a (idx j) i) (v i)))
                                          (NonAssocAlg.finSum K d (fun i => NonAssocAlg.smul (Field.neg (coeff j)) (NonAssocAlg.smul (a p i) (v i)))))
                (NonAssocAlg.add (K := K) (NonAssocAlg.smul (a (idx j) d) (v d))
                                          (NonAssocAlg.smul (Field.mul (Field.neg (coeff j)) (a p d)) (v d))) := by
              rw [NonAssocAlg.add_assoc, NonAssocAlg.add_assoc]
              congr 1
              rw [← NonAssocAlg.add_assoc (NonAssocAlg.smul (a (idx j) d) (v d)),
                  NonAssocAlg.add_comm (NonAssocAlg.smul (a (idx j) d) (v d)),
                  NonAssocAlg.add_assoc]
          _ = NonAssocAlg.add (K := K)
                (NonAssocAlg.finSum K d (fun i => NonAssocAlg.smul (a (idx j) i) (v i)))
                (NonAssocAlg.finSum K d (fun i => NonAssocAlg.smul (Field.neg (coeff j)) (NonAssocAlg.smul (a p i) (v i)))) := by
              rw [hvd, NonAssocAlg.add_zero]
          _ = NonAssocAlg.finSum K d (fun i =>
                NonAssocAlg.add (K := K) (NonAssocAlg.smul (a (idx j) i) (v i))
                                         (NonAssocAlg.smul (Field.neg (coeff j)) (NonAssocAlg.smul (a p i) (v i)))) :=
              (NonAssocAlg.finSum_add d _ _).symm
          _ = NonAssocAlg.finSum K d (fun i =>
                NonAssocAlg.smul (Field.add (a (idx j) i) (Field.mul (Field.neg (coeff j)) (a p i))) (v i)) := by
              apply NonAssocAlg.finSum_congr
              intro i _
              rw [← NonAssocAlg.mul_smul, ← NonAssocAlg.add_smul]
      obtain ⟨c, ⟨k, hk, hck⟩, hsum⟩ := ih v w hw_span
      -- Lift the dependence on `w` back to `u 0, ..., u (d + 1)`
      let cp : K := NonAssocAlg.fieldSum K (d + 1) (fun j => Field.mul (c j) (Field.neg (coeff j)))
      let c' : Nat → K := fun m =>
        if m < p then c m
        else if m = p then cp
        else c (m - 1)
      have hc'_idx : ∀ j, c' (idx j) = c j := by
        intro j
        by_cases hjp : j < p
        · have hidx : idx j = j := ite_eq_left hjp
          rw [hidx]
          simp only [c', ite_eq_left hjp]
        · have hidx : idx j = j + 1 := ite_eq_right (fun h => False.elim (hjp h))
          rw [hidx]
          have h1 : ¬ (j + 1 < p) := fun h => hjp (Nat.lt_of_succ_lt h)
          have h2 : j + 1 ≠ p := fun h => hjp (h ▸ Nat.lt_succ_self j)
          simp only [c', ite_eq_right (fun h => False.elim (h1 h)),
                     ite_eq_right (fun h => False.elim (h2 h)), Nat.add_sub_cancel]
      have hc'_p : c' p = cp := by
        simp only [c', Nat.lt_irrefl, ↓reduceIte]
      refine ⟨c', ⟨idx k, hidx_lt k hk, by rw [hc'_idx k]; exact hck⟩, ?_⟩
      rw [NonAssocAlg.finSum_split (d + 1) p hp (fun m => NonAssocAlg.smul (c' m) (u m))]
      have hleft : NonAssocAlg.finSum K (d + 1) (fun j => NonAssocAlg.smul (c' (idx j)) (u (idx j))) =
                   NonAssocAlg.finSum K (d + 1) (fun j => NonAssocAlg.smul (c j) (u (idx j))) := by
        apply NonAssocAlg.finSum_congr
        intro j _
        rw [hc'_idx j]
      change NonAssocAlg.add (K := K)
               (NonAssocAlg.finSum K (d + 1) (fun j => NonAssocAlg.smul (c' (idx j)) (u (idx j))))
               (NonAssocAlg.smul (c' p) (u p)) = NonAssocAlg.zero (K := K)
      rw [hleft, hc'_p]
      calc NonAssocAlg.add (K := K)
             (NonAssocAlg.finSum K (d + 1) (fun j => NonAssocAlg.smul (c j) (u (idx j))))
             (NonAssocAlg.smul cp (u p))
          = NonAssocAlg.add (K := K)
              (NonAssocAlg.finSum K (d + 1) (fun j => NonAssocAlg.smul (c j) (u (idx j))))
              (NonAssocAlg.finSum K (d + 1) (fun j => NonAssocAlg.smul (Field.mul (c j) (Field.neg (coeff j))) (u p))) := by
            rw [← NonAssocAlg.finSum_smul_const]
        _ = NonAssocAlg.finSum K (d + 1) (fun j =>
              NonAssocAlg.add (K := K) (NonAssocAlg.smul (c j) (u (idx j)))
                                       (NonAssocAlg.smul (Field.mul (c j) (Field.neg (coeff j))) (u p))) :=
            (NonAssocAlg.finSum_add (d + 1) _ _).symm
        _ = NonAssocAlg.finSum K (d + 1) (fun j => NonAssocAlg.smul (c j) (w j)) := by
            apply NonAssocAlg.finSum_congr
            intro j _
            simp only [w, NonAssocAlg.smul_add, NonAssocAlg.mul_smul]
        _ = NonAssocAlg.zero (K := K) := hsum

/-! ## 3. The Counterexample Algebra `DiagNilpAlg F` -/

/-- Finitely supported sequences `Nat → F` over a field `F`. -/
def FinSupp (F : Type) [Field F] : Type :=
  { f : Nat → F // ∃ N : Nat, ∀ i, N ≤ i → f i = Field.zero }

namespace FinSupp

variable {F : Type} [Field F]

def zero : FinSupp F :=
  ⟨fun _ => Field.zero, ⟨0, fun _ _ => rfl⟩⟩

def add (f g : FinSupp F) : FinSupp F :=
  ⟨fun i => Field.add (f.1 i) (g.1 i), by
    obtain ⟨Nf, hNf⟩ := f.2
    obtain ⟨Ng, hNg⟩ := g.2
    refine ⟨max Nf Ng, fun i hi => ?_⟩
    dsimp only
    rw [hNf i (Nat.le_trans (Nat.le_max_left Nf Ng) hi),
        hNg i (Nat.le_trans (Nat.le_max_right Nf Ng) hi),
        Field.add_zero]⟩

def neg (f : FinSupp F) : FinSupp F :=
  ⟨fun i => Field.neg (f.1 i), by
    obtain ⟨Nf, hNf⟩ := f.2
    refine ⟨Nf, fun i hi => ?_⟩
    dsimp only
    rw [hNf i hi, Field.neg_zero]⟩

def smul (c : F) (f : FinSupp F) : FinSupp F :=
  ⟨fun i => Field.mul c (f.1 i), by
    obtain ⟨Nf, hNf⟩ := f.2
    refine ⟨Nf, fun i hi => ?_⟩
    dsimp only
    rw [hNf i hi, Field.mul_zero]⟩

def delta (n : Nat) : FinSupp F :=
  ⟨fun i => if i = n then Field.one else Field.zero,
   ⟨n + 1, fun _ hi => ite_eq_right (fun h => False.elim (Nat.ne_of_gt (Nat.lt_of_succ_le hi) h))⟩⟩

theorem ext {f g : FinSupp F} (h : ∀ i, f.1 i = g.1 i) : f = g :=
  Subtype.ext (funext h)

/-- Sum of `g 0 + ... + g (N - 1)` in `F`. -/
def sumUpTo : Nat → (Nat → F) → F
  | 0, _ => Field.zero
  | n + 1, g => Field.add (sumUpTo n g) (g n)

theorem sumUpTo_eq_of_zero_above (g : Nat → F) (N M : Nat) (hNM : N ≤ M)
    (h0 : ∀ i, N ≤ i → g i = Field.zero) :
    sumUpTo N g = sumUpTo M g := by
  induction M with
  | zero =>
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero hNM
    subst hN0; rfl
  | succ m ih =>
    cases Nat.eq_or_lt_of_le hNM with
    | inl heq => subst heq; rfl
    | inr hlt =>
      have hle : N ≤ m := Nat.le_of_lt_succ hlt
      simp only [sumUpTo]
      rw [← ih hle, h0 m hle, Field.add_zero]

theorem sumUpTo_congr (N : Nat) (g₁ g₂ : Nat → F) (h : ∀ i, i < N → g₁ i = g₂ i) :
    sumUpTo N g₁ = sumUpTo N g₂ := by
  induction N with
  | zero => rfl
  | succ m ih =>
    simp only [sumUpTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumUpTo_add (N : Nat) (g₁ g₂ : Nat → F) :
    sumUpTo N (fun i => Field.add (g₁ i) (g₂ i)) = Field.add (sumUpTo N g₁) (sumUpTo N g₂) := by
  induction N with
  | zero => simp only [sumUpTo, Field.add_zero]
  | succ m ih =>
    simp only [sumUpTo, ih]
    calc Field.add (Field.add (sumUpTo m g₁) (sumUpTo m g₂)) (Field.add (g₁ m) (g₂ m))
        = Field.add (sumUpTo m g₁) (Field.add (sumUpTo m g₂) (Field.add (g₁ m) (g₂ m))) := Field.add_assoc _ _ _
      _ = Field.add (sumUpTo m g₁) (Field.add (g₁ m) (Field.add (sumUpTo m g₂) (g₂ m))) := by
          rw [← Field.add_assoc (sumUpTo m g₂), Field.add_comm (sumUpTo m g₂) (g₁ m), Field.add_assoc]
      _ = Field.add (Field.add (sumUpTo m g₁) (g₁ m)) (Field.add (sumUpTo m g₂) (g₂ m)) :=
          (Field.add_assoc _ _ _).symm

theorem sumUpTo_mul_left (N : Nat) (c : F) (g : Nat → F) :
    sumUpTo N (fun i => Field.mul c (g i)) = Field.mul c (sumUpTo N g) := by
  induction N with
  | zero => simp only [sumUpTo, Field.mul_zero]
  | succ m ih =>
    simp only [sumUpTo, ih, Field.left_distrib]

theorem sumUpTo_zero (N : Nat) (g : Nat → F) (h : ∀ i, i < N → g i = Field.zero) :
    sumUpTo N g = Field.zero := by
  induction N with
  | zero => rfl
  | succ m ih =>
    simp only [sumUpTo]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m), Field.add_zero]

theorem sumUpTo_single (N k : Nat) (hk : k < N) (g : Nat → F)
    (h0 : ∀ i, i < N → i ≠ k → g i = Field.zero) :
    sumUpTo N g = g k := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero k hk)
  | succ m ih =>
    simp only [sumUpTo]
    cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with
    | inl heq =>
      subst heq
      rw [sumUpTo_zero k g (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi)), Field.zero_add]
    | inr hlt =>
      rw [ih hlt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
          h0 m (Nat.lt_succ_self m) (Nat.ne_of_gt hlt), Field.add_zero]

/-- Canonical inner product `∑_i f(i) * g(i)` on finitely supported sequences. -/
noncomputable def dot (f g : FinSupp F) : F :=
  sumUpTo (Classical.choose f.2) (fun i => Field.mul (f.1 i) (g.1 i))

theorem dot_eq_sumUpTo (f g : FinSupp F) (N : Nat)
    (hN : ∀ i, N ≤ i → Field.mul (f.1 i) (g.1 i) = Field.zero) :
    dot f g = sumUpTo N (fun i => Field.mul (f.1 i) (g.1 i)) := by
  let Nf := Classical.choose f.2
  have hNf : ∀ i, Nf ≤ i → Field.mul (f.1 i) (g.1 i) = Field.zero := by
    intro i hi
    rw [Classical.choose_spec f.2 i hi, Field.zero_mul]
  have h1 := sumUpTo_eq_of_zero_above (fun i => Field.mul (f.1 i) (g.1 i)) Nf (max Nf N) (Nat.le_max_left _ _) hNf
  have h2 := sumUpTo_eq_of_zero_above (fun i => Field.mul (f.1 i) (g.1 i)) N (max Nf N) (Nat.le_max_right _ _) hN
  exact h1.trans h2.symm

theorem dot_comm (f g : FinSupp F) : dot f g = dot g f := by
  obtain ⟨Nf, hNf⟩ := f.2
  obtain ⟨Ng, hNg⟩ := g.2
  let M := max Nf Ng
  rw [dot_eq_sumUpTo f g M (fun i hi => by rw [hNf i (Nat.le_trans (Nat.le_max_left _ _) hi), Field.zero_mul]),
      dot_eq_sumUpTo g f M (fun i hi => by rw [hNg i (Nat.le_trans (Nat.le_max_right _ _) hi), Field.zero_mul])]
  apply sumUpTo_congr
  intro i _
  exact Field.mul_comm _ _

theorem dot_zero_left (g : FinSupp F) : dot (zero : FinSupp F) g = Field.zero := by
  rw [dot_eq_sumUpTo zero g 0 (fun i _ => Field.zero_mul _)]
  rfl

theorem dot_zero_right (f : FinSupp F) : dot f (zero : FinSupp F) = Field.zero := by
  rw [dot_comm]; exact dot_zero_left f

theorem dot_add_left (f₁ f₂ g : FinSupp F) :
    dot (add f₁ f₂) g = Field.add (dot f₁ g) (dot f₂ g) := by
  obtain ⟨N₁, hN₁⟩ := f₁.2
  obtain ⟨N₂, hN₂⟩ := f₂.2
  let M := max N₁ N₂
  have h1 : ∀ i, M ≤ i → Field.mul (f₁.1 i) (g.1 i) = Field.zero := fun i hi => by
    rw [hN₁ i (Nat.le_trans (Nat.le_max_left _ _) hi), Field.zero_mul]
  have h2 : ∀ i, M ≤ i → Field.mul (f₂.1 i) (g.1 i) = Field.zero := fun i hi => by
    rw [hN₂ i (Nat.le_trans (Nat.le_max_right _ _) hi), Field.zero_mul]
  have h12 : ∀ i, M ≤ i → Field.mul ((add f₁ f₂).1 i) (g.1 i) = Field.zero := fun i hi => by
    change Field.mul (Field.add (f₁.1 i) (f₂.1 i)) (g.1 i) = Field.zero
    rw [Field.right_distrib, h1 i hi, h2 i hi, Field.add_zero]
  rw [dot_eq_sumUpTo (add f₁ f₂) g M h12, dot_eq_sumUpTo f₁ g M h1, dot_eq_sumUpTo f₂ g M h2,
      ← sumUpTo_add]
  apply sumUpTo_congr
  intro i _
  exact Field.right_distrib (f₁.1 i) (f₂.1 i) (g.1 i)

theorem dot_add_right (f g₁ g₂ : FinSupp F) :
    dot f (add g₁ g₂) = Field.add (dot f g₁) (dot f g₂) := by
  rw [dot_comm, dot_add_left, dot_comm g₁ f, dot_comm g₂ f]

theorem dot_smul_left (c : F) (f g : FinSupp F) :
    dot (smul c f) g = Field.mul c (dot f g) := by
  obtain ⟨Nf, hNf⟩ := f.2
  have h1 : ∀ i, Nf ≤ i → Field.mul (f.1 i) (g.1 i) = Field.zero := fun i hi => by
    rw [hNf i hi, Field.zero_mul]
  have h2 : ∀ i, Nf ≤ i → Field.mul ((smul c f).1 i) (g.1 i) = Field.zero := fun i hi => by
    change Field.mul (Field.mul c (f.1 i)) (g.1 i) = Field.zero
    rw [hNf i hi, Field.mul_zero, Field.zero_mul]
  rw [dot_eq_sumUpTo (smul c f) g Nf h2, dot_eq_sumUpTo f g Nf h1, ← sumUpTo_mul_left]
  apply sumUpTo_congr
  intro i _
  exact Field.mul_assoc c (f.1 i) (g.1 i)

theorem dot_smul_right (c : F) (f g : FinSupp F) :
    dot f (smul c g) = Field.mul c (dot f g) := by
  rw [dot_comm, dot_smul_left, dot_comm]

theorem dot_delta_same (n : Nat) : dot (delta n : FinSupp F) (delta n) = Field.one := by
  rw [dot_eq_sumUpTo (delta n) (delta n) (n + 1) (fun i hi => by
    have hne : i ≠ n := Nat.ne_of_gt (Nat.lt_of_succ_le hi)
    change Field.mul (if i = n then Field.one else Field.zero) (if i = n then Field.one else Field.zero) = Field.zero
    rw [ite_eq_right (fun h => False.elim (hne h)), Field.zero_mul])]
  rw [sumUpTo_single (n + 1) n (Nat.lt_succ_self n) _ (fun i _ hne => by
    change Field.mul (if i = n then Field.one else Field.zero) (if i = n then Field.one else Field.zero) = Field.zero
    rw [ite_eq_right (fun h => False.elim (hne h)), Field.zero_mul])]
  change Field.mul (if n = n then Field.one else Field.zero) (if n = n then Field.one else Field.zero) = Field.one
  rw [ite_eq_left rfl, Field.one_mul]

theorem dot_delta_diff (i j : Nat) (hij : i ≠ j) : dot (delta i : FinSupp F) (delta j) = Field.zero := by
  rw [dot_eq_sumUpTo (delta i) (delta j) 0 (fun m _ => by
    change Field.mul (if m = i then Field.one else Field.zero) (if m = j then Field.one else Field.zero) = Field.zero
    by_cases hmi : m = i
    · have hmj : m ≠ j := hmi ▸ hij
      rw [ite_eq_right (fun h => False.elim (hmj h)), Field.mul_zero]
    · rw [ite_eq_right (fun h => False.elim (hmi h)), Field.zero_mul])]
  rfl

end FinSupp

/-- The counterexample algebra `A = F × FinSupp F` over an arbitrary field `F`,
    with basis `{z} ∪ {e_i : i ∈ Nat}` and multiplication `e_i * e_j = δ_{ij} z`,
    `z * a = a * z = 0`. -/
abbrev DiagNilpAlg (F : Type) [Field F] : Type := F × FinSupp F

namespace DiagNilpAlg

variable {F : Type} [Field F]

noncomputable instance : NonAssocAlg F (DiagNilpAlg F) where
  zero := (Field.zero, FinSupp.zero)
  add a b := (Field.add a.1 b.1, FinSupp.add a.2 b.2)
  neg a := (Field.neg a.1, FinSupp.neg a.2)
  smul c a := (Field.mul c a.1, FinSupp.smul c a.2)
  mul a b := (FinSupp.dot a.2 b.2, FinSupp.zero)
  add_assoc _ _ _ := Prod.ext (Field.add_assoc _ _ _) (FinSupp.ext fun _ => Field.add_assoc _ _ _)
  zero_add _ := Prod.ext (Field.zero_add _) (FinSupp.ext fun _ => Field.zero_add _)
  add_zero _ := Prod.ext (Field.add_zero _) (FinSupp.ext fun _ => Field.add_zero _)
  add_comm _ _ := Prod.ext (Field.add_comm _ _) (FinSupp.ext fun _ => Field.add_comm _ _)
  add_left_neg _ := Prod.ext (Field.add_left_neg _) (FinSupp.ext fun _ => Field.add_left_neg _)
  smul_add _ _ _ := Prod.ext (Field.left_distrib _ _ _) (FinSupp.ext fun _ => Field.left_distrib _ _ _)
  add_smul _ _ _ := Prod.ext (Field.right_distrib _ _ _) (FinSupp.ext fun _ => Field.right_distrib _ _ _)
  mul_smul _ _ _ := Prod.ext (Field.mul_assoc _ _ _) (FinSupp.ext fun _ => Field.mul_assoc _ _ _)
  one_smul _ := Prod.ext (Field.one_mul _) (FinSupp.ext fun _ => Field.one_mul _)
  left_distrib _ _ _ := Prod.ext (FinSupp.dot_add_right _ _ _) (FinSupp.ext fun _ => (Field.add_zero _).symm)
  right_distrib _ _ _ := Prod.ext (FinSupp.dot_add_left _ _ _) (FinSupp.ext fun _ => (Field.add_zero _).symm)
  smul_mul _ _ _ := Prod.ext (FinSupp.dot_smul_left _ _ _) (FinSupp.ext fun _ => (Field.mul_zero _).symm)
  mul_smul_right _ _ _ := Prod.ext (FinSupp.dot_smul_right _ _ _) (FinSupp.ext fun _ => (Field.mul_zero _).symm)

/-- Commutativity of `DiagNilpAlg F`. -/
theorem mul_comm (a b : DiagNilpAlg F) :
    NonAssocAlg.mul (K := F) a b = NonAssocAlg.mul (K := F) b a :=
  Prod.ext (FinSupp.dot_comm a.2 b.2) rfl

/-- Left-associated triple products vanish: `(a * b) * c = 0`. -/
theorem nilpotent_left (a b c : DiagNilpAlg F) :
    NonAssocAlg.mul (K := F) (NonAssocAlg.mul (K := F) a b) c = NonAssocAlg.zero (K := F) :=
  Prod.ext (FinSupp.dot_zero_left c.2) rfl

/-- Right-associated triple products vanish: `a * (b * c) = 0`. -/
theorem nilpotent_right (a b c : DiagNilpAlg F) :
    NonAssocAlg.mul (K := F) a (NonAssocAlg.mul (K := F) b c) = NonAssocAlg.zero (K := F) :=
  Prod.ext (FinSupp.dot_zero_right a.2) rfl

/-- Associativity of `DiagNilpAlg F` (immediate from nilpotency of index 3). -/
theorem mul_assoc (a b c : DiagNilpAlg F) :
    NonAssocAlg.mul (K := F) (NonAssocAlg.mul (K := F) a b) c =
    NonAssocAlg.mul (K := F) a (NonAssocAlg.mul (K := F) b c) :=
  (nilpotent_left a b c).trans (nilpotent_right a b c).symm

/-- The distinguished nonzero central element `z = (1, 0)`. -/
def zElem : DiagNilpAlg F := (Field.one, FinSupp.zero)

/-- The infinite family of orthogonal basis elements `e_n = (0, δ_n)`. -/
def eElem (n : Nat) : DiagNilpAlg F := (Field.zero, FinSupp.delta n)

theorem zElem_ne_zero : (zElem : DiagNilpAlg F) ≠ NonAssocAlg.zero (K := F) := by
  intro h
  have h1 : (Field.one : F) = Field.zero := congrArg Prod.fst h
  exact Field.zero_ne_one h1.symm

theorem eElem_mul_same (n : Nat) :
    NonAssocAlg.mul (K := F) (eElem n : DiagNilpAlg F) (eElem n) = zElem :=
  Prod.ext (FinSupp.dot_delta_same n) rfl

theorem eElem_mul_diff (i j : Nat) (hij : i ≠ j) :
    NonAssocAlg.mul (K := F) (eElem i : DiagNilpAlg F) (eElem j) = NonAssocAlg.zero (K := F) :=
  Prod.ext (FinSupp.dot_delta_diff i j hij) rfl

end DiagNilpAlg

/-! ## 4. Main Non-Representability Theorem (Resolution of Problem 3.105) -/

/-- An `F`-algebra embedding of an `F`-algebra `A` into a `K`-algebra `B`
    over a field extension `ι : F → K`. -/
structure AlgEmbedding (F K : Type) [Field F] [Field K] (ι : FieldHom F K)
    (A : Type) [NonAssocAlg F A] (B : Type) [NonAssocAlg K B] where
  toFun : A → B
  injective : ∀ x y, toFun x = toFun y → x = y
  map_zero : toFun (NonAssocAlg.zero (K := F)) = NonAssocAlg.zero (K := K)
  map_add : ∀ x y, toFun (NonAssocAlg.add (K := F) x y) = NonAssocAlg.add (K := K) (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (NonAssocAlg.smul c x) = NonAssocAlg.smul (ι.toFun c) (toFun x)
  map_mul : ∀ x y, toFun (NonAssocAlg.mul (K := F) x y) = NonAssocAlg.mul (K := K) (toFun x) (toFun y)

/-- Strong form: No injective map `φ : DiagNilpAlg F → B` preserving `0` and `*`
    can map into ANY finite-dimensional (not necessarily associative) algebra `B`
    over ANY field `K`. -/
theorem no_injective_mul_hom {F K B : Type} [Field F] [Field K] [NonAssocAlg K B]
    (hfin : IsFiniteDim K B)
    (φ : DiagNilpAlg F → B)
    (hinj : ∀ x y, φ x = φ y → x = y)
    (hzero : φ (NonAssocAlg.zero (K := F)) = NonAssocAlg.zero (K := K))
    (hmul : ∀ x y, φ (NonAssocAlg.mul (K := F) x y) = NonAssocAlg.mul (K := K) (φ x) (φ y)) :
    False := by
  obtain ⟨d, v, hspan⟩ := hfin
  let u : Nat → B := fun i => φ (DiagNilpAlg.eElem i)
  obtain ⟨c, ⟨k, hk, hck⟩, hdep⟩ :=
    linear_dependence_of_span d v u (fun j _ => hspan (u j))
  -- Right-multiply the linear dependence relation by `φ (e_k)` in `B`
  have h0 : NonAssocAlg.mul (K := K)
              (NonAssocAlg.finSum K (d + 1) (fun j => NonAssocAlg.smul (c j) (u j)))
              (u k) = NonAssocAlg.zero (K := K) := by
    rw [hdep, NonAssocAlg.zero_mul]
  rw [NonAssocAlg.finSum_mul_right] at h0
  have hterm : ∀ j, NonAssocAlg.mul (K := K) (NonAssocAlg.smul (c j) (u j)) (u k) =
                    NonAssocAlg.smul (c j) (φ (NonAssocAlg.mul (K := F) (DiagNilpAlg.eElem j) (DiagNilpAlg.eElem k))) := by
    intro j
    rw [NonAssocAlg.smul_mul, ← hmul]
  have hsum_eq : NonAssocAlg.finSum K (d + 1)
                   (fun j => NonAssocAlg.mul (K := K) (NonAssocAlg.smul (c j) (u j)) (u k)) =
                 NonAssocAlg.smul (c k) (φ DiagNilpAlg.zElem) := by
    rw [NonAssocAlg.finSum_single (d + 1) k hk _ (fun j _ hne => by
      rw [hterm j, DiagNilpAlg.eElem_mul_diff j k hne, hzero, NonAssocAlg.smul_zero])]
    rw [hterm k, DiagNilpAlg.eElem_mul_same k]
  rw [hsum_eq] at h0
  have hφz : φ DiagNilpAlg.zElem = NonAssocAlg.zero (K := K) :=
    NonAssocAlg.smul_eq_zero_imp hck h0
  have hz : (DiagNilpAlg.zElem : DiagNilpAlg F) = NonAssocAlg.zero (K := F) :=
    hinj _ _ (hφz.trans hzero.symm)
  exact DiagNilpAlg.zElem_ne_zero hz

/-- **Main Theorem (Negative Resolution of Dniester Notebook Problem 3.105):**
    For every field `F`, there exists a commutative, associative, nilpotent `F`-algebra `A`
    of index 3 (satisfying `(a * b) * c = 0` and `a * (b * c) = 0` for all `a, b, c ∈ A`)
    such that for every field extension `ι : F → K` and every finite-dimensional
    (not necessarily associative) `K`-algebra `B`, there is no `F`-algebra embedding `A ↪ B`. -/
theorem dniester_3_105_counterexample (F : Type) [Field F] :
    ∃ (A : Type) (_ : NonAssocAlg F A),
      (∀ a b : A, NonAssocAlg.mul (K := F) a b = NonAssocAlg.mul (K := F) b a) ∧
      (∀ a b c : A, NonAssocAlg.mul (K := F) (NonAssocAlg.mul (K := F) a b) c = NonAssocAlg.zero (K := F)) ∧
      (∀ a b c : A, NonAssocAlg.mul (K := F) a (NonAssocAlg.mul (K := F) b c) = NonAssocAlg.zero (K := F)) ∧
      (∀ (K : Type) [Field K] (ι : FieldHom F K) (B : Type) [NonAssocAlg K B],
        IsFiniteDim K B → ¬ Nonempty (AlgEmbedding F K ι A B)) := by
  refine ⟨DiagNilpAlg F, inferInstance,
    DiagNilpAlg.mul_comm,
    DiagNilpAlg.nilpotent_left,
    DiagNilpAlg.nilpotent_right,
    ?_⟩
  intro K _ ι B _ hfin ⟨emb⟩
  exact no_injective_mul_hom hfin emb.toFun emb.injective emb.map_zero emb.map_mul

end Dniester3105

#print axioms Dniester3105.linear_dependence_of_span
#print axioms Dniester3105.no_injective_mul_hom
#print axioms Dniester3105.dniester_3_105_counterexample
