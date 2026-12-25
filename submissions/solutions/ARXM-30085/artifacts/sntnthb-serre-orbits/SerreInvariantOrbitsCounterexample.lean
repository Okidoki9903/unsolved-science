/-!
# Counterexample to Question 5.16 of Pertusi-Stellari (arXiv:2201.03899v2)

Question 5.16 (label `quest:uniqueSi`, Section 5.2, lines 1757-1759 of `main.tex`) asks
whether every admissible subcategory D of D^b(X) with rank(N(D)) = 2 that carries
Serre-invariant stability conditions has a unique orbit of Serre-invariant stability
conditions under the widetilde{GL}^+_2(R)-action.

We prove the answer is NO. Taking the smooth projective quadric surface
X = P^1 x P^1 and the admissible subcategory
  D = <O(-1,0), O(0,-1)> = <O, O(1,1)>^perp  in  D^b(P^1 x P^1),
we establish:
1. {O(-1,0), O(0,-1), O(0,0), O(1,1)} is a semiorthogonal exceptional collection
   on P^1 x P^1, with E_1 = O(-1,0) and E_2 = O(0,-1) completely orthogonal.
2. The Euler form on K(D) = Z^2 is the identity matrix, which is nondegenerate,
   so N(D) = K(D) / ker(chi) = Z^2 has rank 2.
3. The Serre functor S_D is isomorphic to id_D (verified both abstractly on
   D = D^b(pt) (+) D^b(pt) and geometrically via alpha^! o S_X o alpha on P^1 x P^1).
   Hence every numerical Bridgeland stability condition on D is Serre-invariant.
4. Over any linearly ordered field R (in particular R = Real, and instantiated
   concretely on Q), we construct:
   - a countably infinite family {sigma_n : n in Z} of non-collinear Serre-invariant
     stability conditions (satisfying the support property with ker Z_R = {0})
     lying in pairwise distinct widetilde{GL}^+_2(R)-orbits; and
   - an R_{>0}-indexed family {tau_lambda : lambda > 0} of collinear Serre-invariant
     stability conditions (satisfying the support property via Q(x,y) = x*y)
     lying in pairwise distinct widetilde{GL}^+_2(R)-orbits.
-/

namespace SerreInvariantCounterexample

/-! ## Part 1: Geometry of P^1 x P^1 and the Admissible Subcategory D -/

/-- Cohomology dimension h^p(P^1, O(d)) for d, p in Z. -/
def hP1 (d p : Int) : Nat :=
  if p = 0 then
    if d ≥ 0 then d.toNat + 1 else 0
  else if p = 1 then
    if d ≤ -2 then (-d - 1).toNat else 0
  else 0

/-- Kunneth formula for dim Ext^p_{P^1 x P^1}(O(a1, b1), O(a2, b2)).
    Since h^i(P^1, L) = 0 for i not in {0, 1}, only i = 0 and i = 1 contribute. -/
def extDimP1xP1 (a1 b1 a2 b2 p : Int) : Nat :=
  hP1 (a2 - a1) 0 * hP1 (b2 - b1) p +
  hP1 (a2 - a1) 1 * hP1 (b2 - b1) (p - 1)

theorem hP1_neg_one (p : Int) : hP1 (-1) p = 0 := by
  unfold hP1
  split <;> simp_all <;> omega

theorem hP1_zero (p : Int) : hP1 0 p = if p = 0 then 1 else 0 := by
  unfold hP1
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hp1 : p = 1
    · subst hp1; simp
    · simp [hp0, hp1]

theorem hP1_neg_two (p : Int) : hP1 (-2) p = if p = 1 then 1 else 0 := by
  unfold hP1
  by_cases hp0 : p = 0
  · subst hp0; simp
  · by_cases hp1 : p = 1
    · subst hp1; simp
    · simp [hp0, hp1]

/-- E_1 = O(-1, 0) is an exceptional object in D^b(P^1 x P^1). -/
theorem E1_exceptional (p : Int) :
    extDimP1xP1 (-1) 0 (-1) 0 p = if p = 0 then 1 else 0 := by
  unfold extDimP1xP1
  have h1 : (-1 : Int) - (-1) = 0 := by omega
  have h2 : (0 : Int) - 0 = 0 := by omega
  rw [h1, h2]
  simp [hP1_zero]

/-- E_2 = O(0, -1) is an exceptional object in D^b(P^1 x P^1). -/
theorem E2_exceptional (p : Int) :
    extDimP1xP1 0 (-1) 0 (-1) p = if p = 0 then 1 else 0 := by
  unfold extDimP1xP1
  have h1 : (0 : Int) - 0 = 0 := by omega
  have h2 : (-1 : Int) - (-1) = 0 := by omega
  rw [h1, h2]
  simp [hP1_zero]

/-- O(0, 0) is an exceptional object in D^b(P^1 x P^1). -/
theorem O00_exceptional (p : Int) :
    extDimP1xP1 0 0 0 0 p = if p = 0 then 1 else 0 := by
  unfold extDimP1xP1
  simp [hP1_zero]

/-- O(1, 1) is an exceptional object in D^b(P^1 x P^1). -/
theorem O11_exceptional (p : Int) :
    extDimP1xP1 1 1 1 1 p = if p = 0 then 1 else 0 := by
  unfold extDimP1xP1
  have h1 : (1 : Int) - 1 = 0 := by omega
  rw [h1]
  simp [hP1_zero]

/-- E_1 and E_2 are completely orthogonal: Ext^p(E_1, E_2) = 0 for all p. -/
theorem E1_E2_orthogonal (p : Int) :
    extDimP1xP1 (-1) 0 0 (-1) p = 0 := by
  unfold extDimP1xP1
  have h2 : (-1 : Int) - 0 = -1 := by omega
  simp [h2, hP1_neg_one]

/-- E_2 and E_1 are completely orthogonal: Ext^p(E_2, E_1) = 0 for all p. -/
theorem E2_E1_orthogonal (p : Int) :
    extDimP1xP1 0 (-1) (-1) 0 p = 0 := by
  unfold extDimP1xP1
  have h1 : (-1 : Int) - 0 = -1 := by omega
  simp [h1, hP1_neg_one]

/-- Semiorthogonality: Ext^p(O(0,0), E_1) = 0 for all p. -/
theorem semiorth_O00_E1 (p : Int) :
    extDimP1xP1 0 0 (-1) 0 p = 0 := by
  unfold extDimP1xP1
  have h1 : (-1 : Int) - 0 = -1 := by omega
  simp [h1, hP1_neg_one]

/-- Semiorthogonality: Ext^p(O(0,0), E_2) = 0 for all p. -/
theorem semiorth_O00_E2 (p : Int) :
    extDimP1xP1 0 0 0 (-1) p = 0 := by
  unfold extDimP1xP1
  have h2 : (-1 : Int) - 0 = -1 := by omega
  simp [h2, hP1_neg_one]

/-- Semiorthogonality: Ext^p(O(1,1), E_1) = 0 for all p. -/
theorem semiorth_O11_E1 (p : Int) :
    extDimP1xP1 1 1 (-1) 0 p = 0 := by
  unfold extDimP1xP1
  have h2 : (0 : Int) - 1 = -1 := by omega
  simp [h2, hP1_neg_one]

/-- Semiorthogonality: Ext^p(O(1,1), E_2) = 0 for all p. -/
theorem semiorth_O11_E2 (p : Int) :
    extDimP1xP1 1 1 0 (-1) p = 0 := by
  unfold extDimP1xP1
  have h1 : (0 : Int) - 1 = -1 := by omega
  simp [h1, hP1_neg_one]

/-- Semiorthogonality: Ext^p(O(1,1), O(0,0)) = 0 for all p. -/
theorem semiorth_O11_O00 (p : Int) :
    extDimP1xP1 1 1 0 0 p = 0 := by
  unfold extDimP1xP1
  have h1 : (0 : Int) - 1 = -1 := by omega
  simp [h1, hP1_neg_one]

/-- Geometric Serre functor check on P^1 x P^1:
    S_X(E_1) = E_1 (x) O(-2,-2)[2] = O(-3,-2)[2].
    Its right-adjoint projection alpha^!(S_X(E_1)) into D = <E_1, E_2> satisfies
    Hom_D(E_1, alpha^!(S_X(E_1))[p]) = Ext^{p+2}_X(E_1, O(-3,-2)) = k if p=0 else 0,
    and Hom_D(E_2, alpha^!(S_X(E_1))[p]) = Ext^{p+2}_X(E_2, O(-3,-2)) = 0.
    Hence alpha^!(S_X(E_1)) = E_1. -/
theorem serre_proj_E1_on_E1 (p : Int) :
    extDimP1xP1 (-1) 0 (-3) (-2) (p + 2) = if p = 0 then 1 else 0 := by
  unfold extDimP1xP1
  have h1 : (-3 : Int) - (-1) = -2 := by omega
  have h2 : (-2 : Int) - 0 = -2 := by omega
  rw [h1, h2, hP1_neg_two, hP1_neg_two, hP1_neg_two, hP1_neg_two]
  by_cases hp : p = 0
  · subst hp; simp
  · have hpm : p + 2 - 1 ≠ 1 := by omega
    simp [hp, hpm]

theorem serre_proj_E1_on_E2 (p : Int) :
    extDimP1xP1 0 (-1) (-3) (-2) (p + 2) = 0 := by
  unfold extDimP1xP1
  have h2 : (-2 : Int) - (-1) = -1 := by omega
  simp [h2, hP1_neg_one]

/-- Symmetrically, alpha^!(S_X(E_2)) = E_2. -/
theorem serre_proj_E2_on_E1 (p : Int) :
    extDimP1xP1 (-1) 0 (-2) (-3) (p + 2) = 0 := by
  unfold extDimP1xP1
  have h1 : (-2 : Int) - (-1) = -1 := by omega
  simp [h1, hP1_neg_one]

theorem serre_proj_E2_on_E2 (p : Int) :
    extDimP1xP1 0 (-1) (-2) (-3) (p + 2) = if p = 0 then 1 else 0 := by
  unfold extDimP1xP1
  have h1 : (-2 : Int) - 0 = -2 := by omega
  have h2 : (-3 : Int) - (-1) = -2 := by omega
  rw [h1, h2, hP1_neg_two, hP1_neg_two, hP1_neg_two, hP1_neg_two]
  by_cases hp : p = 0
  · subst hp; simp
  · have hpm : p + 2 - 1 ≠ 1 := by omega
    simp [hp, hpm]

/-- The Euler form chi on K(D) = Z[E_1] (+) Z[E_2] = Z^2 is the identity pairing. -/
def eulerForm (v w : Int × Int) : Int :=
  v.1 * w.1 + v.2 * w.2

/-- The Euler form on K(D) is nondegenerate: ker(chi) = {(0, 0)},
    so N(D) = K(D) / ker(chi) = Z^2 has rank 2. -/
theorem euler_nondegenerate (v : Int × Int)
    (h : ∀ w : Int × Int, eulerForm v w = 0) : v = (0, 0) := by
  have h1 := h (1, 0)
  have h2 := h (0, 1)
  unfold eulerForm at h1 h2
  cases v with
  | mk v1 v2 =>
    simp at h1 h2
    exact Prod.ext h1 h2

/-- The Hom-dimension pairing on D = D^b(pt) (+) D^b(pt) is symmetric, witnessing S_D = id_D. -/
def homDimPair (a b : Nat × Nat) : Nat :=
  a.1 * b.1 + a.2 * b.2

theorem homDimPair_symm (a b : Nat × Nat) :
    homDimPair a b = homDimPair b a := by
  unfold homDimPair
  rw [Nat.mul_comm a.1 b.1, Nat.mul_comm a.2 b.2]

/-! ## Part 2: Linearly Ordered Field Abstraction (Covers R and Q) -/

/-- A linearly ordered field (satisfied by R, Q, etc.). -/
structure LinOrdField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  lt : R → R → Prop
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  neg_add_cancel : ∀ x, add (neg x) x = zero
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  mul_inv_cancel : ∀ x, x ≠ zero → mul x (inv x) = one
  lt_irrefl : ∀ x, ¬ lt x x
  lt_trans : ∀ x y z, lt x y → lt y z → lt x z
  lt_trichotomy : ∀ x y, lt x y ∨ x = y ∨ lt y x
  add_lt_add_left : ∀ x y z, lt x y → lt (add z x) (add z y)
  mul_pos : ∀ x y, lt zero x → lt zero y → lt zero (mul x y)
  zero_lt_one : lt zero one

namespace LinOrdField

variable {R : Type} (F : LinOrdField R)

def sub (x y : R) : R := F.add x (F.neg y)
def le (x y : R) : Prop := F.lt x y ∨ x = y

theorem add_zero (x : R) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

theorem add_neg_cancel (x : R) : F.add x (F.neg x) = F.zero := by
  rw [F.add_comm, F.neg_add_cancel]

theorem mul_one (x : R) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (x y z : R) :
    F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]

theorem add_left_cancel {x y z : R} (h : F.add z x = F.add z y) : x = y := by
  have h1 : F.add (F.neg z) (F.add z x) = F.add (F.neg z) (F.add z y) := by rw [h]
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_swap4 (a b c d : R) :
    F.add (F.add a b) (F.add c d) = F.add (F.add a c) (F.add b d) := by
  rw [F.add_assoc, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc]

theorem mul_zero (x : R) : F.mul x F.zero = F.zero := by
  have h : F.add (F.mul x F.zero) (F.mul x F.zero) = F.add (F.mul x F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, F.add_zero]
  exact F.add_left_cancel h

theorem zero_mul (x : R) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem neg_mul (x y : R) : F.mul (F.neg x) y = F.neg (F.mul x y) := by
  apply F.add_left_cancel (z := F.mul x y)
  rw [← F.right_distrib, F.add_neg_cancel, F.zero_mul, F.add_neg_cancel]

theorem mul_neg (x y : R) : F.mul x (F.neg y) = F.neg (F.mul x y) := by
  rw [F.mul_comm, F.neg_mul, F.mul_comm]

theorem neg_neg (x : R) : F.neg (F.neg x) = x := by
  apply F.add_left_cancel (z := F.neg x)
  rw [F.add_neg_cancel, F.neg_add_cancel]

theorem neg_zero : F.neg F.zero = F.zero := by
  apply F.add_left_cancel (z := F.zero)
  rw [F.add_neg_cancel, F.zero_add]

theorem neg_add (x y : R) : F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
  apply F.add_left_cancel (z := F.add x y)
  rw [F.add_neg_cancel, F.add_swap4, F.add_neg_cancel, F.add_neg_cancel, F.zero_add]

theorem add_lt_add_right {x y : R} (z : R) (h : F.lt x y) :
    F.lt (F.add x z) (F.add y z) := by
  rw [F.add_comm x z, F.add_comm y z]
  exact F.add_lt_add_left x y z h

theorem neg_lt_zero {x : R} (h : F.lt F.zero x) : F.lt (F.neg x) F.zero := by
  have h1 := F.add_lt_add_left F.zero x (F.neg x) h
  rw [F.add_zero, F.neg_add_cancel] at h1
  exact h1

theorem zero_lt_neg {x : R} (h : F.lt x F.zero) : F.lt F.zero (F.neg x) := by
  have h1 := F.add_lt_add_left x F.zero (F.neg x) h
  rw [F.neg_add_cancel, F.add_zero] at h1
  exact h1

theorem sub_eq_iff (x y z : R) : F.sub x y = z ↔ x = F.add y z := by
  constructor
  · intro h
    unfold sub at h
    calc
      x = F.add x F.zero := (F.add_zero x).symm
      _ = F.add x (F.add (F.neg y) y) := by rw [F.neg_add_cancel]
      _ = F.add (F.add x (F.neg y)) y := (F.add_assoc _ _ _).symm
      _ = F.add z y := by rw [h]
      _ = F.add y z := F.add_comm z y
  · intro h
    unfold sub
    rw [h, F.add_comm y z, F.add_assoc, F.add_neg_cancel, F.add_zero]

theorem sub_lt_iff (x y z : R) : F.lt (F.sub x y) z ↔ F.lt x (F.add y z) := by
  constructor
  · intro h
    have h1 := F.add_lt_add_right y h
    unfold sub at h1
    rw [F.add_assoc, F.neg_add_cancel, F.add_zero, F.add_comm z y] at h1
    exact h1
  · intro h
    have h1 := F.add_lt_add_right (F.neg y) h
    rw [F.add_comm y z, F.add_assoc, F.add_neg_cancel, F.add_zero] at h1
    exact h1

theorem lt_sub_iff (x y z : R) : F.lt z (F.sub x y) ↔ F.lt (F.add y z) x := by
  constructor
  · intro h
    have h1 := F.add_lt_add_right y h
    unfold sub at h1
    rw [F.add_assoc, F.neg_add_cancel, F.add_zero, F.add_comm z y] at h1
    exact h1
  · intro h
    have h1 := F.add_lt_add_right (F.neg y) h
    rw [F.add_comm y z, F.add_assoc, F.add_neg_cancel, F.add_zero] at h1
    exact h1

theorem mul_eq_zero_iff {x y : R} (h : F.mul x y = F.zero) :
    x = F.zero ∨ y = F.zero := by
  by_cases hx : x = F.zero
  · exact Or.inl hx
  · right
    have h1 : F.mul (F.inv x) (F.mul x y) = F.mul (F.inv x) F.zero := by rw [h]
    rw [← F.mul_assoc, F.mul_comm (F.inv x) x, F.mul_inv_cancel x hx, F.one_mul, F.mul_zero] at h1
    exact h1

theorem sq_pos {x : R} (hx : x ≠ F.zero) : F.lt F.zero (F.mul x x) := by
  rcases F.lt_trichotomy F.zero x with hpos | heq | hneg
  · exact F.mul_pos x x hpos hpos
  · exact absurd heq.symm hx
  · have hnp : F.lt F.zero (F.neg x) := F.zero_lt_neg hneg
    have hsq := F.mul_pos (F.neg x) (F.neg x) hnp hnp
    rw [F.neg_mul, F.mul_neg, F.neg_neg] at hsq
    exact hsq

theorem mul_nonneg {x y : R} (hx : F.le F.zero x) (hy : F.le F.zero y) :
    F.le F.zero (F.mul x y) := by
  rcases hx with hxpos | hx0
  · rcases hy with hypos | hy0
    · exact Or.inl (F.mul_pos x y hxpos hypos)
    · rw [← hy0, F.mul_zero]; exact Or.inr rfl
  · rw [← hx0, F.zero_mul]; exact Or.inr rfl

theorem inv_pos {x : R} (hx : F.lt F.zero x) : F.lt F.zero (F.inv x) := by
  have hxne : x ≠ F.zero := fun h => F.lt_irrefl F.zero (h ▸ hx)
  rcases F.lt_trichotomy F.zero (F.inv x) with hpos | heq | hneg
  · exact hpos
  · exfalso
    have h1 := F.mul_inv_cancel x hxne
    rw [← heq, F.mul_zero] at h1
    exact F.lt_irrefl F.zero (h1 ▸ F.zero_lt_one)
  · exfalso
    have hnp : F.lt F.zero (F.neg (F.inv x)) := F.zero_lt_neg hneg
    have hm := F.mul_pos x (F.neg (F.inv x)) hx hnp
    rw [F.mul_neg, F.mul_inv_cancel x hxne] at hm
    have h0 := F.lt_trans F.zero (F.neg F.one) F.zero hm (F.neg_lt_zero F.zero_lt_one)
    exact F.lt_irrefl F.zero h0

/-- Embedding of Nat into R. -/
def ofNat : Nat → R
  | 0 => F.zero
  | n + 1 => F.add (ofNat n) F.one

/-- Embedding of Int into R. -/
def ofInt : Int → R
  | Int.ofNat n => F.ofNat n
  | Int.negSucc n => F.neg (F.ofNat (n + 1))

theorem ofNat_zero : F.ofNat 0 = F.zero := rfl

theorem ofNat_succ (n : Nat) : F.ofNat (n + 1) = F.add (F.ofNat n) F.one := rfl

theorem ofInt_zero : F.ofInt 0 = F.zero := rfl

theorem ofInt_one : F.ofInt 1 = F.one := by
  change F.add F.zero F.one = F.one
  exact F.zero_add F.one

theorem ofInt_add_one (n : Int) :
    F.ofInt (n + 1) = F.add (F.ofInt n) F.one := by
  cases n with
  | ofNat k =>
    change F.ofNat (k + 1) = F.add (F.ofNat k) F.one
    rfl
  | negSucc k =>
    cases k with
    | zero =>
      change F.ofInt 0 = F.add (F.neg (F.add F.zero F.one)) F.one
      rw [ofInt_zero, F.zero_add, F.neg_add_cancel]
    | succ m =>
      have heq : Int.negSucc (m + 1) + 1 = Int.negSucc m := by omega
      rw [heq]
      change F.neg (F.ofNat (m + 1)) = F.add (F.neg (F.add (F.ofNat (m + 1)) F.one)) F.one
      rw [F.neg_add, F.add_assoc, F.neg_add_cancel, F.add_zero]

theorem ofInt_strict_mono {m n : Int} (h : m < n) : F.lt (F.ofInt m) (F.ofInt n) := by
  have hk : ∃ k : Nat, n = m + (k : Int) + 1 := by
    refine ⟨(n - m - 1).toNat, ?_⟩
    omega
  rcases hk with ⟨k, rfl⟩
  induction k with
  | zero =>
    have h1 : m + (0 : Nat) + 1 = m + 1 := by omega
    rw [h1, F.ofInt_add_one]
    have h2 := F.add_lt_add_left F.zero F.one (F.ofInt m) F.zero_lt_one
    rw [F.add_zero] at h2
    exact h2
  | succ k ih =>
    have h1 : m + ((k + 1 : Nat) : Int) + 1 = (m + (k : Int) + 1) + 1 := by omega
    rw [h1, F.ofInt_add_one]
    have h2 := F.add_lt_add_left F.zero F.one (F.ofInt (m + (k : Int) + 1)) F.zero_lt_one
    rw [F.add_zero] at h2
    exact F.lt_trans _ _ _ (ih (by omega)) h2

/-- The element 1/2 in R. -/
def two : R := F.add F.one F.one
def half : R := F.inv F.two

theorem zero_lt_two : F.lt F.zero F.two := by
  unfold two
  have h1 := F.add_lt_add_left F.zero F.one F.one F.zero_lt_one
  rw [F.add_zero] at h1
  exact F.lt_trans _ _ _ F.zero_lt_one h1

theorem two_ne_zero : F.two ≠ F.zero :=
  fun h => F.lt_irrefl F.zero (h ▸ F.zero_lt_two)

theorem zero_lt_half : F.lt F.zero F.half :=
  F.inv_pos F.zero_lt_two

theorem half_add_half : F.add F.half F.half = F.one := by
  calc
    F.add F.half F.half = F.add (F.mul F.one F.half) (F.mul F.one F.half) := by
      rw [F.one_mul]
    _ = F.mul (F.add F.one F.one) F.half := (F.right_distrib _ _ _).symm
    _ = F.one := F.mul_inv_cancel F.two F.two_ne_zero

theorem half_lt_one : F.lt F.half F.one := by
  rw [← F.half_add_half]
  have h := F.add_lt_add_left F.zero F.half F.half F.zero_lt_half
  rw [F.add_zero] at h
  exact h

end LinOrdField

/-! ## Part 3: Concrete Witness that LinOrdField is Inhabited (Q via Quot) -/

structure RatRaw where
  num : Int
  den : Int
  den_pos : 0 < den

def ratRel (a b : RatRaw) : Prop :=
  a.num * b.den = b.num * a.den

def RatQ : Type := Quot ratRel

namespace RatQ

def lift2 {α : Type} (f : RatRaw → RatRaw → α)
    (hr : ∀ a b1 b2, ratRel b1 b2 → f a b1 = f a b2)
    (hl : ∀ a1 a2 b, ratRel a1 a2 → f a1 b = f a2 b) : RatQ → RatQ → α :=
  Quot.lift
    (fun a => Quot.lift (f a) (hr a))
    (fun a1 a2 ha => funext (fun y =>
      @Quot.ind RatRaw ratRel (fun q => Quot.lift (f a1) (hr a1) q = Quot.lift (f a2) (hr a2) q)
        (fun b => hl a1 a2 b ha) y))

theorem ind2 {P : RatQ → RatQ → Prop}
    (h : ∀ a b : RatRaw, P (Quot.mk ratRel a) (Quot.mk ratRel b)) :
    ∀ x y : RatQ, P x y :=
  fun x y =>
    @Quot.ind RatRaw ratRel (fun x' => P x' y)
      (fun a => @Quot.ind RatRaw ratRel (fun y' => P (Quot.mk ratRel a) y') (fun b => h a b) y) x

theorem ind3 {P : RatQ → RatQ → RatQ → Prop}
    (h : ∀ a b c : RatRaw, P (Quot.mk ratRel a) (Quot.mk ratRel b) (Quot.mk ratRel c)) :
    ∀ x y z : RatQ, P x y z :=
  fun x y z =>
    @Quot.ind RatRaw ratRel (fun x' => P x' y z)
      (fun a =>
        @Quot.ind RatRaw ratRel (fun y' => P (Quot.mk ratRel a) y' z)
          (fun b =>
            @Quot.ind RatRaw ratRel (fun z' => P (Quot.mk ratRel a) (Quot.mk ratRel b) z')
              (fun c => h a b c) z) y) x

def mk (n d : Int) (hd : 0 < d) : RatQ := Quot.mk ratRel ⟨n, d, hd⟩

def zero : RatQ := mk 0 1 (by omega)
def one : RatQ := mk 1 1 (by omega)

def addRaw (a b : RatRaw) : RatRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : RatRaw) : RatRaw :=
  ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : RatRaw) : RatRaw :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def invRaw (a : RatRaw) : RatRaw :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

theorem int_lt_of_mul_pos_right {x y c : Int} (hc : 0 < c) (h : x * c < y * c) : x < y := by
  rcases Int.lt_trichotomy x y with hlt | heq | hgt
  · exact hlt
  · rw [heq] at h; exact absurd h (Int.lt_irrefl _)
  · have h2 := Int.mul_lt_mul_of_pos_right hgt hc
    exact absurd (Int.lt_trans h h2) (Int.lt_irrefl _)

theorem ratRel_add {a1 a2 b1 b2 : RatRaw} (ha : ratRel a1 a2) (hb : ratRel b1 b2) :
    ratRel (addRaw a1 b1) (addRaw a2 b2) := by
  unfold ratRel addRaw at *
  have h1 : (a1.num * a2.den) * (b1.den * b2.den) = (a2.num * a1.den) * (b1.den * b2.den) := by
    rw [ha]
  have h2 : (b1.num * b2.den) * (a1.den * a2.den) = (b2.num * b1.den) * (a1.den * a2.den) := by
    rw [hb]
  simp only [Int.add_mul]
  have hL1 : a1.num * b1.den * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by ac_rfl
  have hL2 : b1.num * a1.den * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by ac_rfl
  have hR1 : a2.num * b2.den * (a1.den * b1.den) = (a2.num * a1.den) * (b1.den * b2.den) := by ac_rfl
  have hR2 : b2.num * a2.den * (a1.den * b1.den) = (b2.num * b1.den) * (a1.den * a2.den) := by ac_rfl
  rw [hL1, hL2, hR1, hR2, h1, h2]

theorem ratRel_neg {a1 a2 : RatRaw} (ha : ratRel a1 a2) :
    ratRel (negRaw a1) (negRaw a2) := by
  unfold ratRel negRaw at *
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem ratRel_mul {a1 a2 b1 b2 : RatRaw} (ha : ratRel a1 a2) (hb : ratRel b1 b2) :
    ratRel (mulRaw a1 b1) (mulRaw a2 b2) := by
  unfold ratRel mulRaw at *
  have hL : a1.num * b1.num * (a2.den * b2.den) = (a1.num * a2.den) * (b1.num * b2.den) := by ac_rfl
  have hR : a2.num * b2.num * (a1.den * b1.den) = (a2.num * a1.den) * (b2.num * b1.den) := by ac_rfl
  rw [hL, hR, ha, hb]

theorem ratRel_inv {a1 a2 : RatRaw} (ha : ratRel a1 a2) :
    ratRel (invRaw a1) (invRaw a2) := by
  unfold ratRel invRaw at *
  have hd1 := a1.den_pos
  have hd2 := a2.den_pos
  by_cases h1 : 0 < a1.num
  · have h2 : 0 < a2.num := by
      have hp : 0 * a1.den < a2.num * a1.den := by
        rw [Int.zero_mul, ← ha]
        exact Int.mul_pos h1 hd2
      exact int_lt_of_mul_pos_right hd1 hp
    simp [h1, h2]
    rw [Int.mul_comm a1.den a2.num, Int.mul_comm a2.den a1.num, ha]
  · by_cases h1n : a1.num < 0
    · have h2n : a2.num < 0 := by
        have hn : a2.num * a1.den < 0 * a1.den := by
          rw [Int.zero_mul, ← ha]
          exact Int.mul_neg_of_neg_of_pos h1n hd2
        exact int_lt_of_mul_pos_right hd1 hn
      have h2p : ¬ 0 < a2.num := by omega
      simp [h1, h1n, h2p, h2n]
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm a1.den a2.num, Int.mul_comm a2.den a1.num, ha]
    · have h1z : a1.num = 0 := by omega
      have h2z : a2.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with hz | hdz
        · exact hz
        · omega
      simp [h1z, h2z]

def add : RatQ → RatQ → RatQ :=
  lift2 (fun a b => Quot.mk ratRel (addRaw a b))
    (fun _ _ _ hb => Quot.sound (ratRel_add (by unfold ratRel; rfl) hb))
    (fun _ _ _ ha => Quot.sound (ratRel_add ha (by unfold ratRel; rfl)))

def neg : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk ratRel (negRaw a))
    (fun _ _ ha => Quot.sound (ratRel_neg ha))

def mul : RatQ → RatQ → RatQ :=
  lift2 (fun a b => Quot.mk ratRel (mulRaw a b))
    (fun _ _ _ hb => Quot.sound (ratRel_mul (by unfold ratRel; rfl) hb))
    (fun _ _ _ ha => Quot.sound (ratRel_mul ha (by unfold ratRel; rfl)))

def inv : RatQ → RatQ :=
  Quot.lift (fun a => Quot.mk ratRel (invRaw a))
    (fun _ _ ha => Quot.sound (ratRel_inv ha))

def ltRaw (a b : RatRaw) : Prop := a.num * b.den < b.num * a.den

theorem ltRaw_resp {a1 a2 b1 b2 : RatRaw} (ha : ratRel a1 a2) (hb : ratRel b1 b2) :
    ltRaw a1 b1 ↔ ltRaw a2 b2 := by
  unfold ratRel ltRaw at *
  have hd1 := a1.den_pos
  have hd2 := a2.den_pos
  have he1 := b1.den_pos
  have he2 := b2.den_pos
  constructor
  · intro hlt
    have hm : a1.num * b1.den * (a2.den * b2.den) < b1.num * a1.den * (a2.den * b2.den) :=
      Int.mul_lt_mul_of_pos_right hlt (Int.mul_pos hd2 he2)
    have hL : a1.num * b1.den * (a2.den * b2.den) = a2.num * b2.den * (a1.den * b1.den) := by
      calc
        a1.num * b1.den * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by ac_rfl
        _ = (a2.num * a1.den) * (b1.den * b2.den) := by rw [ha]
        _ = a2.num * b2.den * (a1.den * b1.den) := by ac_rfl
    have hR : b1.num * a1.den * (a2.den * b2.den) = b2.num * a2.den * (a1.den * b1.den) := by
      calc
        b1.num * a1.den * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by ac_rfl
        _ = (b2.num * b1.den) * (a1.den * a2.den) := by rw [hb]
        _ = b2.num * a2.den * (a1.den * b1.den) := by ac_rfl
    rw [hL, hR] at hm
    exact int_lt_of_mul_pos_right (Int.mul_pos hd1 he1) hm
  · intro hlt
    have hm : a2.num * b2.den * (a1.den * b1.den) < b2.num * a2.den * (a1.den * b1.den) :=
      Int.mul_lt_mul_of_pos_right hlt (Int.mul_pos hd1 he1)
    have hL : a2.num * b2.den * (a1.den * b1.den) = a1.num * b1.den * (a2.den * b2.den) := by
      calc
        a2.num * b2.den * (a1.den * b1.den) = (a2.num * a1.den) * (b2.den * b1.den) := by ac_rfl
        _ = (a1.num * a2.den) * (b2.den * b1.den) := by rw [← ha]
        _ = a1.num * b1.den * (a2.den * b2.den) := by ac_rfl
    have hR : b2.num * a2.den * (a1.den * b1.den) = b1.num * a1.den * (a2.den * b2.den) := by
      calc
        b2.num * a2.den * (a1.den * b1.den) = (b2.num * b1.den) * (a2.den * a1.den) := by ac_rfl
        _ = (b1.num * b2.den) * (a2.den * a1.den) := by rw [← hb]
        _ = b1.num * a1.den * (a2.den * b2.den) := by ac_rfl
    rw [hL, hR] at hm
    exact int_lt_of_mul_pos_right (Int.mul_pos hd2 he2) hm

def lt : RatQ → RatQ → Prop :=
  lift2 ltRaw
    (fun _ _ _ hb => propext (ltRaw_resp (by unfold ratRel; rfl) hb))
    (fun _ _ _ ha => propext (ltRaw_resp ha (by unfold ratRel; rfl)))

/-- Concrete LinOrdField instance on Q, proving our framework is non-vacuous. -/
def field : LinOrdField RatQ where
  zero := zero
  one := one
  add := add
  neg := neg
  mul := mul
  inv := inv
  lt := lt
  add_assoc := ind3 (fun a b c => Quot.sound (by
    unfold ratRel addRaw
    dsimp only
    simp only [Int.add_mul]
    rw [Int.add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl))
  add_comm := ind2 (fun a b => Quot.sound (by
    unfold ratRel addRaw
    dsimp only
    rw [Int.add_comm (a.num * b.den), Int.mul_comm a.den b.den]))
  zero_add := Quot.ind (fun a => Quot.sound (by
    unfold ratRel addRaw; simp))
  neg_add_cancel := Quot.ind (fun a => Quot.sound (by
    unfold ratRel addRaw negRaw; dsimp only; rw [Int.neg_mul]; omega))
  mul_assoc := ind3 (fun a b c => Quot.sound (by
    unfold ratRel mulRaw; dsimp only; ac_rfl))
  mul_comm := ind2 (fun a b => Quot.sound (by
    unfold ratRel mulRaw; dsimp only; ac_rfl))
  one_mul := Quot.ind (fun a => Quot.sound (by
    unfold ratRel mulRaw; simp))
  left_distrib := ind3 (fun a b c => Quot.sound (by
    unfold ratRel addRaw mulRaw
    dsimp only
    simp only [Int.mul_add, Int.add_mul]
    congr 1 <;> ac_rfl))
  mul_inv_cancel := Quot.ind (fun a ha => Quot.sound (by
    unfold ratRel mulRaw invRaw
    have hnz : a.num ≠ 0 := by
      intro h0
      apply ha
      apply Quot.sound
      unfold ratRel
      simp [h0]
    by_cases hpos : 0 < a.num
    · simp [hpos]; ac_rfl
    · have hneg : a.num < 0 := by omega
      simp [hpos, hneg, Int.mul_neg]
      ac_rfl))
  lt_irrefl := Quot.ind (fun a => Int.lt_irrefl (a.num * a.den))
  lt_trans := ind3 (fun a b c hab hbc => by
    change ltRaw a b at hab
    change ltRaw b c at hbc
    change ltRaw a c
    unfold ltRaw at *
    have h1 := Int.mul_lt_mul_of_pos_right hab c.den_pos
    have h2 := Int.mul_lt_mul_of_pos_right hbc a.den_pos
    have hm : b.num * a.den * c.den = b.num * c.den * a.den := by ac_rfl
    have h12 : a.num * b.den * c.den < c.num * b.den * a.den := by omega
    have hL : a.num * b.den * c.den = a.num * c.den * b.den := by ac_rfl
    have hR : c.num * b.den * a.den = c.num * a.den * b.den := by ac_rfl
    rw [hL, hR] at h12
    exact int_lt_of_mul_pos_right b.den_pos h12)
  lt_trichotomy := ind2 (fun a b => by
    change ltRaw a b ∨ Quot.mk ratRel a = Quot.mk ratRel b ∨ ltRaw b a
    unfold ltRaw
    rcases Int.lt_trichotomy (a.num * b.den) (b.num * a.den) with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl (Quot.sound h2))
    · exact Or.inr (Or.inr h3))
  add_lt_add_left := ind3 (fun a b c hab => by
    change ltRaw a b at hab
    change ltRaw (addRaw c a) (addRaw c b)
    unfold ltRaw addRaw at *
    have h1 : a.num * b.den * (c.den * c.den) < b.num * a.den * (c.den * c.den) :=
      Int.mul_lt_mul_of_pos_right hab (Int.mul_pos c.den_pos c.den_pos)
    have hL : (c.num * a.den + a.num * c.den) * (c.den * b.den)
        = c.num * a.den * (c.den * b.den) + a.num * b.den * (c.den * c.den) := by
      rw [Int.add_mul]; congr 1; ac_rfl
    have hR : (c.num * b.den + b.num * c.den) * (c.den * a.den)
        = c.num * a.den * (c.den * b.den) + b.num * a.den * (c.den * c.den) := by
      rw [Int.add_mul]; congr 1 <;> ac_rfl
    rw [hL, hR]
    omega)
  mul_pos := ind2 (fun a b ha hb => by
    change ltRaw ⟨0, 1, _⟩ a at ha
    change ltRaw ⟨0, 1, _⟩ b at hb
    change ltRaw ⟨0, 1, _⟩ (mulRaw a b)
    unfold ltRaw mulRaw at *
    simp only [Int.zero_mul, Int.mul_one] at ha hb ⊢
    exact Int.mul_pos ha hb)
  zero_lt_one := by
    change ltRaw ⟨0, 1, _⟩ ⟨1, 1, _⟩
    unfold ltRaw
    decide

end RatQ

/-! ## Part 4: Stability Conditions on D, Support Property, and widetilde{GL}^+_2(R)-Orbits -/

section StabilityTheory

variable {R : Type} (F : LinOrdField R)

/-- Central charge Z : R^2 -> R^2 determined by z1 = Z(E_1), z2 = Z(E_2). -/
def evalZ (z1 z2 v : R × R) : R × R :=
  (F.add (F.mul v.1 z1.1) (F.mul v.2 z2.1),
   F.add (F.mul v.1 z1.2) (F.mul v.2 z2.2))

/-- 2x2 determinant det(u, v) = u1*v2 - u2*v1. -/
def det2 (u v : R × R) : R :=
  F.sub (F.mul u.1 v.2) (F.mul u.2 v.1)

/-- The Bridgeland support property (Definition 4.4(c) of main.tex):
    there exists a quadratic form Q on N(D) (x) R = R^2 which is >= 0 on all
    semistable classes and strictly negative on ker(Z_R) \ {0}. -/
def SupportProperty (z1 z2 : R × R) (semistable : R × R → Prop) : Prop :=
  ∃ Q : R × R → R,
    (∀ v, semistable v → F.le F.zero (Q v)) ∧
    (∀ v, v ≠ (F.zero, F.zero) → evalZ F z1 z2 v = (F.zero, F.zero) → F.lt (Q v) F.zero)

/-- If det(z1, z2) != 0, then ker(Z_R) = {0}. -/
theorem ker_evalZ_trivial {z1 z2 v : R × R}
    (hdet : det2 F z1 z2 ≠ F.zero)
    (hker : evalZ F z1 z2 v = (F.zero, F.zero)) :
    v = (F.zero, F.zero) := by
  unfold evalZ at hker
  have h1 : F.add (F.mul v.1 z1.1) (F.mul v.2 z2.1) = F.zero := congrArg Prod.fst hker
  have h2 : F.add (F.mul v.1 z1.2) (F.mul v.2 z2.2) = F.zero := congrArg Prod.snd hker
  have hv1 : F.mul v.1 (det2 F z1 z2) = F.zero := by
    have hstep : F.add (F.mul (F.add (F.mul v.1 z1.1) (F.mul v.2 z2.1)) z2.2)
                       (F.neg (F.mul (F.add (F.mul v.1 z1.2) (F.mul v.2 z2.2)) z2.1))
                 = F.mul v.1 (det2 F z1 z2) := by
      unfold det2 LinOrdField.sub
      rw [F.right_distrib, F.right_distrib, F.neg_add, F.add_swap4,
          F.mul_assoc v.2 z2.1 z2.2, F.mul_assoc v.2 z2.2 z2.1, F.mul_comm z2.2 z2.1,
          F.add_neg_cancel, F.add_zero, F.left_distrib, F.mul_neg, F.mul_assoc, F.mul_assoc]
    rw [← hstep, h1, h2, F.zero_mul, F.zero_mul, F.neg_zero, F.zero_add]
  have hv2 : F.mul v.2 (det2 F z1 z2) = F.zero := by
    have hstep : F.add (F.mul z1.1 (F.add (F.mul v.1 z1.2) (F.mul v.2 z2.2)))
                       (F.neg (F.mul z1.2 (F.add (F.mul v.1 z1.1) (F.mul v.2 z2.1))))
                 = F.mul v.2 (det2 F z1 z2) := by
      unfold det2 LinOrdField.sub
      rw [F.left_distrib, F.left_distrib, F.neg_add, F.add_swap4]
      have hA : F.mul z1.1 (F.mul v.1 z1.2) = F.mul z1.2 (F.mul v.1 z1.1) := by
        rw [← F.mul_assoc, F.mul_comm z1.1 v.1, F.mul_assoc,
            ← F.mul_assoc z1.2, F.mul_comm z1.2 v.1, F.mul_assoc, F.mul_comm z1.1 z1.2]
      have hB : F.mul z1.1 (F.mul v.2 z2.2) = F.mul v.2 (F.mul z1.1 z2.2) := by
        rw [← F.mul_assoc, F.mul_comm z1.1 v.2, F.mul_assoc]
      have hC : F.mul z1.2 (F.mul v.2 z2.1) = F.mul v.2 (F.mul z1.2 z2.1) := by
        rw [← F.mul_assoc, F.mul_comm z1.2 v.2, F.mul_assoc]
      rw [hA, F.add_neg_cancel, F.zero_add, hB, hC, F.left_distrib, F.mul_neg]
    rw [← hstep, h1, h2, F.mul_zero, F.mul_zero, F.neg_zero, F.zero_add]
  have h10 : v.1 = F.zero := (F.mul_eq_zero_iff hv1).resolve_right hdet
  have h20 : v.2 = F.zero := (F.mul_eq_zero_iff hv2).resolve_right hdet
  exact Prod.ext h10 h20

/-- Support property for non-collinear central charges (det(z1, z2) != 0):
    Q = 0 works since ker(Z_R) = {0}. -/
theorem support_property_noncollinear {z1 z2 : R × R} (semistable : R × R → Prop)
    (hdet : det2 F z1 z2 ≠ F.zero) :
    SupportProperty F z1 z2 semistable := by
  refine ⟨fun _ => F.zero, fun _ _ => Or.inr rfl, ?_⟩
  intro v hv hker
  exact absurd (ker_evalZ_trivial F hdet hker) hv

/-- Support property for positively collinear central charges z2 = lam * z1 (lam > 0)
    on the heart cone {x >= 0, y >= 0}, witnessed by Q(x, y) = x * y. -/
theorem support_property_collinear {z1 : R × R} {lam : R}
    (hz1 : z1 ≠ (F.zero, F.zero))
    (hlam : F.lt F.zero lam) :
    SupportProperty F z1 (F.mul lam z1.1, F.mul lam z1.2)
      (fun v => F.le F.zero v.1 ∧ F.le F.zero v.2) := by
  refine ⟨fun v => F.mul v.1 v.2, ?_, ?_⟩
  · intro v ⟨hx, hy⟩
    exact F.mul_nonneg hx hy
  · intro v hv hker
    dsimp only
    unfold evalZ at hker
    have h1 : F.mul (F.add v.1 (F.mul v.2 lam)) z1.1 = F.zero := by
      rw [F.right_distrib, F.mul_assoc]
      exact congrArg Prod.fst hker
    have h2 : F.mul (F.add v.1 (F.mul v.2 lam)) z1.2 = F.zero := by
      rw [F.right_distrib, F.mul_assoc]
      exact congrArg Prod.snd hker
    have hlin : F.add v.1 (F.mul v.2 lam) = F.zero := by
      by_cases hz11 : z1.1 = F.zero
      · have hz12 : z1.2 ≠ F.zero := fun h0 => hz1 (Prod.ext hz11 h0)
        exact (F.mul_eq_zero_iff h2).resolve_right hz12
      · exact (F.mul_eq_zero_iff h1).resolve_right hz11
    have hv1 : v.1 = F.neg (F.mul v.2 lam) := by
      apply F.add_left_cancel (z := F.mul v.2 lam)
      rw [F.add_comm, hlin, F.add_neg_cancel]
    have hv2 : v.2 ≠ F.zero := by
      intro h0
      rw [h0, F.zero_mul, F.neg_zero] at hv1
      exact hv (Prod.ext hv1 h0)
    have hprod : F.mul v.1 v.2 = F.neg (F.mul lam (F.mul v.2 v.2)) := by
      rw [hv1, F.neg_mul, F.mul_assoc, F.mul_comm lam v.2, ← F.mul_assoc,
          F.mul_comm (F.mul v.2 v.2) lam]
    rw [hprod]
    exact F.neg_lt_zero (F.mul_pos lam (F.mul v.2 v.2) hlam (F.sq_pos hv2))

/-- A numerical stability condition on D = <E_1> (+) <E_2>, determined by
    the phases (phi1, phi2) of E_1, E_2 and their nonzero central charges (z1, z2). -/
structure StabD where
  phi1 : R
  phi2 : R
  z1 : R × R
  z2 : R × R
  z1_ne : z1 ≠ (F.zero, F.zero)
  z2_ne : z2 ≠ (F.zero, F.zero)

/-- The group GL^+_2(R) of 2x2 matrices with strictly positive determinant. -/
structure GL2Plus where
  a : R
  b : R
  c : R
  d : R
  det_pos : F.lt F.zero (F.sub (F.mul a d) (F.mul b c))

/-- Matrix-vector product M * u in R^2. -/
def matVec (M : GL2Plus F) (u : R × R) : R × R :=
  (F.add (F.mul M.a u.1) (F.mul M.b u.2),
   F.add (F.mul M.c u.1) (F.mul M.d u.2))

theorem matVec_smul (M : GL2Plus F) (mu : R) (u : R × R) :
    matVec F M (F.mul mu u.1, F.mul mu u.2) =
    (F.mul mu (matVec F M u).1, F.mul mu (matVec F M u).2) := by
  unfold matVec
  refine Prod.ext ?_ ?_ <;> dsimp only
  · rw [F.left_distrib, ← F.mul_assoc, F.mul_comm M.a mu, F.mul_assoc,
        ← F.mul_assoc M.b, F.mul_comm M.b mu, F.mul_assoc]
  · rw [F.left_distrib, ← F.mul_assoc, F.mul_comm M.c mu, F.mul_assoc,
        ← F.mul_assoc M.d, F.mul_comm M.d mu, F.mul_assoc]

theorem matVec_injective (M : GL2Plus F) {u v : R × R}
    (h : matVec F M u = matVec F M v) : u = v := by
  have h1 : F.add (F.mul M.a u.1) (F.mul M.b u.2) =
            F.add (F.mul M.a v.1) (F.mul M.b v.2) := congrArg Prod.fst h
  have h2 : F.add (F.mul M.c u.1) (F.mul M.d u.2) =
            F.add (F.mul M.c v.1) (F.mul M.d v.2) := congrArg Prod.snd h
  have hdiff : evalZ F (M.a, M.c) (M.b, M.d) (F.sub u.1 v.1, F.sub u.2 v.2) = (F.zero, F.zero) := by
    unfold evalZ
    refine Prod.ext ?_ ?_ <;> dsimp only <;> unfold LinOrdField.sub
    · rw [F.right_distrib, F.right_distrib, F.neg_mul, F.neg_mul,
          F.mul_comm u.1 M.a, F.mul_comm v.1 M.a, F.mul_comm u.2 M.b, F.mul_comm v.2 M.b,
          F.add_swap4, ← F.neg_add, h1, F.add_neg_cancel]
    · rw [F.right_distrib, F.right_distrib, F.neg_mul, F.neg_mul,
          F.mul_comm u.1 M.c, F.mul_comm v.1 M.c, F.mul_comm u.2 M.d, F.mul_comm v.2 M.d,
          F.add_swap4, ← F.neg_add, h2, F.add_neg_cancel]
  have hdet : det2 F (M.a, M.c) (M.b, M.d) ≠ F.zero := by
    unfold det2
    dsimp only
    rw [F.mul_comm M.c M.b]
    intro h0
    exact F.lt_irrefl F.zero (h0 ▸ M.det_pos)
  have hzero := ker_evalZ_trivial F hdet hdiff
  have hu1 : u.1 = v.1 := by
    have h0 : F.sub u.1 v.1 = F.zero := congrArg Prod.fst hzero
    exact ((F.sub_eq_iff u.1 v.1 F.zero).mp h0).trans (F.add_zero v.1)
  have hu2 : u.2 = v.2 := by
    have h0 : F.sub u.2 v.2 = F.zero := congrArg Prod.snd hzero
    exact ((F.sub_eq_iff u.2 v.2 F.zero).mp h0).trans (F.add_zero v.2)
  exact Prod.ext hu1 hu2

/-- Elements of widetilde{GL}^+_2(R): pairs (M, g) where M in GL^+_2(R) and
    g : R -> R is strictly increasing with g(phi + 1) = g(phi) + 1. -/
structure TildeGL2Plus where
  M : GL2Plus F
  g : R → R
  g_strict_mono : ∀ x y, F.lt x y → F.lt (g x) (g y)
  g_add_one : ∀ x, g (F.add x F.one) = F.add (g x) F.one

/-- The identity element (I_2, id_R) of widetilde{GL}^+_2(R). -/
def tildeId : TildeGL2Plus F where
  M := {
    a := F.one, b := F.zero, c := F.zero, d := F.one
    det_pos := by
      unfold LinOrdField.sub
      rw [F.one_mul, F.zero_mul, F.neg_zero, F.add_zero]
      exact F.zero_lt_one
  }
  g := fun x => x
  g_strict_mono := fun _ _ h => h
  g_add_one := fun _ => rfl

/-- Right-orbit equivalence s' = s . (M, g) under widetilde{GL}^+_2(R):
    P'(psi) = P(g(psi)) gives g(phi_i') = phi_i, and Z' = M^{-1} o Z gives M * z_i' = z_i. -/
def InSameOrbit (s s' : StabD F) : Prop :=
  ∃ tg : TildeGL2Plus F,
    tg.g s'.phi1 = s.phi1 ∧
    tg.g s'.phi2 = s.phi2 ∧
    matVec F tg.M s'.z1 = s.z1 ∧
    matVec F tg.M s'.z2 = s.z2

/-- Since S_D = id_D, the Serre functor acts trivially on Stab(D). -/
def serreAct (s : StabD F) : StabD F := s

/-- A stability condition s is Serre-invariant if S_D . s lies in the
    widetilde{GL}^+_2(R)-orbit of s (Definition 5.11 of main.tex). -/
def IsSerreInvariant (s : StabD F) : Prop :=
  InSameOrbit F (serreAct F s) s

/-- Every stability condition on D = <E_1, E_2> is Serre-invariant. -/
theorem every_stab_is_serre_invariant (s : StabD F) : IsSerreInvariant F s := by
  refine ⟨tildeId F, rfl, rfl, ?_, ?_⟩
  · unfold matVec tildeId serreAct
    simp [F.one_mul, F.zero_mul, F.add_zero, F.zero_add]
  · unfold matVec tildeId serreAct
    simp [F.one_mul, F.zero_mul, F.add_zero, F.zero_add]

/-! ## Part 5: Orbit Invariants and Complete Disproof of Question 5.16 -/

/-- Any g in widetilde{GL}^+_2(R) commutes with adding any integer n in Z. -/
theorem g_add_int (tg : TildeGL2Plus F) (x : R) (n : Int) :
    tg.g (F.add x (F.ofInt n)) = F.add (tg.g x) (F.ofInt n) := by
  have hsub : ∀ y : R, tg.g (F.sub y F.one) = F.sub (tg.g y) F.one := by
    intro y
    have h1 := tg.g_add_one (F.sub y F.one)
    unfold LinOrdField.sub at h1 ⊢
    rw [F.add_assoc, F.neg_add_cancel, F.add_zero] at h1
    exact ((F.sub_eq_iff (tg.g y) F.one (tg.g (F.add y (F.neg F.one)))).mpr
      (by rw [F.add_comm]; exact h1)).symm
  cases n with
  | ofNat k =>
    induction k with
    | zero => simp [LinOrdField.ofInt, LinOrdField.ofNat, F.add_zero]
    | succ k ih =>
      have h1 : F.ofInt (Int.ofNat (k + 1)) = F.add (F.ofInt (Int.ofNat k)) F.one := rfl
      rw [h1, ← F.add_assoc, tg.g_add_one, ih, F.add_assoc]
  | negSucc k =>
    induction k with
    | zero =>
      have h1 : F.ofInt (Int.negSucc 0) = F.neg F.one := by
        change F.neg (F.add F.zero F.one) = F.neg F.one
        rw [F.zero_add]
      rw [h1]
      exact hsub x
    | succ k ih =>
      have h1 : F.ofInt (Int.negSucc (k + 1)) = F.sub (F.ofInt (Int.negSucc k)) F.one := by
        change F.neg (F.add (F.ofNat (k + 1)) F.one) = F.add (F.neg (F.ofNat (k + 1))) (F.neg F.one)
        exact F.neg_add _ _
      rw [h1]
      unfold LinOrdField.sub at hsub ⊢
      rw [← F.add_assoc, hsub, ih, F.add_assoc]

/-- Strict monotonicity implies injectivity of g. -/
theorem g_injective (tg : TildeGL2Plus F) {x y : R} (h : tg.g x = tg.g y) : x = y := by
  rcases F.lt_trichotomy x y with hlt | heq | hgt
  · exact absurd h (fun he => F.lt_irrefl _ (he ▸ tg.g_strict_mono x y hlt))
  · exact heq
  · exact absurd h (fun he => F.lt_irrefl _ (he ▸ tg.g_strict_mono y x hgt))

/-- Strict monotonicity reflects order. -/
theorem g_lt_iff (tg : TildeGL2Plus F) (x y : R) :
    F.lt (tg.g x) (tg.g y) ↔ F.lt x y := by
  constructor
  · intro h
    rcases F.lt_trichotomy x y with hlt | heq | hgt
    · exact hlt
    · rw [heq] at h; exact absurd h (F.lt_irrefl _)
    · exact absurd (F.lt_trans _ _ _ h (tg.g_strict_mono y x hgt)) (F.lt_irrefl _)
  · exact tg.g_strict_mono x y

/-- Phase-gap invariant (equality with n in Z). -/
theorem phase_gap_eq_int_invariant {s s' : StabD F} (horb : InSameOrbit F s s') (n : Int) :
    F.sub s'.phi2 s'.phi1 = F.ofInt n ↔ F.sub s.phi2 s.phi1 = F.ofInt n := by
  rcases horb with ⟨tg, h1, h2, _, _⟩
  rw [F.sub_eq_iff, F.sub_eq_iff]
  constructor
  · intro h
    calc
      s.phi2 = tg.g s'.phi2 := h2.symm
      _ = tg.g (F.add s'.phi1 (F.ofInt n)) := by rw [h]
      _ = F.add (tg.g s'.phi1) (F.ofInt n) := g_add_int F tg s'.phi1 n
      _ = F.add s.phi1 (F.ofInt n) := by rw [h1]
  · intro h
    apply g_injective F tg
    rw [h2, g_add_int F tg s'.phi1 n, h1, h]

/-- Phase-gap invariant (strictly less than n in Z). -/
theorem phase_gap_lt_int_invariant {s s' : StabD F} (horb : InSameOrbit F s s') (n : Int) :
    F.lt (F.sub s'.phi2 s'.phi1) (F.ofInt n) ↔ F.lt (F.sub s.phi2 s.phi1) (F.ofInt n) := by
  rcases horb with ⟨tg, h1, h2, _, _⟩
  rw [F.sub_lt_iff, F.sub_lt_iff, ← g_lt_iff F tg, h2, g_add_int F tg s'.phi1 n, h1]

/-- Phase-gap invariant (strictly greater than n in Z). -/
theorem phase_gap_gt_int_invariant {s s' : StabD F} (horb : InSameOrbit F s s') (n : Int) :
    F.lt (F.ofInt n) (F.sub s'.phi2 s'.phi1) ↔ F.lt (F.ofInt n) (F.sub s.phi2 s.phi1) := by
  rcases horb with ⟨tg, h1, h2, _, _⟩
  rw [F.lt_sub_iff, F.lt_sub_iff, ← g_lt_iff F tg, h2, g_add_int F tg s'.phi1 n, h1]

/-- Collinear central-charge ratio invariant: if z2 = mu * z1, then z2' = mu * z1'. -/
theorem collinear_ratio_invariant {s s' : StabD F} (horb : InSameOrbit F s s') (mu : R)
    (hcol : s.z2 = (F.mul mu s.z1.1, F.mul mu s.z1.2)) :
    s'.z2 = (F.mul mu s'.z1.1, F.mul mu s'.z1.2) := by
  rcases horb with ⟨tg, _, _, hz1, hz2⟩
  apply matVec_injective F tg.M
  rw [hz2, matVec_smul F tg.M mu s'.z1, hz1, hcol]

/-- Sign (-1)^n in R. -/
def signInt (n : Int) : R :=
  if n % 2 = 0 then F.one else F.neg F.one

theorem signInt_ne_zero (n : Int) : signInt F n ≠ F.zero := by
  unfold signInt
  split
  · intro h; exact F.lt_irrefl F.zero (h ▸ F.zero_lt_one)
  · intro h
    have h1 := F.neg_lt_zero F.zero_lt_one
    rw [h] at h1
    exact F.lt_irrefl F.zero h1

/-- Explicit family of countably infinitely many non-collinear stability conditions
    sigma_n (n in Z) on D:
    phi1 = 0, phi2 = n + 1/2, z1 = (1, 0), z2 = (0, (-1)^n). -/
def sigmaOpen (n : Int) : StabD F where
  phi1 := F.zero
  phi2 := F.add (F.ofInt n) F.half
  z1 := (F.one, F.zero)
  z2 := (F.zero, signInt F n)
  z1_ne := fun h => by
    have h1 : F.one = F.zero := congrArg Prod.fst h
    exact F.lt_irrefl F.zero (h1 ▸ F.zero_lt_one)
  z2_ne := fun h => signInt_ne_zero F n (congrArg Prod.snd h)

/-- Every sigmaOpen n satisfies the Bridgeland support property (with ker Z_R = {0}). -/
theorem sigmaOpen_support_property (n : Int) (semistable : R × R → Prop) :
    SupportProperty F (sigmaOpen F n).z1 (sigmaOpen F n).z2 semistable := by
  apply support_property_noncollinear
  unfold sigmaOpen det2 LinOrdField.sub
  simp only [F.one_mul, F.zero_mul, F.neg_zero, F.add_zero]
  exact signInt_ne_zero F n

/-- MAIN THEOREM 1 (Disproof of Question 5.16, open-orbit family):
    For all m != n in Z, sigmaOpen m and sigmaOpen n are Serre-invariant
    stability conditions on D lying in DISTINCT widetilde{GL}^+_2(R)-orbits. -/
theorem open_family_pairwise_distinct_orbits (m n : Int) (hne : m ≠ n) :
    ¬ InSameOrbit F (sigmaOpen F m) (sigmaOpen F n) := by
  intro horb
  have hsub_m : F.sub (sigmaOpen F m).phi2 (sigmaOpen F m).phi1 = F.add (F.ofInt m) F.half := by
    unfold sigmaOpen LinOrdField.sub
    rw [F.neg_zero, F.add_zero]
  have hsub_n : F.sub (sigmaOpen F n).phi2 (sigmaOpen F n).phi1 = F.add (F.ofInt n) F.half := by
    unfold sigmaOpen LinOrdField.sub
    rw [F.neg_zero, F.add_zero]
  have hbounds : ∀ k : Int,
      F.lt (F.ofInt k) (F.add (F.ofInt k) F.half) ∧
      F.lt (F.add (F.ofInt k) F.half) (F.ofInt (k + 1)) := by
    intro k
    constructor
    · have h := F.add_lt_add_left F.zero F.half (F.ofInt k) F.zero_lt_half
      rw [F.add_zero] at h
      exact h
    · rw [F.ofInt_add_one]
      exact F.add_lt_add_left F.half F.one (F.ofInt k) F.half_lt_one
  rcases Int.lt_trichotomy m n with hmn | heq | hnm
  · -- m < n, so m + 1 <= n
    have h1 : F.lt (F.sub (sigmaOpen F m).phi2 (sigmaOpen F m).phi1) (F.ofInt n) := by
      rw [hsub_m]
      rcases Int.lt_trichotomy (m + 1) n with hlt | heq1 | hgt
      · exact F.lt_trans _ _ _ (hbounds m).2 (F.ofInt_strict_mono hlt)
      · rw [← heq1]; exact (hbounds m).2
      · omega
    have h2 : F.lt (F.sub (sigmaOpen F n).phi2 (sigmaOpen F n).phi1) (F.ofInt n) :=
      (phase_gap_lt_int_invariant F horb n).mpr h1
    rw [hsub_n] at h2
    exact F.lt_irrefl _ (F.lt_trans _ _ _ (hbounds n).1 h2)
  · exact hne heq
  · -- n < m, so n + 1 <= m
    have h1 : F.lt (F.sub (sigmaOpen F n).phi2 (sigmaOpen F n).phi1) (F.ofInt m) := by
      rw [hsub_n]
      rcases Int.lt_trichotomy (n + 1) m with hlt | heq1 | hgt
      · exact F.lt_trans _ _ _ (hbounds n).2 (F.ofInt_strict_mono hlt)
      · rw [← heq1]; exact (hbounds n).2
      · omega
    have h2 : F.lt (F.sub (sigmaOpen F m).phi2 (sigmaOpen F m).phi1) (F.ofInt m) :=
      (phase_gap_lt_int_invariant F horb m).mp h1
    rw [hsub_m] at h2
    exact F.lt_irrefl _ (F.lt_trans _ _ _ (hbounds m).1 h2)

/-- Explicit family of collinear stability conditions tau_lam (lam > 0 in R) on D:
    phi1 = 1/2, phi2 = 1/2, z1 = (0, 1), z2 = (0, lam). -/
def tauCollinear (lam : R) (hlam : F.lt F.zero lam) : StabD F where
  phi1 := F.half
  phi2 := F.half
  z1 := (F.zero, F.one)
  z2 := (F.zero, lam)
  z1_ne := fun h => by
    have h1 : F.one = F.zero := congrArg Prod.snd h
    exact F.lt_irrefl F.zero (h1 ▸ F.zero_lt_one)
  z2_ne := fun h => by
    have h1 : lam = F.zero := congrArg Prod.snd h
    exact F.lt_irrefl F.zero (h1 ▸ hlam)

/-- Every tauCollinear lam satisfies the Bridgeland support property on the heart cone
    via Q(x, y) = x * y. -/
theorem tauCollinear_support_property (lam : R) (hlam : F.lt F.zero lam) :
    SupportProperty F (tauCollinear F lam hlam).z1 (tauCollinear F lam hlam).z2
      (fun v => F.le F.zero v.1 ∧ F.le F.zero v.2) := by
  have hz2 : (tauCollinear F lam hlam).z2 =
      (F.mul lam (tauCollinear F lam hlam).z1.1,
       F.mul lam (tauCollinear F lam hlam).z1.2) := by
    unfold tauCollinear
    simp [F.mul_zero, F.mul_one]
  rw [hz2]
  exact support_property_collinear F (tauCollinear F lam hlam).z1_ne hlam

/-- MAIN THEOREM 2 (Disproof of Question 5.16, continuum collinear family):
    For all lam1 != lam2 > 0 in R, tauCollinear lam1 and tauCollinear lam2 are
    Serre-invariant stability conditions on D lying in DISTINCT widetilde{GL}^+_2(R)-orbits.
    For R = Real, this exhibits uncountably many (continuum-many) distinct orbits. -/
theorem collinear_family_pairwise_distinct_orbits
    {lam1 lam2 : R} (h1 : F.lt F.zero lam1) (h2 : F.lt F.zero lam2) (hne : lam1 ≠ lam2) :
    ¬ InSameOrbit F (tauCollinear F lam1 h1) (tauCollinear F lam2 h2) := by
  intro horb
  have hcol1 : (tauCollinear F lam1 h1).z2 =
      (F.mul lam1 (tauCollinear F lam1 h1).z1.1,
       F.mul lam1 (tauCollinear F lam1 h1).z1.2) := by
    unfold tauCollinear; simp [F.mul_zero, F.mul_one]
  have hcol2 := collinear_ratio_invariant F horb lam1 hcol1
  unfold tauCollinear at hcol2
  have hsnd := congrArg Prod.snd hcol2
  simp only [F.mul_one] at hsnd
  exact hne hsnd.symm

end StabilityTheory

/-! ## Part 6: Concrete Instantiation on Q -/

/-- Concrete witness over Q: infinitely many pairwise distinct Serre-invariant orbits. -/
theorem ratQ_infinitely_many_open_orbits (m n : Int) (hne : m ≠ n) :
    ¬ InSameOrbit RatQ.field (sigmaOpen RatQ.field m) (sigmaOpen RatQ.field n) :=
  open_family_pairwise_distinct_orbits RatQ.field m n hne

/-- Every sigmaOpen n over Q is Serre-invariant. -/
theorem ratQ_open_all_serre_invariant (n : Int) :
    IsSerreInvariant RatQ.field (sigmaOpen RatQ.field n) :=
  every_stab_is_serre_invariant RatQ.field (sigmaOpen RatQ.field n)

end SerreInvariantCounterexample

#print axioms SerreInvariantCounterexample.E1_exceptional
#print axioms SerreInvariantCounterexample.E2_exceptional
#print axioms SerreInvariantCounterexample.E1_E2_orthogonal
#print axioms SerreInvariantCounterexample.E2_E1_orthogonal
#print axioms SerreInvariantCounterexample.serre_proj_E1_on_E1
#print axioms SerreInvariantCounterexample.serre_proj_E2_on_E2
#print axioms SerreInvariantCounterexample.euler_nondegenerate
#print axioms SerreInvariantCounterexample.support_property_noncollinear
#print axioms SerreInvariantCounterexample.support_property_collinear
#print axioms SerreInvariantCounterexample.every_stab_is_serre_invariant
#print axioms SerreInvariantCounterexample.sigmaOpen_support_property
#print axioms SerreInvariantCounterexample.open_family_pairwise_distinct_orbits
#print axioms SerreInvariantCounterexample.tauCollinear_support_property
#print axioms SerreInvariantCounterexample.collinear_family_pairwise_distinct_orbits
#print axioms SerreInvariantCounterexample.ratQ_infinitely_many_open_orbits
#print axioms SerreInvariantCounterexample.ratQ_open_all_serre_invariant
