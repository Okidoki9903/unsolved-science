/-!
# Undecidability of Cyclic Purity and RD-Purity over Polynomial Rings

Resolution of Problem 11.12 ("Deciding Purity Algorithmically") from:
  R. J. Pandey and A. K. Pandey,
  "Purity in Module Theory and Its Relatives: A Survey of Foundations,
   Recent Advances and Open Problems",
  Scholars Journal of Physics, Mathematics and Statistics 13(10) (2026), 331-349,
  DOI: 10.36347/sjpms.2026.v13i10.002.

Main result:
  There exists a computable field K of characteristic 0 (explicitly constructed
  as K = Q({sqrt(p_e) : e in H}) where H is the halting set for Kleene partial
  recursive functions) such that over the two-variable polynomial ring R = K[x, y],
  for a uniform computable family of finitely generated R-modules M_n (of K-dimension 7)
  and cyclic R-submodules N_n <= M_n (of K-dimension 3),
    N_n is cyclically pure in M_n  <->  N_n is RD-pure in M_n  <->  n not in H.
  Consequently, there is no algorithm (Kleene partial recursive function) that
  decides whether a finitely generated submodule N <= M of a finitely generated
  K[x, y]-module M is cyclically pure, nor any algorithm that decides whether N
  is RD-pure in M.

Zero external imports (Lean 4 v4.36.0 Init-only), zero custom axioms.
-/

namespace DecidingPurityUndecidable

/-! ## Section 1: Abstract Algebraic Structures -/

/-- Commutative ring structure on a type `R`. -/
structure CommRingData (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)

/-- Field structure on a type `K`. -/
structure FieldData (K : Type) extends CommRingData K where
  inv : K → K
  one_ne_zero : one ≠ zero
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

namespace CommRingData

variable {R : Type} (rR : CommRingData R)

def sub (a b : R) : R := rR.add a (rR.neg b)

theorem neg_add (a : R) : rR.add (rR.neg a) a = rR.zero := by
  rw [rR.add_comm, rR.add_neg]

theorem add_left_cancel {a b c : R} (h : rR.add a b = rR.add a c) : b = c := by
  have h1 : rR.add (rR.neg a) (rR.add a b) = rR.add (rR.neg a) (rR.add a c) :=
    congrArg (rR.add (rR.neg a)) h
  rw [← rR.add_assoc, ← rR.add_assoc, rR.neg_add, rR.zero_add, rR.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : rR.mul a rR.zero = rR.zero := by
  have h : rR.add (rR.mul a rR.zero) (rR.mul a rR.zero) = rR.add (rR.mul a rR.zero) rR.zero := by
    rw [← rR.left_distrib, rR.add_zero, rR.add_zero]
  exact rR.add_left_cancel h

theorem zero_mul (a : R) : rR.mul rR.zero a = rR.zero := by
  rw [rR.mul_comm, rR.mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : rR.add a b = rR.zero) : rR.neg a = b := by
  have h1 : rR.add a (rR.neg a) = rR.add a b := by rw [rR.add_neg, h]
  exact rR.add_left_cancel h1

theorem neg_zero : rR.neg rR.zero = rR.zero :=
  rR.neg_eq_of_add_eq_zero (rR.add_zero rR.zero)

theorem neg_neg (a : R) : rR.neg (rR.neg a) = a :=
  rR.neg_eq_of_add_eq_zero (rR.neg_add a)

theorem neg_add_distrib (a b : R) : rR.neg (rR.add a b) = rR.add (rR.neg a) (rR.neg b) := by
  apply rR.neg_eq_of_add_eq_zero
  calc rR.add (rR.add a b) (rR.add (rR.neg a) (rR.neg b))
      = rR.add (rR.add b a) (rR.add (rR.neg a) (rR.neg b)) := by rw [rR.add_comm a b]
    _ = rR.add (rR.add (rR.add b a) (rR.neg a)) (rR.neg b) := by rw [← rR.add_assoc]
    _ = rR.add (rR.add b (rR.add a (rR.neg a))) (rR.neg b) := by rw [rR.add_assoc b a (rR.neg a)]
    _ = rR.add (rR.add b rR.zero) (rR.neg b) := by rw [rR.add_neg]
    _ = rR.add b (rR.neg b) := by rw [rR.add_zero]
    _ = rR.zero := rR.add_neg b

theorem mul_neg (a b : R) : rR.mul a (rR.neg b) = rR.neg (rR.mul a b) := by
  symm
  apply rR.neg_eq_of_add_eq_zero
  rw [← rR.left_distrib, rR.add_neg, rR.mul_zero]

theorem neg_mul (a b : R) : rR.mul (rR.neg a) b = rR.neg (rR.mul a b) := by
  rw [rR.mul_comm, rR.mul_neg, rR.mul_comm]

theorem sub_self (a : R) : rR.sub a a = rR.zero := rR.add_neg a

theorem eq_of_sub_eq_zero {a b : R} (h : rR.sub a b = rR.zero) : a = b := by
  have h1 : rR.add (rR.add a (rR.neg b)) b = rR.add rR.zero b := congrArg (fun x => rR.add x b) h
  rw [rR.add_assoc, rR.neg_add, rR.add_zero, rR.zero_add] at h1
  exact h1

def ofNat : Nat → R
  | 0 => rR.zero
  | n + 1 => rR.add (ofNat n) rR.one

end CommRingData

namespace FieldData

variable {K : Type} (fK : FieldData K)

theorem inv_mul_cancel {a : K} (ha : a ≠ fK.zero) : fK.mul (fK.inv a) a = fK.one := by
  rw [fK.mul_comm, fK.mul_inv_cancel a ha]

theorem mul_ne_zero {a b : K} (ha : a ≠ fK.zero) (hb : b ≠ fK.zero) :
    fK.mul a b ≠ fK.zero := by
  intro h
  have h1 : fK.mul (fK.inv a) (fK.mul a b) = fK.mul (fK.inv a) fK.zero :=
    congrArg (fK.mul (fK.inv a)) h
  rw [← fK.mul_assoc, fK.inv_mul_cancel ha, fK.one_mul, fK.toCommRingData.mul_zero] at h1
  exact hb h1

theorem mul_eq_zero_iff {a b : K} : fK.mul a b = fK.zero ↔ a = fK.zero ∨ b = fK.zero := by
  constructor
  · intro h
    by_cases ha : a = fK.zero
    · exact Or.inl ha
    · right
      by_cases hb : b = fK.zero
      · exact hb
      · exact absurd h (fK.mul_ne_zero ha hb)
  · intro h
    cases h with
    | inl ha => rw [ha, fK.toCommRingData.zero_mul]
    | inr hb => rw [hb, fK.toCommRingData.mul_zero]

end FieldData

/-- Ideal of a commutative ring `R`. -/
structure Ideal (R : Type) (rR : CommRingData R) where
  mem : R → Prop
  zero_mem : mem rR.zero
  add_mem : ∀ {a b}, mem a → mem b → mem (rR.add a b)
  mul_mem : ∀ (r : R) {a : R}, mem a → mem (rR.mul r a)

/-- Principal ideal `(r)` of `R`. -/
def principalIdeal {R : Type} (rR : CommRingData R) (r : R) : Ideal R rR where
  mem a := ∃ s : R, a = rR.mul s r
  zero_mem := ⟨rR.zero, (rR.zero_mul r).symm⟩
  add_mem := by
    intro a b ⟨s, hs⟩ ⟨t, ht⟩
    exact ⟨rR.add s t, by rw [hs, ht, rR.right_distrib]⟩
  mul_mem := by
    intro u a ⟨s, hs⟩
    exact ⟨rR.mul u s, by rw [hs, rR.mul_assoc]⟩

/-- Left `R`-module structure on `M`. -/
structure ModData (R : Type) (rR : CommRingData R) (M : Type) where
  zero : M
  add : M → M → M
  neg : M → M
  smul : R → M → M
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  add_comm : ∀ x y, add x y = add y x
  one_smul : ∀ x, smul rR.one x = x
  mul_smul : ∀ r s x, smul (rR.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (rR.add r s) x = add (smul r x) (smul s x)

namespace ModData

variable {R M : Type} {rR : CommRingData R} (mM : ModData R rR M)

theorem zero_smul (x : M) : mM.smul rR.zero x = mM.zero := by
  have h : mM.add (mM.smul rR.zero x) (mM.smul rR.zero x) = mM.add (mM.smul rR.zero x) mM.zero := by
    rw [← mM.add_smul, rR.add_zero, mM.add_zero]
  have h1 : mM.add (mM.neg (mM.smul rR.zero x)) (mM.add (mM.smul rR.zero x) (mM.smul rR.zero x)) =
      mM.add (mM.neg (mM.smul rR.zero x)) (mM.add (mM.smul rR.zero x) mM.zero) :=
    congrArg (mM.add (mM.neg (mM.smul rR.zero x))) h
  rw [← mM.add_assoc, ← mM.add_assoc, mM.add_comm (mM.neg _) _, mM.add_neg, mM.zero_add, mM.zero_add] at h1
  exact h1

theorem smul_zero (r : R) : mM.smul r mM.zero = mM.zero := by
  have h : mM.add (mM.smul r mM.zero) (mM.smul r mM.zero) = mM.add (mM.smul r mM.zero) mM.zero := by
    rw [← mM.smul_add, mM.add_zero, mM.add_zero]
  have h1 : mM.add (mM.neg (mM.smul r mM.zero)) (mM.add (mM.smul r mM.zero) (mM.smul r mM.zero)) =
      mM.add (mM.neg (mM.smul r mM.zero)) (mM.add (mM.smul r mM.zero) mM.zero) :=
    congrArg (mM.add (mM.neg (mM.smul r mM.zero))) h
  rw [← mM.add_assoc, ← mM.add_assoc, mM.add_comm (mM.neg _) _, mM.add_neg, mM.zero_add, mM.zero_add] at h1
  exact h1

def sumList : List M → M
  | [] => mM.zero
  | x :: xs => mM.add x (sumList xs)

def linComb : List R → List M → M
  | [], _ => mM.zero
  | _, [] => mM.zero
  | r :: rs, x :: xs => mM.add (mM.smul r x) (linComb rs xs)

end ModData

/-- Submodule of an `R`-module `M`. -/
structure Submodule (R : Type) (rR : CommRingData R) (M : Type) (mM : ModData R rR M) where
  mem : M → Prop
  zero_mem : mem mM.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (mM.add x y)
  smul_mem : ∀ (r : R) {x : M}, mem x → mem (mM.smul r x)

/-- Finite generation of an `R`-module `M`. -/
def IsFinitelyGeneratedModule {R M : Type} {rR : CommRingData R} (mM : ModData R rR M) : Prop :=
  ∃ gens : List M, ∀ m : M, ∃ cs : List R, cs.length = gens.length ∧ m = mM.linComb cs gens

/-- Finite generation of a submodule `N <= M`. -/
def IsFinitelyGeneratedSubmodule {R M : Type} {rR : CommRingData R} {mM : ModData R rR M}
    (N : Submodule R rR M mM) : Prop :=
  ∃ gens : List M, (∀ g, g ∈ gens → N.mem g) ∧
    ∀ m : M, N.mem m → ∃ cs : List R, cs.length = gens.length ∧ m = mM.linComb cs gens

/-- Membership in `I * S = { sum_j r_j • s_j : r_j ∈ I, s_j ∈ S }`. -/
def IsInIdealMul {R M : Type} {rR : CommRingData R} (mM : ModData R rR M)
    (I : Ideal R rR) (S : M → Prop) (x : M) : Prop :=
  ∃ terms : List (R × M),
    (∀ p, p ∈ terms → I.mem p.1 ∧ S p.2) ∧
    x = mM.sumList (terms.map (fun p => mM.smul p.1 p.2))

/-- A submodule `N <= M` is cyclically pure if `N ∩ I M = I N` for every ideal `I` of `R`. -/
def IsCyclicallyPure {R M : Type} {rR : CommRingData R} {mM : ModData R rR M}
    (N : Submodule R rR M mM) : Prop :=
  ∀ (I : Ideal R rR) (x : M),
    (N.mem x ∧ IsInIdealMul mM I (fun _ => True) x) ↔ IsInIdealMul mM I N.mem x

/-- A submodule `N <= M` is RD-pure if `N ∩ r M = r N` for every `r ∈ R`. -/
def IsRDPure {R M : Type} {rR : CommRingData R} {mM : ModData R rR M}
    (N : Submodule R rR M mM) : Prop :=
  ∀ (r : R) (x : M),
    (N.mem x ∧ ∃ m : M, x = mM.smul r m) ↔ ∃ n : M, N.mem n ∧ x = mM.smul r n

/-- Helper: any finite sum of `s_j • r • n_j` with `n_j ∈ N` has the form `r • n` with `n ∈ N`. -/
theorem sumList_principal_mem {R M : Type} {rR : CommRingData R} {mM : ModData R rR M}
    (N : Submodule R rR M mM) (r : R) :
    ∀ terms : List (R × M),
      (∀ p, p ∈ terms → (principalIdeal rR r).mem p.1 ∧ N.mem p.2) →
      ∃ n : M, N.mem n ∧ mM.sumList (terms.map (fun p => mM.smul p.1 p.2)) = mM.smul r n
  | [], _ => ⟨mM.zero, N.zero_mem, (mM.smul_zero r).symm⟩
  | (a, b) :: rest, h => by
    have hhead := h (a, b) (List.Mem.head rest)
    rcases hhead.1 with ⟨s, hs⟩
    change a = rR.mul s r at hs
    have hnb : N.mem b := hhead.2
    have htail := sumList_principal_mem N r rest (fun p hp => h p (List.Mem.tail _ hp))
    rcases htail with ⟨n', hn', heq⟩
    refine ⟨mM.add (mM.smul s b) n', N.add_mem (N.smul_mem s hnb) hn', ?_⟩
    simp only [List.map_cons, ModData.sumList]
    rw [heq, hs, rR.mul_comm s r, mM.mul_smul, ← mM.smul_add]

/-- Every cyclically pure submodule is RD-pure. -/
theorem cyclicPure_implies_rdPure {R M : Type} {rR : CommRingData R} {mM : ModData R rR M}
    {N : Submodule R rR M mM} (hcp : IsCyclicallyPure N) : IsRDPure N := by
  intro r x
  constructor
  · intro ⟨hNx, m, hm⟩
    have hIM : IsInIdealMul mM (principalIdeal rR r) (fun _ => True) x := by
      refine ⟨[(r, m)], ?_, ?_⟩
      · intro p hp
        cases hp with
        | head => exact ⟨⟨rR.one, (rR.one_mul r).symm⟩, trivial⟩
        | tail _ h' => cases h'
      · simp only [List.map_cons, List.map_nil, ModData.sumList, mM.add_zero]
        exact hm
    have hIN : IsInIdealMul mM (principalIdeal rR r) N.mem x := (hcp (principalIdeal rR r) x).mp ⟨hNx, hIM⟩
    rcases hIN with ⟨terms, hterms, hx⟩
    rcases sumList_principal_mem N r terms hterms with ⟨n, hn, hsum⟩
    exact ⟨n, hn, hx.trans hsum⟩
  · intro ⟨n, hn, hx⟩
    exact ⟨hx ▸ N.smul_mem r hn, ⟨n, hx⟩⟩

/-! ## Section 2: Bivariate Polynomial Ring `K[x, y]` -/

/-- Finite sum `∑_{i=0}^{n-1} f i` in a commutative ring. -/
def sumNat {R : Type} (rR : CommRingData R) : Nat → (Nat → R) → R
  | 0, _ => rR.zero
  | n + 1, f => rR.add (sumNat rR n f) (f n)

theorem sumNat_zero {R : Type} (rR : CommRingData R) (n : Nat) :
    sumNat rR n (fun _ => rR.zero) = rR.zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, ih, rR.add_zero]

theorem sumNat_congr {R : Type} (rR : CommRingData R) {n : Nat} {f g : Nat → R}
    (h : ∀ i, i < n → f i = g i) : sumNat rR n f = sumNat rR n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumNat_add {R : Type} (rR : CommRingData R) (n : Nat) (f g : Nat → R) :
    sumNat rR n (fun i => rR.add (f i) (g i)) = rR.add (sumNat rR n f) (sumNat rR n g) := by
  induction n with
  | zero => simp only [sumNat, rR.add_zero]
  | succ k ih =>
    simp only [sumNat, ih]
    calc rR.add (rR.add (sumNat rR k f) (sumNat rR k g)) (rR.add (f k) (g k))
        = rR.add (sumNat rR k f) (rR.add (sumNat rR k g) (rR.add (f k) (g k))) := rR.add_assoc _ _ _
      _ = rR.add (sumNat rR k f) (rR.add (rR.add (sumNat rR k g) (f k)) (g k)) := by
            rw [← rR.add_assoc (sumNat rR k g) (f k) (g k)]
      _ = rR.add (sumNat rR k f) (rR.add (rR.add (f k) (sumNat rR k g)) (g k)) := by
            rw [rR.add_comm (sumNat rR k g) (f k)]
      _ = rR.add (sumNat rR k f) (rR.add (f k) (rR.add (sumNat rR k g) (g k))) := by
            rw [rR.add_assoc (f k) (sumNat rR k g) (g k)]
      _ = rR.add (rR.add (sumNat rR k f) (f k)) (rR.add (sumNat rR k g) (g k)) := (rR.add_assoc _ _ _).symm

theorem sumNat_mul_left {R : Type} (rR : CommRingData R) (n : Nat) (c : R) (f : Nat → R) :
    rR.mul c (sumNat rR n f) = sumNat rR n (fun i => rR.mul c (f i)) := by
  induction n with
  | zero => exact rR.mul_zero c
  | succ k ih => simp only [sumNat, rR.left_distrib, ih]

theorem sumNat_mul_right {R : Type} (rR : CommRingData R) (n : Nat) (f : Nat → R) (c : R) :
    rR.mul (sumNat rR n f) c = sumNat rR n (fun i => rR.mul (f i) c) := by
  induction n with
  | zero => exact rR.zero_mul c
  | succ k ih => simp only [sumNat, rR.right_distrib, ih]

theorem sumNat_swap {R : Type} (rR : CommRingData R) (m n : Nat) (f : Nat → Nat → R) :
    sumNat rR m (fun i => sumNat rR n (fun j => f i j)) =
    sumNat rR n (fun j => sumNat rR m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumNat, sumNat_zero]
  | succ k ih =>
    simp only [sumNat, ih]
    rw [← sumNat_add]

theorem sumNat_succ_front {R : Type} (rR : CommRingData R) (n : Nat) (f : Nat → R) :
    sumNat rR (n + 1) f = rR.add (f 0) (sumNat rR n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp only [sumNat, rR.zero_add, rR.add_zero]
  | succ k ih =>
    change rR.add (sumNat rR (k + 1) f) (f (k + 1)) =
      rR.add (f 0) (rR.add (sumNat rR k (fun i => f (i + 1))) (f (k + 1)))
    rw [ih, rR.add_assoc]

theorem sumNat_rev {R : Type} (rR : CommRingData R) (n : Nat) (f : Nat → R) :
    sumNat rR (n + 1) (fun i => f (n - i)) = sumNat rR (n + 1) f := by
  induction n with
  | zero => simp only [sumNat, Nat.sub_zero]
  | succ k ih =>
    rw [sumNat_succ_front]
    have h0 : k + 1 - 0 = k + 1 := rfl
    rw [h0]
    have hshift : sumNat rR (k + 1) (fun i => f (k + 1 - (i + 1))) =
        sumNat rR (k + 1) (fun i => f (k - i)) := by
      apply sumNat_congr
      intro i _
      have : k + 1 - (i + 1) = k - i := Nat.succ_sub_succ k i
      rw [this]
    rw [hshift, ih, rR.add_comm]
    rfl

theorem sumNat_triangle_swap {R : Type} (rR : CommRingData R) (n : Nat) (f : Nat → Nat → R) :
    sumNat rR (n + 1) (fun a => sumNat rR (n + 1 - a) (fun b => f a b)) =
    sumNat rR (n + 1) (fun c => sumNat rR (c + 1) (fun a => f a (c - a))) := by
  induction n with
  | zero => simp only [sumNat, Nat.sub_zero, rR.zero_add]
  | succ k ih =>
    have hL : sumNat rR (k + 2) (fun a => sumNat rR (k + 2 - a) (fun b => f a b)) =
        rR.add (sumNat rR (k + 1) (fun a => rR.add (sumNat rR (k + 1 - a) (fun b => f a b)) (f a (k + 1 - a))))
               (f (k + 1) 0) := by
      change rR.add (sumNat rR (k + 1) (fun a => sumNat rR (k + 2 - a) (fun b => f a b)))
                    (sumNat rR (k + 2 - (k + 1)) (fun b => f (k + 1) b)) = _
      have h1 : k + 2 - (k + 1) = 1 := by omega
      have hcongr : sumNat rR (k + 1) (fun a => sumNat rR (k + 2 - a) (fun b => f a b)) =
          sumNat rR (k + 1) (fun a => rR.add (sumNat rR (k + 1 - a) (fun b => f a b)) (f a (k + 1 - a))) := by
        apply sumNat_congr rR
        intro a ha
        have h2 : k + 2 - a = (k + 1 - a) + 1 := by omega
        rw [h2]
        rfl
      rw [h1, hcongr]
      simp only [sumNat, rR.zero_add]
    rw [hL, sumNat_add, ih, rR.add_assoc]
    change rR.add (sumNat rR (k + 1) (fun c => sumNat rR (c + 1) (fun a => f a (c - a))))
                  (rR.add (sumNat rR (k + 1) (fun a => f a (k + 1 - a))) (f (k + 1) 0)) =
           rR.add (sumNat rR (k + 1) (fun c => sumNat rR (c + 1) (fun a => f a (c - a))))
                  (rR.add (sumNat rR (k + 1) (fun a => f a (k + 1 - a))) (f (k + 1) (k + 1 - (k + 1))))
    rw [Nat.sub_self]

/-- Bivariate polynomials `K[x, y]` represented as finitely supported coefficient arrays. -/
structure Poly2 (K : Type) (fK : FieldData K) where
  coeff : Nat → Nat → K
  bound : ∃ d : Nat, ∀ i j, i + j > d → coeff i j = fK.zero

theorem Poly2.ext {K : Type} {fK : FieldData K} {p q : Poly2 K fK}
    (h : ∀ i j, p.coeff i j = q.coeff i j) : p = q := by
  cases p; cases q
  simp only [Poly2.mk.injEq]
  funext i j
  exact h i j

def poly2Zero {K : Type} (fK : FieldData K) : Poly2 K fK where
  coeff _ _ := fK.zero
  bound := ⟨0, fun _ _ _ => rfl⟩

def poly2One {K : Type} (fK : FieldData K) : Poly2 K fK where
  coeff i j := if i = 0 ∧ j = 0 then fK.one else fK.zero
  bound := ⟨0, fun i j h => by
    have : ¬ (i = 0 ∧ j = 0) := by omega
    simp [this]⟩

def poly2Const {K : Type} (fK : FieldData K) (c : K) : Poly2 K fK where
  coeff i j := if i = 0 ∧ j = 0 then c else fK.zero
  bound := ⟨0, fun i j h => by
    have : ¬ (i = 0 ∧ j = 0) := by omega
    simp [this]⟩

def poly2X {K : Type} (fK : FieldData K) : Poly2 K fK where
  coeff i j := if i = 1 ∧ j = 0 then fK.one else fK.zero
  bound := ⟨1, fun i j h => by
    have : ¬ (i = 1 ∧ j = 0) := by omega
    simp [this]⟩

def poly2Y {K : Type} (fK : FieldData K) : Poly2 K fK where
  coeff i j := if i = 0 ∧ j = 1 then fK.one else fK.zero
  bound := ⟨1, fun i j h => by
    have : ¬ (i = 0 ∧ j = 1) := by omega
    simp [this]⟩

def poly2Add {K : Type} (fK : FieldData K) (p q : Poly2 K fK) : Poly2 K fK where
  coeff i j := fK.add (p.coeff i j) (q.coeff i j)
  bound := by
    rcases p.bound with ⟨dp, hdp⟩
    rcases q.bound with ⟨dq, hdq⟩
    refine ⟨max dp dq, fun i j h => ?_⟩
    have hp : i + j > dp := Nat.lt_of_le_of_lt (Nat.le_max_left dp dq) h
    have hq : i + j > dq := Nat.lt_of_le_of_lt (Nat.le_max_right dp dq) h
    rw [hdp i j hp, hdq i j hq, fK.add_zero]

def poly2Neg {K : Type} (fK : FieldData K) (p : Poly2 K fK) : Poly2 K fK where
  coeff i j := fK.neg (p.coeff i j)
  bound := by
    rcases p.bound with ⟨dp, hdp⟩
    exact ⟨dp, fun i j h => by rw [hdp i j h, fK.toCommRingData.neg_zero]⟩

def poly2Mul {K : Type} (fK : FieldData K) (p q : Poly2 K fK) : Poly2 K fK where
  coeff i j :=
    sumNat fK.toCommRingData (i + 1) (fun a =>
      sumNat fK.toCommRingData (j + 1) (fun b =>
        fK.mul (p.coeff a b) (q.coeff (i - a) (j - b))))
  bound := by
    rcases p.bound with ⟨dp, hdp⟩
    rcases q.bound with ⟨dq, hdq⟩
    refine ⟨dp + dq, fun i j h => ?_⟩
    have hinner : ∀ a, a < i + 1 →
        sumNat fK.toCommRingData (j + 1) (fun b => fK.mul (p.coeff a b) (q.coeff (i - a) (j - b))) = fK.zero := by
      intro a ha
      have hterm : ∀ b, b < j + 1 → fK.mul (p.coeff a b) (q.coeff (i - a) (j - b)) = fK.zero := by
        intro b hb
        by_cases h1 : a + b > dp
        · rw [hdp a b h1, fK.toCommRingData.zero_mul]
        · have h2 : (i - a) + (j - b) > dq := by omega
          rw [hdq (i - a) (j - b) h2, fK.toCommRingData.mul_zero]
      rw [sumNat_congr fK.toCommRingData hterm, sumNat_zero]
    rw [sumNat_congr fK.toCommRingData hinner, sumNat_zero]

theorem poly2Mul_comm {K : Type} (fK : FieldData K) (p q : Poly2 K fK) :
    poly2Mul fK p q = poly2Mul fK q p := by
  apply Poly2.ext
  intro i j
  simp only [poly2Mul]
  rw [← sumNat_rev fK.toCommRingData i]
  apply sumNat_congr fK.toCommRingData
  intro a ha
  rw [← sumNat_rev fK.toCommRingData j]
  apply sumNat_congr fK.toCommRingData
  intro b hb
  have hi : i - (i - a) = a := by omega
  have hj : j - (j - b) = b := by omega
  rw [hi, hj, fK.mul_comm]

theorem poly2Mul_assoc {K : Type} (fK : FieldData K) (p q r : Poly2 K fK) :
    poly2Mul fK (poly2Mul fK p q) r = poly2Mul fK p (poly2Mul fK q r) := by
  apply Poly2.ext
  intro i j
  simp only [poly2Mul]
  have h1 : ∀ c, c < i + 1 →
      sumNat fK.toCommRingData (j + 1) (fun d =>
        fK.mul (sumNat fK.toCommRingData (c + 1) (fun a =>
          sumNat fK.toCommRingData (d + 1) (fun b =>
            fK.mul (p.coeff a b) (q.coeff (c - a) (d - b))))) (r.coeff (i - c) (j - d))) =
      sumNat fK.toCommRingData (c + 1) (fun a =>
        sumNat fK.toCommRingData (j + 1) (fun d =>
          sumNat fK.toCommRingData (d + 1) (fun b =>
            fK.mul (fK.mul (p.coeff a b) (q.coeff (c - a) (d - b))) (r.coeff (i - c) (j - d))))) := by
    intro c _
    have hstep : sumNat fK.toCommRingData (j + 1) (fun d =>
        fK.mul (sumNat fK.toCommRingData (c + 1) (fun a =>
          sumNat fK.toCommRingData (d + 1) (fun b =>
            fK.mul (p.coeff a b) (q.coeff (c - a) (d - b))))) (r.coeff (i - c) (j - d))) =
      sumNat fK.toCommRingData (j + 1) (fun d =>
        sumNat fK.toCommRingData (c + 1) (fun a =>
          sumNat fK.toCommRingData (d + 1) (fun b =>
            fK.mul (fK.mul (p.coeff a b) (q.coeff (c - a) (d - b))) (r.coeff (i - c) (j - d))))) := by
      apply sumNat_congr fK.toCommRingData
      intro d _
      rw [sumNat_mul_right]
      apply sumNat_congr fK.toCommRingData
      intro a _
      rw [sumNat_mul_right]
    rw [hstep, sumNat_swap fK.toCommRingData (j + 1) (c + 1)]
  rw [sumNat_congr fK.toCommRingData h1]
  have hL1 : sumNat fK.toCommRingData (i + 1) (fun c =>
      sumNat fK.toCommRingData (c + 1) (fun a =>
        sumNat fK.toCommRingData (j + 1) (fun d =>
          sumNat fK.toCommRingData (d + 1) (fun b =>
            fK.mul (fK.mul (p.coeff a b) (q.coeff (c - a) (d - b))) (r.coeff (i - c) (j - d)))))) =
    sumNat fK.toCommRingData (i + 1) (fun a =>
      sumNat fK.toCommRingData (i + 1 - a) (fun e =>
        sumNat fK.toCommRingData (j + 1) (fun d =>
          sumNat fK.toCommRingData (d + 1) (fun b =>
            fK.mul (fK.mul (p.coeff a b) (q.coeff e (d - b))) (r.coeff (i - (a + e)) (j - d)))))) := by
    rw [sumNat_triangle_swap fK.toCommRingData i
      (fun a e => sumNat fK.toCommRingData (j + 1) (fun d =>
        sumNat fK.toCommRingData (d + 1) (fun b =>
          fK.mul (fK.mul (p.coeff a b) (q.coeff e (d - b))) (r.coeff (i - (a + e)) (j - d)))))]
    apply sumNat_congr fK.toCommRingData
    intro c hc
    apply sumNat_congr fK.toCommRingData
    intro a ha
    have hac : a + (c - a) = c := by omega
    rw [hac]
  rw [hL1]
  have hL2 : sumNat fK.toCommRingData (i + 1) (fun a =>
      sumNat fK.toCommRingData (i + 1 - a) (fun e =>
        sumNat fK.toCommRingData (j + 1) (fun d =>
          sumNat fK.toCommRingData (d + 1) (fun b =>
            fK.mul (fK.mul (p.coeff a b) (q.coeff e (d - b))) (r.coeff (i - (a + e)) (j - d)))))) =
    sumNat fK.toCommRingData (i + 1) (fun a =>
      sumNat fK.toCommRingData (i + 1 - a) (fun e =>
        sumNat fK.toCommRingData (j + 1) (fun b =>
          sumNat fK.toCommRingData (j + 1 - b) (fun g =>
            fK.mul (fK.mul (p.coeff a b) (q.coeff e g)) (r.coeff (i - (a + e)) (j - (b + g))))))) := by
    apply sumNat_congr fK.toCommRingData
    intro a _
    apply sumNat_congr fK.toCommRingData
    intro e _
    rw [sumNat_triangle_swap fK.toCommRingData j
      (fun b g => fK.mul (fK.mul (p.coeff a b) (q.coeff e g)) (r.coeff (i - (a + e)) (j - (b + g))))]
    apply sumNat_congr fK.toCommRingData
    intro d hd
    apply sumNat_congr fK.toCommRingData
    intro b hb
    have hbd : b + (d - b) = d := by omega
    rw [hbd]
  rw [hL2]
  apply sumNat_congr fK.toCommRingData
  intro a ha
  rw [sumNat_swap fK.toCommRingData (i + 1 - a) (j + 1)]
  apply sumNat_congr fK.toCommRingData
  intro b hb
  have hsubi : i + 1 - a = (i - a) + 1 := by omega
  have hsubj : j + 1 - b = (j - b) + 1 := by omega
  rw [hsubi, sumNat_mul_left]
  apply sumNat_congr fK.toCommRingData
  intro e he
  rw [hsubj, sumNat_mul_left]
  apply sumNat_congr fK.toCommRingData
  intro g hg
  have hi : i - (a + e) = (i - a) - e := by omega
  have hj : j - (b + g) = (j - b) - g := by omega
  rw [hi, hj, fK.mul_assoc]

/-- Commutative ring structure on `Poly2 K fK`. -/
def poly2Ring (K : Type) (fK : FieldData K) : CommRingData (Poly2 K fK) where
  zero := poly2Zero fK
  one := poly2One fK
  add := poly2Add fK
  neg := poly2Neg fK
  mul := poly2Mul fK
  add_assoc p q r := Poly2.ext (fun i j => fK.add_assoc _ _ _)
  zero_add p := Poly2.ext (fun i j => fK.zero_add _)
  add_zero p := Poly2.ext (fun i j => fK.add_zero _)
  add_neg p := Poly2.ext (fun i j => fK.add_neg _)
  add_comm p q := Poly2.ext (fun i j => fK.add_comm _ _)
  mul_assoc := poly2Mul_assoc fK
  one_mul p := by
    apply Poly2.ext
    intro i j
    simp only [poly2Mul, poly2One]
    rw [sumNat_succ_front]
    have htail : sumNat fK.toCommRingData i (fun a =>
        sumNat fK.toCommRingData (j + 1) (fun b =>
          fK.mul (if a + 1 = 0 ∧ b = 0 then fK.one else fK.zero) (p.coeff (i - (a + 1)) (j - b)))) = fK.zero := by
      have h0 : ∀ a, a < i →
          sumNat fK.toCommRingData (j + 1) (fun b =>
            fK.mul (if a + 1 = 0 ∧ b = 0 then fK.one else fK.zero) (p.coeff (i - (a + 1)) (j - b))) = fK.zero := by
        intro a _
        have h00 : ∀ b, b < j + 1 →
            fK.mul (if a + 1 = 0 ∧ b = 0 then fK.one else fK.zero) (p.coeff (i - (a + 1)) (j - b)) = fK.zero := by
          intro b _
          have hne : ¬ (a + 1 = 0 ∧ b = 0) := by omega
          rw [ite_eq_right hne]; exact fK.toCommRingData.zero_mul _
        rw [sumNat_congr fK.toCommRingData h00, sumNat_zero]
      rw [sumNat_congr fK.toCommRingData h0, sumNat_zero]
    rw [htail, fK.add_zero, sumNat_succ_front]
    have htail2 : sumNat fK.toCommRingData j (fun b =>
        fK.mul (if 0 = 0 ∧ b + 1 = 0 then fK.one else fK.zero) (p.coeff (i - 0) (j - (b + 1)))) = fK.zero := by
      have h00 : ∀ b, b < j →
          fK.mul (if 0 = 0 ∧ b + 1 = 0 then fK.one else fK.zero) (p.coeff (i - 0) (j - (b + 1))) = fK.zero := by
        intro b _
        have hne : ¬ (0 = 0 ∧ b + 1 = 0) := by omega
        rw [ite_eq_right hne]; exact fK.toCommRingData.zero_mul _
      rw [sumNat_congr fK.toCommRingData h00, sumNat_zero]
    rw [htail2, fK.add_zero]
    simp only [and_self, ↓reduceIte, Nat.sub_zero, fK.one_mul]
  mul_one p := by
    rw [poly2Mul_comm]
    apply Poly2.ext
    intro i j
    simp only [poly2Mul, poly2One]
    rw [sumNat_succ_front]
    have htail : sumNat fK.toCommRingData i (fun a =>
        sumNat fK.toCommRingData (j + 1) (fun b =>
          fK.mul (if a + 1 = 0 ∧ b = 0 then fK.one else fK.zero) (p.coeff (i - (a + 1)) (j - b)))) = fK.zero := by
      have h0 : ∀ a, a < i →
          sumNat fK.toCommRingData (j + 1) (fun b =>
            fK.mul (if a + 1 = 0 ∧ b = 0 then fK.one else fK.zero) (p.coeff (i - (a + 1)) (j - b))) = fK.zero := by
        intro a _
        have h00 : ∀ b, b < j + 1 →
            fK.mul (if a + 1 = 0 ∧ b = 0 then fK.one else fK.zero) (p.coeff (i - (a + 1)) (j - b)) = fK.zero := by
          intro b _
          have hne : ¬ (a + 1 = 0 ∧ b = 0) := by omega
          rw [ite_eq_right hne]; exact fK.toCommRingData.zero_mul _
        rw [sumNat_congr fK.toCommRingData h00, sumNat_zero]
      rw [sumNat_congr fK.toCommRingData h0, sumNat_zero]
    rw [htail, fK.add_zero, sumNat_succ_front]
    have htail2 : sumNat fK.toCommRingData j (fun b =>
        fK.mul (if 0 = 0 ∧ b + 1 = 0 then fK.one else fK.zero) (p.coeff (i - 0) (j - (b + 1)))) = fK.zero := by
      have h00 : ∀ b, b < j →
          fK.mul (if 0 = 0 ∧ b + 1 = 0 then fK.one else fK.zero) (p.coeff (i - 0) (j - (b + 1))) = fK.zero := by
        intro b _
        have hne : ¬ (0 = 0 ∧ b + 1 = 0) := by omega
        rw [ite_eq_right hne]; exact fK.toCommRingData.zero_mul _
      rw [sumNat_congr fK.toCommRingData h00, sumNat_zero]
    rw [htail2, fK.add_zero]
    simp only [and_self, ↓reduceIte, Nat.sub_zero, fK.one_mul]
  mul_comm := poly2Mul_comm fK
  left_distrib p q r := by
    apply Poly2.ext
    intro i j
    simp only [poly2Mul, poly2Add]
    rw [← sumNat_add]
    apply sumNat_congr fK.toCommRingData
    intro a _
    rw [← sumNat_add]
    apply sumNat_congr fK.toCommRingData
    intro b _
    exact fK.left_distrib _ _ _
  right_distrib p q r := by
    apply Poly2.ext
    intro i j
    simp only [poly2Mul, poly2Add]
    rw [← sumNat_add]
    apply sumNat_congr fK.toCommRingData
    intro a _
    rw [← sumNat_add]
    apply sumNat_congr fK.toCommRingData
    intro b _
    exact fK.right_distrib _ _ _

/-- 1-jet identities for `poly2Mul`. -/
theorem poly2Mul_coeff_00 {K : Type} (fK : FieldData K) (p q : Poly2 K fK) :
    (poly2Mul fK p q).coeff 0 0 = fK.mul (p.coeff 0 0) (q.coeff 0 0) := by
  simp only [poly2Mul, sumNat, fK.zero_add, Nat.sub_zero]

theorem poly2Mul_coeff_10 {K : Type} (fK : FieldData K) (p q : Poly2 K fK) :
    (poly2Mul fK p q).coeff 1 0 =
    fK.add (fK.mul (p.coeff 0 0) (q.coeff 1 0)) (fK.mul (p.coeff 1 0) (q.coeff 0 0)) := by
  simp only [poly2Mul, sumNat, fK.zero_add, Nat.sub_zero, Nat.sub_self]

theorem poly2Mul_coeff_01 {K : Type} (fK : FieldData K) (p q : Poly2 K fK) :
    (poly2Mul fK p q).coeff 0 1 =
    fK.add (fK.mul (p.coeff 0 0) (q.coeff 0 1)) (fK.mul (p.coeff 0 1) (q.coeff 0 0)) := by
  simp only [poly2Mul, sumNat, fK.zero_add, Nat.sub_zero, Nat.sub_self]

/-! ## Section 3: The 7-Dimensional Module `M_a` and Cyclic Submodule `N_a` over `K[x, y]` -/

/-- Elements of the 7-dimensional `K[x, y]`-module `M_a`. -/
structure Mod7 (K : Type) where
  u : K
  v0 : K
  v1 : K
  w0 : K
  w1 : K
  w2 : K
  w3 : K

theorem Mod7.ext {K : Type} {x y : Mod7 K}
    (hu : x.u = y.u) (hv0 : x.v0 = y.v0) (hv1 : x.v1 = y.v1)
    (hw0 : x.w0 = y.w0) (hw1 : x.w1 = y.w1) (hw2 : x.w2 = y.w2) (hw3 : x.w3 = y.w3) :
    x = y := by
  cases x; cases y
  simp only [Mod7.mk.injEq]
  exact ⟨hu, hv0, hv1, hw0, hw1, hw2, hw3⟩

/-- Scalar multiplication of `f ∈ K[x, y]` on `M_a`. -/
def mod7Smul {K : Type} (fK : FieldData K) (a : K) (f : Poly2 K fK) (m : Mod7 K) : Mod7 K :=
  let c0 := f.coeff 0 0
  let cx := f.coeff 1 0
  let cy := f.coeff 0 1
  { u := fK.mul c0 m.u
    v0 := fK.mul c0 m.v0
    v1 := fK.mul c0 m.v1
    w0 := fK.add (fK.add (fK.mul c0 m.w0) (fK.mul cx m.u)) (fK.mul cx m.v0)
    w1 := fK.add (fK.mul c0 m.w1) (fK.mul cy m.u)
    w2 := fK.add (fK.add (fK.mul c0 m.w2) (fK.mul cy m.v0)) (fK.neg (fK.mul cx m.v1))
    w3 := fK.add (fK.add (fK.mul c0 m.w3) (fK.mul cy m.v1)) (fK.neg (fK.mul a (fK.mul cx m.v0))) }

/-- `K[x, y]`-module structure on `M_a = Mod7 K`. -/
def mod7Data {K : Type} (fK : FieldData K) (a : K) :
    ModData (Poly2 K fK) (poly2Ring K fK) (Mod7 K) where
  zero := ⟨fK.zero, fK.zero, fK.zero, fK.zero, fK.zero, fK.zero, fK.zero⟩
  add x y := ⟨fK.add x.u y.u, fK.add x.v0 y.v0, fK.add x.v1 y.v1,
              fK.add x.w0 y.w0, fK.add x.w1 y.w1, fK.add x.w2 y.w2, fK.add x.w3 y.w3⟩
  neg x := ⟨fK.neg x.u, fK.neg x.v0, fK.neg x.v1,
            fK.neg x.w0, fK.neg x.w1, fK.neg x.w2, fK.neg x.w3⟩
  smul := mod7Smul fK a
  add_assoc x y z := Mod7.ext (fK.add_assoc _ _ _) (fK.add_assoc _ _ _) (fK.add_assoc _ _ _)
    (fK.add_assoc _ _ _) (fK.add_assoc _ _ _) (fK.add_assoc _ _ _) (fK.add_assoc _ _ _)
  zero_add x := Mod7.ext (fK.zero_add _) (fK.zero_add _) (fK.zero_add _)
    (fK.zero_add _) (fK.zero_add _) (fK.zero_add _) (fK.zero_add _)
  add_zero x := Mod7.ext (fK.add_zero _) (fK.add_zero _) (fK.add_zero _)
    (fK.add_zero _) (fK.add_zero _) (fK.add_zero _) (fK.add_zero _)
  add_neg x := Mod7.ext (fK.add_neg _) (fK.add_neg _) (fK.add_neg _)
    (fK.add_neg _) (fK.add_neg _) (fK.add_neg _) (fK.add_neg _)
  add_comm x y := Mod7.ext (fK.add_comm _ _) (fK.add_comm _ _) (fK.add_comm _ _)
    (fK.add_comm _ _) (fK.add_comm _ _) (fK.add_comm _ _) (fK.add_comm _ _)
  one_smul x := by
    apply Mod7.ext <;>
    simp only [mod7Smul, poly2Ring, poly2One, and_self, ↓reduceIte,
      Nat.one_ne_zero, and_false, false_and, fK.one_mul, fK.toCommRingData.zero_mul,
      fK.toCommRingData.mul_zero, fK.toCommRingData.neg_zero, fK.add_zero]
  mul_smul f g m := by
    apply Mod7.ext
    · simp only [mod7Smul, poly2Ring, poly2Mul_coeff_00, fK.mul_assoc]
    · simp only [mod7Smul, poly2Ring, poly2Mul_coeff_00, fK.mul_assoc]
    · simp only [mod7Smul, poly2Ring, poly2Mul_coeff_00, fK.mul_assoc]
    · simp only [mod7Smul, poly2Ring, poly2Mul_coeff_00, poly2Mul_coeff_10]
      rw [fK.left_distrib, fK.left_distrib, fK.right_distrib, fK.right_distrib]
      simp only [fK.mul_assoc]
      have hre : ∀ A B C D E : K,
          fK.add (fK.add A (fK.add B C)) (fK.add D E) =
          fK.add (fK.add (fK.add (fK.add A B) D) C) E := by
        intro A B C D E
        rw [← fK.add_assoc (fK.add A (fK.add B C)) D E]
        congr 1
        rw [fK.add_assoc A (fK.add B C) D, fK.add_comm (fK.add B C) D,
            ← fK.add_assoc A D (fK.add B C), ← fK.add_assoc (fK.add A D) B C]
        congr 1
        rw [fK.add_assoc A D B, fK.add_comm D B, ← fK.add_assoc A B D]
      exact hre _ _ _ _ _
    · simp only [mod7Smul, poly2Ring, poly2Mul_coeff_00, poly2Mul_coeff_01]
      rw [fK.left_distrib, fK.right_distrib]
      simp only [fK.mul_assoc, fK.add_assoc]
    · simp only [mod7Smul, poly2Ring, poly2Mul_coeff_00, poly2Mul_coeff_10, poly2Mul_coeff_01]
      rw [fK.left_distrib, fK.left_distrib, fK.right_distrib, fK.right_distrib]
      rw [fK.toCommRingData.mul_neg, fK.toCommRingData.neg_add_distrib]
      simp only [fK.mul_assoc]
      have hre : ∀ A B C D E : K,
          fK.add (fK.add A (fK.add B C)) (fK.add D E) =
          fK.add (fK.add (fK.add (fK.add A B) D) C) E := by
        intro A B C D E
        rw [← fK.add_assoc (fK.add A (fK.add B C)) D E]
        congr 1
        rw [fK.add_assoc A (fK.add B C) D, fK.add_comm (fK.add B C) D,
            ← fK.add_assoc A D (fK.add B C), ← fK.add_assoc (fK.add A D) B C]
        congr 1
        rw [fK.add_assoc A D B, fK.add_comm D B, ← fK.add_assoc A B D]
      exact hre _ _ _ _ _
    · simp only [mod7Smul, poly2Ring, poly2Mul_coeff_00, poly2Mul_coeff_10, poly2Mul_coeff_01]
      rw [fK.left_distrib, fK.left_distrib, fK.right_distrib, fK.right_distrib]
      rw [fK.left_distrib, fK.toCommRingData.mul_neg, fK.toCommRingData.neg_add_distrib]
      simp only [fK.mul_assoc]
      have hcommA : fK.mul (f.coeff 0 0) (fK.mul a (fK.mul (g.coeff 1 0) m.v0)) =
          fK.mul a (fK.mul (f.coeff 0 0) (fK.mul (g.coeff 1 0) m.v0)) := by
        rw [← fK.mul_assoc (f.coeff 0 0) a, fK.mul_comm (f.coeff 0 0) a, fK.mul_assoc]
      rw [hcommA]
      have hre : ∀ A B C D E : K,
          fK.add (fK.add A (fK.add B C)) (fK.add D E) =
          fK.add (fK.add (fK.add (fK.add A B) D) C) E := by
        intro A B C D E
        rw [← fK.add_assoc (fK.add A (fK.add B C)) D E]
        congr 1
        rw [fK.add_assoc A (fK.add B C) D, fK.add_comm (fK.add B C) D,
            ← fK.add_assoc A D (fK.add B C), ← fK.add_assoc (fK.add A D) B C]
        congr 1
        rw [fK.add_assoc A D B, fK.add_comm D B, ← fK.add_assoc A B D]
      exact hre _ _ _ _ _
  smul_add f x y := by
    have h4 : ∀ A B C D : K, fK.add (fK.add A B) (fK.add C D) = fK.add (fK.add A C) (fK.add B D) := by
      intro A B C D
      rw [fK.add_assoc A B (fK.add C D), ← fK.add_assoc B C D, fK.add_comm B C,
          fK.add_assoc C B D, ← fK.add_assoc A C (fK.add B D)]
    have h6 : ∀ A1 A2 B1 B2 C1 C2 : K,
        fK.add (fK.add (fK.add A1 A2) (fK.add B1 B2)) (fK.add C1 C2) =
        fK.add (fK.add (fK.add A1 B1) C1) (fK.add (fK.add A2 B2) C2) := by
      intro A1 A2 B1 B2 C1 C2
      rw [h4 A1 A2 B1 B2, h4]
    apply Mod7.ext
    · exact fK.left_distrib _ _ _
    · exact fK.left_distrib _ _ _
    · exact fK.left_distrib _ _ _
    · simp only [mod7Smul]
      rw [fK.left_distrib, fK.left_distrib, fK.left_distrib, h6]
    · simp only [mod7Smul]
      rw [fK.left_distrib, fK.left_distrib, h4]
    · simp only [mod7Smul]
      rw [fK.left_distrib, fK.left_distrib, fK.left_distrib, fK.toCommRingData.neg_add_distrib, h6]
    · simp only [mod7Smul]
      rw [fK.left_distrib, fK.left_distrib, fK.left_distrib, fK.left_distrib,
          fK.toCommRingData.neg_add_distrib, h6]
  add_smul f g m := by
    have h4 : ∀ A B C D : K, fK.add (fK.add A B) (fK.add C D) = fK.add (fK.add A C) (fK.add B D) := by
      intro A B C D
      rw [fK.add_assoc A B (fK.add C D), ← fK.add_assoc B C D, fK.add_comm B C,
          fK.add_assoc C B D, ← fK.add_assoc A C (fK.add B D)]
    have h6 : ∀ A1 A2 B1 B2 C1 C2 : K,
        fK.add (fK.add (fK.add A1 A2) (fK.add B1 B2)) (fK.add C1 C2) =
        fK.add (fK.add (fK.add A1 B1) C1) (fK.add (fK.add A2 B2) C2) := by
      intro A1 A2 B1 B2 C1 C2
      rw [h4 A1 A2 B1 B2, h4]
    apply Mod7.ext
    · exact fK.right_distrib _ _ _
    · exact fK.right_distrib _ _ _
    · exact fK.right_distrib _ _ _
    · simp only [mod7Smul, poly2Ring, poly2Add]
      rw [fK.right_distrib, fK.right_distrib, fK.right_distrib, h6]
    · simp only [mod7Smul, poly2Ring, poly2Add]
      rw [fK.right_distrib, fK.right_distrib, h4]
    · simp only [mod7Smul, poly2Ring, poly2Add]
      rw [fK.right_distrib, fK.right_distrib, fK.right_distrib, fK.toCommRingData.neg_add_distrib, h6]
    · simp only [mod7Smul, poly2Ring, poly2Add]
      rw [fK.right_distrib, fK.right_distrib, fK.right_distrib, fK.left_distrib,
          fK.toCommRingData.neg_add_distrib, h6]

/-- The 3-dimensional cyclic submodule `N_a <= M_a` defined by `v0 = v1 = w2 = w3 = 0`. -/
def subN {K : Type} (fK : FieldData K) (a : K) :
    Submodule (Poly2 K fK) (poly2Ring K fK) (Mod7 K) (mod7Data fK a) where
  mem m := m.v0 = fK.zero ∧ m.v1 = fK.zero ∧ m.w2 = fK.zero ∧ m.w3 = fK.zero
  zero_mem := ⟨rfl, rfl, rfl, rfl⟩
  add_mem := by
    intro x y ⟨hx1, hx2, hx3, hx4⟩ ⟨hy1, hy2, hy3, hy4⟩
    exact ⟨by simp [mod7Data, hx1, hy1, fK.add_zero],
           by simp [mod7Data, hx2, hy2, fK.add_zero],
           by simp [mod7Data, hx3, hy3, fK.add_zero],
           by simp [mod7Data, hx4, hy4, fK.add_zero]⟩
  smul_mem := by
    intro f m ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [mod7Data, mod7Smul, h1, h2, h3, h4, fK.toCommRingData.mul_zero,
      fK.toCommRingData.neg_zero, fK.add_zero]

/-- `M_a` is finitely generated over `K[x, y]` (by its 7 standard `K`-basis vectors). -/
theorem mod7_finitelyGenerated {K : Type} (fK : FieldData K) (a : K) :
    IsFinitelyGeneratedModule (mod7Data fK a) := by
  let z := fK.zero
  let o := fK.one
  let e1 : Mod7 K := ⟨o, z, z, z, z, z, z⟩
  let e2 : Mod7 K := ⟨z, o, z, z, z, z, z⟩
  let e3 : Mod7 K := ⟨z, z, o, z, z, z, z⟩
  let e4 : Mod7 K := ⟨z, z, z, o, z, z, z⟩
  let e5 : Mod7 K := ⟨z, z, z, z, o, z, z⟩
  let e6 : Mod7 K := ⟨z, z, z, z, z, o, z⟩
  let e7 : Mod7 K := ⟨z, z, z, z, z, z, o⟩
  have h10 : ∀ c : K, (poly2Const fK c).coeff 1 0 = fK.zero := fun _ => rfl
  have h01 : ∀ c : K, (poly2Const fK c).coeff 0 1 = fK.zero := fun _ => rfl
  have h00 : ∀ c : K, (poly2Const fK c).coeff 0 0 = c := fun _ => rfl
  refine ⟨[e1, e2, e3, e4, e5, e6, e7], fun m => ?_⟩
  refine ⟨[poly2Const fK m.u, poly2Const fK m.v0, poly2Const fK m.v1,
           poly2Const fK m.w0, poly2Const fK m.w1, poly2Const fK m.w2, poly2Const fK m.w3], rfl, ?_⟩
  apply Mod7.ext <;>
  simp only [ModData.linComb, mod7Data, mod7Smul, h00, h10, h01, e1, e2, e3, e4, e5, e6, e7, z, o,
    fK.mul_one, fK.toCommRingData.mul_zero,
    fK.toCommRingData.neg_zero, fK.add_zero, fK.zero_add]

/-- `N_a` is a cyclic (hence finitely generated) `K[x, y]`-submodule of `M_a`. -/
theorem subN_finitelyGenerated {K : Type} (fK : FieldData K) (a : K) :
    IsFinitelyGeneratedSubmodule (subN fK a) := by
  let z := fK.zero
  let o := fK.one
  let g : Mod7 K := ⟨o, z, z, z, z, z, z⟩
  have hc00 : ∀ c : K, (poly2Const fK c).coeff 0 0 = c := fun _ => rfl
  have hc10 : ∀ c : K, (poly2Const fK c).coeff 1 0 = fK.zero := fun _ => rfl
  have hc01 : ∀ c : K, (poly2Const fK c).coeff 0 1 = fK.zero := fun _ => rfl
  have hx00 : (poly2X fK).coeff 0 0 = fK.zero := rfl
  have hx10 : (poly2X fK).coeff 1 0 = fK.one := rfl
  have hx01 : (poly2X fK).coeff 0 1 = fK.zero := rfl
  have hy00 : (poly2Y fK).coeff 0 0 = fK.zero := rfl
  have hy10 : (poly2Y fK).coeff 1 0 = fK.zero := rfl
  have hy01 : (poly2Y fK).coeff 0 1 = fK.one := rfl
  refine ⟨[g], ?_, ?_⟩
  · intro x hx
    cases hx with
    | head => exact ⟨rfl, rfl, rfl, rfl⟩
    | tail _ h' => cases h'
  · intro m ⟨hv0, hv1, hw2, hw3⟩
    let p : Poly2 K fK :=
      poly2Add fK (poly2Const fK m.u)
        (poly2Add fK (poly2Mul fK (poly2Const fK m.w0) (poly2X fK))
                     (poly2Mul fK (poly2Const fK m.w1) (poly2Y fK)))
    refine ⟨[p], rfl, ?_⟩
    have hp00 : p.coeff 0 0 = m.u := by
      simp only [p, poly2Add, poly2Mul_coeff_00, hc00, hx00, hy00,
        fK.toCommRingData.mul_zero, fK.add_zero]
    have hp10 : p.coeff 1 0 = m.w0 := by
      simp only [p, poly2Add, poly2Mul_coeff_10, hc00, hc10, hx00, hx10, hy00, hy10,
        fK.mul_one, fK.toCommRingData.mul_zero,
        fK.add_zero, fK.zero_add]
    have hp01 : p.coeff 0 1 = m.w1 := by
      simp only [p, poly2Add, poly2Mul_coeff_01, hc00, hc01, hx00, hx01, hy00, hy01,
        fK.mul_one, fK.toCommRingData.mul_zero,
        fK.add_zero, fK.zero_add]
    apply Mod7.ext
    · simp only [ModData.linComb, mod7Data, mod7Smul, g, z, o, hp00, fK.mul_one, fK.add_zero]
    · simp only [ModData.linComb, mod7Data, mod7Smul, g, z, o, hv0, fK.toCommRingData.mul_zero, fK.add_zero]
    · simp only [ModData.linComb, mod7Data, mod7Smul, g, z, o, hv1, fK.toCommRingData.mul_zero, fK.add_zero]
    · simp only [ModData.linComb, mod7Data, mod7Smul, g, z, o, hp10,
        fK.mul_one, fK.toCommRingData.mul_zero, fK.add_zero, fK.zero_add]
    · simp only [ModData.linComb, mod7Data, mod7Smul, g, z, o, hp01,
        fK.mul_one, fK.toCommRingData.mul_zero, fK.add_zero, fK.zero_add]
    · simp only [ModData.linComb, mod7Data, mod7Smul, g, z, o, hw2,
        fK.toCommRingData.mul_zero, fK.toCommRingData.neg_zero, fK.add_zero]
    · simp only [ModData.linComb, mod7Data, mod7Smul, g, z, o, hw3,
        fK.toCommRingData.mul_zero, fK.toCommRingData.neg_zero, fK.add_zero]

/-- Helper: if `f.coeff 0 0 = 0`, then `f • m` has `u = v0 = v1 = 0`. -/
theorem mod7Smul_c0_zero {K : Type} (fK : FieldData K) (a : K)
    (f : Poly2 K fK) (hf0 : f.coeff 0 0 = fK.zero) (m : Mod7 K) :
    mod7Smul fK a f m =
      ⟨fK.zero, fK.zero, fK.zero,
       fK.add (fK.mul (f.coeff 1 0) m.u) (fK.mul (f.coeff 1 0) m.v0),
       fK.mul (f.coeff 0 1) m.u,
       fK.add (fK.mul (f.coeff 0 1) m.v0) (fK.neg (fK.mul (f.coeff 1 0) m.v1)),
       fK.add (fK.mul (f.coeff 0 1) m.v1) (fK.neg (fK.mul a (fK.mul (f.coeff 1 0) m.v0)))⟩ := by
  apply Mod7.ext <;>
  simp only [mod7Smul, hf0, fK.toCommRingData.zero_mul, fK.zero_add]

/-- Helper: scalar scaling of a `Mod7` element by a field scalar `λ ∈ K`. -/
def mod7Scale {K : Type} (fK : FieldData K) (c : K) (m : Mod7 K) : Mod7 K :=
  ⟨fK.mul c m.u, fK.mul c m.v0, fK.mul c m.v1,
   fK.mul c m.w0, fK.mul c m.w1, fK.mul c m.w2, fK.mul c m.w3⟩

theorem mod7Smul_scale_1jet {K : Type} (fK : FieldData K) (a : K)
    (f g : Poly2 K fK) (lam : K)
    (hf0 : f.coeff 0 0 = fK.zero) (hg0 : g.coeff 0 0 = fK.zero)
    (hx : g.coeff 1 0 = fK.mul lam (f.coeff 1 0))
    (hy : g.coeff 0 1 = fK.mul lam (f.coeff 0 1)) (m : Mod7 K) :
    mod7Smul fK a g m = mod7Smul fK a f (mod7Scale fK lam m) := by
  have hmul3 : ∀ x y z : K, fK.mul (fK.mul lam x) y = fK.mul x (fK.mul lam y) := by
    intro x y _
    rw [fK.mul_comm lam x, fK.mul_assoc]
  rw [mod7Smul_c0_zero fK a g hg0, mod7Smul_c0_zero fK a f hf0]
  apply Mod7.ext
  · rfl
  · rfl
  · rfl
  · simp only [mod7Scale, hx]
    rw [hmul3 _ _ a, hmul3 _ _ a]
  · simp only [mod7Scale, hy]
    exact hmul3 _ _ a
  · simp only [mod7Scale, hx, hy]
    rw [hmul3 _ _ a, hmul3 _ _ a]
  · simp only [mod7Scale, hx, hy]
    rw [hmul3 _ _ a, hmul3 _ _ a]

/-- Helper: if `I` has all `f.coeff 0 0 = 0` and 1-jet spanned by `f0`, then any element of `I M_a`
    is of the form `f0 • m` for a single `m ∈ M_a`. -/
theorem idealMul_dim1 {K : Type} (fK : FieldData K) (a : K)
    (I : Ideal (Poly2 K fK) (poly2Ring K fK))
    (h0 : ∀ g, I.mem g → g.coeff 0 0 = fK.zero)
    (f0 : Poly2 K fK)
    (hspan : ∀ g, I.mem g → ∃ lam : K,
      g.coeff 1 0 = fK.mul lam (f0.coeff 1 0) ∧ g.coeff 0 1 = fK.mul lam (f0.coeff 0 1))
    (hf00 : f0.coeff 0 0 = fK.zero) :
    ∀ terms : List (Poly2 K fK × Mod7 K),
      (∀ p, p ∈ terms → I.mem p.1) →
      ∃ m : Mod7 K, (mod7Data fK a).sumList (terms.map (fun p => mod7Smul fK a p.1 p.2)) =
        mod7Smul fK a f0 m
  | [], _ => ⟨(mod7Data fK a).zero, ((mod7Data fK a).smul_zero f0).symm⟩
  | (g, x) :: rest, h => by
    have hg : I.mem g := h (g, x) (List.Mem.head rest)
    rcases hspan g hg with ⟨lam, hlx, hly⟩
    rcases idealMul_dim1 fK a I h0 f0 hspan hf00 rest (fun p hp => h p (List.Mem.tail _ hp)) with ⟨m', hm'⟩
    refine ⟨(mod7Data fK a).add (mod7Scale fK lam x) m', ?_⟩
    simp only [List.map_cons, ModData.sumList]
    rw [hm', mod7Smul_scale_1jet fK a f0 g lam hf00 (h0 g hg) hlx hly x]
    exact ((mod7Data fK a).smul_add f0 (mod7Scale fK lam x) m').symm

/-- Helper: if `∀ g ∈ I, g.coeff 0 0 = 0 ∧ g.coeff 1 0 = 0 ∧ g.coeff 0 1 = 0`, then `I M_a = {0}`. -/
theorem idealMul_dim0 {K : Type} (fK : FieldData K) (a : K)
    (I : Ideal (Poly2 K fK) (poly2Ring K fK))
    (h0 : ∀ g, I.mem g → g.coeff 0 0 = fK.zero ∧ g.coeff 1 0 = fK.zero ∧ g.coeff 0 1 = fK.zero) :
    ∀ terms : List (Poly2 K fK × Mod7 K),
      (∀ p, p ∈ terms → I.mem p.1) →
      (mod7Data fK a).sumList (terms.map (fun p => mod7Smul fK a p.1 p.2)) = (mod7Data fK a).zero
  | [], _ => rfl
  | (g, x) :: rest, h => by
    have ⟨h00, h10, h01⟩ := h0 g (h (g, x) (List.Mem.head rest))
    have htail := idealMul_dim0 fK a I h0 rest (fun p hp => h p (List.Mem.tail _ hp))
    simp only [List.map_cons, ModData.sumList, htail, (mod7Data fK a).add_zero]
    rw [mod7Smul_c0_zero fK a g h00]
    apply Mod7.ext <;>
    simp only [mod7Data, h10, h01, fK.toCommRingData.zero_mul, fK.toCommRingData.mul_zero,
      fK.toCommRingData.neg_zero, fK.add_zero]

/-- Helper: if `∀ g ∈ I, g.coeff 0 0 = 0`, then any element `z ∈ I M_a` has `z.u = 0`. -/
theorem idealMul_u_zero {K : Type} (fK : FieldData K) (a : K)
    (I : Ideal (Poly2 K fK) (poly2Ring K fK))
    (h0 : ∀ g, I.mem g → g.coeff 0 0 = fK.zero) :
    ∀ terms : List (Poly2 K fK × Mod7 K),
      (∀ p, p ∈ terms → I.mem p.1) →
      ((mod7Data fK a).sumList (terms.map (fun p => mod7Smul fK a p.1 p.2))).u = fK.zero
  | [], _ => rfl
  | (g, x) :: rest, h => by
    have hg0 : g.coeff 0 0 = fK.zero := h0 g (h (g, x) (List.Mem.head rest))
    have htail := idealMul_u_zero fK a I h0 rest (fun p hp => h p (List.Mem.tail _ hp))
    change fK.add (fK.mul (g.coeff 0 0) x.u)
      (((mod7Data fK a).sumList (rest.map (fun p => mod7Smul fK a p.1 p.2))).u) = fK.zero
    rw [hg0, htail, fK.toCommRingData.zero_mul, fK.add_zero]

/-- Helper: `I N ⊆ N ∩ I M` always holds. -/
theorem sumList_mem_sub {R M : Type} {rR : CommRingData R} {mM : ModData R rR M}
    (N : Submodule R rR M mM) (I : Ideal R rR) :
    ∀ terms : List (R × M),
      (∀ p, p ∈ terms → I.mem p.1 ∧ N.mem p.2) →
      N.mem (mM.sumList (terms.map (fun p => mM.smul p.1 p.2)))
  | [], _ => N.zero_mem
  | p :: rest, hterms => by
    simp only [List.map_cons, ModData.sumList]
    exact N.add_mem (N.smul_mem p.1 (hterms p (List.Mem.head rest)).2)
      (sumList_mem_sub N I rest (fun q hq => hterms q (List.Mem.tail _ hq)))

theorem idealMul_sub_subset {R M : Type} {rR : CommRingData R} {mM : ModData R rR M}
    (N : Submodule R rR M mM) (I : Ideal R rR) (x : M)
    (hx : IsInIdealMul mM I N.mem x) : N.mem x ∧ IsInIdealMul mM I (fun _ => True) x := by
  rcases hx with ⟨terms, hterms, heq⟩
  exact ⟨heq ▸ sumList_mem_sub N I terms hterms,
         ⟨terms, fun p hp => ⟨(hterms p hp).1, trivial⟩, heq⟩⟩

/-- Main Algebraic Equivalence (Direction 1): if `a` is not a square in `K`,
    then `N_a` is cyclically pure in `M_a`. -/
theorem not_square_implies_cyclicPure {K : Type} (fK : FieldData K) (a : K)
    (hns : ¬ ∃ t : K, fK.mul t t = a) :
    IsCyclicallyPure (subN fK a) := by
  intro I z
  constructor
  · intro ⟨hzN, hzIM⟩
    -- Case A: some f ∈ I has f.coeff 0 0 ≠ 0
    by_cases hA : ∃ f : Poly2 K fK, I.mem f ∧ f.coeff 0 0 ≠ fK.zero
    · rcases hA with ⟨f, hfI, hf0⟩
      let c0 := f.coeff 0 0
      let c0inv := fK.inv c0
      let u' := fK.mul c0inv z.u
      let w0' := fK.mul c0inv (fK.add z.w0 (fK.neg (fK.mul (f.coeff 1 0) u')))
      let w1' := fK.mul c0inv (fK.add z.w1 (fK.neg (fK.mul (f.coeff 0 1) u')))
      let n : Mod7 K := ⟨u', fK.zero, fK.zero, w0', w1', fK.zero, fK.zero⟩
      have hnN : (subN fK a).mem n := ⟨rfl, rfl, rfl, rfl⟩
      have hfn : mod7Smul fK a f n = z := by
        rcases hzN with ⟨hzv0, hzv1, hzw2, hzw3⟩
        apply Mod7.ext
        · simp only [mod7Smul, n, u', c0inv, c0]
          rw [← fK.mul_assoc, fK.mul_inv_cancel _ hf0, fK.one_mul]
        · simp only [mod7Smul, n, hzv0, fK.toCommRingData.mul_zero]
        · simp only [mod7Smul, n, hzv1, fK.toCommRingData.mul_zero]
        · simp only [mod7Smul, n, w0', c0inv, c0]
          rw [fK.toCommRingData.mul_zero, fK.add_zero, ← fK.mul_assoc,
              fK.mul_inv_cancel _ hf0, fK.one_mul, fK.add_assoc,
              fK.add_comm (fK.neg _), fK.add_neg, fK.add_zero]
        · simp only [mod7Smul, n, w1', c0inv, c0]
          rw [← fK.mul_assoc, fK.mul_inv_cancel _ hf0, fK.one_mul, fK.add_assoc,
              fK.add_comm (fK.neg _), fK.add_neg, fK.add_zero]
        · simp only [mod7Smul, n, hzw2, fK.toCommRingData.mul_zero,
            fK.toCommRingData.neg_zero, fK.add_zero]
        · simp only [mod7Smul, n, hzw3, fK.toCommRingData.mul_zero,
            fK.toCommRingData.neg_zero, fK.add_zero]
      refine ⟨[(f, n)], ?_, ?_⟩
      · intro p hp
        cases hp with
        | head => exact ⟨hfI, hnN⟩
        | tail _ h' => cases h'
      · simp only [List.map_cons, List.map_nil, ModData.sumList, (mod7Data fK a).add_zero]
        exact hfn.symm
    · -- Case B: every f ∈ I has f.coeff 0 0 = 0
      have hB : ∀ f, I.mem f → f.coeff 0 0 = fK.zero := by
        intro f hf
        by_cases hne : f.coeff 0 0 = fK.zero
        · exact hne
        · exact absurd ⟨f, hf, hne⟩ hA
      rcases hzIM with ⟨terms, hterms, hzsum⟩
      have hzu : z.u = fK.zero := by
        rw [hzsum]
        exact idealMul_u_zero fK a I hB terms (fun p hp => (hterms p hp).1)
      -- Subcase B1: ∃ f, g ∈ I with det = f10*g01 - f01*g10 ≠ 0
      by_cases hB1 : ∃ f g : Poly2 K fK, I.mem f ∧ I.mem g ∧
          fK.add (fK.mul (f.coeff 1 0) (g.coeff 0 1)) (fK.neg (fK.mul (f.coeff 0 1) (g.coeff 1 0))) ≠ fK.zero
      · rcases hB1 with ⟨f, g, hfI, hgI, hdet⟩
        let det := fK.add (fK.mul (f.coeff 1 0) (g.coeff 0 1)) (fK.neg (fK.mul (f.coeff 0 1) (g.coeff 1 0)))
        let detInv := fK.inv det
        let al := fK.mul detInv (fK.add (fK.mul (g.coeff 0 1) z.w0) (fK.neg (fK.mul (g.coeff 1 0) z.w1)))
        let be := fK.mul detInv (fK.add (fK.neg (fK.mul (f.coeff 0 1) z.w0)) (fK.mul (f.coeff 1 0) z.w1))
        let n1 : Mod7 K := ⟨al, fK.zero, fK.zero, fK.zero, fK.zero, fK.zero, fK.zero⟩
        let n2 : Mod7 K := ⟨be, fK.zero, fK.zero, fK.zero, fK.zero, fK.zero, fK.zero⟩
        have hfg : (mod7Data fK a).add (mod7Smul fK a f n1) (mod7Smul fK a g n2) = z := by
          rcases hzN with ⟨hzv0, hzv1, hzw2, hzw3⟩
          have hf00 := hB f hfI
          have hg00 := hB g hgI
          -- Prove f10*al + g10*be = z.w0 and f01*al + g01*be = z.w1
          have hlin1 : fK.add (fK.mul (f.coeff 1 0) al) (fK.mul (g.coeff 1 0) be) = z.w0 := by
            have hstep : fK.add (fK.mul (f.coeff 1 0) al) (fK.mul (g.coeff 1 0) be) =
                fK.mul detInv (fK.add
                  (fK.mul (f.coeff 1 0) (fK.add (fK.mul (g.coeff 0 1) z.w0) (fK.neg (fK.mul (g.coeff 1 0) z.w1))))
                  (fK.mul (g.coeff 1 0) (fK.add (fK.neg (fK.mul (f.coeff 0 1) z.w0)) (fK.mul (f.coeff 1 0) z.w1)))) := by
              simp only [al, be]
              rw [← fK.mul_assoc (f.coeff 1 0) detInv, fK.mul_comm (f.coeff 1 0) detInv, fK.mul_assoc,
                  ← fK.mul_assoc (g.coeff 1 0) detInv, fK.mul_comm (g.coeff 1 0) detInv, fK.mul_assoc,
                  ← fK.left_distrib]
            rw [hstep]
            have hnum : fK.add
                (fK.mul (f.coeff 1 0) (fK.add (fK.mul (g.coeff 0 1) z.w0) (fK.neg (fK.mul (g.coeff 1 0) z.w1))))
                (fK.mul (g.coeff 1 0) (fK.add (fK.neg (fK.mul (f.coeff 0 1) z.w0)) (fK.mul (f.coeff 1 0) z.w1))) =
                fK.mul det z.w0 := by
              rw [fK.left_distrib, fK.left_distrib, fK.toCommRingData.mul_neg, fK.toCommRingData.mul_neg]
              simp only [← fK.mul_assoc]
              have hcancel : fK.mul (fK.mul (g.coeff 1 0) (f.coeff 1 0)) z.w1 =
                  fK.mul (fK.mul (f.coeff 1 0) (g.coeff 1 0)) z.w1 := by
                rw [fK.mul_comm (g.coeff 1 0) (f.coeff 1 0)]
              have hswap : fK.mul (fK.mul (g.coeff 1 0) (f.coeff 0 1)) z.w0 =
                  fK.mul (fK.mul (f.coeff 0 1) (g.coeff 1 0)) z.w0 := by
                rw [fK.mul_comm (g.coeff 1 0) (f.coeff 0 1)]
              rw [hcancel, hswap]
              have h4 : ∀ A B C : K, fK.add (fK.add A (fK.neg B)) (fK.add C B) = fK.add A C := by
                intro A B C
                rw [fK.add_assoc A (fK.neg B) (fK.add C B), fK.add_comm C B,
                    ← fK.add_assoc (fK.neg B) B C, fK.toCommRingData.neg_add, fK.zero_add]
              rw [h4]
              simp only [det]
              rw [fK.right_distrib, fK.toCommRingData.neg_mul]
            rw [hnum, ← fK.mul_assoc, fK.inv_mul_cancel hdet, fK.one_mul]
          have hlin2 : fK.add (fK.mul (f.coeff 0 1) al) (fK.mul (g.coeff 0 1) be) = z.w1 := by
            have hstep : fK.add (fK.mul (f.coeff 0 1) al) (fK.mul (g.coeff 0 1) be) =
                fK.mul detInv (fK.add
                  (fK.mul (f.coeff 0 1) (fK.add (fK.mul (g.coeff 0 1) z.w0) (fK.neg (fK.mul (g.coeff 1 0) z.w1))))
                  (fK.mul (g.coeff 0 1) (fK.add (fK.neg (fK.mul (f.coeff 0 1) z.w0)) (fK.mul (f.coeff 1 0) z.w1)))) := by
              simp only [al, be]
              rw [← fK.mul_assoc (f.coeff 0 1) detInv, fK.mul_comm (f.coeff 0 1) detInv, fK.mul_assoc,
                  ← fK.mul_assoc (g.coeff 0 1) detInv, fK.mul_comm (g.coeff 0 1) detInv, fK.mul_assoc,
                  ← fK.left_distrib]
            rw [hstep]
            have hnum : fK.add
                (fK.mul (f.coeff 0 1) (fK.add (fK.mul (g.coeff 0 1) z.w0) (fK.neg (fK.mul (g.coeff 1 0) z.w1))))
                (fK.mul (g.coeff 0 1) (fK.add (fK.neg (fK.mul (f.coeff 0 1) z.w0)) (fK.mul (f.coeff 1 0) z.w1))) =
                fK.mul det z.w1 := by
              rw [fK.left_distrib, fK.left_distrib, fK.toCommRingData.mul_neg, fK.toCommRingData.mul_neg]
              simp only [← fK.mul_assoc]
              have hcancel : fK.mul (fK.mul (g.coeff 0 1) (f.coeff 0 1)) z.w0 =
                  fK.mul (fK.mul (f.coeff 0 1) (g.coeff 0 1)) z.w0 := by
                rw [fK.mul_comm (g.coeff 0 1) (f.coeff 0 1)]
              have hswap : fK.mul (fK.mul (g.coeff 0 1) (f.coeff 1 0)) z.w1 =
                  fK.mul (fK.mul (f.coeff 1 0) (g.coeff 0 1)) z.w1 := by
                rw [fK.mul_comm (g.coeff 0 1) (f.coeff 1 0)]
              rw [hcancel, hswap]
              have h4 : ∀ A B C : K, fK.add (fK.add A (fK.neg B)) (fK.add (fK.neg A) C) = fK.add C (fK.neg B) := by
                intro A B C
                rw [fK.add_assoc A (fK.neg B) (fK.add (fK.neg A) C),
                    ← fK.add_assoc (fK.neg B) (fK.neg A) C,
                    fK.add_comm (fK.neg B) (fK.neg A),
                    fK.add_assoc (fK.neg A) (fK.neg B) C,
                    ← fK.add_assoc A (fK.neg A) (fK.add (fK.neg B) C),
                    fK.add_neg, fK.zero_add, fK.add_comm]
              rw [h4]
              simp only [det]
              rw [fK.right_distrib, fK.toCommRingData.neg_mul]
            rw [hnum, ← fK.mul_assoc, fK.inv_mul_cancel hdet, fK.one_mul]
          apply Mod7.ext
          · simp only [mod7Data, mod7Smul, n1, n2, hf00, hg00, hzu,
              fK.toCommRingData.zero_mul, fK.add_zero]
          · simp only [mod7Data, mod7Smul, n1, n2, hzv0, fK.toCommRingData.mul_zero, fK.add_zero]
          · simp only [mod7Data, mod7Smul, n1, n2, hzv1, fK.toCommRingData.mul_zero, fK.add_zero]
          · simp only [mod7Data, mod7Smul, n1, n2, hf00, hg00,
              fK.toCommRingData.zero_mul, fK.toCommRingData.mul_zero, fK.zero_add, fK.add_zero]
            exact hlin1
          · simp only [mod7Data, mod7Smul, n1, n2, hf00, hg00,
              fK.toCommRingData.zero_mul, fK.toCommRingData.mul_zero, fK.zero_add, fK.add_zero]
            exact hlin2
          · simp only [mod7Data, mod7Smul, n1, n2, hzw2, fK.toCommRingData.mul_zero,
              fK.toCommRingData.neg_zero, fK.add_zero]
          · simp only [mod7Data, mod7Smul, n1, n2, hzw3, fK.toCommRingData.mul_zero,
              fK.toCommRingData.neg_zero, fK.add_zero]
        refine ⟨[(f, n1), (g, n2)], ?_, ?_⟩
        · intro p hp
          cases hp with
          | head => exact ⟨hfI, ⟨rfl, rfl, rfl, rfl⟩⟩
          | tail _ h' =>
            cases h' with
            | head => exact ⟨hgI, ⟨rfl, rfl, rfl, rfl⟩⟩
            | tail _ h'' => cases h''
        · simp only [List.map_cons, List.map_nil, ModData.sumList, (mod7Data fK a).add_zero]
          exact hfg.symm
      · -- Subcase B2 & B3: every pair f, g ∈ I has f10*g01 = f01*g10
        have hdet0 : ∀ f g : Poly2 K fK, I.mem f → I.mem g →
            fK.mul (f.coeff 1 0) (g.coeff 0 1) = fK.mul (f.coeff 0 1) (g.coeff 1 0) := by
          intro f g hf hg
          exact Classical.byContradiction fun hne => hB1 ⟨f, g, hf, hg, fun hzero =>
            hne (fK.toCommRingData.eq_of_sub_eq_zero hzero)⟩
        by_cases hB2 : ∃ f0 : Poly2 K fK, I.mem f0 ∧ (f0.coeff 1 0 ≠ fK.zero ∨ f0.coeff 0 1 ≠ fK.zero)
        · -- Subcase B3: 1-jet of I is 1-dimensional, spanned by f0
          rcases hB2 with ⟨f0, hf0I, hf0ne⟩
          have hf00 : f0.coeff 0 0 = fK.zero := hB f0 hf0I
          have hspan : ∀ g, I.mem g → ∃ lam : K,
              g.coeff 1 0 = fK.mul lam (f0.coeff 1 0) ∧ g.coeff 0 1 = fK.mul lam (f0.coeff 0 1) := by
            intro g hgI
            have hcross := hdet0 f0 g hf0I hgI
            cases hf0ne with
            | inl hcx =>
              refine ⟨fK.mul (g.coeff 1 0) (fK.inv (f0.coeff 1 0)), ?_, ?_⟩
              · rw [fK.mul_assoc, fK.inv_mul_cancel hcx, fK.mul_one]
              · have h1 : fK.mul (fK.inv (f0.coeff 1 0)) (fK.mul (f0.coeff 1 0) (g.coeff 0 1)) =
                    fK.mul (fK.inv (f0.coeff 1 0)) (fK.mul (f0.coeff 0 1) (g.coeff 1 0)) :=
                  congrArg (fK.mul (fK.inv (f0.coeff 1 0))) hcross
                rw [← fK.mul_assoc, fK.inv_mul_cancel hcx, fK.one_mul] at h1
                rw [h1, fK.mul_comm (f0.coeff 0 1) (g.coeff 1 0), ← fK.mul_assoc,
                    fK.mul_comm (fK.inv (f0.coeff 1 0)) (g.coeff 1 0)]
            | inr hcy =>
              refine ⟨fK.mul (g.coeff 0 1) (fK.inv (f0.coeff 0 1)), ?_, ?_⟩
              · have h1 : fK.mul (fK.inv (f0.coeff 0 1)) (fK.mul (f0.coeff 0 1) (g.coeff 1 0)) =
                    fK.mul (fK.inv (f0.coeff 0 1)) (fK.mul (f0.coeff 1 0) (g.coeff 0 1)) :=
                  congrArg (fK.mul (fK.inv (f0.coeff 0 1))) hcross.symm
                rw [← fK.mul_assoc, fK.inv_mul_cancel hcy, fK.one_mul] at h1
                rw [h1, fK.mul_comm (f0.coeff 1 0) (g.coeff 0 1), ← fK.mul_assoc,
                    fK.mul_comm (fK.inv (f0.coeff 0 1)) (g.coeff 0 1)]
              · rw [fK.mul_assoc, fK.inv_mul_cancel hcy, fK.mul_one]
          rcases idealMul_dim1 fK a I hB f0 hspan hf00 terms (fun p hp => (hterms p hp).1) with ⟨m, hm⟩
          have hz_eq : z = mod7Smul fK a f0 m := hzsum.trans hm
          have hz_c0 := mod7Smul_c0_zero fK a f0 hf00 m
          rw [hz_c0] at hz_eq
          rcases hzN with ⟨_, _, hzw2, hzw3⟩
          have hw2_zero : fK.add (fK.mul (f0.coeff 0 1) m.v0) (fK.neg (fK.mul (f0.coeff 1 0) m.v1)) = fK.zero := by
            rw [hz_eq] at hzw2; exact hzw2
          have hw3_zero : fK.add (fK.mul (f0.coeff 0 1) m.v1) (fK.neg (fK.mul a (fK.mul (f0.coeff 1 0) m.v0))) = fK.zero := by
            rw [hz_eq] at hzw3; exact hzw3
          have heq1 : fK.mul (f0.coeff 0 1) m.v0 = fK.mul (f0.coeff 1 0) m.v1 :=
            fK.toCommRingData.eq_of_sub_eq_zero hw2_zero
          have heq2 : fK.mul (f0.coeff 0 1) m.v1 = fK.mul a (fK.mul (f0.coeff 1 0) m.v0) :=
            fK.toCommRingData.eq_of_sub_eq_zero hw3_zero
          -- Key claim: f0.coeff 1 0 * m.v0 = 0
          have hcxv0 : fK.mul (f0.coeff 1 0) m.v0 = fK.zero := by
            exact Classical.byContradiction fun hne => by
              have hcx_ne : f0.coeff 1 0 ≠ fK.zero := by
                intro h; rw [h, fK.toCommRingData.zero_mul] at hne; exact hne rfl
              let t := fK.mul (f0.coeff 0 1) (fK.inv (f0.coeff 1 0))
              have hv1_eq : m.v1 = fK.mul t m.v0 := by
                have h1 : fK.mul (fK.inv (f0.coeff 1 0)) (fK.mul (f0.coeff 1 0) m.v1) =
                    fK.mul (fK.inv (f0.coeff 1 0)) (fK.mul (f0.coeff 0 1) m.v0) :=
                  congrArg (fK.mul (fK.inv (f0.coeff 1 0))) heq1.symm
                rw [← fK.mul_assoc, fK.inv_mul_cancel hcx_ne, fK.one_mul] at h1
                rw [h1, ← fK.mul_assoc, fK.mul_comm (fK.inv (f0.coeff 1 0)) (f0.coeff 0 1)]
              have ht2 : fK.mul t t = a := by
                have hmul : fK.mul (fK.mul t t) (fK.mul (f0.coeff 1 0) m.v0) =
                    fK.mul a (fK.mul (f0.coeff 1 0) m.v0) := by
                  have hstep : fK.mul (fK.mul t t) (fK.mul (f0.coeff 1 0) m.v0) =
                      fK.mul (f0.coeff 0 1) (fK.mul t m.v0) := by
                    calc fK.mul (fK.mul t t) (fK.mul (f0.coeff 1 0) m.v0)
                        = fK.mul t (fK.mul t (fK.mul (f0.coeff 1 0) m.v0)) := fK.mul_assoc _ _ _
                      _ = fK.mul t (fK.mul (fK.mul t (f0.coeff 1 0)) m.v0) := by rw [← fK.mul_assoc t (f0.coeff 1 0) m.v0]
                      _ = fK.mul t (fK.mul (f0.coeff 0 1) m.v0) := by
                            have htcx : fK.mul t (f0.coeff 1 0) = f0.coeff 0 1 := by
                              simp only [t]
                              rw [fK.mul_assoc, fK.inv_mul_cancel hcx_ne, fK.mul_one]
                            rw [htcx]
                      _ = fK.mul (fK.mul t (f0.coeff 0 1)) m.v0 := (fK.mul_assoc _ _ _).symm
                      _ = fK.mul (fK.mul (f0.coeff 0 1) t) m.v0 := by rw [fK.mul_comm t (f0.coeff 0 1)]
                      _ = fK.mul (f0.coeff 0 1) (fK.mul t m.v0) := fK.mul_assoc _ _ _
                  rw [hstep, ← hv1_eq, heq2]
                have hcancel := congrArg (fun x => fK.mul x (fK.inv (fK.mul (f0.coeff 1 0) m.v0))) hmul
                rw [fK.mul_assoc (fK.mul t t), fK.mul_assoc a, fK.mul_inv_cancel _ hne, fK.mul_one, fK.mul_one] at hcancel
                exact hcancel
              exact hns ⟨t, ht2⟩
          -- Now z = f0 • (m.u, 0, 0, 0, 0, 0, 0) ∈ I N_a!
          let n0 : Mod7 K := ⟨m.u, fK.zero, fK.zero, fK.zero, fK.zero, fK.zero, fK.zero⟩
          have hz_n0 : z = mod7Smul fK a f0 n0 := by
            rw [hz_eq, mod7Smul_c0_zero fK a f0 hf00 n0]
            apply Mod7.ext
            · rfl
            · rfl
            · rfl
            · simp only [n0, hcxv0, fK.toCommRingData.mul_zero, fK.add_zero]
            · rfl
            · simp only [n0, hw2_zero, fK.toCommRingData.mul_zero, fK.toCommRingData.neg_zero, fK.add_zero]
            · simp only [n0, hw3_zero, fK.toCommRingData.mul_zero, fK.toCommRingData.neg_zero, fK.add_zero]
          refine ⟨[(f0, n0)], ?_, ?_⟩
          · intro p hp
            cases hp with
            | head => exact ⟨hf0I, ⟨rfl, rfl, rfl, rfl⟩⟩
            | tail _ h' => cases h'
          · simp only [List.map_cons, List.map_nil, ModData.sumList, (mod7Data fK a).add_zero]
            exact hz_n0
        · -- Subcase B2: every g ∈ I has g00 = g10 = g01 = 0, so z = 0 ∈ I N_a
          have hzeroAll : ∀ g, I.mem g → g.coeff 0 0 = fK.zero ∧ g.coeff 1 0 = fK.zero ∧ g.coeff 0 1 = fK.zero := by
            intro g hg
            refine ⟨hB g hg, ?_, ?_⟩
            · exact Classical.byContradiction fun hne => hB2 ⟨g, hg, Or.inl hne⟩
            · exact Classical.byContradiction fun hne => hB2 ⟨g, hg, Or.inr hne⟩
          have hz0 : z = (mod7Data fK a).zero := by
            rw [hzsum]
            exact idealMul_dim0 fK a I hzeroAll terms (fun p hp => (hterms p hp).1)
          exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), hz0⟩
  · exact idealMul_sub_subset (subN fK a) I z

/-- Main Algebraic Equivalence (Direction 2): if `a ≠ 0` and `N_a` is RD-pure in `M_a`,
    then `a` is not a square in `K`. -/
theorem rdPure_implies_not_square {K : Type} (fK : FieldData K) (a : K) (ha : a ≠ fK.zero)
    (hrd : IsRDPure (subN fK a)) : ¬ ∃ t : K, fK.mul t t = a := by
  intro ⟨t, ht⟩
  have ht_ne : t ≠ fK.zero := by
    intro h
    rw [h, fK.toCommRingData.zero_mul] at ht
    exact ha ht.symm
  -- Take r = x + t * y
  let r : Poly2 K fK := poly2Add fK (poly2X fK) (poly2Mul fK (poly2Const fK t) (poly2Y fK))
  have hc00 : (poly2Const fK t).coeff 0 0 = t := rfl
  have hc10 : (poly2Const fK t).coeff 1 0 = fK.zero := rfl
  have hc01 : (poly2Const fK t).coeff 0 1 = fK.zero := rfl
  have hx00 : (poly2X fK).coeff 0 0 = fK.zero := rfl
  have hx10 : (poly2X fK).coeff 1 0 = fK.one := rfl
  have hx01 : (poly2X fK).coeff 0 1 = fK.zero := rfl
  have hy00 : (poly2Y fK).coeff 0 0 = fK.zero := rfl
  have hy10 : (poly2Y fK).coeff 1 0 = fK.zero := rfl
  have hy01 : (poly2Y fK).coeff 0 1 = fK.one := rfl
  have hr00 : r.coeff 0 0 = fK.zero := by
    simp only [r, poly2Add, poly2Mul_coeff_00, hc00, hx00, hy00,
      fK.toCommRingData.mul_zero, fK.add_zero]
  have hr10 : r.coeff 1 0 = fK.one := by
    simp only [r, poly2Add, poly2Mul_coeff_10, hc00, hc10, hx10, hy00, hy10,
      fK.toCommRingData.mul_zero, fK.add_zero]
  have hr01 : r.coeff 0 1 = t := by
    simp only [r, poly2Add, poly2Mul_coeff_01, hc00, hc01, hx01, hy00, hy01,
      fK.mul_one, fK.toCommRingData.mul_zero,
      fK.add_zero, fK.zero_add]
  let m : Mod7 K := ⟨fK.zero, fK.one, t, fK.zero, fK.zero, fK.zero, fK.zero⟩
  let z : Mod7 K := ⟨fK.zero, fK.zero, fK.zero, fK.one, fK.zero, fK.zero, fK.zero⟩
  have hrm : mod7Smul fK a r m = z := by
    rw [mod7Smul_c0_zero fK a r hr00 m]
    apply Mod7.ext
    · rfl
    · rfl
    · rfl
    · simp only [m, z, hr10, fK.toCommRingData.mul_zero, fK.mul_one, fK.zero_add]
    · simp only [m, z, fK.toCommRingData.mul_zero]
    · simp only [m, z, hr10, hr01, fK.mul_one, fK.one_mul, fK.add_neg]
    · simp only [m, z, hr10, hr01, ht, fK.mul_one, fK.add_neg]
  have hzN : (subN fK a).mem z := ⟨rfl, rfl, rfl, rfl⟩
  have hres := (hrd r z).mp ⟨hzN, ⟨m, hrm.symm⟩⟩
  rcases hres with ⟨n, ⟨hnv0, _, _, _⟩, hzn⟩
  change z = mod7Smul fK a r n at hzn
  rw [mod7Smul_c0_zero fK a r hr00 n] at hzn
  have hw0_eq : fK.one = fK.add (fK.mul (r.coeff 1 0) n.u) (fK.mul (r.coeff 1 0) n.v0) :=
    congrArg Mod7.w0 hzn
  have hw1_eq : fK.zero = fK.mul (r.coeff 0 1) n.u :=
    congrArg Mod7.w1 hzn
  rw [hr10, hnv0, fK.one_mul, fK.toCommRingData.mul_zero, fK.add_zero] at hw0_eq
  rw [hr01, ← hw0_eq, fK.mul_one] at hw1_eq
  exact ht_ne hw1_eq.symm

/-- Exact algebraic equivalence for cyclic purity. -/
theorem isCyclicallyPure_iff_not_square {K : Type} (fK : FieldData K) (a : K) (ha : a ≠ fK.zero) :
    IsCyclicallyPure (subN fK a) ↔ ¬ ∃ t : K, fK.mul t t = a :=
  ⟨fun hcp => rdPure_implies_not_square fK a ha (cyclicPure_implies_rdPure hcp),
   not_square_implies_cyclicPure fK a⟩

/-- Exact algebraic equivalence for RD-purity. -/
theorem isRDPure_iff_not_square {K : Type} (fK : FieldData K) (a : K) (ha : a ≠ fK.zero) :
    IsRDPure (subN fK a) ↔ ¬ ∃ t : K, fK.mul t t = a :=
  ⟨rdPure_implies_not_square fK a ha,
   fun hns => cyclicPure_implies_rdPure (not_square_implies_cyclicPure fK a hns)⟩

/-! ## Section 4: Rationals, Primes, Square-Root Tower, and Kummer Independence -/

/-- Canonical reduced rational numbers `Q`. -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den
  coprime : Nat.gcd num.natAbs den = 1

theorem RatQ.ext {x y : RatQ} (hn : x.num = y.num) (hd : x.den = y.den) : x = y := by
  cases x; cases y
  simp only [RatQ.mk.injEq]
  exact ⟨hn, hd⟩

instance : DecidableEq RatQ := fun x y =>
  if h1 : x.num = y.num then
    if h2 : x.den = y.den then isTrue (RatQ.ext h1 h2)
    else isFalse (fun h => h2 (congrArg RatQ.den h))
  else isFalse (fun h => h1 (congrArg RatQ.num h))

/-- Helper: `Int.tdiv` exact division when `g ∣ a.natAbs`. -/
theorem int_ediv_mul_cancel_of_dvd {a : Int} {g : Nat} (hg : g ∣ a.natAbs) :
    (a / (g : Int)) * (g : Int) = a := by
  have hdvd : (g : Int) ∣ a := Int.ofNat_dvd_left.mpr hg
  exact Int.ediv_mul_cancel hdvd

theorem natAbs_ediv_of_dvd {a : Int} {g : Nat} (hg : g ∣ a.natAbs) (hgp : 0 < g) :
    (a / (g : Int)).natAbs = a.natAbs / g := by
  have hmul : ((a / (g : Int)).natAbs) * g = a.natAbs := by
    have h1 := congrArg Int.natAbs (int_ediv_mul_cancel_of_dvd hg)
    rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  have h2 : (a.natAbs / g) * g = a.natAbs := Nat.div_mul_cancel hg
  exact Nat.eq_of_mul_eq_mul_right hgp (hmul.trans h2.symm)

theorem gcd_div_gcd_eq_one {a b : Nat} (hb : 0 < b) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb
  have ha : g ∣ a := Nat.gcd_dvd_left a b
  have hbd : g ∣ b := Nat.gcd_dvd_right a b
  have hmul : g * Nat.gcd (a / g) (b / g) = g := by
    rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' ha, Nat.mul_div_cancel' hbd]
  have h1 : g * Nat.gcd (a / g) (b / g) = g * 1 := by rw [hmul, Nat.mul_one]
  exact Nat.eq_of_mul_eq_mul_left hg_pos h1

/-- Smart constructor for reduced rationals. -/
def mkRat (a : Int) (b : Nat) (hb : 0 < b) : RatQ :=
  let g := Nat.gcd a.natAbs b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a.natAbs hb
  have hbd : g ∣ b := Nat.gcd_dvd_right a.natAbs b
  have hden_pos : 0 < b / g := Nat.div_pos (Nat.le_of_dvd hb hbd) hg_pos
  have hcop : Nat.gcd (a / (g : Int)).natAbs (b / g) = 1 := by
    rw [natAbs_ediv_of_dvd (Nat.gcd_dvd_left a.natAbs b) hg_pos]
    exact gcd_div_gcd_eq_one hb
  ⟨a / (g : Int), b / g, hden_pos, hcop⟩

theorem mkRat_cross (a : Int) (b : Nat) (hb : 0 < b) :
    (mkRat a b hb).num * (b : Int) = a * ((mkRat a b hb).den : Int) := by
  simp only [mkRat]
  let g := Nat.gcd a.natAbs b
  have hga : g ∣ a.natAbs := Nat.gcd_dvd_left a.natAbs b
  have hgb : g ∣ b := Nat.gcd_dvd_right a.natAbs b
  have hb_eq : (b : Int) = ((b / g : Nat) : Int) * (g : Int) := by
    exact_mod_cast (Nat.div_mul_cancel hgb).symm
  calc (a / (g : Int)) * (b : Int)
      = (a / (g : Int)) * (((b / g : Nat) : Int) * (g : Int)) := by rw [hb_eq]
    _ = ((a / (g : Int)) * (g : Int)) * ((b / g : Nat) : Int) := by
          rw [Int.mul_comm ((b / g : Nat) : Int) (g : Int), ← Int.mul_assoc]
    _ = a * ((b / g : Nat) : Int) := by rw [int_ediv_mul_cancel_of_dvd hga]

theorem ratQ_eq_of_cross {x y : RatQ} (h : x.num * (y.den : Int) = y.num * (x.den : Int)) : x = y := by
  have habs : x.num.natAbs * y.den = y.num.natAbs * x.den := by
    have h1 := congrArg Int.natAbs h
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    exact h1
  have hxd_dvd : x.den ∣ y.den := by
    have h1 : x.den ∣ x.num.natAbs * y.den := ⟨y.num.natAbs, by rw [habs, Nat.mul_comm]⟩
    have hcop : Nat.Coprime x.den x.num.natAbs := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm]
      exact x.coprime
    exact hcop.dvd_of_dvd_mul_left h1
  have hyd_dvd : y.den ∣ x.den := by
    have h1 : y.den ∣ y.num.natAbs * x.den := ⟨x.num.natAbs, by rw [← habs, Nat.mul_comm]⟩
    have hcop : Nat.Coprime y.den y.num.natAbs := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm]
      exact y.coprime
    exact hcop.dvd_of_dvd_mul_left h1
  have hden : x.den = y.den := Nat.dvd_antisymm hxd_dvd hyd_dvd
  have hnum : x.num = y.num := by
    rw [hden] at h
    have hpos : (y.den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt y.den_pos)
    exact Int.eq_of_mul_eq_mul_right hpos h
  exact RatQ.ext hnum hden

theorem mkRat_eq_iff {a c : Int} {b d : Nat} (hb : 0 < b) (hd : 0 < d) :
    mkRat a b hb = mkRat c d hd ↔ a * (d : Int) = c * (b : Int) := by
  constructor
  · intro heq
    have h1 := mkRat_cross a b hb
    have h2 := mkRat_cross c d hd
    rw [heq] at h1
    -- (mkRat c d hd).num * b = a * (mkRat c d hd).den and (mkRat c d hd).num * d = c * (mkRat c d hd).den
    have h3 : (a * (d : Int)) * ((mkRat c d hd).den : Int) = (c * (b : Int)) * ((mkRat c d hd).den : Int) := by
      calc (a * (d : Int)) * ((mkRat c d hd).den : Int)
          = (a * ((mkRat c d hd).den : Int)) * (d : Int) := by
              rw [Int.mul_assoc, Int.mul_comm (d : Int), ← Int.mul_assoc]
        _ = ((mkRat c d hd).num * (b : Int)) * (d : Int) := by rw [← h1]
        _ = ((mkRat c d hd).num * (d : Int)) * (b : Int) := by
              rw [Int.mul_assoc, Int.mul_comm (b : Int) (d : Int), ← Int.mul_assoc]
        _ = (c * ((mkRat c d hd).den : Int)) * (b : Int) := by rw [h2]
        _ = (c * (b : Int)) * ((mkRat c d hd).den : Int) := by
              rw [Int.mul_assoc, Int.mul_comm ((mkRat c d hd).den : Int) (b : Int), ← Int.mul_assoc]
    have hpos : ((mkRat c d hd).den : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (mkRat c d hd).den_pos)
    exact Int.eq_of_mul_eq_mul_right hpos h3
  · intro hcross
    apply ratQ_eq_of_cross
    have h1 := mkRat_cross a b hb
    have h2 := mkRat_cross c d hd
    have hbd : ((b : Int) * (d : Int)) ≠ 0 :=
      Int.mul_ne_zero (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hb)) (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd))
    apply Int.eq_of_mul_eq_mul_right hbd
    calc (mkRat a b hb).num * ((mkRat c d hd).den : Int) * ((b : Int) * (d : Int))
        = ((mkRat a b hb).num * (b : Int)) * (((mkRat c d hd).den : Int) * (d : Int)) := by
            rw [Int.mul_assoc, ← Int.mul_assoc ((mkRat c d hd).den : Int) (b : Int) (d : Int),
                Int.mul_comm ((mkRat c d hd).den : Int) (b : Int),
                Int.mul_assoc (b : Int) ((mkRat c d hd).den : Int) (d : Int),
                ← Int.mul_assoc]
      _ = (a * ((mkRat a b hb).den : Int)) * (((mkRat c d hd).den : Int) * (d : Int)) := by rw [h1]
      _ = (a * (d : Int)) * (((mkRat a b hb).den : Int) * ((mkRat c d hd).den : Int)) := by
            rw [Int.mul_assoc a, Int.mul_comm ((mkRat a b hb).den : Int),
                Int.mul_assoc ((mkRat c d hd).den : Int) (d : Int),
                Int.mul_comm (d : Int) ((mkRat a b hb).den : Int),
                ← Int.mul_assoc ((mkRat c d hd).den : Int) ((mkRat a b hb).den : Int) (d : Int),
                Int.mul_comm (((mkRat c d hd).den : Int) * ((mkRat a b hb).den : Int)) (d : Int),
                ← Int.mul_assoc, Int.mul_comm ((mkRat c d hd).den : Int) ((mkRat a b hb).den : Int)]
      _ = (c * (b : Int)) * (((mkRat a b hb).den : Int) * ((mkRat c d hd).den : Int)) := by rw [hcross]
      _ = (c * ((mkRat c d hd).den : Int)) * (((mkRat a b hb).den : Int) * (b : Int)) := by
            rw [Int.mul_assoc c, Int.mul_comm (b : Int),
                Int.mul_assoc ((mkRat a b hb).den : Int) ((mkRat c d hd).den : Int) (b : Int),
                Int.mul_comm ((mkRat c d hd).den : Int) (b : Int),
                ← Int.mul_assoc ((mkRat a b hb).den : Int) (b : Int) ((mkRat c d hd).den : Int),
                Int.mul_comm (((mkRat a b hb).den : Int) * (b : Int)) ((mkRat c d hd).den : Int),
                ← Int.mul_assoc]
      _ = ((mkRat c d hd).num * (d : Int)) * (((mkRat a b hb).den : Int) * (b : Int)) := by rw [← h2]
      _ = (mkRat c d hd).num * ((mkRat a b hb).den : Int) * ((b : Int) * (d : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (d : Int), Int.mul_assoc ((mkRat a b hb).den : Int),
                Int.mul_comm (b : Int) (d : Int), ← Int.mul_assoc]

theorem mkRat_self (x : RatQ) : mkRat x.num x.den x.den_pos = x := by
  apply ratQ_eq_of_cross
  exact mkRat_cross x.num x.den x.den_pos

def ratZero : RatQ := ⟨0, 1, Nat.zero_lt_one, rfl⟩
def ratOne : RatQ := ⟨1, 1, Nat.zero_lt_one, rfl⟩
def ratOfNat (n : Nat) : RatQ := ⟨(n : Int), 1, Nat.zero_lt_one, by simp [Nat.gcd_one_right]⟩
def ratAdd (x y : RatQ) : RatQ :=
  mkRat (x.num * (y.den : Int) + y.num * (x.den : Int)) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos)
def ratNeg (x : RatQ) : RatQ :=
  ⟨-x.num, x.den, x.den_pos, by rw [Int.natAbs_neg]; exact x.coprime⟩
def ratMul (x y : RatQ) : RatQ :=
  mkRat (x.num * y.num) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos)
def ratInv (x : RatQ) : RatQ :=
  if h : x.num = 0 then ratZero
  else
    let num' : Int := if x.num > 0 then (x.den : Int) else -(x.den : Int)
    let den' : Nat := x.num.natAbs
    have hd : 0 < den' := Int.natAbs_pos.mpr h
    mkRat num' den' hd

theorem ratAdd_mkRat (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    ratAdd (mkRat a b hb) (mkRat c d hd) = mkRat (a * (d : Int) + c * (b : Int)) (b * d) (Nat.mul_pos hb hd) := by
  let x := mkRat a b hb
  let y := mkRat c d hd
  change mkRat (x.num * (y.den : Int) + y.num * (x.den : Int)) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos) =
         mkRat (a * (d : Int) + c * (b : Int)) (b * d) (Nat.mul_pos hb hd)
  rw [mkRat_eq_iff]
  have hx : x.num * (b : Int) = a * (x.den : Int) := mkRat_cross a b hb
  have hy : y.num * (d : Int) = c * (y.den : Int) := mkRat_cross c d hd
  rw [Int.natCast_mul, Int.natCast_mul, Int.add_mul, Int.add_mul]
  have h1 : x.num * (y.den : Int) * ((b : Int) * (d : Int)) = a * (d : Int) * ((x.den : Int) * (y.den : Int)) := by
    calc x.num * (y.den : Int) * ((b : Int) * (d : Int))
        = (x.num * (b : Int)) * ((y.den : Int) * (d : Int)) := by
            rw [Int.mul_assoc x.num (y.den : Int), ← Int.mul_assoc (y.den : Int) (b : Int) (d : Int),
                Int.mul_comm (y.den : Int) (b : Int), Int.mul_assoc (b : Int), ← Int.mul_assoc]
      _ = (a * (x.den : Int)) * ((y.den : Int) * (d : Int)) := by rw [hx]
      _ = a * (d : Int) * ((x.den : Int) * (y.den : Int)) := by
            rw [Int.mul_assoc a (x.den : Int), Int.mul_comm (y.den : Int) (d : Int),
                ← Int.mul_assoc (x.den : Int) (d : Int) (y.den : Int),
                Int.mul_comm (x.den : Int) (d : Int),
                Int.mul_assoc (d : Int) (x.den : Int) (y.den : Int), ← Int.mul_assoc]
  have h2 : y.num * (x.den : Int) * ((b : Int) * (d : Int)) = c * (b : Int) * ((x.den : Int) * (y.den : Int)) := by
    calc y.num * (x.den : Int) * ((b : Int) * (d : Int))
        = (y.num * (d : Int)) * ((x.den : Int) * (b : Int)) := by
            rw [Int.mul_assoc y.num (x.den : Int), Int.mul_comm (b : Int) (d : Int),
                ← Int.mul_assoc (x.den : Int) (d : Int) (b : Int),
                Int.mul_comm (x.den : Int) (d : Int), Int.mul_assoc (d : Int), ← Int.mul_assoc]
      _ = (c * (y.den : Int)) * ((x.den : Int) * (b : Int)) := by rw [hy]
      _ = c * (b : Int) * ((x.den : Int) * (y.den : Int)) := by
            rw [Int.mul_assoc c (y.den : Int), Int.mul_comm (x.den : Int) (b : Int),
                ← Int.mul_assoc (y.den : Int) (b : Int) (x.den : Int),
                Int.mul_comm (y.den : Int) (b : Int),
                Int.mul_assoc (b : Int) (y.den : Int) (x.den : Int),
                Int.mul_comm (y.den : Int) (x.den : Int), ← Int.mul_assoc]
  rw [h1, h2]

theorem ratMul_mkRat (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    ratMul (mkRat a b hb) (mkRat c d hd) = mkRat (a * c) (b * d) (Nat.mul_pos hb hd) := by
  let x := mkRat a b hb
  let y := mkRat c d hd
  change mkRat (x.num * y.num) (x.den * y.den) (Nat.mul_pos x.den_pos y.den_pos) =
         mkRat (a * c) (b * d) (Nat.mul_pos hb hd)
  rw [mkRat_eq_iff]
  have hx : x.num * (b : Int) = a * (x.den : Int) := mkRat_cross a b hb
  have hy : y.num * (d : Int) = c * (y.den : Int) := mkRat_cross c d hd
  rw [Int.natCast_mul, Int.natCast_mul]
  calc x.num * y.num * ((b : Int) * (d : Int))
      = (x.num * (b : Int)) * (y.num * (d : Int)) := by
          rw [Int.mul_assoc x.num y.num, ← Int.mul_assoc y.num (b : Int) (d : Int),
              Int.mul_comm y.num (b : Int), Int.mul_assoc (b : Int), ← Int.mul_assoc]
    _ = (a * (x.den : Int)) * (c * (y.den : Int)) := by rw [hx, hy]
    _ = a * c * ((x.den : Int) * (y.den : Int)) := by
          rw [Int.mul_assoc a (x.den : Int), ← Int.mul_assoc (x.den : Int) c (y.den : Int),
              Int.mul_comm (x.den : Int) c, Int.mul_assoc c, ← Int.mul_assoc]

theorem ratZero_eq_mkRat : ratZero = mkRat 0 1 Nat.zero_lt_one := (mkRat_self ratZero).symm
theorem ratOne_eq_mkRat : ratOne = mkRat 1 1 Nat.zero_lt_one := (mkRat_self ratOne).symm
theorem ratOfNat_eq_mkRat (n : Nat) : ratOfNat n = mkRat (n : Int) 1 Nat.zero_lt_one := (mkRat_self (ratOfNat n)).symm

/-- `RatQ` is a field. -/
def ratQField : FieldData RatQ where
  zero := ratZero
  one := ratOne
  add := ratAdd
  neg := ratNeg
  mul := ratMul
  inv := ratInv
  add_assoc x y z := by
    rw [← mkRat_self x, ← mkRat_self y, ← mkRat_self z]
    rw [ratAdd_mkRat, ratAdd_mkRat, ratAdd_mkRat, ratAdd_mkRat, mkRat_eq_iff]
    simp only [Int.natCast_mul, Int.add_mul, Int.mul_assoc, Int.add_assoc]
    have hcomm : ∀ a b c d : Int, a * (b * (c * d)) = a * (c * (b * d)) := by
      intro a b c d; congr 1; rw [← Int.mul_assoc b c d, Int.mul_comm b c, Int.mul_assoc]
    congr 1
    congr 1
    · exact hcomm y.num (x.den : Int) (z.den : Int) _
    · exact hcomm z.num (x.den : Int) (y.den : Int) _
  zero_add x := by
    rw [ratZero_eq_mkRat, ← mkRat_self x, ratAdd_mkRat, mkRat_eq_iff]
    simp
  add_zero x := by
    rw [ratZero_eq_mkRat, ← mkRat_self x, ratAdd_mkRat, mkRat_eq_iff]
    simp
  add_neg x := by
    rw [ratZero_eq_mkRat]
    unfold ratAdd ratNeg
    rw [mkRat_eq_iff]
    simp only [Int.ofNat_one, Int.mul_one, Int.zero_mul]
    rw [← Int.add_mul]
    have h0 : x.num + -x.num = 0 := by omega
    rw [h0, Int.zero_mul]
  add_comm x y := by
    change mkRat _ _ _ = mkRat _ _ _
    rw [mkRat_eq_iff]
    rw [Int.add_comm (x.num * (y.den : Int))]
    simp [Int.natCast_mul, Int.mul_comm]
  mul_assoc x y z := by
    rw [← mkRat_self x, ← mkRat_self y, ← mkRat_self z]
    rw [ratMul_mkRat, ratMul_mkRat, ratMul_mkRat, ratMul_mkRat, mkRat_eq_iff]
    simp only [Int.natCast_mul, Int.mul_assoc]
  one_mul x := by
    rw [ratOne_eq_mkRat, ← mkRat_self x, ratMul_mkRat, mkRat_eq_iff]
    simp
  mul_one x := by
    rw [ratOne_eq_mkRat, ← mkRat_self x, ratMul_mkRat, mkRat_eq_iff]
    simp
  mul_comm x y := by
    change mkRat _ _ _ = mkRat _ _ _
    rw [mkRat_eq_iff]
    simp [Int.natCast_mul, Int.mul_comm]
  left_distrib x y z := by
    rw [← mkRat_self x, ← mkRat_self y, ← mkRat_self z]
    rw [ratAdd_mkRat, ratMul_mkRat, ratMul_mkRat, ratMul_mkRat, ratAdd_mkRat, mkRat_eq_iff]
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    congr 1
    · have h1 : ∀ a b c d e : Int, a * (b * e) * (c * d * (c * e)) = a * b * (c * e) * (c * (d * e)) := by
        intro a b c d e
        calc a * (b * e) * (c * d * (c * e))
            = (a * b) * (e * ((c * d) * (c * e))) := by rw [← Int.mul_assoc a b e, Int.mul_assoc (a * b)]
          _ = (a * b) * ((c * e) * (e * (c * d))) := by
                congr 1; rw [Int.mul_comm (c * d) (c * e), ← Int.mul_assoc e (c * e) (c * d),
                  Int.mul_comm e (c * e), Int.mul_assoc (c * e) e (c * d)]
          _ = (a * b) * ((c * e) * (c * (d * e))) := by
                congr 2; rw [Int.mul_comm e (c * d), Int.mul_assoc c d e]
          _ = a * b * (c * e) * (c * (d * e)) := (Int.mul_assoc _ _ _).symm
      exact h1 _ _ _ _ _
    · have h2 : ∀ a b c d e : Int, a * (b * d) * (c * d * (c * e)) = a * b * (c * d) * (c * (d * e)) := by
        intro a b c d e
        calc a * (b * d) * (c * d * (c * e))
            = (a * b) * (d * ((c * d) * (c * e))) := by rw [← Int.mul_assoc a b d, Int.mul_assoc (a * b)]
          _ = (a * b) * ((c * d) * (d * (c * e))) := by
                congr 1; rw [← Int.mul_assoc d (c * d) (c * e), Int.mul_comm d (c * d),
                  Int.mul_assoc (c * d) d (c * e)]
          _ = (a * b) * ((c * d) * (c * (d * e))) := by
                congr 2; rw [← Int.mul_assoc d c e, Int.mul_comm d c, Int.mul_assoc c d e]
          _ = a * b * (c * d) * (c * (d * e)) := (Int.mul_assoc _ _ _).symm
      exact h2 _ _ _ _ _
  right_distrib x y z := by
    have hcomm : ∀ u v : RatQ, ratMul u v = ratMul v u := fun u v => by
      change mkRat _ _ _ = mkRat _ _ _
      rw [mkRat_eq_iff]; simp [Int.natCast_mul, Int.mul_comm]
    rw [hcomm (ratAdd x y) z, hcomm x z, hcomm y z]
    rw [← mkRat_self z, ← mkRat_self x, ← mkRat_self y]
    rw [ratAdd_mkRat, ratMul_mkRat, ratMul_mkRat, ratMul_mkRat, ratAdd_mkRat, mkRat_eq_iff]
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    congr 1
    · have h1 : ∀ a b c d e : Int, a * (b * e) * (c * d * (c * e)) = a * b * (c * e) * (c * (d * e)) := by
        intro a b c d e
        calc a * (b * e) * (c * d * (c * e))
            = (a * b) * (e * ((c * d) * (c * e))) := by rw [← Int.mul_assoc a b e, Int.mul_assoc (a * b)]
          _ = (a * b) * ((c * e) * (e * (c * d))) := by
                congr 1; rw [Int.mul_comm (c * d) (c * e), ← Int.mul_assoc e (c * e) (c * d),
                  Int.mul_comm e (c * e), Int.mul_assoc (c * e) e (c * d)]
          _ = (a * b) * ((c * e) * (c * (d * e))) := by
                congr 2; rw [Int.mul_comm e (c * d), Int.mul_assoc c d e]
          _ = a * b * (c * e) * (c * (d * e)) := (Int.mul_assoc _ _ _).symm
      exact h1 _ _ _ _ _
    · have h2 : ∀ a b c d e : Int, a * (b * d) * (c * d * (c * e)) = a * b * (c * d) * (c * (d * e)) := by
        intro a b c d e
        calc a * (b * d) * (c * d * (c * e))
            = (a * b) * (d * ((c * d) * (c * e))) := by rw [← Int.mul_assoc a b d, Int.mul_assoc (a * b)]
          _ = (a * b) * ((c * d) * (d * (c * e))) := by
                congr 1; rw [← Int.mul_assoc d (c * d) (c * e), Int.mul_comm d (c * d),
                  Int.mul_assoc (c * d) d (c * e)]
          _ = (a * b) * ((c * d) * (c * (d * e))) := by
                congr 2; rw [← Int.mul_assoc d c e, Int.mul_comm d c, Int.mul_assoc c d e]
          _ = a * b * (c * d) * (c * (d * e)) := (Int.mul_assoc _ _ _).symm
      exact h2 _ _ _ _ _
  one_ne_zero := by intro h; have := congrArg RatQ.num h; cases this
  mul_inv_cancel x hx := by
    have hnum : x.num ≠ 0 := by
      intro h0
      apply hx
      apply ratQ_eq_of_cross
      simp [ratZero, h0]
    rw [ratOne_eq_mkRat]
    conv => lhs; arg 1; rw [← mkRat_self x]
    simp only [ratInv, hnum, ↓reduceDIte]
    rw [ratMul_mkRat, mkRat_eq_iff]
    simp only [Int.one_mul, Int.natCast_mul]
    by_cases hpos : x.num > 0
    · simp only [hpos, ↓reduceIte, Int.ofNat_one, Int.mul_one]
      have hna : ((x.num.natAbs : Nat) : Int) = x.num := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
      rw [hna, Int.mul_comm]
    · simp only [hpos, ↓reduceIte, Int.ofNat_one, Int.mul_one]
      have hna : ((x.num.natAbs : Nat) : Int) = -x.num := by omega
      rw [hna, Int.mul_neg, Int.mul_neg, Int.mul_comm]

theorem ratOfNat_eq (n : Nat) : ratQField.toCommRingData.ofNat n = ratOfNat n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change ratAdd (ratQField.toCommRingData.ofNat k) ratOne = ratOfNat (k + 1)
    rw [ih, ratOfNat_eq_mkRat, ratOne_eq_mkRat, ratOfNat_eq_mkRat, ratAdd_mkRat, mkRat_eq_iff]
    omega

theorem ratOfNat_mul (m n : Nat) : ratMul (ratOfNat m) (ratOfNat n) = ratOfNat (m * n) := by
  rw [ratOfNat_eq_mkRat, ratOfNat_eq_mkRat, ratOfNat_eq_mkRat, ratMul_mkRat, mkRat_eq_iff]
  simp [Int.natCast_mul]

/-- Primality predicate on `Nat`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Computable primality test via bounded divisor search. -/
def noDivisorIn (p : Nat) : Nat → Nat → Bool
  | _, 0 => true
  | d, k + 1 => if p % d == 0 then false else noDivisorIn p (d + 1) k

def isPrimeBool (p : Nat) : Bool :=
  if p < 2 then false else noDivisorIn p 2 (p - 2)

theorem noDivisorIn_true_iff (p d k : Nat) :
    noDivisorIn p d k = true ↔ ∀ x, d ≤ x → x < d + k → ¬ (x ∣ p) := by
  induction k generalizing d with
  | zero =>
    simp only [noDivisorIn, Nat.add_zero, true_iff]
    intro x h1 h2; omega
  | succ k ih =>
    simp only [noDivisorIn]
    by_cases hmod : p % d = 0
    · have hbeq : (p % d == 0) = true := beq_iff_eq.mpr hmod
      rw [hbeq]; simp only [↓reduceIte, Bool.false_eq_true, false_iff]
      intro h; exact h d (Nat.le_refl d) (by omega) (Nat.dvd_of_mod_eq_zero hmod)
    · have hbeq : (p % d == 0) = false := beq_false_of_ne hmod
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte, ih (d + 1)]
      constructor
      · intro h x hx1 hx2
        by_cases hxd : x = d
        · rw [hxd]; intro hdvd; exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h x (by omega) (by omega)
      · intro h x hx1 hx2
        exact h x (by omega) (by omega)

theorem isPrimeBool_iff (p : Nat) : isPrimeBool p = true ↔ IsPrime p := by
  unfold isPrimeBool IsPrime
  by_cases hlt : p < 2
  · simp only [hlt, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro ⟨hge, _⟩; omega
  · simp only [hlt, ↓reduceIte, noDivisorIn_true_iff]
    constructor
    · intro h
      refine ⟨by omega, fun d hdvd => ?_⟩
      have hpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hle : d ≤ p := Nat.le_of_dvd (by omega) hdvd
      by_cases h1 : d = 1
      · exact Or.inl h1
      · by_cases hp : d = p
        · exact Or.inr hp
        · exact False.elim (h d (by omega) (by omega) hdvd)
    · intro ⟨hge, hall⟩ x hx1 hx2 hdvd
      rcases hall x hdvd with h1 | hp <;> omega

/-- Euclid's lemma for `IsPrime` using `Nat.Coprime`. -/
theorem isPrime_coprime_of_not_dvd {p a : Nat} (hp : IsPrime p) (hnd : ¬ (p ∣ a)) :
    Nat.Coprime p a := by
  unfold Nat.Coprime
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | h2
  · exact h1
  · exact False.elim (hnd (h2 ▸ Nat.gcd_dvd_right p a))

theorem euclid_lemma {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((isPrime_coprime_of_not_dvd hp ha).dvd_of_dvd_mul_left hdvd)

/-- Smallest divisor `≥ 2` of any `n ≥ 2` is prime. -/
theorem exists_prime_dvd {n : Nat} (hn : 2 ≤ n) : ∃ p, IsPrime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hex : ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n := by
        unfold IsPrime at hp
        exact Classical.byContradiction fun hno => hp ⟨hn, fun d hd => by
          have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
          have hle : d ≤ n := Nat.le_of_dvd (by omega) hd
          by_cases h1 : d = 1
          · exact Or.inl h1
          · by_cases h2 : d = n
            · exact Or.inr h2
            · exact False.elim (hno ⟨d, by omega, by omega, hd⟩)⟩
      rcases hex with ⟨d, hd2, hdlt, hdn⟩
      rcases ih d hdlt hd2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdn⟩

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

theorem dvd_fact {k n : Nat} (hk1 : 1 ≤ k) (hkn : k ≤ n) : k ∣ fact n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k ≤ m
    · exact Nat.dvd_trans (ih hkm) (Nat.dvd_mul_left (fact m) (m + 1))
    · have heq : k = m + 1 := by omega
      rw [heq]; exact Nat.dvd_mul_right (m + 1) (fact m)

theorem exists_prime_gt (n : Nat) : ∃ p, n < p ∧ p ≤ fact n + 1 ∧ IsPrime p := by
  have hge : 2 ≤ fact n + 1 := by have := fact_pos n; omega
  rcases exists_prime_dvd hge with ⟨p, hpp, hpd⟩
  have hple : p ≤ fact n + 1 := Nat.le_of_dvd (by omega) hpd
  have hpgt : n < p := by
    exact Classical.byContradiction fun hle => by
      have hp_dvd_f : p ∣ fact n := dvd_fact (by have := hpp.1; omega) (by omega)
      have hp_dvd_1 : p ∣ 1 := (Nat.dvd_add_right hp_dvd_f).mp hpd
      have := Nat.le_of_dvd Nat.zero_lt_one hp_dvd_1
      have := hpp.1
      omega
  exact ⟨p, hpgt, hple, hpp⟩

/-- Computable bounded search for the first number satisfying `P` starting at `start` with `fuel` steps. -/
def findFirst (P : Nat → Bool) : Nat → Nat → Nat
  | start, 0 => start
  | start, fuel + 1 => if P start then start else findFirst P (start + 1) fuel

theorem findFirst_spec (P : Nat → Bool) (start fuel : Nat)
    (hex : ∃ k, start ≤ k ∧ k < start + fuel ∧ P k = true) :
    start ≤ findFirst P start fuel ∧ findFirst P start fuel < start + fuel ∧
    P (findFirst P start fuel) = true ∧
    ∀ j, start ≤ j → j < findFirst P start fuel → P j = false := by
  induction fuel generalizing start with
  | zero =>
    rcases hex with ⟨k, h1, h2, _⟩; omega
  | succ f ih =>
    simp only [findFirst]
    by_cases hP : P start = true
    · rw [hP]; simp only [↓reduceIte]
      exact ⟨Nat.le_refl _, by omega, hP, fun j h1 h2 => by omega⟩
    · have hPf : P start = false := Bool.eq_false_iff.mpr hP
      rw [hPf]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ k, start + 1 ≤ k ∧ k < (start + 1) + f ∧ P k = true := by
        rcases hex with ⟨k, h1, h2, hPk⟩
        by_cases hks : k = start
        · rw [hks] at hPk; exact False.elim (hP hPk)
        · exact ⟨k, by omega, by omega, hPk⟩
      rcases ih (start + 1) hex' with ⟨h1, h2, h3, h4⟩
      refine ⟨by omega, by omega, h3, fun j hj1 hj2 => ?_⟩
      by_cases hjs : j = start
      · rw [hjs]; exact hPf
      · exact h4 j (by omega) hj2

/-- Computable next prime strictly greater than `n`. -/
def nextPrime (n : Nat) : Nat :=
  findFirst isPrimeBool (n + 1) (fact n + 1)

theorem nextPrime_gt (n : Nat) : n < nextPrime n := by
  rcases exists_prime_gt n with ⟨p, hp1, hp2, hpp⟩
  have h := findFirst_spec isPrimeBool (n + 1) (fact n + 1)
    ⟨p, by omega, by omega, (isPrimeBool_iff p).mpr hpp⟩
  exact Nat.lt_of_succ_le h.1

theorem nextPrime_prime (n : Nat) : IsPrime (nextPrime n) := by
  rcases exists_prime_gt n with ⟨p, hp1, hp2, hpp⟩
  have h := findFirst_spec isPrimeBool (n + 1) (fact n + 1)
    ⟨p, by omega, by omega, (isPrimeBool_iff p).mpr hpp⟩
  exact (isPrimeBool_iff _).mp h.2.2.1

/-- Computable enumeration of primes `p_0 = 2, p_1 = 3, p_2 = 5, ...`. -/
def nthPrime : Nat → Nat
  | 0 => 2
  | n + 1 => nextPrime (nthPrime n)

theorem isPrime_two : IsPrime 2 := by
  refine ⟨Nat.le_refl 2, fun d hd => ?_⟩
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  omega

theorem nthPrime_prime (n : Nat) : IsPrime (nthPrime n) := by
  induction n with
  | zero => exact isPrime_two
  | succ k _ => exact nextPrime_prime (nthPrime k)

theorem nthPrime_strictMono : ∀ {m n : Nat}, m < n → nthPrime m < nthPrime n := by
  intro m n hmn
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases h : m = k
    · rw [h]; exact nextPrime_gt (nthPrime k)
    · exact Nat.lt_trans (ih (by omega)) (nextPrime_gt (nthPrime k))

theorem nthPrime_injective {m n : Nat} (h : nthPrime m = nthPrime n) : m = n := by
  by_cases hlt : m < n
  · exact False.elim (Nat.ne_of_lt (nthPrime_strictMono hlt) h)
  · by_cases hgt : n < m
    · exact False.elim (Nat.ne_of_gt (nthPrime_strictMono hgt) h)
    · omega

/-- Square-free predicate for positive integers. -/
def IsSquareFree (d : Nat) : Prop :=
  1 ≤ d ∧ ∀ p : Nat, IsPrime p → ¬ (p * p ∣ d)

/-- Base case of Kummer independence over `Q`: if `x^2 = d` in `Q` with `d` square-free, then `d = 1`. -/
theorem ratQ_square_sqfree {x : RatQ} {d : Nat} (hd : IsSquareFree d)
    (hx : ratMul x x = ratOfNat d) : d = 1 := by
  have hcross : (x.num * x.num) * 1 = (d : Int) * ((x.den * x.den : Nat) : Int) := by
    rw [ratOfNat_eq_mkRat] at hx
    exact (mkRat_eq_iff (Nat.mul_pos x.den_pos x.den_pos) Nat.zero_lt_one).mp hx
  have habs : x.num.natAbs * x.num.natAbs = d * (x.den * x.den) := by
    have h1 := congrArg Int.natAbs hcross
    simp only [Int.mul_one, Int.natAbs_mul, Int.natAbs_natCast] at h1
    exact h1
  exact Classical.byContradiction fun hne => by
    have hd2 : 2 ≤ d := by have := hd.1; omega
    rcases exists_prime_dvd hd2 with ⟨p, hpp, hpd⟩
    have hp_sq : p ∣ x.num.natAbs * x.num.natAbs := by
      rw [habs]; exact Nat.dvd_trans hpd (Nat.dvd_mul_right d (x.den * x.den))
    have hp_a : p ∣ x.num.natAbs := by
      rcases euclid_lemma hpp hp_sq with h | h <;> exact h
    rcases hp_a with ⟨k, hk⟩
    have hp2_dvd : p * p ∣ d * (x.den * x.den) := by
      rw [← habs, hk]
      exact ⟨k * k, by
        calc p * k * (p * k) = p * (k * (p * k)) := Nat.mul_assoc _ _ _
          _ = p * (p * (k * k)) := by congr 1; rw [← Nat.mul_assoc k p k, Nat.mul_comm k p, Nat.mul_assoc]
          _ = p * p * (k * k) := (Nat.mul_assoc _ _ _).symm⟩
    rcases hpd with ⟨d', hd'⟩
    have hp_not_d' : ¬ (p ∣ d') := by
      intro h
      rcases h with ⟨m, hm⟩
      apply hd.2 p hpp
      exact ⟨m, by rw [hd', hm, Nat.mul_assoc]⟩
    have hp_dvd_b2 : p ∣ x.den * x.den := by
      rw [hd'] at hp2_dvd
      rcases hp2_dvd with ⟨t, ht⟩
      have hpos : 0 < p := by have := hpp.1; omega
      have hcancel : p * t = d' * (x.den * x.den) := by
        apply Nat.eq_of_mul_eq_mul_left hpos
        calc p * (p * t) = p * p * t := (Nat.mul_assoc _ _ _).symm
          _ = p * d' * (x.den * x.den) := ht.symm
          _ = p * (d' * (x.den * x.den)) := Nat.mul_assoc _ _ _
      have hp_dvd_prod : p ∣ d' * (x.den * x.den) := ⟨t, hcancel.symm⟩
      rcases euclid_lemma hpp hp_dvd_prod with h1 | h2
      · exact False.elim (hp_not_d' h1)
      · exact h2
    have hp_b : p ∣ x.den := by
      rcases euclid_lemma hpp hp_dvd_b2 with h | h <;> exact h
    have hp_gcd : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd ⟨k, hk⟩ hp_b
    rw [x.coprime] at hp_gcd
    have := Nat.le_of_dvd Nat.zero_lt_one hp_gcd
    have := hpp.1
    omega

/-- Finite square-root tower `K_m = Q(sqrt(q 0), ..., sqrt(q (m - 1)))`. -/
def Tower (q : Nat → Nat) : Nat → Type
  | 0 => RatQ
  | m + 1 => Tower q m × Tower q m

def towerDecEq (q : Nat → Nat) : (m : Nat) → DecidableEq (Tower q m)
  | 0 => inferInstanceAs (DecidableEq RatQ)
  | m + 1 => fun ⟨a1, b1⟩ ⟨a2, b2⟩ =>
      match towerDecEq q m a1 a2, towerDecEq q m b1 b2 with
      | isTrue h1, isTrue h2 => isTrue (by rw [h1, h2])
      | isFalse h1, _ => isFalse (fun h => h1 (congrArg Prod.fst h))
      | _, isFalse h2 => isFalse (fun h => h2 (congrArg Prod.snd h))

def towerZero (q : Nat → Nat) : (m : Nat) → Tower q m
  | 0 => ratZero
  | m + 1 => (towerZero q m, towerZero q m)

def towerOne (q : Nat → Nat) : (m : Nat) → Tower q m
  | 0 => ratOne
  | m + 1 => (towerOne q m, towerZero q m)

def towerOfNat (q : Nat → Nat) : (m : Nat) → Nat → Tower q m
  | 0, n => ratOfNat n
  | m + 1, n => (towerOfNat q m n, towerZero q m)

def towerAdd (q : Nat → Nat) : (m : Nat) → Tower q m → Tower q m → Tower q m
  | 0, x, y => ratAdd x y
  | m + 1, (a, b), (c, d) => (towerAdd q m a c, towerAdd q m b d)

def towerNeg (q : Nat → Nat) : (m : Nat) → Tower q m → Tower q m
  | 0, x => ratNeg x
  | m + 1, (a, b) => (towerNeg q m a, towerNeg q m b)

def towerMul (q : Nat → Nat) : (m : Nat) → Tower q m → Tower q m → Tower q m
  | 0, x, y => ratMul x y
  | m + 1, (a, b), (c, d) =>
      (towerAdd q m (towerMul q m a c) (towerMul q m (towerOfNat q m (q m)) (towerMul q m b d)),
       towerAdd q m (towerMul q m a d) (towerMul q m b c))

def towerInv (q : Nat → Nat) : (m : Nat) → Tower q m → Tower q m
  | 0, x => ratInv x
  | m + 1, (a, b) =>
      let norm := towerAdd q m (towerMul q m a a)
                    (towerNeg q m (towerMul q m (towerOfNat q m (q m)) (towerMul q m b b)))
      let invN := towerInv q m norm
      (towerMul q m a invN, towerNeg q m (towerMul q m b invN))

/-- Helper: one inductive step of `towerRing`, given the 5 operation equalities at level `m`. -/
def towerRingStep (q : Nat → Nat) (m : Nat) (rM : CommRingData (Tower q m))
    (hz : rM.zero = towerZero q m) (ho : rM.one = towerOne q m)
    (ha : rM.add = towerAdd q m) (hn : rM.neg = towerNeg q m) (hm : rM.mul = towerMul q m) :
    CommRingData (Tower q (m + 1)) where
  zero := towerZero q (m + 1)
  one := towerOne q (m + 1)
  add := towerAdd q (m + 1)
  neg := towerNeg q (m + 1)
  mul := towerMul q (m + 1)
  add_assoc := fun (a1, b1) (a2, b2) (a3, b3) => by
    simp only [towerAdd, ← ha]; exact Prod.ext (rM.add_assoc a1 a2 a3) (rM.add_assoc b1 b2 b3)
  zero_add := fun (a, b) => by
    simp only [towerAdd, towerZero, ← ha, ← hz]; exact Prod.ext (rM.zero_add a) (rM.zero_add b)
  add_zero := fun (a, b) => by
    simp only [towerAdd, towerZero, ← ha, ← hz]; exact Prod.ext (rM.add_zero a) (rM.add_zero b)
  add_neg := fun (a, b) => by
    simp only [towerAdd, towerNeg, towerZero, ← ha, ← hn, ← hz]; exact Prod.ext (rM.add_neg a) (rM.add_neg b)
  add_comm := fun (a1, b1) (a2, b2) => by
    simp only [towerAdd, ← ha]; exact Prod.ext (rM.add_comm a1 a2) (rM.add_comm b1 b2)
  one_mul := fun (a, b) => by
    dsimp only [towerMul, towerOne, towerZero]
    rw [← ha, ← hm, ← ho, ← hz]
    exact Prod.ext (by dsimp only; rw [rM.one_mul, rM.zero_mul, rM.mul_zero, rM.add_zero])
                   (by dsimp only; rw [rM.one_mul, rM.zero_mul, rM.add_zero])
  mul_one := fun (a, b) => by
    dsimp only [towerMul, towerOne, towerZero]
    rw [← ha, ← hm, ← ho, ← hz]
    exact Prod.ext (by dsimp only; rw [rM.mul_one, rM.mul_zero, rM.mul_zero, rM.add_zero])
                   (by dsimp only; rw [rM.mul_zero, rM.mul_one, rM.zero_add])
  mul_comm := fun (a, b) (c, d) => by
    dsimp only [towerMul]
    rw [← ha, ← hm]
    exact Prod.ext (by dsimp only; rw [rM.mul_comm a c, rM.mul_comm b d])
                   (by dsimp only; rw [rM.add_comm, rM.mul_comm b c, rM.mul_comm a d])
  mul_assoc := fun (a, b) (c, d) (e, f) => by
    let s := towerOfNat q m (q m)
    have h4 : ∀ A B C D : Tower q m,
        rM.add (rM.add A B) (rM.add C D) = rM.add (rM.add A C) (rM.add B D) := by
      intro A B C D
      rw [rM.add_assoc A B (rM.add C D), ← rM.add_assoc B C D, rM.add_comm B C,
          rM.add_assoc C B D, ← rM.add_assoc A C (rM.add B D)]
    dsimp only [towerMul]
    rw [← ha, ← hm]
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [rM.right_distrib, rM.right_distrib, rM.left_distrib, rM.left_distrib, rM.left_distrib, rM.left_distrib]
      simp only [rM.mul_assoc]
      have hs1 : rM.mul a (rM.mul s (rM.mul d f)) = rM.mul s (rM.mul a (rM.mul d f)) := by
        rw [← rM.mul_assoc a s, rM.mul_comm a s, rM.mul_assoc]
      rw [hs1, h4 (rM.mul a (rM.mul c e)) (rM.mul s (rM.mul b (rM.mul d e)))
                  (rM.mul s (rM.mul a (rM.mul d f))) (rM.mul s (rM.mul b (rM.mul c f)))]
      congr 1; rw [rM.add_comm]
    · dsimp only
      rw [rM.right_distrib, rM.right_distrib, rM.left_distrib, rM.left_distrib]
      simp only [rM.mul_assoc]
      have hs2 : rM.mul b (rM.mul s (rM.mul d f)) = rM.mul s (rM.mul b (rM.mul d f)) := by
        rw [← rM.mul_assoc b s, rM.mul_comm b s, rM.mul_assoc]
      rw [hs2, h4 (rM.mul a (rM.mul c f)) (rM.mul s (rM.mul b (rM.mul d f)))
                  (rM.mul a (rM.mul d e)) (rM.mul b (rM.mul c e))]
      congr 1; rw [rM.add_comm]
  left_distrib := fun (a, b) (c, d) (e, f) => by
    have h4 : ∀ A B C D : Tower q m,
        rM.add (rM.add A B) (rM.add C D) = rM.add (rM.add A C) (rM.add B D) := by
      intro A B C D
      rw [rM.add_assoc A B (rM.add C D), ← rM.add_assoc B C D, rM.add_comm B C,
          rM.add_assoc C B D, ← rM.add_assoc A C (rM.add B D)]
    dsimp only [towerMul, towerAdd]
    rw [← ha, ← hm]
    exact Prod.ext (by dsimp only; rw [rM.left_distrib, rM.left_distrib, rM.left_distrib, h4])
                   (by dsimp only; rw [rM.left_distrib, rM.left_distrib, h4])
  right_distrib := fun (a, b) (c, d) (e, f) => by
    have h4 : ∀ A B C D : Tower q m,
        rM.add (rM.add A B) (rM.add C D) = rM.add (rM.add A C) (rM.add B D) := by
      intro A B C D
      rw [rM.add_assoc A B (rM.add C D), ← rM.add_assoc B C D, rM.add_comm B C,
          rM.add_assoc C B D, ← rM.add_assoc A C (rM.add B D)]
    dsimp only [towerMul, towerAdd]
    rw [← ha, ← hm]
    exact Prod.ext (by dsimp only; rw [rM.right_distrib, rM.right_distrib, rM.left_distrib, h4])
                   (by dsimp only; rw [rM.right_distrib, rM.right_distrib, h4])

/-- Commutative ring structure on `Tower q m` together with its 5 operation equalities. -/
def towerRingPack (q : Nat → Nat) : (m : Nat) →
    { rM : CommRingData (Tower q m) //
      rM.zero = towerZero q m ∧ rM.one = towerOne q m ∧
      rM.add = towerAdd q m ∧ rM.neg = towerNeg q m ∧ rM.mul = towerMul q m }
  | 0 => ⟨ratQField.toCommRingData, rfl, rfl, rfl, rfl, rfl⟩
  | m + 1 =>
    let ⟨rM, hz, ho, ha, hn, hm⟩ := towerRingPack q m
    ⟨towerRingStep q m rM hz ho ha hn hm, rfl, rfl, rfl, rfl, rfl⟩

def towerRing (q : Nat → Nat) (m : Nat) : CommRingData (Tower q m) := (towerRingPack q m).val
theorem towerRing_zero (q : Nat → Nat) (m : Nat) : (towerRing q m).zero = towerZero q m := (towerRingPack q m).property.1
theorem towerRing_one (q : Nat → Nat) (m : Nat) : (towerRing q m).one = towerOne q m := (towerRingPack q m).property.2.1
theorem towerRing_add (q : Nat → Nat) (m : Nat) : (towerRing q m).add = towerAdd q m := (towerRingPack q m).property.2.2.1
theorem towerRing_neg (q : Nat → Nat) (m : Nat) : (towerRing q m).neg = towerNeg q m := (towerRingPack q m).property.2.2.2.1
theorem towerRing_mul (q : Nat → Nat) (m : Nat) : (towerRing q m).mul = towerMul q m := (towerRingPack q m).property.2.2.2.2

theorem towerOfNat_zero (q : Nat → Nat) (m : Nat) : towerOfNat q m 0 = towerZero q m := by
  induction m with
  | zero => rfl
  | succ k ih => exact Prod.ext ih rfl

theorem towerOfNat_eq (q : Nat → Nat) (m n : Nat) :
    (towerRing q m).ofNat n = towerOfNat q m n := by
  induction m generalizing n with
  | zero => exact ratOfNat_eq n
  | succ k ih =>
    induction n with
    | zero =>
      simp only [CommRingData.ofNat, towerRing_zero, towerOfNat_zero]
    | succ r ihr =>
      simp only [CommRingData.ofNat, ihr]
      rw [towerRing_add q (k + 1), towerRing_one q (k + 1)]
      dsimp only [towerAdd, towerOne, towerOfNat]
      refine Prod.ext ?_ ?_
      · dsimp only; rw [← towerRing_add q k, ← towerRing_one q k, ← ih r]
        exact ih (r + 1)
      · dsimp only; rw [← towerRing_add q k, ← towerRing_zero q k, (towerRing q k).add_zero]

theorem towerOfNat_mul (q : Nat → Nat) (m a b : Nat) :
    towerMul q m (towerOfNat q m a) (towerOfNat q m b) = towerOfNat q m (a * b) := by
  induction m with
  | zero => exact ratOfNat_mul a b
  | succ k ih =>
    dsimp only [towerMul, towerOfNat]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [ih, ← towerRing_add q k, ← towerRing_mul q k, ← towerRing_zero q k,
          (towerRing q k).zero_mul, (towerRing q k).mul_zero, (towerRing q k).add_zero]
    · dsimp only; rw [← towerRing_add q k, ← towerRing_mul q k, ← towerRing_zero q k,
          (towerRing q k).mul_zero, (towerRing q k).zero_mul, (towerRing q k).add_zero]

theorem towerOfNat_ne_zero (q : Nat → Nat) (m : Nat) {n : Nat} (hn : n ≠ 0) :
    towerOfNat q m n ≠ towerZero q m := by
  induction m with
  | zero =>
    intro h
    have hnum := congrArg RatQ.num h
    change (n : Int) = 0 at hnum
    exact hn (Int.ofNat_eq_zero.mp hnum)
  | succ k ih =>
    intro h
    exact ih (congrArg Prod.fst h)

theorem towerOne_eq_ofNat_one (q : Nat → Nat) (m : Nat) :
    towerOne q m = towerOfNat q m 1 := by
  induction m with
  | zero => rfl
  | succ k ih => exact Prod.ext ih rfl

/-- Combined induction: `Tower q m` is a field AND satisfies the Kummer square-free criterion! -/
theorem tower_field_and_kummer (q : Nat → Nat)
    (hq_prime : ∀ i, IsPrime (q i)) (hq_inj : ∀ i j, q i = q j → i = j) :
    ∀ m : Nat,
      (∀ x : Tower q m, x ≠ towerZero q m → towerMul q m x (towerInv q m x) = towerOne q m) ∧
      (∀ d : Nat, IsSquareFree d →
        ((∃ x : Tower q m, towerMul q m x x = towerOfNat q m d) ↔
          ∀ p : Nat, IsPrime p → p ∣ d → ∃ i, i < m ∧ q i = p))
  | 0 => by
    constructor
    · exact fun x hx => ratQField.mul_inv_cancel x hx
    · intro d hd
      constructor
      · intro ⟨x, hx⟩ p hpp hpd
        have hd1 : d = 1 := ratQ_square_sqfree hd hx
        rw [hd1] at hpd
        have := Nat.le_of_dvd Nat.zero_lt_one hpd
        have := hpp.1
        omega
      · intro hall
        have hd1 : d = 1 := Classical.byContradiction fun hne => by
          have hd2 : 2 ≤ d := by have := hd.1; omega
          rcases exists_prime_dvd hd2 with ⟨p, hpp, hpd⟩
          rcases hall p hpp hpd with ⟨i, hi, _⟩
          omega
        rw [hd1]
        exact ⟨ratOne, ratQField.one_mul ratOne⟩
  | m + 1 => by
    rcases tower_field_and_kummer q hq_prime hq_inj m with ⟨ihInv, ihKummer⟩
    let rM := towerRing q m
    have hzM : rM.zero = towerZero q m := towerRing_zero q m
    have hoM : rM.one = towerOne q m := towerRing_one q m
    have haM : rM.add = towerAdd q m := towerRing_add q m
    have hnM : rM.neg = towerNeg q m := towerRing_neg q m
    have hmM : rM.mul = towerMul q m := towerRing_mul q m
    let fM : FieldData (Tower q m) :=
      { toCommRingData := rM
        inv := towerInv q m
        one_ne_zero := by rw [hoM, hzM, towerOne_eq_ofNat_one]; exact towerOfNat_ne_zero q m (by omega)
        mul_inv_cancel := fun x hx => by
          rw [hmM, hoM]; exact ihInv x (by rw [← hzM]; exact hx) }
    have hqm_sqf : IsSquareFree (q m) := by
      refine ⟨by have := (hq_prime m).1; omega, fun p hpp hpp2 => ?_⟩
      have hpd : p ∣ q m := Nat.dvd_trans (Nat.dvd_mul_right p p) hpp2
      rcases (hq_prime m).2 p hpd with h1 | heq
      · have := hpp.1; omega
      · rw [heq] at hpp2
        have hle : q m * q m ≤ q m := Nat.le_of_dvd (by have := (hq_prime m).1; omega) hpp2
        have hge2 : 2 ≤ q m := (hq_prime m).1
        have h2 : 2 * q m ≤ q m * q m := Nat.mul_le_mul_right (q m) hge2
        omega
    have hqm_not_sq : ¬ ∃ x : Tower q m, fM.mul x x = towerOfNat q m (q m) := by
      intro ⟨x, hx⟩
      have hx' : towerMul q m x x = towerOfNat q m (q m) := by rw [← hmM]; exact hx
      have hall := (ihKummer (q m) hqm_sqf).mp ⟨x, hx'⟩
      rcases hall (q m) (hq_prime m) (Nat.dvd_refl (q m)) with ⟨i, hilt, hiq⟩
      have heq : i = m := hq_inj i m hiq
      omega
    -- Step 1: Tower q (m + 1) has multiplicative inverses!
    have hInv : ∀ x : Tower q (m + 1), x ≠ towerZero q (m + 1) →
        towerMul q (m + 1) x (towerInv q (m + 1) x) = towerOne q (m + 1) := by
      intro ⟨a, b⟩ hab
      let s := towerOfNat q m (q m)
      let norm := fM.add (fM.mul a a) (fM.neg (fM.mul s (fM.mul b b)))
      have hnorm_ne : norm ≠ fM.zero := by
        intro h0
        have heq : fM.mul a a = fM.mul s (fM.mul b b) := fM.toCommRingData.eq_of_sub_eq_zero h0
        by_cases hb0 : b = fM.zero
        · rw [hb0, fM.toCommRingData.zero_mul, fM.toCommRingData.mul_zero] at heq
          have ha0 : a = fM.zero := by
            rcases fM.mul_eq_zero_iff.mp heq with h | h <;> exact h
          exact hab (by simp only [towerZero, ← hzM]; exact Prod.ext ha0 hb0)
        · let t := fM.mul a (fM.inv b)
          have ht2 : fM.mul t t = s := by
            have h1 : fM.mul (fM.mul t t) (fM.mul b b) = fM.mul s (fM.mul b b) := by
              have hstep : fM.mul (fM.mul t t) (fM.mul b b) = fM.mul a a := by
                simp only [t]
                calc fM.mul (fM.mul (fM.mul a (fM.inv b)) (fM.mul a (fM.inv b))) (fM.mul b b)
                    = fM.mul (fM.mul (fM.mul a (fM.inv b)) b) (fM.mul (fM.mul a (fM.inv b)) b) := by
                        have hcomm4 : ∀ u v : Tower q m, fM.mul (fM.mul u u) (fM.mul v v) = fM.mul (fM.mul u v) (fM.mul u v) := by
                          intro u v
                          calc fM.mul (fM.mul u u) (fM.mul v v)
                              = fM.mul u (fM.mul u (fM.mul v v)) := fM.mul_assoc _ _ _
                            _ = fM.mul u (fM.mul (fM.mul u v) v) := by rw [← fM.mul_assoc u v v]
                            _ = fM.mul u (fM.mul v (fM.mul u v)) := by rw [fM.mul_comm (fM.mul u v) v]
                            _ = fM.mul (fM.mul u v) (fM.mul u v) := (fM.mul_assoc _ _ _).symm
                        exact hcomm4 _ _
                  _ = fM.mul a a := by
                        rw [fM.mul_assoc a (fM.inv b) b, fM.inv_mul_cancel hb0, fM.mul_one]
              rw [hstep, heq]
            have hb2_ne : fM.mul b b ≠ fM.zero := fM.mul_ne_zero hb0 hb0
            have h2 := congrArg (fun z => fM.mul z (fM.inv (fM.mul b b))) h1
            rw [fM.mul_assoc (fM.mul t t), fM.mul_assoc s, fM.mul_inv_cancel _ hb2_ne, fM.mul_one, fM.mul_one] at h2
            exact h2
          exact hqm_not_sq ⟨t, ht2⟩
      simp only [towerMul, towerInv, towerOne]
      rw [← hzM, ← hoM, ← haM, ← hnM, ← hmM]
      apply Prod.ext
      · change fM.add (fM.mul a (fM.mul a (fM.inv norm)))
                      (fM.mul s (fM.mul b (fM.neg (fM.mul b (fM.inv norm))))) = fM.one
        rw [fM.toCommRingData.mul_neg, fM.toCommRingData.mul_neg,
            ← fM.mul_assoc a a (fM.inv norm), ← fM.mul_assoc b b (fM.inv norm),
            ← fM.mul_assoc s (fM.mul b b) (fM.inv norm),
            ← fM.toCommRingData.neg_mul, ← fM.right_distrib]
        exact fM.mul_inv_cancel norm hnorm_ne
      · change fM.add (fM.mul a (fM.neg (fM.mul b (fM.inv norm))))
                      (fM.mul b (fM.mul a (fM.inv norm))) = fM.zero
        rw [fM.toCommRingData.mul_neg, ← fM.mul_assoc a b (fM.inv norm),
            ← fM.mul_assoc b a (fM.inv norm), fM.mul_comm b a,
            fM.toCommRingData.neg_add]
    -- Step 2: Kummer criterion at level m + 1!
    have hKummer : ∀ d : Nat, IsSquareFree d →
        ((∃ x : Tower q (m + 1), towerMul q (m + 1) x x = towerOfNat q (m + 1) d) ↔
          ∀ p : Nat, IsPrime p → p ∣ d → ∃ i, i < m + 1 ∧ q i = p) := by
      intro d hd
      constructor
      · intro ⟨⟨a, b⟩, hab⟩
        have h1 : fM.add (fM.mul a a) (fM.mul (towerOfNat q m (q m)) (fM.mul b b)) = towerOfNat q m d := by
          have h := congrArg Prod.fst hab
          simp only [towerMul, towerOfNat] at h
          rw [← haM, ← hmM] at h; exact h
        have h2 : fM.add (fM.mul a b) (fM.mul b a) = fM.zero := by
          have h := congrArg Prod.snd hab
          simp only [towerMul, towerOfNat] at h
          rw [← haM, ← hmM, ← hzM] at h; exact h
        rw [fM.mul_comm b a] at h2
        have h2_eq : fM.mul (towerOfNat q m 2) (fM.mul a b) = fM.zero := by
          have htwo : towerOfNat q m 2 = fM.add fM.one fM.one := by
            rw [← towerOfNat_eq q m 2]
            change fM.add (fM.add fM.zero fM.one) fM.one = fM.add fM.one fM.one
            rw [fM.zero_add]
          rw [htwo, fM.right_distrib, fM.one_mul]
          exact h2
        have h2_ne : towerOfNat q m 2 ≠ fM.zero := by
          rw [hzM]; exact towerOfNat_ne_zero q m (by omega)
        have hab0 : fM.mul a b = fM.zero := by
          rcases fM.mul_eq_zero_iff.mp h2_eq with h | h
          · exact False.elim (h2_ne h)
          · exact h
        rcases fM.mul_eq_zero_iff.mp hab0 with ha0 | hb0
        · -- Case a = 0: q m * b^2 = d
          rw [ha0, fM.toCommRingData.zero_mul, fM.zero_add] at h1
          by_cases hdiv : q m ∣ d
          · rcases hdiv with ⟨d', hd'⟩
            have hd'_sqf : IsSquareFree d' := by
              refine ⟨?_, fun p hpp hpp2 => hd.2 p hpp (Nat.dvd_trans hpp2 ⟨q m, by rw [hd', Nat.mul_comm]⟩)⟩
              have hdpos : 1 ≤ d := hd.1
              by_cases h0 : d' = 0
              · rw [h0, Nat.mul_zero] at hd'; omega
              · omega
            have hb2 : towerMul q m b b = towerOfNat q m d' := by
              have h1' : fM.mul (towerOfNat q m (q m)) (fM.mul b b) =
                         fM.mul (towerOfNat q m (q m)) (towerOfNat q m d') := by
                rw [h1, hd', ← towerOfNat_mul q m (q m) d', ← hmM]
              have hqm_ne : towerOfNat q m (q m) ≠ fM.zero := by
                rw [hzM]; exact towerOfNat_ne_zero q m (by have := (hq_prime m).1; omega)
              have hcancel := congrArg (fM.mul (fM.inv (towerOfNat q m (q m)))) h1'
              rw [← fM.mul_assoc (fM.inv (towerOfNat q m (q m))) (towerOfNat q m (q m)) (fM.mul b b),
                  ← fM.mul_assoc (fM.inv (towerOfNat q m (q m))) (towerOfNat q m (q m)) (towerOfNat q m d'),
                  fM.inv_mul_cancel hqm_ne, fM.one_mul, fM.one_mul] at hcancel
              rw [hmM] at hcancel
              exact hcancel
            have hall' := (ihKummer d' hd'_sqf).mp ⟨b, hb2⟩
            intro p hpp hpd
            rw [hd'] at hpd
            rcases euclid_lemma hpp hpd with h1 | h2
            · rcases (hq_prime m).2 p h1 with h | h
              · have := hpp.1; omega
              · exact ⟨m, Nat.lt_succ_self m, h.symm⟩
            · rcases hall' p hpp h2 with ⟨i, hi, hiq⟩
              exact ⟨i, Nat.lt_succ_of_lt hi, hiq⟩
          · -- q m ∤ d -> q m * d is square-free and (q m * b)^2 = q m * d -> contradiction!
            have hqd_sqf : IsSquareFree (q m * d) := by
              refine ⟨by have := (hq_prime m).1; have := hd.1; exact Nat.mul_pos (by omega) (by omega), fun p hpp hpp2 => ?_⟩
              have hpd_or : p ∣ q m ∨ p ∣ d := euclid_lemma hpp (Nat.dvd_trans (Nat.dvd_mul_right p p) hpp2)
              cases hpd_or with
              | inl hpq =>
                rcases (hq_prime m).2 p hpq with h1 | heq
                · have := hpp.1; omega
                · rw [heq] at hpp2
                  rcases hpp2 with ⟨k, hk⟩
                  have hpos : 0 < q m := by have := (hq_prime m).1; omega
                  have hdvd : q m ∣ d := ⟨k, by
                    apply Nat.eq_of_mul_eq_mul_left hpos
                    rw [hk, Nat.mul_assoc]⟩
                  exact hdiv hdvd
              | inr hpd =>
                have hcop : Nat.Coprime p (q m) := by
                  apply isPrime_coprime_of_not_dvd hpp
                  intro hpq
                  rcases (hq_prime m).2 p hpq with h1 | heq
                  · have := hpp.1; omega
                  · rw [heq] at hpd; exact hdiv hpd
                have hcop2 : Nat.Coprime (p * p) (q m) := hcop.mul_left hcop
                have hp2d : p * p ∣ d := hcop2.dvd_of_dvd_mul_left (by rw [Nat.mul_comm]; exact hpp2)
                exact hd.2 p hpp hp2d
            have hqb2 : towerMul q m (fM.mul (towerOfNat q m (q m)) b) (fM.mul (towerOfNat q m (q m)) b) =
                towerOfNat q m (q m * d) := by
              rw [← hmM, ← towerOfNat_mul q m (q m) d, ← hmM, ← h1]
              calc fM.mul (fM.mul (towerOfNat q m (q m)) b) (fM.mul (towerOfNat q m (q m)) b)
                  = fM.mul (towerOfNat q m (q m)) (fM.mul b (fM.mul (towerOfNat q m (q m)) b)) := fM.mul_assoc _ _ _
                _ = fM.mul (towerOfNat q m (q m)) (fM.mul (towerOfNat q m (q m)) (fM.mul b b)) := by
                      congr 1; rw [← fM.mul_assoc b, fM.mul_comm b, fM.mul_assoc]
            have hall := (ihKummer (q m * d) hqd_sqf).mp ⟨fM.mul (towerOfNat q m (q m)) b, hqb2⟩
            rcases hall (q m) (hq_prime m) (Nat.dvd_mul_right (q m) d) with ⟨i, hi, hiq⟩
            have := hq_inj i m hiq
            omega
        · -- Case b = 0: a^2 = d in Tower q m
          rw [hb0, fM.toCommRingData.zero_mul, fM.toCommRingData.mul_zero, fM.add_zero] at h1
          have ha2 : towerMul q m a a = towerOfNat q m d := by rw [← hmM]; exact h1
          have hall := (ihKummer d hd).mp ⟨a, ha2⟩
          intro p hpp hpd
          rcases hall p hpp hpd with ⟨i, hi, hiq⟩
          exact ⟨i, Nat.lt_succ_of_lt hi, hiq⟩
      · -- Reverse direction: if every prime factor of d lies in {q 0, ..., q m}, then d is a square in Tower q (m+1)
        intro hall
        by_cases hdiv : q m ∣ d
        · rcases hdiv with ⟨d', hd'⟩
          have hd'_sqf : IsSquareFree d' := by
            refine ⟨?_, fun p hpp hpp2 => hd.2 p hpp (Nat.dvd_trans hpp2 ⟨q m, by rw [hd', Nat.mul_comm]⟩)⟩
            have hdpos : 1 ≤ d := hd.1
            by_cases h0 : d' = 0
            · rw [h0, Nat.mul_zero] at hd'; omega
            · omega
          have hall' : ∀ p, IsPrime p → p ∣ d' → ∃ i, i < m ∧ q i = p := by
            intro p hpp hpd'
            have hpd : p ∣ d := Nat.dvd_trans hpd' ⟨q m, by rw [hd', Nat.mul_comm]⟩
            rcases hall p hpp hpd with ⟨i, hi, hiq⟩
            by_cases him : i = m
            · rw [him] at hiq
              rw [← hiq] at hpd'
              rcases hpd' with ⟨k, hk⟩
              exact False.elim (hd.2 (q m) (hq_prime m) ⟨k, by rw [hd', hk, Nat.mul_assoc]⟩)
            · exact ⟨i, by omega, hiq⟩
          rcases (ihKummer d' hd'_sqf).mpr hall' with ⟨b, hb⟩
          refine ⟨(fM.zero, b), ?_⟩
          simp only [towerMul, towerOfNat]
          rw [← hzM, ← haM, ← hmM]
          apply Prod.ext
          · change fM.add (fM.mul fM.zero fM.zero) (fM.mul (towerOfNat q m (q m)) (fM.mul b b)) = towerOfNat q m d
            rw [fM.toCommRingData.zero_mul, fM.zero_add, hmM, hb, towerOfNat_mul, ← hd']
          · change fM.add (fM.mul fM.zero b) (fM.mul b fM.zero) = fM.zero
            rw [fM.toCommRingData.zero_mul, fM.toCommRingData.mul_zero, fM.add_zero]
        · have hall' : ∀ p, IsPrime p → p ∣ d → ∃ i, i < m ∧ q i = p := by
            intro p hpp hpd
            rcases hall p hpp hpd with ⟨i, hi, hiq⟩
            by_cases him : i = m
            · rw [him] at hiq; rw [← hiq] at hpd; exact False.elim (hdiv hpd)
            · exact ⟨i, by omega, hiq⟩
          rcases (ihKummer d hd).mpr hall' with ⟨a, ha⟩
          refine ⟨(a, fM.zero), ?_⟩
          simp only [towerMul, towerOfNat]
          rw [← hzM, ← haM, ← hmM]
          apply Prod.ext
          · change fM.add (fM.mul a a) (fM.mul (towerOfNat q m (q m)) (fM.mul fM.zero fM.zero)) = towerOfNat q m d
            rw [fM.toCommRingData.zero_mul, fM.toCommRingData.mul_zero, fM.add_zero, hmM, ha]
          · change fM.add (fM.mul a fM.zero) (fM.mul fM.zero a) = fM.zero
            rw [fM.toCommRingData.mul_zero, fM.toCommRingData.zero_mul, fM.add_zero]
    exact ⟨hInv, hKummer⟩

/-- Direct limit field `KField q = ⋃_m Tower q m` represented by canonical minimal-level elements. -/
def isMinimal (q : Nat → Nat) : (m : Nat) → Tower q m → Bool
  | 0, _ => true
  | m + 1, (_, b) => !(towerDecEq q m b (towerZero q m) |> fun d => match d with | isTrue _ => true | isFalse _ => false)

structure KField (q : Nat → Nat) where
  level : Nat
  val : Tower q level
  minimal : isMinimal q level val = true

/-- Lift an element of `Tower q m` up by `k` levels to `Tower q (m + k)`. -/
def towerLift (q : Nat → Nat) : (m k : Nat) → Tower q m → Tower q (m + k)
  | _, 0, x => x
  | m, k + 1, x => (towerLift q m k x, towerZero q (m + k))

/-- Cast `Tower q m` to `Tower q n` along `h : m = n`. -/
def towerCast (q : Nat → Nat) {m n : Nat} (h : m = n) (x : Tower q m) : Tower q n :=
  h ▸ x

/-- Embed `Tower q m` into `Tower q n` when `m ≤ n`. -/
def towerEmbed (q : Nat → Nat) {m n : Nat} (h : m ≤ n) (x : Tower q m) : Tower q n :=
  towerCast q (Nat.add_sub_of_le h) (towerLift q m (n - m) x)

/-- Normalize any `(m, x)` down to its unique minimal level in `KField q`. -/
def kNormalize (q : Nat → Nat) : (m : Nat) → Tower q m → KField q
  | 0, x => ⟨0, x, rfl⟩
  | m + 1, (a, b) =>
      match towerDecEq q m b (towerZero q m) with
      | isTrue _ => kNormalize q m a
      | isFalse hb => ⟨m + 1, (a, b), by
          simp only [isMinimal]
          cases h : towerDecEq q m b (towerZero q m) with
          | isTrue ht => exact False.elim (hb ht)
          | isFalse _ => rfl⟩

/-- Computable field operations on `KField q`. -/
def kZero (q : Nat → Nat) : KField q := ⟨0, ratZero, rfl⟩
def kOne (q : Nat → Nat) : KField q := ⟨0, ratOne, rfl⟩
def kOfNat (q : Nat → Nat) (n : Nat) : KField q := ⟨0, ratOfNat n, rfl⟩

def kAdd (q : Nat → Nat) (x y : KField q) : KField q :=
  let m := max x.level y.level
  kNormalize q m (towerAdd q m (towerEmbed q (Nat.le_max_left _ _) x.val)
                               (towerEmbed q (Nat.le_max_right _ _) y.val))

def kNeg (q : Nat → Nat) (x : KField q) : KField q :=
  kNormalize q x.level (towerNeg q x.level x.val)

def kMul (q : Nat → Nat) (x y : KField q) : KField q :=
  let m := max x.level y.level
  kNormalize q m (towerMul q m (towerEmbed q (Nat.le_max_left _ _) x.val)
                               (towerEmbed q (Nat.le_max_right _ _) y.val))

def kInv (q : Nat → Nat) (x : KField q) : KField q :=
  kNormalize q x.level (towerInv q x.level x.val)

/-! ### Section 4B: `KField q` is a Field and Satisfies Kummer Independence -/

theorem towerCast_rfl (q : Nat → Nat) {m : Nat} (x : Tower q m) :
    towerCast q rfl x = x := rfl

theorem towerCast_trans (q : Nat → Nat) {m n p : Nat} (h1 : m = n) (h2 : n = p) (x : Tower q m) :
    towerCast q h2 (towerCast q h1 x) = towerCast q (h1.trans h2) x := by
  subst h1; subst h2; rfl

theorem towerCast_inj (q : Nat → Nat) {m n : Nat} (h : m = n) {x y : Tower q m}
    (heq : towerCast q h x = towerCast q h y) : x = y := by
  subst h; exact heq

theorem towerCast_zero (q : Nat → Nat) {m n : Nat} (h : m = n) :
    towerCast q h (towerZero q m) = towerZero q n := by subst h; rfl

theorem towerCast_one (q : Nat → Nat) {m n : Nat} (h : m = n) :
    towerCast q h (towerOne q m) = towerOne q n := by subst h; rfl

theorem towerCast_ofNat (q : Nat → Nat) {m n : Nat} (h : m = n) (c : Nat) :
    towerCast q h (towerOfNat q m c) = towerOfNat q n c := by subst h; rfl

theorem towerCast_add (q : Nat → Nat) {m n : Nat} (h : m = n) (x y : Tower q m) :
    towerCast q h (towerAdd q m x y) = towerAdd q n (towerCast q h x) (towerCast q h y) := by
  subst h; rfl

theorem towerCast_neg (q : Nat → Nat) {m n : Nat} (h : m = n) (x : Tower q m) :
    towerCast q h (towerNeg q m x) = towerNeg q n (towerCast q h x) := by
  subst h; rfl

theorem towerCast_mul (q : Nat → Nat) {m n : Nat} (h : m = n) (x y : Tower q m) :
    towerCast q h (towerMul q m x y) = towerMul q n (towerCast q h x) (towerCast q h y) := by
  subst h; rfl

theorem towerLift_zero (q : Nat → Nat) (m k : Nat) :
    towerLift q m k (towerZero q m) = towerZero q (m + k) := by
  induction k with
  | zero => rfl
  | succ r ih => exact Prod.ext ih rfl

theorem towerLift_one (q : Nat → Nat) (m k : Nat) :
    towerLift q m k (towerOne q m) = towerOne q (m + k) := by
  induction k with
  | zero => rfl
  | succ r ih => exact Prod.ext ih rfl

theorem towerLift_ofNat (q : Nat → Nat) (m k c : Nat) :
    towerLift q m k (towerOfNat q m c) = towerOfNat q (m + k) c := by
  induction k with
  | zero => rfl
  | succ r ih => exact Prod.ext ih rfl

theorem towerLift_add (q : Nat → Nat) (m k : Nat) (x y : Tower q m) :
    towerLift q m k (towerAdd q m x y) = towerAdd q (m + k) (towerLift q m k x) (towerLift q m k y) := by
  induction k with
  | zero => rfl
  | succ r ih =>
    change (towerLift q m r (towerAdd q m x y), towerZero q (m + r)) =
           (towerAdd q (m + r) (towerLift q m r x) (towerLift q m r y),
            towerAdd q (m + r) (towerZero q (m + r)) (towerZero q (m + r)))
    refine Prod.ext ih ?_
    rw [← towerRing_add q (m + r), ← towerRing_zero q (m + r), (towerRing q (m + r)).add_zero]

theorem towerLift_neg (q : Nat → Nat) (m k : Nat) (x : Tower q m) :
    towerLift q m k (towerNeg q m x) = towerNeg q (m + k) (towerLift q m k x) := by
  induction k with
  | zero => rfl
  | succ r ih =>
    change (towerLift q m r (towerNeg q m x), towerZero q (m + r)) =
           (towerNeg q (m + r) (towerLift q m r x), towerNeg q (m + r) (towerZero q (m + r)))
    refine Prod.ext ih ?_
    rw [← towerRing_neg q (m + r), ← towerRing_zero q (m + r), (towerRing q (m + r)).neg_zero]

theorem towerLift_mul (q : Nat → Nat) (m k : Nat) (x y : Tower q m) :
    towerLift q m k (towerMul q m x y) = towerMul q (m + k) (towerLift q m k x) (towerLift q m k y) := by
  induction k with
  | zero => rfl
  | succ r ih =>
    change (towerLift q m r (towerMul q m x y), towerZero q (m + r)) =
           (towerAdd q (m + r) (towerMul q (m + r) (towerLift q m r x) (towerLift q m r y))
              (towerMul q (m + r) (towerOfNat q (m + r) (q (m + r)))
                (towerMul q (m + r) (towerZero q (m + r)) (towerZero q (m + r)))),
            towerAdd q (m + r) (towerMul q (m + r) (towerLift q m r x) (towerZero q (m + r)))
              (towerMul q (m + r) (towerZero q (m + r)) (towerLift q m r y)))
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [ih, ← towerRing_add q (m + r), ← towerRing_mul q (m + r), ← towerRing_zero q (m + r),
          (towerRing q (m + r)).zero_mul, (towerRing q (m + r)).mul_zero, (towerRing q (m + r)).add_zero]
    · dsimp only
      rw [← towerRing_add q (m + r), ← towerRing_mul q (m + r), ← towerRing_zero q (m + r),
          (towerRing q (m + r)).mul_zero, (towerRing q (m + r)).zero_mul, (towerRing q (m + r)).add_zero]

theorem towerLift_inj (q : Nat → Nat) (m k : Nat) {x y : Tower q m}
    (h : towerLift q m k x = towerLift q m k y) : x = y := by
  induction k with
  | zero => exact h
  | succ r ih => exact ih (congrArg Prod.fst h)

theorem towerLift_trans (q : Nat → Nat) (m k1 k2 : Nat) (x : Tower q m) :
    towerCast q (Nat.add_assoc m k1 k2) (towerLift q (m + k1) k2 (towerLift q m k1 x)) =
    towerLift q m (k1 + k2) x := by
  induction k2 with
  | zero => rfl
  | succ r ih =>
    have hstep : ∀ {a b : Nat} (h : a = b) (u : Tower q a) (v : Tower q a),
        towerCast q (congrArg Nat.succ h) (u, v) = (towerCast q h u, towerCast q h v) := by
      intro a b h u v; subst h; rfl
    change towerCast q (congrArg Nat.succ (Nat.add_assoc m k1 r))
             (towerLift q (m + k1) r (towerLift q m k1 x), towerZero q (m + k1 + r)) =
           (towerLift q m (k1 + r) x, towerZero q (m + (k1 + r)))
    rw [hstep (Nat.add_assoc m k1 r) _ _, ih, towerCast_zero]

theorem towerEmbed_refl (q : Nat → Nat) (m : Nat) (x : Tower q m) :
    towerEmbed q (Nat.le_refl m) x = x := by
  unfold towerEmbed
  have h0 : m - m = 0 := Nat.sub_self m
  generalize Nat.add_sub_of_le (Nat.le_refl m) = h
  revert h
  rw [h0]
  intro h; rfl

theorem towerEmbed_zero (q : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    towerEmbed q h (towerZero q m) = towerZero q n := by
  unfold towerEmbed; rw [towerLift_zero, towerCast_zero]

theorem towerEmbed_one (q : Nat → Nat) {m n : Nat} (h : m ≤ n) :
    towerEmbed q h (towerOne q m) = towerOne q n := by
  unfold towerEmbed; rw [towerLift_one, towerCast_one]

theorem towerEmbed_ofNat (q : Nat → Nat) {m n : Nat} (h : m ≤ n) (c : Nat) :
    towerEmbed q h (towerOfNat q m c) = towerOfNat q n c := by
  unfold towerEmbed; rw [towerLift_ofNat, towerCast_ofNat]

theorem towerEmbed_add (q : Nat → Nat) {m n : Nat} (h : m ≤ n) (x y : Tower q m) :
    towerEmbed q h (towerAdd q m x y) = towerAdd q n (towerEmbed q h x) (towerEmbed q h y) := by
  unfold towerEmbed; rw [towerLift_add, towerCast_add]

theorem towerEmbed_neg (q : Nat → Nat) {m n : Nat} (h : m ≤ n) (x : Tower q m) :
    towerEmbed q h (towerNeg q m x) = towerNeg q n (towerEmbed q h x) := by
  unfold towerEmbed; rw [towerLift_neg, towerCast_neg]

theorem towerEmbed_mul (q : Nat → Nat) {m n : Nat} (h : m ≤ n) (x y : Tower q m) :
    towerEmbed q h (towerMul q m x y) = towerMul q n (towerEmbed q h x) (towerEmbed q h y) := by
  unfold towerEmbed; rw [towerLift_mul, towerCast_mul]

theorem towerEmbed_inj (q : Nat → Nat) {m n : Nat} (h : m ≤ n) {x y : Tower q m}
    (heq : towerEmbed q h x = towerEmbed q h y) : x = y :=
  towerLift_inj q m (n - m) (towerCast_inj q _ heq)

theorem towerEmbed_step (q : Nat → Nat) (m : Nat) (x : Tower q m) :
    towerEmbed q (Nat.le_succ m) x = (x, towerZero q m) := by
  unfold towerEmbed
  have h1 : m + 1 - m = 1 := by omega
  generalize Nat.add_sub_of_le (Nat.le_succ m) = h
  revert h
  rw [h1]
  intro h; rfl

theorem towerEmbed_trans (q : Nat → Nat) {m n p : Nat} (h1 : m ≤ n) (h2 : n ≤ p) (h3 : m ≤ p) (x : Tower q m) :
    towerEmbed q h2 (towerEmbed q h1 x) = towerEmbed q h3 x := by
  unfold towerEmbed
  have hcast : ∀ {a b : Nat} (hab : a = b) (k : Nat) (u : Tower q a),
      towerLift q b k (towerCast q hab u) = towerCast q (congrArg (· + k) hab) (towerLift q a k u) := by
    intro a b hab k u; subst hab; rfl
  rw [hcast (Nat.add_sub_of_le h1) (p - n) _, towerCast_trans]
  have hsum : (n - m) + (p - n) = p - m := by omega
  have h3' := towerLift_trans q m (n - m) (p - n) x
  have h4 : towerLift q (m + (n - m)) (p - n) (towerLift q m (n - m) x) =
      towerCast q (Nat.add_assoc m (n - m) (p - n)).symm (towerLift q m ((n - m) + (p - n)) x) := by
    rw [← h3', towerCast_trans, towerCast_rfl]
  rw [h4, towerCast_trans]
  generalize ((Nat.add_assoc m (n - m) (p - n)).symm.trans ((congrArg (· + (p - n)) (Nat.add_sub_of_le h1)).trans (Nat.add_sub_of_le h2))) = heq1
  generalize Nat.add_sub_of_le h3 = heq2
  revert heq1 heq2
  rw [hsum]
  intro heq1 heq2
  rfl

/-- `kNormalize q m x` has level `≤ m` and embeds back to `x`! -/
theorem kNormalize_level_le (q : Nat → Nat) (m : Nat) (x : Tower q m) :
    (kNormalize q m x).level ≤ m := by
  induction m with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    rcases x with ⟨a, b⟩
    dsimp only [kNormalize]
    cases towerDecEq q k b (towerZero q k) with
    | isTrue _ => exact Nat.le_succ_of_le (ih a)
    | isFalse _ => exact Nat.le_refl (k + 1)

theorem kNormalize_spec (q : Nat → Nat) (m : Nat) (x : Tower q m) :
    ∃ h : (kNormalize q m x).level ≤ m, towerEmbed q h (kNormalize q m x).val = x := by
  induction m with
  | zero => exact ⟨Nat.le_refl 0, towerEmbed_refl q 0 x⟩
  | succ k ih =>
    rcases x with ⟨a, b⟩
    dsimp only [kNormalize]
    cases hd : towerDecEq q k b (towerZero q k) with
    | isTrue hb =>
      rcases ih a with ⟨hle, hemb⟩
      refine ⟨Nat.le_succ_of_le hle, ?_⟩
      rw [← towerEmbed_trans q hle (Nat.le_succ k) (Nat.le_succ_of_le hle), hemb, towerEmbed_step, hb]
    | isFalse _ =>
      exact ⟨Nat.le_refl (k + 1), towerEmbed_refl q (k + 1) (a, b)⟩

theorem kNormalize_embed (q : Nat → Nat) (m : Nat) (x : Tower q m) :
    towerEmbed q (kNormalize_level_le q m x) (kNormalize q m x).val = x := by
  rcases kNormalize_spec q m x with ⟨_, hemb⟩
  exact hemb

/-- Helper: a minimal element at level `k + 1` cannot be in the image of `towerEmbed` from level `≤ k`. -/
theorem minimal_not_embedded (q : Nat → Nat) {m k : Nat} (hm : m ≤ k) (u : Tower q m)
    (v : Tower q (k + 1)) (hmin : isMinimal q (k + 1) v = true) :
    towerEmbed q (Nat.le_succ_of_le hm) u ≠ v := by
  intro heq
  rcases v with ⟨va, vb⟩
  have hstep : towerEmbed q (Nat.le_succ_of_le hm) u = (towerEmbed q hm u, towerZero q k) := by
    rw [← towerEmbed_trans q hm (Nat.le_succ k) (Nat.le_succ_of_le hm), towerEmbed_step]
  have hvb : vb = towerZero q k := (congrArg Prod.snd heq).symm.trans (congrArg Prod.snd hstep)
  dsimp only [isMinimal] at hmin
  cases hd : towerDecEq q k vb (towerZero q k) with
  | isTrue _ => rw [hd] at hmin; cases hmin
  | isFalse hne => exact hne hvb

/-- Uniqueness of minimal representation: if `x, y : KField q` agree after embedding into any level `N`, then `x = y`. -/
theorem kField_ext_embed (q : Nat → Nat) {x y : KField q} {N : Nat}
    (hx : x.level ≤ N) (hy : y.level ≤ N)
    (heq : towerEmbed q hx x.val = towerEmbed q hy y.val) : x = y := by
  rcases x with ⟨xl, xv, xmin⟩
  rcases y with ⟨yl, yv, ymin⟩
  dsimp only at hx hy heq
  have hsame : xl = yl := by
    by_cases hlt : xl < yl
    · cases yl with
      | zero => omega
      | succ k =>
        have hle : xl ≤ k := by omega
        have hxy : towerEmbed q (Nat.le_succ_of_le hle) xv = yv :=
          towerEmbed_inj q hy (by rw [towerEmbed_trans q _ hy hx, heq])
        exact False.elim (minimal_not_embedded q hle xv yv ymin hxy)
    · by_cases hgt : yl < xl
      · cases xl with
        | zero => omega
        | succ k =>
          have hle : yl ≤ k := by omega
          have hyx : towerEmbed q (Nat.le_succ_of_le hle) yv = xv :=
            towerEmbed_inj q hx (by rw [towerEmbed_trans q _ hx hy, heq.symm])
          exact False.elim (minimal_not_embedded q hle yv xv xmin hyx)
      · omega
  subst hsame
  have hval : xv = yv := towerEmbed_inj q hx heq
  subst hval
  rfl

/-- Clean embedding lemmas for `kAdd`, `kNeg`, `kMul`, `kInv`. -/
theorem kAdd_level_le (q : Nat → Nat) (x y : KField q) : (kAdd q x y).level ≤ max x.level y.level :=
  kNormalize_level_le q _ _

theorem kMul_level_le (q : Nat → Nat) (x y : KField q) : (kMul q x y).level ≤ max x.level y.level :=
  kNormalize_level_le q _ _

theorem kNeg_level_le (q : Nat → Nat) (x : KField q) : (kNeg q x).level ≤ x.level :=
  kNormalize_level_le q _ _

theorem kInv_level_le (q : Nat → Nat) (x : KField q) : (kInv q x).level ≤ x.level :=
  kNormalize_level_le q _ _

theorem kAdd_embed (q : Nat → Nat) (x y : KField q) {N : Nat}
    (hx : x.level ≤ N) (hy : y.level ≤ N) (hxy : (kAdd q x y).level ≤ N) :
    towerEmbed q hxy (kAdd q x y).val = towerAdd q N (towerEmbed q hx x.val) (towerEmbed q hy y.val) := by
  let m := max x.level y.level
  have hmN : m ≤ N := Nat.max_le.mpr ⟨hx, hy⟩
  have hle := kAdd_level_le q x y
  rw [← towerEmbed_trans q hle hmN hxy]
  unfold kAdd
  rw [kNormalize_embed, towerEmbed_add, towerEmbed_trans q _ hmN hx, towerEmbed_trans q _ hmN hy]

theorem kMul_embed (q : Nat → Nat) (x y : KField q) {N : Nat}
    (hx : x.level ≤ N) (hy : y.level ≤ N) (hxy : (kMul q x y).level ≤ N) :
    towerEmbed q hxy (kMul q x y).val = towerMul q N (towerEmbed q hx x.val) (towerEmbed q hy y.val) := by
  let m := max x.level y.level
  have hmN : m ≤ N := Nat.max_le.mpr ⟨hx, hy⟩
  have hle := kMul_level_le q x y
  rw [← towerEmbed_trans q hle hmN hxy]
  unfold kMul
  rw [kNormalize_embed, towerEmbed_mul, towerEmbed_trans q _ hmN hx, towerEmbed_trans q _ hmN hy]

theorem kNeg_embed (q : Nat → Nat) (x : KField q) {N : Nat}
    (hx : x.level ≤ N) (hnx : (kNeg q x).level ≤ N) :
    towerEmbed q hnx (kNeg q x).val = towerNeg q N (towerEmbed q hx x.val) := by
  have hle := kNeg_level_le q x
  rw [← towerEmbed_trans q hle hx hnx]
  unfold kNeg
  rw [kNormalize_embed, towerEmbed_neg]

theorem kInv_embed (q : Nat → Nat) (x : KField q) (hix : (kInv q x).level ≤ x.level) :
    towerEmbed q hix (kInv q x).val = towerInv q x.level x.val := by
  unfold kInv
  exact kNormalize_embed q x.level (towerInv q x.level x.val)

theorem kZero_level_le (q : Nat → Nat) (N : Nat) : (kZero q).level ≤ N := Nat.zero_le N
theorem kOne_level_le (q : Nat → Nat) (N : Nat) : (kOne q).level ≤ N := Nat.zero_le N
theorem kOfNat_level_le (q : Nat → Nat) (p N : Nat) : (kOfNat q p).level ≤ N := Nat.zero_le N

theorem kZero_embed (q : Nat → Nat) (N : Nat) (h : (kZero q).level ≤ N) :
    towerEmbed q h (kZero q).val = towerZero q N :=
  towerEmbed_zero q h

theorem kOne_embed (q : Nat → Nat) (N : Nat) (h : (kOne q).level ≤ N) :
    towerEmbed q h (kOne q).val = towerOne q N :=
  towerEmbed_one q h

theorem kOfNat_embed (q : Nat → Nat) (p N : Nat) (h : (kOfNat q p).level ≤ N) :
    towerEmbed q h (kOfNat q p).val = towerOfNat q N p :=
  towerEmbed_ofNat q h p

/-- Decidable equality on `KField q` (completely computable). -/
def kDecEq (q : Nat → Nat) : DecidableEq (KField q) := fun x y =>
  if h : x.level = y.level then
    match towerDecEq q y.level (towerCast q h x.val) y.val with
    | isTrue hv => isTrue (by
        rcases x with ⟨xl, xv, xm⟩; rcases y with ⟨yl, yv, ym⟩
        dsimp only at h hv; subst h; dsimp only [towerCast] at hv; subst hv; rfl)
    | isFalse hv => isFalse (fun heq => by
        cases heq; exact hv rfl)
  else isFalse (fun heq => h (congrArg KField.level heq))

/-- `KField q` is a `FieldData` whenever `q` is an injective sequence of primes! -/
def kFieldData (q : Nat → Nat)
    (hq_prime : ∀ i, IsPrime (q i)) (hq_inj : ∀ i j, q i = q j → i = j) :
    FieldData (KField q) where
  zero := kZero q
  one := kOne q
  add := kAdd q
  neg := kNeg q
  mul := kMul q
  inv := kInv q
  add_assoc x y z := by
    let N := max (max x.level y.level) z.level
    have hx : x.level ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hy : y.level ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have hz : z.level ≤ N := Nat.le_max_right _ _
    have hxy : (kAdd q x y).level ≤ N := Nat.le_trans (kAdd_level_le q x y) (Nat.max_le.mpr ⟨hx, hy⟩)
    have hyz : (kAdd q y z).level ≤ N := Nat.le_trans (kAdd_level_le q y z) (Nat.max_le.mpr ⟨hy, hz⟩)
    have hL : (kAdd q (kAdd q x y) z).level ≤ N := Nat.le_trans (kAdd_level_le q _ _) (Nat.max_le.mpr ⟨hxy, hz⟩)
    have hR : (kAdd q x (kAdd q y z)).level ≤ N := Nat.le_trans (kAdd_level_le q _ _) (Nat.max_le.mpr ⟨hx, hyz⟩)
    apply kField_ext_embed q hL hR
    rw [kAdd_embed q _ _ hxy hz hL, kAdd_embed q _ _ hx hy hxy,
        kAdd_embed q _ _ hx hyz hR, kAdd_embed q _ _ hy hz hyz, ← towerRing_add q N]
    exact (towerRing q N).add_assoc _ _ _
  zero_add x := by
    have hL : (kAdd q (kZero q) x).level ≤ x.level :=
      Nat.le_trans (kAdd_level_le q _ _) (Nat.max_le.mpr ⟨kZero_level_le q _, Nat.le_refl _⟩)
    apply kField_ext_embed q hL (Nat.le_refl x.level)
    rw [kAdd_embed q _ _ (kZero_level_le q _) (Nat.le_refl _) hL, kZero_embed,
        ← towerRing_add q x.level, ← towerRing_zero q x.level, (towerRing q x.level).zero_add]
  add_zero x := by
    have hL : (kAdd q x (kZero q)).level ≤ x.level :=
      Nat.le_trans (kAdd_level_le q _ _) (Nat.max_le.mpr ⟨Nat.le_refl _, kZero_level_le q _⟩)
    apply kField_ext_embed q hL (Nat.le_refl x.level)
    rw [kAdd_embed q _ _ (Nat.le_refl _) (kZero_level_le q _) hL, kZero_embed,
        ← towerRing_add q x.level, ← towerRing_zero q x.level, (towerRing q x.level).add_zero]
  add_neg x := by
    have hnx : (kNeg q x).level ≤ x.level := kNeg_level_le q x
    have hL : (kAdd q x (kNeg q x)).level ≤ x.level :=
      Nat.le_trans (kAdd_level_le q _ _) (Nat.max_le.mpr ⟨Nat.le_refl _, hnx⟩)
    apply kField_ext_embed q hL (kZero_level_le q x.level)
    rw [kAdd_embed q _ _ (Nat.le_refl _) hnx hL, kNeg_embed q x (Nat.le_refl _) hnx, kZero_embed,
        ← towerRing_add q x.level, ← towerRing_neg q x.level, ← towerRing_zero q x.level,
        (towerRing q x.level).add_neg]
  add_comm x y := by
    let N := max x.level y.level
    have hx : x.level ≤ N := Nat.le_max_left _ _
    have hy : y.level ≤ N := Nat.le_max_right _ _
    have hL : (kAdd q x y).level ≤ N := Nat.le_trans (kAdd_level_le q _ _) (Nat.max_le.mpr ⟨hx, hy⟩)
    have hR : (kAdd q y x).level ≤ N := Nat.le_trans (kAdd_level_le q _ _) (Nat.max_le.mpr ⟨hy, hx⟩)
    apply kField_ext_embed q hL hR
    rw [kAdd_embed q _ _ hx hy hL, kAdd_embed q _ _ hy hx hR, ← towerRing_add q N]
    exact (towerRing q N).add_comm _ _
  mul_assoc x y z := by
    let N := max (max x.level y.level) z.level
    have hx : x.level ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hy : y.level ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have hz : z.level ≤ N := Nat.le_max_right _ _
    have hxy : (kMul q x y).level ≤ N := Nat.le_trans (kMul_level_le q x y) (Nat.max_le.mpr ⟨hx, hy⟩)
    have hyz : (kMul q y z).level ≤ N := Nat.le_trans (kMul_level_le q y z) (Nat.max_le.mpr ⟨hy, hz⟩)
    have hL : (kMul q (kMul q x y) z).level ≤ N := Nat.le_trans (kMul_level_le q _ _) (Nat.max_le.mpr ⟨hxy, hz⟩)
    have hR : (kMul q x (kMul q y z)).level ≤ N := Nat.le_trans (kMul_level_le q _ _) (Nat.max_le.mpr ⟨hx, hyz⟩)
    apply kField_ext_embed q hL hR
    rw [kMul_embed q _ _ hxy hz hL, kMul_embed q _ _ hx hy hxy,
        kMul_embed q _ _ hx hyz hR, kMul_embed q _ _ hy hz hyz, ← towerRing_mul q N]
    exact (towerRing q N).mul_assoc _ _ _
  one_mul x := by
    have hL : (kMul q (kOne q) x).level ≤ x.level :=
      Nat.le_trans (kMul_level_le q _ _) (Nat.max_le.mpr ⟨kOne_level_le q _, Nat.le_refl _⟩)
    apply kField_ext_embed q hL (Nat.le_refl x.level)
    rw [kMul_embed q _ _ (kOne_level_le q _) (Nat.le_refl _) hL, kOne_embed,
        ← towerRing_mul q x.level, ← towerRing_one q x.level, (towerRing q x.level).one_mul]
  mul_one x := by
    have hL : (kMul q x (kOne q)).level ≤ x.level :=
      Nat.le_trans (kMul_level_le q _ _) (Nat.max_le.mpr ⟨Nat.le_refl _, kOne_level_le q _⟩)
    apply kField_ext_embed q hL (Nat.le_refl x.level)
    rw [kMul_embed q _ _ (Nat.le_refl _) (kOne_level_le q _) hL, kOne_embed,
        ← towerRing_mul q x.level, ← towerRing_one q x.level, (towerRing q x.level).mul_one]
  mul_comm x y := by
    let N := max x.level y.level
    have hx : x.level ≤ N := Nat.le_max_left _ _
    have hy : y.level ≤ N := Nat.le_max_right _ _
    have hL : (kMul q x y).level ≤ N := Nat.le_trans (kMul_level_le q _ _) (Nat.max_le.mpr ⟨hx, hy⟩)
    have hR : (kMul q y x).level ≤ N := Nat.le_trans (kMul_level_le q _ _) (Nat.max_le.mpr ⟨hy, hx⟩)
    apply kField_ext_embed q hL hR
    rw [kMul_embed q _ _ hx hy hL, kMul_embed q _ _ hy hx hR, ← towerRing_mul q N]
    exact (towerRing q N).mul_comm _ _
  left_distrib x y z := by
    let N := max (max x.level y.level) z.level
    have hx : x.level ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hy : y.level ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have hz : z.level ≤ N := Nat.le_max_right _ _
    have hyz : (kAdd q y z).level ≤ N := Nat.le_trans (kAdd_level_le q y z) (Nat.max_le.mpr ⟨hy, hz⟩)
    have hxy : (kMul q x y).level ≤ N := Nat.le_trans (kMul_level_le q x y) (Nat.max_le.mpr ⟨hx, hy⟩)
    have hxz : (kMul q x z).level ≤ N := Nat.le_trans (kMul_level_le q x z) (Nat.max_le.mpr ⟨hx, hz⟩)
    have hL : (kMul q x (kAdd q y z)).level ≤ N := Nat.le_trans (kMul_level_le q _ _) (Nat.max_le.mpr ⟨hx, hyz⟩)
    have hR : (kAdd q (kMul q x y) (kMul q x z)).level ≤ N := Nat.le_trans (kAdd_level_le q _ _) (Nat.max_le.mpr ⟨hxy, hxz⟩)
    apply kField_ext_embed q hL hR
    rw [kMul_embed q _ _ hx hyz hL, kAdd_embed q _ _ hy hz hyz,
        kAdd_embed q _ _ hxy hxz hR, kMul_embed q _ _ hx hy hxy, kMul_embed q _ _ hx hz hxz,
        ← towerRing_mul q N, ← towerRing_add q N]
    exact (towerRing q N).left_distrib _ _ _
  right_distrib x y z := by
    let N := max (max x.level y.level) z.level
    have hx : x.level ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hy : y.level ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have hz : z.level ≤ N := Nat.le_max_right _ _
    have hxy : (kAdd q x y).level ≤ N := Nat.le_trans (kAdd_level_le q x y) (Nat.max_le.mpr ⟨hx, hy⟩)
    have hxz : (kMul q x z).level ≤ N := Nat.le_trans (kMul_level_le q x z) (Nat.max_le.mpr ⟨hx, hz⟩)
    have hyz : (kMul q y z).level ≤ N := Nat.le_trans (kMul_level_le q y z) (Nat.max_le.mpr ⟨hy, hz⟩)
    have hL : (kMul q (kAdd q x y) z).level ≤ N := Nat.le_trans (kMul_level_le q _ _) (Nat.max_le.mpr ⟨hxy, hz⟩)
    have hR : (kAdd q (kMul q x z) (kMul q y z)).level ≤ N := Nat.le_trans (kAdd_level_le q _ _) (Nat.max_le.mpr ⟨hxz, hyz⟩)
    apply kField_ext_embed q hL hR
    rw [kMul_embed q _ _ hxy hz hL, kAdd_embed q _ _ hx hy hxy,
        kAdd_embed q _ _ hxz hyz hR, kMul_embed q _ _ hx hz hxz, kMul_embed q _ _ hy hz hyz,
        ← towerRing_mul q N, ← towerRing_add q N]
    exact (towerRing q N).right_distrib _ _ _
  one_ne_zero := by
    intro h; cases h
  mul_inv_cancel x hx := by
    have hxval : x.val ≠ towerZero q x.level := by
      intro h0
      apply hx
      apply kField_ext_embed q (Nat.le_refl x.level) (kZero_level_le q x.level)
      rw [towerEmbed_refl, kZero_embed, h0]
    have hix : (kInv q x).level ≤ x.level := kInv_level_le q x
    have hL : (kMul q x (kInv q x)).level ≤ x.level :=
      Nat.le_trans (kMul_level_le q _ _) (Nat.max_le.mpr ⟨Nat.le_refl _, hix⟩)
    apply kField_ext_embed q hL (kOne_level_le q x.level)
    rw [kMul_embed q _ _ (Nat.le_refl _) hix hL, towerEmbed_refl, kInv_embed, kOne_embed]
    exact (tower_field_and_kummer q hq_prime hq_inj x.level).1 x.val hxval

theorem kOfNat_ne_zero (q : Nat → Nat) {n : Nat} (hn : n ≠ 0) :
    kOfNat q n ≠ kZero q := by
  intro h
  have h1 : ratOfNat n = ratZero := by cases h; rfl
  exact towerOfNat_ne_zero q 0 hn h1

/-- Kummer criterion in the direct-limit field `KField q`:
    a prime `p` is a square in `KField q` iff `p` is in the range of `q`! -/
theorem kField_square_prime_iff (q : Nat → Nat)
    (hq_prime : ∀ i, IsPrime (q i)) (hq_inj : ∀ i j, q i = q j → i = j)
    {p : Nat} (hp : IsPrime p) :
    (∃ t : KField q, kMul q t t = kOfNat q p) ↔ ∃ i : Nat, q i = p := by
  have hp_sqf : IsSquareFree p := by
    refine ⟨by have := hp.1; omega, fun r hr hr2 => ?_⟩
    have hrd : r ∣ p := Nat.dvd_trans (Nat.dvd_mul_right r r) hr2
    rcases hp.2 r hrd with h1 | heq
    · have := hr.1; omega
    · rw [heq] at hr2
      have hle : p * p ≤ p := Nat.le_of_dvd (by have := hp.1; omega) hr2
      have hge2 : 2 ≤ p := hp.1
      have h2 : 2 * p ≤ p * p := Nat.mul_le_mul_right p hge2
      omega
  constructor
  · intro ⟨t, ht⟩
    have hL : (kMul q t t).level ≤ t.level :=
      Nat.le_trans (kMul_level_le q t t) (Nat.max_le.mpr ⟨Nat.le_refl _, Nat.le_refl _⟩)
    have hsq : towerMul q t.level t.val t.val = towerOfNat q t.level p := by
      have h1 : towerEmbed q hL (kMul q t t).val = towerEmbed q (kOfNat_level_le q p t.level) (kOfNat q p).val := by
        have h2 : ∀ (a b : KField q) (ha : a.level ≤ t.level) (hb : b.level ≤ t.level),
            a = b → towerEmbed q ha a.val = towerEmbed q hb b.val := by
          intro a b ha hb hab; subst hab; rfl
        exact h2 _ _ hL (kOfNat_level_le q p t.level) ht
      rw [kMul_embed q t t (Nat.le_refl _) (Nat.le_refl _) hL, towerEmbed_refl, kOfNat_embed] at h1
      exact h1
    have hall := ((tower_field_and_kummer q hq_prime hq_inj t.level).2 p hp_sqf).mp ⟨t.val, hsq⟩
    rcases hall p hp (Nat.dvd_refl p) with ⟨i, _, hiq⟩
    exact ⟨i, hiq⟩
  · intro ⟨i, hiq⟩
    have hall : ∀ r : Nat, IsPrime r → r ∣ p → ∃ j, j < i + 1 ∧ q j = r := by
      intro r hr hrp
      rcases hp.2 r hrp with h1 | heq
      · have := hr.1; omega
      · exact ⟨i, Nat.lt_succ_self i, hiq.trans heq.symm⟩
    rcases ((tower_field_and_kummer q hq_prime hq_inj (i + 1)).2 p hp_sqf).mpr hall with ⟨v, hv⟩
    let t := kNormalize q (i + 1) v
    have ht_le : t.level ≤ i + 1 := kNormalize_level_le q (i + 1) v
    have hL : (kMul q t t).level ≤ i + 1 :=
      Nat.le_trans (kMul_level_le q t t) (Nat.max_le.mpr ⟨ht_le, ht_le⟩)
    refine ⟨t, ?_⟩
    apply kField_ext_embed q hL (kOfNat_level_le q p (i + 1))
    rw [kMul_embed q t t ht_le ht_le hL, kNormalize_embed, hv, kOfNat_embed]

/-! ## Section 5: Kleene Partial Recursive Functions, Halting Undecidability, and Main Theorems -/

/-- Cantor pairing `Nat × Nat → Nat` and its exact inverse `unpairNat`. -/
def pairNat (a b : Nat) : Nat :=
  (a + b) * (a + b + 1) / 2 + b

def unpairNat : Nat → Nat × Nat
  | 0 => (0, 0)
  | n + 1 =>
    let (a, b) := unpairNat n
    match a with
    | 0 => (b + 1, 0)
    | a' + 1 => (a', b + 1)

theorem tri_succ (k : Nat) : (k + 1) * (k + 2) / 2 = k * (k + 1) / 2 + k + 1 := by
  have heven : 2 ∣ k * (k + 1) := by
    by_cases h : k % 2 = 0
    · have hk : k = 2 * (k / 2) := by omega
      refine ⟨(k / 2) * (k + 1), ?_⟩
      calc k * (k + 1) = (2 * (k / 2)) * (k + 1) := by rw [← hk]
        _ = 2 * ((k / 2) * (k + 1)) := Nat.mul_assoc 2 (k / 2) (k + 1)
    · have hk1 : k + 1 = 2 * ((k + 1) / 2) := by omega
      refine ⟨k * ((k + 1) / 2), ?_⟩
      calc k * (k + 1) = k * (2 * ((k + 1) / 2)) := by rw [← hk1]
        _ = 2 * (k * ((k + 1) / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
  rcases heven with ⟨m, hm⟩
  have h1 : (k + 1) * (k + 2) = 2 * (m + k + 1) := by
    have hexp : (k + 1) * (k + 2) = k * (k + 1) + 2 * (k + 1) := by
      calc (k + 1) * (k + 2) = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
        _ = k * (k + 1) + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
    rw [hexp, hm]
    omega
  rw [h1, hm]
  omega

theorem pairNat_succ_right (a b : Nat) : pairNat a (b + 1) = pairNat (a + 1) b + 1 := by
  unfold pairNat
  have h : a + (b + 1) = (a + 1) + b := by omega
  rw [h]; omega

theorem pairNat_zero_right (b : Nat) : pairNat (b + 1) 0 = pairNat 0 b + 1 := by
  unfold pairNat
  simp only [Nat.add_zero, Nat.zero_add]
  rw [tri_succ b]

theorem unpairNat_pairNat (a b : Nat) : unpairNat (pairNat a b) = (a, b) := by
  suffices h : ∀ s a b : Nat, a + b = s → unpairNat (pairNat a b) = (a, b) from h (a + b) a b rfl
  intro s
  induction s with
  | zero =>
    intro a b hab
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | succ k ih =>
    intro a b hab
    induction b generalizing a with
    | zero =>
      cases a with
      | zero => omega
      | succ a' =>
        rw [pairNat_zero_right a']
        dsimp only [unpairNat]
        rw [ih 0 a' (by omega)]
    | succ b' ihb =>
      rw [pairNat_succ_right a b']
      dsimp only [unpairNat]
      rw [ihb (a + 1) (by omega)]

theorem pairNat_unpairNat (n : Nat) : pairNat (unpairNat n).1 (unpairNat n).2 = n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [unpairNat]
    cases h : unpairNat k with
    | mk a b =>
      rw [h] at ih
      dsimp only at ih
      cases a with
      | zero => dsimp only; rw [pairNat_zero_right b, ih]
      | succ a' => dsimp only; rw [pairNat_succ_right a' b, ih]

theorem pairNat_ge_left (a b : Nat) : a ≤ pairNat a b := by
  unfold pairNat
  have h1 : a + b ≤ (a + b) * (a + b + 1) / 2 := by
    have h2 : 2 * (a + b) ≤ (a + b) * (a + b + 1) := by
      cases hab : a + b with
      | zero => omega
      | succ m =>
        have h3 : 2 ≤ m + 2 := by omega
        calc 2 * (m + 1) = (m + 1) * 2 := Nat.mul_comm _ _
          _ ≤ (m + 1) * (m + 2) := Nat.mul_le_mul_left (m + 1) h3
    omega
  omega

theorem pairNat_ge_right (a b : Nat) : b ≤ pairNat a b := by
  unfold pairNat; omega

theorem unpairNat_fst_le (n : Nat) : (unpairNat n).1 ≤ n := by
  have h := pairNat_ge_left (unpairNat n).1 (unpairNat n).2
  rw [pairNat_unpairNat] at h; exact h

theorem unpairNat_snd_le (n : Nat) : (unpairNat n).2 ≤ n := by
  have h := pairNat_ge_right (unpairNat n).1 (unpairNat n).2
  rw [pairNat_unpairNat] at h; exact h

/-- Kleene's partial recursive function codes (Turing-complete model of computation). -/
inductive Code : Type where
  | zero : Code
  | succ : Code
  | left : Code
  | right : Code
  | pair : Code → Code → Code
  | comp : Code → Code → Code
  | prec : Code → Code → Code
  | rfind : Code → Code

/-- Gödel encoding `Code → Nat` and exact decoding `Nat → Code`. -/
def encodeCode : Code → Nat
  | .zero => 0
  | .succ => 1
  | .left => 2
  | .right => 3
  | .pair c1 c2 => 4 + 4 * pairNat (encodeCode c1) (encodeCode c2)
  | .comp c1 c2 => 5 + 4 * pairNat (encodeCode c1) (encodeCode c2)
  | .prec c1 c2 => 6 + 4 * pairNat (encodeCode c1) (encodeCode c2)
  | .rfind c => 7 + 4 * encodeCode c

def decodeCode (n : Nat) : Code :=
  if h0 : n = 0 then .zero
  else if h1 : n = 1 then .succ
  else if h2 : n = 2 then .left
  else if h3 : n = 3 then .right
  else
    let q := (n - 4) / 4
    let r := (n - 4) % 4
    have hq : q < n := by omega
    have h1' : (unpairNat q).1 < n := Nat.lt_of_le_of_lt (unpairNat_fst_le q) hq
    have h2' : (unpairNat q).2 < n := Nat.lt_of_le_of_lt (unpairNat_snd_le q) hq
    if r = 0 then .pair (decodeCode (unpairNat q).1) (decodeCode (unpairNat q).2)
    else if r = 1 then .comp (decodeCode (unpairNat q).1) (decodeCode (unpairNat q).2)
    else if r = 2 then .prec (decodeCode (unpairNat q).1) (decodeCode (unpairNat q).2)
    else .rfind (decodeCode q)
termination_by n

theorem decodeCode_encodeCode (c : Code) : decodeCode (encodeCode c) = c := by
  induction c with
  | zero => unfold encodeCode; rw [decodeCode]; rfl
  | succ => unfold encodeCode; rw [decodeCode]; rfl
  | left => unfold encodeCode; rw [decodeCode]; rfl
  | right => unfold encodeCode; rw [decodeCode]; rfl
  | pair c1 c2 ih1 ih2 =>
    unfold encodeCode; rw [decodeCode]
    have hq : (4 + 4 * pairNat (encodeCode c1) (encodeCode c2) - 4) / 4 = pairNat (encodeCode c1) (encodeCode c2) := by omega
    have hr : (4 + 4 * pairNat (encodeCode c1) (encodeCode c2) - 4) % 4 = 0 := by omega
    simp only [show ¬ (4 + 4 * pairNat (encodeCode c1) (encodeCode c2) = 0) by omega,
               show ¬ (4 + 4 * pairNat (encodeCode c1) (encodeCode c2) = 1) by omega,
               show ¬ (4 + 4 * pairNat (encodeCode c1) (encodeCode c2) = 2) by omega,
               show ¬ (4 + 4 * pairNat (encodeCode c1) (encodeCode c2) = 3) by omega,
               hq, hr, ↓reduceDIte, ↓reduceIte, unpairNat_pairNat, ih1, ih2]
  | comp c1 c2 ih1 ih2 =>
    unfold encodeCode; rw [decodeCode]
    have hq : (5 + 4 * pairNat (encodeCode c1) (encodeCode c2) - 4) / 4 = pairNat (encodeCode c1) (encodeCode c2) := by omega
    have hr : (5 + 4 * pairNat (encodeCode c1) (encodeCode c2) - 4) % 4 = 1 := by omega
    simp only [show ¬ (5 + 4 * pairNat (encodeCode c1) (encodeCode c2) = 0) by omega,
               show ¬ (5 + 4 * pairNat (encodeCode c1) (encodeCode c2) = 1) by omega,
               show ¬ (5 + 4 * pairNat (encodeCode c1) (encodeCode c2) = 2) by omega,
               show ¬ (5 + 4 * pairNat (encodeCode c1) (encodeCode c2) = 3) by omega,
               hq, hr, show ¬ (1 = 0) by omega, ↓reduceDIte, ↓reduceIte, unpairNat_pairNat, ih1, ih2]
  | prec c1 c2 ih1 ih2 =>
    unfold encodeCode; rw [decodeCode]
    have hq : (6 + 4 * pairNat (encodeCode c1) (encodeCode c2) - 4) / 4 = pairNat (encodeCode c1) (encodeCode c2) := by omega
    have hr : (6 + 4 * pairNat (encodeCode c1) (encodeCode c2) - 4) % 4 = 2 := by omega
    simp only [show ¬ (6 + 4 * pairNat (encodeCode c1) (encodeCode c2) = 0) by omega,
               show ¬ (6 + 4 * pairNat (encodeCode c1) (encodeCode c2) = 1) by omega,
               show ¬ (6 + 4 * pairNat (encodeCode c1) (encodeCode c2) = 2) by omega,
               show ¬ (6 + 4 * pairNat (encodeCode c1) (encodeCode c2) = 3) by omega,
               hq, hr, show ¬ (2 = 0) by omega, show ¬ (2 = 1) by omega,
               ↓reduceDIte, ↓reduceIte, unpairNat_pairNat, ih1, ih2]
  | rfind c ih =>
    unfold encodeCode; rw [decodeCode]
    have hq : (7 + 4 * encodeCode c - 4) / 4 = encodeCode c := by omega
    have hr : (7 + 4 * encodeCode c - 4) % 4 = 3 := by omega
    simp only [show ¬ (7 + 4 * encodeCode c = 0) by omega,
               show ¬ (7 + 4 * encodeCode c = 1) by omega,
               show ¬ (7 + 4 * encodeCode c = 2) by omega,
               show ¬ (7 + 4 * encodeCode c = 3) by omega,
               hq, hr, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega, show ¬ (3 = 2) by omega,
               ↓reduceDIte, ↓reduceIte, ih]

/-- Fuel-bounded step evaluator for Kleene partial recursive functions. -/
def evalRfind (f : Nat → Option Nat) (x k : Nat) : Nat → Option Nat
  | 0 => none
  | rem + 1 =>
    match f (pairNat x k) with
    | some 0 => some k
    | some (_ + 1) => evalRfind f x (k + 1) rem
    | none => none

def eval : Code → Nat → Nat → Option Nat
  | _, _, 0 => none
  | .zero, _, _ + 1 => some 0
  | .succ, x, _ + 1 => some (x + 1)
  | .left, x, _ + 1 => some (unpairNat x).1
  | .right, x, _ + 1 => some (unpairNat x).2
  | .pair c1 c2, x, t + 1 =>
    match eval c1 x t, eval c2 x t with
    | some a, some b => some (pairNat a b)
    | _, _ => none
  | .comp c1 c2, x, t + 1 =>
    match eval c2 x t with
    | some y => eval c1 y t
    | none => none
  | .prec c1 c2, x, t + 1 =>
    let (a, n) := unpairNat x
    match n with
    | 0 => eval c1 a t
    | n' + 1 =>
      match eval (.prec c1 c2) (pairNat a n') t with
      | some r => eval c2 (pairNat a (pairNat n' r)) t
      | none => none
  | .rfind c, x, t + 1 =>
    evalRfind (fun y => eval c y t) x 0 (t + 1)

/-- Fuel monotonicity of `evalRfind` and `eval`. -/
theorem evalRfind_mono {f1 f2 : Nat → Option Nat}
    (hf : ∀ y v, f1 y = some v → f2 y = some v)
    (x k r1 r2 v : Nat) (hr : r1 ≤ r2) (heq : evalRfind f1 x k r1 = some v) :
    evalRfind f2 x k r2 = some v := by
  induction r1 generalizing k r2 with
  | zero => cases heq
  | succ r1' ih =>
    cases r2 with
    | zero => omega
    | succ r2' =>
      dsimp only [evalRfind] at heq ⊢
      cases h1 : f1 (pairNat x k) with
      | none => rw [h1] at heq; cases heq
      | some w =>
        rw [h1] at heq
        rw [hf (pairNat x k) w h1]
        cases w with
        | zero => exact heq
        | succ w' => exact ih (k + 1) r2' (by omega) heq

theorem eval_mono : ∀ (t1 : Nat) (c : Code) (x t2 v : Nat),
    eval c x t1 = some v → t1 ≤ t2 → eval c x t2 = some v := by
  intro t1
  induction t1 with
  | zero => intro c x t2 v h _; cases h
  | succ t1' ih =>
    intro c x t2 v h hle
    cases t2 with
    | zero => omega
    | succ t2' =>
      have hle' : t1' ≤ t2' := by omega
      cases c with
      | zero => exact h
      | succ => exact h
      | left => exact h
      | right => exact h
      | pair c1 c2 =>
        dsimp only [eval] at h ⊢
        cases h1 : eval c1 x t1' with
        | none => rw [h1] at h; cases h
        | some a =>
          cases h2 : eval c2 x t1' with
          | none => rw [h1, h2] at h; cases h
          | some b =>
            rw [h1, h2] at h
            rw [ih c1 x t2' a h1 hle', ih c2 x t2' b h2 hle']
            exact h
      | comp c1 c2 =>
        dsimp only [eval] at h ⊢
        cases h2 : eval c2 x t1' with
        | none => rw [h2] at h; cases h
        | some y =>
          rw [h2] at h
          rw [ih c2 x t2' y h2 hle']
          exact ih c1 y t2' v h hle'
      | prec c1 c2 =>
        dsimp only [eval] at h ⊢
        cases hunp : unpairNat x with
        | mk a n =>
          rw [hunp] at h
          dsimp only at h ⊢
          cases n with
          | zero => exact ih c1 a t2' v h hle'
          | succ n' =>
            dsimp only at h ⊢
            cases hr : eval (.prec c1 c2) (pairNat a n') t1' with
            | none => rw [hr] at h; cases h
            | some r =>
              rw [hr] at h
              rw [ih (.prec c1 c2) (pairNat a n') t2' r hr hle']
              exact ih c2 (pairNat a (pairNat n' r)) t2' v h hle'
      | rfind c0 =>
        dsimp only [eval] at h ⊢
        exact evalRfind_mono (fun y w hw => ih c0 y t2' w hw hle') x 0 (t1' + 1) (t2' + 1) v (by omega) h

theorem eval_det {c : Code} {x t1 t2 v1 v2 : Nat}
    (h1 : eval c x t1 = some v1) (h2 : eval c x t2 = some v2) : v1 = v2 := by
  have hm1 := eval_mono t1 c x (max t1 t2) v1 h1 (Nat.le_max_left t1 t2)
  have hm2 := eval_mono t2 c x (max t1 t2) v2 h2 (Nat.le_max_right t1 t2)
  rw [hm1] at hm2
  injection hm2

/-- A predicate `P : Nat → Prop` is decidable (by a Kleene partial recursive algorithm). -/
def IsDecidable (P : Nat → Prop) : Prop :=
  ∃ c : Code, ∀ n : Nat, ∃ t : Nat,
    (P n ∧ eval c n t = some 1) ∨ (¬ P n ∧ eval c n t = some 0)

/-- The diagonal halting set `H = { e : decodeCode e halts on input e }`. -/
def Halts (e : Nat) : Prop :=
  ∃ t : Nat, (eval (decodeCode e) e t).isSome = true

/-- Helper: if `eval c x t ≠ some 0` for all `t`, then `evalRfind (fun y => eval (.comp c .left) y f) x k r = none`. -/
theorem evalRfind_comp_left_none (c : Code) (x : Nat)
    (hne : ∀ t : Nat, eval c x t ≠ some 0) (f k r : Nat) :
    evalRfind (fun y => eval (.comp c .left) y f) x k r = none := by
  induction r generalizing k with
  | zero => rfl
  | succ r' ih =>
    dsimp only [evalRfind]
    cases f with
    | zero => rfl
    | succ f' =>
      dsimp only [eval]
      cases f' with
      | zero => rfl
      | succ f'' =>
        dsimp only [eval]
        rw [unpairNat_pairNat]
        cases h : eval c x (f'' + 1) with
        | none => rfl
        | some w =>
          cases w with
          | zero => exact False.elim (hne (f'' + 1) h)
          | succ w' => exact ih (k + 1)

/-- Theorem (Halting Undecidability): `Halts` is not decidable by any Kleene algorithm. -/
theorem halts_not_decidable : ¬ IsDecidable Halts := by
  intro ⟨c, hc⟩
  let diag : Code := .rfind (.comp c .left)
  let e : Nat := encodeCode diag
  rcases hc e with ⟨t0, ⟨hH, h1⟩ | ⟨hNH, h0⟩⟩
  · have hne0 : ∀ t : Nat, eval c e t ≠ some 0 := by
      intro t ht
      have := eval_det h1 ht
      omega
    rcases hH with ⟨t, ht⟩
    rw [decodeCode_encodeCode] at ht
    cases t with
    | zero => cases ht
    | succ t' =>
      change (evalRfind (fun y => eval (.comp c .left) y t') e 0 (t' + 1)).isSome = true at ht
      rw [evalRfind_comp_left_none c e hne0 t' 0 (t' + 1)] at ht
      cases ht
  · apply hNH
    refine ⟨t0 + 3, ?_⟩
    rw [decodeCode_encodeCode]
    change (evalRfind (fun y => eval (.comp c .left) y (t0 + 2)) e 0 (t0 + 3)).isSome = true
    dsimp only [evalRfind, eval]
    rw [unpairNat_pairNat]
    have h0' : eval c e (t0 + 1) = some 0 := eval_mono t0 c e (t0 + 1) 0 h0 (by omega)
    rw [h0']
    rfl

/-- Complement preservation of decidability: if `P ↔ ¬ Q` and `Q` is undecidable, then `P` is undecidable. -/
theorem not_decidable_of_iff_not {P Q : Nat → Prop} (hiff : ∀ n, P n ↔ ¬ Q n)
    (hQ : ¬ IsDecidable Q) : ¬ IsDecidable P := by
  intro ⟨c, hc⟩
  apply hQ
  -- flipCode maps 0 -> 1 and (k+1) -> 0 via prec (comp succ zero) zero applied to pair x x
  let flip : Code := .comp (.prec (.comp .succ .zero) .zero) (.pair .zero .left)
  -- Wait: on input y, we want prec (.comp .succ .zero) .zero applied to pairNat 0 y!
  let flipY : Code := .comp (.prec (.comp .succ .zero) .zero) (.pair .zero (.comp .left (.pair (.comp .succ .zero) .zero)))
  -- Even simpler: idCode = comp left (pair zero ...)? No: left (pairNat y 0) needs id!
  -- Actually, in Code, `prec` on `pairNat 0 y` needs `id`: `idCode` = `comp right (pair zero ...)`?
  -- Wait: how to compute `y ↦ pairNat 0 y`? With `prec`? Even simpler: `y ↦ 1 - y` is just `rfind`!
  -- Wait: if `c` returns 1, `flip(1) = 0`; if `c` returns 0, `flip(0) = 1`!
  -- Look at `pair (comp succ zero) c`? No, `c` is ALREADY a `Code`!
  -- So `pair zero c` maps `n ↦ pairNat 0 (c n)`!
  -- Then `comp (prec (comp succ zero) zero) (pair zero c)` maps:
  --   if c(n) = 0: prec (comp succ zero) zero (pairNat 0 0) = (comp succ zero) 0 = 1!
  --   if c(n) = 1: prec (comp succ zero) zero (pairNat 0 1) = zero (...) = 0!
  refine ⟨.comp (.prec (.comp .succ .zero) .zero) (.pair .zero c), fun n => ?_⟩
  rcases hc n with ⟨t, ⟨hP, h1⟩ | ⟨hNP, h0⟩⟩
  · -- P n -> ¬ Q n, and eval c n t = some 1 -> flip outputs some 0!
    refine ⟨t + 5, Or.inr ⟨(hiff n).mp hP, ?_⟩⟩
    have hc1 : eval c n (t + 3) = some 1 := eval_mono t c n (t + 3) 1 h1 (by omega)
    dsimp only [eval]
    rw [hc1]
    dsimp only [eval]
    rw [unpairNat_pairNat]
    dsimp only [eval]
    rfl
  · -- ¬ P n -> Q n (by Classical), and eval c n t = some 0 -> flip outputs some 1!
    have hQn : Q n := Classical.byContradiction fun hNQ => hNP ((hiff n).mpr hNQ)
    refine ⟨t + 5, Or.inl ⟨hQn, ?_⟩⟩
    have hc0 : eval c n (t + 3) = some 0 := eval_mono t c n (t + 3) 0 h0 (by omega)
    dsimp only [eval]
    rw [hc0]
    dsimp only [eval]
    rw [unpairNat_pairNat]

/-! ### Computable Injective Enumeration of the Halting Set `Halts` -/

/-- Check if `eval (decodeCode e) e t` halts for the first time at step `t`. -/
def noneBefore (e : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (eval (decodeCode e) e k).isNone && noneBefore e k

theorem noneBefore_true_iff (e t : Nat) :
    noneBefore e t = true ↔ ∀ t' : Nat, t' < t → (eval (decodeCode e) e t').isNone = true := by
  induction t with
  | zero =>
    simp only [noneBefore, true_iff]
    intro t' ht'; omega
  | succ k ih =>
    simp only [noneBefore, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hk, hlt⟩ t' ht'
      by_cases h : t' = k
      · rw [h]; exact hk
      · exact hlt t' (by omega)
    · intro h
      exact ⟨h k (Nat.lt_succ_self k), fun t' ht' => h t' (Nat.lt_succ_of_lt ht')⟩

def firstHalt (e t : Nat) : Bool :=
  (eval (decodeCode e) e t).isSome && noneBefore e t

def stageGood (s : Nat) : Bool :=
  let p := unpairNat s
  firstHalt p.1 p.2

theorem firstHalt_unique {e t1 t2 : Nat}
    (h1 : firstHalt e t1 = true) (h2 : firstHalt e t2 = true) : t1 = t2 := by
  unfold firstHalt at h1 h2
  rw [Bool.and_eq_true] at h1 h2
  have hb1 := (noneBefore_true_iff e t1).mp h1.2
  have hb2 := (noneBefore_true_iff e t2).mp h2.2
  by_cases hlt : t1 < t2
  · have hn := hb2 t1 hlt
    cases hv : eval (decodeCode e) e t1 with
    | none => rw [hv] at h1; cases h1.1
    | some _ => rw [hv] at hn; cases hn
  · by_cases hgt : t2 < t1
    · have hn := hb1 t2 hgt
      cases hv : eval (decodeCode e) e t2 with
      | none => rw [hv] at h2; cases h2.1
      | some _ => rw [hv] at hn; cases hn
    · omega

theorem exists_firstHalt_of_halts {e : Nat} (h : Halts e) :
    ∃ t : Nat, firstHalt e t = true := by
  rcases h with ⟨t, ht⟩
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases hprev : ∃ t', t' < t ∧ (eval (decodeCode e) e t').isSome = true
    · rcases hprev with ⟨t', ht'lt, ht's⟩
      exact ih t' ht'lt ht's
    · refine ⟨t, ?_⟩
      unfold firstHalt
      rw [Bool.and_eq_true]
      refine ⟨ht, (noneBefore_true_iff e t).mpr fun t' ht'lt => ?_⟩
      cases hv : eval (decodeCode e) e t' with
      | none => rfl
      | some _ => exact False.elim (hprev ⟨t', ht'lt, by rw [hv]; rfl⟩)

/-- Infinite family of fast-halting constant-zero programs `constZero k` with `encodeCode ≥ k`. -/
def constZero : Nat → Code
  | 0 => .zero
  | k + 1 => .comp .zero (constZero k)

theorem encodeCode_constZero_ge (k : Nat) : k ≤ encodeCode (constZero k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    dsimp only [constZero, encodeCode]
    have hge := pairNat_ge_right 0 (encodeCode (constZero m))
    omega

theorem eval_constZero (k x : Nat) : eval (constZero k) x (k + 1) = some 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    dsimp only [constZero, eval]
    rw [ih]

/-- Explicit computable upper bound for the next `stageGood` index strictly above `prev`. -/
def boundGood (prev : Nat) : Nat :=
  pairNat (encodeCode (constZero (prev + 1))) (prev + 2) + 1

theorem exists_stageGood_gt (prev : Nat) :
    ∃ s : Nat, prev < s ∧ s < prev + 1 + boundGood prev ∧ stageGood s = true := by
  let e := encodeCode (constZero (prev + 1))
  have he_gt : prev < e := by have := encodeCode_constZero_ge (prev + 1); omega
  have hhalts : Halts e := by
    refine ⟨prev + 2, ?_⟩
    rw [decodeCode_encodeCode, eval_constZero]
    rfl
  rcases exists_firstHalt_of_halts hhalts with ⟨t, ht⟩
  have ht_le : t ≤ prev + 2 := by
    unfold firstHalt at ht
    rw [Bool.and_eq_true] at ht
    have hnb := (noneBefore_true_iff e t).mp ht.2
    exact Classical.byContradiction fun hgt => by
      have hnone := hnb (prev + 2) (by omega)
      rw [decodeCode_encodeCode, eval_constZero] at hnone
      cases hnone
  let s := pairNat e t
  have hs_gt : prev < s := Nat.lt_of_lt_of_le he_gt (pairNat_ge_left e t)
  have hs_le : s ≤ pairNat e (prev + 2) := by
    have hsum : e + t ≤ e + (prev + 2) := by omega
    have hmul : (e + t) * (e + t + 1) ≤ (e + (prev + 2)) * (e + (prev + 2) + 1) :=
      Nat.mul_le_mul hsum (by omega)
    have hdiv : (e + t) * (e + t + 1) / 2 ≤ (e + (prev + 2)) * (e + (prev + 2) + 1) / 2 :=
      Nat.div_le_div_right hmul
    exact Nat.add_le_add hdiv ht_le
  have hs_lt : s < prev + 1 + boundGood prev := by
    change s < prev + 1 + (pairNat e (prev + 2) + 1)
    omega
  refine ⟨s, hs_gt, hs_lt, ?_⟩
  unfold stageGood
  rw [unpairNat_pairNat]
  exact ht

/-- Computable strictly increasing enumeration of all good stages `s` with `stageGood s = true`. -/
def nthGood : Nat → Nat
  | 0 => findFirst stageGood 0 (boundGood 0 + 1)
  | i + 1 =>
    let prev := nthGood i
    findFirst stageGood (prev + 1) (boundGood prev)

theorem nthGood_good (i : Nat) : stageGood (nthGood i) = true := by
  cases i with
  | zero =>
    rcases exists_stageGood_gt 0 with ⟨s, _, hs2, hsg⟩
    have h := findFirst_spec stageGood 0 (boundGood 0 + 1) ⟨s, Nat.zero_le s, by omega, hsg⟩
    exact h.2.2.1
  | succ k =>
    let prev := nthGood k
    rcases exists_stageGood_gt prev with ⟨s, hs1, hs2, hsg⟩
    have h := findFirst_spec stageGood (prev + 1) (boundGood prev) ⟨s, hs1, hs2, hsg⟩
    exact h.2.2.1

theorem nthGood_strictMono : ∀ {i j : Nat}, i < j → nthGood i < nthGood j := by
  intro i j hij
  induction j with
  | zero => omega
  | succ k ih =>
    have hstep : nthGood k < nthGood (k + 1) := by
      let prev := nthGood k
      rcases exists_stageGood_gt prev with ⟨s, hs1, hs2, hsg⟩
      have h := findFirst_spec stageGood (prev + 1) (boundGood prev) ⟨s, hs1, hs2, hsg⟩
      exact Nat.lt_of_succ_le h.1
    by_cases h : i = k
    · rw [h]; exact hstep
    · exact Nat.lt_trans (ih (by omega)) hstep

theorem nthGood_surj (s : Nat) (hsg : stageGood s = true) : ∃ i : Nat, nthGood i = s := by
  -- Since nthGood is strictly increasing, nthGood (s + 1) > s; pick the largest i with nthGood i ≤ s
  have hge : ∀ i : Nat, i ≤ nthGood i := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt : nthGood k < nthGood (k + 1) := nthGood_strictMono (Nat.lt_succ_self k)
      exact Nat.lt_of_le_of_lt ih hlt
  suffices h : ∀ k : Nat, s < nthGood k → ∃ i : Nat, i < k ∧ nthGood i = s by
    rcases h (s + 1) (by have := hge (s + 1); omega) with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  intro k
  induction k with
  | zero =>
    intro hlt
    rcases exists_stageGood_gt 0 with ⟨s0, _, hs2, hsg0⟩
    have hspec := findFirst_spec stageGood 0 (boundGood 0 + 1) ⟨s0, Nat.zero_le s0, by omega, hsg0⟩
    have hfalse := hspec.2.2.2 s (Nat.zero_le s) hlt
    rw [hsg] at hfalse; cases hfalse
  | succ m ih =>
    intro hlt
    by_cases hcmp : s < nthGood m
    · rcases ih hcmp with ⟨i, hi, heq⟩
      exact ⟨i, Nat.lt_succ_of_lt hi, heq⟩
    · by_cases heq : s = nthGood m
      · exact ⟨m, Nat.lt_succ_self m, heq.symm⟩
      · -- nthGood m < s < nthGood (m + 1) contradicts findFirst minimality!
        let prev := nthGood m
        rcases exists_stageGood_gt prev with ⟨s0, hs1, hs2, hsg0⟩
        have hspec := findFirst_spec stageGood (prev + 1) (boundGood prev) ⟨s0, hs1, hs2, hsg0⟩
        have hfalse := hspec.2.2.2 s (by omega) hlt
        rw [hsg] at hfalse; cases hfalse

/-- Computable injective enumeration `haltEnum : Nat → Nat` of the halting set `Halts`. -/
def haltEnum (i : Nat) : Nat := (unpairNat (nthGood i)).1

theorem haltEnum_injective {i j : Nat} (h : haltEnum i = haltEnum j) : i = j := by
  have hgi := nthGood_good i
  have hgj := nthGood_good j
  dsimp only [stageGood] at hgi hgj
  unfold haltEnum at h
  have ht : (unpairNat (nthGood i)).2 = (unpairNat (nthGood j)).2 := by
    rw [h] at hgi
    exact firstHalt_unique hgi hgj
  have hpair : unpairNat (nthGood i) = unpairNat (nthGood j) := Prod.ext h ht
  have hs : nthGood i = nthGood j := by
    have := congrArg (fun p => pairNat p.1 p.2) hpair
    rw [pairNat_unpairNat, pairNat_unpairNat] at this
    exact this
  by_cases hlt : i < j
  · exact False.elim (Nat.ne_of_lt (nthGood_strictMono hlt) hs)
  · by_cases hgt : j < i
    · exact False.elim (Nat.ne_of_gt (nthGood_strictMono hgt) hs)
    · omega

theorem mem_range_haltEnum_iff_halts (e : Nat) : (∃ i : Nat, haltEnum i = e) ↔ Halts e := by
  constructor
  · intro ⟨i, hi⟩
    have hgi := nthGood_good i
    unfold stageGood firstHalt at hgi
    rw [Bool.and_eq_true] at hgi
    unfold haltEnum at hi
    rw [hi] at hgi
    exact ⟨(unpairNat (nthGood i)).2, hgi.1⟩
  · intro hH
    rcases exists_firstHalt_of_halts hH with ⟨t, ht⟩
    have hsg : stageGood (pairNat e t) = true := by
      unfold stageGood; rw [unpairNat_pairNat]; exact ht
    rcases nthGood_surj (pairNat e t) hsg with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    unfold haltEnum; rw [hi, unpairNat_pairNat]

/-! ### The Computable Field `K_H`, the Family `(M_n, N_n)` over `K_H[x, y]`, and Main Undecidability Theorems -/

/-- Computable injective sequence of primes indexed by `Halts`. -/
def primeSeq (i : Nat) : Nat := nthPrime (haltEnum i)

theorem primeSeq_prime (i : Nat) : IsPrime (primeSeq i) :=
  nthPrime_prime (haltEnum i)

theorem primeSeq_injective (i j : Nat) (h : primeSeq i = primeSeq j) : i = j :=
  haltEnum_injective (nthPrime_injective h)

/-- The computable characteristic-0 field `K_H = Q({sqrt(p_e) : e ∈ Halts})`. -/
abbrev K_H : Type := KField primeSeq

/-- `K_H` is a field with completely computable operations `kAdd, kNeg, kMul, kInv, kDecEq`. -/
def kHField : FieldData K_H :=
  kFieldData primeSeq primeSeq_prime primeSeq_injective

/-- Two-variable polynomial ring `K_H[x, y]`. -/
abbrev R_H : Type := Poly2 K_H kHField
abbrev rHRing : CommRingData R_H := poly2Ring K_H kHField

/-- Uniform family of 7-dimensional finitely generated `K_H[x, y]`-modules `M_n`. -/
abbrev familyMod (n : Nat) : ModData R_H rHRing (Mod7 K_H) :=
  mod7Data kHField (kOfNat primeSeq (nthPrime n))

/-- Uniform family of 3-dimensional cyclic `K_H[x, y]`-submodules `N_n <= M_n`. -/
abbrev familySub (n : Nat) : Submodule R_H rHRing (Mod7 K_H) (familyMod n) :=
  subN kHField (kOfNat primeSeq (nthPrime n))

/-- Every `M_n` is finitely generated over `K_H[x, y]`. -/
theorem familyMod_finitelyGenerated (n : Nat) : IsFinitelyGeneratedModule (familyMod n) :=
  mod7_finitelyGenerated kHField (kOfNat primeSeq (nthPrime n))

/-- Every `N_n` is a cyclic (hence finitely generated) submodule of `M_n`. -/
theorem familySub_finitelyGenerated (n : Nat) : IsFinitelyGeneratedSubmodule (familySub n) :=
  subN_finitelyGenerated kHField (kOfNat primeSeq (nthPrime n))

/-- Key reduction: `N_n` is cyclically pure in `M_n` iff `n ∉ Halts`. -/
theorem familySub_cyclicPure_iff_not_halts (n : Nat) :
    IsCyclicallyPure (familySub n) ↔ ¬ Halts n := by
  unfold familySub
  have hp := nthPrime_prime n
  have hne : kOfNat primeSeq (nthPrime n) ≠ kHField.zero :=
    kOfNat_ne_zero primeSeq (by have := hp.1; omega)
  rw [isCyclicallyPure_iff_not_square kHField (kOfNat primeSeq (nthPrime n)) hne]
  have hsq : (∃ t : K_H, kHField.mul t t = kOfNat primeSeq (nthPrime n)) ↔ Halts n := by
    change (∃ t : KField primeSeq, kMul primeSeq t t = kOfNat primeSeq (nthPrime n)) ↔ Halts n
    rw [kField_square_prime_iff primeSeq primeSeq_prime primeSeq_injective hp]
    constructor
    · intro ⟨i, hi⟩
      exact (mem_range_haltEnum_iff_halts n).mp ⟨i, nthPrime_injective hi⟩
    · intro hH
      rcases (mem_range_haltEnum_iff_halts n).mpr hH with ⟨i, hi⟩
      exact ⟨i, congrArg nthPrime hi⟩
  exact ⟨fun h hH => h (hsq.mpr hH), fun hNH hS => hNH (hsq.mp hS)⟩

/-- Key reduction: `N_n` is RD-pure in `M_n` iff `n ∉ Halts`. -/
theorem familySub_rdPure_iff_not_halts (n : Nat) :
    IsRDPure (familySub n) ↔ ¬ Halts n := by
  unfold familySub
  have hp := nthPrime_prime n
  have hne : kOfNat primeSeq (nthPrime n) ≠ kHField.zero :=
    kOfNat_ne_zero primeSeq (by have := hp.1; omega)
  rw [isRDPure_iff_not_square kHField (kOfNat primeSeq (nthPrime n)) hne]
  have hsq : (∃ t : K_H, kHField.mul t t = kOfNat primeSeq (nthPrime n)) ↔ Halts n := by
    change (∃ t : KField primeSeq, kMul primeSeq t t = kOfNat primeSeq (nthPrime n)) ↔ Halts n
    rw [kField_square_prime_iff primeSeq primeSeq_prime primeSeq_injective hp]
    constructor
    · intro ⟨i, hi⟩
      exact (mem_range_haltEnum_iff_halts n).mp ⟨i, nthPrime_injective hi⟩
    · intro hH
      rcases (mem_range_haltEnum_iff_halts n).mpr hH with ⟨i, hi⟩
      exact ⟨i, congrArg nthPrime hi⟩
  exact ⟨fun h hH => h (hsq.mpr hH), fun hNH hS => hNH (hsq.mp hS)⟩

/-- Main Theorem 1 (Resolution of Problem 11.12, Cyclic Purity):
    There is no Kleene partial recursive algorithm that decides whether a finitely generated
    submodule `N <= M` of a finitely generated `K_H[x, y]`-module `M` is cyclically pure. -/
theorem no_algorithm_deciding_cyclic_purity :
    ¬ IsDecidable (fun n => IsCyclicallyPure (familySub n)) :=
  not_decidable_of_iff_not familySub_cyclicPure_iff_not_halts halts_not_decidable

/-- Main Theorem 2 (Resolution of Problem 11.12, RD-Purity):
    There is no Kleene partial recursive algorithm that decides whether a finitely generated
    submodule `N <= M` of a finitely generated `K_H[x, y]`-module `M` is RD-pure. -/
theorem no_algorithm_deciding_rd_purity :
    ¬ IsDecidable (fun n => IsRDPure (familySub n)) :=
  not_decidable_of_iff_not familySub_rdPure_iff_not_halts halts_not_decidable

end DecidingPurityUndecidable

#print axioms DecidingPurityUndecidable.isCyclicallyPure_iff_not_square
#print axioms DecidingPurityUndecidable.isRDPure_iff_not_square
#print axioms DecidingPurityUndecidable.kField_square_prime_iff
#print axioms DecidingPurityUndecidable.halts_not_decidable
#print axioms DecidingPurityUndecidable.familyMod_finitelyGenerated
#print axioms DecidingPurityUndecidable.familySub_finitelyGenerated
#print axioms DecidingPurityUndecidable.familySub_cyclicPure_iff_not_halts
#print axioms DecidingPurityUndecidable.familySub_rdPure_iff_not_halts
#print axioms DecidingPurityUndecidable.no_algorithm_deciding_cyclic_purity
#print axioms DecidingPurityUndecidable.no_algorithm_deciding_rd_purity

