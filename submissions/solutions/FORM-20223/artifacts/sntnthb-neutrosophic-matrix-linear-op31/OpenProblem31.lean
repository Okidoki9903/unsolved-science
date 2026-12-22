/-
  Complete Constructive Resolution of Open Problem 31 (FORM-20223):
  A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
  "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
  Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37-42 (2022),
  DOI 10.54216/jnfs.030204.

  Open Problem 31:
  "How can we represent an n-cyclic refined neutrosophic matrix by n-cyclic refined
  neutrosophic linear transformations?"

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace OpenProblem31

universe u

/-! ## Section 1: Commutative Rings and Finite Sums -/

class CRing (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)

section CRingLemmas

variable {R : Type u} [CRing R]

def rsub (a b : R) : R := CRing.add a (CRing.neg b)

def rnatCast : Nat → R
  | 0 => CRing.zero
  | n + 1 => CRing.add (rnatCast n) CRing.one

def rpow (a : R) : Nat → R
  | 0 => CRing.one
  | n + 1 => CRing.mul (rpow a n) a

theorem radd_zero (a : R) : CRing.add a CRing.zero = a := by
  rw [CRing.add_comm, CRing.zero_add]

theorem radd_right_neg (a : R) : CRing.add a (CRing.neg a) = CRing.zero := by
  rw [CRing.add_comm, CRing.add_left_neg]

theorem rmul_one (a : R) : CRing.mul a CRing.one = a := by
  rw [CRing.mul_comm, CRing.one_mul]

theorem rright_distrib (a b c : R) :
    CRing.mul (CRing.add a b) c = CRing.add (CRing.mul a c) (CRing.mul b c) := by
  rw [CRing.mul_comm, CRing.left_distrib, CRing.mul_comm c a, CRing.mul_comm c b]

theorem radd_left_cancel {a b c : R} (h : CRing.add a b = CRing.add a c) : b = c := by
  have h1 : CRing.add (CRing.neg a) (CRing.add a b) = CRing.add (CRing.neg a) (CRing.add a c) :=
    congrArg (CRing.add (CRing.neg a)) h
  rw [← CRing.add_assoc, ← CRing.add_assoc, CRing.add_left_neg, CRing.zero_add, CRing.zero_add] at h1
  exact h1

theorem radd_right_cancel {a b c : R} (h : CRing.add a c = CRing.add b c) : a = b := by
  rw [CRing.add_comm a c, CRing.add_comm b c] at h
  exact radd_left_cancel h

theorem rmul_zero (a : R) : CRing.mul a CRing.zero = CRing.zero := by
  have h : CRing.add (CRing.mul a CRing.zero) (CRing.mul a CRing.zero) =
      CRing.add (CRing.mul a CRing.zero) CRing.zero := by
    rw [← CRing.left_distrib, CRing.zero_add, radd_zero]
  exact radd_left_cancel h

theorem rzero_mul (a : R) : CRing.mul CRing.zero a = CRing.zero := by
  rw [CRing.mul_comm, rmul_zero]

theorem rneg_unique {a b : R} (h : CRing.add a b = CRing.zero) : b = CRing.neg a := by
  have h1 : CRing.add a b = CRing.add a (CRing.neg a) := by rw [h, radd_right_neg]
  exact radd_left_cancel h1

theorem rneg_zero : CRing.neg (CRing.zero : R) = CRing.zero := by
  symm; exact rneg_unique (CRing.zero_add CRing.zero)

theorem rneg_neg (a : R) : CRing.neg (CRing.neg a) = a := by
  symm; exact rneg_unique (CRing.add_left_neg a)

theorem rneg_add (a b : R) :
    CRing.neg (CRing.add a b) = CRing.add (CRing.neg a) (CRing.neg b) := by
  symm
  apply rneg_unique
  calc
    CRing.add (CRing.add a b) (CRing.add (CRing.neg a) (CRing.neg b))
        = CRing.add a (CRing.add b (CRing.add (CRing.neg a) (CRing.neg b))) := CRing.add_assoc _ _ _
    _ = CRing.add a (CRing.add (CRing.neg a) (CRing.add b (CRing.neg b))) := by
        rw [← CRing.add_assoc b, CRing.add_comm b (CRing.neg a), CRing.add_assoc]
    _ = CRing.add a (CRing.add (CRing.neg a) CRing.zero) := by rw [radd_right_neg]
    _ = CRing.add a (CRing.neg a) := by rw [radd_zero]
    _ = CRing.zero := radd_right_neg a

theorem rmul_neg (a b : R) : CRing.mul a (CRing.neg b) = CRing.neg (CRing.mul a b) := by
  apply rneg_unique
  rw [← CRing.left_distrib, radd_right_neg, rmul_zero]

theorem rneg_mul (a b : R) : CRing.mul (CRing.neg a) b = CRing.neg (CRing.mul a b) := by
  rw [CRing.mul_comm, rmul_neg, CRing.mul_comm]

theorem rsub_self (a : R) : rsub a a = CRing.zero := radd_right_neg a

theorem radd_sub_cancel (a b : R) : rsub (CRing.add a b) b = a := by
  unfold rsub
  rw [CRing.add_assoc, radd_right_neg, radd_zero]

theorem rsub_add_cancel (a b : R) : CRing.add (rsub a b) b = a := by
  unfold rsub
  rw [CRing.add_assoc, CRing.add_left_neg, radd_zero]

theorem rpow_add (a : R) (m k : Nat) : rpow a (m + k) = CRing.mul (rpow a m) (rpow a k) := by
  induction k with
  | zero => simp [rpow, rmul_one]
  | succ k ih =>
    rw [Nat.add_succ, rpow, ih, rpow, CRing.mul_assoc]

theorem rpow_mul (a : R) (m k : Nat) : rpow a (m * k) = rpow (rpow a m) k := by
  induction k with
  | zero => simp [rpow]
  | succ k ih =>
    rw [Nat.mul_succ, rpow_add, ih, rpow]

theorem rpow_one (a : R) : rpow a 1 = a := by
  simp [rpow, CRing.one_mul]

theorem rpow_mod {a : R} {n : Nat} (ha : rpow a n = CRing.one) (m : Nat) :
    rpow a (m % n) = rpow a m := by
  have hdiv : n * (m / n) + m % n = m := Nat.div_add_mod m n
  have h1 : rpow a (n * (m / n)) = CRing.one := by
    rw [rpow_mul, ha]
    clear hdiv
    induction (m / n) with
    | zero => rfl
    | succ k ih => rw [rpow, ih, CRing.one_mul]
  conv => rhs; rw [← hdiv]
  rw [rpow_add, h1, CRing.one_mul]

/-! ### Finite Sums over `Fin n` -/

def finSum : {n : Nat} → (Fin n → R) → R
  | 0, _ => CRing.zero
  | _ + 1, f => CRing.add (finSum (fun i => f i.castSucc)) (f (Fin.last _))

theorem finSum_congr {n : Nat} {f g : Fin n → R} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (CRing.zero : R)) = CRing.zero := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, CRing.zero_add]

theorem finSum_add {n : Nat} (f g : Fin n → R) :
    finSum (fun i => CRing.add (f i) (g i)) = CRing.add (finSum f) (finSum g) := by
  induction n with
  | zero => simp [finSum, CRing.zero_add]
  | succ n ih =>
    simp only [finSum, ih]
    calc
      CRing.add (CRing.add (finSum (fun i => f i.castSucc)) (finSum (fun i => g i.castSucc)))
                (CRing.add (f (Fin.last n)) (g (Fin.last n)))
          = CRing.add (finSum (fun i => f i.castSucc))
                      (CRing.add (finSum (fun i => g i.castSucc))
                                 (CRing.add (f (Fin.last n)) (g (Fin.last n)))) :=
            CRing.add_assoc _ _ _
      _ = CRing.add (finSum (fun i => f i.castSucc))
                    (CRing.add (f (Fin.last n))
                               (CRing.add (finSum (fun i => g i.castSucc)) (g (Fin.last n)))) := by
          rw [← CRing.add_assoc (finSum (fun i => g i.castSucc)),
              CRing.add_comm (finSum (fun i => g i.castSucc)) (f (Fin.last n)),
              CRing.add_assoc]
      _ = CRing.add (CRing.add (finSum (fun i => f i.castSucc)) (f (Fin.last n)))
                    (CRing.add (finSum (fun i => g i.castSucc)) (g (Fin.last n))) :=
          (CRing.add_assoc _ _ _).symm

theorem finSum_neg {n : Nat} (f : Fin n → R) :
    finSum (fun i => CRing.neg (f i)) = CRing.neg (finSum f) := by
  induction n with
  | zero => simp [finSum, rneg_zero]
  | succ n ih => simp only [finSum, ih, rneg_add]

theorem finSum_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    CRing.mul c (finSum f) = finSum (fun i => CRing.mul c (f i)) := by
  induction n with
  | zero => simp [finSum, rmul_zero]
  | succ n ih =>
    simp only [finSum, CRing.left_distrib, ih]

theorem finSum_mul_right {n : Nat} (f : Fin n → R) (c : R) :
    CRing.mul (finSum f) c = finSum (fun i => CRing.mul (f i) c) := by
  rw [CRing.mul_comm, finSum_mul_left]
  exact finSum_congr (fun i => CRing.mul_comm c (f i))

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → R) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum, ih, ← finSum_add]

theorem castSucc_ne_last {n : Nat} (i : Fin n) : i.castSucc ≠ Fin.last n :=
  fun h => Nat.ne_of_lt i.isLt (congrArg Fin.val h)

theorem finSum_ite_eq {n : Nat} (j : Fin n) (a : R) :
    finSum (fun i : Fin n => if i = j then a else CRing.zero) = a := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [finSum]
    by_cases hj : j = Fin.last n
    · subst hj
      have h0 : finSum (fun i : Fin n => if i.castSucc = Fin.last n then a else CRing.zero) =
          finSum (fun _ : Fin n => (CRing.zero : R)) :=
        finSum_congr (fun i => by simp [castSucc_ne_last i])
      rw [h0, finSum_zero]
      simp [CRing.zero_add]
    · have hlt : j.val < n :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ j.isLt) (fun h => hj (Fin.ext h))
      let j' : Fin n := ⟨j.val, hlt⟩
      have hjeq : j'.castSucc = j := Fin.ext rfl
      have h1 : finSum (fun i : Fin n => if i.castSucc = j then a else CRing.zero) =
          finSum (fun i : Fin n => if i = j' then a else CRing.zero) := by
        apply finSum_congr; intro i
        by_cases hi : i = j'
        · subst hi; simp [hjeq]
        · have hne : i.castSucc ≠ j := fun h => hi (Fin.ext (by
            have hv : i.val = j.val := congrArg Fin.val h
            exact hv))
          simp [hne, hi]
      have hlast : (if Fin.last n = j then a else CRing.zero) = CRing.zero := by
        have hne : Fin.last n ≠ j := fun h => hj h.symm
        simp [hne]
      rw [h1, ih j', hlast, radd_zero]

theorem finSum_ite_eq' {n : Nat} (j : Fin n) (a : R) :
    finSum (fun i : Fin n => if j = i then a else CRing.zero) = a := by
  have h1 : finSum (fun i : Fin n => if j = i then a else CRing.zero) =
      finSum (fun i : Fin n => if i = j then a else CRing.zero) := by
    apply finSum_congr; intro i
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := fun heq => h heq.symm
      simp [h, h']
  rw [h1]
  exact finSum_ite_eq j a

theorem finSum_const (n : Nat) (a : R) :
    finSum (fun _ : Fin n => a) = CRing.mul (rnatCast n) a := by
  induction n with
  | zero => simp [finSum, rnatCast, rzero_mul]
  | succ n ih =>
    simp only [finSum, ih, rnatCast, rright_distrib, CRing.one_mul]

theorem finSum_update {n : Nat} (f : Fin n → R) (k : Fin n) (v : R) :
    finSum (fun i => if i = k then v else f i) = CRing.add (rsub (finSum f) (f k)) v := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k = Fin.last n
    · subst hk
      have h0 : finSum (fun i : Fin n => if i.castSucc = Fin.last n then v else f i.castSucc) =
          finSum (fun i : Fin n => f i.castSucc) :=
        finSum_congr (fun i => by simp [castSucc_ne_last i])
      rw [h0]
      simp [radd_sub_cancel]
    · have hlt : k.val < n :=
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) (fun h => hk (Fin.ext h))
      let k' : Fin n := ⟨k.val, hlt⟩
      have hkeq : k'.castSucc = k := Fin.ext rfl
      have h1 : finSum (fun i : Fin n => if i.castSucc = k then v else f i.castSucc) =
          finSum (fun i : Fin n => if i = k' then v else f i.castSucc) := by
        apply finSum_congr; intro i
        by_cases hi : i = k'
        · subst hi; simp [hkeq]
        · have hne : i.castSucc ≠ k := fun h => hi (Fin.ext (by
            have hv : i.val = k.val := congrArg Fin.val h
            exact hv))
          simp [hne, hi]
      have hlast : (if Fin.last n = k then v else f (Fin.last n)) = f (Fin.last n) := by
        have hne : Fin.last n ≠ k := fun h => hk h.symm
        simp [hne]
      rw [h1, ih (fun i => f i.castSucc) k', hkeq, hlast]
      unfold rsub
      calc
        CRing.add (CRing.add (CRing.add (finSum (fun i => f i.castSucc)) (CRing.neg (f k))) v)
                  (f (Fin.last n))
            = CRing.add (CRing.add (finSum (fun i => f i.castSucc)) (CRing.neg (f k)))
                        (CRing.add v (f (Fin.last n))) := CRing.add_assoc _ _ _
        _ = CRing.add (CRing.add (finSum (fun i => f i.castSucc)) (CRing.neg (f k)))
                      (CRing.add (f (Fin.last n)) v) := by rw [CRing.add_comm v]
        _ = CRing.add (CRing.add (CRing.add (finSum (fun i => f i.castSucc)) (CRing.neg (f k)))
                                 (f (Fin.last n))) v := (CRing.add_assoc _ _ _).symm
        _ = CRing.add (CRing.add (CRing.add (finSum (fun i => f i.castSucc)) (f (Fin.last n)))
                                 (CRing.neg (f k))) v := by
              rw [CRing.add_assoc (finSum (fun i => f i.castSucc)),
                  CRing.add_comm (CRing.neg (f k)) (f (Fin.last n)),
                  ← CRing.add_assoc]

def finSwap {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem finSwap_self {n : Nat} (a b i : Fin n) : finSwap a b (finSwap a b i) = i := by
  unfold finSwap
  by_cases h1 : i = a
  · subst h1
    by_cases hab : b = i
    · subst hab; simp
    · simp [hab]
  · by_cases h2 : i = b
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem finSum_swap {n : Nat} (a b : Fin n) (f : Fin n → R) :
    finSum (fun i => f (finSwap a b i)) = finSum f := by
  by_cases hab : a = b
  · subst hab
    apply finSum_congr
    intro i; unfold finSwap; by_cases h : i = a <;> simp [h]
  · let g : Fin n → R := fun i => if i = b then f a else f i
    have h1 : finSum (fun i => f (finSwap a b i)) = finSum (fun i => if i = a then f b else g i) := by
      apply finSum_congr; intro i
      unfold finSwap g
      by_cases hi : i = a
      · simp [hi]
      · by_cases hi2 : i = b
        · subst hi2; simp [hi]
        · simp [hi, hi2]
    rw [h1, finSum_update g a (f b)]
    have hg : g a = f a := by unfold g; simp [hab]
    have hsumg : finSum g = CRing.add (rsub (finSum f) (f b)) (f a) := finSum_update f b (f a)
    rw [hg, hsumg]
    unfold rsub
    rw [CRing.add_assoc (CRing.add (finSum f) (CRing.neg (f b))), radd_right_neg, radd_zero,
        CRing.add_assoc, CRing.add_left_neg, radd_zero]

theorem finSum_bij {n : Nat} (e eInv : Fin n → Fin n)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j) (f : Fin n → R) :
    finSum (fun i => f (e i)) = finSum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let k := e (Fin.last n)
    let e' : Fin (n + 1) → Fin (n + 1) := fun i => finSwap k (Fin.last n) (e i)
    let e'Inv : Fin (n + 1) → Fin (n + 1) := fun j => eInv (finSwap k (Fin.last n) j)
    have hl' : ∀ i, e'Inv (e' i) = i := fun i => by
      dsimp [e', e'Inv]; rw [finSwap_self, hl]
    have hr' : ∀ j, e' (e'Inv j) = j := fun j => by
      dsimp [e', e'Inv]; rw [hr, finSwap_self]
    have hlast : e' (Fin.last n) = Fin.last n := by
      dsimp [e', k, finSwap]; simp
    have hlastInv : e'Inv (Fin.last n) = Fin.last n := by
      have := congrArg e'Inv hlast; rw [hl'] at this; exact this.symm
    have hlt_e : ∀ i : Fin n, (e' i.castSucc).val < n := fun i => by
      have hne : e' i.castSucc ≠ Fin.last n := by
        intro h
        have h1 : i.castSucc = Fin.last n := by
          have := congrArg e'Inv h; rw [hl', hlastInv] at this; exact this
        exact castSucc_ne_last i h1
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (e' i.castSucc).isLt) (fun h => hne (Fin.ext h))
    have hlt_inv : ∀ j : Fin n, (e'Inv j.castSucc).val < n := fun j => by
      have hne : e'Inv j.castSucc ≠ Fin.last n := by
        intro h
        have h1 : j.castSucc = Fin.last n := by
          have := congrArg e' h; rw [hr', hlast] at this; exact this
        exact castSucc_ne_last j h1
      exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (e'Inv j.castSucc).isLt) (fun h => hne (Fin.ext h))
    let r : Fin n → Fin n := fun i => ⟨(e' i.castSucc).val, hlt_e i⟩
    let rInv : Fin n → Fin n := fun j => ⟨(e'Inv j.castSucc).val, hlt_inv j⟩
    have hrl : ∀ i : Fin n, rInv (r i) = i := fun i => Fin.ext (by
      have hcast : (r i).castSucc = e' i.castSucc := Fin.ext rfl
      show (e'Inv (r i).castSucc).val = i.val
      rw [hcast, hl']; rfl)
    have hrr : ∀ j : Fin n, r (rInv j) = j := fun j => Fin.ext (by
      have hcast : (rInv j).castSucc = e'Inv j.castSucc := Fin.ext rfl
      show (e' (rInv j).castSucc).val = j.val
      rw [hcast, hr']; rfl)
    let g : Fin (n + 1) → R := fun j => f (finSwap k (Fin.last n) j)
    have hstep1 : finSum (fun i => f (e i)) = finSum (fun i => g (e' i)) :=
      finSum_congr (fun i => by dsimp [g, e']; rw [finSwap_self])
    have hstep2 : finSum (fun i => g (e' i)) = finSum g := by
      simp only [finSum]
      have hcast_eq : finSum (fun i : Fin n => g (e' i.castSucc)) =
          finSum (fun i : Fin n => g (r i).castSucc) :=
        finSum_congr (fun i => by
          have : (r i).castSucc = e' i.castSucc := Fin.ext rfl
          rw [this])
      rw [hcast_eq, ih r rInv hrl hrr (fun j => g j.castSucc), hlast]
    rw [hstep1, hstep2]
    exact finSum_swap k (Fin.last n) f

end CRingLemmas

/-! ## Section 2: Modular Arithmetic, Cyclic Group Ring `R[C_n]`, and `CyclicNeutro R n` -/

section ModularFin

def addMod {n : Nat} (i j : Fin n) : Fin n :=
  ⟨(i.val + j.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro h; subst h; exact Fin.elim0 i))⟩

def subMod {n : Nat} (k i : Fin n) : Fin n :=
  ⟨(k.val + n - i.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro h; subst h; exact Fin.elim0 k))⟩

def negMod {n : Nat} (i : Fin n) : Fin n :=
  ⟨(n - i.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
    intro h; subst h; exact Fin.elim0 i))⟩

theorem subMod_subMod_cancel {n : Nat} (k i : Fin n) : subMod k (subMod k i) = i := by
  apply Fin.ext
  dsimp [subMod]
  have hi : i.val < n := i.isLt
  have hk : k.val < n := k.isLt
  by_cases h : i.val ≤ k.val
  · have h1 : (k.val + n - i.val) % n = k.val - i.val := by
      have : k.val + n - i.val = (k.val - i.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : k.val + n - (k.val - i.val) = i.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have h1 : (k.val + n - i.val) % n = k.val + n - i.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : k.val + n - (k.val + n - i.val) = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

theorem addMod_subMod_cancel {n : Nat} (k i : Fin n) : addMod (subMod k i) i = k := by
  apply Fin.ext
  dsimp [addMod, subMod]
  have hi : i.val < n := i.isLt
  have hk : k.val < n := k.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : k.val + n - i.val + i.val = k.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

theorem subMod_addMod_cancel {n : Nat} (k i : Fin n) : subMod (addMod k i) i = k := by
  apply Fin.ext
  dsimp [addMod, subMod]
  have hi : i.val < n := i.isLt
  have hk : k.val < n := k.isLt
  by_cases h : k.val + i.val < n
  · rw [Nat.mod_eq_of_lt h]
    have h1 : k.val + i.val + n - i.val = k.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hmod : (k.val + i.val) % n = k.val + i.val - n := by
      have : k.val + i.val = (k.val + i.val - n) + n := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h1 : k.val + i.val - n + n - i.val = k.val := by omega
    rw [h1, Nat.mod_eq_of_lt hk]

theorem subMod_eq_zero_iff {n : Nat} (hn : 0 < n) (k i : Fin n) :
    subMod k i = ⟨0, hn⟩ ↔ k = i := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    dsimp [subMod] at hv
    have hi : i.val < n := i.isLt
    have hk : k.val < n := k.isLt
    apply Fin.ext
    by_cases hle : i.val ≤ k.val
    · have h1 : (k.val + n - i.val) % n = k.val - i.val := by
        have : k.val + n - i.val = (k.val - i.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hv; omega
    · have h1 : (k.val + n - i.val) % n = k.val + n - i.val := Nat.mod_eq_of_lt (by omega)
      rw [h1] at hv; omega
  · intro h; subst h
    apply Fin.ext; dsimp [subMod]
    have : k.val + n - k.val = n := by omega
    rw [this, Nat.mod_self]

theorem subMod_zero {n : Nat} (hn : 0 < n) (k : Fin n) :
    subMod k ⟨0, hn⟩ = k := by
  apply Fin.ext; dsimp [subMod]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

theorem addMod_comm {n : Nat} (i j : Fin n) : addMod i j = addMod j i := by
  apply Fin.ext; dsimp [addMod]; rw [Nat.add_comm]

theorem addMod_subMod_eq {n : Nat} (k i j : Fin n) :
    subMod (subMod k i) j = subMod k (addMod i j) := by
  apply Fin.ext; dsimp [subMod, addMod]
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  have hk : k.val < n := k.isLt
  have hL : ((k.val + n - i.val) % n + n - j.val) % n = (k.val + 2 * n - i.val - j.val) % n := by
    by_cases h1 : i.val ≤ k.val
    · have hm : (k.val + n - i.val) % n = k.val - i.val := by
        have : k.val + n - i.val = (k.val - i.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      have : k.val + 2 * n - i.val - j.val = (k.val - i.val + n - j.val) + n := by omega
      rw [this, Nat.add_mod_right]
    · have hm : (k.val + n - i.val) % n = k.val + n - i.val := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have : k.val + n - i.val + n - j.val = k.val + 2 * n - i.val - j.val := by omega
      rw [this]
  rw [hL]
  by_cases h2 : i.val + j.val < n
  · rw [Nat.mod_eq_of_lt h2]
    have : k.val + 2 * n - i.val - j.val = (k.val + n - (i.val + j.val)) + n := by omega
    rw [this, Nat.add_mod_right]
  · have hm : (i.val + j.val) % n = i.val + j.val - n := by
      have : i.val + j.val = (i.val + j.val - n) + n := by omega
      conv => lhs; rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have : k.val + 2 * n - i.val - j.val = k.val + n - (i.val + j.val - n) := by omega
    rw [this]

end ModularFin

/-! ### Cyclic Group Ring `GroupRingCn R n` (for `n ≥ 1`) -/

structure GroupRingCn (R : Type u) (n : Nat) where
  coeff : Fin n → R

namespace GroupRingCn

variable {R : Type u} [CRing R]

omit [CRing R] in
theorem ext {n : Nat} {x y : GroupRingCn R n} (h : ∀ k, x.coeff k = y.coeff k) : x = y := by
  cases x; cases y; congr; funext k; exact h k

def zero (n : Nat) : GroupRingCn R n := ⟨fun _ => CRing.zero⟩
def one (n : Nat) : GroupRingCn R n := ⟨fun k => if k.val = 0 then CRing.one else CRing.zero⟩
def add {n : Nat} (x y : GroupRingCn R n) : GroupRingCn R n :=
  ⟨fun k => CRing.add (x.coeff k) (y.coeff k)⟩
def neg {n : Nat} (x : GroupRingCn R n) : GroupRingCn R n :=
  ⟨fun k => CRing.neg (x.coeff k)⟩
def mul {n : Nat} (x y : GroupRingCn R n) : GroupRingCn R n :=
  ⟨fun k => finSum (fun i : Fin n => CRing.mul (x.coeff i) (y.coeff (subMod k i)))⟩

theorem mul_comm {n : Nat} (x y : GroupRingCn R n) : mul x y = mul y x := by
  apply ext; intro k; dsimp [mul]
  have h1 := finSum_bij (fun i : Fin n => subMod k i) (fun i : Fin n => subMod k i)
    (fun i => subMod_subMod_cancel k i) (fun j => subMod_subMod_cancel k j)
    (fun i => CRing.mul (y.coeff i) (x.coeff (subMod k i)))
  rw [← h1]
  apply finSum_congr; intro i
  rw [subMod_subMod_cancel, CRing.mul_comm]

theorem mul_assoc {n : Nat} (x y z : GroupRingCn R n) :
    mul (mul x y) z = mul x (mul y z) := by
  apply ext; intro k; dsimp [mul]
  calc
    finSum (fun m => CRing.mul (finSum (fun i => CRing.mul (x.coeff i) (y.coeff (subMod m i))))
                               (z.coeff (subMod k m)))
        = finSum (fun m => finSum (fun i =>
            CRing.mul (CRing.mul (x.coeff i) (y.coeff (subMod m i))) (z.coeff (subMod k m)))) :=
          finSum_congr (fun m => finSum_mul_right _ _)
    _ = finSum (fun i => finSum (fun m =>
            CRing.mul (CRing.mul (x.coeff i) (y.coeff (subMod m i))) (z.coeff (subMod k m)))) :=
          finSum_comm _
    _ = finSum (fun i => finSum (fun j =>
            CRing.mul (x.coeff i) (CRing.mul (y.coeff j) (z.coeff (subMod (subMod k i) j))))) := by
          apply finSum_congr; intro i
          have hbij := finSum_bij (fun j : Fin n => addMod j i) (fun m : Fin n => subMod m i)
            (fun j => subMod_addMod_cancel j i) (fun m => addMod_subMod_cancel m i)
            (fun m => CRing.mul (CRing.mul (x.coeff i) (y.coeff (subMod m i))) (z.coeff (subMod k m)))
          rw [← hbij]
          apply finSum_congr; intro j
          rw [subMod_addMod_cancel, CRing.mul_assoc, addMod_comm j i, ← addMod_subMod_eq]
    _ = finSum (fun i => CRing.mul (x.coeff i)
          (finSum (fun j => CRing.mul (y.coeff j) (z.coeff (subMod (subMod k i) j))))) :=
          finSum_congr (fun i => (finSum_mul_left _ _).symm)

theorem one_mul {n : Nat} (x : GroupRingCn R n) : mul (one n) x = x := by
  apply ext; intro k; dsimp [mul, one]
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 k)
  have h1 : finSum (fun i : Fin n => CRing.mul (if i.val = 0 then CRing.one else CRing.zero)
                                               (x.coeff (subMod k i))) =
      finSum (fun i : Fin n => if i = ⟨0, hn⟩ then x.coeff k else CRing.zero) := by
    apply finSum_congr; intro i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp [CRing.one_mul, subMod_zero]
    · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [hi, hne, rzero_mul]
  rw [h1]
  exact finSum_ite_eq ⟨0, hn⟩ (x.coeff k)

theorem left_distrib {n : Nat} (x y z : GroupRingCn R n) :
    mul x (add y z) = add (mul x y) (mul x z) := by
  apply ext; intro k; dsimp [mul, add]
  rw [← finSum_add]
  exact finSum_congr (fun i => CRing.left_distrib _ _ _)

instance instCRing (n : Nat) : CRing (GroupRingCn R n) where
  zero := zero n
  one := one n
  add := add
  neg := neg
  mul := mul
  add_assoc := fun _ _ _ => ext (fun _ => CRing.add_assoc _ _ _)
  add_comm := fun _ _ => ext (fun _ => CRing.add_comm _ _)
  zero_add := fun _ => ext (fun _ => CRing.zero_add _)
  add_left_neg := fun _ => ext (fun _ => CRing.add_left_neg _)
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  left_distrib := left_distrib

end GroupRingCn

/-! ### The `n`-Cyclic Refined Neutrosophic Ring `R_n(I)` (`CyclicNeutro R n`) -/

structure CyclicNeutro (R : Type u) (n : Nat) where
  real : R
  indet : Fin n → R

namespace CyclicNeutro

variable {R : Type u} [CRing R]

omit [CRing R] in
theorem ext {n : Nat} {x y : CyclicNeutro R n}
    (hr : x.real = y.real) (hi : ∀ k, x.indet k = y.indet k) : x = y := by
  cases x; cases y; congr; funext k; exact hi k

def zero (n : Nat) : CyclicNeutro R n := ⟨CRing.zero, fun _ => CRing.zero⟩
def one (n : Nat) : CyclicNeutro R n := ⟨CRing.one, fun _ => CRing.zero⟩
def add {n : Nat} (x y : CyclicNeutro R n) : CyclicNeutro R n :=
  ⟨CRing.add x.real y.real, fun k => CRing.add (x.indet k) (y.indet k)⟩
def neg {n : Nat} (x : CyclicNeutro R n) : CyclicNeutro R n :=
  ⟨CRing.neg x.real, fun k => CRing.neg (x.indet k)⟩
def mul {n : Nat} (x y : CyclicNeutro R n) : CyclicNeutro R n :=
  ⟨CRing.mul x.real y.real, fun k =>
    CRing.add (CRing.add (CRing.mul x.real (y.indet k)) (CRing.mul (x.indet k) y.real))
              (finSum (fun i : Fin n => CRing.mul (x.indet i) (y.indet (subMod k i))))⟩

/-- Universal ring isomorphism `Φ : R_n(I) → R × R[C_n]`. -/
def splitReal {n : Nat} (x : CyclicNeutro R n) : R := x.real

def splitGrp {n : Nat} (x : CyclicNeutro R n) : GroupRingCn R n :=
  ⟨fun k => CRing.add (if k.val = 0 then x.real else CRing.zero) (x.indet k)⟩

def unsplit {n : Nat} (u : R) (g : GroupRingCn R n) : CyclicNeutro R n :=
  ⟨u, fun k => rsub (g.coeff k) (if k.val = 0 then u else CRing.zero)⟩

theorem unsplit_split {n : Nat} (x : CyclicNeutro R n) :
    unsplit (splitReal x) (splitGrp x) = x := by
  apply ext
  · rfl
  · intro k; dsimp [unsplit, splitReal, splitGrp]
    rw [CRing.add_comm, radd_sub_cancel]

theorem split_unsplit_real {n : Nat} (u : R) (g : GroupRingCn R n) :
    splitReal (unsplit u g) = u := rfl

theorem split_unsplit_grp {n : Nat} (u : R) (g : GroupRingCn R n) :
    splitGrp (unsplit u g) = g := by
  apply GroupRingCn.ext; intro k; dsimp [splitGrp, unsplit]
  rw [CRing.add_comm, rsub_add_cancel]

theorem split_inj {n : Nat} {x y : CyclicNeutro R n}
    (hr : splitReal x = splitReal y) (hg : splitGrp x = splitGrp y) : x = y := by
  rw [← unsplit_split x, ← unsplit_split y, hr, hg]

theorem splitGrp_add {n : Nat} (x y : CyclicNeutro R n) :
    splitGrp (add x y) = GroupRingCn.add (splitGrp x) (splitGrp y) := by
  apply GroupRingCn.ext; intro k; dsimp [splitGrp, add, GroupRingCn.add]
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceIte]
    calc
      CRing.add (CRing.add x.real y.real) (CRing.add (x.indet k) (y.indet k))
          = CRing.add x.real (CRing.add y.real (CRing.add (x.indet k) (y.indet k))) :=
            CRing.add_assoc _ _ _
      _ = CRing.add x.real (CRing.add (x.indet k) (CRing.add y.real (y.indet k))) := by
          rw [← CRing.add_assoc y.real, CRing.add_comm y.real (x.indet k), CRing.add_assoc]
      _ = CRing.add (CRing.add x.real (x.indet k)) (CRing.add y.real (y.indet k)) :=
          (CRing.add_assoc _ _ _).symm
  · simp only [hk, ↓reduceIte, CRing.zero_add]

theorem splitGrp_mul {n : Nat} (x y : CyclicNeutro R n) :
    splitGrp (mul x y) = GroupRingCn.mul (splitGrp x) (splitGrp y) := by
  apply GroupRingCn.ext; intro k; dsimp [splitGrp, mul, GroupRingCn.mul]
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 k)
  have hterm : ∀ i : Fin n,
      CRing.mul (CRing.add (if i.val = 0 then x.real else CRing.zero) (x.indet i))
                (CRing.add (if (subMod k i).val = 0 then y.real else CRing.zero)
                           (y.indet (subMod k i))) =
      CRing.add (CRing.add
                  (CRing.mul (if i.val = 0 then x.real else CRing.zero)
                             (if (subMod k i).val = 0 then y.real else CRing.zero))
                  (CRing.add (CRing.mul (if i.val = 0 then x.real else CRing.zero)
                                        (y.indet (subMod k i)))
                             (CRing.mul (x.indet i)
                                        (if (subMod k i).val = 0 then y.real else CRing.zero))))
                (CRing.mul (x.indet i) (y.indet (subMod k i))) := fun i => by
    rw [rright_distrib, CRing.left_distrib, CRing.left_distrib]
    rw [CRing.add_assoc (CRing.mul (if i.val = 0 then x.real else CRing.zero)
                                   (if (subMod k i).val = 0 then y.real else CRing.zero))]
    rw [← CRing.add_assoc (CRing.mul (if i.val = 0 then x.real else CRing.zero)
                                     (y.indet (subMod k i)))]
    rw [← CRing.add_assoc]
  rw [finSum_congr hterm, finSum_add, finSum_add, finSum_add]
  have h1 : finSum (fun i : Fin n =>
      CRing.mul (if i.val = 0 then x.real else CRing.zero)
                (if (subMod k i).val = 0 then y.real else CRing.zero)) =
      (if k.val = 0 then CRing.mul x.real y.real else CRing.zero) := by
    have h1' : finSum (fun i : Fin n =>
        CRing.mul (if i.val = 0 then x.real else CRing.zero)
                  (if (subMod k i).val = 0 then y.real else CRing.zero)) =
        finSum (fun i : Fin n =>
          if i = ⟨0, hn⟩ then (if k.val = 0 then CRing.mul x.real y.real else CRing.zero)
          else CRing.zero) := by
      apply finSum_congr; intro i
      by_cases hi : i = ⟨0, hn⟩
      · subst hi
        simp only [↓reduceIte, subMod_zero]
        by_cases hk : k.val = 0
        · simp [hk]
        · simp [hk, rmul_zero]
      · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi, hne, rzero_mul]
    rw [h1']
    exact finSum_ite_eq ⟨0, hn⟩ (if k.val = 0 then CRing.mul x.real y.real else CRing.zero)
  have h2 : finSum (fun i : Fin n =>
      CRing.mul (if i.val = 0 then x.real else CRing.zero) (y.indet (subMod k i))) =
      CRing.mul x.real (y.indet k) := by
    have h2' : finSum (fun i : Fin n =>
        CRing.mul (if i.val = 0 then x.real else CRing.zero) (y.indet (subMod k i))) =
        finSum (fun i : Fin n => if i = ⟨0, hn⟩ then CRing.mul x.real (y.indet k) else CRing.zero) := by
      apply finSum_congr; intro i
      by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp [subMod_zero]
      · have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi, hne, rzero_mul]
    rw [h2']
    exact finSum_ite_eq ⟨0, hn⟩ (CRing.mul x.real (y.indet k))
  have h3 : finSum (fun i : Fin n =>
      CRing.mul (x.indet i) (if (subMod k i).val = 0 then y.real else CRing.zero)) =
      CRing.mul (x.indet k) y.real := by
    have h3' : finSum (fun i : Fin n =>
        CRing.mul (x.indet i) (if (subMod k i).val = 0 then y.real else CRing.zero)) =
        finSum (fun i : Fin n => if i = k then CRing.mul (x.indet k) y.real else CRing.zero) := by
      apply finSum_congr; intro i
      by_cases hi : i = k
      · subst hi
        have hsub : (subMod i i).val = 0 := by
          have := (subMod_eq_zero_iff hn i i).mpr rfl
          exact congrArg Fin.val this
        simp [hsub]
      · have hsub : (subMod k i).val ≠ 0 := by
          intro h0
          have := (subMod_eq_zero_iff hn k i).mp (Fin.ext h0)
          exact hi this.symm
        simp [hi, hsub, rmul_zero]
    rw [h3']
    exact finSum_ite_eq k (CRing.mul (x.indet k) y.real)
  rw [h1, h2, h3]
  rw [CRing.add_assoc (if k.val = 0 then CRing.mul x.real y.real else CRing.zero)]

theorem splitGrp_one (n : Nat) : splitGrp (one n : CyclicNeutro R n) = GroupRingCn.one n := by
  apply GroupRingCn.ext; intro k; dsimp [splitGrp, one, GroupRingCn.one]
  rw [radd_zero]

instance instCRing (n : Nat) : CRing (CyclicNeutro R n) where
  zero := zero n
  one := one n
  add := add
  neg := neg
  mul := mul
  add_assoc := fun a b c => ext (CRing.add_assoc _ _ _) (fun k => CRing.add_assoc _ _ _)
  add_comm := fun a b => ext (CRing.add_comm _ _) (fun k => CRing.add_comm _ _)
  zero_add := fun a => ext (CRing.zero_add _) (fun k => CRing.zero_add _)
  add_left_neg := fun a => ext (CRing.add_left_neg _) (fun k => CRing.add_left_neg _)
  mul_assoc := fun a b c => by
    apply split_inj
    · exact CRing.mul_assoc a.real b.real c.real
    · rw [splitGrp_mul, splitGrp_mul, splitGrp_mul, splitGrp_mul]
      exact GroupRingCn.mul_assoc _ _ _
  mul_comm := fun a b => by
    apply split_inj
    · exact CRing.mul_comm a.real b.real
    · rw [splitGrp_mul, splitGrp_mul]
      exact GroupRingCn.mul_comm _ _
  one_mul := fun a => by
    apply split_inj
    · exact CRing.one_mul a.real
    · rw [splitGrp_mul, splitGrp_one]
      exact GroupRingCn.one_mul _
  left_distrib := fun a b c => by
    apply split_inj
    · exact CRing.left_distrib a.real b.real c.real
    · rw [splitGrp_mul, splitGrp_add, splitGrp_add, splitGrp_mul, splitGrp_mul]
      exact GroupRingCn.left_distrib _ _ _

/-- Base embedding `R ↪ R_n(I)` and indeterminacy units `I_k`. -/
def ofBase {n : Nat} (r : R) : CyclicNeutro R n := ⟨r, fun _ => CRing.zero⟩

def indetUnit {n : Nat} (k : Fin n) : CyclicNeutro R n :=
  ⟨CRing.zero, fun j => if j = k then CRing.one else CRing.zero⟩

def genIdx (n : Nat) (hn : 0 < n) : Fin n := ⟨1 % n, Nat.mod_lt 1 hn⟩

def genUnit (n : Nat) (hn : 0 < n) : CyclicNeutro R n := indetUnit (genIdx n hn)

theorem indetUnit_mul {n : Nat} (i j : Fin n) :
    CRing.mul (indetUnit i : CyclicNeutro R n) (indetUnit j) = indetUnit (addMod i j) := by
  apply ext
  · exact rzero_mul CRing.zero
  · intro k; dsimp [CRing.mul, mul, indetUnit]
    rw [rzero_mul, rmul_zero, CRing.zero_add, CRing.zero_add]
    have hsum : finSum (fun m : Fin n =>
        CRing.mul (if m = i then CRing.one else CRing.zero)
                  (if subMod k m = j then CRing.one else CRing.zero)) =
        finSum (fun m : Fin n =>
          if m = i then (if subMod k i = j then (CRing.one : R) else CRing.zero) else CRing.zero) := by
      apply finSum_congr; intro m
      by_cases hm : m = i
      · subst hm; simp [CRing.one_mul]
      · simp [hm, rzero_mul]
    rw [hsum, finSum_ite_eq]
    by_cases hk : k = addMod i j
    · subst hk
      have h1 : subMod (addMod i j) i = j := by rw [addMod_comm, subMod_addMod_cancel]
      simp [h1]
    · have h1 : subMod k i ≠ j := by
        intro heq
        have := addMod_subMod_cancel k i
        rw [heq, addMod_comm] at this
        exact hk this.symm
      simp [h1, hk]

theorem genUnit_rpow (n : Nat) (hn : 0 < n) (m : Nat) :
    rpow (genUnit n hn : CyclicNeutro R n) (m + 1) =
    indetUnit ⟨(m + 1) % n, Nat.mod_lt _ hn⟩ := by
  induction m with
  | zero =>
    rw [rpow_one]; rfl
  | succ m ih =>
    rw [rpow, ih, genUnit, indetUnit_mul]
    congr 1; apply Fin.ext; dsimp [addMod, genIdx]
    rw [← Nat.add_mod]

theorem exists_genUnit_rpow (n : Nat) (hn : 0 < n) (k : Fin n) :
    ∃ m : Nat, rpow (genUnit n hn : CyclicNeutro R n) (m + 1) = indetUnit k := by
  by_cases hk : k.val = 0
  · refine ⟨n - 1, ?_⟩
    rw [genUnit_rpow]
    congr 1; apply Fin.ext; dsimp
    have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
    rw [h1, Nat.mod_self, hk]
  · refine ⟨k.val - 1, ?_⟩
    rw [genUnit_rpow]
    congr 1; apply Fin.ext; dsimp
    have h1 : k.val - 1 + 1 = k.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk)
    rw [h1, Nat.mod_eq_of_lt k.isLt]

theorem ofBase_mul_indetUnit {n : Nat} (r : R) (k : Fin n) :
    CRing.mul (ofBase r : CyclicNeutro R n) (indetUnit k) =
    ⟨CRing.zero, fun j => if j = k then r else CRing.zero⟩ := by
  apply ext
  · exact rmul_zero r
  · intro j; dsimp [CRing.mul, mul, ofBase, indetUnit]
    rw [rzero_mul, radd_zero, finSum_congr (fun _ => rzero_mul _), finSum_zero, radd_zero]
    by_cases h : j = k
    · simp [h, rmul_one]
    · simp [h, rmul_zero]

theorem finSum_real {n m : Nat} (f : Fin m → CyclicNeutro R n) :
    (finSum f).real = finSum (fun i => (f i).real) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change CRing.add (finSum (fun i => f i.castSucc)).real (f (Fin.last m)).real =
      CRing.add (finSum (fun i => (f i.castSucc).real)) (f (Fin.last m)).real
    rw [ih]

theorem finSum_indet {n m : Nat} (f : Fin m → CyclicNeutro R n) (k : Fin n) :
    (finSum f).indet k = finSum (fun i => (f i).indet k) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change CRing.add ((finSum (fun i => f i.castSucc)).indet k) ((f (Fin.last m)).indet k) =
      CRing.add (finSum (fun i => (f i.castSucc).indet k)) ((f (Fin.last m)).indet k)
    rw [ih]

/-- Canonical decomposition `x = a_0 + ∑_k a_k I_k` in `R_n(I)`. -/
theorem canonical_decomp {n : Nat} (x : CyclicNeutro R n) :
    x = CRing.add (ofBase x.real)
          (finSum (fun k : Fin n => CRing.mul (ofBase (x.indet k)) (indetUnit k))) := by
  apply ext
  · change x.real = CRing.add x.real
      (finSum (fun k : Fin n => CRing.mul (ofBase (x.indet k)) (indetUnit k))).real
    rw [finSum_real]
    have h0 : finSum (fun k : Fin n => (CRing.mul (ofBase (x.indet k)) (indetUnit k)).real) =
        finSum (fun _ : Fin n => (CRing.zero : R)) :=
      finSum_congr (fun k => by rw [ofBase_mul_indetUnit])
    rw [h0, finSum_zero, radd_zero]
  · intro j
    change x.indet j = CRing.add CRing.zero
      ((finSum (fun k : Fin n => CRing.mul (ofBase (x.indet k)) (indetUnit k))).indet j)
    rw [CRing.zero_add, finSum_indet]
    have h1 : finSum (fun k : Fin n => (CRing.mul (ofBase (x.indet k)) (indetUnit k)).indet j) =
        finSum (fun k : Fin n => if k = j then x.indet j else CRing.zero) := by
      apply finSum_congr; intro k
      rw [ofBase_mul_indetUnit]
      show (if j = k then x.indet k else CRing.zero) = (if k = j then x.indet j else CRing.zero)
      by_cases h : k = j
      · subst h; simp
      · have h' : j ≠ k := fun heq => h heq.symm
        simp [h, h']
    rw [h1]
    exact (finSum_ite_eq j (x.indet j)).symm

end CyclicNeutro

/-! ## Section 3: Matrices, Linear Transformations, Cyclic AH-Maps, and Single-Shift Criterion -/

section LinearAlgebra

variable {R : Type u} [CRing R]

abbrev Vec (A : Type u) (p : Nat) := Fin p → A
abbrev Mat (A : Type u) (q p : Nat) := Fin q → Fin p → A

def vecZero {A : Type u} [CRing A] (p : Nat) : Vec A p := fun _ => CRing.zero
def vecAdd {A : Type u} [CRing A] {p : Nat} (x y : Vec A p) : Vec A p :=
  fun i => CRing.add (x i) (y i)
def vecSmul {A : Type u} [CRing A] {p : Nat} (c : A) (x : Vec A p) : Vec A p :=
  fun i => CRing.mul c (x i)
def stdBasis {A : Type u} [CRing A] {p : Nat} (j : Fin p) : Vec A p :=
  fun i => if i = j then CRing.one else CRing.zero

def vecFinSum {A : Type u} [CRing A] {m p : Nat} (v : Fin m → Vec A p) : Vec A p :=
  fun i => finSum (fun k => v k i)

theorem vec_decomp {A : Type u} [CRing A] {p : Nat} (x : Vec A p) :
    x = vecFinSum (fun j : Fin p => vecSmul (x j) (stdBasis j)) := by
  funext i
  dsimp [vecFinSum, vecSmul, stdBasis]
  have h1 : finSum (fun j : Fin p => CRing.mul (x j) (if i = j then CRing.one else CRing.zero)) =
      finSum (fun j : Fin p => if j = i then x i else CRing.zero) := by
    apply finSum_congr; intro j
    by_cases h : j = i
    · subst h; simp [rmul_one]
    · have h' : i ≠ j := fun heq => h heq.symm
      simp [h, h', rmul_zero]
  rw [h1, finSum_ite_eq]

def matAdd {A : Type u} [CRing A] {q p : Nat} (M N : Mat A q p) : Mat A q p :=
  fun i j => CRing.add (M i j) (N i j)

def matSmul {A : Type u} [CRing A] {q p : Nat} (c : A) (M : Mat A q p) : Mat A q p :=
  fun i j => CRing.mul c (M i j)

def matId {A : Type u} [CRing A] (p : Nat) : Mat A p p :=
  fun i j => if i = j then CRing.one else CRing.zero

def matVecMul {A : Type u} [CRing A] {q p : Nat} (M : Mat A q p) (x : Vec A p) : Vec A q :=
  fun i => finSum (fun j : Fin p => CRing.mul (M i j) (x j))

def matMul {A : Type u} [CRing A] {q r p : Nat} (M : Mat A q r) (N : Mat A r p) : Mat A q p :=
  fun i j => finSum (fun t : Fin r => CRing.mul (M i t) (N t j))

theorem matVecMul_add {A : Type u} [CRing A] {q p : Nat} (M : Mat A q p) (x y : Vec A p) :
    matVecMul M (vecAdd x y) = vecAdd (matVecMul M x) (matVecMul M y) := by
  funext i; dsimp [matVecMul, vecAdd]
  rw [← finSum_add]
  exact finSum_congr (fun j => CRing.left_distrib _ _ _)

theorem matVecMul_smul {A : Type u} [CRing A] {q p : Nat} (M : Mat A q p) (c : A) (x : Vec A p) :
    matVecMul M (vecSmul c x) = vecSmul c (matVecMul M x) := by
  funext i; dsimp [matVecMul, vecSmul]
  rw [finSum_mul_left]
  exact finSum_congr (fun j => by
    rw [← CRing.mul_assoc, CRing.mul_comm (M i j) c, CRing.mul_assoc])

theorem matVecMul_stdBasis {A : Type u} [CRing A] {q p : Nat} (M : Mat A q p) (j : Fin p) :
    matVecMul M (stdBasis j) = fun i => M i j := by
  funext i; dsimp [matVecMul, stdBasis]
  have h1 : finSum (fun k : Fin p => CRing.mul (M i k) (if k = j then CRing.one else CRing.zero)) =
      finSum (fun k : Fin p => if k = j then M i j else CRing.zero) := by
    apply finSum_congr; intro k
    by_cases hk : k = j
    · subst hk; simp [rmul_one]
    · simp [hk, rmul_zero]
  rw [h1, finSum_ite_eq]

theorem matVecMul_matMul {A : Type u} [CRing A] {q r p : Nat}
    (M : Mat A q r) (N : Mat A r p) (x : Vec A p) :
    matVecMul (matMul M N) x = matVecMul M (matVecMul N x) := by
  funext i; dsimp [matVecMul, matMul]
  calc
    finSum (fun j => CRing.mul (finSum (fun t => CRing.mul (M i t) (N t j))) (x j))
        = finSum (fun j => finSum (fun t => CRing.mul (CRing.mul (M i t) (N t j)) (x j))) :=
          finSum_congr (fun j => finSum_mul_right _ _)
    _ = finSum (fun t => finSum (fun j => CRing.mul (CRing.mul (M i t) (N t j)) (x j))) :=
          finSum_comm _
    _ = finSum (fun t => CRing.mul (M i t) (finSum (fun j => CRing.mul (N t j) (x j)))) :=
          finSum_congr (fun t => by
            rw [finSum_mul_left]
            exact finSum_congr (fun j => CRing.mul_assoc _ _ _))

theorem matVecMul_matId {A : Type u} [CRing A] {p : Nat} (x : Vec A p) :
    matVecMul (matId p) x = x := by
  funext i; dsimp [matVecMul, matId]
  have h1 : finSum (fun j : Fin p => CRing.mul (if i = j then CRing.one else CRing.zero) (x j)) =
      finSum (fun j : Fin p => if j = i then x i else CRing.zero) := by
    apply finSum_congr; intro j
    by_cases hj : j = i
    · subst hj; simp [CRing.one_mul]
    · have h' : i ≠ j := fun heq => hj heq.symm
      simp [hj, h', rzero_mul]
  rw [h1, finSum_ite_eq]

theorem matVecMul_matAdd {A : Type u} [CRing A] {q p : Nat}
    (M N : Mat A q p) (x : Vec A p) :
    matVecMul (matAdd M N) x = vecAdd (matVecMul M x) (matVecMul N x) := by
  funext i; dsimp [matVecMul, matAdd, vecAdd]
  rw [← finSum_add]
  exact finSum_congr (fun j => rright_distrib _ _ _)

theorem matVecMul_matSmul {A : Type u} [CRing A] {q p : Nat}
    (c : A) (M : Mat A q p) (x : Vec A p) :
    matVecMul (matSmul c M) x = vecSmul c (matVecMul M x) := by
  funext i; dsimp [matVecMul, matSmul, vecSmul]
  rw [finSum_mul_left]
  exact finSum_congr (fun j => CRing.mul_assoc _ _ _)

theorem matMul_assoc {A : Type u} [CRing A] {q r s p : Nat}
    (L : Mat A q r) (M : Mat A r s) (N : Mat A s p) :
    matMul (matMul L M) N = matMul L (matMul M N) := by
  funext i j; dsimp [matMul]
  calc
    finSum (fun t => CRing.mul (finSum (fun u => CRing.mul (L i u) (M u t))) (N t j))
        = finSum (fun t => finSum (fun u => CRing.mul (CRing.mul (L i u) (M u t)) (N t j))) :=
          finSum_congr (fun t => finSum_mul_right _ _)
    _ = finSum (fun u => finSum (fun t => CRing.mul (CRing.mul (L i u) (M u t)) (N t j))) :=
          finSum_comm _
    _ = finSum (fun u => CRing.mul (L i u) (finSum (fun t => CRing.mul (M u t) (N t j)))) :=
          finSum_congr (fun u => by
            rw [finSum_mul_left]
            exact finSum_congr (fun t => CRing.mul_assoc _ _ _))

theorem matId_mul {A : Type u} [CRing A] {q p : Nat} (M : Mat A q p) :
    matMul (matId q) M = M := by
  funext i j; dsimp [matMul, matId]
  have h1 : finSum (fun t : Fin q => CRing.mul (if i = t then CRing.one else CRing.zero) (M t j)) =
      finSum (fun t : Fin q => if t = i then M i j else CRing.zero) := by
    apply finSum_congr; intro t
    by_cases ht : t = i
    · subst ht; simp [CRing.one_mul]
    · have h' : i ≠ t := fun heq => ht heq.symm
      simp [ht, h', rzero_mul]
  rw [h1, finSum_ite_eq]

theorem matMul_id {A : Type u} [CRing A] {q p : Nat} (M : Mat A q p) :
    matMul M (matId p) = M := by
  funext i j; dsimp [matMul, matId]
  have h1 : finSum (fun t : Fin p => CRing.mul (M i t) (if t = j then CRing.one else CRing.zero)) =
      finSum (fun t : Fin p => if t = j then M i j else CRing.zero) := by
    apply finSum_congr; intro t
    by_cases ht : t = j
    · subst ht; simp [rmul_one]
    · simp [ht, rmul_zero]
  rw [h1, finSum_ite_eq]

/-! ### Classical, Strong, and Weak `n`-Cyclic Refined Neutrosophic Linear Transformations -/

structure LinearMap (A : Type u) [CRing A] (p q : Nat) where
  toFun : Vec A p → Vec A q
  map_add : ∀ x y, toFun (vecAdd x y) = vecAdd (toFun x) (toFun y)
  map_smul : ∀ (c : A) x, toFun (vecSmul c x) = vecSmul c (toFun x)

theorem LinearMap.ext {A : Type u} [CRing A] {p q : Nat} {f g : LinearMap A p q}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem LinearMap.map_zero {A : Type u} [CRing A] {p q : Nat} (f : LinearMap A p q) :
    f.toFun (vecZero p) = vecZero q := by
  have h : vecZero p = vecSmul (CRing.zero : A) (vecZero p) := by
    funext i; exact (rzero_mul CRing.zero).symm
  rw [h, f.map_smul]
  funext i; exact rzero_mul _

theorem LinearMap.map_vecFinSum {A : Type u} [CRing A] {m p q : Nat}
    (f : LinearMap A p q) (v : Fin m → Vec A p) :
    f.toFun (vecFinSum v) = vecFinSum (fun k => f.toFun (v k)) := by
  induction m with
  | zero =>
    change f.toFun (vecZero p) = vecZero q
    exact f.map_zero
  | succ m ih =>
    have hsplit : vecFinSum v = vecAdd (vecFinSum (fun k : Fin m => v k.castSucc)) (v (Fin.last m)) :=
      rfl
    rw [hsplit, f.map_add, ih (fun k => v k.castSucc)]
    rfl

abbrev ClassicalLinear (R : Type u) [CRing R] (p q : Nat) := LinearMap R p q
abbrev StrongCyclicLinear (R : Type u) [CRing R] (n p q : Nat) :=
  LinearMap (CyclicNeutro R n) p q

structure WeakCyclicLinear (R : Type u) [CRing R] (n p q : Nat) where
  toFun : Vec (CyclicNeutro R n) p → Vec (CyclicNeutro R n) q
  map_add : ∀ x y, toFun (vecAdd x y) = vecAdd (toFun x) (toFun y)
  map_rsmul : ∀ (r : R) x,
    toFun (vecSmul (CyclicNeutro.ofBase r) x) = vecSmul (CyclicNeutro.ofBase r) (toFun x)

theorem WeakCyclicLinear.map_zero {n p q : Nat} (T : WeakCyclicLinear R n p q) :
    T.toFun (vecZero p) = vecZero q := by
  have h : (vecZero p : Vec (CyclicNeutro R n) p) =
      vecSmul (CyclicNeutro.ofBase (CRing.zero : R)) (vecZero p) := by
    funext i; exact (rzero_mul (CRing.zero : CyclicNeutro R n)).symm
  rw [h, T.map_rsmul]
  funext i; exact rzero_mul _

theorem WeakCyclicLinear.map_vecFinSum {m n p q : Nat}
    (T : WeakCyclicLinear R n p q) (v : Fin m → Vec (CyclicNeutro R n) p) :
    T.toFun (vecFinSum v) = vecFinSum (fun k => T.toFun (v k)) := by
  induction m with
  | zero =>
    change T.toFun (vecZero p) = vecZero q
    exact T.map_zero
  | succ m ih =>
    have hsplit : vecFinSum v = vecAdd (vecFinSum (fun k : Fin m => v k.castSucc)) (v (Fin.last m)) :=
      rfl
    rw [hsplit, T.map_add, ih (fun k => v k.castSucc)]
    rfl

/-! ### Theorem 1: Exact Bijection Between `M_{q×p}(R_n(I))` and `StrongCyclicLinear R n p q` -/

def matToLinear {A : Type u} [CRing A] {q p : Nat} (M : Mat A q p) : LinearMap A p q where
  toFun := matVecMul M
  map_add := matVecMul_add M
  map_smul := matVecMul_smul M

def linearToMat {A : Type u} [CRing A] {p q : Nat} (T : LinearMap A p q) : Mat A q p :=
  fun i j => T.toFun (stdBasis j) i

def compLinear {A : Type u} [CRing A] {p r q : Nat}
    (T : LinearMap A r q) (S : LinearMap A p r) : LinearMap A p q where
  toFun := fun x => T.toFun (S.toFun x)
  map_add := fun x y => by rw [S.map_add, T.map_add]
  map_smul := fun c x => by rw [S.map_smul, T.map_smul]

def idLinear {A : Type u} [CRing A] (p : Nat) : LinearMap A p p where
  toFun := fun x => x
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def addLinear {A : Type u} [CRing A] {p q : Nat}
    (T S : LinearMap A p q) : LinearMap A p q where
  toFun := fun x => vecAdd (T.toFun x) (S.toFun x)
  map_add := fun x y => by
    rw [T.map_add, S.map_add]
    funext i; dsimp [vecAdd]
    calc
      CRing.add (CRing.add (T.toFun x i) (T.toFun y i)) (CRing.add (S.toFun x i) (S.toFun y i))
          = CRing.add (T.toFun x i) (CRing.add (T.toFun y i) (CRing.add (S.toFun x i) (S.toFun y i))) :=
            CRing.add_assoc _ _ _
      _ = CRing.add (T.toFun x i) (CRing.add (S.toFun x i) (CRing.add (T.toFun y i) (S.toFun y i))) := by
            rw [← CRing.add_assoc (T.toFun y i), CRing.add_comm (T.toFun y i) (S.toFun x i),
                CRing.add_assoc]
      _ = CRing.add (CRing.add (T.toFun x i) (S.toFun x i)) (CRing.add (T.toFun y i) (S.toFun y i)) :=
            (CRing.add_assoc _ _ _).symm
  map_smul := fun c x => by
    rw [T.map_smul, S.map_smul]
    funext i; exact (CRing.left_distrib c _ _).symm

def smulLinear {A : Type u} [CRing A] {p q : Nat}
    (c : A) (T : LinearMap A p q) : LinearMap A p q where
  toFun := fun x => vecSmul c (T.toFun x)
  map_add := fun x y => by
    rw [T.map_add]; funext i; exact CRing.left_distrib c _ _
  map_smul := fun d x => by
    rw [T.map_smul]; funext i; dsimp [vecSmul]
    rw [← CRing.mul_assoc, CRing.mul_comm c d, CRing.mul_assoc]

theorem linearToMat_matToLinear {A : Type u} [CRing A] {q p : Nat} (M : Mat A q p) :
    linearToMat (matToLinear M) = M := by
  funext i j; dsimp [linearToMat, matToLinear]
  exact congrFun (matVecMul_stdBasis M j) i

theorem matToLinear_linearToMat {A : Type u} [CRing A] {p q : Nat} (T : LinearMap A p q) :
    matToLinear (linearToMat T) = T := by
  apply LinearMap.ext; intro x
  conv => rhs; rw [vec_decomp x]
  rw [T.map_vecFinSum]
  funext i; dsimp [matToLinear, matVecMul, linearToMat, vecFinSum]
  apply finSum_congr; intro j
  rw [T.map_smul]
  exact CRing.mul_comm _ _

theorem matToLinear_mul {A : Type u} [CRing A] {q r p : Nat}
    (M : Mat A q r) (N : Mat A r p) :
    matToLinear (matMul M N) = compLinear (matToLinear M) (matToLinear N) := by
  apply LinearMap.ext; intro x
  exact matVecMul_matMul M N x

theorem matToLinear_id {A : Type u} [CRing A] (p : Nat) :
    matToLinear (matId p : Mat A p p) = idLinear p := by
  apply LinearMap.ext; intro x
  exact matVecMul_matId x

theorem matToLinear_add {A : Type u} [CRing A] {q p : Nat} (M N : Mat A q p) :
    matToLinear (matAdd M N) = addLinear (matToLinear M) (matToLinear N) := by
  apply LinearMap.ext; intro x
  exact matVecMul_matAdd M N x

theorem matToLinear_smul {A : Type u} [CRing A] {q p : Nat} (c : A) (M : Mat A q p) :
    matToLinear (matSmul c M) = smulLinear c (matToLinear M) := by
  apply LinearMap.ext; intro x
  exact matVecMul_matSmul c M x

/-! ### Theorem 2: Cyclic AH-Linear Transformations = Strong `n`-Cyclic Linear Transformations -/

def matToComponents {n q p : Nat} (M : Mat (CyclicNeutro R n) q p) :
    Mat R q p × (Fin n → Mat R q p) :=
  (fun i j => (M i j).real, fun k i j => (M i j).indet k)

def componentsToMat {n q p : Nat} (A0 : Mat R q p) (Aind : Fin n → Mat R q p) :
    Mat (CyclicNeutro R n) q p :=
  fun i j => ⟨A0 i j, fun k => Aind k i j⟩

omit [CRing R] in
theorem componentsToMat_matToComponents {n q p : Nat} (M : Mat (CyclicNeutro R n) q p) :
    componentsToMat (matToComponents M).1 (matToComponents M).2 = M := by
  funext i j; exact CyclicNeutro.ext rfl (fun _ => rfl)

omit [CRing R] in
theorem matToComponents_componentsToMat {n q p : Nat}
    (A0 : Mat R q p) (Aind : Fin n → Mat R q p) :
    matToComponents (componentsToMat A0 Aind) = (A0, Aind) := rfl

def vecReal {n p : Nat} (x : Vec (CyclicNeutro R n) p) : Vec R p :=
  fun j => (x j).real

def vecIndet {n p : Nat} (x : Vec (CyclicNeutro R n) p) (k : Fin n) : Vec R p :=
  fun j => (x j).indet k

/--
  The `n`-cyclic AH-linear transformation `ℒ(f₀, f₁, ..., fₙ)` associated to an `(n+1)`-tuple
  of classical `R`-linear transformations `f₀, f_ind : R^p → R^q`, acting by cyclic convolution:
    `(ℒ(f₀, f_ind)(v))_real = f₀(v_real)`
    `(ℒ(f₀, f_ind)(v))_k    = f₀(v_k) + f_k(v_real) + ∑_m f_m(v_{k-m})`.
-/
def cyclicAHFun {n p q : Nat}
    (f0 : ClassicalLinear R p q) (find : Fin n → ClassicalLinear R p q)
    (x : Vec (CyclicNeutro R n) p) : Vec (CyclicNeutro R n) q :=
  fun i =>
    ⟨f0.toFun (vecReal x) i,
     fun k =>
       CRing.add (CRing.add (f0.toFun (vecIndet x k) i) ((find k).toFun (vecReal x) i))
                 (finSum (fun m : Fin n => (find m).toFun (vecIndet x (subMod k m)) i))⟩

theorem cyclicAHFun_eq_matVecMul {n q p : Nat}
    (A0 : Mat R q p) (Aind : Fin n → Mat R q p) (x : Vec (CyclicNeutro R n) p) :
    cyclicAHFun (matToLinear A0) (fun k => matToLinear (Aind k)) x =
    matVecMul (componentsToMat A0 Aind) x := by
  funext i
  apply CyclicNeutro.ext
  · dsimp [cyclicAHFun, matToLinear, matVecMul, componentsToMat, vecReal]
    rw [CyclicNeutro.finSum_real]
    rfl
  · intro k
    dsimp [cyclicAHFun, matToLinear, matVecMul, componentsToMat, vecReal, vecIndet]
    rw [CyclicNeutro.finSum_indet]
    change CRing.add (CRing.add (finSum (fun j => CRing.mul (A0 i j) ((x j).indet k)))
                                (finSum (fun j => CRing.mul (Aind k i j) (x j).real)))
                     (finSum (fun m => finSum (fun j => CRing.mul (Aind m i j) ((x j).indet (subMod k m))))) =
           finSum (fun j =>
             CRing.add (CRing.add (CRing.mul (A0 i j) ((x j).indet k))
                                  (CRing.mul (Aind k i j) (x j).real))
                       (finSum (fun m => CRing.mul (Aind m i j) ((x j).indet (subMod k m)))))
    rw [finSum_comm (fun m j => CRing.mul (Aind m i j) ((x j).indet (subMod k m)))]
    rw [← finSum_add, ← finSum_add]

theorem cyclicAHFun_eq_matVecMul_linear {n p q : Nat}
    (f0 : ClassicalLinear R p q) (find : Fin n → ClassicalLinear R p q)
    (v : Vec (CyclicNeutro R n) p) :
    cyclicAHFun f0 find v =
    matVecMul (componentsToMat (linearToMat f0) (fun k => linearToMat (find k))) v := by
  have hf0 : f0 = matToLinear (linearToMat f0) := (matToLinear_linearToMat f0).symm
  have hfi : find = fun k => matToLinear (linearToMat (find k)) := by
    funext k; exact (matToLinear_linearToMat (find k)).symm
  conv => lhs; rw [hf0, hfi]
  exact cyclicAHFun_eq_matVecMul (linearToMat f0) (fun k => linearToMat (find k)) v

def cyclicAHLinear {n p q : Nat}
    (f0 : ClassicalLinear R p q) (find : Fin n → ClassicalLinear R p q) :
    StrongCyclicLinear R n p q where
  toFun := cyclicAHFun f0 find
  map_add := fun x y => by
    rw [cyclicAHFun_eq_matVecMul_linear, cyclicAHFun_eq_matVecMul_linear,
        cyclicAHFun_eq_matVecMul_linear]
    exact matVecMul_add _ x y
  map_smul := fun c x => by
    rw [cyclicAHFun_eq_matVecMul_linear, cyclicAHFun_eq_matVecMul_linear]
    exact matVecMul_smul _ c x

/-- Every `n`-cyclic matrix `M = A₀ + ∑ A_k I_k` is represented by `cyclicAHLinear`. -/
theorem matToLinear_eq_cyclicAH {n q p : Nat} (M : Mat (CyclicNeutro R n) q p) :
    matToLinear M =
    cyclicAHLinear (matToLinear (matToComponents M).1)
                   (fun k => matToLinear ((matToComponents M).2 k)) := by
  apply LinearMap.ext; intro x
  show matVecMul M x =
    cyclicAHFun (matToLinear (matToComponents M).1)
                (fun k => matToLinear ((matToComponents M).2 k)) x
  rw [cyclicAHFun_eq_matVecMul, componentsToMat_matToComponents]

/-- Every strong `n`-cyclic linear transformation is uniquely of the form `cyclicAHLinear f₀ f_ind`. -/
theorem strongLinear_eq_cyclicAH_unique {n p q : Nat} (T : StrongCyclicLinear R n p q) :
    ∃ pair : ClassicalLinear R p q × (Fin n → ClassicalLinear R p q),
      T = cyclicAHLinear pair.1 pair.2 ∧
      ∀ pair' : ClassicalLinear R p q × (Fin n → ClassicalLinear R p q),
        T = cyclicAHLinear pair'.1 pair'.2 → pair' = pair := by
  let M := linearToMat T
  refine ⟨(matToLinear (matToComponents M).1, fun k => matToLinear ((matToComponents M).2 k)), ?_, ?_⟩
  · rw [← matToLinear_eq_cyclicAH M, matToLinear_linearToMat T]
  · intro ⟨g0, gind⟩ hT
    have hMat : M = componentsToMat (linearToMat g0) (fun k => linearToMat (gind k)) := by
      dsimp [M]
      rw [hT]
      have h1 : cyclicAHLinear g0 gind =
          matToLinear (componentsToMat (linearToMat g0) (fun k => linearToMat (gind k))) := by
        apply LinearMap.ext; intro x
        exact cyclicAHFun_eq_matVecMul_linear g0 gind x
      rw [h1, linearToMat_matToLinear]
    have hComp := congrArg matToComponents hMat
    rw [matToComponents_componentsToMat] at hComp
    have h1 : (matToComponents M).1 = linearToMat g0 := congrArg Prod.fst hComp
    have h2 : (matToComponents M).2 = fun k => linearToMat (gind k) := congrArg Prod.snd hComp
    apply Prod.ext
    · dsimp; rw [h1, matToLinear_linearToMat]
    · funext k; dsimp; rw [congrFun h2 k, matToLinear_linearToMat]

/-! ### Theorem 3: Single-Shift Commutation Criterion for Weak Linear Transformations -/

def shiftOp {n p : Nat} (hn : 0 < n) (x : Vec (CyclicNeutro R n) p) :
    Vec (CyclicNeutro R n) p :=
  vecSmul (CyclicNeutro.genUnit n hn) x

theorem weak_commutes_rpow_shift {n p q : Nat} (hn : 0 < n)
    (T : WeakCyclicLinear R n p q)
    (hshift : ∀ x, T.toFun (shiftOp hn x) = shiftOp hn (T.toFun x))
    (m : Nat) (x : Vec (CyclicNeutro R n) p) :
    T.toFun (vecSmul (rpow (CyclicNeutro.genUnit n hn) (m + 1)) x) =
    vecSmul (rpow (CyclicNeutro.genUnit n hn) (m + 1)) (T.toFun x) := by
  induction m with
  | zero =>
    rw [rpow_one]
    exact hshift x
  | succ m ih =>
    rw [rpow]
    have hassoc : ∀ (a b : CyclicNeutro R n) (v : Vec (CyclicNeutro R n) p),
        vecSmul (CRing.mul a b) v = vecSmul b (vecSmul a v) := fun a b v => by
      funext i; dsimp [vecSmul]; rw [CRing.mul_comm a b, CRing.mul_assoc]
    have hassocQ : ∀ (a b : CyclicNeutro R n) (v : Vec (CyclicNeutro R n) q),
        vecSmul (CRing.mul a b) v = vecSmul b (vecSmul a v) := fun a b v => by
      funext i; dsimp [vecSmul]; rw [CRing.mul_comm a b, CRing.mul_assoc]
    rw [hassoc]
    show T.toFun (shiftOp hn (vecSmul (rpow (CyclicNeutro.genUnit n hn) (m + 1)) x)) = _
    rw [hshift, ih]
    exact (hassocQ _ _ _).symm

/--
  Single-Shift Commutation Criterion:
  A weak (`R`-linear) map `T : (R_n(I))^p → (R_n(I))^q` is a strong `n`-cyclic refined
  neutrosophic linear transformation (and therefore uniquely represented by a `q × p`
  `n`-cyclic refined neutrosophic matrix) if and only if `T` commutes with the single
  cyclic shift operator `S_1(x) = I_1 · x`.
-/
theorem weak_is_strong_iff_commutes_shift {n p q : Nat} (hn : 0 < n)
    (T : WeakCyclicLinear R n p q) :
    (∃ M : Mat (CyclicNeutro R n) q p, ∀ x, T.toFun x = matVecMul M x) ↔
    (∀ x, T.toFun (shiftOp hn x) = shiftOp hn (T.toFun x)) := by
  constructor
  · rintro ⟨M, hM⟩ x
    rw [hM, hM]
    exact matVecMul_smul M (CyclicNeutro.genUnit n hn) x
  · intro hshift
    have hStrong : ∀ (c : CyclicNeutro R n) (x : Vec (CyclicNeutro R n) p),
        T.toFun (vecSmul c x) = vecSmul c (T.toFun x) := by
      intro c x
      conv => lhs; rw [CyclicNeutro.canonical_decomp c]
      conv => rhs; rw [CyclicNeutro.canonical_decomp c]
      have hvecAdd : ∀ (a b : CyclicNeutro R n) {r : Nat} (v : Vec (CyclicNeutro R n) r),
          vecSmul (CRing.add a b) v = vecAdd (vecSmul a v) (vecSmul b v) := fun a b _ v => by
        funext i; exact rright_distrib a b (v i)
      have hvecSum : ∀ (f : Fin n → CyclicNeutro R n) {r : Nat} (v : Vec (CyclicNeutro R n) r),
          vecSmul (finSum f) v = vecFinSum (fun k => vecSmul (f k) v) := fun f _ v => by
        funext i; dsimp [vecSmul, vecFinSum]; exact finSum_mul_right f (v i)
      rw [hvecAdd, T.map_add, T.map_rsmul, hvecSum, T.map_vecFinSum, hvecAdd, hvecSum]
      congr 1
      funext i; dsimp [vecFinSum]
      apply finSum_congr; intro k
      have hTerm : vecSmul (CRing.mul (CyclicNeutro.ofBase (c.indet k)) (CyclicNeutro.indetUnit k)) x =
          vecSmul (CyclicNeutro.ofBase (c.indet k)) (vecSmul (CyclicNeutro.indetUnit k) x) := by
        funext j; exact CRing.mul_assoc _ _ _
      have hTermQ : vecSmul (CRing.mul (CyclicNeutro.ofBase (c.indet k)) (CyclicNeutro.indetUnit k)) (T.toFun x) =
          vecSmul (CyclicNeutro.ofBase (c.indet k)) (vecSmul (CyclicNeutro.indetUnit k) (T.toFun x)) := by
        funext j; exact CRing.mul_assoc _ _ _
      obtain ⟨m, hm⟩ := CyclicNeutro.exists_genUnit_rpow (R := R) n hn k
      have hInd : T.toFun (vecSmul (CyclicNeutro.indetUnit k) x) =
          vecSmul (CyclicNeutro.indetUnit k) (T.toFun x) := by
        rw [← hm]; exact weak_commutes_rpow_shift hn T hshift m x
      have hEq : T.toFun (vecSmul (CRing.mul (CyclicNeutro.ofBase (c.indet k)) (CyclicNeutro.indetUnit k)) x) =
          vecSmul (CRing.mul (CyclicNeutro.ofBase (c.indet k)) (CyclicNeutro.indetUnit k)) (T.toFun x) := by
        rw [hTerm, T.map_rsmul, hInd, ← hTermQ]
      exact congrFun hEq i
    let S : StrongCyclicLinear R n p q :=
      { toFun := T.toFun, map_add := T.map_add, map_smul := hStrong }
    refine ⟨linearToMat S, fun x => ?_⟩
    have h := congrArg LinearMap.toFun (matToLinear_linearToMat S)
    exact (congrFun h x).symm

/-! ### Theorem 4: Obstruction Theorem for Naive Componentwise AH-Maps -/

def naiveCompAH {n p q : Nat}
    (f0 : ClassicalLinear R p q) (find : Fin n → ClassicalLinear R p q)
    (x : Vec (CyclicNeutro R n) p) : Vec (CyclicNeutro R n) q :=
  fun i => ⟨f0.toFun (vecReal x) i, fun k => (find k).toFun (vecIndet x k) i⟩

/--
  Obstruction Theorem:
  A naive componentwise AH-map `v_0 + ∑ v_k I_k ↦ f_0(v_0) + ∑ f_k(v_k) I_k` is
  `R_n(I)`-linear if and only if all component maps are identical (`f_k = f_0` for all `k`).
-/
theorem naiveCompAH_strong_iff {n p q : Nat}
    (f0 : ClassicalLinear R p q) (find : Fin n → ClassicalLinear R p q) :
    (∀ (c : CyclicNeutro R n) (x : Vec (CyclicNeutro R n) p),
      naiveCompAH f0 find (vecSmul c x) = vecSmul c (naiveCompAH f0 find x)) ↔
    (∀ k : Fin n, find k = f0) := by
  constructor
  · intro hlin k
    apply LinearMap.ext; intro v
    let x : Vec (CyclicNeutro R n) p := fun j => CyclicNeutro.ofBase (v j)
    have h := hlin (CyclicNeutro.indetUnit k) x
    funext i
    have hi := congrArg (fun a => a.indet k) (congrFun h i)
    dsimp [naiveCompAH, vecSmul, vecIndet, vecReal] at hi
    have hL : vecIndet (vecSmul (CyclicNeutro.indetUnit k) x) k = v := by
      funext j
      dsimp [vecIndet, vecSmul]
      rw [CRing.mul_comm, CyclicNeutro.ofBase_mul_indetUnit]
      simp
    have hR : (CRing.mul (CyclicNeutro.indetUnit k)
                { real := f0.toFun (vecReal x) i
                  indet := fun m => (find m).toFun (vecIndet x m) i }).indet k =
              f0.toFun v i := by
      have hzero : ∀ m : Fin n, (find m).toFun (vecIndet x m) i = CRing.zero := fun m => by
        have hxi : vecIndet x m = vecZero p := rfl
        rw [hxi]; exact congrFun (find m).map_zero i
      have hvec : ({ real := f0.toFun (vecReal x) i,
                     indet := fun m => (find m).toFun (vecIndet x m) i } : CyclicNeutro R n) =
                  CyclicNeutro.ofBase (f0.toFun v i) := by
        apply CyclicNeutro.ext
        · rfl
        · intro m; exact hzero m
      rw [hvec, CRing.mul_comm, CyclicNeutro.ofBase_mul_indetUnit]
      simp
    rw [hL] at hi
    rw [hi, hR]
  · intro hall c x
    let zMap : ClassicalLinear R p q :=
      { toFun := fun _ => vecZero q
        map_add := fun _ _ => by funext _; exact (CRing.zero_add _).symm
        map_smul := fun _ _ => by funext _; exact (rmul_zero _).symm }
    have hEq : ∀ y, naiveCompAH f0 find y = cyclicAHFun f0 (fun _ => zMap) y := by
      intro y; funext i
      apply CyclicNeutro.ext
      · rfl
      · intro k; dsimp [naiveCompAH, cyclicAHFun, zMap, vecZero]
        rw [hall k, radd_zero, finSum_zero, radd_zero]
    rw [hEq, hEq]
    exact (cyclicAHLinear f0 (fun _ => zMap)).map_smul c x

/--
  Corollary: Any `n`-cyclic matrix `M` with a nonzero indeterminacy entry `(M i j).indet k ≠ 0`
  cannot be represented by any naive componentwise AH-map.
-/
theorem naiveCompAH_cannot_represent_nonclassical {n q p : Nat}
    (M : Mat (CyclicNeutro R n) q p) (i : Fin q) (j : Fin p) (k : Fin n)
    (hne : (M i j).indet k ≠ CRing.zero) :
    ¬ ∃ (f0 : ClassicalLinear R p q) (find : Fin n → ClassicalLinear R p q),
        ∀ x, matVecMul M x = naiveCompAH f0 find x := by
  rintro ⟨f0, find, hrep⟩
  have h0 := hrep (stdBasis j)
  rw [matVecMul_stdBasis] at h0
  have hik := congrArg (fun a => a.indet k) (congrFun h0 i)
  dsimp [naiveCompAH] at hik
  have hzero : vecIndet (stdBasis j : Vec (CyclicNeutro R n) p) k = vecZero p := by
    funext m; dsimp [vecIndet, stdBasis, vecZero]
    by_cases hm : m = j <;> simp [hm, CRing.one, CyclicNeutro.one, CRing.zero, CyclicNeutro.zero]
  rw [hzero] at hik
  have hfz : (find k).toFun (vecZero p) i = CRing.zero := congrFun (find k).map_zero i
  rw [hfz] at hik
  exact hne hik

end LinearAlgebra

/-! ## Section 4: Universal Splitting and Block-Circulant Representation -/

section BlockCirculant

variable {R : Type u} [CRing R]

/--
  An `n × n` block-circulant matrix with `q × p` blocks over `R`, represented by its
  first block-column `B : Fin n → Mat R q p` (equivalently an element of `M_{q×p}(R[C_n])`).
-/
abbrev BlockCirc (R : Type u) (n q p : Nat) := Fin n → Mat R q p

def blockCircApply {n q p : Nat} (B : BlockCirc R n q p) (v : Fin n → Vec R p) :
    Fin n → Vec R q :=
  fun k i => finSum (fun m : Fin n => matVecMul (B m) (v (subMod k m)) i)

def blockCircMul {n q r p : Nat} (B : BlockCirc R n q r) (C : BlockCirc R n r p) :
    BlockCirc R n q p :=
  fun k i j => finSum (fun m : Fin n => matMul (B m) (C (subMod k m)) i j)

def blockCircId (n p : Nat) : BlockCirc R n p p :=
  fun k => if k.val = 0 then matId p else fun _ _ => CRing.zero

/-- Universal splitting of `n`-cyclic vectors `(R_n(I))^p ≃ R^p × (Fin n → R^p)`. -/
def vecSplit {n p : Nat} (x : Vec (CyclicNeutro R n) p) : Vec R p × (Fin n → Vec R p) :=
  (fun j => (x j).real, fun k j => (CyclicNeutro.splitGrp (x j)).coeff k)

def vecUnsplit {n p : Nat} (u : Vec R p) (v : Fin n → Vec R p) : Vec (CyclicNeutro R n) p :=
  fun j => CyclicNeutro.unsplit (u j) ⟨fun k => v k j⟩

theorem vecUnsplit_vecSplit {n p : Nat} (x : Vec (CyclicNeutro R n) p) :
    vecUnsplit (vecSplit x).1 (vecSplit x).2 = x := by
  funext j; exact CyclicNeutro.unsplit_split (x j)

theorem vecSplit_vecUnsplit {n p : Nat} (u : Vec R p) (v : Fin n → Vec R p) :
    vecSplit (vecUnsplit u v) = (u, v) := by
  apply Prod.ext
  · rfl
  · funext k j
    exact congrArg (fun g => g.coeff k) (CyclicNeutro.split_unsplit_grp (u j) ⟨fun m => v m j⟩)

/-- Universal splitting of `n`-cyclic matrices `M_{q×p}(R_n(I)) ≃ M_{q×p}(R) × BCirc_n(M_{q×p}(R))`. -/
def matSplit {n q p : Nat} (M : Mat (CyclicNeutro R n) q p) :
    Mat R q p × BlockCirc R n q p :=
  (fun i j => (M i j).real, fun k i j => (CyclicNeutro.splitGrp (M i j)).coeff k)

def matUnsplit {n q p : Nat} (A0 : Mat R q p) (B : BlockCirc R n q p) :
    Mat (CyclicNeutro R n) q p :=
  fun i j => CyclicNeutro.unsplit (A0 i j) ⟨fun k => B k i j⟩

theorem matUnsplit_matSplit {n q p : Nat} (M : Mat (CyclicNeutro R n) q p) :
    matUnsplit (matSplit M).1 (matSplit M).2 = M := by
  funext i j; exact CyclicNeutro.unsplit_split (M i j)

theorem matSplit_matUnsplit {n q p : Nat} (A0 : Mat R q p) (B : BlockCirc R n q p) :
    matSplit (matUnsplit A0 B) = (A0, B) := by
  apply Prod.ext
  · rfl
  · funext k i j
    exact congrArg (fun g => g.coeff k) (CyclicNeutro.split_unsplit_grp (A0 i j) ⟨fun m => B m i j⟩)

theorem splitGrp_finSum {n m : Nat} (f : Fin m → CyclicNeutro R n) (k : Fin n) :
    (CyclicNeutro.splitGrp (finSum f)).coeff k =
    finSum (fun i : Fin m => (CyclicNeutro.splitGrp (f i)).coeff k) := by
  induction m with
  | zero =>
    dsimp [finSum, CyclicNeutro.splitGrp, CRing.zero, CyclicNeutro.zero]
    by_cases hk : k.val = 0 <;> simp [hk, CRing.zero_add]
  | succ m ih =>
    change (CyclicNeutro.splitGrp (CyclicNeutro.add (finSum (fun i => f i.castSucc)) (f (Fin.last m)))).coeff k = _
    rw [CyclicNeutro.splitGrp_add]
    change CRing.add ((CyclicNeutro.splitGrp (finSum (fun i => f i.castSucc))).coeff k)
                     ((CyclicNeutro.splitGrp (f (Fin.last m))).coeff k) = _
    rw [ih (fun i => f i.castSucc)]
    rfl

/-- Theorem 5a: Under `vecSplit`, the action of `M` splits into `A_0 ⊕ BCirc_n(Ã)`. -/
theorem matSplit_vecSplit {n q p : Nat}
    (M : Mat (CyclicNeutro R n) q p) (x : Vec (CyclicNeutro R n) p) :
    vecSplit (matVecMul M x) =
    (matVecMul (matSplit M).1 (vecSplit x).1,
     blockCircApply (matSplit M).2 (vecSplit x).2) := by
  apply Prod.ext
  · funext i; dsimp [vecSplit, matVecMul, matSplit]
    exact CyclicNeutro.finSum_real _
  · funext k i; dsimp [vecSplit, matVecMul, matSplit, blockCircApply]
    rw [splitGrp_finSum]
    have h1 : finSum (fun j : Fin p => (CyclicNeutro.splitGrp (CRing.mul (M i j) (x j))).coeff k) =
        finSum (fun j : Fin p =>
          finSum (fun m : Fin n =>
            CRing.mul ((CyclicNeutro.splitGrp (M i j)).coeff m)
                      ((CyclicNeutro.splitGrp (x j)).coeff (subMod k m)))) := by
      apply finSum_congr; intro j
      exact congrArg (fun g => g.coeff k) (CyclicNeutro.splitGrp_mul (M i j) (x j))
    rw [h1, finSum_comm]

/-- Theorem 5b: `matSplit` preserves matrix multiplication. -/
theorem matSplit_mul {n q r p : Nat}
    (M : Mat (CyclicNeutro R n) q r) (N : Mat (CyclicNeutro R n) r p) :
    matSplit (matMul M N) =
    (matMul (matSplit M).1 (matSplit N).1,
     blockCircMul (matSplit M).2 (matSplit N).2) := by
  apply Prod.ext
  · funext i j; dsimp [matSplit, matMul]
    exact CyclicNeutro.finSum_real _
  · funext k i j; dsimp [matSplit, matMul, blockCircMul]
    rw [splitGrp_finSum]
    have h1 : finSum (fun t : Fin r => (CyclicNeutro.splitGrp (CRing.mul (M i t) (N t j))).coeff k) =
        finSum (fun t : Fin r =>
          finSum (fun m : Fin n =>
            CRing.mul ((CyclicNeutro.splitGrp (M i t)).coeff m)
                      ((CyclicNeutro.splitGrp (N t j)).coeff (subMod k m)))) := by
      apply finSum_congr; intro t
      exact congrArg (fun g => g.coeff k) (CyclicNeutro.splitGrp_mul (M i t) (N t j))
    rw [h1, finSum_comm]

/-- Theorem 5c: `matSplit` preserves the identity matrix. -/
theorem matSplit_id (n p : Nat) :
    matSplit (matId p : Mat (CyclicNeutro R n) p p) = (matId p, blockCircId n p) := by
  apply Prod.ext
  · funext i j; dsimp [matSplit, matId]
    by_cases h : i = j <;> simp [h, CRing.one, CyclicNeutro.one, CRing.zero, CyclicNeutro.zero]
  · funext k i j; dsimp [matSplit, matId, blockCircId, CyclicNeutro.splitGrp]
    by_cases h : i = j
    · subst h
      by_cases hk : k.val = 0 <;>
        simp [hk, matId, CRing.one, CyclicNeutro.one, radd_zero]
    · by_cases hk : k.val = 0 <;>
        simp [h, hk, matId, CRing.zero, CyclicNeutro.zero, radd_zero]

def IsMatInvertible {A : Type u} [CRing A] {p : Nat} (M : Mat A p p) : Prop :=
  ∃ N : Mat A p p, matMul M N = matId p ∧ matMul N M = matId p

def IsBlockCircInvertible {n p : Nat} (B : BlockCirc R n p p) : Prop :=
  ∃ C : BlockCirc R n p p, blockCircMul B C = blockCircId n p ∧ blockCircMul C B = blockCircId n p

/--
  Theorem 6 (Exact Invertibility / Automorphism Criterion):
  A square `n`-cyclic refined neutrosophic matrix `M ∈ M_p(R_n(I))` is invertible
  (equivalently, `matToLinear M` is an `R_n(I)`-linear automorphism) if and only if
  both its classical part `A_0` is invertible in `M_p(R)` and its block-circulant part
  `BCirc_n(Ã)` is invertible in `BCirc_n(M_p(R))`.
-/
theorem invertible_iff_split_invertible {n p : Nat} (M : Mat (CyclicNeutro R n) p p) :
    IsMatInvertible M ↔
    (IsMatInvertible (matSplit M).1 ∧ IsBlockCircInvertible (matSplit M).2) := by
  constructor
  · rintro ⟨N, hMN, hNM⟩
    have h1 := congrArg matSplit hMN
    have h2 := congrArg matSplit hNM
    rw [matSplit_mul, matSplit_id] at h1 h2
    refine ⟨⟨(matSplit N).1, congrArg Prod.fst h1, congrArg Prod.fst h2⟩,
            ⟨(matSplit N).2, congrArg Prod.snd h1, congrArg Prod.snd h2⟩⟩
  · rintro ⟨⟨Ainv, hA1, hA2⟩, ⟨Binv, hB1, hB2⟩⟩
    refine ⟨matUnsplit Ainv Binv, ?_, ?_⟩
    · have hs : matSplit (matMul M (matUnsplit Ainv Binv)) = matSplit (matId p) := by
        rw [matSplit_mul, matSplit_matUnsplit, matSplit_id, hA1, hB1]
      rw [← matUnsplit_matSplit (matMul M (matUnsplit Ainv Binv)),
          ← matUnsplit_matSplit (matId p), hs]
    · have hs : matSplit (matMul (matUnsplit Ainv Binv) M) = matSplit (matId p) := by
        rw [matSplit_mul, matSplit_matUnsplit, matSplit_id, hA2, hB2]
      rw [← matUnsplit_matSplit (matMul (matUnsplit Ainv Binv) M),
          ← matUnsplit_matSplit (matId p), hs]

end BlockCirculant

/-! ## Section 5: DFT Spectral Diagonalization Theorem -/

section SpectralDiagonalization

variable {R : Type u} [CRing R]

/-- Primitive `n`-th root of unity with `n` invertible in `R`. -/
structure PrimitiveRootData (R : Type u) [CRing R] (n : Nat) where
  hn : 0 < n
  ω : R
  invN : R
  pow_n : rpow ω n = CRing.one
  invN_mul : CRing.mul invN (rnatCast n) = CRing.one
  ortho : ∀ k : Fin n, k.val ≠ 0 →
    finSum (fun j : Fin n => rpow ω (j.val * k.val)) = CRing.zero

/-- Spectral decomposition of a single `n`-cyclic element `a_0 + ∑ a_k I_k` into `R × (Fin n → R)`. -/
def scalarSpectralDecomp {n : Nat} (pr : PrimitiveRootData R n) (x : CyclicNeutro R n) :
    R × (Fin n → R) :=
  (x.real, fun r => finSum (fun k : Fin n =>
    CRing.mul (rpow pr.ω (r.val * k.val)) ((CyclicNeutro.splitGrp x).coeff k)))

def scalarSpectralRecon {n : Nat} (pr : PrimitiveRootData R n) (u : R) (d : Fin n → R) :
    CyclicNeutro R n :=
  CyclicNeutro.unsplit u ⟨fun k =>
    CRing.mul pr.invN (finSum (fun r : Fin n =>
      CRing.mul (rpow pr.ω ((n - r.val) * k.val)) (d r)))⟩

theorem rpow_addMod {n : Nat} (pr : PrimitiveRootData R n) (r a b : Fin n) :
    rpow pr.ω (r.val * (addMod a b).val) =
    CRing.mul (rpow pr.ω (r.val * a.val)) (rpow pr.ω (r.val * b.val)) := by
  dsimp [addMod]
  have h1 : (r.val * ((a.val + b.val) % n)) % n = (r.val * (a.val + b.val)) % n := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [← rpow_mod pr.pow_n, h1, rpow_mod pr.pow_n, Nat.mul_add, rpow_add]

theorem rpow_subMod_neg {n : Nat} (pr : PrimitiveRootData R n) (r k m : Fin n) :
    CRing.mul (rpow pr.ω ((n - r.val) * k.val)) (rpow pr.ω (r.val * m.val)) =
    rpow pr.ω (r.val * (subMod m k).val) := by
  rw [← rpow_add, ← rpow_mod pr.pow_n, ← rpow_mod pr.pow_n (r.val * (subMod m k).val)]
  congr 1
  dsimp [subMod]
  have hr : r.val < n := r.isLt
  have hk : k.val < n := k.isLt
  have hm : m.val < n := m.isLt
  rw [Nat.mul_mod r.val ((m.val + n - k.val) % n) n, Nat.mod_mod, ← Nat.mul_mod]
  have hEq : (n - r.val) * k.val + r.val * m.val + r.val * n =
      r.val * (m.val + n - k.val) + n * k.val := by
    have hsub : m.val + n - k.val + k.val = m.val + n := by omega
    have hmul : r.val * (m.val + n - k.val) + r.val * k.val = r.val * m.val + r.val * n := by
      rw [← Nat.mul_add, hsub, Nat.mul_add]
    have hsub2 : (n - r.val) * k.val + r.val * k.val = n * k.val := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt hr)]
    omega
  have hMod1 : ((n - r.val) * k.val + r.val * m.val) % n =
      ((n - r.val) * k.val + r.val * m.val + r.val * n) % n := by
    rw [Nat.add_mul_mod_self_right]
  have hMod2 : (r.val * (m.val + n - k.val) + n * k.val) % n =
      (r.val * (m.val + n - k.val)) % n := by
    rw [Nat.mul_comm n k.val, Nat.add_mul_mod_self_right]
  rw [hMod1, hEq, hMod2]

theorem scalarSpectral_roundtrip {n : Nat} (pr : PrimitiveRootData R n) (x : CyclicNeutro R n) :
    scalarSpectralRecon pr (scalarSpectralDecomp pr x).1 (scalarSpectralDecomp pr x).2 = x := by
  apply CyclicNeutro.split_inj
  · rfl
  · rw [scalarSpectralRecon, CyclicNeutro.split_unsplit_grp]
    apply GroupRingCn.ext; intro k; dsimp [scalarSpectralDecomp]
    have h1 : finSum (fun r : Fin n =>
        CRing.mul (rpow pr.ω ((n - r.val) * k.val))
                  (finSum (fun m : Fin n =>
                    CRing.mul (rpow pr.ω (r.val * m.val)) ((CyclicNeutro.splitGrp x).coeff m)))) =
        finSum (fun m : Fin n =>
          CRing.mul (finSum (fun r : Fin n => rpow pr.ω (r.val * (subMod m k).val)))
                    ((CyclicNeutro.splitGrp x).coeff m)) := by
      calc
        finSum (fun r => CRing.mul (rpow pr.ω ((n - r.val) * k.val))
                  (finSum (fun m => CRing.mul (rpow pr.ω (r.val * m.val)) ((CyclicNeutro.splitGrp x).coeff m))))
            = finSum (fun r => finSum (fun m =>
                CRing.mul (rpow pr.ω ((n - r.val) * k.val))
                          (CRing.mul (rpow pr.ω (r.val * m.val)) ((CyclicNeutro.splitGrp x).coeff m)))) :=
              finSum_congr (fun r => finSum_mul_left _ _)
        _ = finSum (fun m => finSum (fun r =>
                CRing.mul (rpow pr.ω ((n - r.val) * k.val))
                          (CRing.mul (rpow pr.ω (r.val * m.val)) ((CyclicNeutro.splitGrp x).coeff m)))) :=
              finSum_comm _
        _ = finSum (fun m => finSum (fun r =>
                CRing.mul (rpow pr.ω (r.val * (subMod m k).val))
                          ((CyclicNeutro.splitGrp x).coeff m))) :=
              finSum_congr (fun m => finSum_congr (fun r => by
                rw [← CRing.mul_assoc, rpow_subMod_neg]))
        _ = finSum (fun m =>
                CRing.mul (finSum (fun r => rpow pr.ω (r.val * (subMod m k).val)))
                          ((CyclicNeutro.splitGrp x).coeff m)) :=
              finSum_congr (fun m => (finSum_mul_right _ _).symm)
    rw [h1]
    have h2 : finSum (fun m : Fin n =>
        CRing.mul (finSum (fun r : Fin n => rpow pr.ω (r.val * (subMod m k).val)))
                  ((CyclicNeutro.splitGrp x).coeff m)) =
        finSum (fun m : Fin n =>
          if m = k then CRing.mul (rnatCast n) ((CyclicNeutro.splitGrp x).coeff k) else CRing.zero) := by
      apply finSum_congr; intro m
      by_cases hm : m = k
      · subst hm
        have hsub0 : (subMod m m).val = 0 :=
          congrArg Fin.val ((subMod_eq_zero_iff pr.hn m m).mpr rfl)
        have hsum1 : finSum (fun r : Fin n => rpow pr.ω (r.val * (subMod m m).val)) = rnatCast n := by
          have hc : finSum (fun r : Fin n => rpow pr.ω (r.val * (subMod m m).val)) =
              finSum (fun _ : Fin n => (CRing.one : R)) :=
            finSum_congr (fun r => by rw [hsub0, Nat.mul_zero]; rfl)
          rw [hc, finSum_const, rmul_one]
        simp [hsum1]
      · have hne : (subMod m k).val ≠ 0 := by
          intro h0
          exact hm ((subMod_eq_zero_iff pr.hn m k).mp (Fin.ext h0))
        rw [pr.ortho (subMod m k) hne, rzero_mul]
        simp [hm]
    rw [h2, finSum_ite_eq, ← CRing.mul_assoc, pr.invN_mul, CRing.one_mul]

theorem scalarSpectral_recon_decomp {n : Nat} (pr : PrimitiveRootData R n) (u : R) (d : Fin n → R) :
    scalarSpectralDecomp pr (scalarSpectralRecon pr u d) = (u, d) := by
  apply Prod.ext
  · rfl
  · funext r; dsimp [scalarSpectralDecomp, scalarSpectralRecon]
    rw [CyclicNeutro.split_unsplit_grp]
    dsimp
    have h1 : finSum (fun k : Fin n =>
        CRing.mul (rpow pr.ω (r.val * k.val))
                  (CRing.mul pr.invN (finSum (fun s : Fin n =>
                    CRing.mul (rpow pr.ω ((n - s.val) * k.val)) (d s))))) =
        CRing.mul pr.invN (finSum (fun s : Fin n =>
          CRing.mul (finSum (fun k : Fin n => rpow pr.ω (k.val * (subMod r s).val))) (d s))) := by
      rw [finSum_mul_left]
      have hswap : finSum (fun k : Fin n =>
          CRing.mul (rpow pr.ω (r.val * k.val))
                    (CRing.mul pr.invN (finSum (fun s : Fin n =>
                      CRing.mul (rpow pr.ω ((n - s.val) * k.val)) (d s))))) =
          finSum (fun k : Fin n =>
            CRing.mul pr.invN (finSum (fun s : Fin n =>
              CRing.mul (rpow pr.ω (k.val * (subMod r s).val)) (d s)))) := by
        apply finSum_congr; intro k
        rw [← CRing.mul_assoc, CRing.mul_comm (rpow pr.ω (r.val * k.val)) pr.invN, CRing.mul_assoc]
        congr 1
        rw [finSum_mul_left]
        apply finSum_congr; intro s
        rw [← CRing.mul_assoc, CRing.mul_comm (rpow pr.ω (r.val * k.val)),
            Nat.mul_comm r.val k.val, Nat.mul_comm (n - s.val) k.val]
        have hpow : CRing.mul (rpow pr.ω (k.val * (n - s.val))) (rpow pr.ω (k.val * r.val)) =
            rpow pr.ω (k.val * (subMod r s).val) := by
          rw [← rpow_add, ← rpow_mod pr.pow_n, ← rpow_mod pr.pow_n (k.val * (subMod r s).val)]
          congr 1
          dsimp [subMod]
          rw [Nat.mul_mod k.val ((r.val + n - s.val) % n) n, Nat.mod_mod, ← Nat.mul_mod]
          have hs : s.val < n := s.isLt
          have hEq : k.val * (n - s.val) + k.val * r.val = k.val * (r.val + n - s.val) := by
            rw [← Nat.mul_add]; congr 1; omega
          rw [hEq]
        rw [hpow]
      rw [hswap, ← finSum_mul_left, finSum_comm, ← finSum_mul_left]
      congr 1
      apply finSum_congr; intro s
      exact (finSum_mul_right _ _).symm
    rw [h1]
    have h2 : finSum (fun s : Fin n =>
        CRing.mul (finSum (fun k : Fin n => rpow pr.ω (k.val * (subMod r s).val))) (d s)) =
        finSum (fun s : Fin n =>
          if s = r then CRing.mul (rnatCast n) (d r) else CRing.zero) := by
      apply finSum_congr; intro s
      by_cases hs : s = r
      · subst hs
        have hsub0 : (subMod s s).val = 0 :=
          congrArg Fin.val ((subMod_eq_zero_iff pr.hn s s).mpr rfl)
        have hsum1 : finSum (fun k : Fin n => rpow pr.ω (k.val * (subMod s s).val)) = rnatCast n := by
          have hc : finSum (fun k : Fin n => rpow pr.ω (k.val * (subMod s s).val)) =
              finSum (fun _ : Fin n => (CRing.one : R)) :=
            finSum_congr (fun k => by rw [hsub0, Nat.mul_zero]; rfl)
          rw [hc, finSum_const, rmul_one]
        simp [hsum1]
      · have hne : (subMod r s).val ≠ 0 := by
          intro h0
          exact hs ((subMod_eq_zero_iff pr.hn r s).mp (Fin.ext h0)).symm
        rw [pr.ortho (subMod r s) hne, rzero_mul]
        simp [hs]
    rw [h2, finSum_ite_eq, ← CRing.mul_assoc, pr.invN_mul, CRing.one_mul]

theorem scalarSpectral_mul {n : Nat} (pr : PrimitiveRootData R n)
    (x y : CyclicNeutro R n) :
    scalarSpectralDecomp pr (CRing.mul x y) =
    (CRing.mul (scalarSpectralDecomp pr x).1 (scalarSpectralDecomp pr y).1,
     fun r => CRing.mul ((scalarSpectralDecomp pr x).2 r) ((scalarSpectralDecomp pr y).2 r)) := by
  apply Prod.ext
  · rfl
  · funext r; dsimp [scalarSpectralDecomp]
    have hmul : CyclicNeutro.splitGrp (CRing.mul x y) =
        GroupRingCn.mul (CyclicNeutro.splitGrp x) (CyclicNeutro.splitGrp y) :=
      CyclicNeutro.splitGrp_mul x y
    rw [hmul]
    dsimp [GroupRingCn.mul]
    calc
      finSum (fun k => CRing.mul (rpow pr.ω (r.val * k.val))
                (finSum (fun i => CRing.mul ((CyclicNeutro.splitGrp x).coeff i)
                                            ((CyclicNeutro.splitGrp y).coeff (subMod k i)))))
          = finSum (fun k => finSum (fun i =>
              CRing.mul (rpow pr.ω (r.val * k.val))
                        (CRing.mul ((CyclicNeutro.splitGrp x).coeff i)
                                   ((CyclicNeutro.splitGrp y).coeff (subMod k i))))) :=
            finSum_congr (fun k => finSum_mul_left _ _)
      _ = finSum (fun i => finSum (fun k =>
              CRing.mul (rpow pr.ω (r.val * k.val))
                        (CRing.mul ((CyclicNeutro.splitGrp x).coeff i)
                                   ((CyclicNeutro.splitGrp y).coeff (subMod k i))))) :=
            finSum_comm _
      _ = finSum (fun i => finSum (fun j =>
              CRing.mul (CRing.mul (rpow pr.ω (r.val * i.val)) ((CyclicNeutro.splitGrp x).coeff i))
                        (CRing.mul (rpow pr.ω (r.val * j.val)) ((CyclicNeutro.splitGrp y).coeff j)))) := by
            apply finSum_congr; intro i
            have hbij := finSum_bij (fun j : Fin n => addMod j i) (fun k : Fin n => subMod k i)
              (fun j => subMod_addMod_cancel j i) (fun k => addMod_subMod_cancel k i)
              (fun k => CRing.mul (rpow pr.ω (r.val * k.val))
                                  (CRing.mul ((CyclicNeutro.splitGrp x).coeff i)
                                             ((CyclicNeutro.splitGrp y).coeff (subMod k i))))
            rw [← hbij]
            apply finSum_congr; intro j
            rw [subMod_addMod_cancel, addMod_comm j i, rpow_addMod pr r i j]
            calc
              CRing.mul (CRing.mul (rpow pr.ω (r.val * i.val)) (rpow pr.ω (r.val * j.val)))
                        (CRing.mul ((CyclicNeutro.splitGrp x).coeff i) ((CyclicNeutro.splitGrp y).coeff j))
                  = CRing.mul (rpow pr.ω (r.val * i.val))
                              (CRing.mul (rpow pr.ω (r.val * j.val))
                                         (CRing.mul ((CyclicNeutro.splitGrp x).coeff i)
                                                    ((CyclicNeutro.splitGrp y).coeff j))) :=
                    CRing.mul_assoc _ _ _
              _ = CRing.mul (rpow pr.ω (r.val * i.val))
                            (CRing.mul ((CyclicNeutro.splitGrp x).coeff i)
                                       (CRing.mul (rpow pr.ω (r.val * j.val))
                                                  ((CyclicNeutro.splitGrp y).coeff j))) := by
                    rw [← CRing.mul_assoc (rpow pr.ω (r.val * j.val)),
                        CRing.mul_comm (rpow pr.ω (r.val * j.val)),
                        CRing.mul_assoc]
              _ = CRing.mul (CRing.mul (rpow pr.ω (r.val * i.val)) ((CyclicNeutro.splitGrp x).coeff i))
                            (CRing.mul (rpow pr.ω (r.val * j.val)) ((CyclicNeutro.splitGrp y).coeff j)) :=
                    (CRing.mul_assoc _ _ _).symm
      _ = finSum (fun i => CRing.mul
              (CRing.mul (rpow pr.ω (r.val * i.val)) ((CyclicNeutro.splitGrp x).coeff i))
              (finSum (fun j => CRing.mul (rpow pr.ω (r.val * j.val)) ((CyclicNeutro.splitGrp y).coeff j)))) :=
            finSum_congr (fun i => (finSum_mul_left _ _).symm)
      _ = CRing.mul (finSum (fun i => CRing.mul (rpow pr.ω (r.val * i.val)) ((CyclicNeutro.splitGrp x).coeff i)))
                    (finSum (fun j => CRing.mul (rpow pr.ω (r.val * j.val)) ((CyclicNeutro.splitGrp y).coeff j))) :=
            (finSum_mul_right _ _).symm

theorem scalarSpectral_add {n : Nat} (pr : PrimitiveRootData R n) (x y : CyclicNeutro R n) :
    scalarSpectralDecomp pr (CRing.add x y) =
    (CRing.add (scalarSpectralDecomp pr x).1 (scalarSpectralDecomp pr y).1,
     fun r => CRing.add ((scalarSpectralDecomp pr x).2 r) ((scalarSpectralDecomp pr y).2 r)) := by
  apply Prod.ext
  · rfl
  · funext r; dsimp [scalarSpectralDecomp]
    have hadd : CyclicNeutro.splitGrp (CRing.add x y) =
        GroupRingCn.add (CyclicNeutro.splitGrp x) (CyclicNeutro.splitGrp y) :=
      CyclicNeutro.splitGrp_add x y
    rw [hadd, ← finSum_add]
    exact finSum_congr (fun k => CRing.left_distrib _ _ _)

theorem scalarSpectral_zero {n : Nat} (pr : PrimitiveRootData R n) :
    scalarSpectralDecomp pr (CRing.zero : CyclicNeutro R n) = (CRing.zero, fun _ => CRing.zero) := by
  apply Prod.ext
  · rfl
  · funext r; dsimp [scalarSpectralDecomp, CyclicNeutro.splitGrp, CRing.zero, CyclicNeutro.zero]
    have h0 : finSum (fun k : Fin n =>
        CRing.mul (rpow pr.ω (r.val * k.val)) (CRing.add (if k.val = 0 then CRing.zero else CRing.zero) CRing.zero)) =
        finSum (fun _ : Fin n => (CRing.zero : R)) :=
      finSum_congr (fun k => by by_cases hk : k.val = 0 <;> simp [hk, CRing.zero_add, rmul_zero])
    rw [h0, finSum_zero]

theorem scalarSpectral_one {n : Nat} (pr : PrimitiveRootData R n) :
    scalarSpectralDecomp pr (CRing.one : CyclicNeutro R n) = (CRing.one, fun _ => CRing.one) := by
  apply Prod.ext
  · rfl
  · funext r; dsimp [scalarSpectralDecomp]
    have h1 : CyclicNeutro.splitGrp (CRing.one : CyclicNeutro R n) = GroupRingCn.one n :=
      CyclicNeutro.splitGrp_one n
    rw [h1]
    have h2 : finSum (fun k : Fin n => CRing.mul (rpow pr.ω (r.val * k.val)) ((GroupRingCn.one n).coeff k)) =
        finSum (fun k : Fin n => if k = ⟨0, pr.hn⟩ then CRing.one else CRing.zero) := by
      apply finSum_congr; intro k
      dsimp [GroupRingCn.one]
      by_cases hk : k = ⟨0, pr.hn⟩
      · subst hk; simp [Nat.mul_zero, rpow, rmul_one]
      · have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
        simp [hk, hne, rmul_zero]
    rw [h2, finSum_ite_eq]

theorem scalarSpectral_finSum {n m : Nat} (pr : PrimitiveRootData R n)
    (f : Fin m → CyclicNeutro R n) (r : Fin n) :
    (scalarSpectralDecomp pr (finSum f)).2 r =
    finSum (fun i : Fin m => (scalarSpectralDecomp pr (f i)).2 r) := by
  induction m with
  | zero =>
    exact congrFun (congrArg Prod.snd (scalarSpectral_zero pr)) r
  | succ m ih =>
    change (scalarSpectralDecomp pr (CRing.add (finSum (fun i => f i.castSucc)) (f (Fin.last m)))).2 r = _
    rw [scalarSpectral_add]
    change CRing.add ((scalarSpectralDecomp pr (finSum (fun i => f i.castSucc))).2 r)
                     ((scalarSpectralDecomp pr (f (Fin.last m))).2 r) = _
    rw [ih (fun i => f i.castSucc)]
    rfl

/-- Matrix-level DFT spectral decomposition `M_{q×p}(R_n(I)) ≃ M_{q×p}(R) × (Fin n → M_{q×p}(R))`. -/
def spectralDecomp {n q p : Nat} (pr : PrimitiveRootData R n)
    (M : Mat (CyclicNeutro R n) q p) : Mat R q p × (Fin n → Mat R q p) :=
  (fun i j => (scalarSpectralDecomp pr (M i j)).1,
   fun r i j => (scalarSpectralDecomp pr (M i j)).2 r)

def spectralRecon {n q p : Nat} (pr : PrimitiveRootData R n)
    (C0 : Mat R q p) (Ds : Fin n → Mat R q p) : Mat (CyclicNeutro R n) q p :=
  fun i j => scalarSpectralRecon pr (C0 i j) (fun r => Ds r i j)

/-- Theorem 7a: Exact Fourier inversion roundtrip on matrices. -/
theorem spectralRecon_spectralDecomp {n q p : Nat} (pr : PrimitiveRootData R n)
    (M : Mat (CyclicNeutro R n) q p) :
    spectralRecon pr (spectralDecomp pr M).1 (spectralDecomp pr M).2 = M := by
  funext i j; exact scalarSpectral_roundtrip pr (M i j)

theorem spectralDecomp_spectralRecon {n q p : Nat} (pr : PrimitiveRootData R n)
    (C0 : Mat R q p) (Ds : Fin n → Mat R q p) :
    spectralDecomp pr (spectralRecon pr C0 Ds) = (C0, Ds) := by
  apply Prod.ext
  · funext i j; exact congrArg Prod.fst (scalarSpectral_recon_decomp pr (C0 i j) (fun r => Ds r i j))
  · funext r i j
    exact congrFun (congrArg Prod.snd (scalarSpectral_recon_decomp pr (C0 i j) (fun s => Ds s i j))) r

/-- Theorem 7b: Spectral decomposition preserves matrix multiplication componentwise. -/
theorem spectralDecomp_mul {n q r p : Nat} (pr : PrimitiveRootData R n)
    (M : Mat (CyclicNeutro R n) q r) (N : Mat (CyclicNeutro R n) r p) :
    spectralDecomp pr (matMul M N) =
    (matMul (spectralDecomp pr M).1 (spectralDecomp pr N).1,
     fun s => matMul ((spectralDecomp pr M).2 s) ((spectralDecomp pr N).2 s)) := by
  apply Prod.ext
  · funext i j; dsimp [spectralDecomp, matMul, scalarSpectralDecomp]
    exact CyclicNeutro.finSum_real _
  · funext s i j; dsimp [spectralDecomp, matMul]
    rw [scalarSpectral_finSum]
    apply finSum_congr; intro t
    exact congrFun (congrArg Prod.snd (scalarSpectral_mul pr (M i t) (N t j))) s

/-- Theorem 7c: Spectral decomposition preserves the identity matrix. -/
theorem spectralDecomp_id {n : Nat} (pr : PrimitiveRootData R n) (p : Nat) :
    spectralDecomp pr (matId p : Mat (CyclicNeutro R n) p p) = (matId p, fun _ => matId p) := by
  apply Prod.ext
  · funext i j; dsimp [spectralDecomp, matId, scalarSpectralDecomp]
    by_cases h : i = j <;> simp [h, CRing.one, CyclicNeutro.one, CRing.zero, CyclicNeutro.zero]
  · funext r i j; dsimp [spectralDecomp, matId]
    by_cases h : i = j
    · subst h; simp [congrFun (congrArg Prod.snd (scalarSpectral_one pr)) r]
    · simp [h, congrFun (congrArg Prod.snd (scalarSpectral_zero pr)) r]

/--
  Theorem 7d (Spectral Invertibility Criterion):
  Over any commutative ring `R` with a primitive `n`-th root of unity `ω` and `n` invertible,
  a square `n`-cyclic matrix `M ∈ M_p(R_n(I))` is invertible if and only if all `n + 1`
  classical spectral matrices `A_0, D_0, D_1, ..., D_{n-1} ∈ M_p(R)` are invertible.
-/
theorem spectral_invertible_iff {n p : Nat} (pr : PrimitiveRootData R n)
    (M : Mat (CyclicNeutro R n) p p) :
    IsMatInvertible M ↔
    (IsMatInvertible (spectralDecomp pr M).1 ∧
     ∀ r : Fin n, IsMatInvertible ((spectralDecomp pr M).2 r)) := by
  constructor
  · rintro ⟨N, hMN, hNM⟩
    have h1 := congrArg (spectralDecomp pr) hMN
    have h2 := congrArg (spectralDecomp pr) hNM
    rw [spectralDecomp_mul, spectralDecomp_id] at h1 h2
    refine ⟨⟨(spectralDecomp pr N).1, congrArg Prod.fst h1, congrArg Prod.fst h2⟩, fun r =>
      ⟨(spectralDecomp pr N).2 r,
       congrFun (congrArg Prod.snd h1) r,
       congrFun (congrArg Prod.snd h2) r⟩⟩
  · rintro ⟨⟨Cinv, hC1, hC2⟩, hD⟩
    let Dinv : Fin n → Mat R p p := fun r => Classical.choose (hD r)
    have hD1 : ∀ r, matMul ((spectralDecomp pr M).2 r) (Dinv r) = matId p :=
      fun r => (Classical.choose_spec (hD r)).1
    have hD2 : ∀ r, matMul (Dinv r) ((spectralDecomp pr M).2 r) = matId p :=
      fun r => (Classical.choose_spec (hD r)).2
    refine ⟨spectralRecon pr Cinv Dinv, ?_, ?_⟩
    · have hs : spectralDecomp pr (matMul M (spectralRecon pr Cinv Dinv)) =
          spectralDecomp pr (matId p) := by
        rw [spectralDecomp_mul, spectralDecomp_spectralRecon, spectralDecomp_id, hC1]
        congr 1; funext r; exact hD1 r
      rw [← spectralRecon_spectralDecomp pr (matMul M (spectralRecon pr Cinv Dinv)),
          ← spectralRecon_spectralDecomp pr (matId p), hs]
    · have hs : spectralDecomp pr (matMul (spectralRecon pr Cinv Dinv) M) =
          spectralDecomp pr (matId p) := by
        rw [spectralDecomp_mul, spectralDecomp_spectralRecon, spectralDecomp_id, hC2]
        congr 1; funext r; exact hD2 r
      rw [← spectralRecon_spectralDecomp pr (matMul (spectralRecon pr Cinv Dinv) M),
          ← spectralRecon_spectralDecomp pr (matId p), hs]

end SpectralDiagonalization

/-! ## Section 6: Change-of-Basis Theorem and `n = 1` Recovery of Abobala (2021) -/

section ChangeOfBasisAndSpecialization

variable {R : Type u} [CRing R]

/-- Theorem 8a: Change-of-basis / similarity transformation for `n`-cyclic linear maps. -/
theorem change_of_basis_linear {n q p : Nat}
    (M : Mat (CyclicNeutro R n) q p)
    (P : Mat (CyclicNeutro R n) p p) (Qinv : Mat (CyclicNeutro R n) q q) :
    matToLinear (matMul (matMul Qinv M) P) =
    compLinear (compLinear (matToLinear Qinv) (matToLinear M)) (matToLinear P) := by
  rw [matToLinear_mul, matToLinear_mul]

/-- Theorem 8b: Change-of-basis splits independently across `R × BCirc_n(R)`. -/
theorem change_of_basis_split {n q p : Nat}
    (M : Mat (CyclicNeutro R n) q p)
    (P : Mat (CyclicNeutro R n) p p) (Qinv : Mat (CyclicNeutro R n) q q) :
    matSplit (matMul (matMul Qinv M) P) =
    (matMul (matMul (matSplit Qinv).1 (matSplit M).1) (matSplit P).1,
     blockCircMul (blockCircMul (matSplit Qinv).2 (matSplit M).2) (matSplit P).2) := by
  rw [matSplit_mul, matSplit_mul]

/-- Theorem 8c: Change-of-basis splits independently across all `n + 1` spectral channels. -/
theorem change_of_basis_spectral {n q p : Nat} (pr : PrimitiveRootData R n)
    (M : Mat (CyclicNeutro R n) q p)
    (P : Mat (CyclicNeutro R n) p p) (Qinv : Mat (CyclicNeutro R n) q q) :
    spectralDecomp pr (matMul (matMul Qinv M) P) =
    (matMul (matMul (spectralDecomp pr Qinv).1 (spectralDecomp pr M).1) (spectralDecomp pr P).1,
     fun r => matMul (matMul ((spectralDecomp pr Qinv).2 r) ((spectralDecomp pr M).2 r))
                     ((spectralDecomp pr P).2 r)) := by
  rw [spectralDecomp_mul, spectralDecomp_mul]

/--
  Theorem 9 (`n = 1` Specialization Recovering Abobala 2021):
  When `n = 1`, `I_1^2 = I_1`, the cyclic AH-linear transformation reduces exactly to
  Abobala's classical neutrosophic AH-linear transformation:
    `ℒ(f_0, f_1)(v_0 + v_1 I) = f_0(v_0) + (f_0(v_1) + f_1(v_0) + f_1(v_1)) I`,
  and `matSplit (A_0 + A_1 I)` reduces exactly to `(A_0, A_0 + A_1)`.
-/
theorem n1_cyclicAH_formula {p q : Nat}
    (f0 f1 : ClassicalLinear R p q) (x : Vec (CyclicNeutro R 1) p) (i : Fin q) :
    (cyclicAHLinear f0 (fun _ => f1)).toFun x i =
    ⟨f0.toFun (vecReal x) i,
     fun _ => CRing.add (CRing.add (f0.toFun (vecIndet x ⟨0, Nat.zero_lt_one⟩) i)
                                   (f1.toFun (vecReal x) i))
                        (f1.toFun (vecIndet x ⟨0, Nat.zero_lt_one⟩) i)⟩ := by
  apply CyclicNeutro.ext
  · rfl
  · intro k
    have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp k.isLt)
    subst hk
    dsimp [cyclicAHLinear, cyclicAHFun, finSum]
    rw [CRing.zero_add]
    have hsub : subMod (0 : Fin 1) 0 = 0 := Fin.ext (by dsimp [subMod])
    rw [hsub]

theorem n1_split_formula {q p : Nat} (M : Mat (CyclicNeutro R 1) q p) (i : Fin q) (j : Fin p) :
    (matSplit M).1 i j = (M i j).real ∧
    (matSplit M).2 ⟨0, Nat.zero_lt_one⟩ i j =
      CRing.add (M i j).real ((M i j).indet ⟨0, Nat.zero_lt_one⟩) := by
  exact ⟨rfl, rfl⟩

end ChangeOfBasisAndSpecialization

end OpenProblem31

/-! ## Axiom Verification -/
#print axioms OpenProblem31.linearToMat_matToLinear
#print axioms OpenProblem31.matToLinear_linearToMat
#print axioms OpenProblem31.matToLinear_mul
#print axioms OpenProblem31.matToLinear_eq_cyclicAH
#print axioms OpenProblem31.strongLinear_eq_cyclicAH_unique
#print axioms OpenProblem31.weak_is_strong_iff_commutes_shift
#print axioms OpenProblem31.naiveCompAH_strong_iff
#print axioms OpenProblem31.naiveCompAH_cannot_represent_nonclassical
#print axioms OpenProblem31.matSplit_vecSplit
#print axioms OpenProblem31.matSplit_mul
#print axioms OpenProblem31.invertible_iff_split_invertible
#print axioms OpenProblem31.spectralRecon_spectralDecomp
#print axioms OpenProblem31.spectralDecomp_mul
#print axioms OpenProblem31.spectral_invertible_iff
#print axioms OpenProblem31.change_of_basis_linear
#print axioms OpenProblem31.n1_cyclicAH_formula

