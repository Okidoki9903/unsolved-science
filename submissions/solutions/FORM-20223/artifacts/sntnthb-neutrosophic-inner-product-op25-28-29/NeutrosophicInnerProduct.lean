/-
  Complete Formal Resolution of Open Problems 25, 28, and 29 of
  A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali (2022),
  "On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
  Journal of Neutrosophic and Fuzzy Systems, Vol. 3, No. 2, pp. 37-42.

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports).
-/

namespace NeutrosophicInnerProduct

/-! ## Section 1: Ordered Integral Domains -/

class OrdDomain (F : Type u) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  le : F → F → Prop
  add_comm : ∀ a b : F, add a b = add b a
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  zero_add : ∀ a : F, add zero a = a
  add_neg_cancel : ∀ a : F, add a (neg a) = zero
  mul_comm : ∀ a b : F, mul a b = mul b a
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  le_refl : ∀ a : F, le a a
  le_trans : ∀ {a b c : F}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : F}, le a b → le b a → a = b
  le_total : ∀ a b : F, le a b ∨ le b a
  add_le_add_right : ∀ {a b : F}, le a b → ∀ c : F, le (add a c) (add b c)
  mul_nonneg : ∀ {a b : F}, le zero a → le zero b → le zero (mul a b)
  zero_le_one : le zero one
  zero_ne_one : zero ≠ one
  mul_eq_zero : ∀ {a b : F}, mul a b = zero → a = zero ∨ b = zero

namespace OrdDomain

variable {F : Type u} [OrdDomain F]

def sub (a b : F) : F := add a (neg b)

theorem add_zero (a : F) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add_cancel (a : F) : add (neg a) a = zero := by
  rw [add_comm, add_neg_cancel]

theorem mul_one (a : F) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : F) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : F} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, ← add_assoc, neg_add_cancel, zero_add, zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : F} (h : add a c = add b c) : a = b := by
  rw [add_comm a c, add_comm b c] at h
  exact add_left_cancel h

theorem neg_eq_of_add_eq_zero {a b : F} (h : add a b = zero) : neg a = b := by
  apply add_left_cancel (a := a)
  rw [add_neg_cancel, h]

theorem neg_zero : neg (zero : F) = zero :=
  neg_eq_of_add_eq_zero (zero_add zero)

theorem neg_neg (a : F) : neg (neg a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : F) : neg (add a b) = add (neg a) (neg b) := by
  apply neg_eq_of_add_eq_zero
  calc add (add a b) (add (neg a) (neg b))
      = add (add a (neg a)) (add b (neg b)) := by
          rw [add_assoc, ← add_assoc b (neg a), add_comm b (neg a), add_assoc (neg a) b, ← add_assoc]
    _ = add zero zero := by rw [add_neg_cancel, add_neg_cancel]
    _ = zero := zero_add zero

theorem mul_zero (a : F) : mul a zero = zero := by
  apply add_left_cancel (a := mul a zero)
  rw [← left_distrib, zero_add, add_zero]

theorem zero_mul (a : F) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem mul_neg (a b : F) : mul a (neg b) = neg (mul a b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distrib, add_neg_cancel, mul_zero]

theorem neg_mul (a b : F) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_mul_neg (a b : F) : mul (neg a) (neg b) = mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : F) : sub a a = zero := add_neg_cancel a

theorem sub_zero (a : F) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : F) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem sub_eq_zero_iff {a b : F} : sub a b = zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => add x b) h
    simp only [sub] at h1
    rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1
  · intro h; rw [h]; exact sub_self b

theorem add_le_add_left {a b : F} (h : le a b) (c : F) : le (add c a) (add c b) := by
  rw [add_comm c a, add_comm c b]
  exact add_le_add_right h c

theorem add_le_add {a b c d : F} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_nonneg {a b : F} (ha : le zero a) (hb : le zero b) : le zero (add a b) := by
  have h := add_le_add ha hb
  rw [zero_add] at h
  exact h

theorem neg_nonneg_of_nonpos {a : F} (h : le a zero) : le zero (neg a) := by
  have h1 := add_le_add_right h (neg a)
  rw [add_neg_cancel, zero_add] at h1
  exact h1

theorem nonpos_of_neg_nonneg {a : F} (h : le zero (neg a)) : le a zero := by
  have h1 := add_le_add_left h a
  rw [add_zero, add_neg_cancel] at h1
  exact h1

theorem sq_nonneg (a : F) : le zero (mul a a) := by
  cases le_total zero a with
  | inl h => exact mul_nonneg h h
  | inr h =>
    have hneg : le zero (neg a) := neg_nonneg_of_nonpos h
    have hsq := mul_nonneg hneg hneg
    rw [neg_mul_neg] at hsq
    exact hsq

theorem sq_eq_zero_iff (a : F) : mul a a = zero ↔ a = zero := by
  constructor
  · intro h
    cases mul_eq_zero h with
    | inl h1 => exact h1
    | inr h2 => exact h2
  · intro h; rw [h]; exact mul_zero zero

theorem add_eq_zero_of_nonneg {a b : F} (ha : le zero a) (hb : le zero b)
    (hab : add a b = zero) : a = zero ∧ b = zero := by
  have ha0 : le a zero := by
    have h1 := add_le_add_left hb a
    rw [add_zero, hab] at h1
    exact h1
  have haeq : a = zero := le_antisymm ha0 ha
  rw [haeq, zero_add] at hab
  exact ⟨haeq, hab⟩

theorem not_le_neg_two : ¬ le (zero : F) (neg (add one one)) := by
  intro h
  have hpos : le (zero : F) (add one one) := add_nonneg zero_le_one zero_le_one
  have hneg : le (add one one) (zero : F) := nonpos_of_neg_nonneg h
  have heq : add (one : F) one = zero := le_antisymm hneg hpos
  have ⟨h1, _⟩ := add_eq_zero_of_nonneg zero_le_one zero_le_one heq
  exact zero_ne_one h1.symm

end OrdDomain

instance : OrdDomain Int where
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  le := Int.le
  add_comm := Int.add_comm
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_neg_cancel := Int.add_right_neg
  mul_comm := Int.mul_comm
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  left_distrib := Int.mul_add
  le_refl := Int.le_refl
  le_trans := @Int.le_trans
  le_antisymm := @Int.le_antisymm
  le_total := Int.le_total
  add_le_add_right := fun h c => Int.add_le_add_right h c
  mul_nonneg := @Int.mul_nonneg
  zero_le_one := Int.le_refl 0 |> fun _ => Int.ofNat_le.mpr (Nat.zero_le 1)
  zero_ne_one := by omega
  mul_eq_zero := Int.mul_eq_zero.mp

private theorem if_pos_aux {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ite_true]

private theorem if_neg_aux {c : Prop} [Decidable c] {α : Sort u} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp only [h, ite_false]

/-! ## Section 2: Finite Sums over `Fin k` -/

def finSum {α : Type u} (z : α) (op : α → α → α) : (k : Nat) → (Fin k → α) → α
  | 0, _ => z
  | k + 1, f => op (finSum z op k (fun i => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)

section FinSumProps

variable {α : Type u} (z : α) (op : α → α → α)

theorem finSum_congr {k : Nat} {f g : Fin k → α} (h : ∀ i, f i = g i) :
    finSum z op k f = finSum z op k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

theorem finSum_zero (hz : op z z = z) (k : Nat) :
    finSum z op k (fun _ => z) = z := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum, ih, hz]

theorem finSum_add
    (hcomm : ∀ a b, op a b = op b a)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hzero : ∀ a, op z a = a)
    {k : Nat} (f g : Fin k → α) :
    finSum z op k (fun i => op (f i) (g i)) = op (finSum z op k f) (finSum z op k g) := by
  induction k with
  | zero => simp only [finSum, hzero]
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    calc op (op (finSum z op k (fun i => f i.castSucc)) (finSum z op k (fun i => g i.castSucc)))
            (op (f ⟨k, Nat.lt_succ_self k⟩) (g ⟨k, Nat.lt_succ_self k⟩))
        = op (op (finSum z op k (fun i => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩))
             (op (finSum z op k (fun i => g i.castSucc)) (g ⟨k, Nat.lt_succ_self k⟩)) := by
          rw [hassoc, ← hassoc (finSum z op k (fun i => g i.castSucc)),
              hcomm (finSum z op k (fun i => g i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩),
              hassoc (f ⟨k, Nat.lt_succ_self k⟩), ← hassoc]

theorem finSum_comm
    (hcomm : ∀ a b, op a b = op b a)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hzero : ∀ a, op z a = a)
    {k m : Nat} (f : Fin k → Fin m → α) :
    finSum z op k (fun i => finSum z op m (fun j => f i j)) =
    finSum z op m (fun j => finSum z op k (fun i => f i j)) := by
  induction k with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero z op (hzero z) m
  | succ k ih =>
    simp only [finSum]
    rw [ih, ← finSum_add z op hcomm hassoc hzero]

theorem finSum_single
    (hcomm : ∀ a b, op a b = op b a)
    (hzero : ∀ a, op z a = a)
    {k : Nat} (j : Fin k) (f : Fin k → α) (hf : ∀ i, i ≠ j → f i = z) :
    finSum z op k f = f j := by
  have hzero_r : ∀ a, op a z = a := fun a => by rw [hcomm, hzero]
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [finSum]
    by_cases hjk : j.val = k
    · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
      have hpre : finSum z op k (fun i => f i.castSucc) = z := by
        rw [finSum_congr z op (fun i => hf i.castSucc (by
          intro heq
          have hv : i.val = j.val := congrArg Fin.val heq
          omega))]
        exact finSum_zero z op (hzero z) k
      rw [hpre, hzero, hj]
    · have hlt : j.val < k := by omega
      have hlast : f ⟨k, Nat.lt_succ_self k⟩ = z := hf ⟨k, Nat.lt_succ_self k⟩ (by
        intro heq; exact hjk (congrArg Fin.val heq).symm)
      rw [hlast, hzero_r]
      have hih := ih ⟨j.val, hlt⟩ (fun i => f i.castSucc) (fun i hi => by
        apply hf i.castSucc
        intro heq
        apply hi
        have hv : i.val = j.val := congrArg Fin.val heq
        exact Fin.ext hv)
      rw [hih]
      rfl

theorem finSum_bij
    (hcomm : ∀ a b, op a b = op b a)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (hzero : ∀ a, op z a = a)
    {k : Nat} (σ τ : Fin k → Fin k)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ j, τ (σ j) = j)
    (f : Fin k → α) :
    finSum z op k (fun j => f (σ j)) = finSum z op k f := by
  have step1 : finSum z op k (fun j => f (σ j)) =
      finSum z op k (fun j => finSum z op k (fun i => if i = σ j then f i else z)) := by
    apply finSum_congr
    intro j
    symm
    have hs := finSum_single z op hcomm hzero (σ j)
      (fun i => if i = σ j then f i else z)
      (fun i hi => by simp only [hi, ite_false])
    simpa using hs
  rw [step1, finSum_comm z op hcomm hassoc hzero]
  apply finSum_congr
  intro i
  have step2 : (fun j => if i = σ j then f i else z) =
      (fun j => if j = τ i then f i else z) := by
    funext j
    have hiff : i = σ j ↔ j = τ i := by
      constructor
      · intro h; rw [h, hτσ]
      · intro h; rw [h, hστ]
    by_cases h : j = τ i
    · have h' : i = σ j := hiff.mpr h
      rw [if_pos_aux h', if_pos_aux h]
    · have h' : ¬ (i = σ j) := fun hc => h (hiff.mp hc)
      rw [if_neg_aux h', if_neg_aux h]
  rw [step2]
  have hs := finSum_single z op hcomm hzero (τ i)
    (fun j => if j = τ i then f i else z)
    (fun j hj => by simp only [hj, ite_false])
  simpa using hs

theorem finSum_hom {β : Type v} (z' : β) (op' : β → β → β) (φ : α → β)
    (hz : φ z = z') (hop : ∀ a b, φ (op a b) = op' (φ a) (φ b))
    {k : Nat} (f : Fin k → α) :
    φ (finSum z op k f) = finSum z' op' k (fun i => φ (f i)) := by
  induction k with
  | zero => exact hz
  | succ k ih => simp only [finSum, hop, ih]

end FinSumProps

section FinSumOrdDomain

variable {F : Type u} [OrdDomain F]

abbrev fSum (k : Nat) (f : Fin k → F) : F := finSum OrdDomain.zero OrdDomain.add k f

theorem fSum_nonneg {k : Nat} (f : Fin k → F) (hf : ∀ i, OrdDomain.le OrdDomain.zero (f i)) :
    OrdDomain.le OrdDomain.zero (fSum k f) := by
  induction k with
  | zero => exact OrdDomain.le_refl OrdDomain.zero
  | succ k ih =>
    simp only [fSum, finSum]
    exact OrdDomain.add_nonneg (ih (fun i => f i.castSucc) (fun i => hf i.castSucc))
      (hf ⟨k, Nat.lt_succ_self k⟩)

theorem fSum_eq_zero_of_nonneg {k : Nat} (f : Fin k → F)
    (hf : ∀ i, OrdDomain.le OrdDomain.zero (f i)) (h0 : fSum k f = OrdDomain.zero) :
    ∀ i, f i = OrdDomain.zero := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ k ih =>
    simp only [fSum, finSum] at h0
    have hpre_nn := fSum_nonneg (fun i : Fin k => f i.castSucc) (fun i => hf i.castSucc)
    have ⟨hpre0, hlast0⟩ := OrdDomain.add_eq_zero_of_nonneg hpre_nn (hf ⟨k, Nat.lt_succ_self k⟩) h0
    intro i
    by_cases hik : i.val = k
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      rw [hi]; exact hlast0
    · have hlt : i.val < k := by omega
      exact ih (fun j => f j.castSucc) (fun j => hf j.castSucc) hpre0 ⟨i.val, hlt⟩

end FinSumOrdDomain

/-! ## Section 3: Modular Indexing on `Fin n` and the Ring `RNI F n` -/

def finZero {n : Nat} (hn : 0 < n) : Fin n := ⟨0, hn⟩

def modAdd {n : Nat} (hn : 0 < n) (i j : Fin n) : Fin n :=
  ⟨(i.val + j.val) % n, Nat.mod_lt _ hn⟩

def modNeg {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(n - i.val) % n, Nat.mod_lt _ hn⟩

def modSub {n : Nat} (hn : 0 < n) (i j : Fin n) : Fin n :=
  ⟨(i.val + (n - j.val)) % n, Nat.mod_lt _ hn⟩

theorem modNeg_modNeg {n : Nat} (hn : 0 < n) (i : Fin n) :
    modNeg hn (modNeg hn i) = i := by
  apply Fin.ext
  simp only [modNeg]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · simp [h0, Nat.mod_self]
  · have h1 : n - i.val < n := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : n - (n - i.val) = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

theorem modSub_self {n : Nat} (hn : 0 < n) (i : Fin n) :
    modSub hn i i = finZero hn := by
  apply Fin.ext
  simp only [modSub, finZero]
  have hi := i.isLt
  have h1 : i.val + (n - i.val) = n := by omega
  rw [h1, Nat.mod_self]

theorem modSub_zero_left {n : Nat} (hn : 0 < n) (i : Fin n) :
    modSub hn (finZero hn) i = modNeg hn i := by
  apply Fin.ext
  simp only [modSub, finZero, modNeg, Nat.zero_add]

theorem modSub_zero_right {n : Nat} (hn : 0 < n) (i : Fin n) :
    modSub hn i (finZero hn) = i := by
  apply Fin.ext
  simp only [modSub, finZero, Nat.sub_zero]
  have hi := i.isLt
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem nat_mod_sub_of_ge {a n : Nat} (hle : n ≤ a) (hlt : a < n + n) :
    a % n = a - n := by
  rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt (by omega)]

theorem modSub_invol {n : Nat} (hn : 0 < n) (r j : Fin n) :
    modSub hn r (modSub hn r j) = j := by
  apply Fin.ext
  simp only [modSub]
  have hr := r.isLt
  have hj := j.isLt
  by_cases h : r.val + (n - j.val) < n
  · rw [Nat.mod_eq_of_lt h]
    have h1 : r.val + (n - (r.val + (n - j.val))) = j.val := by omega
    rw [h1, Nat.mod_eq_of_lt hj]
  · have h1 : (r.val + (n - j.val)) % n = r.val + (n - j.val) - n :=
      nat_mod_sub_of_ge (by omega) (by omega)
    rw [h1]
    have h2 : r.val + (n - (r.val + (n - j.val) - n)) = j.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem modAdd_sub_cancel {n : Nat} (hn : 0 < n) (k j : Fin n) :
    modAdd hn k (modSub hn j k) = j := by
  apply Fin.ext
  simp only [modAdd, modSub]
  have hk := k.isLt
  have hj := j.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : k.val + (j.val + (n - k.val)) = j.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

theorem modSub_add_cancel {n : Nat} (hn : 0 < n) (k m : Fin n) :
    modSub hn (modAdd hn k m) k = m := by
  apply Fin.ext
  simp only [modAdd, modSub]
  have hk := k.isLt
  have hm := m.isLt
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : k.val + m.val + (n - k.val) = m.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hm]

theorem modSub_modAdd {n : Nat} (hn : 0 < n) (r k m : Fin n) :
    modSub hn r (modAdd hn k m) = modSub hn (modSub hn r k) m := by
  apply Fin.ext
  simp only [modAdd, modSub]
  have hr := r.isLt
  have hk := k.isLt
  have hm := m.isLt
  rw [Nat.add_mod ((r.val + (n - k.val)) % n), Nat.mod_mod, ← Nat.add_mod]
  by_cases h : k.val + m.val < n
  · rw [Nat.mod_eq_of_lt h]
    have h1 : r.val + (n - k.val) + (n - m.val) = r.val + (n - (k.val + m.val)) + n := by omega
    rw [h1, Nat.add_mod_right]
  · have h1 : (k.val + m.val) % n = k.val + m.val - n :=
      nat_mod_sub_of_ge (by omega) (by omega)
    rw [h1]
    have h2 : r.val + (n - (k.val + m.val - n)) = r.val + (n - k.val) + (n - m.val) := by omega
    rw [h2]

theorem modSub_modNeg {n : Nat} (hn : 0 < n) (r j : Fin n) :
    modSub hn (modNeg hn r) (modNeg hn j) = modNeg hn (modSub hn r j) := by
  apply Fin.ext
  simp only [modSub, modNeg]
  have hr := r.isLt
  have hj := j.isLt
  have hL : ((n - r.val) % n + (n - (n - j.val) % n)) % n = (j.val + (n - r.val)) % n := by
    by_cases hj0 : j.val = 0
    · simp only [hj0, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
      rw [Nat.add_mod, Nat.mod_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
    · have hjlt : n - j.val < n := by omega
      rw [Nat.mod_eq_of_lt hjlt]
      have hjj : n - (n - j.val) = j.val := by omega
      rw [hjj, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
  have hR : (n - (r.val + (n - j.val)) % n) % n = (j.val + (n - r.val)) % n := by
    by_cases h : r.val + (n - j.val) < n
    · rw [Nat.mod_eq_of_lt h]
      have heq : n - (r.val + (n - j.val)) = j.val - r.val := by omega
      have heq2 : j.val + (n - r.val) = (j.val - r.val) + n := by omega
      rw [heq, heq2, Nat.add_mod_right]
    · have hmod : (r.val + (n - j.val)) % n = r.val + (n - j.val) - n :=
        nat_mod_sub_of_ge (by omega) (by omega)
      rw [hmod]
      have heq : n - (r.val + (n - j.val) - n) = j.val + (n - r.val) := by omega
      rw [heq]
  rw [hL, hR]

theorem modNeg_eq_self_of_le_two {n : Nat} (hn : 0 < n) (hn2 : n ≤ 2) (i : Fin n) :
    modNeg hn i = i := by
  apply Fin.ext
  simp only [modNeg]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · simp [h0, Nat.mod_self]
  · have hn2' : n = 2 := by omega
    have hi1 : i.val = 1 := by omega
    simp [hn2', hi1]

/-- The n-cyclic refined neutrosophic ring F_n(I).
    `a0` is the scalar part; `cyc ⟨0, hn⟩` is the coefficient of `I_n` (cyclic identity),
    and `cyc ⟨j, _⟩` for `1 ≤ j < n` is the coefficient of `I_j`. -/
structure RNI (F : Type u) (n : Nat) where
  a0 : F
  cyc : Fin n → F

namespace RNI

variable {F : Type u} [OrdDomain F] {n : Nat}

omit [OrdDomain F] in
theorem ext {x y : RNI F n} (h0 : x.a0 = y.a0) (hc : ∀ r, x.cyc r = y.cyc r) : x = y := by
  cases x; cases y
  simp only [mk.injEq]
  exact ⟨h0, funext hc⟩

def zero : RNI F n := ⟨OrdDomain.zero, fun _ => OrdDomain.zero⟩

def one : RNI F n := ⟨OrdDomain.one, fun _ => OrdDomain.zero⟩

def add (x y : RNI F n) : RNI F n :=
  ⟨OrdDomain.add x.a0 y.a0, fun r => OrdDomain.add (x.cyc r) (y.cyc r)⟩

def neg (x : RNI F n) : RNI F n :=
  ⟨OrdDomain.neg x.a0, fun r => OrdDomain.neg (x.cyc r)⟩

def sub (x y : RNI F n) : RNI F n := add x (neg y)

def mul (hn : 0 < n) (x y : RNI F n) : RNI F n :=
  ⟨OrdDomain.mul x.a0 y.a0, fun r =>
    OrdDomain.add
      (OrdDomain.add (OrdDomain.mul x.a0 (y.cyc r)) (OrdDomain.mul (x.cyc r) y.a0))
      (fSum n (fun j => OrdDomain.mul (x.cyc j) (y.cyc (modSub hn r j))))⟩

/-- Canonical cyclic-reversal involution `*` on F_n(I):
    fixes scalar part and I_n, and maps I_j ↦ I_{n-j} for 1 ≤ j < n. -/
def star (hn : 0 < n) (x : RNI F n) : RNI F n :=
  ⟨x.a0, fun r => x.cyc (modNeg hn r)⟩

/-- Universal isomorphism component Φ_cyc : F_n(I) → F[C_n]. -/
def phiCyc (hn : 0 < n) (x : RNI F n) (r : Fin n) : F :=
  if r = finZero hn then OrdDomain.add x.a0 (x.cyc r) else x.cyc r

theorem add_comm (x y : RNI F n) : add x y = add y x :=
  ext (OrdDomain.add_comm _ _) (fun _ => OrdDomain.add_comm _ _)

theorem add_assoc (x y z : RNI F n) : add (add x y) z = add x (add y z) :=
  ext (OrdDomain.add_assoc _ _ _) (fun _ => OrdDomain.add_assoc _ _ _)

theorem zero_add (x : RNI F n) : add zero x = x :=
  ext (OrdDomain.zero_add _) (fun _ => OrdDomain.zero_add _)

theorem add_zero (x : RNI F n) : add x zero = x :=
  ext (OrdDomain.add_zero _) (fun _ => OrdDomain.add_zero _)

theorem add_neg_cancel (x : RNI F n) : add x (neg x) = zero :=
  ext (OrdDomain.add_neg_cancel _) (fun _ => OrdDomain.add_neg_cancel _)

theorem neg_add_cancel (x : RNI F n) : add (neg x) x = zero :=
  ext (OrdDomain.neg_add_cancel _) (fun _ => OrdDomain.neg_add_cancel _)

theorem neg_zero : neg (zero : RNI F n) = zero :=
  ext OrdDomain.neg_zero (fun _ => OrdDomain.neg_zero)

theorem neg_neg (x : RNI F n) : neg (neg x) = x :=
  ext (OrdDomain.neg_neg _) (fun _ => OrdDomain.neg_neg _)

theorem neg_add (x y : RNI F n) : neg (add x y) = add (neg x) (neg y) :=
  ext (OrdDomain.neg_add _ _) (fun _ => OrdDomain.neg_add _ _)

theorem sub_self (x : RNI F n) : sub x x = zero := add_neg_cancel x

theorem sub_zero (x : RNI F n) : sub x zero = x := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (x : RNI F n) : sub zero x = neg x := by
  unfold sub; rw [zero_add]

theorem sub_eq_zero_iff {x y : RNI F n} : sub x y = zero ↔ x = y := by
  constructor
  · intro h
    have h1 := congrArg (fun w => add w y) h
    simp only [sub] at h1
    rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h1
    exact h1
  · intro h; rw [h]; exact sub_self y

/-- Convolution of two cyclic components equals `phiCyc` convolution:
    this proves `Φ : F_n(I) → F × F[C_n]` is a ring homomorphism, and makes
    all multiplicative ring axioms effortless! -/
theorem phiCyc_add (hn : 0 < n) (x y : RNI F n) (r : Fin n) :
    phiCyc hn (add x y) r = OrdDomain.add (phiCyc hn x r) (phiCyc hn y r) := by
  unfold phiCyc add
  by_cases hr : r = finZero hn
  · simp only [hr, ite_true]
    rw [OrdDomain.add_assoc, ← OrdDomain.add_assoc y.a0,
        OrdDomain.add_comm y.a0 (x.cyc (finZero hn)),
        OrdDomain.add_assoc (x.cyc (finZero hn)), ← OrdDomain.add_assoc]
  · simp only [hr, ite_false]

theorem phiCyc_mul (hn : 0 < n) (x y : RNI F n) (r : Fin n) :
    phiCyc hn (mul hn x y) r =
    fSum n (fun j => OrdDomain.mul (phiCyc hn x j) (phiCyc hn y (modSub hn r j))) := by
  -- Expand phiCyc x j = delta(j,0)*x.a0 + x.cyc j and phiCyc y k = delta(k,0)*y.a0 + y.cyc k
  have hterm : ∀ j : Fin n,
      OrdDomain.mul (phiCyc hn x j) (phiCyc hn y (modSub hn r j)) =
      OrdDomain.add
        (OrdDomain.add
          (if j = finZero hn then
            (if modSub hn r j = finZero hn then OrdDomain.mul x.a0 y.a0 else OrdDomain.zero)
           else OrdDomain.zero)
          (OrdDomain.add
            (if j = finZero hn then OrdDomain.mul x.a0 (y.cyc (modSub hn r j)) else OrdDomain.zero)
            (if modSub hn r j = finZero hn then OrdDomain.mul (x.cyc j) y.a0 else OrdDomain.zero)))
        (OrdDomain.mul (x.cyc j) (y.cyc (modSub hn r j))) := by
    intro j
    unfold phiCyc
    by_cases hj : j = finZero hn <;> by_cases hk : modSub hn r j = finZero hn
    · simp only [hj, ite_true] at hk ⊢
      simp only [hk, ite_true]
      rw [OrdDomain.left_distrib, OrdDomain.right_distrib, OrdDomain.right_distrib]
      rw [OrdDomain.add_assoc, ← OrdDomain.add_assoc (OrdDomain.mul (x.cyc (finZero hn)) y.a0),
          OrdDomain.add_comm (OrdDomain.mul (x.cyc (finZero hn)) y.a0)
            (OrdDomain.mul x.a0 (y.cyc (finZero hn))),
          OrdDomain.add_assoc (OrdDomain.mul x.a0 (y.cyc (finZero hn))),
          ← OrdDomain.add_assoc, ← OrdDomain.add_assoc,
          OrdDomain.add_assoc (OrdDomain.mul x.a0 y.a0)]
    · simp only [hj, ite_true] at hk ⊢
      simp only [hk, ite_false]
      rw [OrdDomain.right_distrib, OrdDomain.zero_add, OrdDomain.add_zero]
    · simp only [hj, hk, ite_true, ite_false]
      rw [OrdDomain.left_distrib, OrdDomain.zero_add, OrdDomain.zero_add]
    · simp only [hj, hk, ite_false]
      rw [OrdDomain.zero_add, OrdDomain.zero_add, OrdDomain.zero_add]
  unfold fSum
  rw [finSum_congr _ _ hterm]
  rw [finSum_add _ _ OrdDomain.add_comm OrdDomain.add_assoc OrdDomain.zero_add]
  rw [finSum_add _ _ OrdDomain.add_comm OrdDomain.add_assoc OrdDomain.zero_add]
  rw [finSum_add _ _ OrdDomain.add_comm OrdDomain.add_assoc OrdDomain.zero_add]
  -- Evaluate the three delta sums
  have s1 : finSum OrdDomain.zero OrdDomain.add n (fun j => if j = finZero hn then
      (if modSub hn r j = finZero hn then OrdDomain.mul x.a0 y.a0 else OrdDomain.zero)
      else OrdDomain.zero) =
      if r = finZero hn then OrdDomain.mul x.a0 y.a0 else OrdDomain.zero := by
    have hs := finSum_single OrdDomain.zero OrdDomain.add OrdDomain.add_comm OrdDomain.zero_add
      (finZero hn)
      (fun j => if j = finZero hn then
        (if modSub hn r j = finZero hn then OrdDomain.mul x.a0 y.a0 else OrdDomain.zero)
        else OrdDomain.zero)
      (fun j hj => by simp only [hj, ite_false])
    rw [hs, modSub_zero_right]
    simp only [ite_true]
  have s2 : finSum OrdDomain.zero OrdDomain.add n (fun j => if j = finZero hn then
      OrdDomain.mul x.a0 (y.cyc (modSub hn r j)) else OrdDomain.zero) =
      OrdDomain.mul x.a0 (y.cyc r) := by
    have hs := finSum_single OrdDomain.zero OrdDomain.add OrdDomain.add_comm OrdDomain.zero_add
      (finZero hn)
      (fun j => if j = finZero hn then
        OrdDomain.mul x.a0 (y.cyc (modSub hn r j)) else OrdDomain.zero)
      (fun j hj => by simp only [hj, ite_false])
    rw [hs, modSub_zero_right]
    simp only [ite_true]
  have s3 : finSum OrdDomain.zero OrdDomain.add n (fun j => if modSub hn r j = finZero hn then
      OrdDomain.mul (x.cyc j) y.a0 else OrdDomain.zero) =
      OrdDomain.mul (x.cyc r) y.a0 := by
    have hs := finSum_single OrdDomain.zero OrdDomain.add OrdDomain.add_comm OrdDomain.zero_add
      r
      (fun j => if modSub hn r j = finZero hn then
        OrdDomain.mul (x.cyc j) y.a0 else OrdDomain.zero)
      (fun j hj => by
        have hne : ¬ (modSub hn r j = finZero hn) := by
          intro heq
          apply hj
          have h1 := congrArg (modSub hn r) heq
          rw [modSub_invol, modSub_zero_right] at h1
          exact h1
        simp only [hne, ite_false])
    rw [hs, modSub_self]
    simp only [ite_true]
  rw [s1, s2, s3]
  unfold phiCyc mul fSum
  by_cases hr : r = finZero hn
  · simp only [hr, ite_true]
    rw [← OrdDomain.add_assoc, ← OrdDomain.add_assoc,
        OrdDomain.add_assoc (OrdDomain.mul x.a0 y.a0)]
  · simp only [hr, ite_false]
    rw [OrdDomain.zero_add]

theorem ext_phi (hn : 0 < n) {x y : RNI F n}
    (h0 : x.a0 = y.a0) (hc : ∀ r, phiCyc hn x r = phiCyc hn y r) : x = y := by
  apply ext h0
  intro r
  have hr := hc r
  unfold phiCyc at hr
  by_cases h : r = finZero hn
  · simp only [h, ite_true] at hr
    rw [h0] at hr
    rw [h]
    exact OrdDomain.add_left_cancel hr
  · simp only [h, ite_false] at hr
    exact hr

theorem mul_comm (hn : 0 < n) (x y : RNI F n) : mul hn x y = mul hn y x := by
  apply ext_phi hn (OrdDomain.mul_comm _ _)
  intro r
  rw [phiCyc_mul, phiCyc_mul]
  unfold fSum
  have hbij := finSum_bij OrdDomain.zero OrdDomain.add
    OrdDomain.add_comm OrdDomain.add_assoc OrdDomain.zero_add
    (modSub hn r) (modSub hn r) (modSub_invol hn r) (modSub_invol hn r)
    (fun k => OrdDomain.mul (phiCyc hn y k) (phiCyc hn x (modSub hn r k)))
  rw [← hbij]
  apply finSum_congr
  intro j
  rw [modSub_invol, OrdDomain.mul_comm]

theorem mul_assoc (hn : 0 < n) (x y z : RNI F n) :
    mul hn (mul hn x y) z = mul hn x (mul hn y z) := by
  apply ext_phi hn (OrdDomain.mul_assoc _ _ _)
  intro r
  rw [phiCyc_mul, phiCyc_mul]
  unfold fSum
  have hL : finSum OrdDomain.zero OrdDomain.add n (fun j =>
      OrdDomain.mul (phiCyc hn (mul hn x y) j) (phiCyc hn z (modSub hn r j))) =
      finSum OrdDomain.zero OrdDomain.add n (fun j => finSum OrdDomain.zero OrdDomain.add n (fun k =>
        OrdDomain.mul (phiCyc hn x k)
          (OrdDomain.mul (phiCyc hn y (modSub hn j k)) (phiCyc hn z (modSub hn r j))))) := by
    apply finSum_congr
    intro j
    rw [phiCyc_mul]
    unfold fSum
    rw [finSum_hom OrdDomain.zero OrdDomain.add OrdDomain.zero OrdDomain.add
      (fun a => OrdDomain.mul a (phiCyc hn z (modSub hn r j)))
      (OrdDomain.zero_mul _) (fun a b => OrdDomain.right_distrib a b _)]
    apply finSum_congr
    intro k
    exact OrdDomain.mul_assoc _ _ _
  rw [hL, finSum_comm _ _ OrdDomain.add_comm OrdDomain.add_assoc OrdDomain.zero_add]
  apply finSum_congr
  intro k
  rw [phiCyc_mul]
  unfold fSum
  rw [finSum_hom OrdDomain.zero OrdDomain.add OrdDomain.zero OrdDomain.add
    (fun a => OrdDomain.mul (phiCyc hn x k) a)
    (OrdDomain.mul_zero _) (fun a b => OrdDomain.left_distrib _ a b)]
  have hbij := finSum_bij OrdDomain.zero OrdDomain.add
    OrdDomain.add_comm OrdDomain.add_assoc OrdDomain.zero_add
    (modAdd hn k) (fun j => modSub hn j k)
    (modAdd_sub_cancel hn k) (modSub_add_cancel hn k)
    (fun j => OrdDomain.mul (phiCyc hn x k)
      (OrdDomain.mul (phiCyc hn y (modSub hn j k)) (phiCyc hn z (modSub hn r j))))
  rw [← hbij]
  apply finSum_congr
  intro m
  rw [modSub_add_cancel, modSub_modAdd]

theorem one_mul (hn : 0 < n) (x : RNI F n) : mul hn one x = x := by
  apply ext (OrdDomain.one_mul _)
  intro r
  simp only [mul, one]
  rw [OrdDomain.one_mul, OrdDomain.zero_mul, OrdDomain.add_zero]
  have hs : fSum n (fun j => OrdDomain.mul OrdDomain.zero (x.cyc (modSub hn r j))) = OrdDomain.zero := by
    unfold fSum
    rw [finSum_congr _ _ (fun j => OrdDomain.zero_mul _)]
    exact finSum_zero _ _ (OrdDomain.zero_add _) n
  rw [hs, OrdDomain.add_zero]

theorem mul_one (hn : 0 < n) (x : RNI F n) : mul hn x one = x := by
  rw [mul_comm, one_mul]

theorem zero_mul (hn : 0 < n) (x : RNI F n) : mul hn zero x = zero := by
  apply ext (OrdDomain.zero_mul _)
  intro r
  simp only [mul, zero]
  rw [OrdDomain.zero_mul, OrdDomain.zero_mul, OrdDomain.zero_add]
  unfold fSum
  rw [finSum_congr _ _ (fun j => OrdDomain.zero_mul _)]
  rw [finSum_zero _ _ (OrdDomain.zero_add _) n, OrdDomain.zero_add]

theorem mul_zero (hn : 0 < n) (x : RNI F n) : mul hn x zero = zero := by
  rw [mul_comm, zero_mul]

theorem left_distrib (hn : 0 < n) (x y z : RNI F n) :
    mul hn x (add y z) = add (mul hn x y) (mul hn x z) := by
  apply ext_phi hn (OrdDomain.left_distrib _ _ _)
  intro r
  rw [phiCyc_mul, phiCyc_add, phiCyc_mul, phiCyc_mul]
  rw [← finSum_add _ _ OrdDomain.add_comm OrdDomain.add_assoc OrdDomain.zero_add]
  apply finSum_congr
  intro j
  rw [phiCyc_add, OrdDomain.left_distrib]

theorem right_distrib (hn : 0 < n) (x y z : RNI F n) :
    mul hn (add x y) z = add (mul hn x z) (mul hn y z) := by
  rw [mul_comm, left_distrib, mul_comm hn z x, mul_comm hn z y]

theorem mul_neg (hn : 0 < n) (x y : RNI F n) : mul hn x (neg y) = neg (mul hn x y) := by
  have h : add (mul hn x y) (mul hn x (neg y)) = zero := by
    rw [← left_distrib, add_neg_cancel, mul_zero]
  have h1 := congrArg (add (neg (mul hn x y))) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
  exact h1

theorem neg_mul (hn : 0 < n) (x y : RNI F n) : mul hn (neg x) y = neg (mul hn x y) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_sub (hn : 0 < n) (x y z : RNI F n) :
    mul hn x (sub y z) = sub (mul hn x y) (mul hn x z) := by
  unfold sub; rw [left_distrib, mul_neg]

theorem sub_mul (hn : 0 < n) (x y z : RNI F n) :
    mul hn (sub x y) z = sub (mul hn x z) (mul hn y z) := by
  unfold sub; rw [right_distrib, neg_mul]

/-! ### Involution `*` Properties -/

theorem phiCyc_star (hn : 0 < n) (x : RNI F n) (r : Fin n) :
    phiCyc hn (star hn x) r = phiCyc hn x (modNeg hn r) := by
  unfold phiCyc star
  have hiff : r = finZero hn ↔ modNeg hn r = finZero hn := by
    constructor
    · intro h; rw [h]; apply Fin.ext; simp [finZero, modNeg, Nat.mod_self]
    · intro h
      have h1 := congrArg (modNeg hn) h
      rw [modNeg_modNeg] at h1
      rw [h1]; apply Fin.ext; simp [finZero, modNeg, Nat.mod_self]
  by_cases hr : r = finZero hn
  · have hr' : modNeg hn r = finZero hn := hiff.mp hr
    rw [if_pos_aux hr, if_pos_aux hr']
  · have hr' : ¬ (modNeg hn r = finZero hn) := fun h => hr (hiff.mpr h)
    rw [if_neg_aux hr, if_neg_aux hr']

theorem star_zero (hn : 0 < n) : star hn (zero : RNI F n) = zero :=
  ext rfl (fun _ => rfl)

theorem star_one (hn : 0 < n) : star hn (one : RNI F n) = one :=
  ext rfl (fun _ => rfl)

theorem star_add (hn : 0 < n) (x y : RNI F n) :
    star hn (add x y) = add (star hn x) (star hn y) :=
  ext rfl (fun _ => rfl)

theorem star_neg (hn : 0 < n) (x : RNI F n) :
    star hn (neg x) = neg (star hn x) :=
  ext rfl (fun _ => rfl)

theorem star_sub (hn : 0 < n) (x y : RNI F n) :
    star hn (sub x y) = sub (star hn x) (star hn y) :=
  ext rfl (fun _ => rfl)

omit [OrdDomain F] in
theorem star_star (hn : 0 < n) (x : RNI F n) :
    star hn (star hn x) = x :=
  ext rfl (fun r => by simp only [star, modNeg_modNeg])

theorem star_mul (hn : 0 < n) (x y : RNI F n) :
    star hn (mul hn x y) = mul hn (star hn x) (star hn y) := by
  apply ext_phi hn (show (star hn (mul hn x y)).a0 = (mul hn (star hn x) (star hn y)).a0 from rfl)
  intro r
  rw [phiCyc_star, phiCyc_mul, phiCyc_mul]
  unfold fSum
  have hbij := finSum_bij OrdDomain.zero OrdDomain.add
    OrdDomain.add_comm OrdDomain.add_assoc OrdDomain.zero_add
    (modNeg hn) (modNeg hn) (modNeg_modNeg hn) (modNeg_modNeg hn)
    (fun j => OrdDomain.mul (phiCyc hn x j) (phiCyc hn y (modSub hn (modNeg hn r) j)))
  rw [← hbij]
  apply finSum_congr
  intro j
  rw [phiCyc_star, phiCyc_star, modSub_modNeg]

omit [OrdDomain F] in
theorem star_eq_self_of_le_two (hn : 0 < n) (hn2 : n ≤ 2) (x : RNI F n) :
    star hn x = x :=
  ext rfl (fun r => by simp only [star, modNeg_eq_self_of_le_two hn hn2])

/-! ## Section 4: Faithful Positive Trace and Hermitian-Square Cone -/

/-- The canonical F-linear trace functional `tr(z) = a0 + (a0 + a_n) = z_scalar + (Φ_cyc z)(0)`. -/
def tr (hn : 0 < n) (x : RNI F n) : F :=
  OrdDomain.add x.a0 (phiCyc hn x (finZero hn))

theorem tr_zero (hn : 0 < n) : tr hn (zero : RNI F n) = OrdDomain.zero := by
  unfold tr phiCyc zero
  simp only [ite_true, OrdDomain.zero_add]

theorem tr_add (hn : 0 < n) (x y : RNI F n) :
    tr hn (add x y) = OrdDomain.add (tr hn x) (tr hn y) := by
  unfold tr
  rw [phiCyc_add]
  simp only [add]
  rw [OrdDomain.add_assoc, ← OrdDomain.add_assoc y.a0,
      OrdDomain.add_comm y.a0 (phiCyc hn x (finZero hn)),
      OrdDomain.add_assoc (phiCyc hn x (finZero hn)), ← OrdDomain.add_assoc]

theorem tr_neg (hn : 0 < n) (x : RNI F n) :
    tr hn (neg x) = OrdDomain.neg (tr hn x) := by
  symm
  apply OrdDomain.neg_eq_of_add_eq_zero
  rw [← tr_add, add_neg_cancel, tr_zero]

theorem tr_sub (hn : 0 < n) (x y : RNI F n) :
    tr hn (sub x y) = OrdDomain.sub (tr hn x) (tr hn y) := by
  unfold sub OrdDomain.sub
  rw [tr_add, tr_neg]

theorem tr_star (hn : 0 < n) (x : RNI F n) :
    tr hn (star hn x) = tr hn x := by
  unfold tr
  rw [phiCyc_star]
  have h0 : modNeg hn (finZero hn) = finZero hn := by
    apply Fin.ext; simp [modNeg, finZero, Nat.mod_self]
  rw [h0]; rfl

/-- Fundamental Trace Identity: `tr(z * z*) = a0^2 + ∑_j (Φ_cyc z)_j^2`. -/
theorem tr_mul_star (hn : 0 < n) (x : RNI F n) :
    tr hn (mul hn x (star hn x)) =
    OrdDomain.add (OrdDomain.mul x.a0 x.a0)
      (fSum n (fun j => OrdDomain.mul (phiCyc hn x j) (phiCyc hn x j))) := by
  unfold tr
  rw [phiCyc_mul]
  have ha0 : (mul hn x (star hn x)).a0 = OrdDomain.mul x.a0 x.a0 := rfl
  rw [ha0]
  congr 1
  unfold fSum
  apply finSum_congr
  intro j
  rw [phiCyc_star, modSub_zero_left, modNeg_modNeg]

theorem tr_mul_star_nonneg (hn : 0 < n) (x : RNI F n) :
    OrdDomain.le OrdDomain.zero (tr hn (mul hn x (star hn x))) := by
  rw [tr_mul_star]
  exact OrdDomain.add_nonneg (OrdDomain.sq_nonneg _)
    (fSum_nonneg _ (fun j => OrdDomain.sq_nonneg _))

theorem tr_mul_star_eq_zero_iff (hn : 0 < n) (x : RNI F n) :
    tr hn (mul hn x (star hn x)) = OrdDomain.zero ↔ x = zero := by
  constructor
  · intro h
    rw [tr_mul_star] at h
    have hnn1 := OrdDomain.sq_nonneg x.a0
    have hnn2 := fSum_nonneg (fun j => OrdDomain.mul (phiCyc hn x j) (phiCyc hn x j))
      (fun j => OrdDomain.sq_nonneg _)
    have ⟨h0, hs⟩ := OrdDomain.add_eq_zero_of_nonneg hnn1 hnn2 h
    have ha0 : x.a0 = OrdDomain.zero := (OrdDomain.sq_eq_zero_iff _).mp h0
    have hphi := fSum_eq_zero_of_nonneg _ (fun j => OrdDomain.sq_nonneg _) hs
    apply ext_phi hn ha0
    intro r
    have hzr : phiCyc hn (zero : RNI F n) r = OrdDomain.zero := by
      unfold phiCyc zero
      by_cases hr : r = finZero hn
      · simp [hr, OrdDomain.zero_add]
      · simp [hr]
    rw [hzr]
    exact (OrdDomain.sq_eq_zero_iff _).mp (hphi r)
  · intro h
    rw [h, star_zero, mul_zero, tr_zero]

theorem mul_star_eq_zero_iff (hn : 0 < n) (x : RNI F n) :
    mul hn x (star hn x) = zero ↔ x = zero := by
  constructor
  · intro h
    have ht : tr hn (mul hn x (star hn x)) = OrdDomain.zero := by rw [h, tr_zero]
    exact (tr_mul_star_eq_zero_iff hn x).mp ht
  · intro h; rw [h, star_zero, mul_zero]

/-- Sum of Hermitian squares `∑_{z ∈ L} z * z*`. -/
def sumHermSq (hn : 0 < n) : List (RNI F n) → RNI F n
  | [] => zero
  | z :: zs => add (mul hn z (star hn z)) (sumHermSq hn zs)

theorem sumHermSq_append (hn : 0 < n) (L1 L2 : List (RNI F n)) :
    sumHermSq hn (L1 ++ L2) = add (sumHermSq hn L1) (sumHermSq hn L2) := by
  induction L1 with
  | nil => simp only [List.nil_append, sumHermSq, zero_add]
  | cons z zs ih => simp only [List.cons_append, sumHermSq, ih, add_assoc]

theorem sumHermSq_star (hn : 0 < n) (L : List (RNI F n)) :
    star hn (sumHermSq hn L) = sumHermSq hn L := by
  induction L with
  | nil => exact star_zero hn
  | cons z zs ih =>
    simp only [sumHermSq]
    rw [star_add, star_mul, star_star, mul_comm hn (star hn z) z, ih]

theorem tr_sumHermSq_nonneg (hn : 0 < n) (L : List (RNI F n)) :
    OrdDomain.le OrdDomain.zero (tr hn (sumHermSq hn L)) := by
  induction L with
  | nil => simp only [sumHermSq, tr_zero]; exact OrdDomain.le_refl _
  | cons z zs ih =>
    simp only [sumHermSq, tr_add]
    exact OrdDomain.add_nonneg (tr_mul_star_nonneg hn z) ih

theorem sumHermSq_eq_zero_of_tr_zero (hn : 0 < n) (L : List (RNI F n))
    (h : tr hn (sumHermSq hn L) = OrdDomain.zero) :
    ∀ z ∈ L, z = zero := by
  induction L with
  | nil => intro z hz; cases hz
  | cons w ws ih =>
    simp only [sumHermSq, tr_add] at h
    have ⟨hw, hws⟩ := OrdDomain.add_eq_zero_of_nonneg
      (tr_mul_star_nonneg hn w) (tr_sumHermSq_nonneg hn ws) h
    intro z hz
    cases hz with
    | head => exact (tr_mul_star_eq_zero_iff hn w).mp hw
    | tail _ hmem => exact ih hws z hmem

theorem sumHermSq_eq_zero_iff_all_zero (hn : 0 < n) (L : List (RNI F n)) :
    sumHermSq hn L = zero ↔ ∀ z ∈ L, z = zero := by
  constructor
  · intro h
    apply sumHermSq_eq_zero_of_tr_zero hn L
    rw [h, tr_zero]
  · intro hall
    induction L with
    | nil => rfl
    | cons w ws ih =>
      simp only [sumHermSq]
      have hw : w = zero := hall w (List.Mem.head ws)
      have hws : sumHermSq hn ws = zero := ih (fun z hz => hall z (List.Mem.tail w hz))
      rw [hw, star_zero, mul_zero, hws, zero_add]

/-- The Hermitian-square positive cone `P_n(F) ⊆ F_n(I)`. -/
def PosCone (hn : 0 < n) (p : RNI F n) : Prop :=
  ∃ L : List (RNI F n), p = sumHermSq hn L

/-- Ring-compatible partial order `x ≤_P y :↔ y - x ∈ P_n(F)`. -/
def rniLe (hn : 0 < n) (x y : RNI F n) : Prop :=
  PosCone hn (sub y x)

theorem posCone_zero (hn : 0 < n) : PosCone hn (zero : RNI F n) := ⟨[], rfl⟩

theorem posCone_hermSq (hn : 0 < n) (z : RNI F n) :
    PosCone hn (mul hn z (star hn z)) :=
  ⟨[z], by simp only [sumHermSq, add_zero]⟩

theorem posCone_one (hn : 0 < n) : PosCone hn (one : RNI F n) := by
  have h := posCone_hermSq hn (one : RNI F n)
  rw [star_one, one_mul] at h
  exact h

theorem posCone_add (hn : 0 < n) {p q : RNI F n}
    (hp : PosCone hn p) (hq : PosCone hn q) : PosCone hn (add p q) := by
  rcases hp with ⟨L1, rfl⟩
  rcases hq with ⟨L2, rfl⟩
  exact ⟨L1 ++ L2, (sumHermSq_append hn L1 L2).symm⟩

theorem posCone_mul_hermSq (hn : 0 < n) (w : RNI F n) (L : List (RNI F n)) :
    mul hn (mul hn w (star hn w)) (sumHermSq hn L) =
    sumHermSq hn (L.map (fun z => mul hn w z)) := by
  induction L with
  | nil => simp only [List.map, sumHermSq, mul_zero]
  | cons z zs ih =>
    simp only [List.map, sumHermSq]
    rw [left_distrib, ih]
    congr 1
    rw [star_mul]
    calc mul hn (mul hn w (star hn w)) (mul hn z (star hn z))
        = mul hn (mul hn w z) (mul hn (star hn w) (star hn z)) := by
          rw [mul_assoc, ← mul_assoc hn (star hn w) z, mul_comm hn (star hn w) z,
              mul_assoc hn z (star hn w), ← mul_assoc]

theorem posCone_mul (hn : 0 < n) {p q : RNI F n}
    (hp : PosCone hn p) (hq : PosCone hn q) : PosCone hn (mul hn p q) := by
  rcases hp with ⟨L1, rfl⟩
  rcases hq with ⟨L2, rfl⟩
  induction L1 with
  | nil => simp only [sumHermSq, zero_mul]; exact posCone_zero hn
  | cons w ws ih =>
    simp only [sumHermSq]
    rw [right_distrib]
    exact posCone_add hn ⟨L2.map (fun z => mul hn w z), posCone_mul_hermSq hn w L2⟩ ih

theorem posCone_self_adjoint (hn : 0 < n) {p : RNI F n} (hp : PosCone hn p) :
    star hn p = p := by
  rcases hp with ⟨L, rfl⟩
  exact sumHermSq_star hn L

theorem posCone_tr_nonneg (hn : 0 < n) {p : RNI F n} (hp : PosCone hn p) :
    OrdDomain.le OrdDomain.zero (tr hn p) := by
  rcases hp with ⟨L, rfl⟩
  exact tr_sumHermSq_nonneg hn L

theorem posCone_tr_eq_zero (hn : 0 < n) {p : RNI F n} (hp : PosCone hn p)
    (ht : tr hn p = OrdDomain.zero) : p = zero := by
  rcases hp with ⟨L, rfl⟩
  exact (sumHermSq_eq_zero_iff_all_zero hn L).mpr (sumHermSq_eq_zero_of_tr_zero hn L ht)

/-- Pointedness of `P_n(F)`: `p ∈ P_n(F) ∧ -p ∈ P_n(F) → p = 0`. -/
theorem posCone_pointed (hn : 0 < n) {p : RNI F n}
    (hp : PosCone hn p) (hnp : PosCone hn (neg p)) : p = zero := by
  have h1 := posCone_tr_nonneg hn hp
  have h2 := posCone_tr_nonneg hn hnp
  rw [tr_neg] at h2
  have h3 := OrdDomain.nonpos_of_neg_nonneg h2
  exact posCone_tr_eq_zero hn hp (OrdDomain.le_antisymm h3 h1)

theorem rniLe_refl (hn : 0 < n) (x : RNI F n) : rniLe hn x x := by
  unfold rniLe; rw [sub_self]; exact posCone_zero hn

theorem rniLe_trans (hn : 0 < n) {x y z : RNI F n}
    (h1 : rniLe hn x y) (h2 : rniLe hn y z) : rniLe hn x z := by
  unfold rniLe at *
  have heq : sub z x = add (sub z y) (sub y x) := by
    unfold sub
    rw [add_assoc, ← add_assoc (neg y) y, neg_add_cancel, zero_add]
  rw [heq]
  exact posCone_add hn h2 h1

theorem rniLe_antisymm (hn : 0 < n) {x y : RNI F n}
    (h1 : rniLe hn x y) (h2 : rniLe hn y x) : x = y := by
  unfold rniLe at *
  have hneg : sub x y = neg (sub y x) := by
    unfold sub
    rw [neg_add, neg_neg, add_comm]
  rw [hneg] at h2
  have hz := posCone_pointed hn h1 h2
  exact (sub_eq_zero_iff.mp hz).symm

theorem rniLe_tr (hn : 0 < n) {x y : RNI F n} (h : rniLe hn x y) :
    OrdDomain.le (tr hn x) (tr hn y) := by
  have hnn := posCone_tr_nonneg hn h
  rw [tr_sub] at hnn
  have h1 := OrdDomain.add_le_add_right hnn (tr hn x)
  unfold OrdDomain.sub at h1
  rw [OrdDomain.zero_add, OrdDomain.add_assoc, OrdDomain.neg_add_cancel, OrdDomain.add_zero] at h1
  exact h1

/-! ### Universal Counterexample Element `I_1 - I_{n-1}` for `n ≥ 3` -/

/-- The element `I_1 - I_{n-1} ∈ F_n(I)` for `n ≥ 3`. -/
def counterElem (_hn3 : 3 ≤ n) : RNI F n :=
  ⟨OrdDomain.zero, fun r =>
    if r.val = 1 then OrdDomain.one
    else if r.val = n - 1 then OrdDomain.neg OrdDomain.one
    else OrdDomain.zero⟩

theorem counterElem_ne_zero (hn3 : 3 ≤ n) : counterElem (F := F) hn3 ≠ zero := by
  intro h
  have h1 := congrArg (fun x => x.cyc ⟨1, by omega⟩) h
  simp only [counterElem, zero, ite_true] at h1
  exact OrdDomain.zero_ne_one h1.symm

theorem tr_counterElem_sq (hn : 0 < n) (hn3 : 3 ≤ n) :
    tr hn (mul hn (counterElem (F := F) hn3) (counterElem hn3)) =
    OrdDomain.neg (OrdDomain.add OrdDomain.one OrdDomain.one) := by
  unfold tr
  rw [phiCyc_mul]
  have ha0 : (mul hn (counterElem (F := F) hn3) (counterElem hn3)).a0 = OrdDomain.zero :=
    OrdDomain.zero_mul OrdDomain.zero
  rw [ha0, OrdDomain.zero_add]
  have hphi : ∀ j : Fin n, phiCyc hn (counterElem (F := F) hn3) j =
      if j.val = 1 then OrdDomain.one
      else if j.val = n - 1 then OrdDomain.neg OrdDomain.one
      else OrdDomain.zero := by
    intro j
    unfold phiCyc counterElem
    by_cases hj0 : j = finZero hn
    · simp only [hj0, ite_true, OrdDomain.zero_add]
    · simp only [hj0, ite_false]
  let idx1 : Fin n := ⟨1, by omega⟩
  let idxN1 : Fin n := ⟨n - 1, by omega⟩
  have hterm : ∀ j : Fin n,
      OrdDomain.mul (phiCyc hn (counterElem (F := F) hn3) j)
        (phiCyc hn (counterElem (F := F) hn3) (modSub hn (finZero hn) j)) =
      OrdDomain.add
        (if j = idx1 then OrdDomain.neg OrdDomain.one else OrdDomain.zero)
        (if j = idxN1 then OrdDomain.neg OrdDomain.one else OrdDomain.zero) := by
    intro j
    rw [hphi, hphi, modSub_zero_left]
    by_cases h1 : j.val = 1
    · have hne : j.val ≠ n - 1 := by omega
      have hj1 : j = idx1 := Fin.ext h1
      have hjn : j ≠ idxN1 := fun heq => hne (congrArg Fin.val heq)
      have hmod : (modNeg hn j).val = n - 1 := by
        simp only [modNeg]; rw [h1, Nat.mod_eq_of_lt (by omega)]
      have hmod1 : (modNeg hn j).val ≠ 1 := by omega
      rw [if_pos_aux h1, if_neg_aux hmod1, if_pos_aux hmod, if_pos_aux hj1, if_neg_aux hjn,
          OrdDomain.one_mul, OrdDomain.add_zero]
    · by_cases h2 : j.val = n - 1
      · have hj1 : j ≠ idx1 := fun heq => h1 (congrArg Fin.val heq)
        have hjn : j = idxN1 := Fin.ext h2
        have hmod : (modNeg hn j).val = 1 := by
          simp only [modNeg]
          have : n - j.val = 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        rw [if_neg_aux h1, if_pos_aux h2, if_pos_aux hmod, if_neg_aux hj1, if_pos_aux hjn,
            OrdDomain.mul_one, OrdDomain.zero_add]
      · have hj1 : j ≠ idx1 := fun heq => h1 (congrArg Fin.val heq)
        have hjn : j ≠ idxN1 := fun heq => h2 (congrArg Fin.val heq)
        rw [if_neg_aux h1, if_neg_aux h2, if_neg_aux hj1, if_neg_aux hjn,
            OrdDomain.zero_mul, OrdDomain.zero_add]
  unfold fSum
  rw [finSum_congr _ _ hterm]
  rw [finSum_add _ _ OrdDomain.add_comm OrdDomain.add_assoc OrdDomain.zero_add]
  have s1 := finSum_single OrdDomain.zero OrdDomain.add OrdDomain.add_comm OrdDomain.zero_add
    idx1
    (fun j => if j = idx1 then OrdDomain.neg (OrdDomain.one : F) else OrdDomain.zero)
    (fun j hj => by simp only [hj, ite_false])
  have s2 := finSum_single OrdDomain.zero OrdDomain.add OrdDomain.add_comm OrdDomain.zero_add
    idxN1
    (fun j => if j = idxN1 then OrdDomain.neg (OrdDomain.one : F) else OrdDomain.zero)
    (fun j hj => by simp only [hj, ite_false])
  rw [s1, s2]
  simp only [ite_true]
  rw [← OrdDomain.neg_add]

theorem not_posCone_counterElem_sq (hn : 0 < n) (hn3 : 3 ≤ n) :
    ¬ PosCone hn (mul hn (counterElem (F := F) hn3) (counterElem hn3)) := by
  intro hpos
  have hnn := posCone_tr_nonneg hn hpos
  rw [tr_counterElem_sq hn hn3] at hnn
  exact OrdDomain.not_le_neg_two hnn

end RNI

/-! ## Section 5: n-Cyclic Refined Neutrosophic Vector Spaces and Inner Products (Open Problem 25) -/

abbrev RNVec (F : Type u) (n d : Nat) := Fin d → RNI F n

namespace RNVec

variable {F : Type u} [OrdDomain F] {n d : Nat}

def vzero : RNVec F n d := fun _ => RNI.zero

def vadd (X Y : RNVec F n d) : RNVec F n d := fun i => RNI.add (X i) (Y i)

def vneg (X : RNVec F n d) : RNVec F n d := fun i => RNI.neg (X i)

def vsub (X Y : RNVec F n d) : RNVec F n d := fun i => RNI.sub (X i) (Y i)

def vsmul (hn : 0 < n) (α : RNI F n) (X : RNVec F n d) : RNVec F n d :=
  fun i => RNI.mul hn α (X i)

abbrev rSum (k : Nat) (f : Fin k → RNI F n) : RNI F n :=
  finSum RNI.zero RNI.add k f

/-- Canonical `*`-Hermitian inner product `⟨X, Y⟩_* = ∑_i X_i · Y_i*`. -/
def ipStar (hn : 0 < n) (X Y : RNVec F n d) : RNI F n :=
  rSum d (fun i => RNI.mul hn (X i) (RNI.star hn (Y i)))

/-- Naive bilinear pairing `⟨X, Y⟩_bil = ∑_i X_i · Y_i`. -/
def ipBil (hn : 0 < n) (X Y : RNVec F n d) : RNI F n :=
  rSum d (fun i => RNI.mul hn (X i) (Y i))

/-! ### Complete Inner Product Axioms for `ipStar` (Open Problem 25) -/

theorem ipStar_add_left (hn : 0 < n) (X Y Z : RNVec F n d) :
    ipStar hn (vadd X Y) Z = RNI.add (ipStar hn X Z) (ipStar hn Y Z) := by
  unfold ipStar vadd
  rw [← finSum_add _ _ RNI.add_comm RNI.add_assoc RNI.zero_add]
  exact finSum_congr _ _ (fun i => RNI.right_distrib hn _ _ _)

theorem ipStar_smul_left (hn : 0 < n) (α : RNI F n) (X Y : RNVec F n d) :
    ipStar hn (vsmul hn α X) Y = RNI.mul hn α (ipStar hn X Y) := by
  unfold ipStar vsmul
  rw [finSum_hom RNI.zero RNI.add RNI.zero RNI.add (RNI.mul hn α)
    (RNI.mul_zero hn α) (fun a b => RNI.left_distrib hn α a b)]
  exact finSum_congr _ _ (fun i => RNI.mul_assoc hn _ _ _)

theorem ipStar_neg_left (hn : 0 < n) (X Y : RNVec F n d) :
    ipStar hn (vneg X) Y = RNI.neg (ipStar hn X Y) := by
  unfold ipStar vneg
  rw [finSum_hom RNI.zero RNI.add RNI.zero RNI.add RNI.neg RNI.neg_zero RNI.neg_add]
  exact finSum_congr _ _ (fun i => RNI.neg_mul hn _ _)

theorem ipStar_sub_left (hn : 0 < n) (X Y Z : RNVec F n d) :
    ipStar hn (vsub X Y) Z = RNI.sub (ipStar hn X Z) (ipStar hn Y Z) := by
  have h : vsub X Y = vadd X (vneg Y) := rfl
  rw [h, ipStar_add_left, ipStar_neg_left]; rfl

theorem ipStar_symm (hn : 0 < n) (X Y : RNVec F n d) :
    ipStar hn Y X = RNI.star hn (ipStar hn X Y) := by
  unfold ipStar
  rw [finSum_hom RNI.zero RNI.add RNI.zero RNI.add (RNI.star hn)
    (RNI.star_zero hn) (RNI.star_add hn)]
  apply finSum_congr
  intro i
  rw [RNI.star_mul, RNI.star_star, RNI.mul_comm]

theorem ipStar_add_right (hn : 0 < n) (X Y Z : RNVec F n d) :
    ipStar hn X (vadd Y Z) = RNI.add (ipStar hn X Y) (ipStar hn X Z) := by
  rw [← RNI.star_star hn (ipStar hn X (vadd Y Z)), ← ipStar_symm,
      ipStar_add_left, RNI.star_add, ipStar_symm hn X Y, ipStar_symm hn X Z,
      RNI.star_star, RNI.star_star]

theorem ipStar_smul_right (hn : 0 < n) (α : RNI F n) (X Y : RNVec F n d) :
    ipStar hn X (vsmul hn α Y) = RNI.mul hn (RNI.star hn α) (ipStar hn X Y) := by
  rw [← RNI.star_star hn (ipStar hn X (vsmul hn α Y)), ← ipStar_symm,
      ipStar_smul_left, RNI.star_mul, ipStar_symm hn X Y, RNI.star_star]

theorem ipStar_sub_right (hn : 0 < n) (X Y Z : RNVec F n d) :
    ipStar hn X (vsub Y Z) = RNI.sub (ipStar hn X Y) (ipStar hn X Z) := by
  rw [← RNI.star_star hn (ipStar hn X (vsub Y Z)), ← ipStar_symm,
      ipStar_sub_left, RNI.star_sub, ipStar_symm hn X Y, ipStar_symm hn X Z,
      RNI.star_star, RNI.star_star]

def vecToList : (k : Nat) → (Fin k → RNI F n) → List (RNI F n)
  | 0, _ => []
  | k + 1, X => X ⟨k, Nat.lt_succ_self k⟩ :: vecToList k (fun i => X i.castSucc)

theorem ipStar_self_eq_sumHermSq (hn : 0 < n) :
    ∀ (k : Nat) (X : RNVec F n k),
    ipStar hn X X = RNI.sumHermSq hn (vecToList k X)
  | 0, _ => rfl
  | k + 1, X => by
    unfold ipStar rSum
    simp only [finSum, vecToList, RNI.sumHermSq]
    rw [RNI.add_comm]
    congr 1
    exact ipStar_self_eq_sumHermSq hn k (fun i => X i.castSucc)

theorem ipStar_self_pos (hn : 0 < n) (X : RNVec F n d) :
    RNI.PosCone hn (ipStar hn X X) :=
  ⟨vecToList d X, ipStar_self_eq_sumHermSq hn d X⟩

theorem ipStar_self_tr_nonneg (hn : 0 < n) (X : RNVec F n d) :
    OrdDomain.le OrdDomain.zero (RNI.tr hn (ipStar hn X X)) :=
  RNI.posCone_tr_nonneg hn (ipStar_self_pos hn X)

omit [OrdDomain F] in
theorem mem_vecToList : ∀ (k : Nat) (X : RNVec F n k) (i : Fin k),
    X i ∈ vecToList k X
  | 0, _, i => Fin.elim0 i
  | k + 1, X, i => by
    simp only [vecToList]
    by_cases hik : i.val = k
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      rw [hi]; exact List.Mem.head _
    · have hlt : i.val < k := by omega
      exact List.Mem.tail _ (mem_vecToList k (fun j => X j.castSucc) ⟨i.val, hlt⟩)

/-- Strict positive definiteness of `ipStar`: `⟨X, X⟩_* = 0 ↔ X = 0`. -/
theorem ipStar_self_eq_zero_iff (hn : 0 < n) (X : RNVec F n d) :
    ipStar hn X X = RNI.zero ↔ X = vzero := by
  constructor
  · intro h
    rw [ipStar_self_eq_sumHermSq] at h
    have hall := (RNI.sumHermSq_eq_zero_iff_all_zero hn (vecToList d X)).mp h
    funext i
    exact hall (X i) (mem_vecToList d X i)
  · intro h
    rw [h]
    unfold ipStar vzero rSum
    rw [finSum_congr _ _ (fun _ => by rw [RNI.star_zero, RNI.mul_zero])]
    exact finSum_zero _ _ (RNI.zero_add _) d

theorem ipBil_eq_ipStar_of_le_two (hn : 0 < n) (hn2 : n ≤ 2) (X Y : RNVec F n d) :
    ipBil hn X Y = ipStar hn X Y := by
  unfold ipBil ipStar
  exact finSum_congr _ _ (fun i => by rw [RNI.star_eq_self_of_le_two hn hn2])

/-- Failure of positivity for `ipBil` whenever `n ≥ 3` and `d ≥ 1`. -/
theorem ipBil_not_pos_of_ge_three (hn : 0 < n) (hn3 : 3 ≤ n) (hd : 1 ≤ d) :
    ∃ X : RNVec F n d, X ≠ vzero ∧ ¬ RNI.PosCone hn (ipBil hn X X) := by
  let X : RNVec F n d := fun i => if i.val = 0 then RNI.counterElem hn3 else RNI.zero
  refine ⟨X, ?_, ?_⟩
  · intro h
    have h0 := congrFun h ⟨0, by omega⟩
    simp only [X, vzero, ite_true] at h0
    exact RNI.counterElem_ne_zero hn3 h0
  · have hip : ipBil hn X X = RNI.mul hn (RNI.counterElem hn3) (RNI.counterElem hn3) := by
      unfold ipBil rSum
      have hs := finSum_single RNI.zero RNI.add RNI.add_comm RNI.zero_add
        ⟨0, by omega⟩ (fun i => RNI.mul hn (X i) (X i))
        (fun i hi => by
          have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
          simp only [X, hne, ite_false, RNI.mul_zero])
      rw [hs]
      simp only [X, ite_true]
    rw [hip]
    exact RNI.not_posCone_counterElem_sq hn hn3

/-! ## Section 6: Cauchy-Schwarz Inequality & Exact Dichotomy (Open Problem 28) -/

/-- List of all `2 × 2` minors `X_i Y_j - X_j Y_i` for `0 ≤ i < j < d`. -/
def minorStep (hn : 0 < n) (x y : RNI F n) : (k : Nat) → RNVec F n k → RNVec F n k → List (RNI F n)
  | 0, _, _ => []
  | k + 1, X, Y =>
    RNI.sub (RNI.mul hn (X ⟨k, Nat.lt_succ_self k⟩) y) (RNI.mul hn x (Y ⟨k, Nat.lt_succ_self k⟩)) ::
    minorStep hn x y k (fun i => X i.castSucc) (fun i => Y i.castSucc)

def minorList (hn : 0 < n) : (k : Nat) → RNVec F n k → RNVec F n k → List (RNI F n)
  | 0, _, _ => []
  | k + 1, X, Y =>
    minorList hn k (fun i => X i.castSucc) (fun i => Y i.castSucc) ++
    minorStep hn (X ⟨k, Nat.lt_succ_self k⟩) (Y ⟨k, Nat.lt_succ_self k⟩)
      k (fun i => X i.castSucc) (fun i => Y i.castSucc)

theorem sumHermSq_minorStep (hn : 0 < n) (x y : RNI F n) :
    ∀ (k : Nat) (X Y : RNVec F n k),
    RNI.sumHermSq hn (minorStep hn x y k X Y) =
    RNI.sub
      (RNI.add
        (RNI.mul hn (ipStar hn X X) (RNI.mul hn y (RNI.star hn y)))
        (RNI.mul hn (RNI.mul hn x (RNI.star hn x)) (ipStar hn Y Y)))
      (RNI.add
        (RNI.mul hn (ipStar hn X Y) (RNI.mul hn y (RNI.star hn x)))
        (RNI.mul hn (RNI.mul hn x (RNI.star hn y)) (ipStar hn Y X)))
  | 0, _, _ => by
    simp only [minorStep, RNI.sumHermSq, ipStar, rSum, finSum,
      RNI.zero_mul, RNI.mul_zero, RNI.zero_add, RNI.sub_self]
  | k + 1, X, Y => by
    let a := X ⟨k, Nat.lt_succ_self k⟩
    let b := Y ⟨k, Nat.lt_succ_self k⟩
    let X' : RNVec F n k := fun i => X i.castSucc
    let Y' : RNVec F n k := fun i => Y i.castSucc
    have ih := sumHermSq_minorStep hn x y k X' Y'
    simp only [minorStep, RNI.sumHermSq]
    rw [ih]
    -- Expand single minor `(a*y - x*b)(a*y - x*b)*`
    have hsingle :
        RNI.mul hn (RNI.sub (RNI.mul hn a y) (RNI.mul hn x b))
          (RNI.star hn (RNI.sub (RNI.mul hn a y) (RNI.mul hn x b))) =
        RNI.sub
          (RNI.add
            (RNI.mul hn (RNI.mul hn a (RNI.star hn a)) (RNI.mul hn y (RNI.star hn y)))
            (RNI.mul hn (RNI.mul hn x (RNI.star hn x)) (RNI.mul hn b (RNI.star hn b))))
          (RNI.add
            (RNI.mul hn (RNI.mul hn a (RNI.star hn b)) (RNI.mul hn y (RNI.star hn x)))
            (RNI.mul hn (RNI.mul hn x (RNI.star hn y)) (RNI.mul hn b (RNI.star hn a)))) := by
      rw [RNI.star_sub, RNI.star_mul, RNI.star_mul, RNI.sub_mul, RNI.mul_sub, RNI.mul_sub]
      -- Simplify the 4 products via commutativity & associativity
      have p1 : RNI.mul hn (RNI.mul hn a y) (RNI.mul hn (RNI.star hn a) (RNI.star hn y)) =
          RNI.mul hn (RNI.mul hn a (RNI.star hn a)) (RNI.mul hn y (RNI.star hn y)) := by
        rw [RNI.mul_assoc, ← RNI.mul_assoc hn y, RNI.mul_comm hn y (RNI.star hn a),
            RNI.mul_assoc hn (RNI.star hn a), ← RNI.mul_assoc]
      have p2 : RNI.mul hn (RNI.mul hn a y) (RNI.mul hn (RNI.star hn x) (RNI.star hn b)) =
          RNI.mul hn (RNI.mul hn a (RNI.star hn b)) (RNI.mul hn y (RNI.star hn x)) := by
        rw [RNI.mul_comm hn (RNI.star hn x) (RNI.star hn b),
            RNI.mul_assoc, ← RNI.mul_assoc hn y, RNI.mul_comm hn y (RNI.star hn b),
            RNI.mul_assoc hn (RNI.star hn b), ← RNI.mul_assoc]
      have p3 : RNI.mul hn (RNI.mul hn x b) (RNI.mul hn (RNI.star hn a) (RNI.star hn y)) =
          RNI.mul hn (RNI.mul hn x (RNI.star hn y)) (RNI.mul hn b (RNI.star hn a)) := by
        rw [RNI.mul_comm hn (RNI.star hn a) (RNI.star hn y),
            RNI.mul_assoc, ← RNI.mul_assoc hn b, RNI.mul_comm hn b (RNI.star hn y),
            RNI.mul_assoc hn (RNI.star hn y), ← RNI.mul_assoc]
      have p4 : RNI.mul hn (RNI.mul hn x b) (RNI.mul hn (RNI.star hn x) (RNI.star hn b)) =
          RNI.mul hn (RNI.mul hn x (RNI.star hn x)) (RNI.mul hn b (RNI.star hn b)) := by
        rw [RNI.mul_assoc, ← RNI.mul_assoc hn b, RNI.mul_comm hn b (RNI.star hn x),
            RNI.mul_assoc hn (RNI.star hn x), ← RNI.mul_assoc]
      rw [p1, p2, p3, p4]
      unfold RNI.sub
      rw [RNI.neg_add, RNI.neg_add, RNI.neg_neg]
      have hrearr : ∀ (A B C D : RNI F n),
          RNI.add (RNI.add A (RNI.neg B)) (RNI.add (RNI.neg C) D) =
          RNI.add (RNI.add A D) (RNI.add (RNI.neg B) (RNI.neg C)) := by
        intro A B C D
        rw [RNI.add_comm (RNI.neg C) D, RNI.add_assoc, ← RNI.add_assoc (RNI.neg B) D,
            RNI.add_comm (RNI.neg B) D, RNI.add_assoc D (RNI.neg B), ← RNI.add_assoc]
      exact hrearr _ _ _ _
    rw [hsingle]
    -- Now combine with the `k+1` expansion of `ipStar`
    have hXX : ipStar hn X X = RNI.add (ipStar hn X' X') (RNI.mul hn a (RNI.star hn a)) := rfl
    have hYY : ipStar hn Y Y = RNI.add (ipStar hn Y' Y') (RNI.mul hn b (RNI.star hn b)) := rfl
    have hXY : ipStar hn X Y = RNI.add (ipStar hn X' Y') (RNI.mul hn a (RNI.star hn b)) := rfl
    have hYX : ipStar hn Y X = RNI.add (ipStar hn Y' X') (RNI.mul hn b (RNI.star hn a)) := rfl
    rw [hXX, hYY, hXY, hYX]
    rw [RNI.right_distrib, RNI.left_distrib, RNI.right_distrib, RNI.left_distrib]
    unfold RNI.sub
    rw [RNI.neg_add, RNI.neg_add, RNI.neg_add, RNI.neg_add, RNI.neg_add]
    have rearrange : ∀ (u1 u2 u3 u4 v1 v2 v3 v4 : RNI F n),
        RNI.add (RNI.add (RNI.add u1 u2) (RNI.add u3 u4))
                (RNI.add (RNI.add v1 v2) (RNI.add v3 v4)) =
        RNI.add (RNI.add (RNI.add v1 u1) (RNI.add v2 u2))
                (RNI.add (RNI.add v3 u3) (RNI.add v4 u4)) := by
      intro u1 u2 u3 u4 v1 v2 v3 v4
      have h4 : ∀ p q r s : RNI F n,
          RNI.add (RNI.add p q) (RNI.add r s) = RNI.add (RNI.add p r) (RNI.add q s) := by
        intro p q r s
        rw [RNI.add_assoc, ← RNI.add_assoc q r s, RNI.add_comm q r, RNI.add_assoc r q s, ← RNI.add_assoc]
      rw [RNI.add_comm (RNI.add (RNI.add u1 u2) (RNI.add u3 u4)),
          h4 (RNI.add v1 v2) (RNI.add v3 v4) (RNI.add u1 u2) (RNI.add u3 u4),
          h4 v1 v2 u1 u2, h4 v3 v4 u3 u4]
    exact rearrange _ _ _ _ _ _ _ _

/-- **Exact Lagrange Identity** in `F_n(I)` for all `n ≥ 1` and all dimensions `d`:
    `⟨X, X⟩_* ⟨Y, Y⟩_* - ⟨X, Y⟩_* ⟨Y, X⟩_* = ∑_{i < j} (X_i Y_j - X_j Y_i)(X_i Y_j - X_j Y_i)*`. -/
theorem lagrange_identity (hn : 0 < n) :
    ∀ (k : Nat) (X Y : RNVec F n k),
    RNI.sub (RNI.mul hn (ipStar hn X X) (ipStar hn Y Y))
            (RNI.mul hn (ipStar hn X Y) (ipStar hn Y X)) =
    RNI.sumHermSq hn (minorList hn k X Y)
  | 0, _, _ => by
    simp only [minorList, RNI.sumHermSq, ipStar, rSum, finSum, RNI.zero_mul, RNI.sub_self]
  | k + 1, X, Y => by
    let x := X ⟨k, Nat.lt_succ_self k⟩
    let y := Y ⟨k, Nat.lt_succ_self k⟩
    let X' : RNVec F n k := fun i => X i.castSucc
    let Y' : RNVec F n k := fun i => Y i.castSucc
    simp only [minorList, RNI.sumHermSq_append]
    rw [← lagrange_identity hn k X' Y', sumHermSq_minorStep hn x y k X' Y']
    have hXX : ipStar hn X X = RNI.add (ipStar hn X' X') (RNI.mul hn x (RNI.star hn x)) := rfl
    have hYY : ipStar hn Y Y = RNI.add (ipStar hn Y' Y') (RNI.mul hn y (RNI.star hn y)) := rfl
    have hXY : ipStar hn X Y = RNI.add (ipStar hn X' Y') (RNI.mul hn x (RNI.star hn y)) := rfl
    have hYX : ipStar hn Y X = RNI.add (ipStar hn Y' X') (RNI.mul hn y (RNI.star hn x)) := rfl
    rw [hXX, hYY, hXY, hYX]
    rw [RNI.left_distrib, RNI.right_distrib, RNI.right_distrib]
    rw [RNI.left_distrib, RNI.right_distrib, RNI.right_distrib]
    have hcancel :
        RNI.mul hn (RNI.mul hn x (RNI.star hn x)) (RNI.mul hn y (RNI.star hn y)) =
        RNI.mul hn (RNI.mul hn x (RNI.star hn y)) (RNI.mul hn y (RNI.star hn x)) := by
      rw [RNI.mul_assoc, ← RNI.mul_assoc hn (RNI.star hn x),
          RNI.mul_comm hn (RNI.star hn x) y, RNI.mul_assoc hn y,
          RNI.mul_comm hn (RNI.star hn x) (RNI.star hn y),
          ← RNI.mul_assoc hn y, RNI.mul_comm hn y (RNI.star hn y),
          RNI.mul_assoc hn (RNI.star hn y), ← RNI.mul_assoc]
    rw [hcancel]
    unfold RNI.sub
    have hsimp : ∀ (A B C P Q R E : RNI F n),
        RNI.add (RNI.add (RNI.add A C) (RNI.add B E))
                (RNI.neg (RNI.add (RNI.add P R) (RNI.add Q E))) =
        RNI.add (RNI.add A (RNI.neg P))
                (RNI.add (RNI.add B C) (RNI.neg (RNI.add Q R))) := by
      intro A B C P Q R E
      rw [RNI.neg_add, RNI.neg_add, RNI.neg_add, RNI.neg_add]
      have hE : RNI.add (RNI.add (RNI.add A C) (RNI.add B E))
                        (RNI.add (RNI.add (RNI.neg P) (RNI.neg R)) (RNI.add (RNI.neg Q) (RNI.neg E))) =
                RNI.add (RNI.add (RNI.add A C) B)
                        (RNI.add (RNI.add (RNI.neg P) (RNI.neg R)) (RNI.neg Q)) := by
        rw [← RNI.add_assoc (RNI.add A C) B E,
            ← RNI.add_assoc (RNI.add (RNI.neg P) (RNI.neg R)) (RNI.neg Q) (RNI.neg E),
            RNI.add_assoc (RNI.add (RNI.add A C) B) E,
            RNI.add_comm E,
            RNI.add_assoc (RNI.add (RNI.neg P) (RNI.neg R)) (RNI.neg Q) (RNI.neg E),
            ← RNI.add_assoc (RNI.add (RNI.neg P) (RNI.neg R)) (RNI.neg Q) (RNI.neg E),
            RNI.add_assoc (RNI.add (RNI.add (RNI.neg P) (RNI.neg R)) (RNI.neg Q)) (RNI.neg E) E,
            RNI.neg_add_cancel, RNI.add_zero]
      rw [hE]
      rw [RNI.add_assoc A C B, RNI.add_comm C B,
          RNI.add_assoc (RNI.neg P) (RNI.neg R) (RNI.neg Q), RNI.add_comm (RNI.neg R) (RNI.neg Q)]
      rw [RNI.add_assoc A (RNI.add B C), ← RNI.add_assoc (RNI.add B C) (RNI.neg P),
          RNI.add_comm (RNI.add B C) (RNI.neg P), RNI.add_assoc (RNI.neg P) (RNI.add B C),
          ← RNI.add_assoc]
    exact hsimp _ _ _ _ _ _ _

/-- **Universal `*`-Hermitian Cauchy-Schwarz Inequality (Open Problem 28):**
    For ALL `n ≥ 1`, ALL `d`, and ALL `X, Y ∈ V_n(I)`:
    `⟨X, Y⟩_* ⟨X, Y⟩_*^* ≤_P ⟨X, X⟩_* ⟨Y, Y⟩_*`. -/
theorem cauchy_schwarz_star (hn : 0 < n) (X Y : RNVec F n d) :
    RNI.rniLe hn
      (RNI.mul hn (ipStar hn X Y) (RNI.star hn (ipStar hn X Y)))
      (RNI.mul hn (ipStar hn X X) (ipStar hn Y Y)) := by
  unfold RNI.rniLe
  rw [← ipStar_symm]
  exact ⟨minorList hn d X Y, lagrange_identity hn d X Y⟩

/-- **Scalar Trace Cauchy-Schwarz Inequality:**
    `tr(⟨X, Y⟩_* ⟨X, Y⟩_*^*) ≤ tr(⟨X, X⟩_* ⟨Y, Y⟩_*)`. -/
theorem cauchy_schwarz_tr (hn : 0 < n) (X Y : RNVec F n d) :
    OrdDomain.le
      (RNI.tr hn (RNI.mul hn (ipStar hn X Y) (RNI.star hn (ipStar hn X Y))))
      (RNI.tr hn (RNI.mul hn (ipStar hn X X) (ipStar hn Y Y))) :=
  RNI.rniLe_tr hn (cauchy_schwarz_star hn X Y)

theorem mem_minorStep (hn : 0 < n) (x y : RNI F n) :
    ∀ (k : Nat) (X Y : RNVec F n k) (i : Fin k),
    RNI.sub (RNI.mul hn (X i) y) (RNI.mul hn x (Y i)) ∈ minorStep hn x y k X Y
  | 0, _, _, i => Fin.elim0 i
  | k + 1, X, Y, i => by
    simp only [minorStep]
    by_cases hik : i.val = k
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hik
      rw [hi]; exact List.Mem.head _
    · have hlt : i.val < k := by omega
      exact List.Mem.tail _ (mem_minorStep hn x y k (fun j => X j.castSucc) (fun j => Y j.castSucc) ⟨i.val, hlt⟩)

theorem mem_minorStep_iff (hn : 0 < n) (x y : RNI F n) :
    ∀ (k : Nat) (X Y : RNVec F n k) (z : RNI F n),
    z ∈ minorStep hn x y k X Y ↔
    ∃ i : Fin k, z = RNI.sub (RNI.mul hn (X i) y) (RNI.mul hn x (Y i))
  | 0, _, _, z => by
    simp only [minorStep]
    constructor
    · intro h; cases h
    · intro ⟨i, _⟩; exact Fin.elim0 i
  | k + 1, X, Y, z => by
    simp only [minorStep]
    constructor
    · intro h
      cases h with
      | head => exact ⟨⟨k, Nat.lt_succ_self k⟩, rfl⟩
      | tail _ hmem =>
        have ⟨i, hi⟩ := (mem_minorStep_iff hn x y k (fun j => X j.castSucc) (fun j => Y j.castSucc) z).mp hmem
        exact ⟨i.castSucc, hi⟩
    · intro ⟨i, hi⟩
      rw [hi]
      exact mem_minorStep hn x y (k + 1) X Y i

theorem mem_minorList_iff (hn : 0 < n) :
    ∀ (k : Nat) (X Y : RNVec F n k) (z : RNI F n),
    z ∈ minorList hn k X Y ↔
    ∃ (i j : Fin k), i.val < j.val ∧
      z = RNI.sub (RNI.mul hn (X i) (Y j)) (RNI.mul hn (X j) (Y i))
  | 0, _, _, z => by
    simp only [minorList]
    constructor
    · intro h; cases h
    · intro ⟨i, _⟩; exact Fin.elim0 i
  | k + 1, X, Y, z => by
    simp only [minorList, List.mem_append]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        have ⟨i, j, hij, hz⟩ := (mem_minorList_iff hn k (fun r => X r.castSucc) (fun r => Y r.castSucc) z).mp h1
        exact ⟨i.castSucc, j.castSucc, hij, hz⟩
      | inr h2 =>
        have ⟨i, hi⟩ := (mem_minorStep_iff hn (X ⟨k, Nat.lt_succ_self k⟩) (Y ⟨k, Nat.lt_succ_self k⟩)
          k (fun r => X r.castSucc) (fun r => Y r.castSucc) z).mp h2
        exact ⟨i.castSucc, ⟨k, Nat.lt_succ_self k⟩, i.isLt, hi⟩
    · intro ⟨i, j, hij, hz⟩
      by_cases hjk : j.val = k
      · right
        have hj : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hjk
        rw [hj] at hz
        have hilt : i.val < k := by omega
        exact (mem_minorStep_iff hn (X ⟨k, Nat.lt_succ_self k⟩) (Y ⟨k, Nat.lt_succ_self k⟩)
          k (fun r => X r.castSucc) (fun r => Y r.castSucc) z).mpr ⟨⟨i.val, hilt⟩, hz⟩
      · left
        have hjlt : j.val < k := by omega
        have hilt : i.val < k := by omega
        exact (mem_minorList_iff hn k (fun r => X r.castSucc) (fun r => Y r.castSucc) z).mpr
          ⟨⟨i.val, hilt⟩, ⟨j.val, hjlt⟩, hij, hz⟩

/-- **Exact Equality Characterization in Cauchy-Schwarz:**
    Equality holds iff all `2 × 2` minors `X_i Y_j - X_j Y_i` vanish. -/
theorem cauchy_schwarz_star_eq_iff (hn : 0 < n) (X Y : RNVec F n d) :
    RNI.mul hn (ipStar hn X Y) (RNI.star hn (ipStar hn X Y)) =
      RNI.mul hn (ipStar hn X X) (ipStar hn Y Y) ↔
    ∀ i j : Fin d, RNI.mul hn (X i) (Y j) = RNI.mul hn (X j) (Y i) := by
  rw [← ipStar_symm]
  constructor
  · intro heq i j
    have hsub : RNI.sub (RNI.mul hn (ipStar hn X X) (ipStar hn Y Y))
        (RNI.mul hn (ipStar hn X Y) (ipStar hn Y X)) = RNI.zero :=
      RNI.sub_eq_zero_iff.mpr heq.symm
    rw [lagrange_identity] at hsub
    have hall := (RNI.sumHermSq_eq_zero_iff_all_zero hn (minorList hn d X Y)).mp hsub
    by_cases hij : i.val < j.val
    · have hmem := (mem_minorList_iff hn d X Y _).mpr ⟨i, j, hij, rfl⟩
      exact RNI.sub_eq_zero_iff.mp (hall _ hmem)
    · by_cases hji : j.val < i.val
      · have hmem := (mem_minorList_iff hn d X Y _).mpr ⟨j, i, hji, rfl⟩
        exact (RNI.sub_eq_zero_iff.mp (hall _ hmem)).symm
      · have he : i = j := Fin.ext (by omega)
        rw [he]
  · intro hminors
    symm
    apply RNI.sub_eq_zero_iff.mp
    rw [lagrange_identity]
    apply (RNI.sumHermSq_eq_zero_iff_all_zero hn (minorList hn d X Y)).mpr
    intro z hz
    have ⟨i, j, _, hzij⟩ := (mem_minorList_iff hn d X Y z).mp hz
    rw [hzij, RNI.sub_eq_zero_iff]
    exact hminors i j

/-- **Positive Half of Bilinear Dichotomy (`n ≤ 2`):**
    For `n ∈ {1, 2}`, the naive bilinear Cauchy-Schwarz inequality holds. -/
theorem cauchy_schwarz_bil_of_le_two (hn : 0 < n) (hn2 : n ≤ 2) (X Y : RNVec F n d) :
    RNI.rniLe hn
      (RNI.mul hn (ipBil hn X Y) (ipBil hn X Y))
      (RNI.mul hn (ipBil hn X X) (ipBil hn Y Y)) := by
  rw [ipBil_eq_ipStar_of_le_two hn hn2 X Y,
      ipBil_eq_ipStar_of_le_two hn hn2 X X,
      ipBil_eq_ipStar_of_le_two hn hn2 Y Y]
  have h := cauchy_schwarz_star hn X Y
  rwa [RNI.star_eq_self_of_le_two hn hn2] at h

/-- **Negative Half of Bilinear Dichotomy (`n ≥ 3`):**
    For EVERY `n ≥ 3` and EVERY `d ≥ 2`, naive bilinear Cauchy-Schwarz FAILS. -/
theorem cauchy_schwarz_bil_fails_of_ge_three (hn : 0 < n) (hn3 : 3 ≤ n) (hd : 2 ≤ d) :
    ∃ X Y : RNVec F n d,
      ¬ RNI.rniLe hn
        (RNI.mul hn (ipBil hn X Y) (ipBil hn X Y))
        (RNI.mul hn (ipBil hn X X) (ipBil hn Y Y)) := by
  let X : RNVec F n d := fun i => if i.val = 0 then RNI.one else RNI.zero
  let Y : RNVec F n d := fun i => if i.val = 1 then RNI.counterElem hn3 else RNI.zero
  refine ⟨X, Y, ?_⟩
  have hXX : ipBil hn X X = RNI.one := by
    unfold ipBil rSum
    have hs := finSum_single RNI.zero RNI.add RNI.add_comm RNI.zero_add
      ⟨0, by omega⟩ (fun i => RNI.mul hn (X i) (X i))
      (fun i hi => by
        have hne : i.val ≠ 0 := fun hv => hi (Fin.ext hv)
        simp only [X, hne, ite_false, RNI.mul_zero])
    rw [hs]
    simp only [X, ite_true, RNI.one_mul]
  have hYY : ipBil hn Y Y = RNI.mul hn (RNI.counterElem hn3) (RNI.counterElem hn3) := by
    unfold ipBil rSum
    have hs := finSum_single RNI.zero RNI.add RNI.add_comm RNI.zero_add
      ⟨1, by omega⟩ (fun i => RNI.mul hn (Y i) (Y i))
      (fun i hi => by
        have hne : i.val ≠ 1 := fun hv => hi (Fin.ext hv)
        simp only [Y, hne, ite_false, RNI.mul_zero])
    rw [hs]
    simp only [Y, ite_true]
  have hXY : ipBil hn X Y = RNI.zero := by
    unfold ipBil rSum
    have hzero_term : ∀ i : Fin d, RNI.mul hn (X i) (Y i) = RNI.zero := by
      intro i
      by_cases h0 : i.val = 0
      · have h1 : i.val ≠ 1 := by omega
        show RNI.mul hn (if i.val = 0 then RNI.one else RNI.zero)
          (if i.val = 1 then RNI.counterElem hn3 else RNI.zero) = RNI.zero
        rw [if_pos_aux h0, if_neg_aux h1, RNI.mul_zero]
      · show RNI.mul hn (if i.val = 0 then RNI.one else RNI.zero)
          (if i.val = 1 then RNI.counterElem hn3 else RNI.zero) = RNI.zero
        rw [if_neg_aux h0, RNI.zero_mul]
    rw [finSum_congr _ _ hzero_term]
    exact finSum_zero _ _ (RNI.zero_add _) d
  unfold RNI.rniLe
  rw [hXX, hYY, hXY, RNI.one_mul, RNI.mul_zero, RNI.sub_zero]
  exact RNI.not_posCone_counterElem_sq hn hn3

/-! ## Section 7: Parseval's Identity, Plancherel's Identity, and Bessel's Inequality (Open Problem 29) -/

/-- `F_n(I)`-orthonormal family with respect to `ipStar`. -/
def IsOrthonormalStar (hn : 0 < n) (E : Fin m → RNVec F n d) : Prop :=
  ∀ p q : Fin m, ipStar hn (E p) (E q) = if p = q then RNI.one else RNI.zero

/-- `F_n(I)`-orthonormal family with respect to `ipBil`. -/
def IsOrthonormalBil (hn : 0 < n) (E : Fin m → RNVec F n d) : Prop :=
  ∀ p q : Fin m, ipBil hn (E p) (E q) = if p = q then RNI.one else RNI.zero

/-- Linear combination `∑_p c_p E_p` in `V_n(I)`. -/
def vlinComb (hn : 0 < n) {m : Nat} (c : Fin m → RNI F n) (E : Fin m → RNVec F n d) :
    RNVec F n d :=
  fun i => rSum m (fun p => RNI.mul hn (c p) (E p i))

theorem ipStar_vlinComb_left (hn : 0 < n) {m : Nat}
    (c : Fin m → RNI F n) (E : Fin m → RNVec F n d) (Y : RNVec F n d) :
    ipStar hn (vlinComb hn c E) Y =
    rSum m (fun p => RNI.mul hn (c p) (ipStar hn (E p) Y)) := by
  unfold ipStar vlinComb rSum
  have h1 : ∀ i : Fin d,
      RNI.mul hn (finSum RNI.zero RNI.add m (fun p => RNI.mul hn (c p) (E p i))) (RNI.star hn (Y i)) =
      finSum RNI.zero RNI.add m (fun p => RNI.mul hn (c p) (RNI.mul hn (E p i) (RNI.star hn (Y i)))) := by
    intro i
    rw [finSum_hom RNI.zero RNI.add RNI.zero RNI.add
      (fun a => RNI.mul hn a (RNI.star hn (Y i)))
      (RNI.zero_mul hn _) (fun a b => RNI.right_distrib hn a b _)]
    exact finSum_congr _ _ (fun p => RNI.mul_assoc hn _ _ _)
  rw [finSum_congr _ _ h1, finSum_comm _ _ RNI.add_comm RNI.add_assoc RNI.zero_add]
  apply finSum_congr
  intro p
  symm
  exact finSum_hom RNI.zero RNI.add RNI.zero RNI.add (RNI.mul hn (c p))
    (RNI.mul_zero hn _) (fun a b => RNI.left_distrib hn _ a b) _

theorem ipStar_vlinComb_right (hn : 0 < n) {m : Nat}
    (X : RNVec F n d) (c : Fin m → RNI F n) (E : Fin m → RNVec F n d) :
    ipStar hn X (vlinComb hn c E) =
    rSum m (fun p => RNI.mul hn (ipStar hn X (E p)) (RNI.star hn (c p))) := by
  rw [← RNI.star_star hn (ipStar hn X (vlinComb hn c E)), ← ipStar_symm,
      ipStar_vlinComb_left]
  unfold rSum
  rw [finSum_hom RNI.zero RNI.add RNI.zero RNI.add (RNI.star hn)
    (RNI.star_zero hn) (RNI.star_add hn)]
  apply finSum_congr
  intro p
  rw [RNI.star_mul, ipStar_symm, RNI.star_star, RNI.mul_comm]

/-- **Fourier Coefficient Recovery:** If `X = ∑_p c_p E_p` for an orthonormal family `E`,
    then `c_q = ⟨X, E_q⟩_*`. -/
theorem fourier_coeff_recovery (hn : 0 < n) {m : Nat}
    (E : Fin m → RNVec F n d) (hE : IsOrthonormalStar hn E)
    (c : Fin m → RNI F n) (q : Fin m) :
    ipStar hn (vlinComb hn c E) (E q) = c q := by
  rw [ipStar_vlinComb_left]
  unfold rSum
  have hs := finSum_single RNI.zero RNI.add RNI.add_comm RNI.zero_add q
    (fun p => RNI.mul hn (c p) (ipStar hn (E p) (E q)))
    (fun p hp => by rw [hE p q]; simp only [hp, ite_false, RNI.mul_zero])
  rw [hs, hE q q]
  simp only [ite_true]
  exact RNI.mul_one hn (c q)

/-- **Bessel's Identity** for any `F_n(I)`-orthonormal family `E`:
    `⟨X, X⟩_* - ∑_p ⟨X, E_p⟩_* ⟨X, E_p⟩_*^* = ⟨X - ∑_p ⟨X, E_p⟩_* E_p, X - ∑_p ⟨X, E_p⟩_* E_p⟩_*`. -/
theorem bessel_identity (hn : 0 < n) {m : Nat}
    (E : Fin m → RNVec F n d) (hE : IsOrthonormalStar hn E) (X : RNVec F n d) :
    let c : Fin m → RNI F n := fun p => ipStar hn X (E p)
    let R : RNVec F n d := vsub X (vlinComb hn c E)
    RNI.sub (ipStar hn X X) (rSum m (fun p => RNI.mul hn (c p) (RNI.star hn (c p)))) =
    ipStar hn R R := by
  intro c R
  have hS : rSum m (fun p => RNI.mul hn (c p) (RNI.star hn (c p))) =
      ipStar hn (vlinComb hn c E) (vlinComb hn c E) := by
    rw [ipStar_vlinComb_right]
    apply finSum_congr
    intro p
    rw [fourier_coeff_recovery hn E hE c p]
  have hXR : ipStar hn X (vlinComb hn c E) =
      rSum m (fun p => RNI.mul hn (c p) (RNI.star hn (c p))) :=
    ipStar_vlinComb_right hn X c E
  have hRX : ipStar hn (vlinComb hn c E) X =
      rSum m (fun p => RNI.mul hn (c p) (RNI.star hn (c p))) := by
    rw [ipStar_vlinComb_left]
    apply finSum_congr
    intro p
    rw [ipStar_symm]
  show RNI.sub (ipStar hn X X) (rSum m (fun p => RNI.mul hn (c p) (RNI.star hn (c p)))) =
    ipStar hn (vsub X (vlinComb hn c E)) (vsub X (vlinComb hn c E))
  rw [ipStar_sub_left, ipStar_sub_right, ipStar_sub_right, hXR, hRX, ← hS]
  unfold RNI.sub
  rw [RNI.neg_add, RNI.neg_neg, RNI.add_assoc, ← RNI.add_assoc (RNI.neg _),
      RNI.add_comm (RNI.neg _) (RNI.neg _), RNI.add_assoc, RNI.neg_add_cancel, RNI.add_zero]

/-- **Bessel's Inequality** for all `n ≥ 1` and any `F_n(I)`-orthonormal family `E`. -/
theorem bessel_inequality (hn : 0 < n) {m : Nat}
    (E : Fin m → RNVec F n d) (hE : IsOrthonormalStar hn E) (X : RNVec F n d) :
    RNI.rniLe hn
      (rSum m (fun p => RNI.mul hn (ipStar hn X (E p)) (RNI.star hn (ipStar hn X (E p)))))
      (ipStar hn X X) := by
  unfold RNI.rniLe
  rw [bessel_identity hn E hE X]
  exact ipStar_self_pos hn _

/-- **Bessel Equality Characterization:** Equality in Bessel's inequality holds
    if and only if `X` lies in the `F_n(I)`-span of `E`. -/
theorem bessel_eq_iff (hn : 0 < n) {m : Nat}
    (E : Fin m → RNVec F n d) (hE : IsOrthonormalStar hn E) (X : RNVec F n d) :
    rSum m (fun p => RNI.mul hn (ipStar hn X (E p)) (RNI.star hn (ipStar hn X (E p)))) =
      ipStar hn X X ↔
    X = vlinComb hn (fun p => ipStar hn X (E p)) E := by
  constructor
  · intro h
    have hsub : RNI.sub (ipStar hn X X)
        (rSum m (fun p => RNI.mul hn (ipStar hn X (E p)) (RNI.star hn (ipStar hn X (E p))))) =
        RNI.zero := RNI.sub_eq_zero_iff.mpr h.symm
    rw [bessel_identity hn E hE X] at hsub
    have hR := (ipStar_self_eq_zero_iff hn _).mp hsub
    funext i
    have hi := congrFun hR i
    exact RNI.sub_eq_zero_iff.mp hi
  · intro hX
    symm
    apply RNI.sub_eq_zero_iff.mp
    rw [bessel_identity hn E hE X]
    have hR : vsub X (vlinComb hn (fun p => ipStar hn X (E p)) E) = vzero := by
      funext i
      show RNI.sub (X i) (vlinComb hn (fun p => ipStar hn X (E p)) E i) = RNI.zero
      rw [← hX, RNI.sub_self]
    rw [hR]
    exact (ipStar_self_eq_zero_iff hn vzero).mpr rfl

/-- **Plancherel's Identity** for any `F_n(I)`-orthonormal basis `E`. -/
theorem plancherel_identity (hn : 0 < n) {m : Nat}
    (E : Fin m → RNVec F n d) (hE : IsOrthonormalStar hn E)
    (X Y : RNVec F n d)
    (hX : ∃ c, X = vlinComb hn c E) (hY : ∃ c', Y = vlinComb hn c' E) :
    ipStar hn X Y =
    rSum m (fun p => RNI.mul hn (ipStar hn X (E p)) (RNI.star hn (ipStar hn Y (E p)))) := by
  rcases hX with ⟨c, rfl⟩
  rcases hY with ⟨c', rfl⟩
  rw [ipStar_vlinComb_right]
  apply finSum_congr
  intro p
  rw [fourier_coeff_recovery hn E hE c' p]

/-- **Parseval's Identity (Open Problem 29):**
    For ALL `n ≥ 1`, ALL `d`, and ANY `F_n(I)`-orthonormal basis `E` of `V_n(I)`:
    `⟨X, X⟩_* = ∑_p ⟨X, E_p⟩_* ⟨X, E_p⟩_*^*`. -/
theorem parseval_identity (hn : 0 < n) {m : Nat}
    (E : Fin m → RNVec F n d) (hE : IsOrthonormalStar hn E)
    (X : RNVec F n d) (hX : ∃ c, X = vlinComb hn c E) :
    ipStar hn X X =
    rSum m (fun p => RNI.mul hn (ipStar hn X (E p)) (RNI.star hn (ipStar hn X (E p)))) :=
  plancherel_identity hn E hE X X hX hX

/-- The standard basis of `V_n(I) = F_n(I)^d`. -/
def stdBasis : Fin d → RNVec F n d :=
  fun p i => if i = p then RNI.one else RNI.zero

theorem stdBasis_isOrthonormalStar (hn : 0 < n) :
    IsOrthonormalStar hn (stdBasis (F := F) (n := n) (d := d)) := by
  intro p q
  unfold ipStar stdBasis rSum
  have hs := finSum_single RNI.zero RNI.add RNI.add_comm RNI.zero_add p
    (fun i => RNI.mul hn (if i = p then (RNI.one : RNI F n) else RNI.zero)
      (RNI.star hn (if i = q then RNI.one else RNI.zero)))
    (fun i hi => by rw [if_neg_aux hi]; exact RNI.zero_mul hn _)
  rw [hs]
  simp only [ite_true]
  by_cases hpq : p = q
  · simp only [hpq, ite_true, RNI.star_one, RNI.one_mul]
  · simp only [hpq, ite_false, RNI.star_zero, RNI.mul_zero]

theorem stdBasis_spans (hn : 0 < n) (X : RNVec F n d) :
    X = vlinComb hn X (stdBasis (F := F) (n := n) (d := d)) := by
  funext i
  unfold vlinComb stdBasis rSum
  symm
  have hs := finSum_single RNI.zero RNI.add RNI.add_comm RNI.zero_add i
    (fun p => RNI.mul hn (X p) (if i = p then RNI.one else RNI.zero))
    (fun p hp => by
      have hne : i ≠ p := fun h => hp h.symm
      simp only [hne, ite_false]
      exact RNI.mul_zero hn _)
  rw [hs]
  simp only [ite_true]
  exact RNI.mul_one hn (X i)

/-- **Bilinear Parseval's Identity Contrast:**
    Even for `n ≥ 3` (where bilinear Cauchy-Schwarz and positivity fail!),
    Parseval's identity STILL holds algebraically for the naive bilinear pairing. -/
theorem parseval_identity_bil (hn : 0 < n) {m : Nat}
    (E : Fin m → RNVec F n d) (hE : IsOrthonormalBil hn E)
    (X : RNVec F n d) (hX : ∃ c, X = vlinComb hn c E) :
    ipBil hn X X =
    rSum m (fun p => RNI.mul hn (ipBil hn X (E p)) (ipBil hn X (E p))) := by
  rcases hX with ⟨c, rfl⟩
  have hleft : ∀ Y : RNVec F n d,
      ipBil hn (vlinComb hn c E) Y = rSum m (fun p => RNI.mul hn (c p) (ipBil hn (E p) Y)) := by
    intro Y
    unfold ipBil vlinComb rSum
    have h1 : ∀ i : Fin d,
        RNI.mul hn (finSum RNI.zero RNI.add m (fun p => RNI.mul hn (c p) (E p i))) (Y i) =
        finSum RNI.zero RNI.add m (fun p => RNI.mul hn (c p) (RNI.mul hn (E p i) (Y i))) := by
      intro i
      rw [finSum_hom RNI.zero RNI.add RNI.zero RNI.add (fun a => RNI.mul hn a (Y i))
        (RNI.zero_mul hn _) (fun a b => RNI.right_distrib hn a b _)]
      exact finSum_congr _ _ (fun p => RNI.mul_assoc hn _ _ _)
    rw [finSum_congr _ _ h1, finSum_comm _ _ RNI.add_comm RNI.add_assoc RNI.zero_add]
    apply finSum_congr
    intro p
    symm
    exact finSum_hom RNI.zero RNI.add RNI.zero RNI.add (RNI.mul hn (c p))
      (RNI.mul_zero hn _) (fun a b => RNI.left_distrib hn _ a b) _
  have hrec : ∀ q : Fin m, ipBil hn (vlinComb hn c E) (E q) = c q := by
    intro q
    rw [hleft]
    unfold rSum
    have hs := finSum_single RNI.zero RNI.add RNI.add_comm RNI.zero_add q
      (fun p => RNI.mul hn (c p) (ipBil hn (E p) (E q)))
      (fun p hp => by rw [hE p q]; simp only [hp, ite_false, RNI.mul_zero])
    rw [hs, hE q q]
    simp only [ite_true]
    exact RNI.mul_one hn (c q)
  have hcomm : ∀ A B : RNVec F n d, ipBil hn A B = ipBil hn B A := by
    intro A B; unfold ipBil; exact finSum_congr _ _ (fun i => RNI.mul_comm hn _ _)
  rw [hleft]
  apply finSum_congr
  intro p
  rw [hcomm (E p), hrec p]

end RNVec

/-! ## Section 8: Master Resolution Theorems for FORM-20223 (Open Problems 25, 28, 29) -/

/-- **Master Theorem for Open Problem 25 (Inner Products on `V_n(I)`):**
    For every ordered integral domain `F`, every `n ≥ 1`, and every dimension `d`,
    the canonical `*`-Hermitian pairing `ipStar` is a strictly positive-definite
    `F_n(I)`-valued inner product with respect to the pointed Hermitian-square cone `PosCone`.
    Moreover, `ipBil = ipStar` for `n ≤ 2`, while for every `n ≥ 3` and `d ≥ 1`,
    the naive bilinear pairing `ipBil` fails positivity. -/
theorem open_problem_25_resolution
    {F : Type u} [OrdDomain F] {n d : Nat} (hn : 0 < n) :
    (∀ X Y Z : RNVec F n d, RNVec.ipStar hn (RNVec.vadd X Y) Z =
      RNI.add (RNVec.ipStar hn X Z) (RNVec.ipStar hn Y Z)) ∧
    (∀ (α : RNI F n) (X Y : RNVec F n d), RNVec.ipStar hn (RNVec.vsmul hn α X) Y =
      RNI.mul hn α (RNVec.ipStar hn X Y)) ∧
    (∀ X Y : RNVec F n d, RNVec.ipStar hn Y X = RNI.star hn (RNVec.ipStar hn X Y)) ∧
    (∀ X : RNVec F n d, RNI.PosCone hn (RNVec.ipStar hn X X)) ∧
    (∀ X : RNVec F n d, RNVec.ipStar hn X X = RNI.zero ↔ X = RNVec.vzero) ∧
    (n ≤ 2 → ∀ X Y : RNVec F n d, RNVec.ipBil hn X Y = RNVec.ipStar hn X Y) ∧
    (3 ≤ n → 1 ≤ d → ∃ X : RNVec F n d, X ≠ RNVec.vzero ∧ ¬ RNI.PosCone hn (RNVec.ipBil hn X X)) :=
  ⟨RNVec.ipStar_add_left hn,
   RNVec.ipStar_smul_left hn,
   RNVec.ipStar_symm hn,
   RNVec.ipStar_self_pos hn,
   RNVec.ipStar_self_eq_zero_iff hn,
   fun hn2 => RNVec.ipBil_eq_ipStar_of_le_two hn hn2,
   fun hn3 hd => RNVec.ipBil_not_pos_of_ge_three hn hn3 hd⟩

/-- **Master Theorem for Open Problem 28 (Cauchy-Schwarz Inequality Dichotomy):**
    1. Under the canonical `*`-Hermitian inner product `ipStar`, the Cauchy-Schwarz inequality
       holds for ALL `n ≥ 1` and ALL `d`, with exact equality iff all `2 × 2` minors vanish.
    2. Under the naive bilinear pairing `ipBil`, Cauchy-Schwarz holds iff `n ∈ {1, 2}`
       and fails for EVERY `n ≥ 3` and `d ≥ 2`. -/
theorem open_problem_28_resolution
    {F : Type u} [OrdDomain F] {n d : Nat} (hn : 0 < n) :
    (∀ X Y : RNVec F n d,
      RNI.rniLe hn
        (RNI.mul hn (RNVec.ipStar hn X Y) (RNI.star hn (RNVec.ipStar hn X Y)))
        (RNI.mul hn (RNVec.ipStar hn X X) (RNVec.ipStar hn Y Y))) ∧
    (∀ X Y : RNVec F n d,
      RNI.mul hn (RNVec.ipStar hn X Y) (RNI.star hn (RNVec.ipStar hn X Y)) =
        RNI.mul hn (RNVec.ipStar hn X X) (RNVec.ipStar hn Y Y) ↔
      ∀ i j : Fin d, RNI.mul hn (X i) (Y j) = RNI.mul hn (X j) (Y i)) ∧
    (n ≤ 2 → ∀ X Y : RNVec F n d,
      RNI.rniLe hn
        (RNI.mul hn (RNVec.ipBil hn X Y) (RNVec.ipBil hn X Y))
        (RNI.mul hn (RNVec.ipBil hn X X) (RNVec.ipBil hn Y Y))) ∧
    (3 ≤ n → 2 ≤ d → ∃ X Y : RNVec F n d,
      ¬ RNI.rniLe hn
        (RNI.mul hn (RNVec.ipBil hn X Y) (RNVec.ipBil hn X Y))
        (RNI.mul hn (RNVec.ipBil hn X X) (RNVec.ipBil hn Y Y))) :=
  ⟨RNVec.cauchy_schwarz_star hn,
   RNVec.cauchy_schwarz_star_eq_iff hn,
   fun hn2 => RNVec.cauchy_schwarz_bil_of_le_two hn hn2,
   fun hn3 hd => RNVec.cauchy_schwarz_bil_fails_of_ge_three hn hn3 hd⟩

/-- **Master Theorem for Open Problem 29 (Parseval's Identity, Plancherel, and Bessel):**
    For every ordered integral domain `F`, every `n ≥ 1`, every dimension `d`,
    and every `F_n(I)`-orthonormal family `E`:
    1. Bessel's inequality holds universally, with equality iff `X` lies in the span of `E`.
    2. Plancherel's and Parseval's identities hold for every orthonormal basis `E`
       (including the standard basis).
    3. Algebraic Parseval's identity also holds for the naive bilinear pairing for all `n ≥ 1`. -/
theorem open_problem_29_resolution
    {F : Type u} [OrdDomain F] {n d m : Nat} (hn : 0 < n) :
    (∀ (E : Fin m → RNVec F n d), RNVec.IsOrthonormalStar hn E → ∀ X : RNVec F n d,
      RNI.rniLe hn
        (RNVec.rSum m (fun p => RNI.mul hn (RNVec.ipStar hn X (E p))
          (RNI.star hn (RNVec.ipStar hn X (E p)))))
        (RNVec.ipStar hn X X)) ∧
    (∀ (E : Fin m → RNVec F n d), RNVec.IsOrthonormalStar hn E → ∀ X : RNVec F n d,
      (∃ c, X = RNVec.vlinComb hn c E) →
      RNVec.ipStar hn X X =
        RNVec.rSum m (fun p => RNI.mul hn (RNVec.ipStar hn X (E p))
          (RNI.star hn (RNVec.ipStar hn X (E p))))) ∧
    (∀ (E : Fin m → RNVec F n d), RNVec.IsOrthonormalBil hn E → ∀ X : RNVec F n d,
      (∃ c, X = RNVec.vlinComb hn c E) →
      RNVec.ipBil hn X X =
        RNVec.rSum m (fun p => RNI.mul hn (RNVec.ipBil hn X (E p))
          (RNVec.ipBil hn X (E p)))) :=
  ⟨fun E hE X => RNVec.bessel_inequality hn E hE X,
   fun E hE X hX => RNVec.parseval_identity hn E hE X hX,
   fun E hE X hX => RNVec.parseval_identity_bil hn E hE X hX⟩

#print axioms open_problem_25_resolution
#print axioms open_problem_28_resolution
#print axioms open_problem_29_resolution

end NeutrosophicInnerProduct
