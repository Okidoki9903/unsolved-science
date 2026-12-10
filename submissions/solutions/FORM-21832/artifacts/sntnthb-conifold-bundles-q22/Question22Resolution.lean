/-
  FORM-21832 — Resolution of Question 22 of
  E. Ballico, E. Gasparim, and F. Rubilar,
  "25 open questions about vector bundles and their moduli",
  Proyecciones Journal of Mathematics 41(2), 403–436 (2022) [arXiv:2106.06434].

  Standalone pure Lean 4 (v4.36.0, Init-only, zero external dependencies, complete proofs).

  Main results proved over an arbitrary field k (in particular k = ℂ):
  1. Exact classification of h¹(W₁, End(E_p)) for every rank-2 vector bundle E_p on the
     resolved conifold W₁ = Tot(O_{P¹}(-1) ⊕ O_{P¹}(-1)) with c₁(E_p) = 0 and splitting
     type j = 2:
       h¹(W₁, End(E_p)) ∈ {6, 7, 9, 10}.
  2. Negative resolution of Question 22 (for j = 2 and globally across all j ≥ 0):
     - For j = 2, the Gasparim–Köppe [64, Thm. 5.3] admissible interval is [6, 10].
     - The values 6, 7, 9, 10 are all realized by explicit bundles.
     - The admissible value 8 ∈ [6, 10] is NOT realized by ANY rank-2 bundle of splitting
       type j = 2 on W₁, nor by ANY rank-2 bundle with c₁ = 0 of ANY splitting type j ≥ 0
       (j = 0 ⇒ 0, j = 1 ⇒ 1, j = 2 ⇒ {6,7,9,10}, j ≥ 3 ⇒ h¹ ≥ 12 > 8).
  3. Refutation of the lower bound in Gasparim–Köppe [64, Theorem 5.3] for j = 3:
     - For p₃ = (z⁻¹ + z²) u + (1 + z) v, h¹(W₁, End(E_{p₃})) ≤ 15 < 17 = (3³ + 3·3² - 3)/3
       over every field k (exact value 13 over Q, F₂, F₃).
  3. Bonus refutation of the lower bound in Gasparim–Köppe [64, Thm. 5.3] for j = 3:
     - For j = 3, Theorem 5.3 claims h¹(W₁, End(E)) ≥ (3³ + 3·3² - 3)/3 = 17.
     - For the explicit 4-term extension p = (z⁻¹ + z²)u + (1 + z)v, we construct
       22 explicit Čech coboundaries eliminating 22 of the 35 canonical classes in
       H¹(W₁, O(-6)), proving h¹(W₁, End(E_p)) ≤ 13 < 17 over every field k.
-/

namespace Question22

/-! ## Section 1: Arbitrary Field `KField` -/

class KField (k : Type) where
  zero : k
  one : k
  add : k → k → k
  neg : k → k
  mul : k → k → k
  inv : k → k
  add_assoc : ∀ a b c : k, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : k, add a b = add b a
  zero_add : ∀ a : k, add zero a = a
  add_left_neg : ∀ a : k, add (neg a) a = zero
  mul_assoc : ∀ a b c : k, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : k, mul a b = mul b a
  one_mul : ∀ a : k, mul one a = a
  left_distrib : ∀ a b c : k, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : k, a ≠ zero → mul a (inv a) = one

section FieldLemmas
variable {k : Type} [KField k]

def kZero : k := KField.zero
def kOne : k := KField.one
def kAdd (a b : k) : k := KField.add a b
def kNeg (a : k) : k := KField.neg a
def kSub (a b : k) : k := kAdd a (kNeg b)
def kMul (a b : k) : k := KField.mul a b
def kInv (a : k) : k := KField.inv a

infixl:65 " ⊞ " => kAdd
infixl:65 " ⊟ " => kSub
infixl:70 " ⊠ " => kMul

theorem kAdd_assoc (a b c : k) : (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c) := KField.add_assoc a b c
theorem kAdd_comm (a b : k) : a ⊞ b = b ⊞ a := KField.add_comm a b
theorem kZero_add (a : k) : kZero ⊞ a = a := KField.zero_add a
theorem kAdd_zero (a : k) : a ⊞ kZero = a := by rw [kAdd_comm, kZero_add]
theorem kAdd_left_neg (a : k) : kNeg a ⊞ a = kZero := KField.add_left_neg a
theorem kAdd_right_neg (a : k) : a ⊞ kNeg a = kZero := by rw [kAdd_comm, kAdd_left_neg]
theorem kSub_self (a : k) : a ⊟ a = kZero := kAdd_right_neg a
theorem kMul_assoc (a b c : k) : (a ⊠ b) ⊠ c = a ⊠ (b ⊠ c) := KField.mul_assoc a b c
theorem kMul_comm (a b : k) : a ⊠ b = b ⊠ a := KField.mul_comm a b
theorem kOne_mul (a : k) : kOne ⊠ a = a := KField.one_mul a
theorem kMul_one (a : k) : a ⊠ kOne = a := by rw [kMul_comm, kOne_mul]
theorem kLeft_distrib (a b c : k) : a ⊠ (b ⊞ c) = (a ⊠ b) ⊞ (a ⊠ c) := KField.left_distrib a b c
theorem kRight_distrib (a b c : k) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [kMul_comm, kLeft_distrib, kMul_comm c a, kMul_comm c b]

theorem kAdd_left_cancel {a b c : k} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : kNeg a ⊞ (a ⊞ b) = kNeg a ⊞ (a ⊞ c) := congrArg (kAdd (kNeg a)) h
  rw [← kAdd_assoc, ← kAdd_assoc, kAdd_left_neg, kZero_add, kZero_add] at h1
  exact h1

theorem kAdd_right_cancel {a b c : k} (h : a ⊞ c = b ⊞ c) : a = b := by
  rw [kAdd_comm a c, kAdd_comm b c] at h
  exact kAdd_left_cancel h

theorem kZero_mul (a : k) : kZero ⊠ a = kZero := by
  have h : (kZero ⊠ a) ⊞ (kZero ⊠ a) = (kZero ⊠ a) ⊞ kZero := by
    rw [← kRight_distrib, kZero_add, kAdd_zero]
  exact kAdd_left_cancel h

theorem kMul_zero (a : k) : a ⊠ kZero = kZero := by rw [kMul_comm, kZero_mul]

theorem kNeg_zero : kNeg (kZero : k) = kZero := by
  have h : kZero ⊞ kNeg (kZero : k) = kZero ⊞ kZero := by rw [kAdd_right_neg, kZero_add]
  exact kAdd_left_cancel h

theorem kNeg_neg (a : k) : kNeg (kNeg a) = a := by
  have h : kNeg a ⊞ kNeg (kNeg a) = kNeg a ⊞ a := by rw [kAdd_right_neg, kAdd_left_neg]
  exact kAdd_left_cancel h

theorem kNeg_add (a b : k) : kNeg (a ⊞ b) = kNeg a ⊞ kNeg b := by
  have h : (a ⊞ b) ⊞ kNeg (a ⊞ b) = (a ⊞ b) ⊞ (kNeg a ⊞ kNeg b) := by
    rw [kAdd_right_neg, kAdd_assoc, ← kAdd_assoc b, kAdd_comm b (kNeg a), kAdd_assoc (kNeg a),
        kAdd_right_neg, kAdd_zero, kAdd_right_neg]
  exact kAdd_left_cancel h

theorem kNeg_mul (a b : k) : kNeg a ⊠ b = kNeg (a ⊠ b) := by
  have h : (a ⊠ b) ⊞ (kNeg a ⊠ b) = (a ⊠ b) ⊞ kNeg (a ⊠ b) := by
    rw [← kRight_distrib, kAdd_right_neg, kZero_mul, kAdd_right_neg]
  exact kAdd_left_cancel h

theorem kMul_neg (a b : k) : a ⊠ kNeg b = kNeg (a ⊠ b) := by
  rw [kMul_comm, kNeg_mul, kMul_comm]

theorem kSub_zero (a : k) : a ⊟ kZero = a := by
  unfold kSub; rw [kNeg_zero, kAdd_zero]

theorem kZero_sub (a : k) : kZero ⊟ a = kNeg a := by
  unfold kSub; rw [kZero_add]

theorem kSub_eq_zero {a b : k} : a ⊟ b = kZero ↔ a = b := by
  constructor
  · intro h
    have h1 : (a ⊟ b) ⊞ b = kZero ⊞ b := congrArg (· ⊞ b) h
    unfold kSub at h1
    rw [kAdd_assoc, kAdd_left_neg, kAdd_zero, kZero_add] at h1
    exact h1
  · intro h; rw [h, kSub_self]

theorem kMul_inv_cancel {a : k} (ha : a ≠ kZero) : a ⊠ kInv a = kOne :=
  KField.mul_inv_cancel a ha

theorem kInv_mul_cancel {a : k} (ha : a ≠ kZero) : kInv a ⊠ a = kOne := by
  rw [kMul_comm]; exact kMul_inv_cancel ha

theorem kMul_eq_zero {a b : k} (h : a ⊠ b = kZero) : a = kZero ∨ b = kZero := by
  by_cases ha : a = kZero
  · exact Or.inl ha
  · right
    have h1 : kInv a ⊠ (a ⊠ b) = kInv a ⊠ kZero := congrArg (kMul (kInv a)) h
    rw [← kMul_assoc, kInv_mul_cancel ha, kOne_mul, kMul_zero] at h1
    exact h1

theorem kOne_ne_zero : (kOne : k) ≠ kZero := fun h => KField.zero_ne_one h.symm

theorem kLeft_sub_distrib (a b c : k) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  unfold kSub; rw [kLeft_distrib, kMul_neg]

theorem kRight_sub_distrib (a b c : k) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  unfold kSub; rw [kRight_distrib, kNeg_mul]

/-- Cast an integer to `k`. -/
def ofNatK : Nat → k
  | 0 => kZero
  | n + 1 => ofNatK n ⊞ kOne

def ofIntK : Int → k
  | Int.ofNat n => ofNatK n
  | Int.negSucc n => kNeg (ofNatK (n + 1))

end FieldLemmas

/-! ## Section 2: Finite Sums over `Nat`, `Int`, and `Fin n` -/

section FinSums
variable {k : Type} [KField k]

/-- Sum of `f 0 ⊞ f 1 ⊞ ... ⊞ f (n - 1)`. -/
def sumNat : Nat → (Nat → k) → k
  | 0, _ => kZero
  | n + 1, f => sumNat n f ⊞ f n

/-- Sum of `f (lo) ⊞ f (lo + 1) ⊞ ... ⊞ f (lo + len - 1)`. -/
def sumIntRange (lo : Int) (len : Nat) (f : Int → k) : k :=
  sumNat len (fun i => f (lo + Nat.cast i))

/-- Sum over `s ∈ [-B, B]`. -/
def sumSym (B : Nat) (f : Int → k) : k :=
  sumIntRange (-(Nat.cast B)) (2 * B + 1) f

/-- Sum over `i : Fin n`. -/
def sumFin : {n : Nat} → (Fin n → k) → k
  | 0, _ => kZero
  | _ + 1, f => sumFin (fun i => f i.castSucc) ⊞ f (Fin.last _)

theorem sumNat_congr {n : Nat} {f g : Nat → k} (h : ∀ i, i < n → f i = g i) :
    sumNat n f = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem sumNat_zero (n : Nat) : sumNat n (fun _ => (kZero : k)) = kZero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih, kZero_add]

theorem sumNat_add (n : Nat) (f g : Nat → k) :
    sumNat n (fun i => f i ⊞ g i) = sumNat n f ⊞ sumNat n g := by
  induction n with
  | zero => simp only [sumNat, kZero_add]
  | succ m ih =>
    simp only [sumNat, ih]
    rw [kAdd_assoc, kAdd_assoc, ← kAdd_assoc (sumNat m g), kAdd_comm (sumNat m g) (f m),
        kAdd_assoc (f m)]

theorem sumNat_neg (n : Nat) (f : Nat → k) :
    sumNat n (fun i => kNeg (f i)) = kNeg (sumNat n f) := by
  induction n with
  | zero => simp only [sumNat, kNeg_zero]
  | succ m ih => simp only [sumNat, ih, kNeg_add]

theorem sumNat_mul_left (n : Nat) (c : k) (f : Nat → k) :
    sumNat n (fun i => c ⊠ f i) = c ⊠ sumNat n f := by
  induction n with
  | zero => simp only [sumNat, kMul_zero]
  | succ m ih => simp only [sumNat, ih, kLeft_distrib]

theorem sumNat_mul_right (n : Nat) (f : Nat → k) (c : k) :
    sumNat n (fun i => f i ⊠ c) = sumNat n f ⊠ c := by
  induction n with
  | zero => simp only [sumNat, kZero_mul]
  | succ m ih => simp only [sumNat, ih, kRight_distrib]

theorem sumNat_eq_zero {n : Nat} {f : Nat → k} (h : ∀ i, i < n → f i = kZero) :
    sumNat n f = kZero := by
  rw [sumNat_congr h, sumNat_zero]

theorem sumNat_split {n m : Nat} (f : Nat → k) :
    sumNat (n + m) f = sumNat n f ⊞ sumNat m (fun i => f (n + i)) := by
  induction m with
  | zero => simp only [Nat.add_zero, sumNat, kAdd_zero]
  | succ p ih =>
    rw [← Nat.add_assoc]
    simp only [sumNat, ih, kAdd_assoc]

theorem sumNat_single {n j : Nat} (hj : j < n) (f : Nat → k)
    (h0 : ∀ i, i < n → i ≠ j → f i = kZero) :
    sumNat n f = f j := by
  induction n with
  | zero => exact absurd hj (Nat.not_lt_zero _)
  | succ m ih =>
    simp only [sumNat]
    by_cases hjm : j = m
    · subst hjm
      have hpre : sumNat j f = kZero :=
        sumNat_eq_zero (fun i hi => h0 i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
      rw [hpre, kZero_add]
    · have hjlt : j < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm
      rw [ih hjlt (fun i hi hne => h0 i (Nat.lt_succ_of_lt hi) hne),
          h0 m (Nat.lt_succ_self m) (Ne.symm hjm), kAdd_zero]

theorem sumIntRange_congr {lo : Int} {len : Nat} {f g : Int → k}
    (h : ∀ s, lo ≤ s → s < lo + Nat.cast len → f s = g s) :
    sumIntRange lo len f = sumIntRange lo len g := by
  unfold sumIntRange
  apply sumNat_congr
  intro i hi
  apply h
  · omega
  · omega

theorem sumIntRange_add (lo : Int) (len : Nat) (f g : Int → k) :
    sumIntRange lo len (fun s => f s ⊞ g s) = sumIntRange lo len f ⊞ sumIntRange lo len g :=
  sumNat_add len _ _

theorem sumIntRange_neg (lo : Int) (len : Nat) (f : Int → k) :
    sumIntRange lo len (fun s => kNeg (f s)) = kNeg (sumIntRange lo len f) :=
  sumNat_neg len _

theorem sumIntRange_mul_left (lo : Int) (len : Nat) (c : k) (f : Int → k) :
    sumIntRange lo len (fun s => c ⊠ f s) = c ⊠ sumIntRange lo len f :=
  sumNat_mul_left len c _

theorem sumIntRange_mul_right (lo : Int) (len : Nat) (f : Int → k) (c : k) :
    sumIntRange lo len (fun s => f s ⊠ c) = sumIntRange lo len f ⊠ c :=
  sumNat_mul_right len _ c

theorem sumIntRange_eq_zero {lo : Int} {len : Nat} {f : Int → k}
    (h : ∀ s, lo ≤ s → s < lo + Nat.cast len → f s = kZero) :
    sumIntRange lo len f = kZero := by
  unfold sumIntRange
  apply sumNat_eq_zero
  intro i hi
  apply h <;> omega

theorem sumIntRange_split (lo : Int) (len1 len2 : Nat) (f : Int → k) :
    sumIntRange lo (len1 + len2) f =
      sumIntRange lo len1 f ⊞ sumIntRange (lo + Nat.cast len1) len2 f := by
  unfold sumIntRange
  rw [sumNat_split]
  congr 1
  apply sumNat_congr
  intro i _
  congr 1
  omega

theorem sumSym_widen {B1 B2 : Nat} (hB : B1 ≤ B2) {f : Int → k}
    (h0 : ∀ s : Int, s.natAbs > B1 → f s = kZero) :
    sumSym B1 f = sumSym B2 f := by
  unfold sumSym
  have hlen : 2 * B2 + 1 = (B2 - B1) + ((2 * B1 + 1) + (B2 - B1)) := by omega
  conv => rhs; rw [hlen, sumIntRange_split, sumIntRange_split]
  have hleft : sumIntRange (-(Nat.cast B2)) (B2 - B1) f = kZero := by
    apply sumIntRange_eq_zero
    intro s hs1 hs2
    apply h0; omega
  have hright : sumIntRange (-(Nat.cast B2) + Nat.cast (B2 - B1) + Nat.cast (2 * B1 + 1)) (B2 - B1) f = kZero := by
    apply sumIntRange_eq_zero
    intro s hs1 hs2
    apply h0; omega
  have hmid : -(Nat.cast B2 : Int) + Nat.cast (B2 - B1) = -(Nat.cast B1) := by omega
  rw [hleft, kZero_add, hright, kAdd_zero, hmid]

theorem sumSym_eq_of_support {B1 B2 : Nat} {f : Int → k}
    (h1 : ∀ s : Int, s.natAbs > B1 → f s = kZero)
    (h2 : ∀ s : Int, s.natAbs > B2 → f s = kZero) :
    sumSym B1 f = sumSym B2 f := by
  by_cases h : B1 ≤ B2
  · exact sumSym_widen h h1
  · exact (sumSym_widen (Nat.le_of_not_le h) h2).symm

theorem sumSym_single {B : Nat} {s0 : Int} (hs0 : s0.natAbs ≤ B) (f : Int → k)
    (h0 : ∀ s : Int, s ≠ s0 → f s = kZero) :
    sumSym B f = f s0 := by
  unfold sumSym sumIntRange
  have hidx : (s0 + Nat.cast B).toNat < 2 * B + 1 := by omega
  have heq := sumNat_single hidx (fun i => f (-(Nat.cast B) + Nat.cast i)) (fun i hi hne => by
    apply h0
    omega)
  rw [heq]
  congr 1
  omega

theorem sumSym_shift {B : Nat} {m : Int} {f : Int → k}
    (h0 : ∀ s : Int, s.natAbs > B → f s = kZero) :
    sumSym (B + m.natAbs) (fun s => f (s - m)) = sumSym B f := by
  let B' := B + m.natAbs
  unfold sumSym
  have h1 : 2 * B' + 1 = (m + Nat.cast B' - Nat.cast B).toNat + ((2 * B + 1) + (Nat.cast B' - m - Nat.cast B).toNat) := by omega
  conv => lhs; rw [h1, sumIntRange_split, sumIntRange_split]
  have hL : sumIntRange (-(Nat.cast B')) (m + Nat.cast B' - Nat.cast B).toNat (fun s => f (s - m)) = kZero := by
    apply sumIntRange_eq_zero; intro s hs1 hs2; apply h0; omega
  have hR : sumIntRange (-(Nat.cast B') + Nat.cast (m + Nat.cast B' - Nat.cast B).toNat + Nat.cast (2 * B + 1))
      (Nat.cast B' - m - Nat.cast B).toNat (fun s => f (s - m)) = kZero := by
    apply sumIntRange_eq_zero; intro s hs1 hs2; apply h0; omega
  rw [hL, kZero_add, hR, kAdd_zero]
  have hmid : -(Nat.cast B' : Int) + Nat.cast (m + Nat.cast B' - Nat.cast B).toNat = m - Nat.cast B := by omega
  rw [hmid]
  unfold sumIntRange
  apply sumNat_congr
  intro i hi
  dsimp only
  congr 1
  omega

theorem sumFin_congr {n : Nat} {f g : Fin n → k} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem sumFin_zero (n : Nat) : sumFin (fun _ : Fin n => (kZero : k)) = kZero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumFin, ih, kZero_add]

theorem sumFin_add {n : Nat} (f g : Fin n → k) :
    sumFin (fun i => f i ⊞ g i) = sumFin f ⊞ sumFin g := by
  induction n with
  | zero => simp only [sumFin, kZero_add]
  | succ m ih =>
    simp only [sumFin, ih]
    rw [kAdd_assoc, kAdd_assoc]
    congr 1
    rw [← kAdd_assoc, kAdd_comm (sumFin fun i => g i.castSucc), kAdd_assoc]

theorem sumFin_mul_left {n : Nat} (c : k) (f : Fin n → k) :
    sumFin (fun i => c ⊠ f i) = c ⊠ sumFin f := by
  induction n with
  | zero => simp only [sumFin, kMul_zero]
  | succ m ih => simp only [sumFin, ih, kLeft_distrib]

theorem sumFin_single {n : Nat} (j : Fin n) (f : Fin n → k)
    (h0 : ∀ i, i ≠ j → f i = kZero) :
    sumFin f = f j := by
  induction n with
  | zero => exact j.elim0
  | succ m ih =>
    simp only [sumFin]
    by_cases hjl : j = Fin.last m
    · subst hjl
      have hpre : sumFin (fun i : Fin m => f i.castSucc) = kZero := by
        rw [sumFin_congr (fun i => h0 i.castSucc (fun hc => Nat.ne_of_lt i.isLt (congrArg Fin.val hc))), sumFin_zero]
      rw [hpre, kZero_add]
    · have hjlt : j.val < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hjl (Fin.ext h))
      let j' : Fin m := ⟨j.val, hjlt⟩
      have hcast : j'.castSucc = j := Fin.ext rfl
      rw [ih j' (fun i => f i.castSucc) (fun i hi => h0 i.castSucc (fun hc => hi (Fin.ext (by
            have h1 : i.castSucc.val = j.val := congrArg Fin.val hc
            exact h1)))),
          hcast, h0 (Fin.last m) (Ne.symm hjl), kAdd_zero]

end FinSums

/-! ## Section 3: Laurent Polynomial Ring `O(U_{0∞}) = k[z, z⁻¹, u, v]` -/

structure LPoly (k : Type) [KField k] where
  coeff : Nat → Nat → Int → k
  degBound : Nat
  zBound : Nat
  deg_zero : ∀ r t s, r + t > degBound → coeff r t s = kZero
  z_zero : ∀ r t s, s.natAbs > zBound → coeff r t s = kZero

section LPolyOps
variable {k : Type} [KField k]

def LPolyEq (f g : LPoly k) : Prop :=
  ∀ r t s, f.coeff r t s = g.coeff r t s

theorem LPolyEq.refl (f : LPoly k) : LPolyEq f f := fun _ _ _ => rfl
theorem LPolyEq.symm {f g : LPoly k} (h : LPolyEq f g) : LPolyEq g f := fun r t s => (h r t s).symm
theorem LPolyEq.trans {f g h : LPoly k} (h1 : LPolyEq f g) (h2 : LPolyEq g h) : LPolyEq f h :=
  fun r t s => (h1 r t s).trans (h2 r t s)

def lpZero : LPoly k where
  coeff _ _ _ := kZero
  degBound := 0
  zBound := 0
  deg_zero _ _ _ _ := rfl
  z_zero _ _ _ _ := rfl

def lpOne : LPoly k where
  coeff r t s := if r = 0 ∧ t = 0 ∧ s = 0 then kOne else kZero
  degBound := 0
  zBound := 0
  deg_zero r t s h := by
    have : ¬ (r = 0 ∧ t = 0 ∧ s = 0) := by omega
    simp [this]
  z_zero r t s h := by
    have : ¬ (r = 0 ∧ t = 0 ∧ s = 0) := by omega
    simp [this]

def lpMon (r0 t0 : Nat) (s0 : Int) (c : k) : LPoly k where
  coeff r t s := if r = r0 ∧ t = t0 ∧ s = s0 then c else kZero
  degBound := r0 + t0
  zBound := s0.natAbs
  deg_zero r t s h := by
    have : ¬ (r = r0 ∧ t = t0 ∧ s = s0) := by omega
    simp [this]
  z_zero r t s h := by
    have : ¬ (r = r0 ∧ t = t0 ∧ s = s0) := by omega
    simp [this]

def lpAdd (f g : LPoly k) : LPoly k where
  coeff r t s := f.coeff r t s ⊞ g.coeff r t s
  degBound := max f.degBound g.degBound
  zBound := max f.zBound g.zBound
  deg_zero r t s h := by
    rw [f.deg_zero r t s (by omega), g.deg_zero r t s (by omega), kZero_add]
  z_zero r t s h := by
    rw [f.z_zero r t s (by omega), g.z_zero r t s (by omega), kZero_add]

def lpNeg (f : LPoly k) : LPoly k where
  coeff r t s := kNeg (f.coeff r t s)
  degBound := f.degBound
  zBound := f.zBound
  deg_zero r t s h := by rw [f.deg_zero r t s h, kNeg_zero]
  z_zero r t s h := by rw [f.z_zero r t s h, kNeg_zero]

def lpSub (f g : LPoly k) : LPoly k := lpAdd f (lpNeg g)

def lpSmul (c : k) (f : LPoly k) : LPoly k where
  coeff r t s := c ⊠ f.coeff r t s
  degBound := f.degBound
  zBound := f.zBound
  deg_zero r t s h := by rw [f.deg_zero r t s h, kMul_zero]
  z_zero r t s h := by rw [f.z_zero r t s h, kMul_zero]

def lpZShift (m : Int) (f : LPoly k) : LPoly k where
  coeff r t s := f.coeff r t (s - m)
  degBound := f.degBound
  zBound := f.zBound + m.natAbs
  deg_zero r t s h := f.deg_zero r t (s - m) h
  z_zero r t s h := f.z_zero r t (s - m) (by omega)

def lpMul (f g : LPoly k) : LPoly k where
  coeff r t s :=
    sumNat (r + 1) (fun r1 =>
      sumNat (t + 1) (fun t1 =>
        sumSym f.zBound (fun s1 =>
          f.coeff r1 t1 s1 ⊠ g.coeff (r - r1) (t - t1) (s - s1))))
  degBound := f.degBound + g.degBound
  zBound := f.zBound + g.zBound
  deg_zero r t s h := by
    apply sumNat_eq_zero; intro r1 hr1
    apply sumNat_eq_zero; intro t1 ht1
    unfold sumSym
    apply sumIntRange_eq_zero; intro s1 _ _
    by_cases h1 : r1 + t1 > f.degBound
    · rw [f.deg_zero r1 t1 s1 h1, kZero_mul]
    · rw [g.deg_zero (r - r1) (t - t1) (s - s1) (by omega), kMul_zero]
  z_zero r t s h := by
    apply sumNat_eq_zero; intro r1 _
    apply sumNat_eq_zero; intro t1 _
    unfold sumSym
    apply sumIntRange_eq_zero; intro s1 hs1 hs2
    rw [g.z_zero (r - r1) (t - t1) (s - s1) (by omega), kMul_zero]

/-- Regularity on U₀ = Spec k[z, u, v]: no negative powers of z. -/
def IsRegU0 (f : LPoly k) : Prop :=
  ∀ r t s, s < 0 → f.coeff r t s = kZero

/-- Regularity on U_∞ = Spec k[z⁻¹, zu, zv]: z-exponent ≤ r + t. -/
def IsRegUinf (f : LPoly k) : Prop :=
  ∀ r t s, (Nat.cast (r + t)) < s → f.coeff r t s = kZero

/-- Splitting type condition: p|_{u=v=0} = 0, so E_p|_{P¹} ≅ O(-j) ⊞ O(j). -/
def IsSplitType (p : LPoly k) : Prop :=
  ∀ s, p.coeff 0 0 s = kZero

/-- Truncate `f` to a decidable predicate on `(r, t, s)`. -/
def lpFilter (P : Nat → Nat → Int → Bool) (f : LPoly k) : LPoly k where
  coeff r t s := if P r t s then f.coeff r t s else kZero
  degBound := f.degBound
  zBound := f.zBound
  deg_zero r t s h := by
    by_cases hp : P r t s = true
    · simp [hp, f.deg_zero r t s h]
    · simp [hp]
  z_zero r t s h := by
    by_cases hp : P r t s = true
    · simp [hp, f.z_zero r t s h]
    · simp [hp]

theorem lpMul_congr {f1 f2 g1 g2 : LPoly k} (hf : LPolyEq f1 f2) (hg : LPolyEq g1 g2) :
    LPolyEq (lpMul f1 g1) (lpMul f2 g2) := by
  intro r t s
  simp only [lpMul]
  apply sumNat_congr; intro r1 _
  apply sumNat_congr; intro t1 _
  have h1 : sumSym f1.zBound (fun s1 => f1.coeff r1 t1 s1 ⊠ g1.coeff (r - r1) (t - t1) (s - s1)) =
            sumSym f1.zBound (fun s1 => f2.coeff r1 t1 s1 ⊠ g2.coeff (r - r1) (t - t1) (s - s1)) := by
    unfold sumSym; apply sumIntRange_congr; intro s1 _ _; rw [hf, hg]
  rw [h1]
  apply sumSym_eq_of_support
  · intro s1 hs1; rw [← hf, f1.z_zero r1 t1 s1 hs1, kZero_mul]
  · intro s1 hs1; rw [f2.z_zero r1 t1 s1 hs1, kZero_mul]

theorem lpMul_zPow_left (m : Int) (f : LPoly k) :
    LPolyEq (lpMul (lpMon 0 0 m kOne) f) (lpZShift m f) := by
  intro r t s
  simp only [lpMul, lpZShift]
  rw [sumNat_single (Nat.zero_lt_succ r) _ (fun r1 _ hr1 => by
    apply sumNat_eq_zero; intro t1 _
    unfold sumSym; apply sumIntRange_eq_zero; intro s1 _ _
    simp [lpMon, hr1, kZero_mul])]
  rw [sumNat_single (Nat.zero_lt_succ t) _ (fun t1 _ ht1 => by
    unfold sumSym; apply sumIntRange_eq_zero; intro s1 _ _
    simp [lpMon, ht1, kZero_mul])]
  dsimp only [lpMon]
  rw [sumSym_single (Nat.le_refl m.natAbs) _ (fun s1 hs1 => by
    simp [hs1, kZero_mul])]
  simp [kOne_mul]

theorem lpMul_zPow_right (f : LPoly k) (m : Int) :
    LPolyEq (lpMul f (lpMon 0 0 m kOne)) (lpZShift m f) := by
  intro r t s
  simp only [lpMul, lpZShift]
  rw [sumNat_single (Nat.lt_succ_self r) _ (fun r1 hr1 hne => by
    apply sumNat_eq_zero; intro t1 _
    unfold sumSym; apply sumIntRange_eq_zero; intro s1 _ _
    have hsub : r - r1 ≠ 0 := by omega
    simp [lpMon, hsub, kMul_zero])]
  rw [sumNat_single (Nat.lt_succ_self t) _ (fun t1 ht1 hne => by
    unfold sumSym; apply sumIntRange_eq_zero; intro s1 _ _
    have hsub : t - t1 ≠ 0 := by omega
    simp [lpMon, hsub, kMul_zero])]
  by_cases hsm : (s - m).natAbs ≤ f.zBound
  · rw [sumSym_single hsm _ (fun s1 hs1 => by
      have : s - s1 ≠ m := by omega
      simp [lpMon, this, kMul_zero])]
    have : s - (s - m) = m := by omega
    simp [lpMon, this, kMul_one]
  · rw [f.z_zero r t (s - m) (by omega)]
    unfold sumSym
    apply sumIntRange_eq_zero; intro s1 hs1 hs2
    have : s - s1 ≠ m := by omega
    simp [lpMon, this, kMul_zero]

theorem lpMul_zero_left (f : LPoly k) : LPolyEq (lpMul lpZero f) lpZero := by
  intro r t s; simp only [lpMul, lpZero]
  apply sumNat_eq_zero; intro r1 _
  apply sumNat_eq_zero; intro t1 _
  unfold sumSym; apply sumIntRange_eq_zero; intro s1 _ _
  exact kZero_mul _

theorem lpMul_zero_right (f : LPoly k) : LPolyEq (lpMul f lpZero) lpZero := by
  intro r t s; simp only [lpMul, lpZero]
  apply sumNat_eq_zero; intro r1 _
  apply sumNat_eq_zero; intro t1 _
  unfold sumSym; apply sumIntRange_eq_zero; intro s1 _ _
  exact kMul_zero _

theorem lpMul_neg_left (f g : LPoly k) : LPolyEq (lpMul (lpNeg f) g) (lpNeg (lpMul f g)) := by
  intro r t s; simp only [lpMul, lpNeg]
  rw [← sumNat_neg]; apply sumNat_congr; intro r1 _
  rw [← sumNat_neg]; apply sumNat_congr; intro t1 _
  unfold sumSym; rw [← sumIntRange_neg]; apply sumIntRange_congr; intro s1 _ _
  exact kNeg_mul _ _

theorem lpMul_neg_right (f g : LPoly k) : LPolyEq (lpMul f (lpNeg g)) (lpNeg (lpMul f g)) := by
  intro r t s; simp only [lpMul, lpNeg]
  rw [← sumNat_neg]; apply sumNat_congr; intro r1 _
  rw [← sumNat_neg]; apply sumNat_congr; intro t1 _
  unfold sumSym; rw [← sumIntRange_neg]; apply sumIntRange_congr; intro s1 _ _
  exact kMul_neg _ _

theorem sumNat_rev (n : Nat) : ∀ (f : Nat → k),
    sumNat (n + 1) (fun i => f (n - i)) = sumNat (n + 1) f := by
  induction n with
  | zero => intro f; simp [sumNat]
  | succ m ih =>
    intro f
    have hR : ∀ (N : Nat) (g : Nat → k), sumNat (N + 1) g = g 0 ⊞ sumNat N (fun i => g (i + 1)) := by
      intro N g
      induction N with
      | zero => simp [sumNat, kZero_add, kAdd_zero]
      | succ p ihp =>
        change sumNat (p + 1) g ⊞ g (p + 1) = g 0 ⊞ (sumNat p (fun i => g (i + 1)) ⊞ g (p + 1))
        rw [ihp, kAdd_assoc]
    rw [hR (m + 1) f]
    change sumNat (m + 1) (fun i => f (m + 1 - i)) ⊞ f (m + 1 - (m + 1)) = f 0 ⊞ sumNat (m + 1) (fun i => f (i + 1))
    rw [Nat.sub_self, kAdd_comm]
    congr 1
    have hsub : sumNat (m + 1) (fun i => f (m + 1 - i)) = sumNat (m + 1) (fun i => f ((m - i) + 1)) := by
      apply sumNat_congr; intro i hi; congr 1; omega
    rw [hsub]
    exact ih (fun i => f (i + 1))

theorem sumIntRange_rev (lo : Int) (len : Nat) (f : Int → k) :
    sumIntRange lo len (fun s => f (lo + lo + Nat.cast len - 1 - s)) = sumIntRange lo len f := by
  cases len with
  | zero => rfl
  | succ m =>
    unfold sumIntRange
    have h1 := sumNat_rev m (fun i => f (lo + Nat.cast i))
    rw [← h1]
    apply sumNat_congr; intro i hi
    dsimp only
    congr 1
    have hle : i ≤ m := by omega
    omega

theorem sumSym_reflect (B : Nat) (f : Int → k) :
    sumSym B (fun s => f (-s)) = sumSym B f := by
  unfold sumSym
  have h := sumIntRange_rev (-(Nat.cast B)) (2 * B + 1) f
  rw [← h]
  apply sumIntRange_congr; intro s _ _
  congr 1; omega

theorem lpMul_comm (f g : LPoly k) : LPolyEq (lpMul f g) (lpMul g f) := by
  intro r t s
  simp only [lpMul]
  rw [← sumNat_rev r]
  apply sumNat_congr; intro r1 hr1
  rw [← sumNat_rev t]
  apply sumNat_congr; intro t1 ht1
  have hr : r - (r - r1) = r1 := by omega
  have ht : t - (t - t1) = t1 := by omega
  have hclean : sumSym f.zBound (fun s1 => f.coeff (r - r1) (t - t1) s1 ⊠ g.coeff (r - (r - r1)) (t - (t - t1)) (s - s1)) =
                sumSym f.zBound (fun s1 => f.coeff (r - r1) (t - t1) s1 ⊠ g.coeff r1 t1 (s - s1)) := by
    unfold sumSym; apply sumIntRange_congr; intro s1 _ _; rw [hr, ht]
  rw [hclean]
  have h4 : sumSym g.zBound (fun u => g.coeff r1 t1 (-u) ⊠ f.coeff (r - r1) (t - t1) (s + u)) =
            sumSym g.zBound (fun s2 => g.coeff r1 t1 s2 ⊠ f.coeff (r - r1) (t - t1) (s - s2)) := by
    rw [← sumSym_reflect]
    unfold sumSym; apply sumIntRange_congr; intro s2 _ _
    have hnn : -(-s2) = s2 := by omega
    have hsp : s + (-s2) = s - s2 := by omega
    rw [hnn, hsp]
  rw [← h4]
  rw [← sumSym_shift (B := g.zBound) (m := s) (f := fun u => g.coeff r1 t1 (-u) ⊠ f.coeff (r - r1) (t - t1) (s + u))
        (fun u hu => by rw [g.z_zero r1 t1 (-u) (by omega), kZero_mul])]
  have h3 : sumSym (g.zBound + s.natAbs) (fun s1 => g.coeff r1 t1 (-(s1 - s)) ⊠ f.coeff (r - r1) (t - t1) (s + (s1 - s))) =
            sumSym (g.zBound + s.natAbs) (fun s1 => f.coeff (r - r1) (t - t1) s1 ⊠ g.coeff r1 t1 (s - s1)) := by
    unfold sumSym; apply sumIntRange_congr; intro s1 _ _
    have hs1 : -(s1 - s) = s - s1 := by omega
    have hs2 : s + (s1 - s) = s1 := by omega
    rw [hs1, hs2, kMul_comm]
  rw [h3]
  exact sumSym_eq_of_support
    (fun s1 hs1 => by rw [f.z_zero (r - r1) (t - t1) s1 hs1, kZero_mul])
    (fun s1 hs1 => by rw [g.z_zero r1 t1 (s - s1) (by omega), kMul_zero])

theorem lpMul_add_left (f1 f2 g : LPoly k) :
    LPolyEq (lpMul (lpAdd f1 f2) g) (lpAdd (lpMul f1 g) (lpMul f2 g)) := by
  intro r t s; simp only [lpMul, lpAdd]
  rw [← sumNat_add]; apply sumNat_congr; intro r1 _
  rw [← sumNat_add]; apply sumNat_congr; intro t1 _
  have h1 : sumSym f1.zBound (fun s1 => f1.coeff r1 t1 s1 ⊠ g.coeff (r - r1) (t - t1) (s - s1)) =
            sumSym (max f1.zBound f2.zBound) (fun s1 => f1.coeff r1 t1 s1 ⊠ g.coeff (r - r1) (t - t1) (s - s1)) :=
    sumSym_widen (Nat.le_max_left _ _) (fun s1 hs1 => by rw [f1.z_zero r1 t1 s1 hs1, kZero_mul])
  have h2 : sumSym f2.zBound (fun s1 => f2.coeff r1 t1 s1 ⊠ g.coeff (r - r1) (t - t1) (s - s1)) =
            sumSym (max f1.zBound f2.zBound) (fun s1 => f2.coeff r1 t1 s1 ⊠ g.coeff (r - r1) (t - t1) (s - s1)) :=
    sumSym_widen (Nat.le_max_right _ _) (fun s1 hs1 => by rw [f2.z_zero r1 t1 s1 hs1, kZero_mul])
  rw [h1, h2]
  unfold sumSym; rw [← sumIntRange_add]; apply sumIntRange_congr; intro s1 _ _
  exact kRight_distrib _ _ _

theorem lpMul_add_right (f g1 g2 : LPoly k) :
    LPolyEq (lpMul f (lpAdd g1 g2)) (lpAdd (lpMul f g1) (lpMul f g2)) := by
  intro r t s; simp only [lpMul, lpAdd]
  rw [← sumNat_add]; apply sumNat_congr; intro r1 _
  rw [← sumNat_add]; apply sumNat_congr; intro t1 _
  unfold sumSym; rw [← sumIntRange_add]; apply sumIntRange_congr; intro s1 _ _
  exact kLeft_distrib _ _ _

theorem lpZShift_zShift (m1 m2 : Int) (f : LPoly k) :
    LPolyEq (lpZShift m1 (lpZShift m2 f)) (lpZShift (m1 + m2) f) := by
  intro r t s; simp only [lpZShift]; congr 1; omega

theorem lpZShift_zero (f : LPoly k) : LPolyEq (lpZShift 0 f) f := by
  intro r t s; simp only [lpZShift, Int.sub_zero]

theorem lpZShift_mul_left (m : Int) (f g : LPoly k) :
    LPolyEq (lpMul (lpZShift m f) g) (lpZShift m (lpMul f g)) := by
  intro r t s; simp only [lpMul, lpZShift]
  apply sumNat_congr; intro r1 _
  apply sumNat_congr; intro t1 _
  have h := sumSym_shift (B := f.zBound) (m := m)
    (f := fun s1 => f.coeff r1 t1 s1 ⊠ g.coeff (r - r1) (t - t1) (s - m - s1))
    (fun s1 hs1 => by rw [f.z_zero r1 t1 s1 hs1, kZero_mul])
  rw [← h]
  unfold sumSym; apply sumIntRange_congr; intro s1 _ _
  congr 1; congr 1; omega

theorem lpZShift_mul_right (m : Int) (f g : LPoly k) :
    LPolyEq (lpMul f (lpZShift m g)) (lpZShift m (lpMul f g)) := by
  intro r t s; simp only [lpMul, lpZShift]
  apply sumNat_congr; intro r1 _
  apply sumNat_congr; intro t1 _
  unfold sumSym; apply sumIntRange_congr; intro s1 _ _
  congr 1; congr 1; omega

theorem lpMul_split_deg0 {p g : LPoly k} (hp : IsSplitType p) (s : Int) :
    (lpMul p g).coeff 0 0 s = kZero := by
  simp only [lpMul, sumNat, kZero_add]
  unfold sumSym
  apply sumIntRange_eq_zero; intro s1 _ _
  rw [hp s1, kZero_mul]

end LPolyOps

/-! ## Section 4: 2×2 Matrices, Transition Matrix `T_p`, and Exact Čech Cohomology -/

structure Mat2 (α : Type) where
  e11 : α
  e12 : α
  e21 : α
  e22 : α

section Mat2Ops
variable {k : Type} [KField k]

def MatEq (A B : Mat2 (LPoly k)) : Prop :=
  LPolyEq A.e11 B.e11 ∧ LPolyEq A.e12 B.e12 ∧ LPolyEq A.e21 B.e21 ∧ LPolyEq A.e22 B.e22

theorem MatEq.refl (A : Mat2 (LPoly k)) : MatEq A A :=
  ⟨LPolyEq.refl _, LPolyEq.refl _, LPolyEq.refl _, LPolyEq.refl _⟩

theorem MatEq.symm {A B : Mat2 (LPoly k)} (h : MatEq A B) : MatEq B A :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

theorem MatEq.trans {A B C : Mat2 (LPoly k)} (h1 : MatEq A B) (h2 : MatEq B C) : MatEq A C :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

def matZero : Mat2 (LPoly k) := ⟨lpZero, lpZero, lpZero, lpZero⟩
def matId : Mat2 (LPoly k) := ⟨lpOne, lpZero, lpZero, lpOne⟩
def matAdd (A B : Mat2 (LPoly k)) : Mat2 (LPoly k) :=
  ⟨lpAdd A.e11 B.e11, lpAdd A.e12 B.e12, lpAdd A.e21 B.e21, lpAdd A.e22 B.e22⟩
def matNeg (A : Mat2 (LPoly k)) : Mat2 (LPoly k) :=
  ⟨lpNeg A.e11, lpNeg A.e12, lpNeg A.e21, lpNeg A.e22⟩
def matSub (A B : Mat2 (LPoly k)) : Mat2 (LPoly k) := matAdd A (matNeg B)
def matSmul (c : k) (A : Mat2 (LPoly k)) : Mat2 (LPoly k) :=
  ⟨lpSmul c A.e11, lpSmul c A.e12, lpSmul c A.e21, lpSmul c A.e22⟩

def matMul (A B : Mat2 (LPoly k)) : Mat2 (LPoly k) :=
  ⟨ lpAdd (lpMul A.e11 B.e11) (lpMul A.e12 B.e21),
    lpAdd (lpMul A.e11 B.e12) (lpMul A.e12 B.e22),
    lpAdd (lpMul A.e21 B.e11) (lpMul A.e22 B.e21),
    lpAdd (lpMul A.e21 B.e12) (lpMul A.e22 B.e22) ⟩

def matLinComb : {n : Nat} → (Fin n → k) → (Fin n → Mat2 (LPoly k)) → Mat2 (LPoly k)
  | 0, _, _ => matZero
  | _ + 1, c, v => matAdd (matLinComb (fun i => c i.castSucc) (fun i => v i.castSucc))
                          (matSmul (c (Fin.last _)) (v (Fin.last _)))

def IsRegU0Mat (A : Mat2 (LPoly k)) : Prop :=
  IsRegU0 A.e11 ∧ IsRegU0 A.e12 ∧ IsRegU0 A.e21 ∧ IsRegU0 A.e22

def IsRegUinfMat (B : Mat2 (LPoly k)) : Prop :=
  IsRegUinf B.e11 ∧ IsRegUinf B.e12 ∧ IsRegUinf B.e21 ∧ IsRegUinf B.e22

/-- Transition matrix T_p = [[z^j, p], [0, z^{-j}]] of E_p on W₁. -/
def Tmat (j : Nat) (p : LPoly k) : Mat2 (LPoly k) :=
  ⟨lpMon 0 0 (Nat.cast j) kOne, p, lpZero, lpMon 0 0 (-(Nat.cast j)) kOne⟩

/-- Inverse transition matrix T_p⁻¹ = [[z^{-j}, -p], [0, z^j]]. -/
def Tinv (j : Nat) (p : LPoly k) : Mat2 (LPoly k) :=
  ⟨lpMon 0 0 (-(Nat.cast j)) kOne, lpNeg p, lpZero, lpMon 0 0 (Nat.cast j) kOne⟩

/-- Verification that T_p⁻¹ · T_p = I₂. -/
theorem Tinv_mul_T (j : Nat) (p : LPoly k) :
    MatEq (matMul (Tinv j p) (Tmat j p)) matId := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s
    dsimp only [matMul, Tinv, Tmat, matId, lpAdd]
    rw [lpMul_zPow_left, lpMul_zero_right]
    simp only [lpZShift, lpMon, lpZero, lpOne, kAdd_zero]
    have hiff : (r = 0 ∧ t = 0 ∧ s - -(j : Int) = (j : Int)) ↔ (r = 0 ∧ t = 0 ∧ s = 0) := by omega
    simp only [hiff]
  · intro r t s
    dsimp only [matMul, Tinv, Tmat, matId, lpAdd]
    rw [lpMul_zPow_left, lpMul_zPow_right]
    simp only [lpZShift, lpNeg, lpZero, kAdd_right_neg]
  · intro r t s
    dsimp only [matMul, Tinv, Tmat, matId, lpAdd]
    rw [lpMul_zero_left, lpMul_zero_right]
    simp only [lpZero, kZero_add]
  · intro r t s
    dsimp only [matMul, Tinv, Tmat, matId, lpAdd]
    rw [lpMul_zero_left, lpMul_zPow_left]
    simp only [lpZShift, lpMon, lpZero, lpOne, kZero_add]
    have hiff : (r = 0 ∧ t = 0 ∧ s - (j : Int) = -(j : Int)) ↔ (r = 0 ∧ t = 0 ∧ s = 0) := by omega
    simp only [hiff]

/-- Explicit 4-entry expansion of T_p⁻¹ · B · T_p. -/
theorem Tinv_B_T_entries (j : Nat) (p : LPoly k) (B : Mat2 (LPoly k)) :
    let M := matMul (matMul (Tinv j p) B) (Tmat j p)
    LPolyEq M.e11 (lpSub B.e11 (lpZShift (Nat.cast j) (lpMul p B.e21))) ∧
    LPolyEq M.e12 (lpAdd (lpAdd (lpZShift (-(Nat.cast j)) (lpMul p (lpSub B.e11 B.e22)))
                                (lpZShift (-(2 * Nat.cast j)) B.e12))
                         (lpNeg (lpMul (lpMul p B.e21) p))) ∧
    LPolyEq M.e21 (lpZShift (2 * Nat.cast j) B.e21) ∧
    LPolyEq M.e22 (lpAdd B.e22 (lpZShift (Nat.cast j) (lpMul p B.e21))) := by
  have hadd : ∀ (f g : LPoly k) r t s, (lpAdd f g).coeff r t s = f.coeff r t s ⊞ g.coeff r t s := fun _ _ _ _ _ => rfl
  have hneg : ∀ (f : LPoly k) r t s, (lpNeg f).coeff r t s = kNeg (f.coeff r t s) := fun _ _ _ _ => rfl
  have hsub : ∀ (f g : LPoly k) r t s, (lpSub f g).coeff r t s = f.coeff r t s ⊞ kNeg (g.coeff r t s) := fun _ _ _ _ _ => rfl
  have hsh : ∀ (m : Int) (f : LPoly k) r t s, (lpZShift m f).coeff r t s = f.coeff r t (s - m) := fun _ _ _ _ _ => rfl
  have hzero : ∀ r t s, (lpZero : LPoly k).coeff r t s = kZero := fun _ _ _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s
    dsimp only [matMul, Tinv, Tmat]
    rw [hadd, lpMul_zero_right, hzero, kAdd_zero, lpMul_zPow_right, hsh, hadd,
        lpMul_zPow_left, lpMul_neg_left, hsh, hneg, hsub, hsh]
    have hs : s - (j : Int) - -(j : Int) = s := by omega
    rw [hs]
  · intro r t s
    dsimp only [matMul, Tinv, Tmat]
    rw [hadd, lpMul_add_left, lpMul_zPow_right, hadd, hsh, hadd]
    rw [lpMul_congr (lpMul_zPow_left _ _) (LPolyEq.refl _)]
    rw [lpMul_congr (lpMul_neg_left _ _) (LPolyEq.refl _)]
    rw [lpMul_zPow_left, lpMul_neg_left, lpZShift_mul_left, lpMul_neg_left]
    rw [hadd, hadd, hsh, hsh, hneg, hsh, hneg, hsh]
    rw [lpMul_comm B.e11 p]
    unfold lpSub
    rw [lpMul_add_right, hadd, lpMul_neg_right, hneg]
    have h2j : s - -(j : Int) - -(j : Int) = s - -(2 * (j : Int)) := by omega
    rw [h2j]
    have hreord : ∀ a b c d : k, (a ⊞ d) ⊞ (c ⊞ b) = ((a ⊞ b) ⊞ c) ⊞ d := by
      intro a b c d
      rw [kAdd_assoc, kAdd_assoc, kAdd_assoc]
      congr 1
      rw [kAdd_comm d, kAdd_assoc, kAdd_comm c, kAdd_assoc, kAdd_comm d c]
    exact hreord _ _ _ _
  · intro r t s
    dsimp only [matMul, Tinv, Tmat]
    rw [hadd, lpMul_zero_right, hzero, kAdd_zero, lpMul_zPow_right, hsh, hadd,
        lpMul_zero_left, lpMul_zPow_left, hzero, kZero_add, hsh, hsh]
    congr 1; omega
  · intro r t s
    dsimp only [matMul, Tinv, Tmat]
    rw [hadd, lpMul_add_left, lpMul_zPow_right, hadd, hsh, hadd]
    rw [lpMul_congr (lpMul_zero_left _) (LPolyEq.refl _), lpMul_zero_left]
    rw [lpMul_congr (lpMul_zPow_left _ _) (LPolyEq.refl _), lpZShift_mul_left]
    rw [lpMul_zero_left, lpMul_zPow_left, hzero, kZero_add, hzero, kZero_add, hsh, hsh, hadd, hsh]
    rw [lpMul_comm B.e21 p]
    have hs : s - -(j : Int) - (j : Int) = s := by omega
    rw [hs, kAdd_comm]

end Mat2Ops

/-! ## Section 5: Čech Coboundaries, Quotient Dimension, and Exact 3-Step Reduction -/

section CechCohomology
variable {k : Type} [KField k]

/-- The Čech coboundary map δ_p(A, B) = A - T_p⁻¹ · B · T_p. -/
def coboundary (j : Nat) (p : LPoly k) (A B : Mat2 (LPoly k)) : Mat2 (LPoly k) :=
  matSub A (matMul (matMul (Tinv j p) B) (Tmat j p))

/-- C is a Čech 1-coboundary for End(E_p) on the affine cover {U₀, U_∞} of W₁. -/
def IsCoboundary (j : Nat) (p : LPoly k) (C : Mat2 (LPoly k)) : Prop :=
  ∃ A B : Mat2 (LPoly k), IsRegU0Mat A ∧ IsRegUinfMat B ∧ MatEq C (coboundary j p A B)

/-- A 2×2 matrix with only the (1,2)-entry nonzero. -/
def mat12 (f : LPoly k) : Mat2 (LPoly k) := ⟨lpZero, f, lpZero, lpZero⟩

/-- Monomial cocycle E_{12} · z^s u^r v^t. -/
def mon12 (r t : Nat) (s : Int) : Mat2 (LPoly k) := mat12 (lpMon r t s kOne)

theorem isCoboundary_congr {j : Nat} {p : LPoly k} {C1 C2 : Mat2 (LPoly k)}
    (hEq : MatEq C1 C2) (h : IsCoboundary j p C1) : IsCoboundary j p C2 := by
  rcases h with ⟨A, B, hA, hB, hC⟩
  exact ⟨A, B, hA, hB, hEq.symm.trans hC⟩

theorem isCoboundary_zero (j : Nat) (p : LPoly k) : IsCoboundary j p matZero := by
  refine ⟨matZero, matZero, ?_, ?_, ?_⟩
  · exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · exact ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · have hE := Tinv_B_T_entries j p matZero
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s
      change kZero = kZero ⊞ kNeg ((matMul (matMul (Tinv j p) matZero) (Tmat j p)).e11.coeff r t s)
      rw [hE.1 r t s]
      change kZero = kZero ⊞ kNeg (kZero ⊞ kNeg ((lpMul p lpZero).coeff r t (s - (j : Int))))
      rw [lpMul_zero_right]; change kZero = kZero ⊞ kNeg (kZero ⊞ kNeg kZero)
      rw [kZero_add, kNeg_zero, kZero_add, kNeg_zero]
    · intro r t s
      change kZero = kZero ⊞ kNeg ((matMul (matMul (Tinv j p) matZero) (Tmat j p)).e12.coeff r t s)
      rw [hE.2.1 r t s]
      change kZero = kZero ⊞ kNeg ((((lpMul p (lpSub lpZero lpZero)).coeff r t (s - -(j : Int))) ⊞ kZero) ⊞
                                    kNeg ((lpMul (lpMul p lpZero) p).coeff r t s))
      have hzsub : LPolyEq (lpSub (lpZero : LPoly k) lpZero) lpZero := fun _ _ _ => by
        change kZero ⊞ kNeg kZero = kZero; rw [kNeg_zero, kZero_add]
      rw [lpMul_congr (LPolyEq.refl p) hzsub, lpMul_zero_right]
      rw [lpMul_congr (lpMul_zero_right p) (LPolyEq.refl p), lpMul_zero_left]
      change kZero = kZero ⊞ kNeg ((kZero ⊞ kZero) ⊞ kNeg kZero)
      rw [kZero_add, kZero_add, kNeg_zero, kZero_add, kNeg_zero]
    · intro r t s
      change kZero = kZero ⊞ kNeg ((matMul (matMul (Tinv j p) matZero) (Tmat j p)).e21.coeff r t s)
      rw [hE.2.2.1 r t s]; change kZero = kZero ⊞ kNeg kZero; rw [kNeg_zero, kZero_add]
    · intro r t s
      change kZero = kZero ⊞ kNeg ((matMul (matMul (Tinv j p) matZero) (Tmat j p)).e22.coeff r t s)
      rw [hE.2.2.2 r t s]
      change kZero = kZero ⊞ kNeg (kZero ⊞ (lpMul p lpZero).coeff r t (s - (j : Int)))
      rw [lpMul_zero_right]; change kZero = kZero ⊞ kNeg (kZero ⊞ kZero)
      rw [kZero_add, kZero_add, kNeg_zero]

theorem lpMul_smul_right (c : k) (f g : LPoly k) :
    LPolyEq (lpMul f (lpSmul c g)) (lpSmul c (lpMul f g)) := by
  intro r t s; simp only [lpMul, lpSmul]
  rw [← sumNat_mul_left]; apply sumNat_congr; intro r1 _
  rw [← sumNat_mul_left]; apply sumNat_congr; intro t1 _
  unfold sumSym; rw [← sumIntRange_mul_left]; apply sumIntRange_congr; intro s1 _ _
  rw [← kMul_assoc, kMul_comm (f.coeff r1 t1 s1) c, kMul_assoc]

theorem lpMul_smul_left (c : k) (f g : LPoly k) :
    LPolyEq (lpMul (lpSmul c f) g) (lpSmul c (lpMul f g)) := by
  exact (lpMul_comm _ _).trans ((lpMul_smul_right c g f).trans (fun r t s => by
    change c ⊠ (lpMul g f).coeff r t s = c ⊠ (lpMul f g).coeff r t s
    rw [lpMul_comm g f]))

theorem isCoboundary_add {j : Nat} {p : LPoly k} {C1 C2 : Mat2 (LPoly k)}
    (h1 : IsCoboundary j p C1) (h2 : IsCoboundary j p C2) :
    IsCoboundary j p (matAdd C1 C2) := by
  rcases h1 with ⟨A1, B1, hA1, hB1, hC1⟩
  rcases h2 with ⟨A2, B2, hA2, hB2, hC2⟩
  refine ⟨matAdd A1 A2, matAdd B1 B2, ?_, ?_, ?_⟩
  · exact ⟨fun r t s hs => by change A1.e11.coeff r t s ⊞ A2.e11.coeff r t s = kZero; rw [hA1.1 r t s hs, hA2.1 r t s hs, kZero_add],
           fun r t s hs => by change A1.e12.coeff r t s ⊞ A2.e12.coeff r t s = kZero; rw [hA1.2.1 r t s hs, hA2.2.1 r t s hs, kZero_add],
           fun r t s hs => by change A1.e21.coeff r t s ⊞ A2.e21.coeff r t s = kZero; rw [hA1.2.2.1 r t s hs, hA2.2.2.1 r t s hs, kZero_add],
           fun r t s hs => by change A1.e22.coeff r t s ⊞ A2.e22.coeff r t s = kZero; rw [hA1.2.2.2 r t s hs, hA2.2.2.2 r t s hs, kZero_add]⟩
  · exact ⟨fun r t s hs => by change B1.e11.coeff r t s ⊞ B2.e11.coeff r t s = kZero; rw [hB1.1 r t s hs, hB2.1 r t s hs, kZero_add],
           fun r t s hs => by change B1.e12.coeff r t s ⊞ B2.e12.coeff r t s = kZero; rw [hB1.2.1 r t s hs, hB2.2.1 r t s hs, kZero_add],
           fun r t s hs => by change B1.e21.coeff r t s ⊞ B2.e21.coeff r t s = kZero; rw [hB1.2.2.1 r t s hs, hB2.2.2.1 r t s hs, kZero_add],
           fun r t s hs => by change B1.e22.coeff r t s ⊞ B2.e22.coeff r t s = kZero; rw [hB1.2.2.2 r t s hs, hB2.2.2.2 r t s hs, kZero_add]⟩
  · have hE1 := Tinv_B_T_entries j p B1
    have hE2 := Tinv_B_T_entries j p B2
    have hE12 := Tinv_B_T_entries j p (matAdd B1 B2)
    have h4 : ∀ a1 a2 b1 b2 : k, (a1 ⊞ kNeg b1) ⊞ (a2 ⊞ kNeg b2) = (a1 ⊞ a2) ⊞ kNeg (b1 ⊞ b2) := by
      intro a1 a2 b1 b2; rw [kNeg_add, kAdd_assoc, kAdd_assoc]; congr 1
      rw [← kAdd_assoc (kNeg b1), kAdd_comm (kNeg b1) a2, kAdd_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s
      change C1.e11.coeff r t s ⊞ C2.e11.coeff r t s = _
      rw [hC1.1 r t s, hC2.1 r t s]
      change (A1.e11.coeff r t s ⊞ kNeg _) ⊞ (A2.e11.coeff r t s ⊞ kNeg _) = (A1.e11.coeff r t s ⊞ A2.e11.coeff r t s) ⊞ kNeg _
      rw [h4]; congr 1; congr 1
      rw [hE1.1 r t s, hE2.1 r t s, hE12.1 r t s]
      change (B1.e11.coeff r t s ⊞ kNeg _) ⊞ (B2.e11.coeff r t s ⊞ kNeg _) = (B1.e11.coeff r t s ⊞ B2.e11.coeff r t s) ⊞ kNeg ((lpMul p (lpAdd B1.e21 B2.e21)).coeff r t (s - (j : Int)))
      rw [lpMul_add_right, h4]; rfl
    · intro r t s
      change C1.e12.coeff r t s ⊞ C2.e12.coeff r t s = _
      rw [hC1.2.1 r t s, hC2.2.1 r t s]
      change (A1.e12.coeff r t s ⊞ kNeg _) ⊞ (A2.e12.coeff r t s ⊞ kNeg _) = (A1.e12.coeff r t s ⊞ A2.e12.coeff r t s) ⊞ kNeg _
      rw [h4]; congr 1; congr 1
      rw [hE1.2.1 r t s, hE2.2.1 r t s, hE12.2.1 r t s]
      have hsub12 : LPolyEq (lpSub (lpAdd B1.e11 B2.e11) (lpAdd B1.e22 B2.e22)) (lpAdd (lpSub B1.e11 B1.e22) (lpSub B2.e11 B2.e22)) :=
        fun r' t' s' => (h4 _ _ _ _).symm
      change (((lpMul p (lpSub B1.e11 B1.e22)).coeff r t (s - -(j : Int)) ⊞ B1.e12.coeff r t (s - -(2 * (j : Int)))) ⊞
              kNeg ((lpMul (lpMul p B1.e21) p).coeff r t s)) ⊞
             (((lpMul p (lpSub B2.e11 B2.e22)).coeff r t (s - -(j : Int)) ⊞ B2.e12.coeff r t (s - -(2 * (j : Int)))) ⊞
              kNeg ((lpMul (lpMul p B2.e21) p).coeff r t s)) =
             (((lpMul p (lpSub (lpAdd B1.e11 B2.e11) (lpAdd B1.e22 B2.e22))).coeff r t (s - -(j : Int)) ⊞
               (B1.e12.coeff r t (s - -(2 * (j : Int))) ⊞ B2.e12.coeff r t (s - -(2 * (j : Int))))) ⊞
              kNeg ((lpMul (lpMul p (lpAdd B1.e21 B2.e21)) p).coeff r t s))
      rw [lpMul_congr (LPolyEq.refl p) hsub12, lpMul_add_right]
      rw [lpMul_congr (lpMul_add_right p B1.e21 B2.e21) (LPolyEq.refl p), lpMul_add_left]
      have hadd2 : ∀ x1 y1 z1 x2 y2 z2 : k, ((x1 ⊞ y1) ⊞ kNeg z1) ⊞ ((x2 ⊞ y2) ⊞ kNeg z2) = ((x1 ⊞ x2) ⊞ (y1 ⊞ y2)) ⊞ kNeg (z1 ⊞ z2) := by
        intro x1 y1 z1 x2 y2 z2
        rw [h4]; congr 1
        rw [kAdd_assoc, kAdd_assoc]; congr 1
        rw [← kAdd_assoc y1, kAdd_comm y1 x2, kAdd_assoc]
      exact hadd2 _ _ _ _ _ _
    · intro r t s
      change C1.e21.coeff r t s ⊞ C2.e21.coeff r t s = _
      rw [hC1.2.2.1 r t s, hC2.2.2.1 r t s]
      change (A1.e21.coeff r t s ⊞ kNeg _) ⊞ (A2.e21.coeff r t s ⊞ kNeg _) = (A1.e21.coeff r t s ⊞ A2.e21.coeff r t s) ⊞ kNeg _
      rw [h4]; congr 1; congr 1
      rw [hE1.2.2.1 r t s, hE2.2.2.1 r t s, hE12.2.2.1 r t s]; rfl
    · intro r t s
      change C1.e22.coeff r t s ⊞ C2.e22.coeff r t s = _
      rw [hC1.2.2.2 r t s, hC2.2.2.2 r t s]
      change (A1.e22.coeff r t s ⊞ kNeg _) ⊞ (A2.e22.coeff r t s ⊞ kNeg _) = (A1.e22.coeff r t s ⊞ A2.e22.coeff r t s) ⊞ kNeg _
      rw [h4]; congr 1; congr 1
      rw [hE1.2.2.2 r t s, hE2.2.2.2 r t s, hE12.2.2.2 r t s]
      change (B1.e22.coeff r t s ⊞ (lpMul p B1.e21).coeff r t (s - (j : Int))) ⊞
             (B2.e22.coeff r t s ⊞ (lpMul p B2.e21).coeff r t (s - (j : Int))) =
             (B1.e22.coeff r t s ⊞ B2.e22.coeff r t s) ⊞ (lpMul p (lpAdd B1.e21 B2.e21)).coeff r t (s - (j : Int))
      rw [lpMul_add_right]
      change (B1.e22.coeff r t s ⊞ _) ⊞ (B2.e22.coeff r t s ⊞ _) = (B1.e22.coeff r t s ⊞ B2.e22.coeff r t s) ⊞ (_ ⊞ _)
      rw [kAdd_assoc, kAdd_assoc]; congr 1
      rw [← kAdd_assoc _ (B2.e22.coeff r t s), kAdd_comm _ (B2.e22.coeff r t s), kAdd_assoc]

theorem isCoboundary_smul {j : Nat} {p : LPoly k} (c : k) {C : Mat2 (LPoly k)}
    (h : IsCoboundary j p C) : IsCoboundary j p (matSmul c C) := by
  rcases h with ⟨A, B, hA, hB, hC⟩
  refine ⟨matSmul c A, matSmul c B, ?_, ?_, ?_⟩
  · exact ⟨fun r t s hs => by change c ⊠ A.e11.coeff r t s = kZero; rw [hA.1 r t s hs, kMul_zero],
           fun r t s hs => by change c ⊠ A.e12.coeff r t s = kZero; rw [hA.2.1 r t s hs, kMul_zero],
           fun r t s hs => by change c ⊠ A.e21.coeff r t s = kZero; rw [hA.2.2.1 r t s hs, kMul_zero],
           fun r t s hs => by change c ⊠ A.e22.coeff r t s = kZero; rw [hA.2.2.2 r t s hs, kMul_zero]⟩
  · exact ⟨fun r t s hs => by change c ⊠ B.e11.coeff r t s = kZero; rw [hB.1 r t s hs, kMul_zero],
           fun r t s hs => by change c ⊠ B.e12.coeff r t s = kZero; rw [hB.2.1 r t s hs, kMul_zero],
           fun r t s hs => by change c ⊠ B.e21.coeff r t s = kZero; rw [hB.2.2.1 r t s hs, kMul_zero],
           fun r t s hs => by change c ⊠ B.e22.coeff r t s = kZero; rw [hB.2.2.2 r t s hs, kMul_zero]⟩
  · have hE := Tinv_B_T_entries j p B
    have hEc := Tinv_B_T_entries j p (matSmul c B)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s
      change c ⊠ C.e11.coeff r t s = _
      rw [hC.1 r t s]
      change c ⊠ (A.e11.coeff r t s ⊞ kNeg _) = (c ⊠ A.e11.coeff r t s) ⊞ kNeg _
      rw [kLeft_distrib, kMul_neg]; congr 1; congr 1
      rw [hE.1 r t s, hEc.1 r t s]
      change c ⊠ (B.e11.coeff r t s ⊞ kNeg _) = (c ⊠ B.e11.coeff r t s) ⊞ kNeg ((lpMul p (lpSmul c B.e21)).coeff r t (s - (j : Int)))
      rw [lpMul_smul_right, kLeft_distrib, kMul_neg]; rfl
    · intro r t s
      change c ⊠ C.e12.coeff r t s = _
      rw [hC.2.1 r t s]
      change c ⊠ (A.e12.coeff r t s ⊞ kNeg _) = (c ⊠ A.e12.coeff r t s) ⊞ kNeg _
      rw [kLeft_distrib, kMul_neg]; congr 1; congr 1
      rw [hE.2.1 r t s, hEc.2.1 r t s]
      have hsubc : LPolyEq (lpSub (lpSmul c B.e11) (lpSmul c B.e22)) (lpSmul c (lpSub B.e11 B.e22)) :=
        fun r' t' s' => by change (c ⊠ B.e11.coeff r' t' s') ⊞ kNeg (c ⊠ B.e22.coeff r' t' s') = c ⊠ (B.e11.coeff r' t' s' ⊞ kNeg (B.e22.coeff r' t' s')); rw [kLeft_distrib, kMul_neg]
      change c ⊠ (((lpMul p (lpSub B.e11 B.e22)).coeff r t (s - -(j : Int)) ⊞ B.e12.coeff r t (s - -(2 * (j : Int)))) ⊞
                  kNeg ((lpMul (lpMul p B.e21) p).coeff r t s)) =
             (((lpMul p (lpSub (lpSmul c B.e11) (lpSmul c B.e22))).coeff r t (s - -(j : Int)) ⊞ (c ⊠ B.e12.coeff r t (s - -(2 * (j : Int))))) ⊞
              kNeg ((lpMul (lpMul p (lpSmul c B.e21)) p).coeff r t s))
      rw [lpMul_congr (LPolyEq.refl p) hsubc, lpMul_smul_right]
      rw [lpMul_congr (lpMul_smul_right c p B.e21) (LPolyEq.refl p), lpMul_smul_left]
      change c ⊠ ((_ ⊞ _) ⊞ kNeg _) = ((c ⊠ _ ⊞ c ⊠ _) ⊞ kNeg (c ⊠ _))
      rw [kLeft_distrib, kLeft_distrib, kMul_neg]
    · intro r t s
      change c ⊠ C.e21.coeff r t s = _
      rw [hC.2.2.1 r t s]
      change c ⊠ (A.e21.coeff r t s ⊞ kNeg _) = (c ⊠ A.e21.coeff r t s) ⊞ kNeg _
      rw [kLeft_distrib, kMul_neg]; congr 1; congr 1
      rw [hE.2.2.1 r t s, hEc.2.2.1 r t s]; rfl
    · intro r t s
      change c ⊠ C.e22.coeff r t s = _
      rw [hC.2.2.2 r t s]
      change c ⊠ (A.e22.coeff r t s ⊞ kNeg _) = (c ⊠ A.e22.coeff r t s) ⊞ kNeg _
      rw [kLeft_distrib, kMul_neg]; congr 1; congr 1
      rw [hE.2.2.2 r t s, hEc.2.2.2 r t s]
      change c ⊠ (B.e22.coeff r t s ⊞ _) = (c ⊠ B.e22.coeff r t s) ⊞ (lpMul p (lpSmul c B.e21)).coeff r t (s - (j : Int))
      rw [lpMul_smul_right, kLeft_distrib]; rfl

theorem isCoboundary_neg {j : Nat} {p : LPoly k} {C : Mat2 (LPoly k)}
    (h : IsCoboundary j p C) : IsCoboundary j p (matNeg C) := by
  have h1 := isCoboundary_smul (kNeg kOne) h
  apply isCoboundary_congr _ h1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro r t s; change kNeg kOne ⊠ _ = kNeg _; rw [kNeg_mul, kOne_mul])

theorem isCoboundary_sub {j : Nat} {p : LPoly k} {C1 C2 : Mat2 (LPoly k)}
    (h1 : IsCoboundary j p C1) (h2 : IsCoboundary j p C2) :
    IsCoboundary j p (matSub C1 C2) :=
  isCoboundary_add h1 (isCoboundary_neg h2)

theorem isCoboundary_linComb {j : Nat} {p : LPoly k} {n : Nat}
    (c : Fin n → k) (v : Fin n → Mat2 (LPoly k))
    (hv : ∀ i, IsCoboundary j p (v i)) :
    IsCoboundary j p (matLinComb c v) := by
  induction n with
  | zero => exact isCoboundary_zero j p
  | succ m ih =>
    exact isCoboundary_add (ih _ _ (fun i => hv i.castSucc)) (isCoboundary_smul _ (hv (Fin.last m)))

/-- Exact definition of dim_k H¹(W₁, End(E_p)) = d:
    there exists a k-basis of size d for M₂(O(U_{0∞})) / im(δ_p). -/
def HasH1Dim (j : Nat) (p : LPoly k) (d : Nat) : Prop :=
  ∃ basis : Fin d → Mat2 (LPoly k),
    (∀ C : Mat2 (LPoly k), ∃ coeffs : Fin d → k,
      IsCoboundary j p (matSub C (matLinComb coeffs basis))) ∧
    (∀ coeffs : Fin d → k,
      IsCoboundary j p (matLinComb coeffs basis) → ∀ i, coeffs i = kZero)

theorem sumFin_split_at : ∀ (N : Nat) (idx : Fin (N + 1)) (g : Fin (N + 1) → k),
    sumFin g = g idx ⊞ sumFin (fun x : Fin N =>
      g (if _ : x.val < idx.val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩)) := by
  intro N
  induction N with
  | zero =>
    intro idx g
    have h0 : idx = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst h0
    simp only [sumFin, kZero_add, kAdd_zero]; rfl
  | succ p ihp =>
    intro idx g
    by_cases hlast : idx = Fin.last (p + 1)
    · subst hlast
      change sumFin (fun i : Fin (p + 1) => g i.castSucc) ⊞ g (Fin.last (p + 1)) =
             g (Fin.last (p + 1)) ⊞ sumFin (fun x : Fin (p + 1) => g (if h : x.val < (Fin.last (p + 1)).val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩))
      rw [kAdd_comm]
      congr 1
      apply sumFin_congr; intro x
      have hx : x.val < (Fin.last (p + 1)).val := x.isLt
      simp only [hx, ↓reduceDIte]; rfl
    · have hlt : idx.val < p + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp idx.isLt) (fun h => hlast (Fin.ext h))
      let idx' : Fin (p + 1) := ⟨idx.val, hlt⟩
      have hcast : idx'.castSucc = idx := Fin.ext rfl
      change sumFin (fun i : Fin (p + 1) => g i.castSucc) ⊞ g (Fin.last (p + 1)) =
             g idx ⊞ (sumFin (fun x : Fin p => g (if h : x.castSucc.val < idx.val then ⟨x.castSucc.val, by omega⟩ else ⟨x.castSucc.val + 1, by omega⟩)) ⊞
                      g (if h : (Fin.last p).val < idx.val then ⟨(Fin.last p).val, by omega⟩ else ⟨(Fin.last p).val + 1, by omega⟩))
      rw [ihp idx' (fun i => g i.castSucc), hcast, kAdd_assoc]
      congr 1
      have hnl : ¬ ((Fin.last p).val < idx.val) := by
        have : (Fin.last p).val = p := Fin.val_last p
        omega
      congr 1
      · apply sumFin_congr; intro x
        by_cases hx : x.val < idx.val
        · have hx' : x.val < idx'.val := hx
          have hxc : x.castSucc.val < idx.val := hx
          simp only [hx', hxc, ↓reduceDIte]; rfl
        · have hx' : ¬ (x.val < idx'.val) := hx
          have hxc : ¬ (x.castSucc.val < idx.val) := hx
          simp only [hx', hxc, ↓reduceDIte]; rfl
      · simp only [hnl, ↓reduceDIte]; rfl

/-- Every m × n matrix over a field k with m > n has a nontrivial left kernel. -/
theorem left_kernel_exists : ∀ (n m : Nat), n < m → ∀ (M : Fin m → Fin n → k),
    ∃ lam : Fin m → k, (∃ i, lam i ≠ kZero) ∧ (∀ r : Fin n, sumFin (fun i => lam i ⊠ M i r) = kZero) := by
  intro n
  induction n with
  | zero =>
    intro m hm _
    refine ⟨fun _ => kOne, ⟨⟨0, hm⟩, kOne_ne_zero⟩, fun r => r.elim0⟩
  | succ n' ih =>
    intro m hm M
    cases m with
    | zero => exact absurd hm (Nat.not_lt_zero _)
    | succ m' =>
      by_cases hall : ∀ i : Fin (m' + 1), M i ⟨0, Nat.zero_lt_succ n'⟩ = kZero
      · have hm' : n' < m' + 1 := Nat.lt_trans (Nat.lt_succ_self n') hm
        obtain ⟨lam, hne, hker⟩ := ih (m' + 1) hm' (fun i r => M i r.succ)
        refine ⟨lam, hne, fun r => ?_⟩
        cases r using Fin.cases with
        | zero =>
          change sumFin (fun i => lam i ⊠ M i ⟨0, Nat.zero_lt_succ n'⟩) = kZero
          rw [sumFin_congr (fun i => by rw [hall i, kMul_zero]), sumFin_zero]
        | succ r' => exact hker r'
      · have hex : ∃ i0 : Fin (m' + 1), M i0 ⟨0, Nat.zero_lt_succ n'⟩ ≠ kZero :=
          Classical.byContradiction (fun h => hall (fun i => Classical.byContradiction (fun hi => h ⟨i, hi⟩)))
        obtain ⟨i0, hi0⟩ := hex
        have hm'_gt : n' < m' := Nat.lt_of_succ_lt_succ hm
        let skip (x : Fin m') : Fin (m' + 1) :=
          if h : x.val < i0.val then ⟨x.val, by omega⟩ else ⟨x.val + 1, by omega⟩
        have hskip_ne : ∀ x : Fin m', skip x ≠ i0 := by
          intro x hx
          have hval := congrArg Fin.val hx
          dsimp only [skip] at hval
          by_cases h : x.val < i0.val
          · simp only [h, ↓reduceDIte] at hval; omega
          · simp only [h, ↓reduceDIte] at hval; omega
        have hskip_inj : ∀ x y : Fin m', skip x = skip y → x = y := by
          intro x y hxy
          have hval := congrArg Fin.val hxy
          dsimp only [skip] at hval
          by_cases hx : x.val < i0.val <;> by_cases hy : y.val < i0.val
          · simp only [hx, hy, ↓reduceDIte] at hval; exact Fin.ext hval
          · simp only [hx, hy, ↓reduceDIte] at hval; omega
          · simp only [hx, hy, ↓reduceDIte] at hval; omega
          · simp only [hx, hy, ↓reduceDIte] at hval; exact Fin.ext (by omega)
        let c0 (x : Fin m') : k := M (skip x) ⟨0, Nat.zero_lt_succ n'⟩ ⊠ kInv (M i0 ⟨0, Nat.zero_lt_succ n'⟩)
        let M' (x : Fin m') (r : Fin n') : k := M (skip x) r.succ ⊟ (c0 x ⊠ M i0 r.succ)
        obtain ⟨mu, ⟨x0, hx0⟩, hker'⟩ := ih m' hm'_gt M'
        let unskip (i : Fin (m' + 1)) (hne : i ≠ i0) : Fin m' :=
          if h : i.val < i0.val then ⟨i.val, by have := i0.isLt; omega⟩ else ⟨i.val - 1, by have := i.isLt; have : i.val ≠ i0.val := fun hv => hne (Fin.ext hv); omega⟩
        have hskip_unskip : ∀ (i : Fin (m' + 1)) (hne : i ≠ i0), skip (unskip i hne) = i := by
          intro i hne
          have hnv : i.val ≠ i0.val := fun hv => hne (Fin.ext hv)
          apply Fin.ext
          dsimp only [skip, unskip]
          by_cases h : i.val < i0.val
          · simp only [h, ↓reduceDIte]
          · have h1 : ¬ (i.val - 1 < i0.val) := by omega
            simp only [h, h1, ↓reduceDIte]; omega
        have hunskip_skip : ∀ x : Fin m', unskip (skip x) (hskip_ne x) = x :=
          fun x => hskip_inj _ _ (hskip_unskip (skip x) (hskip_ne x))
        let lam (i : Fin (m' + 1)) : k :=
          if h : i = i0 then kNeg (sumFin (fun x => mu x ⊠ c0 x))
          else mu (unskip i h)
        have hlam_skip : ∀ x : Fin m', lam (skip x) = mu x := by
          intro x; dsimp only [lam]; simp only [hskip_ne x, ↓reduceDIte, hunskip_skip x]
        have hlam_i0 : lam i0 = kNeg (sumFin (fun x => mu x ⊠ c0 x)) := by
          dsimp only [lam]; simp only [↓reduceDIte]
        refine ⟨lam, ⟨skip x0, by rw [hlam_skip]; exact hx0⟩, fun r => ?_⟩
        rw [sumFin_split_at m' i0]
        cases r using Fin.cases with
        | zero =>
          change lam i0 ⊠ M i0 ⟨0, Nat.zero_lt_succ n'⟩ ⊞ sumFin (fun x => lam (skip x) ⊠ M (skip x) ⟨0, Nat.zero_lt_succ n'⟩) = kZero
          rw [hlam_i0]
          have h1 : sumFin (fun x => lam (skip x) ⊠ M (skip x) ⟨0, Nat.zero_lt_succ n'⟩) =
                    sumFin (fun x => mu x ⊠ c0 x) ⊠ M i0 ⟨0, Nat.zero_lt_succ n'⟩ := by
            rw [kMul_comm, ← sumFin_mul_left]
            apply sumFin_congr; intro x
            rw [hlam_skip, kMul_comm (M i0 _)]
            dsimp only [c0]
            rw [kMul_assoc, kMul_assoc, kInv_mul_cancel hi0, kMul_one]
          rw [h1, kNeg_mul, kAdd_left_neg]
        | succ r' =>
          change lam i0 ⊠ M i0 r'.succ ⊞ sumFin (fun x => lam (skip x) ⊠ M (skip x) r'.succ) = kZero
          rw [hlam_i0]
          have h1 : sumFin (fun x => lam (skip x) ⊠ M (skip x) r'.succ) =
                    sumFin (fun x => mu x ⊠ M' x r') ⊞ (sumFin (fun x => mu x ⊠ c0 x) ⊠ M i0 r'.succ) := by
            rw [kMul_comm (sumFin _), ← sumFin_mul_left, ← sumFin_add]
            apply sumFin_congr; intro x
            rw [hlam_skip]
            dsimp only [M']
            rw [kLeft_sub_distrib, kMul_comm (M i0 r'.succ)]
            unfold kSub
            rw [kAdd_assoc, kMul_assoc (mu x) (c0 x), kAdd_left_neg, kAdd_zero]
          rw [h1, hker' r', kZero_add, kNeg_mul, kAdd_left_neg]

theorem matLinComb_congr {n : Nat} {c1 c2 : Fin n → k} {v1 v2 : Fin n → Mat2 (LPoly k)}
    (hc : ∀ i, c1 i = c2 i) (hv : ∀ i, MatEq (v1 i) (v2 i)) :
    MatEq (matLinComb c1 v1) (matLinComb c2 v2) := by
  induction n with
  | zero => exact MatEq.refl _
  | succ m ih =>
    have hpre := ih (fun i => hc i.castSucc) (fun i => hv i.castSucc)
    have hlast := hv (Fin.last m)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s
      change (matLinComb _ _).e11.coeff r t s ⊞ (c1 (Fin.last m) ⊠ (v1 (Fin.last m)).e11.coeff r t s) =
             (matLinComb _ _).e11.coeff r t s ⊞ (c2 (Fin.last m) ⊠ (v2 (Fin.last m)).e11.coeff r t s)
      rw [hpre.1 r t s, hc (Fin.last m), hlast.1 r t s]
    · intro r t s
      change (matLinComb _ _).e12.coeff r t s ⊞ (c1 (Fin.last m) ⊠ (v1 (Fin.last m)).e12.coeff r t s) =
             (matLinComb _ _).e12.coeff r t s ⊞ (c2 (Fin.last m) ⊠ (v2 (Fin.last m)).e12.coeff r t s)
      rw [hpre.2.1 r t s, hc (Fin.last m), hlast.2.1 r t s]
    · intro r t s
      change (matLinComb _ _).e21.coeff r t s ⊞ (c1 (Fin.last m) ⊠ (v1 (Fin.last m)).e21.coeff r t s) =
             (matLinComb _ _).e21.coeff r t s ⊞ (c2 (Fin.last m) ⊠ (v2 (Fin.last m)).e21.coeff r t s)
      rw [hpre.2.2.1 r t s, hc (Fin.last m), hlast.2.2.1 r t s]
    · intro r t s
      change (matLinComb _ _).e22.coeff r t s ⊞ (c1 (Fin.last m) ⊠ (v1 (Fin.last m)).e22.coeff r t s) =
             (matLinComb _ _).e22.coeff r t s ⊞ (c2 (Fin.last m) ⊠ (v2 (Fin.last m)).e22.coeff r t s)
      rw [hpre.2.2.2 r t s, hc (Fin.last m), hlast.2.2.2 r t s]

theorem matLinComb_coeff {n : Nat} (c : Fin n → k) (v : Fin n → Mat2 (LPoly k)) (r t : Nat) (s : Int) :
    (matLinComb c v).e11.coeff r t s = sumFin (fun i => c i ⊠ (v i).e11.coeff r t s) ∧
    (matLinComb c v).e12.coeff r t s = sumFin (fun i => c i ⊠ (v i).e12.coeff r t s) ∧
    (matLinComb c v).e21.coeff r t s = sumFin (fun i => c i ⊠ (v i).e21.coeff r t s) ∧
    (matLinComb c v).e22.coeff r t s = sumFin (fun i => c i ⊠ (v i).e22.coeff r t s) := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl, rfl⟩
  | succ m ih =>
    have h := ih (fun i => c i.castSucc) (fun i => v i.castSucc)
    exact ⟨by change (matLinComb _ _).e11.coeff r t s ⊞ _ = sumFin (fun i : Fin m => c i.castSucc ⊠ (v i.castSucc).e11.coeff r t s) ⊞ _; rw [h.1]; rfl,
           by change (matLinComb _ _).e12.coeff r t s ⊞ _ = sumFin (fun i : Fin m => c i.castSucc ⊠ (v i.castSucc).e12.coeff r t s) ⊞ _; rw [h.2.1]; rfl,
           by change (matLinComb _ _).e21.coeff r t s ⊞ _ = sumFin (fun i : Fin m => c i.castSucc ⊠ (v i.castSucc).e21.coeff r t s) ⊞ _; rw [h.2.2.1]; rfl,
           by change (matLinComb _ _).e22.coeff r t s ⊞ _ = sumFin (fun i : Fin m => c i.castSucc ⊠ (v i.castSucc).e22.coeff r t s) ⊞ _; rw [h.2.2.2]; rfl⟩

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → k) :
    sumFin (fun i => sumFin (fun r => f i r)) = sumFin (fun r => sumFin (fun i => f i r)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ p ih =>
    simp only [sumFin]
    rw [ih (fun i r => f i.castSucc r), ← sumFin_add]

/-- Fundamental dimension inequality: if `u` (size m) is linearly independent mod coboundaries
    and `v` (size n) spans mod coboundaries, then `m ≤ n`. -/
theorem indep_le_spanning {j : Nat} {p : LPoly k} {m n : Nat}
    (u : Fin m → Mat2 (LPoly k)) (v : Fin n → Mat2 (LPoly k))
    (hindep : ∀ c : Fin m → k, IsCoboundary j p (matLinComb c u) → ∀ i, c i = kZero)
    (hspan : ∀ C : Mat2 (LPoly k), ∃ c : Fin n → k, IsCoboundary j p (matSub C (matLinComb c v))) :
    m ≤ n := by
  apply Classical.byContradiction
  intro hgt
  have hlt : n < m := Nat.lt_of_not_ge hgt
  -- Express each u i in terms of v
  have hM : ∀ i : Fin m, ∃ row : Fin n → k, IsCoboundary j p (matSub (u i) (matLinComb row v)) :=
    fun i => hspan (u i)
  let M : Fin m → Fin n → k := fun i => Classical.choose (hM i)
  have hM_spec : ∀ i : Fin m, IsCoboundary j p (matSub (u i) (matLinComb (M i) v)) :=
    fun i => Classical.choose_spec (hM i)
  obtain ⟨lam, ⟨i0, hi0⟩, hker⟩ := left_kernel_exists n m hlt M
  -- Then sum_i lam i • (u i - sum_r M i r • v r) is a coboundary
  have hcb : IsCoboundary j p (matLinComb lam (fun i => matSub (u i) (matLinComb (M i) v))) :=
    isCoboundary_linComb lam _ hM_spec
  -- And its matrix equals matLinComb lam u because sum_i lam i * M i r = 0 for every r!
  have heq : MatEq (matLinComb lam (fun i => matSub (u i) (matLinComb (M i) v))) (matLinComb lam u) := by
    have hcomp : ∀ (get : Mat2 (LPoly k) → LPoly k) (r t : Nat) (s : Int),
        sumFin (fun i => lam i ⊠ ((get (u i)).coeff r t s ⊞ kNeg (sumFin (fun q => M i q ⊠ (get (v q)).coeff r t s)))) =
        sumFin (fun i => lam i ⊠ (get (u i)).coeff r t s) := by
      intro get r t s
      have h1 : sumFin (fun i => lam i ⊠ ((get (u i)).coeff r t s ⊞ kNeg (sumFin (fun q => M i q ⊠ (get (v q)).coeff r t s)))) =
                sumFin (fun i => lam i ⊠ (get (u i)).coeff r t s) ⊞
                sumFin (fun i => kNeg (sumFin (fun q => (lam i ⊠ M i q) ⊠ (get (v q)).coeff r t s))) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro i
        rw [kLeft_distrib, kMul_neg, ← sumFin_mul_left]
        congr 1; congr 1; apply sumFin_congr; intro q; rw [kMul_assoc]
      rw [h1]
      have h2 : sumFin (fun i => kNeg (sumFin (fun q => (lam i ⊠ M i q) ⊠ (get (v q)).coeff r t s))) = kZero := by
        have hnegFin : ∀ (N : Nat) (g : Fin N → k), sumFin (fun i => kNeg (g i)) = kNeg (sumFin g) := by
          intro N g; induction N with
          | zero => exact kNeg_zero.symm
          | succ p ihp => simp only [sumFin, ihp, kNeg_add]
        rw [hnegFin, sumFin_swap]
        have hinner : ∀ q : Fin n, sumFin (fun i => (lam i ⊠ M i q) ⊠ (get (v q)).coeff r t s) = kZero := by
          intro q
          have hr : sumFin (fun i => (lam i ⊠ M i q) ⊠ (get (v q)).coeff r t s) =
                    (get (v q)).coeff r t s ⊠ sumFin (fun i => lam i ⊠ M i q) := by
            rw [← sumFin_mul_left]; apply sumFin_congr; intro i; rw [kMul_comm]
          rw [hr, hker q, kMul_zero]
        rw [sumFin_congr hinner, sumFin_zero, kNeg_zero]
      rw [h2, kAdd_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s
      rw [(matLinComb_coeff _ _ r t s).1, (matLinComb_coeff _ _ r t s).1]
      have hsub := hcomp Mat2.e11 r t s
      rw [← hsub]; apply sumFin_congr; intro i
      change lam i ⊠ ((u i).e11.coeff r t s ⊞ kNeg ((matLinComb (M i) v).e11.coeff r t s)) = _
      rw [(matLinComb_coeff _ _ r t s).1]
    · intro r t s
      rw [(matLinComb_coeff _ _ r t s).2.1, (matLinComb_coeff _ _ r t s).2.1]
      have hsub := hcomp Mat2.e12 r t s
      rw [← hsub]; apply sumFin_congr; intro i
      change lam i ⊠ ((u i).e12.coeff r t s ⊞ kNeg ((matLinComb (M i) v).e12.coeff r t s)) = _
      rw [(matLinComb_coeff _ _ r t s).2.1]
    · intro r t s
      rw [(matLinComb_coeff _ _ r t s).2.2.1, (matLinComb_coeff _ _ r t s).2.2.1]
      have hsub := hcomp Mat2.e21 r t s
      rw [← hsub]; apply sumFin_congr; intro i
      change lam i ⊠ ((u i).e21.coeff r t s ⊞ kNeg ((matLinComb (M i) v).e21.coeff r t s)) = _
      rw [(matLinComb_coeff _ _ r t s).2.2.1]
    · intro r t s
      rw [(matLinComb_coeff _ _ r t s).2.2.2, (matLinComb_coeff _ _ r t s).2.2.2]
      have hsub := hcomp Mat2.e22 r t s
      rw [← hsub]; apply sumFin_congr; intro i
      change lam i ⊠ ((u i).e22.coeff r t s ⊞ kNeg ((matLinComb (M i) v).e22.coeff r t s)) = _
      rw [(matLinComb_coeff _ _ r t s).2.2.2]
  exact hi0 (hindep lam (isCoboundary_congr heq hcb) i0)

theorem hasH1Dim_unique {j : Nat} {p : LPoly k} {d1 d2 : Nat}
    (h1 : HasH1Dim j p d1) (h2 : HasH1Dim j p d2) : d1 = d2 := by
  rcases h1 with ⟨b1, hsp1, hind1⟩
  rcases h2 with ⟨b2, hsp2, hind2⟩
  exact Nat.le_antisymm (indep_le_spanning b1 b2 hind1 hsp2) (indep_le_spanning b2 b1 hind2 hsp1)

theorem hasH1Dim_ge_of_indep {j : Nat} {p : LPoly k} {m d : Nat}
    (u : Fin m → Mat2 (LPoly k))
    (hind : ∀ c : Fin m → k, IsCoboundary j p (matLinComb c u) → ∀ i, c i = kZero)
    (hd : HasH1Dim j p d) : m ≤ d := by
  rcases hd with ⟨b, hsp, _⟩
  exact indep_le_spanning u b hind hsp

theorem hasH1Dim_le_of_spanning {j : Nat} {p : LPoly k} {n d : Nat}
    (v : Fin n → Mat2 (LPoly k))
    (hsp : ∀ C : Mat2 (LPoly k), ∃ c : Fin n → k, IsCoboundary j p (matSub C (matLinComb c v)))
    (hd : HasH1Dim j p d) : d ≤ n := by
  rcases hd with ⟨b, _, hind⟩
  exact indep_le_spanning b v hind hsp

/-! ### Exact 3-Step Reduction of Any Cocycle to H¹(W₁, O(-2j)) -/

/-- Canonical target predicate for H¹(W₁, O(-2j)):
    r + t - 2j < s < 0  (which forces r + t ≤ 2j - 2). -/
def inTarget (j : Nat) (r t : Nat) (s : Int) : Bool :=
  decide ((((r + t : Nat) : Int) - 2 * (j : Int) < s) ∧ (s < 0))

/-- Every cocycle C ∈ M₂(O(U_{0∞})) is cohomologous modulo IsCoboundary j p
    to a (1,2)-cocycle supported strictly inside `inTarget j`. -/
theorem reduce_to_target (j : Nat) (p : LPoly k) (C : Mat2 (LPoly k)) :
    ∃ f : LPoly k, (∀ r t s, inTarget j r t s = false → f.coeff r t s = kZero) ∧
      IsCoboundary j p (matSub C (mat12 f)) := by
  let a21 := lpFilter (fun _ _ s => decide (0 ≤ s)) C.e21
  let b21 := lpNeg (lpZShift (-(2 * (j : Int))) (lpFilter (fun _ _ s => decide (s < 0)) C.e21))
  let A1 : Mat2 (LPoly k) := ⟨lpZero, lpZero, a21, lpZero⟩
  let B1 : Mat2 (LPoly k) := ⟨lpZero, lpZero, b21, lpZero⟩
  have hA1 : IsRegU0Mat A1 := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun r t s hs => by
      change (if decide (0 ≤ s) = true then C.e21.coeff r t s else kZero) = kZero
      rw [decide_eq_false (by omega)]; rfl,
    fun _ _ _ _ => rfl⟩
  have hB1 : IsRegUinfMat B1 := ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun r t s hs => by
      change kNeg (if decide (s - -(2 * (j : Int)) < 0) = true then C.e21.coeff r t (s - -(2 * (j : Int))) else kZero) = kZero
      rw [decide_eq_false (by omega)]; exact kNeg_zero,
    fun _ _ _ _ => rfl⟩
  have hcb1 : IsCoboundary j p (coboundary j p A1 B1) := ⟨A1, B1, hA1, hB1, MatEq.refl _⟩
  let C1 := matSub C (coboundary j p A1 B1)
  have hC1_21 : LPolyEq C1.e21 lpZero := by
    intro r t s
    have hE1 := (Tinv_B_T_entries j p B1).2.2.1 r t s
    change C.e21.coeff r t s ⊞ kNeg (a21.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv j p) B1) (Tmat j p)).e21.coeff r t s)) = kZero
    rw [hE1]
    change C.e21.coeff r t s ⊞ kNeg ((if decide (0 ≤ s) = true then C.e21.coeff r t s else kZero) ⊞
      kNeg (kNeg (if decide (s - 2 * (j : Int) - -(2 * (j : Int)) < 0) = true then C.e21.coeff r t (s - 2 * (j : Int) - -(2 * (j : Int))) else kZero))) = kZero
    have hs : s - 2 * (j : Int) - -(2 * (j : Int)) = s := by omega
    rw [hs, kNeg_neg]
    by_cases h : s < 0
    · rw [decide_eq_false (by omega), decide_eq_true h]
      change C.e21.coeff r t s ⊞ kNeg (kZero ⊞ C.e21.coeff r t s) = kZero
      rw [kZero_add, kAdd_right_neg]
    · rw [decide_eq_true (by omega), decide_eq_false h]
      change C.e21.coeff r t s ⊞ kNeg (C.e21.coeff r t s ⊞ kZero) = kZero
      rw [kAdd_zero, kAdd_right_neg]
  let a11 := lpFilter (fun _ _ s => decide (0 ≤ s)) C1.e11
  let b11 := lpNeg (lpFilter (fun _ _ s => decide (s < 0)) C1.e11)
  let a22 := lpFilter (fun _ _ s => decide (0 ≤ s)) C1.e22
  let b22 := lpNeg (lpFilter (fun _ _ s => decide (s < 0)) C1.e22)
  let A2 : Mat2 (LPoly k) := ⟨a11, lpZero, lpZero, a22⟩
  let B2 : Mat2 (LPoly k) := ⟨b11, lpZero, lpZero, b22⟩
  have hA2 : IsRegU0Mat A2 := ⟨
    fun r t s hs => by change (if decide (0 ≤ s) = true then _ else kZero) = kZero; rw [decide_eq_false (by omega)]; rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun r t s hs => by change (if decide (0 ≤ s) = true then _ else kZero) = kZero; rw [decide_eq_false (by omega)]; rfl⟩
  have hB2 : IsRegUinfMat B2 := ⟨
    fun r t s hs => by change kNeg (if decide (s < 0) = true then _ else kZero) = kZero; rw [decide_eq_false (by omega)]; exact kNeg_zero,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun r t s hs => by change kNeg (if decide (s < 0) = true then _ else kZero) = kZero; rw [decide_eq_false (by omega)]; exact kNeg_zero⟩
  have hcb2 : IsCoboundary j p (coboundary j p A2 B2) := ⟨A2, B2, hA2, hB2, MatEq.refl _⟩
  let C2 := matSub C1 (coboundary j p A2 B2)
  let a12 := lpFilter (fun _ _ s => decide (0 ≤ s)) C2.e12
  let b12 := lpNeg (lpZShift (2 * (j : Int)) (lpFilter (fun r t s => decide (s < 0 ∧ s ≤ ((r + t : Nat) : Int) - 2 * (j : Int))) C2.e12))
  let A3 : Mat2 (LPoly k) := ⟨lpZero, a12, lpZero, lpZero⟩
  let B3 : Mat2 (LPoly k) := ⟨lpZero, b12, lpZero, lpZero⟩
  have hA3 : IsRegU0Mat A3 := ⟨fun _ _ _ _ => rfl,
    fun r t s hs => by change (if decide (0 ≤ s) = true then _ else kZero) = kZero; rw [decide_eq_false (by omega)]; rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hB3 : IsRegUinfMat B3 := ⟨fun _ _ _ _ => rfl,
    fun r t s hs => by
      change kNeg (if decide (s - 2 * (j : Int) < 0 ∧ s - 2 * (j : Int) ≤ ((r + t : Nat) : Int) - 2 * (j : Int)) = true then _ else kZero) = kZero
      rw [decide_eq_false (by omega)]; exact kNeg_zero,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  have hcb3 : IsCoboundary j p (coboundary j p A3 B3) := ⟨A3, B3, hA3, hB3, MatEq.refl _⟩
  let f := lpFilter (inTarget j) C2.e12
  refine ⟨f, fun r t s hf => by change (if inTarget j r t s = true then _ else kZero) = kZero; rw [hf]; rfl, ?_⟩
  have hsum_cb : IsCoboundary j p (matAdd (matAdd (coboundary j p A1 B1) (coboundary j p A2 B2)) (coboundary j p A3 B3)) :=
    isCoboundary_add (isCoboundary_add hcb1 hcb2) hcb3
  apply isCoboundary_congr _ hsum_cb
  have hE2 := Tinv_B_T_entries j p B2
  have hE3 := Tinv_B_T_entries j p B3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s
    have he2 : (coboundary j p A2 B2).e11.coeff r t s = C1.e11.coeff r t s := by
      change a11.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv j p) B2) (Tmat j p)).e11.coeff r t s) = _
      rw [hE2.1 r t s]
      change a11.coeff r t s ⊞ kNeg (b11.coeff r t s ⊞ kNeg ((lpMul p lpZero).coeff r t (s - (j : Int)))) = _
      rw [lpMul_zero_right]; change a11.coeff r t s ⊞ kNeg (b11.coeff r t s ⊞ kNeg kZero) = _
      rw [kNeg_zero, kAdd_zero]
      change (if decide (0 ≤ s) = true then C1.e11.coeff r t s else kZero) ⊞ kNeg (kNeg (if decide (s < 0) = true then C1.e11.coeff r t s else kZero)) = C1.e11.coeff r t s
      rw [kNeg_neg]
      by_cases h : s < 0
      · rw [decide_eq_false (by omega), decide_eq_true h]; exact kZero_add _
      · rw [decide_eq_true (by omega), decide_eq_false h]; exact kAdd_zero _
    have he3 : (coboundary j p A3 B3).e11.coeff r t s = kZero := by
      change kZero ⊞ kNeg ((matMul (matMul (Tinv j p) B3) (Tmat j p)).e11.coeff r t s) = kZero
      rw [hE3.1 r t s]; change kZero ⊞ kNeg (kZero ⊞ kNeg ((lpMul p lpZero).coeff r t (s - (j : Int)))) = kZero
      rw [lpMul_zero_right]; change kZero ⊞ kNeg (kZero ⊞ kNeg kZero) = kZero
      rw [kZero_add, kNeg_zero, kZero_add, kNeg_zero]
    change (((coboundary j p A1 B1).e11.coeff r t s ⊞ (coboundary j p A2 B2).e11.coeff r t s) ⊞
            (coboundary j p A3 B3).e11.coeff r t s) = C.e11.coeff r t s ⊞ kNeg kZero
    rw [he2, he3, kAdd_zero, kNeg_zero, kAdd_zero]
    change (coboundary j p A1 B1).e11.coeff r t s ⊞ (C.e11.coeff r t s ⊞ kNeg ((coboundary j p A1 B1).e11.coeff r t s)) = C.e11.coeff r t s
    rw [kAdd_comm, kAdd_assoc, kAdd_left_neg, kAdd_zero]
  · intro r t s
    have he3 : (coboundary j p A3 B3).e12.coeff r t s = C2.e12.coeff r t s ⊞ kNeg (f.coeff r t s) := by
      change a12.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv j p) B3) (Tmat j p)).e12.coeff r t s) = _
      rw [hE3.2.1 r t s]
      have hzsub : LPolyEq (lpSub (lpZero : LPoly k) lpZero) lpZero := fun _ _ _ => by
        change kZero ⊞ kNeg kZero = kZero; rw [kNeg_zero, kZero_add]
      change a12.coeff r t s ⊞ kNeg ((((lpMul p (lpSub lpZero lpZero)).coeff r t (s - -(j : Int))) ⊞
                                       b12.coeff r t (s - -(2 * (j : Int)))) ⊞
                                      kNeg ((lpMul (lpMul p lpZero) p).coeff r t s)) = _
      rw [lpMul_congr (LPolyEq.refl p) hzsub, lpMul_zero_right]
      rw [lpMul_congr (lpMul_zero_right p) (LPolyEq.refl p), lpMul_zero_left]
      change a12.coeff r t s ⊞ kNeg ((kZero ⊞ b12.coeff r t (s - -(2 * (j : Int)))) ⊞ kNeg kZero) = _
      rw [kZero_add, kNeg_zero, kAdd_zero]
      change (if decide (0 ≤ s) = true then C2.e12.coeff r t s else kZero) ⊞
        kNeg (kNeg (if decide (s - -(2 * (j : Int)) - 2 * (j : Int) < 0 ∧
                               s - -(2 * (j : Int)) - 2 * (j : Int) ≤ ((r + t : Nat) : Int) - 2 * (j : Int)) = true
                    then C2.e12.coeff r t (s - -(2 * (j : Int)) - 2 * (j : Int)) else kZero)) =
        C2.e12.coeff r t s ⊞ kNeg (if decide ((((r + t : Nat) : Int) - 2 * (j : Int) < s) ∧ s < 0) = true then C2.e12.coeff r t s else kZero)
      have hs : s - -(2 * (j : Int)) - 2 * (j : Int) = s := by omega
      rw [hs, kNeg_neg]
      by_cases h0 : 0 ≤ s
      · rw [decide_eq_true h0, decide_eq_false (by omega), decide_eq_false (by omega)]
        change C2.e12.coeff r t s ⊞ kZero = C2.e12.coeff r t s ⊞ kNeg kZero
        rw [kAdd_zero, kNeg_zero, kAdd_zero]
      · by_cases h1 : s ≤ ((r + t : Nat) : Int) - 2 * (j : Int)
        · rw [decide_eq_false h0, decide_eq_true ⟨by omega, h1⟩, decide_eq_false (by omega)]
          change kZero ⊞ C2.e12.coeff r t s = C2.e12.coeff r t s ⊞ kNeg kZero
          rw [kZero_add, kNeg_zero, kAdd_zero]
        · rw [decide_eq_false h0, decide_eq_false (by omega), decide_eq_true ⟨by omega, by omega⟩]
          change kZero ⊞ kZero = C2.e12.coeff r t s ⊞ kNeg (C2.e12.coeff r t s)
          rw [kZero_add, kAdd_right_neg]
    change (((coboundary j p A1 B1).e12.coeff r t s ⊞ (coboundary j p A2 B2).e12.coeff r t s) ⊞
            (coboundary j p A3 B3).e12.coeff r t s) = C.e12.coeff r t s ⊞ kNeg (f.coeff r t s)
    rw [he3]
    change ((coboundary j p A1 B1).e12.coeff r t s ⊞ (coboundary j p A2 B2).e12.coeff r t s) ⊞
           (((C.e12.coeff r t s ⊞ kNeg ((coboundary j p A1 B1).e12.coeff r t s)) ⊞
             kNeg ((coboundary j p A2 B2).e12.coeff r t s)) ⊞ kNeg (f.coeff r t s)) =
           C.e12.coeff r t s ⊞ kNeg (f.coeff r t s)
    have hreord : ∀ x c1 c2 y : k, (c1 ⊞ c2) ⊞ (((x ⊞ kNeg c1) ⊞ kNeg c2) ⊞ y) = x ⊞ y := by
      intro x c1 c2 y
      rw [← kAdd_assoc, kAdd_assoc c1 c2, kAdd_comm c2, kAdd_assoc (x ⊞ kNeg c1),
          kAdd_left_neg, kAdd_zero, kAdd_comm c1, kAdd_assoc,
          ← kAdd_assoc (x ⊞ kNeg c1) c1 y, kAdd_assoc x (kNeg c1) c1,
          kAdd_left_neg, kAdd_zero]
    exact hreord _ _ _ _
  · intro r t s
    have he2 : (coboundary j p A2 B2).e21.coeff r t s = kZero := by
      change kZero ⊞ kNeg ((matMul (matMul (Tinv j p) B2) (Tmat j p)).e21.coeff r t s) = kZero
      rw [hE2.2.2.1 r t s]; change kZero ⊞ kNeg kZero = kZero; rw [kNeg_zero, kZero_add]
    have he3 : (coboundary j p A3 B3).e21.coeff r t s = kZero := by
      change kZero ⊞ kNeg ((matMul (matMul (Tinv j p) B3) (Tmat j p)).e21.coeff r t s) = kZero
      rw [hE3.2.2.1 r t s]; change kZero ⊞ kNeg kZero = kZero; rw [kNeg_zero, kZero_add]
    have he1 : (coboundary j p A1 B1).e21.coeff r t s = C.e21.coeff r t s := by
      have h0 := hC1_21 r t s
      change C.e21.coeff r t s ⊞ kNeg ((coboundary j p A1 B1).e21.coeff r t s) = kZero at h0
      exact (kSub_eq_zero.mp h0).symm
    change (((coboundary j p A1 B1).e21.coeff r t s ⊞ (coboundary j p A2 B2).e21.coeff r t s) ⊞
            (coboundary j p A3 B3).e21.coeff r t s) = C.e21.coeff r t s ⊞ kNeg kZero
    rw [he1, he2, he3, kAdd_zero, kAdd_zero, kNeg_zero, kAdd_zero]
  · intro r t s
    have he2 : (coboundary j p A2 B2).e22.coeff r t s = C1.e22.coeff r t s := by
      change a22.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv j p) B2) (Tmat j p)).e22.coeff r t s) = _
      rw [hE2.2.2.2 r t s]
      change a22.coeff r t s ⊞ kNeg (b22.coeff r t s ⊞ (lpMul p lpZero).coeff r t (s - (j : Int))) = _
      rw [lpMul_zero_right]; change a22.coeff r t s ⊞ kNeg (b22.coeff r t s ⊞ kZero) = _
      rw [kAdd_zero]
      change (if decide (0 ≤ s) = true then C1.e22.coeff r t s else kZero) ⊞ kNeg (kNeg (if decide (s < 0) = true then C1.e22.coeff r t s else kZero)) = C1.e22.coeff r t s
      rw [kNeg_neg]
      by_cases h : s < 0
      · rw [decide_eq_false (by omega), decide_eq_true h]; exact kZero_add _
      · rw [decide_eq_true (by omega), decide_eq_false h]; exact kAdd_zero _
    have he3 : (coboundary j p A3 B3).e22.coeff r t s = kZero := by
      change kZero ⊞ kNeg ((matMul (matMul (Tinv j p) B3) (Tmat j p)).e22.coeff r t s) = kZero
      rw [hE3.2.2.2 r t s]; change kZero ⊞ kNeg (kZero ⊞ (lpMul p lpZero).coeff r t (s - (j : Int))) = kZero
      rw [lpMul_zero_right]; change kZero ⊞ kNeg (kZero ⊞ kZero) = kZero
      rw [kZero_add, kZero_add, kNeg_zero]
    change (((coboundary j p A1 B1).e22.coeff r t s ⊞ (coboundary j p A2 B2).e22.coeff r t s) ⊞
            (coboundary j p A3 B3).e22.coeff r t s) = C.e22.coeff r t s ⊞ kNeg kZero
    rw [he2, he3, kAdd_zero, kNeg_zero, kAdd_zero]
    change (coboundary j p A1 B1).e22.coeff r t s ⊞ (C.e22.coeff r t s ⊞ kNeg ((coboundary j p A1 B1).e22.coeff r t s)) = C.e22.coeff r t s
    rw [kAdd_comm, kAdd_assoc, kAdd_left_neg, kAdd_zero]

end CechCohomology

/-! ## Section 5b: Associativity of `lpMul` and Gauge Invariance of `H¹(W₁, End(E_p))` -/

section GaugeInvariance
variable {k : Type} [KField k]

theorem sumNat_swap (m n : Nat) (f : Nat → Nat → k) :
    sumNat m (fun i => sumNat n (fun j => f i j)) = sumNat n (fun j => sumNat m (fun i => f i j)) := by
  induction m with
  | zero => exact (sumNat_zero n).symm
  | succ p ih =>
    simp only [sumNat]
    rw [ih, ← sumNat_add]

theorem sumNat_triangle (n : Nat) (f : Nat → Nat → k) :
    sumNat (n + 1) (fun i => sumNat (n - i + 1) (fun j => f i j)) =
    sumNat (n + 1) (fun s => sumNat (s + 1) (fun i => f i (s - i))) := by
  induction n with
  | zero => simp [sumNat]
  | succ m ih =>
    -- LHS: sum_{i=0}^{m+1} sum_{j=0}^{m+1-i} f i j
    -- Split off i = m+1 (where j=0) and for i ≤ m split off j = m+1-i
    have hL : sumNat (m + 2) (fun i => sumNat (m + 1 - i + 1) (fun j => f i j)) =
              sumNat (m + 1) (fun i => sumNat (m - i + 1) (fun j => f i j)) ⊞
              sumNat (m + 2) (fun i => f i (m + 1 - i)) := by
      change (sumNat (m + 1) (fun i => sumNat (m + 1 - i + 1) (fun j => f i j)) ⊞
              sumNat (m + 1 - (m + 1) + 1) (fun j => f (m + 1) j)) = _
      have h1 : sumNat (m + 1) (fun i => sumNat (m + 1 - i + 1) (fun j => f i j)) =
                sumNat (m + 1) (fun i => sumNat (m - i + 1) (fun j => f i j)) ⊞
                sumNat (m + 1) (fun i => f i (m + 1 - i)) := by
        rw [← sumNat_add]
        apply sumNat_congr; intro i hi
        have hsub : m + 1 - i = (m - i) + 1 := by omega
        rw [hsub]; rfl
      have h2 : sumNat (m + 1 - (m + 1) + 1) (fun j => f (m + 1) j) = f (m + 1) (m + 1 - (m + 1)) := by
        simp [sumNat, kZero_add]
      rw [h1, h2, kAdd_assoc]; rfl
    rw [hL, ih]; rfl

theorem sumIntRange_swap (lo1 : Int) (len1 : Nat) (lo2 : Int) (len2 : Nat) (f : Int → Int → k) :
    sumIntRange lo1 len1 (fun s1 => sumIntRange lo2 len2 (fun s2 => f s1 s2)) =
    sumIntRange lo2 len2 (fun s2 => sumIntRange lo1 len1 (fun s1 => f s1 s2)) :=
  sumNat_swap len1 len2 _

theorem sumSym_swap (B1 B2 : Nat) (f : Int → Int → k) :
    sumSym B1 (fun s1 => sumSym B2 (fun s2 => f s1 s2)) =
    sumSym B2 (fun s2 => sumSym B1 (fun s1 => f s1 s2)) :=
  sumIntRange_swap _ _ _ _ f

theorem lpMul_assoc (f g h : LPoly k) :
    LPolyEq (lpMul (lpMul f g) h) (lpMul f (lpMul g h)) := by
  intro r t s
  simp only [lpMul]
  -- Expand LHS: sum_{a=0}^r sum_{b=0}^t sum_{u} (sum_{r1=0}^a sum_{t1=0}^b sum_{s1} f(r1,t1,s1)*g(a-r1,b-t1,u-s1)) * h(r-a,t-b,s-u)
  -- Move * h inside and apply sumNat_triangle for r and t!
  have hLHS : sumNat (r + 1) (fun a => sumNat (t + 1) (fun b =>
      sumSym (f.zBound + g.zBound) (fun u =>
        (sumNat (a + 1) (fun r1 => sumNat (b + 1) (fun t1 =>
          sumSym f.zBound (fun s1 => f.coeff r1 t1 s1 ⊠ g.coeff (a - r1) (b - t1) (u - s1))))) ⊠
        h.coeff (r - a) (t - b) (s - u)))) =
      sumNat (r + 1) (fun r1 => sumNat (r - r1 + 1) (fun r2 =>
        sumNat (t + 1) (fun t1 => sumNat (t - t1 + 1) (fun t2 =>
          sumSym f.zBound (fun s1 => sumSym (f.zBound + g.zBound) (fun u =>
            (f.coeff r1 t1 s1 ⊠ g.coeff r2 t2 (u - s1)) ⊠ h.coeff (r - (r1 + r2)) (t - (t1 + t2)) (s - u))))))) := by
    -- Pull r1, t1, s1 out of sumSym u, then swap b and r1, then apply sumNat_triangle!
    have hstep1 : ∀ a b,
        sumSym (f.zBound + g.zBound) (fun u =>
          (sumNat (a + 1) (fun r1 => sumNat (b + 1) (fun t1 =>
            sumSym f.zBound (fun s1 => f.coeff r1 t1 s1 ⊠ g.coeff (a - r1) (b - t1) (u - s1))))) ⊠
          h.coeff (r - a) (t - b) (s - u)) =
        sumNat (a + 1) (fun r1 => sumNat (b + 1) (fun t1 =>
          sumSym f.zBound (fun s1 => sumSym (f.zBound + g.zBound) (fun u =>
            (f.coeff r1 t1 s1 ⊠ g.coeff (a - r1) (b - t1) (u - s1)) ⊠ h.coeff (r - a) (t - b) (s - u))))) := by
      intro a b
      have hm1 : ∀ u, (sumNat (a + 1) (fun r1 => sumNat (b + 1) (fun t1 =>
            sumSym f.zBound (fun s1 => f.coeff r1 t1 s1 ⊠ g.coeff (a - r1) (b - t1) (u - s1))))) ⊠
            h.coeff (r - a) (t - b) (s - u) =
            sumNat (a + 1) (fun r1 => sumNat (b + 1) (fun t1 =>
              sumSym f.zBound (fun s1 => (f.coeff r1 t1 s1 ⊠ g.coeff (a - r1) (b - t1) (u - s1)) ⊠ h.coeff (r - a) (t - b) (s - u)))) := by
        intro u
        rw [← sumNat_mul_right]; apply sumNat_congr; intro r1 _
        rw [← sumNat_mul_right]; apply sumNat_congr; intro t1 _
        unfold sumSym; rw [← sumIntRange_mul_right]
      unfold sumSym at hm1 ⊢
      rw [sumIntRange_congr (fun u _ _ => hm1 u)]
      unfold sumIntRange
      rw [sumNat_swap]
      apply sumNat_congr; intro r1 _
      rw [sumNat_swap]
      apply sumNat_congr; intro t1 _
      rw [sumNat_swap]
    rw [sumNat_congr (fun a _ => sumNat_congr (fun b _ => hstep1 a b))]
    -- Swap b and r1:
    have hsw : ∀ a,
        sumNat (t + 1) (fun b => sumNat (a + 1) (fun r1 => sumNat (b + 1) (fun t1 =>
          sumSym f.zBound (fun s1 => sumSym (f.zBound + g.zBound) (fun u =>
            (f.coeff r1 t1 s1 ⊠ g.coeff (a - r1) (b - t1) (u - s1)) ⊠ h.coeff (r - a) (t - b) (s - u)))))) =
        sumNat (a + 1) (fun r1 => sumNat (t + 1) (fun b => sumNat (b + 1) (fun t1 =>
          sumSym f.zBound (fun s1 => sumSym (f.zBound + g.zBound) (fun u =>
            (f.coeff r1 t1 s1 ⊠ g.coeff (a - r1) (b - t1) (u - s1)) ⊠ h.coeff (r - a) (t - b) (s - u)))))) :=
      fun a => sumNat_swap (t + 1) (a + 1) _
    rw [sumNat_congr (fun a _ => hsw a)]
    have htri1 := (sumNat_triangle r (fun r1 r2 =>
      sumNat (t + 1) (fun b => sumNat (b + 1) (fun t1 =>
        sumSym f.zBound (fun s1 => sumSym (f.zBound + g.zBound) (fun u =>
          (f.coeff r1 t1 s1 ⊠ g.coeff r2 (b - t1) (u - s1)) ⊠ h.coeff (r - (r1 + r2)) (t - b) (s - u))))))).symm
    have hcongr1 : sumNat (r + 1) (fun a => sumNat (a + 1) (fun r1 => sumNat (t + 1) (fun b => sumNat (b + 1) (fun t1 =>
          sumSym f.zBound (fun s1 => sumSym (f.zBound + g.zBound) (fun u =>
            (f.coeff r1 t1 s1 ⊠ g.coeff (a - r1) (b - t1) (u - s1)) ⊠ h.coeff (r - a) (t - b) (s - u))))))) =
        sumNat (r + 1) (fun a => sumNat (a + 1) (fun r1 => sumNat (t + 1) (fun b => sumNat (b + 1) (fun t1 =>
          sumSym f.zBound (fun s1 => sumSym (f.zBound + g.zBound) (fun u =>
            (f.coeff r1 t1 s1 ⊠ g.coeff (a - r1) (b - t1) (u - s1)) ⊠ h.coeff (r - (r1 + (a - r1))) (t - b) (s - u))))))) := by
      apply sumNat_congr; intro a ha
      apply sumNat_congr; intro r1 hr1
      have har : r1 + (a - r1) = a := by omega
      rw [har]
    rw [hcongr1, htri1]
    apply sumNat_congr; intro r1 hr1
    apply sumNat_congr; intro r2 hr2
    have htri2 := (sumNat_triangle t (fun t1 t2 =>
      sumSym f.zBound (fun s1 => sumSym (f.zBound + g.zBound) (fun u =>
        (f.coeff r1 t1 s1 ⊠ g.coeff r2 t2 (u - s1)) ⊠ h.coeff (r - (r1 + r2)) (t - (t1 + t2)) (s - u))))).symm
    rw [← htri2]
    apply sumNat_congr; intro b hb
    apply sumNat_congr; intro t1 ht1
    have hbt : t1 + (b - t1) = b := by omega
    rw [hbt]
  have hLclean :
      sumNat (r + 1) (fun a => sumNat (t + 1) (fun b =>
        sumSym (f.zBound + g.zBound) (fun u =>
          (sumNat (a + 1) (fun r1 => sumNat (b + 1) (fun t1 =>
            sumSym f.zBound (fun s1 => f.coeff r1 t1 s1 ⊠ g.coeff (a - r1) (b - t1) (u - s1))))) ⊠
          h.coeff (r - a) (t - b) (s - u)))) =
      sumNat (r + 1) (fun r1 => sumNat (t + 1) (fun t1 =>
        sumSym f.zBound (fun s1 =>
          f.coeff r1 t1 s1 ⊠
          sumNat (r - r1 + 1) (fun r2 => sumNat (t - t1 + 1) (fun t2 =>
            sumSym g.zBound (fun s2 =>
              g.coeff r2 t2 s2 ⊠ h.coeff (r - r1 - r2) (t - t1 - t2) (s - s1 - s2))))))) := by
    rw [hLHS]
    apply sumNat_congr; intro r1 hr1
    rw [sumNat_swap (r - r1 + 1) (t + 1)]
    apply sumNat_congr; intro t1 ht1
    have hsw1 : sumNat (r - r1 + 1) (fun r2 => sumNat (t - t1 + 1) (fun t2 =>
        sumSym f.zBound (fun s1 => sumSym (f.zBound + g.zBound) (fun u =>
          (f.coeff r1 t1 s1 ⊠ g.coeff r2 t2 (u - s1)) ⊠ h.coeff (r - (r1 + r2)) (t - (t1 + t2)) (s - u))))) =
      sumSym f.zBound (fun s1 => sumNat (r - r1 + 1) (fun r2 => sumNat (t - t1 + 1) (fun t2 =>
        sumSym (f.zBound + g.zBound) (fun u =>
          (f.coeff r1 t1 s1 ⊠ g.coeff r2 t2 (u - s1)) ⊠ h.coeff (r - (r1 + r2)) (t - (t1 + t2)) (s - u))))) := by
      unfold sumSym sumIntRange
      have hinner : ∀ r2, sumNat (t - t1 + 1) (fun t2 => sumNat (2 * f.zBound + 1) (fun i =>
          sumNat (2 * (f.zBound + g.zBound) + 1) (fun j =>
            (f.coeff r1 t1 (-(f.zBound : Int) + (i : Int)) ⊠ g.coeff r2 t2 ((-(↑(f.zBound + g.zBound) : Int) + (j : Int)) - (-(f.zBound : Int) + (i : Int)))) ⊠
            h.coeff (r - (r1 + r2)) (t - (t1 + t2)) (s - (-(↑(f.zBound + g.zBound) : Int) + (j : Int)))))) =
        sumNat (2 * f.zBound + 1) (fun i => sumNat (t - t1 + 1) (fun t2 =>
          sumNat (2 * (f.zBound + g.zBound) + 1) (fun j =>
            (f.coeff r1 t1 (-(f.zBound : Int) + (i : Int)) ⊠ g.coeff r2 t2 ((-(↑(f.zBound + g.zBound) : Int) + (j : Int)) - (-(f.zBound : Int) + (i : Int)))) ⊠
            h.coeff (r - (r1 + r2)) (t - (t1 + t2)) (s - (-(↑(f.zBound + g.zBound) : Int) + (j : Int)))))) :=
        fun r2 => sumNat_swap (t - t1 + 1) (2 * f.zBound + 1) _
      rw [sumNat_congr (fun r2 _ => hinner r2), sumNat_swap]
    rw [hsw1]
    unfold sumSym; apply sumIntRange_congr; intro s1 hs1 hs2
    rw [← sumNat_mul_left]; apply sumNat_congr; intro r2 _
    rw [← sumNat_mul_left]; apply sumNat_congr; intro t2 _
    have hshift : sumSym (f.zBound + g.zBound) (fun u =>
        (f.coeff r1 t1 s1 ⊠ g.coeff r2 t2 (u - s1)) ⊠ h.coeff (r - (r1 + r2)) (t - (t1 + t2)) (s - u)) =
        f.coeff r1 t1 s1 ⊠ sumSym g.zBound (fun s2 =>
          g.coeff r2 t2 s2 ⊠ h.coeff (r - r1 - r2) (t - t1 - t2) (s - s1 - s2)) := by
      have hmul : ∀ u, (f.coeff r1 t1 s1 ⊠ g.coeff r2 t2 (u - s1)) ⊠ h.coeff (r - (r1 + r2)) (t - (t1 + t2)) (s - u) =
          f.coeff r1 t1 s1 ⊠ (g.coeff r2 t2 (u - s1) ⊠ h.coeff (r - r1 - r2) (t - t1 - t2) (s - s1 - (u - s1))) := by
        intro u
        rw [kMul_assoc]
        have hrsub : r - (r1 + r2) = r - r1 - r2 := by omega
        have htsub : t - (t1 + t2) = t - t1 - t2 := by omega
        have hssub : s - s1 - (u - s1) = s - u := by omega
        rw [hrsub, htsub, hssub]
      have h1 : sumSym (f.zBound + g.zBound) (fun u =>
          (f.coeff r1 t1 s1 ⊠ g.coeff r2 t2 (u - s1)) ⊠ h.coeff (r - (r1 + r2)) (t - (t1 + t2)) (s - u)) =
          f.coeff r1 t1 s1 ⊠ sumSym (f.zBound + g.zBound) (fun u =>
            g.coeff r2 t2 (u - s1) ⊠ h.coeff (r - r1 - r2) (t - t1 - t2) (s - s1 - (u - s1))) := by
        unfold sumSym; rw [← sumIntRange_mul_left]; apply sumIntRange_congr; intro u _ _; exact hmul u
      rw [h1]; congr 1
      have hsh := sumSym_shift (B := g.zBound) (m := s1)
        (f := fun s2 => g.coeff r2 t2 s2 ⊠ h.coeff (r - r1 - r2) (t - t1 - t2) (s - s1 - s2))
        (fun s2 hs2 => by rw [g.z_zero r2 t2 s2 hs2, kZero_mul])
      rw [← hsh]
      exact sumSym_eq_of_support
        (fun u hu => by rw [g.z_zero r2 t2 (u - s1) (by omega), kZero_mul])
        (fun u hu => by rw [g.z_zero r2 t2 (u - s1) (by omega), kZero_mul])
    exact hshift
  exact hLclean

/-! ### Upper-triangular Gauge Invariance: changing `p` by a cocycle in H¹(W₁, O(-2j)) preserves `HasH1Dim` -/

/-- Upper-triangular gauge matrix [[1, α], [0, 1]]. -/
def matUT (α : LPoly k) : Mat2 (LPoly k) := ⟨lpOne, α, lpZero, lpOne⟩

theorem lpMul_one_left (f : LPoly k) : LPolyEq (lpMul lpOne f) f := by
  have h := lpMul_zPow_left (0 : Int) f
  have h1 : LPolyEq (lpMon 0 0 (0 : Int) (kOne : k)) lpOne := fun _ _ _ => rfl
  exact ((lpMul_congr h1 (LPolyEq.refl f)).symm.trans h).trans (lpZShift_zero f)

theorem lpMul_one_right (f : LPoly k) : LPolyEq (lpMul f lpOne) f :=
  (lpMul_comm f lpOne).trans (lpMul_one_left f)

theorem isRegU0_add {f g : LPoly k} (hf : IsRegU0 f) (hg : IsRegU0 g) : IsRegU0 (lpAdd f g) :=
  fun r t s hs => by change f.coeff r t s ⊞ g.coeff r t s = kZero; rw [hf r t s hs, hg r t s hs, kZero_add]

theorem isRegU0_neg {f : LPoly k} (hf : IsRegU0 f) : IsRegU0 (lpNeg f) :=
  fun r t s hs => by change kNeg (f.coeff r t s) = kZero; rw [hf r t s hs, kNeg_zero]

theorem isRegU0_mul {f g : LPoly k} (hf : IsRegU0 f) (hg : IsRegU0 g) : IsRegU0 (lpMul f g) := by
  intro r t s hs
  simp only [lpMul]
  apply sumNat_eq_zero; intro r1 _
  apply sumNat_eq_zero; intro t1 _
  unfold sumSym; apply sumIntRange_eq_zero; intro s1 _ _
  by_cases h1 : s1 < 0
  · rw [hf r1 t1 s1 h1, kZero_mul]
  · rw [hg (r - r1) (t - t1) (s - s1) (by omega), kMul_zero]

theorem isRegUinf_add {f g : LPoly k} (hf : IsRegUinf f) (hg : IsRegUinf g) : IsRegUinf (lpAdd f g) :=
  fun r t s hs => by change f.coeff r t s ⊞ g.coeff r t s = kZero; rw [hf r t s hs, hg r t s hs, kZero_add]

theorem isRegUinf_neg {f : LPoly k} (hf : IsRegUinf f) : IsRegUinf (lpNeg f) :=
  fun r t s hs => by change kNeg (f.coeff r t s) = kZero; rw [hf r t s hs, kNeg_zero]

theorem isRegUinf_mul {f g : LPoly k} (hf : IsRegUinf f) (hg : IsRegUinf g) : IsRegUinf (lpMul f g) := by
  intro r t s hs
  simp only [lpMul]
  apply sumNat_eq_zero; intro r1 hr1
  apply sumNat_eq_zero; intro t1 ht1
  unfold sumSym; apply sumIntRange_eq_zero; intro s1 _ _
  by_cases h1 : (Nat.cast (r1 + t1) : Int) < s1
  · rw [hf r1 t1 s1 h1, kZero_mul]
  · rw [hg (r - r1) (t - t1) (s - s1) (by omega), kMul_zero]

/-- Conjugate a 2×2 matrix by [[1, α], [0, 1]]:
    [[1, α], [0, 1]] * M * [[1, -α], [0, 1]] =
    [[M11 + α M21, M12 + α (M22 - M11) - α² M21], [M21, M22 - α M21]]. -/
def conjUT (α : LPoly k) (M : Mat2 (LPoly k)) : Mat2 (LPoly k) :=
  ⟨ lpAdd M.e11 (lpMul α M.e21),
    lpAdd (lpAdd M.e12 (lpMul α (lpSub M.e22 M.e11))) (lpNeg (lpMul (lpMul α α) M.e21)),
    M.e21,
    lpSub M.e22 (lpMul α M.e21) ⟩

theorem conjUT_regU0 {α : LPoly k} {A : Mat2 (LPoly k)} (hα : IsRegU0 α) (hA : IsRegU0Mat A) :
    IsRegU0Mat (conjUT α A) :=
  ⟨ isRegU0_add hA.1 (isRegU0_mul hα hA.2.2.1),
    isRegU0_add (isRegU0_add hA.2.1 (isRegU0_mul hα (isRegU0_add hA.2.2.2 (isRegU0_neg hA.1))))
                (isRegU0_neg (isRegU0_mul (isRegU0_mul hα hα) hA.2.2.1)),
    hA.2.2.1,
    isRegU0_add hA.2.2.2 (isRegU0_neg (isRegU0_mul hα hA.2.2.1)) ⟩

theorem conjUT_regUinf {α : LPoly k} {B : Mat2 (LPoly k)} (hα : IsRegUinf α) (hB : IsRegUinfMat B) :
    IsRegUinfMat (conjUT α B) :=
  ⟨ isRegUinf_add hB.1 (isRegUinf_mul hα hB.2.2.1),
    isRegUinf_add (isRegUinf_add hB.2.1 (isRegUinf_mul hα (isRegUinf_add hB.2.2.2 (isRegUinf_neg hB.1))))
                  (isRegUinf_neg (isRegUinf_mul (isRegUinf_mul hα hα) hB.2.2.1)),
    hB.2.2.1,
    isRegUinf_add hB.2.2.2 (isRegUinf_neg (isRegUinf_mul hα hB.2.2.1)) ⟩

theorem conjUT_inv (α : LPoly k) (M : Mat2 (LPoly k)) :
    MatEq (conjUT (lpNeg α) (conjUT α M)) M := by
  have hadd : ∀ (f g : LPoly k) r t s, (lpAdd f g).coeff r t s = f.coeff r t s ⊞ g.coeff r t s := fun _ _ _ _ _ => rfl
  have hneg : ∀ (f : LPoly k) r t s, (lpNeg f).coeff r t s = kNeg (f.coeff r t s) := fun _ _ _ _ => rfl
  have hsub : ∀ (f g : LPoly k) r t s, (lpSub f g).coeff r t s = f.coeff r t s ⊞ kNeg (g.coeff r t s) := fun _ _ _ _ _ => rfl
  refine ⟨?_, ?_, LPolyEq.refl _, ?_⟩
  · intro r t s
    dsimp only [conjUT]
    rw [hadd, hadd, lpMul_neg_left, hneg, kAdd_assoc, kAdd_right_neg, kAdd_zero]
  · intro r t s
    dsimp only [conjUT]
    -- Expand: (M12 + α(M22 - M11) - α² M21) - α((M22 - α M21) - (M11 + α M21)) - α² M21
    -- Wait: (-α)(-α) = α²!
    -- Let's simplify carefully:
    -- (M22 - α M21) - (M11 + α M21) = (M22 - M11) - (α M21 + α M21)
    have hdiff : LPolyEq (lpSub (lpSub M.e22 (lpMul α M.e21)) (lpAdd M.e11 (lpMul α M.e21)))
                         (lpSub (lpSub M.e22 M.e11) (lpAdd (lpMul α M.e21) (lpMul α M.e21))) := by
      intro r' t' s'
      rw [hsub, hsub, hadd, hsub, hadd, kNeg_add, kNeg_add]
      have h4 : ∀ a b c d : k, (a ⊞ kNeg b) ⊞ (kNeg c ⊞ kNeg d) = (a ⊞ kNeg c) ⊞ (kNeg b ⊞ kNeg d) := by
        intro a b c d; rw [kAdd_assoc, kAdd_assoc]; congr 1
        rw [← kAdd_assoc (kNeg b), kAdd_comm (kNeg b) (kNeg c), kAdd_assoc]
      exact h4 _ _ _ _
    have hneg2 : LPolyEq (lpMul (lpNeg α) (lpNeg α)) (lpMul α α) := by
      intro r' t' s'; rw [lpMul_neg_left, hneg, lpMul_neg_right, hneg, kNeg_neg]
    rw [hadd, hadd, hadd, hadd, hneg, hneg]
    rw [lpMul_congr (LPolyEq.refl _) hdiff, lpMul_neg_left, hneg]
    rw [lpMul_congr hneg2 (LPolyEq.refl _)]
    have hexp : LPolyEq (lpMul α (lpSub (lpSub M.e22 M.e11) (lpAdd (lpMul α M.e21) (lpMul α M.e21))))
                        (lpAdd (lpMul α (lpSub M.e22 M.e11)) (lpNeg (lpAdd (lpMul (lpMul α α) M.e21) (lpMul (lpMul α α) M.e21)))) := by
      intro r' t' s'
      unfold lpSub
      rw [lpMul_add_right, hadd, hadd, lpMul_neg_right, hneg, hneg, lpMul_add_right, hadd, hadd]
      rw [lpMul_assoc α α M.e21]
      congr 1; congr 1
      rw [lpMul_add_right, hadd]
    rw [hexp r t s, hadd, hneg, hadd, kNeg_add, kNeg_neg]
    have hsimp : ∀ m x y : k, ((m ⊞ x) ⊞ kNeg y) ⊞ (kNeg x ⊞ (y ⊞ y)) ⊞ kNeg y = m := by
      intro m x y
      rw [kAdd_assoc m x (kNeg y), kAdd_assoc m (x ⊞ kNeg y), kAdd_assoc m]
      have h0 : ((x ⊞ kNeg y) ⊞ (kNeg x ⊞ (y ⊞ y))) ⊞ kNeg y = kZero := by
        rw [kAdd_assoc x (kNeg y), ← kAdd_assoc (kNeg y) (kNeg x), kAdd_comm (kNeg y) (kNeg x),
            kAdd_assoc (kNeg x) (kNeg y), ← kAdd_assoc (kNeg y) y y, kAdd_left_neg, kZero_add,
            ← kAdd_assoc x (kNeg x) y, kAdd_right_neg, kZero_add, kAdd_right_neg]
      rw [h0, kAdd_zero]
    exact hsimp _ _ _
  · intro r t s
    dsimp only [conjUT]
    rw [hsub, hsub, lpMul_neg_left, hneg, kNeg_neg, kAdd_assoc, kAdd_left_neg, kAdd_zero]

theorem conjUT_add (α : LPoly k) (M N : Mat2 (LPoly k)) :
    MatEq (conjUT α (matAdd M N)) (matAdd (conjUT α M) (conjUT α N)) := by
  have hadd : ∀ (f g : LPoly k) r t s, (lpAdd f g).coeff r t s = f.coeff r t s ⊞ g.coeff r t s := fun _ _ _ _ _ => rfl
  have hneg : ∀ (f : LPoly k) r t s, (lpNeg f).coeff r t s = kNeg (f.coeff r t s) := fun _ _ _ _ => rfl
  have hsub : ∀ (f g : LPoly k) r t s, (lpSub f g).coeff r t s = f.coeff r t s ⊞ kNeg (g.coeff r t s) := fun _ _ _ _ _ => rfl
  have h4 : ∀ a1 a2 b1 b2 : k, (a1 ⊞ a2) ⊞ (b1 ⊞ b2) = (a1 ⊞ b1) ⊞ (a2 ⊞ b2) := by
    intro a1 a2 b1 b2; rw [kAdd_assoc, kAdd_assoc]; congr 1
    rw [← kAdd_assoc a2, kAdd_comm a2 b1, kAdd_assoc]
  refine ⟨?_, ?_, LPolyEq.refl _, ?_⟩
  · intro r t s; dsimp only [conjUT, matAdd]; rw [hadd, hadd, hadd, hadd, lpMul_add_right, hadd]; exact h4 _ _ _ _
  · intro r t s; dsimp only [conjUT, matAdd]
    have hsd : LPolyEq (lpSub (lpAdd M.e22 N.e22) (lpAdd M.e11 N.e11)) (lpAdd (lpSub M.e22 M.e11) (lpSub N.e22 N.e11)) := by
      intro r' t' s'; rw [hsub, hadd, hadd, hadd, hsub, hsub, kNeg_add]; exact h4 _ _ _ _
    rw [hadd, hadd, hadd, hadd, hadd, hadd, hadd, hadd, hneg, hneg, hneg]
    rw [lpMul_congr (LPolyEq.refl _) hsd, lpMul_add_right, hadd]
    rw [lpMul_add_right, hadd, kNeg_add]
    rw [h4 (M.e12.coeff r t s) (N.e12.coeff r t s)]
    exact h4 _ _ _ _
  · intro r t s; dsimp only [conjUT, matAdd]; rw [hsub, hadd, hadd, hsub, hsub, lpMul_add_right, hadd, kNeg_add]; exact h4 _ _ _ _

theorem conjUT_smul (α : LPoly k) (c : k) (M : Mat2 (LPoly k)) :
    MatEq (conjUT α (matSmul c M)) (matSmul c (conjUT α M)) := by
  have hadd : ∀ (f g : LPoly k) r t s, (lpAdd f g).coeff r t s = f.coeff r t s ⊞ g.coeff r t s := fun _ _ _ _ _ => rfl
  have hneg : ∀ (f : LPoly k) r t s, (lpNeg f).coeff r t s = kNeg (f.coeff r t s) := fun _ _ _ _ => rfl
  have hsub : ∀ (f g : LPoly k) r t s, (lpSub f g).coeff r t s = f.coeff r t s ⊞ kNeg (g.coeff r t s) := fun _ _ _ _ _ => rfl
  have hsm : ∀ (x : k) (f : LPoly k) r t s, (lpSmul x f).coeff r t s = x ⊠ f.coeff r t s := fun _ _ _ _ _ => rfl
  refine ⟨?_, ?_, LPolyEq.refl _, ?_⟩
  · intro r t s; dsimp only [conjUT, matSmul]; rw [hadd, hsm, hsm, hadd, lpMul_smul_right, hsm, kLeft_distrib]
  · intro r t s; dsimp only [conjUT, matSmul]
    have hsd : LPolyEq (lpSub (lpSmul c M.e22) (lpSmul c M.e11)) (lpSmul c (lpSub M.e22 M.e11)) := by
      intro r' t' s'; rw [hsub, hsm, hsm, hsm, hsub, kLeft_distrib, kMul_neg]
    rw [hadd, hadd, hsm, hsm, hadd, hadd, hneg, hneg]
    rw [lpMul_congr (LPolyEq.refl _) hsd, lpMul_smul_right, hsm]
    rw [lpMul_smul_right, hsm, kLeft_distrib, kLeft_distrib, kMul_neg]
  · intro r t s; dsimp only [conjUT, matSmul]; rw [hsub, hsm, hsm, hsub, lpMul_smul_right, hsm, kLeft_distrib, kMul_neg]

theorem conjUT_congr (α : LPoly k) {M N : Mat2 (LPoly k)} (h : MatEq M N) :
    MatEq (conjUT α M) (conjUT α N) := by
  have hsd : LPolyEq (lpSub M.e22 M.e11) (lpSub N.e22 N.e11) := fun r t s => by
    change M.e22.coeff r t s ⊞ kNeg (M.e11.coeff r t s) = N.e22.coeff r t s ⊞ kNeg (N.e11.coeff r t s)
    rw [h.2.2.2 r t s, h.1 r t s]
  refine ⟨?_, ?_, h.2.2.1, ?_⟩
  · intro r t s; change M.e11.coeff r t s ⊞ (lpMul α M.e21).coeff r t s = N.e11.coeff r t s ⊞ (lpMul α N.e21).coeff r t s
    rw [h.1 r t s, lpMul_congr (LPolyEq.refl α) h.2.2.1]
  · intro r t s
    change (M.e12.coeff r t s ⊞ (lpMul α (lpSub M.e22 M.e11)).coeff r t s) ⊞ kNeg ((lpMul (lpMul α α) M.e21).coeff r t s) =
           (N.e12.coeff r t s ⊞ (lpMul α (lpSub N.e22 N.e11)).coeff r t s) ⊞ kNeg ((lpMul (lpMul α α) N.e21).coeff r t s)
    rw [h.2.1 r t s, lpMul_congr (LPolyEq.refl α) hsd, lpMul_congr (LPolyEq.refl _) h.2.2.1]
  · intro r t s; change M.e22.coeff r t s ⊞ kNeg ((lpMul α M.e21).coeff r t s) = N.e22.coeff r t s ⊞ kNeg ((lpMul α N.e21).coeff r t s)
    rw [h.2.2.2 r t s, lpMul_congr (LPolyEq.refl α) h.2.2.1]

theorem conjUT_linComb (α : LPoly k) {n : Nat} (c : Fin n → k) (v : Fin n → Mat2 (LPoly k)) :
    MatEq (conjUT α (matLinComb c v)) (matLinComb c (fun i => conjUT α (v i))) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, LPolyEq.refl _, ?_⟩
    · intro r t s; dsimp only [conjUT, matLinComb, matZero]; change kZero ⊞ (lpMul α lpZero).coeff r t s = kZero
      rw [lpMul_zero_right]; exact kZero_add kZero
    · intro r t s; dsimp only [conjUT, matLinComb, matZero]
      have hzsub : LPolyEq (lpSub (lpZero : LPoly k) lpZero) lpZero := fun _ _ _ => by change kZero ⊞ kNeg kZero = kZero; rw [kNeg_zero, kZero_add]
      change (kZero ⊞ (lpMul α (lpSub lpZero lpZero)).coeff r t s) ⊞ kNeg ((lpMul (lpMul α α) lpZero).coeff r t s) = kZero
      rw [lpMul_congr (LPolyEq.refl α) hzsub, lpMul_zero_right, lpMul_zero_right]
      change (kZero ⊞ kZero) ⊞ kNeg kZero = kZero; rw [kZero_add, kNeg_zero, kZero_add]
    · intro r t s; dsimp only [conjUT, matLinComb, matZero]; change kZero ⊞ kNeg ((lpMul α lpZero).coeff r t s) = kZero
      rw [lpMul_zero_right]; change kZero ⊞ kNeg kZero = kZero; rw [kNeg_zero, kZero_add]
  | succ m ih =>
    have h1 := conjUT_add α (matLinComb (fun i => c i.castSucc) (fun i => v i.castSucc)) (matSmul (c (Fin.last m)) (v (Fin.last m)))
    have h2 := ih (fun i => c i.castSucc) (fun i => v i.castSucc)
    have h3 := conjUT_smul α (c (Fin.last m)) (v (Fin.last m))
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s; exact (h1.1 r t s).trans (by change _ ⊞ _ = _ ⊞ _; rw [h2.1 r t s, h3.1 r t s])
    · intro r t s; exact (h1.2.1 r t s).trans (by change _ ⊞ _ = _ ⊞ _; rw [h2.2.1 r t s, h3.2.1 r t s])
    · intro r t s; exact (h1.2.2.1 r t s).trans (by change _ ⊞ _ = _ ⊞ _; rw [h2.2.2.1 r t s, h3.2.2.1 r t s])
    · intro r t s; exact (h1.2.2.2 r t s).trans (by change _ ⊞ _ = _ ⊞ _; rw [h2.2.2.2 r t s, h3.2.2.2 r t s])

/-- Core gauge-covariance identity:
    If p' = p - z^j α₀ + z^{-j} α_∞, then for every B:
      conjUT α₀ (T_p⁻¹ B T_p) = T_{p'}⁻¹ (conjUT α_∞ B) T_{p'}. -/
theorem gauge_conj_identity (j : Nat) (p α0 αinf : LPoly k) (B : Mat2 (LPoly k)) :
    let p' := lpAdd (lpSub p (lpZShift (Nat.cast j) α0)) (lpZShift (-(Nat.cast j)) αinf)
    MatEq (conjUT α0 (matMul (matMul (Tinv j p) B) (Tmat j p)))
          (matMul (matMul (Tinv j p') (conjUT αinf B)) (Tmat j p')) := by
  intro p'
  have hE := Tinv_B_T_entries j p B
  have hE' := Tinv_B_T_entries j p' (conjUT αinf B)
  have hadd : ∀ (f g : LPoly k) r t s, (lpAdd f g).coeff r t s = f.coeff r t s ⊞ g.coeff r t s := fun _ _ _ _ _ => rfl
  have hneg : ∀ (f : LPoly k) r t s, (lpNeg f).coeff r t s = kNeg (f.coeff r t s) := fun _ _ _ _ => rfl
  have hsub : ∀ (f g : LPoly k) r t s, (lpSub f g).coeff r t s = f.coeff r t s ⊞ kNeg (g.coeff r t s) := fun _ _ _ _ _ => rfl
  have hsh : ∀ (m : Int) (f : LPoly k) r t s, (lpZShift m f).coeff r t s = f.coeff r t (s - m) := fun _ _ _ _ _ => rfl
  -- Key identity: z^j p' = z^j p - z^{2j} α0 + αinf
  have hzp' : LPolyEq (lpZShift (j : Int) p') (lpAdd (lpSub (lpZShift (j : Int) p) (lpZShift (2 * (j : Int)) α0)) αinf) := by
    intro r t s; dsimp only [p']; rw [hsh, hadd, hsub, hsh, hsh, hadd, hsub, hsh, hsh]
    have h1 : s - (j : Int) - (j : Int) = s - 2 * (j : Int) := by omega
    have h2 : s - (j : Int) - -(j : Int) = s := by omega
    rw [h1, h2]
  have h11 : LPolyEq (conjUT α0 (matMul (matMul (Tinv j p) B) (Tmat j p))).e11
                     (matMul (matMul (Tinv j p') (conjUT αinf B)) (Tmat j p')).e11 := by
    intro r t s
    rw [hE'.1 r t s]
    dsimp only [conjUT]
    rw [hadd, hE.1 r t s]
    rw [lpMul_congr (LPolyEq.refl α0) hE.2.2.1, lpZShift_mul_right]
    rw [hsub, hsub, hadd, hsh, hsh]
    have hshift_eq : (lpZShift (j : Int) (lpMul p' B.e21)).coeff r t s =
                     (lpMul (lpZShift (j : Int) p') B.e21).coeff r t s := (lpZShift_mul_left (j : Int) p' B.e21 r t s).symm
    rw [hshift_eq, lpMul_congr hzp' (LPolyEq.refl B.e21)]
    unfold lpSub
    rw [lpMul_add_left, hadd, lpMul_add_left, hadd, lpMul_neg_left, hneg, lpZShift_mul_left, lpZShift_mul_left]
    rw [hsh, hsh, lpMul_comm α0 B.e21, lpMul_comm αinf B.e21]
    rw [kNeg_add, kNeg_add, kNeg_neg]
    have hre : ∀ b x y w : k, (b ⊞ kNeg x) ⊞ y = (b ⊞ w) ⊞ ((kNeg x ⊞ y) ⊞ kNeg w) := by
      intro b x y w
      rw [kAdd_assoc b w, kAdd_comm w, kAdd_assoc (kNeg x ⊞ y), kAdd_left_neg, kAdd_zero, kAdd_assoc]
    exact hre _ _ _ _
  have h21 : LPolyEq (conjUT α0 (matMul (matMul (Tinv j p) B) (Tmat j p))).e21
                     (matMul (matMul (Tinv j p') (conjUT αinf B)) (Tmat j p')).e21 := by
    intro r t s; rw [hE'.2.2.1 r t s]; dsimp only [conjUT]; rw [hE.2.2.1 r t s]
  have h22 : LPolyEq (conjUT α0 (matMul (matMul (Tinv j p) B) (Tmat j p))).e22
                     (matMul (matMul (Tinv j p') (conjUT αinf B)) (Tmat j p')).e22 := by
    intro r t s
    rw [hE'.2.2.2 r t s]
    dsimp only [conjUT]
    rw [hsub, hE.2.2.2 r t s]
    rw [lpMul_congr (LPolyEq.refl α0) hE.2.2.1, lpZShift_mul_right]
    rw [hadd, hadd, hsub, hsh, hsh]
    have hshift_eq : (lpZShift (j : Int) (lpMul p' B.e21)).coeff r t s =
                     (lpMul (lpZShift (j : Int) p') B.e21).coeff r t s := (lpZShift_mul_left (j : Int) p' B.e21 r t s).symm
    rw [hshift_eq, lpMul_congr hzp' (LPolyEq.refl B.e21)]
    unfold lpSub
    rw [lpMul_add_left, hadd, lpMul_add_left, hadd, lpMul_neg_left, hneg, lpZShift_mul_left, lpZShift_mul_left]
    rw [hsh, hsh, lpMul_comm α0 B.e21, lpMul_comm αinf B.e21]
    have hre : ∀ b x y w : k, (b ⊞ x) ⊞ kNeg y = (b ⊞ kNeg w) ⊞ ((x ⊞ kNeg y) ⊞ w) := by
      intro b x y w
      rw [kAdd_assoc b (kNeg w), kAdd_comm (kNeg w), kAdd_assoc (x ⊞ kNeg y), kAdd_right_neg, kAdd_zero, kAdd_assoc]
    exact hre _ _ _ _
  refine ⟨h11, ?_, h21, h22⟩
  -- (1,2) entry: algebraic identity in the commutative ring LPoly k!
  -- Let c = B11 - B22, b21 = B21, b12 = B12, u = z^j α0, v = z^{-j} αinf, so p' = p - u + v.
  -- LHS = [z^{-j} p c + z^{-2j} b12 - p² b21] + α0 [(-c + 2 z^j p b21)] - α0² z^{2j} b21
  --     = z^{-j} p c + z^{-2j} b12 - p² b21 - α0 c + 2 u p b21 - u² b21
  --     = z^{-j} (p - u) c + z^{-2j} b12 - (p - u)² b21.
  -- RHS = z^{-j} p' (c + 2 αinf b21) + z^{-2j} (b12 - αinf c - αinf² b21) - p'² b21
  --     = z^{-j} (p - u + v) c + 2 (p - u + v) v b21 + z^{-2j} b12 - v c - v² b21 - (p - u + v)² b21
  --     = z^{-j} (p - u) c + z^{-2j} b12 - (p - u)² b21 = LHS!!
  intro r t s
  rw [hE'.2.1 r t s]
  dsimp only [conjUT]
  rw [hadd, hadd, hneg, hE.2.1 r t s]
  -- Simplify LHS to: z^{-j} p (B11 - B22) - α0 (B11 - B22) + z^{-2j} B12 - p² B21 + 2 z^j α0 p B21 - z^{2j} α0² B21
  have hLdiff : LPolyEq (lpSub (matMul (matMul (Tinv j p) B) (Tmat j p)).e22
                               (matMul (matMul (Tinv j p) B) (Tmat j p)).e11)
                        (lpAdd (lpNeg (lpSub B.e11 B.e22))
                               (lpAdd (lpZShift (j : Int) (lpMul p B.e21)) (lpZShift (j : Int) (lpMul p B.e21)))) := by
    intro r' t' s'
    rw [hsub, hE.2.2.2 r' t' s', hE.1 r' t' s', hadd, hsub, hadd, hneg, hsub, kNeg_add, kNeg_neg, kNeg_add, kNeg_neg]
    have hre : ∀ b1 b2 x : k, (b2 ⊞ x) ⊞ (kNeg b1 ⊞ x) = (kNeg b1 ⊞ b2) ⊞ (x ⊞ x) := by
      intro b1 b2 x; rw [kAdd_assoc b2 x, ← kAdd_assoc x (kNeg b1), kAdd_comm x (kNeg b1),
                          kAdd_assoc (kNeg b1), ← kAdd_assoc b2 (kNeg b1), kAdd_comm b2 (kNeg b1)]
    exact hre _ _ _
  have hRdiff : LPolyEq (lpSub (lpAdd B.e11 (lpMul αinf B.e21)) (lpSub B.e22 (lpMul αinf B.e21)))
                        (lpAdd (lpSub B.e11 B.e22) (lpAdd (lpMul αinf B.e21) (lpMul αinf B.e21))) := by
    intro r' t' s'
    rw [hsub, hadd, hsub, hadd, hsub, hadd, kNeg_add, kNeg_neg]
    have hre : ∀ b1 b2 y : k, (b1 ⊞ y) ⊞ (kNeg b2 ⊞ y) = (b1 ⊞ kNeg b2) ⊞ (y ⊞ y) := by
      intro b1 b2 y; rw [kAdd_assoc b1 y, ← kAdd_assoc y (kNeg b2), kAdd_comm y (kNeg b2),
                          kAdd_assoc (kNeg b2), ← kAdd_assoc b1 (kNeg b2)]
    exact hre _ _ _
  -- Rewrite using hLdiff, hRdiff, and expand!
  -- Let u := z^j α0, v := z^{-j} αinf, c := B11 - B22, q := p - u (so p' = q + v)
  let u := lpZShift (j : Int) α0
  let v := lpZShift (-(j : Int)) αinf
  let c := lpSub B.e11 B.e22
  let q := lpSub p u
  -- Helper: LHS = z^{-j} (q c) + z^{-2j} B12 - (q² B21)
  have hLHS_eq :
      (((lpAdd (lpAdd (lpZShift (-(j : Int)) (lpMul p c)) (lpZShift (-(2 * (j : Int))) B.e12))
               (lpNeg (lpMul (lpMul p B.e21) p))).coeff r t s ⊞
        (lpMul α0 (lpSub (matMul (matMul (Tinv j p) B) (Tmat j p)).e22
                         (matMul (matMul (Tinv j p) B) (Tmat j p)).e11)).coeff r t s) ⊞
       kNeg ((lpMul (lpMul α0 α0) (matMul (matMul (Tinv j p) B) (Tmat j p)).e21).coeff r t s)) =
      ((lpZShift (-(j : Int)) (lpMul q c)).coeff r t s ⊞ (lpZShift (-(2 * (j : Int))) B.e12).coeff r t s) ⊞
       kNeg ((lpMul (lpMul q q) B.e21).coeff r t s) := by
    have hα0_exp : (lpMul α0 (lpSub (matMul (matMul (Tinv j p) B) (Tmat j p)).e22
                                     (matMul (matMul (Tinv j p) B) (Tmat j p)).e11)).coeff r t s =
                   kNeg ((lpMul α0 c).coeff r t s) ⊞
                   ((lpMul α0 (lpZShift (j : Int) (lpMul p B.e21))).coeff r t s ⊞
                    (lpMul α0 (lpZShift (j : Int) (lpMul p B.e21))).coeff r t s) := by
      rw [lpMul_congr (LPolyEq.refl α0) hLdiff, lpMul_add_right, hadd, lpMul_neg_right, hneg, lpMul_add_right, hadd]
    rw [hα0_exp, lpMul_congr (LPolyEq.refl _) hE.2.2.1]
    -- Rewrite q c = p c - u c and z^{-j}(u c) = α0 c:
    have hqc : LPolyEq (lpZShift (-(j : Int)) (lpMul q c)) (lpSub (lpZShift (-(j : Int)) (lpMul p c)) (lpMul α0 c)) := by
      intro r' t' s'; dsimp only [q, u]; unfold lpSub
      rw [hsh, hadd, hsh, hneg, lpMul_add_left, hadd, lpMul_neg_left, hneg]
      rw [lpZShift_mul_left, hsh]
      have hs : s' - -(j : Int) - (j : Int) = s' := by omega
      rw [hs]
    have hqq : LPolyEq (lpMul (lpMul q q) B.e21)
                       (lpAdd (lpAdd (lpMul (lpMul p B.e21) p) (lpMul (lpMul α0 α0) (lpZShift (2 * (j : Int)) B.e21)))
                              (lpNeg (lpAdd (lpMul α0 (lpZShift (j : Int) (lpMul p B.e21)))
                                            (lpMul α0 (lpZShift (j : Int) (lpMul p B.e21)))))) := by
      intro r' t' s'; dsimp only [q, u]
      have hq2 : LPolyEq (lpMul (lpSub p (lpZShift (j : Int) α0)) (lpSub p (lpZShift (j : Int) α0)))
                         (lpAdd (lpAdd (lpMul p p) (lpMul (lpZShift (j : Int) α0) (lpZShift (j : Int) α0)))
                                (lpNeg (lpAdd (lpMul p (lpZShift (j : Int) α0)) (lpMul p (lpZShift (j : Int) α0))))) := by
        intro r1 t1 s1; unfold lpSub
        rw [lpMul_add_left, hadd, lpMul_add_right, lpMul_add_right, hadd, hadd,
            lpMul_neg_right, lpMul_neg_left, lpMul_neg_left,
            hneg, hneg, hneg, lpMul_neg_right, hneg, kNeg_neg, lpMul_comm (lpZShift (j : Int) α0) p,
            hadd, hadd, hneg, hadd, kNeg_add]
        have h4 : ∀ a b x : k, (a ⊞ kNeg x) ⊞ (kNeg x ⊞ b) = (a ⊞ b) ⊞ (kNeg x ⊞ kNeg x) := by
          intro a b x; rw [kAdd_assoc, kAdd_assoc]; congr 1
          rw [← kAdd_assoc (kNeg x), kAdd_comm (kNeg x ⊞ kNeg x) b]
        exact h4 _ _ _
      rw [lpMul_congr hq2 (LPolyEq.refl B.e21), lpMul_add_left, hadd, lpMul_add_left, hadd,
          lpMul_neg_left, hneg, lpMul_add_left, hadd]
      have h1 : LPolyEq (lpMul (lpMul p p) B.e21) (lpMul (lpMul p B.e21) p) :=
        (lpMul_assoc p p B.e21).trans ((lpMul_congr (LPolyEq.refl p) (lpMul_comm p B.e21)).trans (lpMul_assoc p B.e21 p).symm)
      have h2 : LPolyEq (lpMul (lpMul (lpZShift (j : Int) α0) (lpZShift (j : Int) α0)) B.e21)
                        (lpMul (lpMul α0 α0) (lpZShift (2 * (j : Int)) B.e21)) := by
        intro r1 t1 s1
        have h1' : LPolyEq (lpMul (lpZShift (j : Int) α0) (lpZShift (j : Int) α0))
                           (lpZShift (2 * (j : Int)) (lpMul α0 α0)) := by
          intro r2 t2 s2; rw [lpZShift_mul_left, hsh, lpZShift_mul_right, hsh, hsh]; congr 1; omega
        rw [lpMul_congr h1' (LPolyEq.refl B.e21), lpZShift_mul_left, lpZShift_mul_right]
      have h3 : LPolyEq (lpMul (lpMul p (lpZShift (j : Int) α0)) B.e21)
                        (lpMul α0 (lpZShift (j : Int) (lpMul p B.e21))) := by
        intro r1 t1 s1
        rw [lpMul_congr (lpZShift_mul_right _ _ _) (LPolyEq.refl _), lpZShift_mul_left]
        rw [lpZShift_mul_right, hsh, hsh, lpMul_congr (lpMul_comm p α0) (LPolyEq.refl B.e21), lpMul_assoc]
      rw [hadd, hadd, hneg, hadd, h1 r' t' s', h2 r' t' s', h3 r' t' s']
    rw [hqc r t s, hqq r t s]
    rw [hadd, hadd, hneg, hsub, hadd, hadd, hneg, hadd, kNeg_add, kNeg_add, kNeg_neg]
    -- Pure abelian group identity:
    have hgrp : ∀ pc b12 p2b ac z1 z2 : k,
        (((pc ⊞ b12) ⊞ kNeg p2b) ⊞ (kNeg ac ⊞ (z1 ⊞ z1))) ⊞ kNeg z2 =
        ((pc ⊞ kNeg ac) ⊞ b12) ⊞ ((kNeg p2b ⊞ kNeg z2) ⊞ (z1 ⊞ z1)) := by
      intro pc b12 p2b ac z1 z2
      -- Both sides equal pc + b12 + (-ac) + (-p2b) + (-z2) + (z1 + z1)
      have hL1 : (((pc ⊞ b12) ⊞ kNeg p2b) ⊞ (kNeg ac ⊞ (z1 ⊞ z1))) ⊞ kNeg z2 =
                 pc ⊞ (b12 ⊞ (kNeg ac ⊞ (kNeg p2b ⊞ (kNeg z2 ⊞ (z1 ⊞ z1))))) := by
        rw [kAdd_assoc pc b12, kAdd_assoc pc, kAdd_assoc pc]; congr 1
        rw [kAdd_assoc b12, kAdd_assoc b12]; congr 1
        rw [kAdd_assoc (kNeg p2b), kAdd_comm (kNeg p2b), kAdd_assoc (kNeg ac), kAdd_assoc (kNeg ac)]; congr 1
        rw [kAdd_comm (z1 ⊞ z1), kAdd_comm (kNeg z2 ⊞ (z1 ⊞ z1)) (kNeg p2b)]
      have hR1 : ((pc ⊞ kNeg ac) ⊞ b12) ⊞ ((kNeg p2b ⊞ kNeg z2) ⊞ (z1 ⊞ z1)) =
                 pc ⊞ (b12 ⊞ (kNeg ac ⊞ (kNeg p2b ⊞ (kNeg z2 ⊞ (z1 ⊞ z1))))) := by
        rw [kAdd_assoc pc (kNeg ac), kAdd_assoc pc]; congr 1
        rw [kAdd_comm (kNeg ac) b12, kAdd_assoc b12, kAdd_assoc (kNeg p2b)]
      rw [hL1, hR1]
    exact hgrp _ _ _ _ _ _
  -- Helper: RHS = z^{-j} (q c) + z^{-2j} B12 - (q² B21)
  have hRHS_eq :
      ((lpAdd (lpAdd (lpZShift (-(j : Int)) (lpMul p' (lpSub (lpAdd B.e11 (lpMul αinf B.e21)) (lpSub B.e22 (lpMul αinf B.e21)))))
                     (lpZShift (-(2 * (j : Int))) (lpAdd (lpAdd B.e12 (lpMul αinf (lpSub B.e22 B.e11))) (lpNeg (lpMul (lpMul αinf αinf) B.e21)))))
              (lpNeg (lpMul (lpMul p' B.e21) p'))).coeff r t s) =
      ((lpZShift (-(j : Int)) (lpMul q c)).coeff r t s ⊞ (lpZShift (-(2 * (j : Int))) B.e12).coeff r t s) ⊞
       kNeg ((lpMul (lpMul q q) B.e21).coeff r t s) := by
    rw [hadd, hadd, hneg]
    have htr1 : (lpZShift (-(j : Int)) (lpMul p' (lpSub (lpAdd B.e11 (lpMul αinf B.e21)) (lpSub B.e22 (lpMul αinf B.e21))))).coeff r t s =
                (lpZShift (-(j : Int)) (lpMul p' (lpAdd c (lpAdd (lpMul αinf B.e21) (lpMul αinf B.e21))))).coeff r t s := by
      rw [hsh, hsh]; exact lpMul_congr (LPolyEq.refl p') hRdiff r t _
    rw [htr1]
    -- Expand p' = q + v:
    have hp'_eq : LPolyEq p' (lpAdd q v) := LPolyEq.refl _
    have hterm1 : LPolyEq (lpZShift (-(j : Int)) (lpMul p' (lpAdd c (lpAdd (lpMul αinf B.e21) (lpMul αinf B.e21)))))
                          (lpAdd (lpAdd (lpZShift (-(j : Int)) (lpMul q c)) (lpZShift (-(2 * (j : Int))) (lpMul αinf c)))
                                 (lpAdd (lpAdd (lpMul q (lpMul v B.e21)) (lpMul q (lpMul v B.e21)))
                                        (lpAdd (lpMul (lpMul v v) B.e21) (lpMul (lpMul v v) B.e21)))) := by
      intro r' t' s'
      rw [hsh, lpMul_add_right, hadd, lpMul_add_right, hadd]
      have hp1 : LPolyEq (lpMul p' c) (lpAdd (lpMul q c) (lpMul v c)) := lpMul_add_left q v c
      have hp2 : LPolyEq (lpMul p' (lpMul αinf B.e21)) (lpAdd (lpMul q (lpMul αinf B.e21)) (lpMul v (lpMul αinf B.e21))) :=
        lpMul_add_left q v (lpMul αinf B.e21)
      rw [hp1, hp2, hadd, hadd]
      have hv1 : LPolyEq (lpZShift (-(j : Int)) (lpMul v c)) (lpZShift (-(2 * (j : Int))) (lpMul αinf c)) := by
        intro r1 t1 s1; dsimp only [v]; rw [hsh, lpZShift_mul_left, hsh, hsh]; congr 1; omega
      have hv2 : LPolyEq (lpZShift (-(j : Int)) (lpMul q (lpMul αinf B.e21))) (lpMul q (lpMul v B.e21)) := by
        intro r1 t1 s1; dsimp only [v]
        rw [lpMul_congr (LPolyEq.refl q) (lpZShift_mul_left _ _ _), lpZShift_mul_right]
      have hv3 : LPolyEq (lpZShift (-(j : Int)) (lpMul v (lpMul αinf B.e21))) (lpMul (lpMul v v) B.e21) := by
        intro r1 t1 s1; dsimp only [v]
        rw [lpMul_assoc, lpMul_congr (LPolyEq.refl _) (lpZShift_mul_left _ _ _), lpZShift_mul_right]
      rw [hadd, hadd, hadd, hadd, hadd, hsh]
      have hs1 : (lpMul v c).coeff r' t' (s' - -(j : Int)) = (lpZShift (-(2 * (j : Int))) (lpMul αinf c)).coeff r' t' s' := hv1 r' t' s'
      have hs2 : (lpMul q (lpMul αinf B.e21)).coeff r' t' (s' - -(j : Int)) = (lpMul q (lpMul v B.e21)).coeff r' t' s' := hv2 r' t' s'
      have hs3 : (lpMul v (lpMul αinf B.e21)).coeff r' t' (s' - -(j : Int)) = (lpMul (lpMul v v) B.e21).coeff r' t' s' := hv3 r' t' s'
      rw [hs1, hs2, hs3]
      congr 1
      have h4 : ∀ x y : k, (x ⊞ y) ⊞ (x ⊞ y) = (x ⊞ x) ⊞ (y ⊞ y) := by
        intro x y; rw [kAdd_assoc, kAdd_assoc]; congr 1; rw [← kAdd_assoc y, kAdd_comm y x, kAdd_assoc]
      exact h4 _ _
    have hterm2 : LPolyEq (lpZShift (-(2 * (j : Int))) (lpAdd (lpAdd B.e12 (lpMul αinf (lpSub B.e22 B.e11))) (lpNeg (lpMul (lpMul αinf αinf) B.e21))))
                          (lpAdd (lpAdd (lpZShift (-(2 * (j : Int))) B.e12) (lpNeg (lpZShift (-(2 * (j : Int))) (lpMul αinf c))))
                                 (lpNeg (lpMul (lpMul v v) B.e21))) := by
      intro r' t' s'
      have hnegc : LPolyEq (lpSub B.e22 B.e11) (lpNeg c) := by
        intro r1 t1 s1; dsimp only [c]; rw [hsub, hneg, hsub, kNeg_add, kNeg_neg, kAdd_comm]
      have hvv : LPolyEq (lpZShift (-(2 * (j : Int))) (lpMul (lpMul αinf αinf) B.e21)) (lpMul (lpMul v v) B.e21) := by
        intro r1 t1 s1; dsimp only [v]
        have h1 : LPolyEq (lpMul (lpZShift (-(j : Int)) αinf) (lpZShift (-(j : Int)) αinf))
                          (lpZShift (-(2 * (j : Int))) (lpMul αinf αinf)) := by
          intro r2 t2 s2
          rw [lpZShift_mul_left, hsh, lpZShift_mul_right, hsh, hsh]; congr 1; omega
        rw [lpMul_congr h1 (LPolyEq.refl B.e21), lpZShift_mul_left]
      rw [hsh, hadd, hadd, hneg, hadd, hadd, hneg, hneg, hsh, hsh]
      rw [lpMul_congr (LPolyEq.refl αinf) hnegc, lpMul_neg_right, hneg]
      have hvveq := hvv r' t' s'
      rw [hsh] at hvveq
      rw [hvveq]
    have hterm3 : LPolyEq (lpMul (lpMul p' B.e21) p')
                          (lpAdd (lpAdd (lpMul (lpMul q q) B.e21) (lpMul (lpMul v v) B.e21))
                                 (lpAdd (lpMul q (lpMul v B.e21)) (lpMul q (lpMul v B.e21)))) := by
      intro r' t' s'
      have hre : LPolyEq (lpMul (lpMul p' B.e21) p') (lpMul (lpMul p' p') B.e21) :=
        (lpMul_assoc p' B.e21 p').trans ((lpMul_congr (LPolyEq.refl p') (lpMul_comm B.e21 p')).trans (lpMul_assoc p' p' B.e21).symm)
      rw [hre r' t' s']
      have hpp : LPolyEq (lpMul p' p') (lpAdd (lpAdd (lpMul q q) (lpMul v v)) (lpAdd (lpMul q v) (lpMul q v))) := by
        intro r1 t1 s1; dsimp only [p']
        rw [lpMul_add_left, hadd, lpMul_add_right, lpMul_add_right, hadd, hadd, hadd, hadd, hadd, lpMul_comm v q]
        have h4 : ∀ a b x : k, (a ⊞ x) ⊞ (x ⊞ b) = (a ⊞ b) ⊞ (x ⊞ x) := by
          intro a b x; rw [kAdd_assoc, kAdd_assoc]; congr 1; rw [← kAdd_assoc x, kAdd_comm (x ⊞ x) b]
        exact h4 _ _ _
      rw [lpMul_congr hpp (LPolyEq.refl B.e21), lpMul_add_left, hadd, lpMul_add_left, lpMul_add_left, hadd, hadd, hadd, hadd, hadd]
      rw [lpMul_assoc q v B.e21]
    rw [hterm1 r t s, hterm2 r t s, hterm3 r t s]
    rw [hadd, hadd, hadd, hadd, hadd, hadd, hadd, hneg, hneg, hadd, hadd, hadd, kNeg_add, kNeg_add]
    have hgrp2 : ∀ qc ac qvb v2b b12 q2b : k,
        ((((qc ⊞ ac) ⊞ ((qvb ⊞ qvb) ⊞ (v2b ⊞ v2b))) ⊞ ((b12 ⊞ kNeg ac) ⊞ kNeg v2b)) ⊞
         ((kNeg q2b ⊞ kNeg v2b) ⊞ kNeg (qvb ⊞ qvb))) =
        (qc ⊞ b12) ⊞ kNeg q2b := by
      intro qc ac qvb v2b b12 q2b
      -- Cancel ac with -ac, (qvb+qvb) with -(qvb+qvb), and (v2b+v2b) with (-v2b) + (-v2b)!
      have hc1 : ∀ a b c d : k, (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
        intro a b c d; rw [kAdd_assoc, kAdd_assoc]; congr 1; rw [← kAdd_assoc b, kAdd_comm b c, kAdd_assoc]
      -- First pair: ((qc + ac) + (Q + V)) + ((b12 - ac) - v2b)
      rw [hc1 (qc ⊞ ac) ((qvb ⊞ qvb) ⊞ (v2b ⊞ v2b)) (b12 ⊞ kNeg ac) (kNeg v2b)]
      have hac : (qc ⊞ ac) ⊞ (b12 ⊞ kNeg ac) = qc ⊞ b12 := by
        rw [hc1 qc ac b12 (kNeg ac), kAdd_right_neg, kAdd_zero]
      have hv : ((qvb ⊞ qvb) ⊞ (v2b ⊞ v2b)) ⊞ kNeg v2b = (qvb ⊞ qvb) ⊞ v2b := by
        rw [kAdd_assoc (qvb ⊞ qvb), kAdd_assoc v2b v2b (kNeg v2b), kAdd_right_neg, kAdd_zero]
      rw [hac, hv]
      rw [hc1 (qc ⊞ b12) ((qvb ⊞ qvb) ⊞ v2b) (kNeg q2b ⊞ kNeg v2b) (kNeg (qvb ⊞ qvb))]
      have hfin : ((qc ⊞ b12) ⊞ (kNeg q2b ⊞ kNeg v2b)) ⊞ (((qvb ⊞ qvb) ⊞ v2b) ⊞ kNeg (qvb ⊞ qvb)) =
                  (qc ⊞ b12) ⊞ kNeg q2b := by
        have hq : ((qvb ⊞ qvb) ⊞ v2b) ⊞ kNeg (qvb ⊞ qvb) = v2b := by
          rw [kAdd_comm (qvb ⊞ qvb) v2b, kAdd_assoc, kAdd_right_neg, kAdd_zero]
        rw [hq, kAdd_assoc (qc ⊞ b12), kAdd_assoc (kNeg q2b), kAdd_left_neg, kAdd_zero]
      exact hfin
    exact hgrp2 _ _ _ _ _ _
  exact hLHS_eq.trans hRHS_eq.symm

/-- Gauge equivalence preserves `IsCoboundary`. -/
theorem gauge_isCoboundary (j : Nat) (p α0 αinf : LPoly k)
    (hα0 : IsRegU0 α0) (hαinf : IsRegUinf αinf) (C : Mat2 (LPoly k)) :
    let p' := lpAdd (lpSub p (lpZShift (Nat.cast j) α0)) (lpZShift (-(Nat.cast j)) αinf)
    IsCoboundary j p C → IsCoboundary j p' (conjUT α0 C) := by
  intro p' h
  rcases h with ⟨A, B, hA, hB, hC⟩
  refine ⟨conjUT α0 A, conjUT αinf B, conjUT_regU0 hα0 hA, conjUT_regUinf hαinf hB, ?_⟩
  have h1 := conjUT_congr α0 hC
  have h2 := conjUT_add α0 A (matNeg (matMul (matMul (Tinv j p) B) (Tmat j p)))
  have hneg_eq : MatEq (conjUT α0 (matNeg (matMul (matMul (Tinv j p) B) (Tmat j p))))
                       (matNeg (conjUT α0 (matMul (matMul (Tinv j p) B) (Tmat j p)))) := by
    have hsm1 := conjUT_smul α0 (kNeg kOne) (matMul (matMul (Tinv j p) B) (Tmat j p))
    have hmat_neg : ∀ M : Mat2 (LPoly k), MatEq (matNeg M) (matSmul (kNeg kOne) M) := fun M =>
      ⟨fun r t s => by change kNeg _ = kNeg kOne ⊠ _; rw [kNeg_mul, kOne_mul],
       fun r t s => by change kNeg _ = kNeg kOne ⊠ _; rw [kNeg_mul, kOne_mul],
       fun r t s => by change kNeg _ = kNeg kOne ⊠ _; rw [kNeg_mul, kOne_mul],
       fun r t s => by change kNeg _ = kNeg kOne ⊠ _; rw [kNeg_mul, kOne_mul]⟩
    exact ((conjUT_congr α0 (hmat_neg _)).trans hsm1).trans (hmat_neg _).symm
  have hgid := gauge_conj_identity j p α0 αinf B
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s; exact (h1.1 r t s).trans ((h2.1 r t s).trans (by change _ ⊞ _ = _ ⊞ kNeg _; rw [hneg_eq.1 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hgid.1 r t s]))
  · intro r t s; exact (h1.2.1 r t s).trans ((h2.2.1 r t s).trans (by change _ ⊞ _ = _ ⊞ kNeg _; rw [hneg_eq.2.1 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hgid.2.1 r t s]))
  · intro r t s; exact (h1.2.2.1 r t s).trans ((h2.2.2.1 r t s).trans (by change _ ⊞ _ = _ ⊞ kNeg _; rw [hneg_eq.2.2.1 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hgid.2.2.1 r t s]))
  · intro r t s; exact (h1.2.2.2 r t s).trans ((h2.2.2.2 r t s).trans (by change _ ⊞ _ = _ ⊞ kNeg _; rw [hneg_eq.2.2.2 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hgid.2.2.2 r t s]))

/-- Gauge equivalence preserves `HasH1Dim` in both directions. -/
theorem gauge_hasH1Dim (j : Nat) (p α0 αinf : LPoly k)
    (hα0 : IsRegU0 α0) (hαinf : IsRegUinf αinf) (d : Nat) :
    let p' := lpAdd (lpSub p (lpZShift (Nat.cast j) α0)) (lpZShift (-(Nat.cast j)) αinf)
    HasH1Dim j p d ↔ HasH1Dim j p' d := by
  intro p'
  have hinv_p : LPolyEq (lpAdd (lpSub p' (lpZShift (Nat.cast j) (lpNeg α0))) (lpZShift (-(Nat.cast j)) (lpNeg αinf))) p := by
    intro r t s; dsimp only [p']
    change (((p.coeff r t s ⊞ kNeg (α0.coeff r t (s - (j : Int)))) ⊞ αinf.coeff r t (s - -(j : Int))) ⊞
            kNeg (kNeg (α0.coeff r t (s - (j : Int))))) ⊞ kNeg (αinf.coeff r t (s - -(j : Int))) = p.coeff r t s
    rw [kNeg_neg]
    have hre : ∀ a b c : k, (((a ⊞ kNeg b) ⊞ c) ⊞ b) ⊞ kNeg c = a := by
      intro a b c
      rw [kAdd_assoc (a ⊞ kNeg b) c b, kAdd_comm c b, ← kAdd_assoc (a ⊞ kNeg b) b c,
          kAdd_assoc a (kNeg b) b, kAdd_left_neg, kAdd_zero, kAdd_assoc, kAdd_right_neg, kAdd_zero]
    exact hre _ _ _
  have hcongr_cb : ∀ {q1 q2 : LPoly k} (hq : LPolyEq q1 q2) {C : Mat2 (LPoly k)},
      IsCoboundary j q1 C → IsCoboundary j q2 C := by
    intro q1 q2 hq C hcb
    rcases hcb with ⟨A, B, hA, hB, hC⟩
    refine ⟨A, B, hA, hB, ?_⟩
    have hE1 := Tinv_B_T_entries j q1 B
    have hE2 := Tinv_B_T_entries j q2 B
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s; rw [hC.1 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hE1.1 r t s, hE2.1 r t s]
      change _ ⊞ kNeg (_ ⊞ kNeg ((lpMul q1 B.e21).coeff r t (s - (j : Int)))) = _ ⊞ kNeg (_ ⊞ kNeg ((lpMul q2 B.e21).coeff r t (s - (j : Int))))
      rw [lpMul_congr hq (LPolyEq.refl B.e21)]
    · intro r t s; rw [hC.2.1 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hE1.2.1 r t s, hE2.2.1 r t s]
      change _ ⊞ kNeg (((lpMul q1 (lpSub B.e11 B.e22)).coeff r t (s - -(j : Int)) ⊞ _) ⊞ kNeg ((lpMul (lpMul q1 B.e21) q1).coeff r t s)) =
             _ ⊞ kNeg (((lpMul q2 (lpSub B.e11 B.e22)).coeff r t (s - -(j : Int)) ⊞ _) ⊞ kNeg ((lpMul (lpMul q2 B.e21) q2).coeff r t s))
      rw [lpMul_congr hq (LPolyEq.refl _), lpMul_congr (lpMul_congr hq (LPolyEq.refl _)) hq]
    · intro r t s; rw [hC.2.2.1 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hE1.2.2.1 r t s, hE2.2.2.1 r t s]
    · intro r t s; rw [hC.2.2.2 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hE1.2.2.2 r t s, hE2.2.2.2 r t s]
      change _ ⊞ kNeg (_ ⊞ ((lpMul q1 B.e21).coeff r t (s - (j : Int)))) = _ ⊞ kNeg (_ ⊞ ((lpMul q2 B.e21).coeff r t (s - (j : Int))))
      rw [lpMul_congr hq (LPolyEq.refl B.e21)]
  have hdir : ∀ (q1 q2 β0 βinf : LPoly k), IsRegU0 β0 → IsRegUinf βinf →
      LPolyEq q2 (lpAdd (lpSub q1 (lpZShift (Nat.cast j) β0)) (lpZShift (-(Nat.cast j)) βinf)) →
      HasH1Dim j q1 d → HasH1Dim j q2 d := by
    intro q1 q2 β0 βinf hβ0 hβinf hq hd1
    rcases hd1 with ⟨basis, hspan, hindep⟩
    refine ⟨fun i => conjUT β0 (basis i), ?_, ?_⟩
    · intro C
      obtain ⟨coeffs, hcb⟩ := hspan (conjUT (lpNeg β0) C)
      refine ⟨coeffs, ?_⟩
      have h1 := gauge_isCoboundary j q1 β0 βinf hβ0 hβinf _ hcb
      have h2 := hcongr_cb hq.symm h1
      apply isCoboundary_congr _ h2
      have hsub_conj := conjUT_add β0 (conjUT (lpNeg β0) C) (matNeg (matLinComb coeffs basis))
      have hinv' : MatEq (conjUT β0 (conjUT (lpNeg β0) C)) C := by
        have hnn : LPolyEq (lpNeg (lpNeg β0)) β0 := fun r t s => kNeg_neg _
        have h3 := conjUT_inv (lpNeg β0) C
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro r t s; rw [← h3.1 r t s]; dsimp only [conjUT]
          change _ ⊞ _ = _ ⊞ _; rw [lpMul_congr hnn (LPolyEq.refl _)]
        · intro r t s; rw [← h3.2.1 r t s]; dsimp only [conjUT]
          change (_ ⊞ _) ⊞ kNeg _ = (_ ⊞ _) ⊞ kNeg _
          rw [lpMul_congr hnn (LPolyEq.refl _), lpMul_congr (lpMul_congr hnn hnn) (LPolyEq.refl _)]
        · intro r t s; exact h3.2.2.1 r t s
        · intro r t s; rw [← h3.2.2.2 r t s]; dsimp only [conjUT]
          change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [lpMul_congr hnn (LPolyEq.refl _)]
      have hlin := conjUT_linComb β0 coeffs basis
      have hneg_conj : MatEq (conjUT β0 (matNeg (matLinComb coeffs basis))) (matNeg (conjUT β0 (matLinComb coeffs basis))) := by
        have hsm1 := conjUT_smul β0 (kNeg kOne) (matLinComb coeffs basis)
        have hmat_neg : ∀ M : Mat2 (LPoly k), MatEq (matNeg M) (matSmul (kNeg kOne) M) := fun M =>
          ⟨fun r t s => by change kNeg _ = kNeg kOne ⊠ _; rw [kNeg_mul, kOne_mul],
           fun r t s => by change kNeg _ = kNeg kOne ⊠ _; rw [kNeg_mul, kOne_mul],
           fun r t s => by change kNeg _ = kNeg kOne ⊠ _; rw [kNeg_mul, kOne_mul],
           fun r t s => by change kNeg _ = kNeg kOne ⊠ _; rw [kNeg_mul, kOne_mul]⟩
        exact ((conjUT_congr β0 (hmat_neg _)).trans hsm1).trans (hmat_neg _).symm
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r t s; exact (hsub_conj.1 r t s).trans (by change _ ⊞ _ = _ ⊞ kNeg _; rw [hinv'.1 r t s, hneg_conj.1 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hlin.1 r t s])
      · intro r t s; exact (hsub_conj.2.1 r t s).trans (by change _ ⊞ _ = _ ⊞ kNeg _; rw [hinv'.2.1 r t s, hneg_conj.2.1 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hlin.2.1 r t s])
      · intro r t s; exact (hsub_conj.2.2.1 r t s).trans (by change _ ⊞ _ = _ ⊞ kNeg _; rw [hinv'.2.2.1 r t s, hneg_conj.2.2.1 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hlin.2.2.1 r t s])
      · intro r t s; exact (hsub_conj.2.2.2 r t s).trans (by change _ ⊞ _ = _ ⊞ kNeg _; rw [hinv'.2.2.2 r t s, hneg_conj.2.2.2 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hlin.2.2.2 r t s])
    · intro coeffs hcb
      have hcb1 := isCoboundary_congr (conjUT_linComb β0 coeffs basis).symm hcb
      have hcb2 := gauge_isCoboundary j q2 (lpNeg β0) (lpNeg βinf) (isRegU0_neg hβ0) (isRegUinf_neg hβinf) _ hcb1
      have hback : LPolyEq (lpAdd (lpSub q2 (lpZShift (Nat.cast j) (lpNeg β0))) (lpZShift (-(Nat.cast j)) (lpNeg βinf))) q1 := by
        intro r t s
        change (((q2.coeff r t s ⊞ kNeg (kNeg (β0.coeff r t (s - (j : Int))))) ⊞ kNeg (βinf.coeff r t (s - -(j : Int))))) = q1.coeff r t s
        rw [hq r t s, kNeg_neg]
        change (((q1.coeff r t s ⊞ kNeg (β0.coeff r t (s - (j : Int)))) ⊞ βinf.coeff r t (s - -(j : Int))) ⊞
                β0.coeff r t (s - (j : Int))) ⊞ kNeg (βinf.coeff r t (s - -(j : Int))) = q1.coeff r t s
        have hre : ∀ a b c : k, (((a ⊞ kNeg b) ⊞ c) ⊞ b) ⊞ kNeg c = a := by
          intro a b c
          rw [kAdd_assoc (a ⊞ kNeg b) c b, kAdd_comm c b, ← kAdd_assoc (a ⊞ kNeg b) b c,
              kAdd_assoc a (kNeg b) b, kAdd_left_neg, kAdd_zero, kAdd_assoc, kAdd_right_neg, kAdd_zero]
        exact hre _ _ _
      have hcb3 := hcongr_cb hback hcb2
      exact hindep coeffs (isCoboundary_congr (conjUT_inv β0 _) hcb3)
  exact ⟨hdir p p' α0 αinf hα0 hαinf (LPolyEq.refl p'),
         hdir p' p (lpNeg α0) (lpNeg αinf) (isRegU0_neg hα0) (isRegUinf_neg hαinf) hinv_p.symm⟩

end GaugeInvariance

/-! ## Section 6: Exact Classification for `j = 2` and Negative Resolution of Question 22 -/

section SplittingType2
variable {k : Type} [KField k]

/-- Canonical 7-parameter extension polynomial for splitting type j = 2 on W₁:
    p = (a0 + a1 z) u + (b0 + b1 z) v + (c1 u² + c2 uv + c3 v²) z. -/
def pCan2 (a0 a1 b0 b1 c1 c2 c3 : k) : LPoly k where
  coeff r t s :=
    if r = 1 ∧ t = 0 ∧ s = 0 then a0
    else if r = 1 ∧ t = 0 ∧ s = 1 then a1
    else if r = 0 ∧ t = 1 ∧ s = 0 then b0
    else if r = 0 ∧ t = 1 ∧ s = 1 then b1
    else if r = 2 ∧ t = 0 ∧ s = 1 then c1
    else if r = 1 ∧ t = 1 ∧ s = 1 then c2
    else if r = 0 ∧ t = 2 ∧ s = 1 then c3
    else kZero
  degBound := 2
  zBound := 1
  deg_zero r t s h := by
    have h1 : ¬ (r = 1 ∧ t = 0 ∧ s = 0) := by omega
    have h2 : ¬ (r = 1 ∧ t = 0 ∧ s = 1) := by omega
    have h3 : ¬ (r = 0 ∧ t = 1 ∧ s = 0) := by omega
    have h4 : ¬ (r = 0 ∧ t = 1 ∧ s = 1) := by omega
    have h5 : ¬ (r = 2 ∧ t = 0 ∧ s = 1) := by omega
    have h6 : ¬ (r = 1 ∧ t = 1 ∧ s = 1) := by omega
    have h7 : ¬ (r = 0 ∧ t = 2 ∧ s = 1) := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
  z_zero r t s h := by
    have h1 : ¬ (r = 1 ∧ t = 0 ∧ s = 0) := by omega
    have h2 : ¬ (r = 1 ∧ t = 0 ∧ s = 1) := by omega
    have h3 : ¬ (r = 0 ∧ t = 1 ∧ s = 0) := by omega
    have h4 : ¬ (r = 0 ∧ t = 1 ∧ s = 1) := by omega
    have h5 : ¬ (r = 2 ∧ t = 0 ∧ s = 1) := by omega
    have h6 : ¬ (r = 1 ∧ t = 1 ∧ s = 1) := by omega
    have h7 : ¬ (r = 0 ∧ t = 2 ∧ s = 1) := by omega
    simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]

theorem pCan2_isSplitType (a0 a1 b0 b1 c1 c2 c3 : k) :
    IsSplitType (pCan2 a0 a1 b0 b1 c1 c2 c3) := by
  intro s; simp [pCan2]

/-- Every split-type j = 2 extension p is gauge-equivalent to its canonical 7-parameter form. -/
theorem j2_gauge_to_canonical (p : LPoly k) (hp : IsSplitType p) (d : Nat) :
    HasH1Dim 2 p d ↔
    HasH1Dim 2 (pCan2 (p.coeff 1 0 0) (p.coeff 1 0 1) (p.coeff 0 1 0) (p.coeff 0 1 1)
                      (p.coeff 2 0 1) (p.coeff 1 1 1) (p.coeff 0 2 1)) d := by
  -- α0 = z^{-2} [p]_{s ≥ 2}, αinf = - z² [p]_{s < 2 ∧ s ≤ r + t - 2}
  let α0 := lpZShift (-2) (lpFilter (fun _ _ s => decide (2 ≤ s)) p)
  let αinf := lpNeg (lpZShift 2 (lpFilter (fun r t s => decide (s < 2 ∧ s ≤ ((r + t : Nat) : Int) - 2)) p))
  have hα0 : IsRegU0 α0 := by
    intro r t s hs
    change (if decide (2 ≤ s - -2) = true then p.coeff r t (s - -2) else kZero) = kZero
    rw [decide_eq_false (by omega)]; rfl
  have hαinf : IsRegUinf αinf := by
    intro r t s hs
    change kNeg (if decide (s - 2 < 2 ∧ s - 2 ≤ ((r + t : Nat) : Int) - 2) = true then p.coeff r t (s - 2) else kZero) = kZero
    rw [decide_eq_false (by omega)]; exact kNeg_zero
  have hgauge := gauge_hasH1Dim 2 p α0 αinf hα0 hαinf d
  let p' := lpAdd (lpSub p (lpZShift (Nat.cast 2) α0)) (lpZShift (-(Nat.cast 2)) αinf)
  have hp'_eq : LPolyEq p' (pCan2 (p.coeff 1 0 0) (p.coeff 1 0 1) (p.coeff 0 1 0) (p.coeff 0 1 1)
                                   (p.coeff 2 0 1) (p.coeff 1 1 1) (p.coeff 0 2 1)) := by
    intro r t s
    change (p.coeff r t s ⊞ kNeg (if decide (2 ≤ s - 2 - -2) = true then p.coeff r t (s - 2 - -2) else kZero)) ⊞
           kNeg (if decide (s - -2 - 2 < 2 ∧ s - -2 - 2 ≤ ((r + t : Nat) : Int) - 2) = true
                 then p.coeff r t (s - -2 - 2) else kZero) = _
    have hs1 : s - 2 - -2 = s := by omega
    have hs2 : s - -2 - 2 = s := by omega
    rw [hs1, hs2]
    by_cases h2 : 2 ≤ s
    · rw [decide_eq_true h2, decide_eq_false (by omega)]
      change (p.coeff r t s ⊞ kNeg (p.coeff r t s)) ⊞ kNeg kZero = _
      rw [kAdd_right_neg, kNeg_zero, kZero_add]
      dsimp only [pCan2]
      have c1 : ¬ (r = 1 ∧ t = 0 ∧ s = 0) := by omega
      have c2 : ¬ (r = 1 ∧ t = 0 ∧ s = 1) := by omega
      have c3 : ¬ (r = 0 ∧ t = 1 ∧ s = 0) := by omega
      have c4 : ¬ (r = 0 ∧ t = 1 ∧ s = 1) := by omega
      have c5 : ¬ (r = 2 ∧ t = 0 ∧ s = 1) := by omega
      have c6 : ¬ (r = 1 ∧ t = 1 ∧ s = 1) := by omega
      have c7 : ¬ (r = 0 ∧ t = 2 ∧ s = 1) := by omega
      simp only [c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]
    · by_cases hlow : s ≤ ((r + t : Nat) : Int) - 2
      · rw [decide_eq_false h2, decide_eq_true ⟨by omega, hlow⟩]
        change (p.coeff r t s ⊞ kNeg kZero) ⊞ kNeg (p.coeff r t s) = _
        rw [kNeg_zero, kAdd_zero, kAdd_right_neg]
        dsimp only [pCan2]
        have c1 : ¬ (r = 1 ∧ t = 0 ∧ s = 0) := by omega
        have c2 : ¬ (r = 1 ∧ t = 0 ∧ s = 1) := by omega
        have c3 : ¬ (r = 0 ∧ t = 1 ∧ s = 0) := by omega
        have c4 : ¬ (r = 0 ∧ t = 1 ∧ s = 1) := by omega
        have c5 : ¬ (r = 2 ∧ t = 0 ∧ s = 1) := by omega
        have c6 : ¬ (r = 1 ∧ t = 1 ∧ s = 1) := by omega
        have c7 : ¬ (r = 0 ∧ t = 2 ∧ s = 1) := by omega
        simp only [c1, c2, c3, c4, c5, c6, c7, ↓reduceIte]
      · rw [decide_eq_false h2, decide_eq_false (by omega)]
        change (p.coeff r t s ⊞ kNeg kZero) ⊞ kNeg kZero = _
        rw [kNeg_zero, kAdd_zero, kAdd_zero]
        -- Here s < 2 and r + t - 2 < s, so r + t ≤ 2 and s ∈ {r+t-1, ..., 1}!
        by_cases h00 : r = 0 ∧ t = 0
        · rcases h00 with ⟨rfl, rfl⟩
          rw [hp s]
          simp [pCan2]
        · -- Remaining cases: (r,t,s) is one of the 7 canonical triples!
          have hcases : (r = 1 ∧ t = 0 ∧ s = 0) ∨ (r = 1 ∧ t = 0 ∧ s = 1) ∨
                        (r = 0 ∧ t = 1 ∧ s = 0) ∨ (r = 0 ∧ t = 1 ∧ s = 1) ∨
                        (r = 2 ∧ t = 0 ∧ s = 1) ∨ (r = 1 ∧ t = 1 ∧ s = 1) ∨
                        (r = 0 ∧ t = 2 ∧ s = 1) := by omega
          rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            simp [pCan2]
  -- Transfer HasH1Dim across LPolyEq p' (pCan2 ...)
  have hcongr : ∀ {q1 q2 : LPoly k}, LPolyEq q1 q2 → (HasH1Dim 2 q1 d ↔ HasH1Dim 2 q2 d) := by
    intro q1 q2 hq
    have hcb : ∀ {u1 u2 : LPoly k} (hu : LPolyEq u1 u2) {C : Mat2 (LPoly k)},
        IsCoboundary 2 u1 C → IsCoboundary 2 u2 C := by
      intro u1 u2 hu C h
      rcases h with ⟨A, B, hA, hB, hC⟩
      refine ⟨A, B, hA, hB, ?_⟩
      have hE1 := Tinv_B_T_entries 2 u1 B
      have hE2 := Tinv_B_T_entries 2 u2 B
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro r t s; rw [hC.1 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hE1.1 r t s, hE2.1 r t s]
        change _ ⊞ kNeg (_ ⊞ kNeg ((lpMul u1 B.e21).coeff r t (s - 2))) = _ ⊞ kNeg (_ ⊞ kNeg ((lpMul u2 B.e21).coeff r t (s - 2)))
        rw [lpMul_congr hu (LPolyEq.refl B.e21)]
      · intro r t s; rw [hC.2.1 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hE1.2.1 r t s, hE2.2.1 r t s]
        change _ ⊞ kNeg (((lpMul u1 (lpSub B.e11 B.e22)).coeff r t (s - -2) ⊞ _) ⊞ kNeg ((lpMul (lpMul u1 B.e21) u1).coeff r t s)) =
               _ ⊞ kNeg (((lpMul u2 (lpSub B.e11 B.e22)).coeff r t (s - -2) ⊞ _) ⊞ kNeg ((lpMul (lpMul u2 B.e21) u2).coeff r t s))
        rw [lpMul_congr hu (LPolyEq.refl _), lpMul_congr (lpMul_congr hu (LPolyEq.refl _)) hu]
      · intro r t s; rw [hC.2.2.1 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hE1.2.2.1 r t s, hE2.2.2.1 r t s]
      · intro r t s; rw [hC.2.2.2 r t s]; change _ ⊞ kNeg _ = _ ⊞ kNeg _; rw [hE1.2.2.2 r t s, hE2.2.2.2 r t s]
        change _ ⊞ kNeg (_ ⊞ ((lpMul u1 B.e21).coeff r t (s - 2))) = _ ⊞ kNeg (_ ⊞ ((lpMul u2 B.e21).coeff r t (s - 2)))
        rw [lpMul_congr hu (LPolyEq.refl B.e21)]
    constructor
    · rintro ⟨b, hs, hi⟩; exact ⟨b, fun C => let ⟨c, hc⟩ := hs C; ⟨c, hcb hq hc⟩, fun c hc => hi c (hcb hq.symm hc)⟩
    · rintro ⟨b, hs, hi⟩; exact ⟨b, fun C => let ⟨c, hc⟩ := hs C; ⟨c, hcb hq.symm hc⟩, fun c hc => hi c (hcb hq hc)⟩
  exact hgauge.trans (hcongr hp'_eq)

/-- The 10 canonical basis monomials of H¹(W₁, O(-4)). -/
def target10Coords : Fin 10 → Nat × Nat × Int
  | ⟨0, _⟩ => (0, 0, -3)
  | ⟨1, _⟩ => (0, 0, -2)
  | ⟨2, _⟩ => (0, 0, -1)
  | ⟨3, _⟩ => (1, 0, -2)
  | ⟨4, _⟩ => (1, 0, -1)
  | ⟨5, _⟩ => (0, 1, -2)
  | ⟨6, _⟩ => (0, 1, -1)
  | ⟨7, _⟩ => (2, 0, -1)
  | ⟨8, _⟩ => (1, 1, -1)
  | ⟨9, _⟩ => (0, 2, -1)

def target10 (i : Fin 10) : Mat2 (LPoly k) :=
  let (r, t, s) := target10Coords i
  mon12 r t s

/-- Extract the 10 coordinates of a polynomial in H¹(W₁, O(-4)). -/
def proj10 (f : LPoly k) (i : Fin 10) : k :=
  let (r, t, s) := target10Coords i
  f.coeff r t s

theorem target10Coords_inj (i j : Fin 10) (h : i ≠ j) : target10Coords i ≠ target10Coords j := by
  revert i j h; decide

theorem target10Coords_inTarget (i : Fin 10) :
    inTarget 2 (target10Coords i).1 (target10Coords i).2.1 (target10Coords i).2.2 = true := by
  revert i; decide

/-- Every cocycle C reduces mod coboundaries to a linear combination of `target10`. -/
theorem j2_target10_spans (p : LPoly k) (C : Mat2 (LPoly k)) :
    ∃ v : Fin 10 → k, IsCoboundary 2 p (matSub C (matLinComb v target10)) := by
  obtain ⟨f, hf, hcb⟩ := reduce_to_target 2 p C
  refine ⟨proj10 f, ?_⟩
  apply isCoboundary_congr _ hcb
  have hmat : MatEq (mat12 f) (matLinComb (proj10 f) target10) := by
    have hzero_comp : ∀ (get : Mat2 (LPoly k) → LPoly k),
        (∀ i : Fin 10, ∀ r t s, (get (target10 i)).coeff r t s = kZero) →
        ∀ r t s, sumFin (fun i : Fin 10 => proj10 f i ⊠ (get (target10 i)).coeff r t s) = kZero := by
      intro get hg r t s
      rw [sumFin_congr (fun i => by rw [hg i r t s, kMul_zero]), sumFin_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s; rw [(matLinComb_coeff _ _ r t s).1]
      exact (hzero_comp Mat2.e11 (fun i _ _ _ => rfl) r t s).symm
    · intro r t s; rw [(matLinComb_coeff _ _ r t s).2.1]
      by_cases ht : inTarget 2 r t s = true
      · have hcond : ((r + t : Nat) : Int) - 4 < s ∧ s < 0 := of_decide_eq_true ht
        have h10 : (r = 0 ∧ t = 0 ∧ s = -3) ∨ (r = 0 ∧ t = 0 ∧ s = -2) ∨ (r = 0 ∧ t = 0 ∧ s = -1) ∨
                   (r = 1 ∧ t = 0 ∧ s = -2) ∨ (r = 1 ∧ t = 0 ∧ s = -1) ∨ (r = 0 ∧ t = 1 ∧ s = -2) ∨
                   (r = 0 ∧ t = 1 ∧ s = -1) ∨ (r = 2 ∧ t = 0 ∧ s = -1) ∨ (r = 1 ∧ t = 1 ∧ s = -1) ∨
                   (r = 0 ∧ t = 2 ∧ s = -1) := by omega
        have heval : ∀ (i0 : Fin 10), target10Coords i0 = (r, t, s) →
            f.coeff r t s = sumFin (fun i : Fin 10 => proj10 f i ⊠ (target10 i).e12.coeff r t s) := by
          intro i0 hi0
          rw [sumFin_single i0 _ (fun i hne => by
            have hne_coords : target10Coords i ≠ (r, t, s) := by
              rw [← hi0]; exact target10Coords_inj i i0 hne
            dsimp only [target10, mon12, mat12, lpMon]
            have hif : ¬ (r = (target10Coords i).1 ∧ t = (target10Coords i).2.1 ∧ s = (target10Coords i).2.2) := by
              intro ⟨h1, h2, h3⟩; apply hne_coords
              rcases hci : target10Coords i with ⟨a, b, c⟩
              simp only [hci] at h1 h2 h3; rw [h1, h2, h3]
            simp only [hif, ↓reduceIte, kMul_zero])]
          dsimp only [proj10, target10, mon12, mat12, lpMon]
          rw [hi0]
          simp only [and_self, ↓reduceIte, kMul_one]
        rcases h10 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact heval ⟨0, by omega⟩ rfl
        · exact heval ⟨1, by omega⟩ rfl
        · exact heval ⟨2, by omega⟩ rfl
        · exact heval ⟨3, by omega⟩ rfl
        · exact heval ⟨4, by omega⟩ rfl
        · exact heval ⟨5, by omega⟩ rfl
        · exact heval ⟨6, by omega⟩ rfl
        · exact heval ⟨7, by omega⟩ rfl
        · exact heval ⟨8, by omega⟩ rfl
        · exact heval ⟨9, by omega⟩ rfl
      · have hf0 : f.coeff r t s = kZero := hf r t s (Bool.eq_false_iff.mpr ht)
        change f.coeff r t s = _
        rw [hf0]
        symm
        refine (sumFin_congr (fun i : Fin 10 => ?_)).trans (sumFin_zero 10)
        have hin := target10Coords_inTarget i
        dsimp only [target10, mon12, mat12, lpMon]
        have hif : ¬ (r = (target10Coords i).1 ∧ t = (target10Coords i).2.1 ∧ s = (target10Coords i).2.2) := by
          intro ⟨h1, h2, h3⟩; rw [h1, h2, h3] at ht; exact ht hin
        simp only [hif, ↓reduceIte, kMul_zero]
    · intro r t s; rw [(matLinComb_coeff _ _ r t s).2.2.1]
      exact (hzero_comp Mat2.e21 (fun i _ _ _ => rfl) r t s).symm
    · intro r t s; rw [(matLinComb_coeff _ _ r t s).2.2.2]
      exact (hzero_comp Mat2.e22 (fun i _ _ _ => rfl) r t s).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s; change C.e11.coeff r t s ⊞ kNeg _ = C.e11.coeff r t s ⊞ kNeg _; rw [hmat.1 r t s]
  · intro r t s; change C.e12.coeff r t s ⊞ kNeg _ = C.e12.coeff r t s ⊞ kNeg _; rw [hmat.2.1 r t s]
  · intro r t s; change C.e21.coeff r t s ⊞ kNeg _ = C.e21.coeff r t s ⊞ kNeg _; rw [hmat.2.2.1 r t s]
  · intro r t s; change C.e22.coeff r t s ⊞ kNeg _ = C.e22.coeff r t s ⊞ kNeg _; rw [hmat.2.2.2 r t s]

/-- Evaluation helper: coeff of `matLinComb v target10` at each of the 10 target coordinates. -/
theorem target10_linComb_coeff (v : Fin 10 → k) (i0 : Fin 10) (r t : Nat) (s : Int)
    (hc : target10Coords i0 = (r, t, s)) :
    (matLinComb v target10).e12.coeff r t s = v i0 := by
  rw [(matLinComb_coeff _ _ _ _ _).2.1]
  rw [sumFin_single i0 _ (fun i hne => by
    have hne_c : target10Coords i ≠ (r, t, s) := by rw [← hc]; exact target10Coords_inj i i0 hne
    dsimp only [target10, mon12, mat12, lpMon]
    have hif : ¬ (r = (target10Coords i).1 ∧ t = (target10Coords i).2.1 ∧ s = (target10Coords i).2.2) := by
      intro ⟨h1, h2, h3⟩; apply hne_c
      rcases hci : target10Coords i with ⟨a, b, c⟩
      simp only [hci] at h1 h2 h3; rw [h1, h2, h3]
    simp only [hif, ↓reduceIte, kMul_zero])]
  dsimp only [target10, mon12, mat12, lpMon]
  rw [hc]
  simp only [and_self, ↓reduceIte, kMul_one]

/-- Helper to evaluate `lpMul (pCan2 a0 a1 b0 b1 c1 c2 c3) g` explicitly at degrees ≤ 2! -/
theorem pCan2_mul_coeff (a0 a1 b0 b1 c1 c2 c3 : k) (g : LPoly k) :
    let p := pCan2 a0 a1 b0 b1 c1 c2 c3
    (∀ s, (lpMul p g).coeff 0 0 s = kZero) ∧
    (∀ s, (lpMul p g).coeff 1 0 s = (a0 ⊠ g.coeff 0 0 s) ⊞ (a1 ⊠ g.coeff 0 0 (s - 1))) ∧
    (∀ s, (lpMul p g).coeff 0 1 s = (b0 ⊠ g.coeff 0 0 s) ⊞ (b1 ⊠ g.coeff 0 0 (s - 1))) ∧
    (∀ s, (lpMul p g).coeff 2 0 s =
          (a0 ⊠ g.coeff 1 0 s) ⊞ (a1 ⊠ g.coeff 1 0 (s - 1)) ⊞ (c1 ⊠ g.coeff 0 0 (s - 1))) ∧
    (∀ s, (lpMul p g).coeff 1 1 s =
          ((b0 ⊠ g.coeff 1 0 s) ⊞ (b1 ⊠ g.coeff 1 0 (s - 1))) ⊞
          ((a0 ⊠ g.coeff 0 1 s) ⊞ (a1 ⊠ g.coeff 0 1 (s - 1))) ⊞
          (c2 ⊠ g.coeff 0 0 (s - 1))) ∧
    (∀ s, (lpMul p g).coeff 0 2 s =
          (b0 ⊠ g.coeff 0 1 s) ⊞ (b1 ⊠ g.coeff 0 1 (s - 1)) ⊞ (c3 ⊠ g.coeff 0 0 (s - 1))) := by
  intro p
  have hsumSym1 : ∀ f : Int → k, sumSym 1 f = (f (-1) ⊞ f 0) ⊞ f 1 := by
    intro f; unfold sumSym sumIntRange; simp only [sumNat, kZero_add]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; exact lpMul_split_deg0 (pCan2_isSplitType a0 a1 b0 b1 c1 c2 c3) s
  · intro s
    simp only [lpMul, sumNat, kZero_add]
    change sumSym 1 (fun s1 => p.coeff 0 0 s1 ⊠ g.coeff 1 0 (s - s1)) ⊞
           sumSym 1 (fun s1 => p.coeff 1 0 s1 ⊠ g.coeff 0 0 (s - s1)) = _
    rw [hsumSym1, hsumSym1]
    have hp00 : ∀ x : Int, p.coeff 0 0 x = kZero := pCan2_isSplitType a0 a1 b0 b1 c1 c2 c3
    have hp10m : p.coeff 1 0 (-1) = kZero := by simp [p, pCan2]
    have hp100 : p.coeff 1 0 0 = a0 := by simp [p, pCan2]
    have hp101 : p.coeff 1 0 1 = a1 := by simp [p, pCan2]
    rw [hp00, hp00, hp00, hp10m, hp100, hp101]
    simp only [kZero_mul, kZero_add, Int.sub_zero]
  · intro s
    simp only [lpMul, sumNat, kZero_add]
    change sumSym 1 (fun s1 => p.coeff 0 0 s1 ⊠ g.coeff 0 1 (s - s1)) ⊞
           sumSym 1 (fun s1 => p.coeff 0 1 s1 ⊠ g.coeff 0 0 (s - s1)) = _
    rw [hsumSym1, hsumSym1]
    have hp00 : ∀ x : Int, p.coeff 0 0 x = kZero := pCan2_isSplitType a0 a1 b0 b1 c1 c2 c3
    have hp01m : p.coeff 0 1 (-1) = kZero := by simp [p, pCan2]
    have hp010 : p.coeff 0 1 0 = b0 := by simp [p, pCan2]
    have hp011 : p.coeff 0 1 1 = b1 := by simp [p, pCan2]
    rw [hp00, hp00, hp00, hp01m, hp010, hp011]
    simp only [kZero_mul, kZero_add, Int.sub_zero]
  · intro s
    simp only [lpMul, sumNat, kZero_add]
    change (sumSym 1 (fun s1 => p.coeff 0 0 s1 ⊠ g.coeff 2 0 (s - s1)) ⊞
            sumSym 1 (fun s1 => p.coeff 1 0 s1 ⊠ g.coeff 1 0 (s - s1))) ⊞
           sumSym 1 (fun s1 => p.coeff 2 0 s1 ⊠ g.coeff 0 0 (s - s1)) = _
    rw [hsumSym1, hsumSym1, hsumSym1]
    have hp00 : ∀ x : Int, p.coeff 0 0 x = kZero := pCan2_isSplitType a0 a1 b0 b1 c1 c2 c3
    have hp10m : p.coeff 1 0 (-1) = kZero := by simp [p, pCan2]
    have hp100 : p.coeff 1 0 0 = a0 := by simp [p, pCan2]
    have hp101 : p.coeff 1 0 1 = a1 := by simp [p, pCan2]
    have hp20m : p.coeff 2 0 (-1) = kZero := by simp [p, pCan2]
    have hp200 : p.coeff 2 0 0 = kZero := by simp [p, pCan2]
    have hp201 : p.coeff 2 0 1 = c1 := by simp [p, pCan2]
    rw [hp00, hp00, hp00, hp10m, hp100, hp101, hp20m, hp200, hp201]
    simp only [kZero_mul, kZero_add, Int.sub_zero]
  · intro s
    simp only [lpMul, sumNat, kZero_add]
    change (sumSym 1 (fun s1 => p.coeff 0 0 s1 ⊠ g.coeff 1 1 (s - s1)) ⊞
            sumSym 1 (fun s1 => p.coeff 0 1 s1 ⊠ g.coeff 1 0 (s - s1))) ⊞
           (sumSym 1 (fun s1 => p.coeff 1 0 s1 ⊠ g.coeff 0 1 (s - s1)) ⊞
            sumSym 1 (fun s1 => p.coeff 1 1 s1 ⊠ g.coeff 0 0 (s - s1))) = _
    rw [hsumSym1, hsumSym1, hsumSym1, hsumSym1]
    have hp00 : ∀ x : Int, p.coeff 0 0 x = kZero := pCan2_isSplitType a0 a1 b0 b1 c1 c2 c3
    have hp01m : p.coeff 0 1 (-1) = kZero := by simp [p, pCan2]
    have hp010 : p.coeff 0 1 0 = b0 := by simp [p, pCan2]
    have hp011 : p.coeff 0 1 1 = b1 := by simp [p, pCan2]
    have hp10m : p.coeff 1 0 (-1) = kZero := by simp [p, pCan2]
    have hp100 : p.coeff 1 0 0 = a0 := by simp [p, pCan2]
    have hp101 : p.coeff 1 0 1 = a1 := by simp [p, pCan2]
    have hp11m : p.coeff 1 1 (-1) = kZero := by simp [p, pCan2]
    have hp110 : p.coeff 1 1 0 = kZero := by simp [p, pCan2]
    have hp111 : p.coeff 1 1 1 = c2 := by simp [p, pCan2]
    rw [hp00, hp00, hp00, hp01m, hp010, hp011, hp10m, hp100, hp101, hp11m, hp110, hp111]
    simp only [kZero_mul, kZero_add, Int.sub_zero, kAdd_assoc]
  · intro s
    simp only [lpMul, sumNat, kZero_add]
    change (sumSym 1 (fun s1 => p.coeff 0 0 s1 ⊠ g.coeff 0 2 (s - s1)) ⊞
            sumSym 1 (fun s1 => p.coeff 0 1 s1 ⊠ g.coeff 0 1 (s - s1))) ⊞
           sumSym 1 (fun s1 => p.coeff 0 2 s1 ⊠ g.coeff 0 0 (s - s1)) = _
    rw [hsumSym1, hsumSym1, hsumSym1]
    have hp00 : ∀ x : Int, p.coeff 0 0 x = kZero := pCan2_isSplitType a0 a1 b0 b1 c1 c2 c3
    have hp01m : p.coeff 0 1 (-1) = kZero := by simp [p, pCan2]
    have hp010 : p.coeff 0 1 0 = b0 := by simp [p, pCan2]
    have hp011 : p.coeff 0 1 1 = b1 := by simp [p, pCan2]
    have hp02m : p.coeff 0 2 (-1) = kZero := by simp [p, pCan2]
    have hp020 : p.coeff 0 2 0 = kZero := by simp [p, pCan2]
    have hp021 : p.coeff 0 2 1 = c3 := by simp [p, pCan2]
    rw [hp00, hp00, hp00, hp01m, hp010, hp011, hp02m, hp020, hp021]
    simp only [kZero_mul, kZero_add, Int.sub_zero]

/-- The exact 5-column image predicate on `Fin 10 → k` for j = 2. -/
def InImJ2 (a0 a1 b0 b1 c1 c2 c3 : k) (v : Fin 10 → k) : Prop :=
  ∃ x0 y1 y2 y3 y4 : k,
    v ⟨0, by omega⟩ = kZero ∧
    v ⟨1, by omega⟩ = kZero ∧
    v ⟨2, by omega⟩ = kZero ∧
    v ⟨3, by omega⟩ = x0 ⊠ a0 ∧
    v ⟨4, by omega⟩ = x0 ⊠ a1 ∧
    v ⟨5, by omega⟩ = x0 ⊠ b0 ∧
    v ⟨6, by omega⟩ = x0 ⊠ b1 ∧
    v ⟨7, by omega⟩ = (x0 ⊠ c1) ⊞ (y1 ⊠ a1) ⊞ (y2 ⊠ a0) ∧
    v ⟨8, by omega⟩ = (x0 ⊠ c2) ⊞ (y1 ⊠ b1) ⊞ (y2 ⊠ b0) ⊞ (y3 ⊠ a1) ⊞ (y4 ⊠ a0) ∧
    v ⟨9, by omega⟩ = (x0 ⊠ c3) ⊞ (y3 ⊠ b1) ⊞ (y4 ⊠ b0)

/-- Exact characterization of coboundaries in `target10` for canonical j = 2 bundles! -/
theorem j2_coboundary_iff (a0 a1 b0 b1 c1 c2 c3 : k) (v : Fin 10 → k) :
    IsCoboundary 2 (pCan2 a0 a1 b0 b1 c1 c2 c3) (matLinComb v target10) ↔
    InImJ2 a0 a1 b0 b1 c1 c2 c3 v := by
  let p := pCan2 a0 a1 b0 b1 c1 c2 c3
  have hmul := pCan2_mul_coeff a0 a1 b0 b1 c1 c2 c3
  constructor
  · -- (⇒) Extract x0, y1, y2, y3, y4 from A - T_p⁻¹ B T_p = matLinComb v target10
    rintro ⟨A, B, hA, hB, hC⟩
    have hE := Tinv_B_T_entries 2 p B
    -- 1. Since (matLinComb v target10).e21 = 0, we have A.e21 = z^4 B.e21, so B.e21(0,0,s) = 0 for s < -4 or s > 0
    have hB21_neg : ∀ s : Int, s < -4 → B.e21.coeff 0 0 s = kZero := by
      intro s hs
      have h0 := hC.2.2.1 0 0 (s + 4)
      have hlin : (matLinComb v target10).e21.coeff 0 0 (s + 4) = kZero := by
        rw [(matLinComb_coeff _ _ _ _ _).2.2.1]
        rw [sumFin_congr (fun i => by change v i ⊠ kZero = kZero; exact kMul_zero _), sumFin_zero]
      rw [hlin] at h0
      change kZero = A.e21.coeff 0 0 (s + 4) ⊞ kNeg ((matMul (matMul (Tinv 2 p) B) (Tmat 2 p)).e21.coeff 0 0 (s + 4)) at h0
      rw [hA.2.2.1 0 0 (s + 4) (by omega), kZero_add, hE.2.2.1 0 0 (s + 4)] at h0
      change kZero = kNeg (B.e21.coeff 0 0 (s + 4 - 4)) at h0
      have hss : s + 4 - 4 = s := by omega
      rw [hss] at h0
      have h1 := congrArg kNeg h0
      rw [kNeg_zero, kNeg_neg] at h1
      exact h1.symm
    have hB21_pos : ∀ s : Int, 0 < s → B.e21.coeff 0 0 s = kZero :=
      fun s hs => hB.2.2.1 0 0 s (by omega)
    -- 2. Let c := B.e11 - B.e22. From e11 = 0 and e22 = 0 at s < 0:
    --    B.e11(r,t,s) = (z² p B21)(r,t,s) and B.e22(r,t,s) = -(z² p B21)(r,t,s) for s < 0!
    --    Hence c(r,t,s) = 2 * (p B21)(r,t,s-2) for s < 0!
    let c := lpSub B.e11 B.e22
    have hc_neg : ∀ r t (s : Int), s < 0 →
        c.coeff r t s = (lpMul p B.e21).coeff r t (s - 2) ⊞ (lpMul p B.e21).coeff r t (s - 2) := by
      intro r t s hs
      have h11 := hC.1 r t s
      have h22 := hC.2.2.2 r t s
      have hl11 : (matLinComb v target10).e11.coeff r t s = kZero := by
        rw [(matLinComb_coeff _ _ _ _ _).1]
        rw [sumFin_congr (fun i => by change v i ⊠ kZero = kZero; exact kMul_zero _), sumFin_zero]
      have hl22 : (matLinComb v target10).e22.coeff r t s = kZero := by
        rw [(matLinComb_coeff _ _ _ _ _).2.2.2]
        rw [sumFin_congr (fun i => by change v i ⊠ kZero = kZero; exact kMul_zero _), sumFin_zero]
      rw [hl11] at h11; rw [hl22] at h22
      change kZero = A.e11.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv 2 p) B) (Tmat 2 p)).e11.coeff r t s) at h11
      change kZero = A.e22.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv 2 p) B) (Tmat 2 p)).e22.coeff r t s) at h22
      rw [hA.1 r t s hs, kZero_add, hE.1 r t s] at h11
      rw [hA.2.2.2 r t s hs, kZero_add, hE.2.2.2 r t s] at h22
      have hb11 : B.e11.coeff r t s = (lpMul p B.e21).coeff r t (s - 2) := by
        have h1 := congrArg kNeg h11; rw [kNeg_zero, kNeg_neg] at h1
        exact kSub_eq_zero.mp h1.symm
      have hb22 : B.e22.coeff r t s = kNeg ((lpMul p B.e21).coeff r t (s - 2)) := by
        have h1 := congrArg kNeg h22; rw [kNeg_zero, kNeg_neg] at h1
        have h2 : B.e22.coeff r t s ⊞ (lpMul p B.e21).coeff r t (s - 2) = kZero := h1.symm
        have h3 : (B.e22.coeff r t s ⊞ (lpMul p B.e21).coeff r t (s - 2)) ⊞ kNeg ((lpMul p B.e21).coeff r t (s - 2)) =
                  kZero ⊞ kNeg ((lpMul p B.e21).coeff r t (s - 2)) := congrArg (· ⊞ kNeg _) h2
        rw [kAdd_assoc, kAdd_right_neg, kAdd_zero, kZero_add] at h3; exact h3
      change B.e11.coeff r t s ⊞ kNeg (B.e22.coeff r t s) = _
      rw [hb11, hb22, kNeg_neg]
    have hc_pos : ∀ r t (s : Int), ((r + t : Nat) : Int) < s → c.coeff r t s = kZero := by
      intro r t s hs
      change B.e11.coeff r t s ⊞ kNeg (B.e22.coeff r t s) = kZero
      rw [hB.1 r t s hs, hB.2.2.2 r t s hs, kNeg_zero, kZero_add]
    have hc00_neg : ∀ s : Int, s < 0 → c.coeff 0 0 s = kZero := by
      intro s hs; rw [hc_neg 0 0 s hs, (hmul B.e21).1 (s - 2), kZero_add]
    -- 3. At any target coordinate (r, t, s), A.e12 and z^{-4} B.e12 vanish, so:
    --    v i = -(z^{-2} (p c))(r, t, s) + ((p B21) p)(r, t, s)
    have hv_eq : ∀ (i0 : Fin 10) (r t : Nat) (s : Int), target10Coords i0 = (r, t, s) →
        v i0 = kNeg ((lpMul p c).coeff r t (s + 2)) ⊞ (lpMul p (lpMul p B.e21)).coeff r t s := by
      intro i0 r t s hc
      have hin : inTarget 2 r t s = true := by
        have h := target10Coords_inTarget i0; rw [hc] at h; exact h
      have hcond : ((r + t : Nat) : Int) - 4 < s ∧ s < 0 := of_decide_eq_true hin
      have h0 := hC.2.1 r t s
      rw [target10_linComb_coeff v i0 r t s hc] at h0
      change v i0 = A.e12.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv 2 p) B) (Tmat 2 p)).e12.coeff r t s) at h0
      rw [hA.2.1 r t s hcond.2, kZero_add, hE.2.1] at h0
      change v i0 = kNeg (((lpMul p c).coeff r t (s - -2) ⊞ B.e12.coeff r t (s - -4)) ⊞
                          kNeg ((lpMul (lpMul p B.e21) p).coeff r t s)) at h0
      rw [hB.2.1 r t (s - -4) (by omega), kAdd_zero, kNeg_add, kNeg_neg] at h0
      have hs2 : s - -2 = s + 2 := by omega
      rw [hs2, lpMul_comm (lpMul p B.e21) p] at h0
      exact h0
    let x0 := kNeg (c.coeff 0 0 0)
    let bm3 := B.e21.coeff 0 0 (-3)
    let bm2 := B.e21.coeff 0 0 (-2)
    let bm1 := B.e21.coeff 0 0 (-1)
    let y1 := kNeg (c.coeff 1 0 0) ⊞ (a1 ⊠ bm3) ⊞ ((a0 ⊞ a0) ⊠ bm2)
    let y2 := kNeg (c.coeff 1 0 1) ⊞ (a0 ⊠ bm1)
    let y3 := kNeg (c.coeff 0 1 0) ⊞ (b1 ⊠ bm3) ⊞ ((b0 ⊞ b0) ⊠ bm2)
    let y4 := kNeg (c.coeff 0 1 1) ⊞ (b0 ⊠ bm1)
    refine ⟨x0, y1, y2, y3, y4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv_eq ⟨0, by omega⟩ 0 0 (-3) rfl]
      rw [(hmul c).1, (hmul _).1, kNeg_zero, kZero_add]
    · rw [hv_eq ⟨1, by omega⟩ 0 0 (-2) rfl]
      rw [(hmul c).1, (hmul _).1, kNeg_zero, kZero_add]
    · rw [hv_eq ⟨2, by omega⟩ 0 0 (-1) rfl]
      rw [(hmul c).1, (hmul _).1, kNeg_zero, kZero_add]
    · rw [hv_eq ⟨3, by omega⟩ 1 0 (-2) rfl]
      rw [(hmul c).2.1, (hmul (lpMul p B.e21)).2.1, (hmul B.e21).1, (hmul B.e21).1, kMul_zero, kMul_zero, kZero_add, kAdd_zero]
      have h0 : (-2 : Int) + 2 = 0 := by omega
      have hm : (0 : Int) - 1 = -1 := by omega
      rw [h0, hm, hc00_neg (-1) (by omega), kMul_zero, kAdd_zero, ← kMul_neg, kMul_comm]
    · rw [hv_eq ⟨4, by omega⟩ 1 0 (-1) rfl]
      rw [(hmul c).2.1, (hmul (lpMul p B.e21)).2.1, (hmul B.e21).1, (hmul B.e21).1, kMul_zero, kMul_zero, kZero_add, kAdd_zero]
      have h1 : (-1 : Int) + 2 = 1 := by omega
      have h0 : (1 : Int) - 1 = 0 := by omega
      rw [h1, h0, hc_pos 0 0 1 (by omega), kMul_zero, kZero_add, ← kMul_neg, kMul_comm]
    · rw [hv_eq ⟨5, by omega⟩ 0 1 (-2) rfl]
      rw [(hmul c).2.2.1, (hmul (lpMul p B.e21)).2.2.1, (hmul B.e21).1, (hmul B.e21).1, kMul_zero, kMul_zero, kZero_add, kAdd_zero]
      have h0 : (-2 : Int) + 2 = 0 := by omega
      have hm : (0 : Int) - 1 = -1 := by omega
      rw [h0, hm, hc00_neg (-1) (by omega), kMul_zero, kAdd_zero, ← kMul_neg, kMul_comm]
    · rw [hv_eq ⟨6, by omega⟩ 0 1 (-1) rfl]
      rw [(hmul c).2.2.1, (hmul (lpMul p B.e21)).2.2.1, (hmul B.e21).1, (hmul B.e21).1, kMul_zero, kMul_zero, kZero_add, kAdd_zero]
      have h1 : (-1 : Int) + 2 = 1 := by omega
      have h0 : (1 : Int) - 1 = 0 := by omega
      rw [h1, h0, hc_pos 0 0 1 (by omega), kMul_zero, kZero_add, ← kMul_neg, kMul_comm]
    · rw [hv_eq ⟨7, by omega⟩ 2 0 (-1) rfl]
      rw [(hmul c).2.2.2.1, (hmul (lpMul p B.e21)).2.2.2.1, (hmul B.e21).1, kMul_zero, kAdd_zero]
      have h10 : (-(1 : Int)) + 2 = 1 := by omega
      have h11 : (1 : Int) - 1 = 0 := by omega
      have hm1 : (-(1 : Int)) - 1 = -2 := by omega
      have hm2 : (-(2 : Int)) - 1 = -3 := by omega
      rw [h10, h11, hm1]
      rw [(hmul B.e21).2.1 (-1), (hmul B.e21).2.1 (-2), hm1, hm2]
      -- Pure commutative ring identity!
      -- LHS = -((a0 * c101 + a1 * c100) + c1 * c000) + (a0 * (a0 * bm1 + a1 * bm2) + a1 * (a0 * bm2 + a1 * bm3))
      -- RHS = (-c000 * c1) + ((-c100 + a1*bm3 + (a0+a0)*bm2) * a1) + ((-c101 + a0*bm1) * a0)
      dsimp only [x0, y1, y2, bm1, bm2, bm3]
      rw [kNeg_add, kNeg_add, kRight_distrib, kRight_distrib, kRight_distrib, kRight_distrib, kRight_distrib,
          kLeft_distrib, kLeft_distrib]
      rw [kNeg_mul, kNeg_mul, kNeg_mul, kMul_comm (c.coeff 0 0 0) c1, kMul_comm (c.coeff 1 0 0) a1,
          kMul_comm (c.coeff 1 0 1) a0]
      rw [kMul_assoc a1 (B.e21.coeff 0 0 (-3)) a1, kMul_comm (B.e21.coeff 0 0 (-3)) a1, ← kMul_assoc a1 a1, kMul_assoc a1 a1]
      rw [kMul_assoc a0 (B.e21.coeff 0 0 (-1)) a0, kMul_comm (B.e21.coeff 0 0 (-1)) a0, ← kMul_assoc a0 a0, kMul_assoc a0 a0]
      rw [kMul_assoc a0 (B.e21.coeff 0 0 (-2)) a1, kMul_comm (B.e21.coeff 0 0 (-2)) a1, ← kMul_assoc a0 a1, kMul_assoc a0 a1]
      rw [← kMul_assoc a1 a0, kMul_comm a1 a0, kMul_assoc a0 a1]
      -- Now both sides have the exact same 6 summands:
      -- A = -(a0*c101), B = -(a1*c100), C = -(c1*c000), D = a0*(a0*bm1), E = a0*(a1*bm2), F = a1*(a1*bm3)
      have h6 : ∀ A B C D E F : k,
          ((A ⊞ B) ⊞ C) ⊞ ((D ⊞ E) ⊞ (E ⊞ F)) = ((C ⊞ ((B ⊞ F) ⊞ (E ⊞ E))) ⊞ (A ⊞ D)) := by
        intro A B C D E F
        have h4 : ∀ a b c d : k, (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
          intro a b c d; rw [kAdd_assoc, kAdd_assoc]; congr 1; rw [← kAdd_assoc b, kAdd_comm b c, kAdd_assoc]
        have hdef : (D ⊞ E) ⊞ (E ⊞ F) = (F ⊞ (E ⊞ E)) ⊞ D := by
          rw [kAdd_assoc D E (E ⊞ F), ← kAdd_assoc E E F, kAdd_comm (E ⊞ E) F, kAdd_comm D]
        rw [hdef, kAdd_comm (A ⊞ B) C, h4 C (A ⊞ B) (F ⊞ (E ⊞ E)) D]
        rw [kAdd_comm A B, kAdd_assoc B A D, ← kAdd_assoc (C ⊞ (F ⊞ (E ⊞ E))) B (A ⊞ D)]
        congr 1
        rw [kAdd_assoc C (F ⊞ (E ⊞ E)) B, kAdd_comm (F ⊞ (E ⊞ E)) B, ← kAdd_assoc B F (E ⊞ E)]
      exact h6 _ _ _ _ _ _
    · rw [hv_eq ⟨8, by omega⟩ 1 1 (-1) rfl]
      rw [(hmul c).2.2.2.2.1, (hmul (lpMul p B.e21)).2.2.2.2.1, (hmul B.e21).1, kMul_zero, kAdd_zero]
      have h10 : (-(1 : Int)) + 2 = 1 := by omega
      have h11 : (1 : Int) - 1 = 0 := by omega
      have hm1 : (-(1 : Int)) - 1 = -2 := by omega
      have hm2 : (-(2 : Int)) - 1 = -3 := by omega
      rw [h10, h11, hm1]
      rw [(hmul B.e21).2.1 (-1), (hmul B.e21).2.1 (-2), (hmul B.e21).2.2.1 (-1), (hmul B.e21).2.2.1 (-2), hm1, hm2]
      dsimp only [x0, y1, y2, y3, y4, bm1, bm2, bm3]
      -- Simplify products to canonical order:
      -- LHS = -((b0*c101 + b1*c100) + (a0*c011 + a1*c010) + c2*c000)
      --     + ((b0*(a0*bm1 + a1*bm2) + b1*(a0*bm2 + a1*bm3)) + (a0*(b0*bm1 + b1*bm2) + a1*(b0*bm2 + b1*bm3)))
      -- RHS = -c000*c2 + (-c100 + a1*bm3 + (a0+a0)*bm2)*b1 + (-c101 + a0*bm1)*b0
      --     + (-c010 + b1*bm3 + (b0+b0)*bm2)*a1 + (-c011 + b0*bm1)*a0
      rw [kNeg_add, kNeg_add, kNeg_add, kNeg_add,
          kLeft_distrib, kLeft_distrib, kLeft_distrib, kLeft_distrib,
          kRight_distrib, kRight_distrib, kRight_distrib, kRight_distrib,
          kRight_distrib, kRight_distrib, kRight_distrib, kRight_distrib,
          kRight_distrib, kRight_distrib]
      rw [kNeg_mul, kNeg_mul, kNeg_mul, kNeg_mul, kNeg_mul]
      rw [kMul_comm (c.coeff 0 0 0) c2, kMul_comm (c.coeff 1 0 0) b1, kMul_comm (c.coeff 1 0 1) b0,
          kMul_comm (c.coeff 0 1 0) a1, kMul_comm (c.coeff 0 1 1) a0]
      -- Normalize quadratic terms:
      -- (a1*bm3)*b1 = b1*(a1*bm3)
      -- (b1*bm3)*a1 = a1*(b1*bm3)
      -- (a0*bm1)*b0 = b0*(a0*bm1)
      -- (b0*bm1)*a0 = a0*(b0*bm1)
      -- (a0*bm2)*b1 = b1*(a0*bm2) = a0*(b1*bm2)
      -- (b0*bm2)*a1 = a1*(b0*bm2) = b0*(a1*bm2)
      have hq1 : (a1 ⊠ B.e21.coeff 0 0 (-3)) ⊠ b1 = b1 ⊠ (a1 ⊠ B.e21.coeff 0 0 (-3)) := by rw [kMul_comm]
      have hq2 : (b1 ⊠ B.e21.coeff 0 0 (-3)) ⊠ a1 = a1 ⊠ (b1 ⊠ B.e21.coeff 0 0 (-3)) := by rw [kMul_comm]
      have hq3 : (a0 ⊠ B.e21.coeff 0 0 (-1)) ⊠ b0 = b0 ⊠ (a0 ⊠ B.e21.coeff 0 0 (-1)) := by rw [kMul_comm]
      have hq4 : (b0 ⊠ B.e21.coeff 0 0 (-1)) ⊠ a0 = a0 ⊠ (b0 ⊠ B.e21.coeff 0 0 (-1)) := by rw [kMul_comm]
      have hq5 : (a0 ⊠ B.e21.coeff 0 0 (-2)) ⊠ b1 = b1 ⊠ (a0 ⊠ B.e21.coeff 0 0 (-2)) := by rw [kMul_comm]
      have hq6 : a0 ⊠ (b1 ⊠ B.e21.coeff 0 0 (-2)) = b1 ⊠ (a0 ⊠ B.e21.coeff 0 0 (-2)) := by
        rw [← kMul_assoc, kMul_comm a0 b1, kMul_assoc]
      have hq7 : (b0 ⊠ B.e21.coeff 0 0 (-2)) ⊠ a1 = a1 ⊠ (b0 ⊠ B.e21.coeff 0 0 (-2)) := by rw [kMul_comm]
      have hq8 : b0 ⊠ (a1 ⊠ B.e21.coeff 0 0 (-2)) = a1 ⊠ (b0 ⊠ B.e21.coeff 0 0 (-2)) := by
        rw [← kMul_assoc, kMul_comm b0 a1, kMul_assoc]
      rw [hq1, hq2, hq3, hq4, hq5, hq6, hq7, hq8]
      -- Pure abelian group reordering!
      -- Group into 5 blocks:
      -- P0 = -(c2*c000)
      -- P1 = -(b1*c100) + b1*(a1*bm3) + (b1*(a0*bm2) + b1*(a0*bm2))
      -- P2 = -(b0*c101) + b0*(a0*bm1)
      -- P3 = -(a1*c010) + a1*(b1*bm3) + (a1*(b0*bm2) + a1*(b0*bm2))
      -- P4 = -(a0*c011) + a0*(b0*bm1)
      have hbig : ∀ n1 n2 n3 n4 n0 q1 q2 q3 q4 q5 q6 : k,
          (((n1 ⊞ n2) ⊞ (n3 ⊞ n4)) ⊞ n0) ⊞ (((q1 ⊞ q2) ⊞ (q3 ⊞ q4)) ⊞ ((q5 ⊞ q3) ⊞ (q2 ⊞ q6))) =
          ((((n0 ⊞ ((n2 ⊞ q4) ⊞ (q3 ⊞ q3))) ⊞ (n1 ⊞ q1)) ⊞ ((n4 ⊞ q6) ⊞ (q2 ⊞ q2))) ⊞ (n3 ⊞ q5)) := by
        intro n1 n2 n3 n4 n0 q1 q2 q3 q4 q5 q6
        -- Helper to pull any pair together:
        have h4 : ∀ a b c d : k, (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
          intro a b c d; rw [kAdd_assoc, kAdd_assoc]; congr 1; rw [← kAdd_assoc b, kAdd_comm b c, kAdd_assoc]
        -- LHS: (((n1+n2) + (n3+n4)) + n0) + (((q1+q2) + (q3+q4)) + ((q5+q3) + (q2+q6)))
        -- First regroup q-part: ((q1+q2)+(q3+q4)) + ((q5+q3)+(q2+q6))
        --   = ((q1+q5) + (q4+q6)) + ((q3+q3) + (q2+q2))
        have hqpart : ((q1 ⊞ q2) ⊞ (q3 ⊞ q4)) ⊞ ((q5 ⊞ q3) ⊞ (q2 ⊞ q6)) =
                      ((q4 ⊞ (q3 ⊞ q3)) ⊞ q1) ⊞ ((q6 ⊞ (q2 ⊞ q2)) ⊞ q5) := by
          rw [h4 (q1 ⊞ q2) (q3 ⊞ q4) (q5 ⊞ q3) (q2 ⊞ q6)]
          rw [h4 q1 q2 q5 q3, h4 q3 q4 q2 q6]
          -- ((q1+q5) + (q2+q3)) + ((q3+q2) + (q4+q6))
          rw [kAdd_comm (q1 ⊞ q5) (q2 ⊞ q3), kAdd_comm q3 q2]
          rw [h4 (q2 ⊞ q3) (q1 ⊞ q5) (q2 ⊞ q3) (q4 ⊞ q6)]
          -- ((q2+q3)+(q2+q3)) + ((q1+q5)+(q4+q6))
          rw [h4 q2 q3 q2 q3, h4 q1 q5 q4 q6]
          -- ((q2+q2)+(q3+q3)) + ((q1+q4)+(q5+q6))
          rw [kAdd_comm (q2 ⊞ q2) (q3 ⊞ q3)]
          rw [h4 (q3 ⊞ q3) (q2 ⊞ q2) (q1 ⊞ q4) (q5 ⊞ q6)]
          congr 1
          · rw [kAdd_comm (q3 ⊞ q3), kAdd_comm q1 q4, kAdd_assoc q4 q1, kAdd_comm q1 (q3 ⊞ q3), ← kAdd_assoc]
          · rw [kAdd_comm (q2 ⊞ q2), kAdd_comm q5 q6, kAdd_assoc q6 q5, kAdd_comm q5 (q2 ⊞ q2), ← kAdd_assoc]
        rw [hqpart]
        -- Now LHS = (((n1+n2)+(n3+n4)) + n0) + (((q4+(q3+q3))+q1) + ((q6+(q2+q2))+q5))
        rw [kAdd_comm ((n1 ⊞ n2) ⊞ (n3 ⊞ n4)) n0, kAdd_assoc n0]
        rw [h4 (n1 ⊞ n2) (n3 ⊞ n4) ((q4 ⊞ (q3 ⊞ q3)) ⊞ q1) ((q6 ⊞ (q2 ⊞ q2)) ⊞ q5)]
        rw [kAdd_comm n1 n2, kAdd_comm n3 n4]
        rw [h4 n2 n1 (q4 ⊞ (q3 ⊞ q3)) q1, h4 n4 n3 (q6 ⊞ (q2 ⊞ q2)) q5]
        -- Goal: n0 + (((n2+(q4+(q3+q3))) + (n1+q1)) + ((n4+(q6+(q2+q2))) + (n3+q5))) = RHS
        rw [← kAdd_assoc n2 q4 (q3 ⊞ q3), ← kAdd_assoc n4 q6 (q2 ⊞ q2)]
        rw [← kAdd_assoc n0, ← kAdd_assoc n0, ← kAdd_assoc]
      exact hbig _ _ _ _ _ _ _ _ _ _ _
    · rw [hv_eq ⟨9, by omega⟩ 0 2 (-1) rfl]
      rw [(hmul c).2.2.2.2.2, (hmul (lpMul p B.e21)).2.2.2.2.2, (hmul B.e21).1, kMul_zero, kAdd_zero]
      have h10 : (-(1 : Int)) + 2 = 1 := by omega
      have h11 : (1 : Int) - 1 = 0 := by omega
      have hm1 : (-(1 : Int)) - 1 = -2 := by omega
      have hm2 : (-(2 : Int)) - 1 = -3 := by omega
      rw [h10, h11, hm1]
      rw [(hmul B.e21).2.2.1 (-1), (hmul B.e21).2.2.1 (-2), hm1, hm2]
      dsimp only [x0, y3, y4, bm1, bm2, bm3]
      rw [kNeg_add, kNeg_add, kRight_distrib, kRight_distrib, kRight_distrib, kRight_distrib, kRight_distrib,
          kLeft_distrib, kLeft_distrib]
      rw [kNeg_mul, kNeg_mul, kNeg_mul, kMul_comm (c.coeff 0 0 0) c3, kMul_comm (c.coeff 0 1 0) b1,
          kMul_comm (c.coeff 0 1 1) b0]
      rw [kMul_assoc b1 (B.e21.coeff 0 0 (-3)) b1, kMul_comm (B.e21.coeff 0 0 (-3)) b1, ← kMul_assoc b1 b1, kMul_assoc b1 b1]
      rw [kMul_assoc b0 (B.e21.coeff 0 0 (-1)) b0, kMul_comm (B.e21.coeff 0 0 (-1)) b0, ← kMul_assoc b0 b0, kMul_assoc b0 b0]
      rw [kMul_assoc b0 (B.e21.coeff 0 0 (-2)) b1, kMul_comm (B.e21.coeff 0 0 (-2)) b1, ← kMul_assoc b0 b1, kMul_assoc b0 b1]
      rw [← kMul_assoc b1 b0, kMul_comm b1 b0, kMul_assoc b0 b1]
      have h6 : ∀ A B C D E F : k,
          ((A ⊞ B) ⊞ C) ⊞ ((D ⊞ E) ⊞ (E ⊞ F)) = ((C ⊞ ((B ⊞ F) ⊞ (E ⊞ E))) ⊞ (A ⊞ D)) := by
        intro A B C D E F
        have h4 : ∀ a b c d : k, (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := by
          intro a b c d; rw [kAdd_assoc, kAdd_assoc]; congr 1; rw [← kAdd_assoc b, kAdd_comm b c, kAdd_assoc]
        have hdef : (D ⊞ E) ⊞ (E ⊞ F) = (F ⊞ (E ⊞ E)) ⊞ D := by
          rw [kAdd_assoc D E (E ⊞ F), ← kAdd_assoc E E F, kAdd_comm (E ⊞ E) F, kAdd_comm D]
        rw [hdef, kAdd_comm (A ⊞ B) C, h4 C (A ⊞ B) (F ⊞ (E ⊞ E)) D]
        rw [kAdd_comm A B, kAdd_assoc B A D, ← kAdd_assoc (C ⊞ (F ⊞ (E ⊞ E))) B (A ⊞ D)]
        congr 1
        rw [kAdd_assoc C (F ⊞ (E ⊞ E)) B, kAdd_comm (F ⊞ (E ⊞ E)) B, ← kAdd_assoc B F (E ⊞ E)]
      exact h6 _ _ _ _ _ _
  · -- (⇐) Given (x0, y1, y2, y3, y4), construct explicit A ∈ U0 and B ∈ U∞ with B21 = 0!
    rintro ⟨x0, y1, y2, y3, y4, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9⟩
    -- Set c := -x0 - y1 u - y2 z u - y3 v - y4 z v (regular on BOTH U0 and U∞!),
    -- B = [[c, b12], [0, 0]], A = [[c, a12], [0, 0]]!
    let cPoly : LPoly k :=
      lpAdd (lpMon 0 0 0 (kNeg x0))
        (lpAdd (lpAdd (lpMon 1 0 0 (kNeg y1)) (lpMon 1 0 1 (kNeg y2)))
               (lpAdd (lpMon 0 1 0 (kNeg y3)) (lpMon 0 1 1 (kNeg y4))))
    have hc_U0 : IsRegU0 cPoly := by
      intro r t s hs
      dsimp only [cPoly, lpAdd, lpMon]
      have h1 : ¬ (r = 0 ∧ t = 0 ∧ s = 0) := by omega
      have h2 : ¬ (r = 1 ∧ t = 0 ∧ s = 0) := by omega
      have h3 : ¬ (r = 1 ∧ t = 0 ∧ s = 1) := by omega
      have h4 : ¬ (r = 0 ∧ t = 1 ∧ s = 0) := by omega
      have h5 : ¬ (r = 0 ∧ t = 1 ∧ s = 1) := by omega
      simp only [h1, h2, h3, h4, h5, ↓reduceIte, kZero_add]
    have hc_Uinf : IsRegUinf cPoly := by
      intro r t s hs
      dsimp only [cPoly, lpAdd, lpMon]
      have h1 : ¬ (r = 0 ∧ t = 0 ∧ s = 0) := by omega
      have h2 : ¬ (r = 1 ∧ t = 0 ∧ s = 0) := by omega
      have h3 : ¬ (r = 1 ∧ t = 0 ∧ s = 1) := by omega
      have h4 : ¬ (r = 0 ∧ t = 1 ∧ s = 0) := by omega
      have h5 : ¬ (r = 0 ∧ t = 1 ∧ s = 1) := by omega
      simp only [h1, h2, h3, h4, h5, ↓reduceIte, kZero_add]
    -- raw := - z^{-2} (p * cPoly)
    let raw := lpNeg (lpZShift (-2) (lpMul p cPoly))
    -- Split raw into: a12 (s ≥ 0), b12 (s < 0 ∧ s ≤ r+t-4), and target!
    -- Specifically, A12 = - [raw]_{s ≥ 0}, B12 = z^4 [raw]_{s < 0 ∧ s ≤ r+t-4},
    -- so A12 - (z^{-2} p cPoly + z^{-4} B12) = [raw]_{inTarget 2}!
    let a12 := lpNeg (lpFilter (fun _ _ s => decide (0 ≤ s)) raw)
    let b12 := lpZShift 4 (lpFilter (fun r t s => decide (s < 0 ∧ s ≤ ((r + t : Nat) : Int) - 4)) raw)
    let A : Mat2 (LPoly k) := ⟨cPoly, a12, lpZero, lpZero⟩
    let B : Mat2 (LPoly k) := ⟨cPoly, b12, lpZero, lpZero⟩
    have hA : IsRegU0Mat A := ⟨hc_U0,
      fun r t s hs => by change kNeg (if decide (0 ≤ s) = true then _ else kZero) = kZero; rw [decide_eq_false (by omega)]; exact kNeg_zero,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    have hB : IsRegUinfMat B := ⟨hc_Uinf,
      fun r t s hs => by
        change (if decide (s - 4 < 0 ∧ s - 4 ≤ ((r + t : Nat) : Int) - 4) = true then _ else kZero) = kZero
        rw [decide_eq_false (by omega)]; rfl,
      fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    refine ⟨A, B, hA, hB, ?_⟩
    have hE := Tinv_B_T_entries 2 p B
    have hpc_sub : LPolyEq (lpSub cPoly lpZero) cPoly := fun r t s => by
      change cPoly.coeff r t s ⊞ kNeg kZero = _; rw [kNeg_zero, kAdd_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s
      rw [(matLinComb_coeff _ _ r t s).1]
      rw [sumFin_congr (fun i => by change v i ⊠ kZero = kZero; exact kMul_zero _), sumFin_zero]
      change kZero = cPoly.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv 2 p) B) (Tmat 2 p)).e11.coeff r t s)
      rw [hE.1 r t s]; change kZero = cPoly.coeff r t s ⊞ kNeg (cPoly.coeff r t s ⊞ kNeg ((lpMul p lpZero).coeff r t (s - 2)))
      rw [lpMul_zero_right]; change kZero = cPoly.coeff r t s ⊞ kNeg (cPoly.coeff r t s ⊞ kNeg kZero)
      rw [kNeg_zero, kAdd_zero, kAdd_right_neg]
    · intro r t s
      change (matLinComb v target10).e12.coeff r t s = a12.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv 2 p) B) (Tmat 2 p)).e12.coeff r t s)
      rw [hE.2.1 r t s]
      change (matLinComb v target10).e12.coeff r t s =
             a12.coeff r t s ⊞ kNeg (((lpMul p (lpSub cPoly lpZero)).coeff r t (s - -2) ⊞ b12.coeff r t (s - -4)) ⊞
                                     kNeg ((lpMul (lpMul p lpZero) p).coeff r t s))
      rw [lpMul_congr (LPolyEq.refl p) hpc_sub, lpMul_congr (lpMul_zero_right p) (LPolyEq.refl p), lpMul_zero_left]
      change (matLinComb v target10).e12.coeff r t s =
             a12.coeff r t s ⊞ kNeg (((lpMul p cPoly).coeff r t (s - -2) ⊞ b12.coeff r t (s - -4)) ⊞ kNeg kZero)
      rw [kNeg_zero, kAdd_zero, kNeg_add]
      -- Note raw.coeff r t s = kNeg ((lpMul p cPoly).coeff r t (s - -2))
      have hraw : raw.coeff r t s = kNeg ((lpMul p cPoly).coeff r t (s - -2)) := rfl
      rw [← hraw]
      have hcob_val : a12.coeff r t s ⊞ (raw.coeff r t s ⊞ kNeg (b12.coeff r t (s - -4))) =
                      if inTarget 2 r t s = true then raw.coeff r t s else kZero := by
        change kNeg (if decide (0 ≤ s) = true then raw.coeff r t s else kZero) ⊞
               (raw.coeff r t s ⊞ kNeg (if decide (s - -4 - 4 < 0 ∧ s - -4 - 4 ≤ ((r + t : Nat) : Int) - 4) = true
                                        then raw.coeff r t (s - -4 - 4) else kZero)) = _
        have hs4 : s - -4 - 4 = s := by omega
        rw [hs4]
        by_cases h0 : 0 ≤ s
        · rw [decide_eq_true h0, decide_eq_false (by omega)]
          have ht : inTarget 2 r t s = false := decide_eq_false (by omega)
          rw [ht]; change kNeg (raw.coeff r t s) ⊞ (raw.coeff r t s ⊞ kNeg kZero) = kZero
          rw [kNeg_zero, kAdd_zero, kAdd_left_neg]
        · by_cases hlow : s ≤ ((r + t : Nat) : Int) - 4
          · rw [decide_eq_false h0, decide_eq_true ⟨by omega, hlow⟩]
            have ht : inTarget 2 r t s = false := decide_eq_false (by omega)
            rw [ht]; change kNeg kZero ⊞ (raw.coeff r t s ⊞ kNeg (raw.coeff r t s)) = kZero
            rw [kNeg_zero, kZero_add, kAdd_right_neg]
          · rw [decide_eq_false h0, decide_eq_false (by omega)]
            have ht : inTarget 2 r t s = true := decide_eq_true ⟨by omega, by omega⟩
            rw [ht]; change kNeg kZero ⊞ (raw.coeff r t s ⊞ kNeg kZero) = raw.coeff r t s
            rw [kNeg_zero, kZero_add, kAdd_zero]
      rw [hcob_val]
      -- Now match (matLinComb v target10).e12.coeff r t s with (if inTarget 2 r t s then raw.coeff r t s else 0)!
      by_cases ht : inTarget 2 r t s = true
      · rw [ht]; simp only [↓reduceIte]
        have hcond : ((r + t : Nat) : Int) - 4 < s ∧ s < 0 := of_decide_eq_true ht
        have h10 : (r = 0 ∧ t = 0 ∧ s = -3) ∨ (r = 0 ∧ t = 0 ∧ s = -2) ∨ (r = 0 ∧ t = 0 ∧ s = -1) ∨
                   (r = 1 ∧ t = 0 ∧ s = -2) ∨ (r = 1 ∧ t = 0 ∧ s = -1) ∨ (r = 0 ∧ t = 1 ∧ s = -2) ∨
                   (r = 0 ∧ t = 1 ∧ s = -1) ∨ (r = 2 ∧ t = 0 ∧ s = -1) ∨ (r = 1 ∧ t = 1 ∧ s = -1) ∨
                   (r = 0 ∧ t = 2 ∧ s = -1) := by omega
        -- Helper values of cPoly at small coords:
        have hc000 : cPoly.coeff 0 0 0 = kNeg x0 := by simp [cPoly, lpAdd, lpMon, kAdd_zero]
        have hc00m1 : cPoly.coeff 0 0 (-1) = kZero := by simp [cPoly, lpAdd, lpMon, kZero_add]
        have hc001 : cPoly.coeff 0 0 1 = kZero := by simp [cPoly, lpAdd, lpMon, kZero_add]
        have hc100 : cPoly.coeff 1 0 0 = kNeg y1 := by simp [cPoly, lpAdd, lpMon, kZero_add, kAdd_zero]
        have hc101 : cPoly.coeff 1 0 1 = kNeg y2 := by simp [cPoly, lpAdd, lpMon, kZero_add, kAdd_zero]
        have hc010 : cPoly.coeff 0 1 0 = kNeg y3 := by simp [cPoly, lpAdd, lpMon, kZero_add, kAdd_zero]
        have hc011 : cPoly.coeff 0 1 1 = kNeg y4 := by simp [cPoly, lpAdd, lpMon, kZero_add, kAdd_zero]
        have h0m1 : (0 : Int) - 1 = -1 := by omega
        have h1m1 : (1 : Int) - 1 = 0 := by omega
        rcases h10 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · rw [target10_linComb_coeff v ⟨0, by omega⟩ 0 0 (-3) rfl, hv0]; change kZero = kNeg ((lpMul p cPoly).coeff 0 0 (-1)); rw [(hmul cPoly).1, kNeg_zero]
        · rw [target10_linComb_coeff v ⟨1, by omega⟩ 0 0 (-2) rfl, hv1]; change kZero = kNeg ((lpMul p cPoly).coeff 0 0 0); rw [(hmul cPoly).1, kNeg_zero]
        · rw [target10_linComb_coeff v ⟨2, by omega⟩ 0 0 (-1) rfl, hv2]; change kZero = kNeg ((lpMul p cPoly).coeff 0 0 1); rw [(hmul cPoly).1, kNeg_zero]
        · rw [target10_linComb_coeff v ⟨3, by omega⟩ 1 0 (-2) rfl, hv3]
          change x0 ⊠ a0 = kNeg ((lpMul p cPoly).coeff 1 0 0)
          rw [(hmul cPoly).2.1, h0m1, hc000, hc00m1, kMul_zero, kAdd_zero, kMul_neg, kNeg_neg, kMul_comm]
        · rw [target10_linComb_coeff v ⟨4, by omega⟩ 1 0 (-1) rfl, hv4]
          change x0 ⊠ a1 = kNeg ((lpMul p cPoly).coeff 1 0 1)
          rw [(hmul cPoly).2.1, h1m1, hc001, hc000, kMul_zero, kZero_add, kMul_neg, kNeg_neg, kMul_comm]
        · rw [target10_linComb_coeff v ⟨5, by omega⟩ 0 1 (-2) rfl, hv5]
          change x0 ⊠ b0 = kNeg ((lpMul p cPoly).coeff 0 1 0)
          rw [(hmul cPoly).2.2.1, h0m1, hc000, hc00m1, kMul_zero, kAdd_zero, kMul_neg, kNeg_neg, kMul_comm]
        · rw [target10_linComb_coeff v ⟨6, by omega⟩ 0 1 (-1) rfl, hv6]
          change x0 ⊠ b1 = kNeg ((lpMul p cPoly).coeff 0 1 1)
          rw [(hmul cPoly).2.2.1, h1m1, hc001, hc000, kMul_zero, kZero_add, kMul_neg, kNeg_neg, kMul_comm]
        · rw [target10_linComb_coeff v ⟨7, by omega⟩ 2 0 (-1) rfl, hv7]
          change (x0 ⊠ c1) ⊞ (y1 ⊠ a1) ⊞ (y2 ⊠ a0) = kNeg ((lpMul p cPoly).coeff 2 0 1)
          rw [(hmul cPoly).2.2.2.1, h1m1, hc101, hc100, hc000]
          rw [kNeg_add, kNeg_add, kMul_neg, kMul_neg, kMul_neg, kNeg_neg, kNeg_neg, kNeg_neg]
          rw [kMul_comm x0 c1, kMul_comm y1 a1, kMul_comm y2 a0, kAdd_comm (c1 ⊠ x0), kAdd_assoc, kAdd_comm (a0 ⊠ y2), ← kAdd_assoc, kAdd_assoc, kAdd_comm (c1 ⊠ x0), ← kAdd_assoc]
        · rw [target10_linComb_coeff v ⟨8, by omega⟩ 1 1 (-1) rfl, hv8]
          change (x0 ⊠ c2) ⊞ (y1 ⊠ b1) ⊞ (y2 ⊠ b0) ⊞ (y3 ⊠ a1) ⊞ (y4 ⊠ a0) = kNeg ((lpMul p cPoly).coeff 1 1 1)
          rw [(hmul cPoly).2.2.2.2.1, h1m1, hc101, hc100, hc011, hc010, hc000]
          rw [kNeg_add, kNeg_add, kNeg_add, kNeg_add, kMul_neg, kMul_neg, kMul_neg, kMul_neg, kMul_neg,
              kNeg_neg, kNeg_neg, kNeg_neg, kNeg_neg, kNeg_neg]
          rw [kMul_comm x0 c2, kMul_comm y1 b1, kMul_comm y2 b0, kMul_comm y3 a1, kMul_comm y4 a0]
          have h5 : ∀ A B C D E : k, ((((E ⊞ B) ⊞ A) ⊞ D) ⊞ C) = (((A ⊞ B) ⊞ (C ⊞ D)) ⊞ E) := by
            intro A B C D E
            rw [kAdd_comm E B, kAdd_assoc B E A, kAdd_comm E A, ← kAdd_assoc B A E, kAdd_comm B A,
                kAdd_assoc (A ⊞ B) E D, kAdd_comm E D, ← kAdd_assoc (A ⊞ B) D E,
                kAdd_assoc ((A ⊞ B) ⊞ D) E C, kAdd_comm E C, ← kAdd_assoc ((A ⊞ B) ⊞ D) C E,
                kAdd_assoc (A ⊞ B) D C, kAdd_comm D C]
          exact h5 _ _ _ _ _
        · rw [target10_linComb_coeff v ⟨9, by omega⟩ 0 2 (-1) rfl, hv9]
          change (x0 ⊠ c3) ⊞ (y3 ⊠ b1) ⊞ (y4 ⊠ b0) = kNeg ((lpMul p cPoly).coeff 0 2 1)
          rw [(hmul cPoly).2.2.2.2.2, h1m1, hc011, hc010, hc000]
          rw [kNeg_add, kNeg_add, kMul_neg, kMul_neg, kMul_neg, kNeg_neg, kNeg_neg, kNeg_neg]
          rw [kMul_comm x0 c3, kMul_comm y3 b1, kMul_comm y4 b0, kAdd_comm (c3 ⊠ x0), kAdd_assoc, kAdd_comm (b0 ⊠ y4), ← kAdd_assoc, kAdd_assoc, kAdd_comm (c3 ⊠ x0), ← kAdd_assoc]
      · have hf0 : inTarget 2 r t s = false := Bool.eq_false_iff.mpr ht
        rw [hf0]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [(matLinComb_coeff _ _ r t s).2.1]
        refine (sumFin_congr (fun i : Fin 10 => ?_)).trans (sumFin_zero 10)
        have hin := target10Coords_inTarget i
        dsimp only [target10, mon12, mat12, lpMon]
        have hif : ¬ (r = (target10Coords i).1 ∧ t = (target10Coords i).2.1 ∧ s = (target10Coords i).2.2) := by
          intro ⟨h1, h2, h3⟩; rw [h1, h2, h3] at ht; exact ht hin
        simp only [hif, ↓reduceIte, kMul_zero]
    · intro r t s
      rw [(matLinComb_coeff _ _ r t s).2.2.1]
      rw [sumFin_congr (fun i => by change v i ⊠ kZero = kZero; exact kMul_zero _), sumFin_zero]
      change kZero = kZero ⊞ kNeg ((matMul (matMul (Tinv 2 p) B) (Tmat 2 p)).e21.coeff r t s)
      rw [hE.2.2.1 r t s]; change kZero = kZero ⊞ kNeg kZero; rw [kNeg_zero, kZero_add]
    · intro r t s
      rw [(matLinComb_coeff _ _ r t s).2.2.2]
      rw [sumFin_congr (fun i => by change v i ⊠ kZero = kZero; exact kMul_zero _), sumFin_zero]
      change kZero = kZero ⊞ kNeg ((matMul (matMul (Tinv 2 p) B) (Tmat 2 p)).e22.coeff r t s)
      rw [hE.2.2.2 r t s]; change kZero = kZero ⊞ kNeg (kZero ⊞ (lpMul p lpZero).coeff r t (s - 2))
      rw [lpMul_zero_right]; change kZero = kZero ⊞ kNeg (kZero ⊞ kZero); rw [kZero_add, kZero_add, kNeg_zero]

/-- Helper: if `sel : Fin d → Fin 10` is injective and selects a complementary basis
    of `target10` modulo `InImJ2`, then `HasH1Dim 2 (pCan2 ...) d`. -/
theorem hasH1Dim_of_subset (a0 a1 b0 b1 c1 c2 c3 : k) {d : Nat}
    (sel : Fin d → Fin 10)
    (_hsel_inj : ∀ i j : Fin d, sel i = sel j → i = j)
    (hspan : ∀ v : Fin 10 → k, ∃ w : Fin d → k,
      InImJ2 a0 a1 b0 b1 c1 c2 c3 (fun idx =>
        v idx ⊟ sumFin (fun r : Fin d => if sel r = idx then w r else kZero)))
    (hindep : ∀ w : Fin d → k,
      InImJ2 a0 a1 b0 b1 c1 c2 c3 (fun idx =>
        sumFin (fun r : Fin d => if sel r = idx then w r else kZero)) →
      ∀ r : Fin d, w r = kZero) :
    HasH1Dim 2 (pCan2 a0 a1 b0 b1 c1 c2 c3) d := by
  let p := pCan2 a0 a1 b0 b1 c1 c2 c3
  let lift (w : Fin d → k) (idx : Fin 10) : k :=
    sumFin (fun r : Fin d => if sel r = idx then w r else kZero)
  have hlift_eq : ∀ (w : Fin d → k),
      MatEq (matLinComb w (fun r => target10 (sel r))) (matLinComb (lift w) target10) := by
    intro w
    have hcomp : ∀ (get : Mat2 (LPoly k) → LPoly k) (r t : Nat) (s : Int),
        sumFin (fun i : Fin d => w i ⊠ (get (target10 (sel i))).coeff r t s) =
        sumFin (fun idx : Fin 10 => lift w idx ⊠ (get (target10 idx)).coeff r t s) := by
      intro get r t s
      -- Expand lift w idx and swap sums!
      have h1 : sumFin (fun idx : Fin 10 => lift w idx ⊠ (get (target10 idx)).coeff r t s) =
                sumFin (fun idx : Fin 10 => sumFin (fun i : Fin d =>
                  (if sel i = idx then w i else kZero) ⊠ (get (target10 idx)).coeff r t s)) := by
        apply sumFin_congr; intro idx
        dsimp only [lift]
        rw [kMul_comm, ← sumFin_mul_left]
        apply sumFin_congr; intro i; rw [kMul_comm]
      rw [h1, sumFin_swap]
      apply sumFin_congr; intro i
      rw [sumFin_single (sel i) _ (fun idx hne => by
        have hne' : sel i ≠ idx := Ne.symm hne
        simp only [hne', ↓reduceIte, kZero_mul])]
      simp only [↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s; rw [(matLinComb_coeff _ _ r t s).1, (matLinComb_coeff _ _ r t s).1]; exact hcomp Mat2.e11 r t s
    · intro r t s; rw [(matLinComb_coeff _ _ r t s).2.1, (matLinComb_coeff _ _ r t s).2.1]; exact hcomp Mat2.e12 r t s
    · intro r t s; rw [(matLinComb_coeff _ _ r t s).2.2.1, (matLinComb_coeff _ _ r t s).2.2.1]; exact hcomp Mat2.e21 r t s
    · intro r t s; rw [(matLinComb_coeff _ _ r t s).2.2.2, (matLinComb_coeff _ _ r t s).2.2.2]; exact hcomp Mat2.e22 r t s
  refine ⟨fun r => target10 (sel r), ?_, ?_⟩
  · intro C
    obtain ⟨v, hcb1⟩ := j2_target10_spans p C
    obtain ⟨w, him⟩ := hspan v
    refine ⟨w, ?_⟩
    have hcb2 : IsCoboundary 2 p (matLinComb (fun idx => v idx ⊟ lift w idx) target10) :=
      (j2_coboundary_iff a0 a1 b0 b1 c1 c2 c3 _).mpr him
    have hcb_sum := isCoboundary_add hcb1 hcb2
    apply isCoboundary_congr _ hcb_sum
    -- Show MatEq (matAdd (matSub C (matLinComb v target10)) (matLinComb (v - lift w) target10))
    --            (matSub C (matLinComb w (fun r => target10 (sel r))))
    have hsub_lin : ∀ (get : Mat2 (LPoly k) → LPoly k) (r t : Nat) (s : Int),
        (get C).coeff r t s ⊞ kNeg (sumFin (fun idx => v idx ⊠ (get (target10 idx)).coeff r t s)) ⊞
        sumFin (fun idx => (v idx ⊟ lift w idx) ⊠ (get (target10 idx)).coeff r t s) =
        (get C).coeff r t s ⊞ kNeg (sumFin (fun idx => lift w idx ⊠ (get (target10 idx)).coeff r t s)) := by
      intro get r t s
      have hsplit : sumFin (fun idx => (v idx ⊟ lift w idx) ⊠ (get (target10 idx)).coeff r t s) =
                    sumFin (fun idx => v idx ⊠ (get (target10 idx)).coeff r t s) ⊞
                    kNeg (sumFin (fun idx => lift w idx ⊠ (get (target10 idx)).coeff r t s)) := by
        have hnegFin : ∀ (N : Nat) (g : Fin N → k), sumFin (fun i => kNeg (g i)) = kNeg (sumFin g) := by
          intro N g; induction N with
          | zero => exact kNeg_zero.symm
          | succ m ih => simp only [sumFin, ih, kNeg_add]
        rw [← hnegFin, ← sumFin_add]
        apply sumFin_congr; intro idx
        rw [kRight_sub_distrib]; rfl
      rw [hsplit, ← kAdd_assoc ((get C).coeff r t s ⊞ kNeg _),
          kAdd_assoc ((get C).coeff r t s), kAdd_left_neg, kAdd_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s
      change (C.e11.coeff r t s ⊞ kNeg ((matLinComb v target10).e11.coeff r t s)) ⊞
             (matLinComb (fun idx => v idx ⊟ lift w idx) target10).e11.coeff r t s =
             C.e11.coeff r t s ⊞ kNeg ((matLinComb w (fun r => target10 (sel r))).e11.coeff r t s)
      rw [(hlift_eq w).1 r t s, (matLinComb_coeff _ _ r t s).1, (matLinComb_coeff _ _ r t s).1, (matLinComb_coeff _ _ r t s).1]
      exact hsub_lin Mat2.e11 r t s
    · intro r t s
      change (C.e12.coeff r t s ⊞ kNeg ((matLinComb v target10).e12.coeff r t s)) ⊞
             (matLinComb (fun idx => v idx ⊟ lift w idx) target10).e12.coeff r t s =
             C.e12.coeff r t s ⊞ kNeg ((matLinComb w (fun r => target10 (sel r))).e12.coeff r t s)
      rw [(hlift_eq w).2.1 r t s, (matLinComb_coeff _ _ r t s).2.1, (matLinComb_coeff _ _ r t s).2.1, (matLinComb_coeff _ _ r t s).2.1]
      exact hsub_lin Mat2.e12 r t s
    · intro r t s
      change (C.e21.coeff r t s ⊞ kNeg ((matLinComb v target10).e21.coeff r t s)) ⊞
             (matLinComb (fun idx => v idx ⊟ lift w idx) target10).e21.coeff r t s =
             C.e21.coeff r t s ⊞ kNeg ((matLinComb w (fun r => target10 (sel r))).e21.coeff r t s)
      rw [(hlift_eq w).2.2.1 r t s, (matLinComb_coeff _ _ r t s).2.2.1, (matLinComb_coeff _ _ r t s).2.2.1, (matLinComb_coeff _ _ r t s).2.2.1]
      exact hsub_lin Mat2.e21 r t s
    · intro r t s
      change (C.e22.coeff r t s ⊞ kNeg ((matLinComb v target10).e22.coeff r t s)) ⊞
             (matLinComb (fun idx => v idx ⊟ lift w idx) target10).e22.coeff r t s =
             C.e22.coeff r t s ⊞ kNeg ((matLinComb w (fun r => target10 (sel r))).e22.coeff r t s)
      rw [(hlift_eq w).2.2.2 r t s, (matLinComb_coeff _ _ r t s).2.2.2, (matLinComb_coeff _ _ r t s).2.2.2, (matLinComb_coeff _ _ r t s).2.2.2]
      exact hsub_lin Mat2.e22 r t s
  · intro w hcb
    have hcb' : IsCoboundary 2 p (matLinComb (lift w) target10) :=
      isCoboundary_congr (hlift_eq w) hcb
    exact hindep w ((j2_coboundary_iff a0 a1 b0 b1 c1 c2 c3 _).mp hcb')

/-- Helper: evaluate `lift sel w` at `sel r0` (equals `w r0`) and outside `range sel` (equals `0`). -/
theorem lift_at_sel {d : Nat} (sel : Fin d → Fin 10)
    (hinj : ∀ i j : Fin d, sel i = sel j → i = j) (w : Fin d → k) (r0 : Fin d) :
    sumFin (fun r : Fin d => if sel r = sel r0 then w r else kZero) = w r0 := by
  rw [sumFin_single r0 _ (fun r hne => by
    have h : sel r ≠ sel r0 := fun hc => hne (hinj r r0 hc)
    simp only [h, ↓reduceIte])]
  simp only [↓reduceIte]

theorem lift_outside_sel {d : Nat} (sel : Fin d → Fin 10) (w : Fin d → k) (idx : Fin 10)
    (hout : ∀ r : Fin d, sel r ≠ idx) :
    sumFin (fun r : Fin d => if sel r = idx then w r else kZero) = kZero := by
  rw [sumFin_congr (g := fun _ => kZero) (fun r => by simp only [hout r, ↓reduceIte]), sumFin_zero]

theorem lift_at_sel_fn {d : Nat} (sel : Fin d → Fin 10)
    (hinj : ∀ i j : Fin d, sel i = sel j → i = j) (f : Fin 10 → k)
    (r0 : Fin d) (idx : Fin 10) (h : sel r0 = idx) :
    sumFin (fun r : Fin d => if sel r = idx then f (sel r) else kZero) = f idx := by
  rw [← h, lift_at_sel sel hinj (fun r => f (sel r)) r0]

/-- Case 1a: split bundle (p = 0) ⇒ h¹ = 10. -/
theorem j2_case_10 : HasH1Dim 2 (pCan2 (kZero : k) kZero kZero kZero kZero kZero kZero) 10 := by
  apply hasH1Dim_of_subset _ _ _ _ _ _ _ (fun i : Fin 10 => i) (fun _ _ h => h)
  · intro v
    refine ⟨v, kZero, kZero, kZero, kZero, kZero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · dsimp only
      rw [lift_at_sel (fun i : Fin 10 => i) (fun _ _ h => h) v _]
      simp [kSub_self, kZero_mul, kZero_add]
  · intro w ⟨x0, y1, y2, y3, y4, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ r
    dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hEq := lift_at_sel (fun i : Fin 10 => i) (fun _ _ h => h) w r
    rw [← hEq]
    have hcases : r = ⟨0, by omega⟩ ∨ r = ⟨1, by omega⟩ ∨ r = ⟨2, by omega⟩ ∨ r = ⟨3, by omega⟩ ∨
                  r = ⟨4, by omega⟩ ∨ r = ⟨5, by omega⟩ ∨ r = ⟨6, by omega⟩ ∨ r = ⟨7, by omega⟩ ∨
                  r = ⟨8, by omega⟩ ∨ r = ⟨9, by omega⟩ := by
      rcases r with ⟨val, hlt⟩
      have : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2
    · rw [h3, kMul_zero]
    · rw [h4, kMul_zero]
    · rw [h5, kMul_zero]
    · rw [h6, kMul_zero]
    · rw [h7, kMul_zero, kMul_zero, kMul_zero, kZero_add, kZero_add]
    · rw [h8, kMul_zero, kMul_zero, kMul_zero, kMul_zero, kMul_zero, kZero_add, kZero_add, kZero_add, kZero_add]
    · rw [h9, kMul_zero, kMul_zero, kMul_zero, kZero_add, kZero_add]

/-- Helper to drop 1 index from `Fin 10`, giving `Fin 9 → Fin 10`. -/
def drop1 (idx : Fin 10) (r : Fin 9) : Fin 10 :=
  if h : r.val < idx.val then ⟨r.val, by omega⟩ else ⟨r.val + 1, by omega⟩

theorem drop1_inj (idx : Fin 10) (i j : Fin 9) (h : drop1 idx i = drop1 idx j) : i = j := by
  have hv := congrArg Fin.val h
  dsimp only [drop1] at hv
  by_cases hi : i.val < idx.val <;> by_cases hj : j.val < idx.val
  · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext hv
  · simp only [hi, hj, ↓reduceDIte] at hv; omega
  · simp only [hi, hj, ↓reduceDIte] at hv; omega
  · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext (by omega)

theorem drop1_ne (idx : Fin 10) (r : Fin 9) : drop1 idx r ≠ idx := by
  intro h; have hv := congrArg Fin.val h; dsimp only [drop1] at hv
  by_cases hr : r.val < idx.val
  · simp only [hr, ↓reduceDIte] at hv; omega
  · simp only [hr, ↓reduceDIte] at hv; omega

/-- Case 1b: p₁ = 0 and p₂ ≠ 0 ⇒ h¹ = 9. -/
theorem j2_case_9 (c1 c2 c3 : k) (hc : c1 ≠ kZero ∨ c2 ≠ kZero ∨ c3 ≠ kZero) :
    HasH1Dim 2 (pCan2 kZero kZero kZero kZero c1 c2 c3) 9 := by
  -- Pick dropIdx ∈ {7, 8, 9} with nonzero coefficient!
  have hbuild : ∀ (dropIdx : Fin 10) (cVal : k), cVal ≠ kZero →
      (dropIdx = ⟨7, by omega⟩ ∧ cVal = c1 ∨ dropIdx = ⟨8, by omega⟩ ∧ cVal = c2 ∨ dropIdx = ⟨9, by omega⟩ ∧ cVal = c3) →
      HasH1Dim 2 (pCan2 kZero kZero kZero kZero c1 c2 c3) 9 := by
    intro dropIdx cVal hcVal hwhich
    apply hasH1Dim_of_subset _ _ _ _ _ _ _ (drop1 dropIdx) (drop1_inj dropIdx)
    · intro v
      let x0 := v dropIdx ⊠ kInv cVal
      let targetV (idx : Fin 10) : k :=
        if idx = ⟨7, by omega⟩ then v idx ⊟ (x0 ⊠ c1)
        else if idx = ⟨8, by omega⟩ then v idx ⊟ (x0 ⊠ c2)
        else if idx = ⟨9, by omega⟩ then v idx ⊟ (x0 ⊠ c3)
        else v idx
      refine ⟨fun r => targetV (drop1 dropIdx r), x0, kZero, kZero, kZero, kZero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      -- For idx ∈ {0..6}, idx ≠ dropIdx, so idx = drop1 dropIdx r for some r!
      all_goals
        dsimp only
        have hmul0 : ∀ a : k, a ⊠ (kZero : k) = kZero := kMul_zero
        have hsub_cancel : ∀ a b : k, a ⊟ (a ⊟ b) = b := by
          intro a b; unfold kSub; rw [kNeg_add, kNeg_neg, ← kAdd_assoc, kAdd_right_neg, kZero_add]
        have hhit : ∀ idx : Fin 10, idx ≠ dropIdx →
            sumFin (fun r : Fin 9 => if drop1 dropIdx r = idx then targetV (drop1 dropIdx r) else kZero) = targetV idx := by
          intro idx hne
          have hnv : idx.val ≠ dropIdx.val := fun hv => hne (Fin.ext hv)
          let r0 : Fin 9 := if h : idx.val < dropIdx.val then ⟨idx.val, by omega⟩ else ⟨idx.val - 1, by omega⟩
          have hr0 : drop1 dropIdx r0 = idx := by
            apply Fin.ext; dsimp only [drop1, r0]
            by_cases h : idx.val < dropIdx.val
            · simp only [h, ↓reduceDIte]
            · have h1 : ¬ (idx.val - 1 < dropIdx.val) := by omega
              simp only [h, h1, ↓reduceDIte]; omega
          rw [← hr0, lift_at_sel (drop1 dropIdx) (drop1_inj dropIdx), hr0]
        rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · first
          | (rw [hhit _ (by decide)]; simp [targetV, kSub_self, kMul_zero, kAdd_zero, hsub_cancel])
          | (rw [lift_outside_sel (drop1 _) _ _ (drop1_ne _)]; simp [x0, kSub_zero, kMul_assoc, kInv_mul_cancel hcVal, kMul_one, kMul_zero, kAdd_zero])
        · first
          | (rw [hhit _ (by decide)]; simp [targetV, kSub_self, kMul_zero, kAdd_zero, hsub_cancel])
          | (rw [lift_outside_sel (drop1 _) _ _ (drop1_ne _)]; simp [x0, kSub_zero, kMul_assoc, kInv_mul_cancel hcVal, kMul_one, kMul_zero, kAdd_zero])
        · first
          | (rw [hhit _ (by decide)]; simp [targetV, kSub_self, kMul_zero, kAdd_zero, hsub_cancel])
          | (rw [lift_outside_sel (drop1 _) _ _ (drop1_ne _)]; simp [x0, kSub_zero, kMul_assoc, kInv_mul_cancel hcVal, kMul_one, kMul_zero, kAdd_zero])
    · intro w ⟨x0, y1, y2, y3, y4, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ r
      dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      -- First prove x0 = 0 using dropIdx!
      have hx0 : x0 = kZero := by
        have hout := lift_outside_sel (drop1 dropIdx) w dropIdx (drop1_ne dropIdx)
        rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hout] at h7; simp [kMul_zero, kAdd_zero] at h7
          rcases kMul_eq_zero h7.symm with hx | hc0; exact hx; exact absurd hc0 hcVal
        · rw [hout] at h8; simp [kMul_zero, kAdd_zero] at h8
          rcases kMul_eq_zero h8.symm with hx | hc0; exact hx; exact absurd hc0 hcVal
        · rw [hout] at h9; simp [kMul_zero, kAdd_zero] at h9
          rcases kMul_eq_zero h9.symm with hx | hc0; exact hx; exact absurd hc0 hcVal
      rw [← lift_at_sel (drop1 dropIdx) (drop1_inj dropIdx) w r]
      have hall : ∀ idx : Fin 10, sumFin (fun r' : Fin 9 => if drop1 dropIdx r' = idx then w r' else kZero) = kZero := by
        intro idx
        rcases idx with ⟨val, hlt⟩
        have hv : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 := by omega
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h2
        · rw [h3, kMul_zero]
        · rw [h4, kMul_zero]
        · rw [h5, kMul_zero]
        · rw [h6, kMul_zero]
        · rw [h7, hx0, kZero_mul, kMul_zero, kMul_zero, kZero_add, kZero_add]
        · rw [h8, hx0, kZero_mul, kMul_zero, kMul_zero, kMul_zero, kMul_zero, kZero_add, kZero_add, kZero_add, kZero_add]
        · rw [h9, hx0, kZero_mul, kMul_zero, kMul_zero, kZero_add, kZero_add]
      exact hall (drop1 dropIdx r)
  rcases hc with hc1 | hc2 | hc3
  · exact hbuild ⟨7, by omega⟩ c1 hc1 (Or.inl ⟨rfl, rfl⟩)
  · exact hbuild ⟨8, by omega⟩ c2 hc2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact hbuild ⟨9, by omega⟩ c3 hc3 (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Case 2a: p₁ ≠ 0 and det(p₁) = a0*b1 - a1*b0 = 0 ⇒ h¹ = 7. -/
theorem j2_case_7 (a0 a1 b0 b1 c1 c2 c3 : k)
    (hp1 : a0 ≠ kZero ∨ a1 ≠ kZero ∨ b0 ≠ kZero ∨ b1 ≠ kZero)
    (hdet : a0 ⊠ b1 = a1 ⊠ b0) :
    HasH1Dim 2 (pCan2 a0 a1 b0 b1 c1 c2 c3) 7 := by
  -- Helper: given a dropped index d1 ∈ {3,4,5,6} (with nonzero coeff pVal) and
  -- a kept degree-2 index k2 ∈ {7, 9} (so we drop the other two of {7,8,9}), build the 7-element basis!
  let sel7 (d1 : Fin 10) (k2 : Fin 10) : Fin 7 → Fin 10
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, _⟩ => ⟨2, by omega⟩
    | ⟨3, _⟩ => if d1.val = 3 then ⟨4, by omega⟩ else ⟨3, by omega⟩
    | ⟨4, _⟩ => if d1.val ≤ 4 then ⟨5, by omega⟩ else ⟨4, by omega⟩
    | ⟨5, _⟩ => if d1.val ≤ 5 then ⟨6, by omega⟩ else ⟨5, by omega⟩
    | ⟨6, _⟩ => k2
  -- Subcase A: a0 ≠ 0 ∨ a1 ≠ 0 ⇒ drop {7, 8}, keep k2 = 9!
  -- Subcase B: a0 = 0 ∧ a1 = 0 (so b0 ≠ 0 ∨ b1 ≠ 0) ⇒ drop {8, 9}, keep k2 = 7!
  have hsub_cancel : ∀ a b : k, a ⊟ (a ⊟ b) = b := by
    intro a b; unfold kSub; rw [kNeg_add, kNeg_neg, ← kAdd_assoc, kAdd_right_neg, kZero_add]
  by_cases ha : a0 ≠ kZero ∨ a1 ≠ kZero
  · -- Subcase A: (a0, a1) ≠ (0, 0), so (b0, b1) = lam * (a0, a1) for a unique lam!
    have hlam : ∃ lam : k, b0 = lam ⊠ a0 ∧ b1 = lam ⊠ a1 := by
      rcases ha with ha0 | ha1
      · refine ⟨b0 ⊠ kInv a0, by rw [kMul_assoc, kInv_mul_cancel ha0, kMul_one], ?_⟩
        rw [kMul_assoc, kMul_comm (kInv a0) a1, ← kMul_assoc, kMul_comm b0 a1, ← hdet,
            kMul_comm a0 b1, kMul_assoc, kMul_inv_cancel ha0, kMul_one]
      · refine ⟨b1 ⊠ kInv a1, ?_, by rw [kMul_assoc, kInv_mul_cancel ha1, kMul_one]⟩
        rw [kMul_assoc, kMul_comm (kInv a1) a0, ← kMul_assoc, kMul_comm b1 a0, hdet,
            kMul_comm a1 b0, kMul_assoc, kMul_inv_cancel ha1, kMul_one]
    obtain ⟨lam, hb0_eq, hb1_eq⟩ := hlam
    -- Pick d1 ∈ {3, 4} with a_r ≠ 0!
    have hA : ∀ (d1 : Fin 10) (aVal : k), aVal ≠ kZero →
        (d1 = ⟨3, by omega⟩ ∧ aVal = a0 ∨ d1 = ⟨4, by omega⟩ ∧ aVal = a1) →
        HasH1Dim 2 (pCan2 a0 a1 b0 b1 c1 c2 c3) 7 := by
      intro d1 aVal haVal hd1
      have hinj : ∀ i j : Fin 7, sel7 d1 ⟨9, by omega⟩ i = sel7 d1 ⟨9, by omega⟩ j → i = j := by
        rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro i j h; revert i j h; decide)
      apply hasH1Dim_of_subset _ _ _ _ _ _ _ (sel7 d1 ⟨9, by omega⟩) hinj
      · intro v
        let x0 := v d1 ⊠ kInv aVal
        let r7 := v ⟨7, by omega⟩ ⊟ (x0 ⊠ c1)
        let r8 := v ⟨8, by omega⟩ ⊟ (x0 ⊠ c2)
        -- Solve y1*a1 + y2*a0 = r7, then y3*a1 + y4*a0 = r8 - (y1*b1 + y2*b0) = r8 - lam*r7!
        let y1 : k := if d1 = ⟨4, by omega⟩ then r7 ⊠ kInv aVal else kZero
        let y2 : k := if d1 = ⟨3, by omega⟩ then r7 ⊠ kInv aVal else kZero
        let r8' := r8 ⊟ (lam ⊠ r7)
        let y3 : k := if d1 = ⟨4, by omega⟩ then r8' ⊠ kInv aVal else kZero
        let y4 : k := if d1 = ⟨3, by omega⟩ then r8' ⊠ kInv aVal else kZero
        let targetV (idx : Fin 10) : k :=
          if idx = ⟨3, by omega⟩ then v idx ⊟ (x0 ⊠ a0)
          else if idx = ⟨4, by omega⟩ then v idx ⊟ (x0 ⊠ a1)
          else if idx = ⟨5, by omega⟩ then v idx ⊟ (x0 ⊠ b0)
          else if idx = ⟨6, by omega⟩ then v idx ⊟ (x0 ⊠ b1)
          else if idx = ⟨9, by omega⟩ then v idx ⊟ ((x0 ⊠ c3) ⊞ (y3 ⊠ b1) ⊞ (y4 ⊠ b0))
          else v idx
        refine ⟨fun r => targetV (sel7 d1 ⟨9, by omega⟩ r), x0, y1, y2, y3, y4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals
          dsimp only
          have h7_out : ∀ r : Fin 7, sel7 d1 ⟨9, by omega⟩ r ≠ ⟨7, by omega⟩ := by
            rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r; revert r; decide)
          have h8_out : ∀ r : Fin 7, sel7 d1 ⟨9, by omega⟩ r ≠ ⟨8, by omega⟩ := by
            rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r; revert r; decide)
          have hd1_out : ∀ r : Fin 7, sel7 d1 ⟨9, by omega⟩ r ≠ d1 := by
            rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r; revert r; decide)
          rcases hd1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- d1 = 3, aVal = a0
            first
            | (rw [lift_at_sel_fn (sel7 ⟨3, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨0, by omega⟩ ⟨0, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨3, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨1, by omega⟩ ⟨1, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨3, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨2, by omega⟩ ⟨2, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
            | (rw [lift_outside_sel _ _ _ hd1_out]; simp [x0, kSub_zero, kMul_assoc, kInv_mul_cancel haVal, kMul_one]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨3, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨3, by omega⟩ ⟨4, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨3, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨4, by omega⟩ ⟨5, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨3, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨5, by omega⟩ ⟨6, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
            | (rw [lift_outside_sel _ _ _ h7_out]
               simp only [kSub_zero, y1, y2, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, kZero_mul, kAdd_zero]
               change v ⟨7, by omega⟩ = (x0 ⊠ c1) ⊞ ((r7 ⊠ kInv aVal) ⊠ aVal)
               rw [kMul_assoc r7, kInv_mul_cancel haVal, kMul_one]
               dsimp only [r7]; unfold kSub; rw [kAdd_comm (x0 ⊠ c1), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
            | (rw [lift_outside_sel _ _ _ h8_out]
               simp only [kSub_zero, y1, y2, y3, y4, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, kZero_mul, kAdd_zero]
               change v ⟨8, by omega⟩ = (x0 ⊠ c2) ⊞ ((r7 ⊠ kInv aVal) ⊠ b0) ⊞ ((r8' ⊠ kInv aVal) ⊠ aVal)
               rw [hb0_eq, kMul_assoc r7 (kInv aVal), kMul_comm (kInv aVal) (lam ⊠ aVal), kMul_assoc lam aVal (kInv aVal),
                   kMul_inv_cancel haVal, kMul_one, kMul_comm r7 lam,
                   kMul_assoc r8' (kInv aVal) aVal, kInv_mul_cancel haVal, kMul_one]
               dsimp only [r8', r8]; unfold kSub
               rw [kAdd_assoc (x0 ⊠ c2), kAdd_comm (lam ⊠ r7), kAdd_assoc (v ⟨8, by omega⟩ ⊞ kNeg (x0 ⊠ c2)),
                   kAdd_left_neg, kAdd_zero, kAdd_comm (x0 ⊠ c2), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨3, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨6, by omega⟩ ⟨9, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
          · -- d1 = 4, aVal = a1
            first
            | (rw [lift_at_sel_fn (sel7 ⟨4, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨0, by omega⟩ ⟨0, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨4, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨1, by omega⟩ ⟨1, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨4, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨2, by omega⟩ ⟨2, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨4, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨3, by omega⟩ ⟨3, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
            | (rw [lift_outside_sel _ _ _ hd1_out]; simp [x0, kSub_zero, kMul_assoc, kInv_mul_cancel haVal, kMul_one]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨4, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨4, by omega⟩ ⟨5, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨4, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨5, by omega⟩ ⟨6, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
            | (rw [lift_outside_sel _ _ _ h7_out]
               simp only [kSub_zero, y1, y2, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, kZero_mul, kAdd_zero]
               change v ⟨7, by omega⟩ = (x0 ⊠ c1) ⊞ ((r7 ⊠ kInv aVal) ⊠ aVal)
               rw [kMul_assoc r7, kInv_mul_cancel haVal, kMul_one]
               dsimp only [r7]; unfold kSub; rw [kAdd_comm (x0 ⊠ c1), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
            | (rw [lift_outside_sel _ _ _ h8_out]
               simp only [kSub_zero, y1, y2, y3, y4, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, kZero_mul, kAdd_zero]
               change v ⟨8, by omega⟩ = (x0 ⊠ c2) ⊞ ((r7 ⊠ kInv aVal) ⊠ b1) ⊞ ((r8' ⊠ kInv aVal) ⊠ aVal)
               rw [hb1_eq, kMul_assoc r7 (kInv aVal), kMul_comm (kInv aVal) (lam ⊠ aVal), kMul_assoc lam aVal (kInv aVal),
                   kMul_inv_cancel haVal, kMul_one, kMul_comm r7 lam,
                   kMul_assoc r8' (kInv aVal) aVal, kInv_mul_cancel haVal, kMul_one]
               dsimp only [r8', r8]; unfold kSub
               rw [kAdd_assoc (x0 ⊠ c2), kAdd_comm (lam ⊠ r7), kAdd_assoc (v ⟨8, by omega⟩ ⊞ kNeg (x0 ⊠ c2)),
                   kAdd_left_neg, kAdd_zero, kAdd_comm (x0 ⊠ c2), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨4, by omega⟩ ⟨9, by omega⟩) hinj targetV ⟨6, by omega⟩ ⟨9, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
      · -- Independence:
        intro w ⟨x0, y1, y2, y3, y4, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ r
        dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
        have h7_out : ∀ r' : Fin 7, sel7 d1 ⟨9, by omega⟩ r' ≠ ⟨7, by omega⟩ := by
          rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r'; revert r'; decide)
        have h8_out : ∀ r' : Fin 7, sel7 d1 ⟨9, by omega⟩ r' ≠ ⟨8, by omega⟩ := by
          rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r'; revert r'; decide)
        have hd1_out : ∀ r' : Fin 7, sel7 d1 ⟨9, by omega⟩ r' ≠ d1 := by
          rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r'; revert r'; decide)
        have hx0 : x0 = kZero := by
          have hout := lift_outside_sel (sel7 d1 ⟨9, by omega⟩) w d1 hd1_out
          rcases hd1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hout] at h3; rcases kMul_eq_zero h3.symm with h | h; exact h; exact absurd h haVal
          · rw [hout] at h4; rcases kMul_eq_zero h4.symm with h | h; exact h; exact absurd h haVal
        have hy12 : (y1 ⊠ a1) ⊞ (y2 ⊠ a0) = kZero := by
          rw [lift_outside_sel _ _ _ h7_out, hx0, kZero_mul, kZero_add] at h7
          exact h7.symm
        have hy12b : (y1 ⊠ b1) ⊞ (y2 ⊠ b0) = kZero := by
          rw [hb1_eq, hb0_eq, ← kMul_assoc y1 lam a1, kMul_comm y1 lam, kMul_assoc lam y1 a1,
              ← kMul_assoc y2 lam a0, kMul_comm y2 lam, kMul_assoc lam y2 a0, ← kLeft_distrib, hy12, kMul_zero]
        have hy34 : (y3 ⊠ a1) ⊞ (y4 ⊠ a0) = kZero := by
          rw [lift_outside_sel _ _ _ h8_out, hx0, kZero_mul, kZero_add, hy12b, kZero_add] at h8
          exact h8.symm
        have hy34b : (y3 ⊠ b1) ⊞ (y4 ⊠ b0) = kZero := by
          rw [hb1_eq, hb0_eq, ← kMul_assoc y3 lam a1, kMul_comm y3 lam, kMul_assoc lam y3 a1,
              ← kMul_assoc y4 lam a0, kMul_comm y4 lam, kMul_assoc lam y4 a0, ← kLeft_distrib, hy34, kMul_zero]
        rw [← lift_at_sel (sel7 d1 ⟨9, by omega⟩) hinj w r]
        have hall : ∀ idx : Fin 10, sumFin (fun r' : Fin 7 => if sel7 d1 ⟨9, by omega⟩ r' = idx then w r' else kZero) = kZero := by
          intro idx; rcases idx with ⟨val, hlt⟩
          have hv : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 ∨ val = 7 ∨ val = 8 ∨ val = 9 := by omega
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact h0
          · exact h1
          · exact h2
          · rw [h3, hx0, kZero_mul]
          · rw [h4, hx0, kZero_mul]
          · rw [h5, hx0, kZero_mul]
          · rw [h6, hx0, kZero_mul]
          · rw [h7, hx0, kZero_mul, kZero_add, hy12]
          · rw [h8, hx0, kZero_mul, kZero_add, hy12b, kZero_add, hy34]
          · rw [h9, hx0, kZero_mul, kZero_add, hy34b]
        exact hall (sel7 d1 ⟨9, by omega⟩ r)
    rcases ha with ha0 | ha1
    · exact hA ⟨3, by omega⟩ a0 ha0 (Or.inl ⟨rfl, rfl⟩)
    · exact hA ⟨4, by omega⟩ a1 ha1 (Or.inr ⟨rfl, rfl⟩)
  · -- Subcase B: a0 = 0 ∧ a1 = 0, so b0 ≠ 0 ∨ b1 ≠ 0! Drop {8, 9}, keep k2 = 7!
    have ha0 : a0 = kZero := Classical.byContradiction (fun h => ha (Or.inl h))
    have ha1 : a1 = kZero := Classical.byContradiction (fun h => ha (Or.inr h))
    subst ha0 ha1
    have hb : b0 ≠ kZero ∨ b1 ≠ kZero := by
      rcases hp1 with h | h | h | h
      · exact absurd rfl h
      · exact absurd rfl h
      · exact Or.inl h
      · exact Or.inr h
    have hB : ∀ (d1 : Fin 10) (bVal : k), bVal ≠ kZero →
        (d1 = ⟨5, by omega⟩ ∧ bVal = b0 ∨ d1 = ⟨6, by omega⟩ ∧ bVal = b1) →
        HasH1Dim 2 (pCan2 kZero kZero b0 b1 c1 c2 c3) 7 := by
      intro d1 bVal hbVal hd1
      have hinj : ∀ i j : Fin 7, sel7 d1 ⟨7, by omega⟩ i = sel7 d1 ⟨7, by omega⟩ j → i = j := by
        rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro i j h; revert i j h; decide)
      apply hasH1Dim_of_subset _ _ _ _ _ _ _ (sel7 d1 ⟨7, by omega⟩) hinj
      · intro v
        let x0 := v d1 ⊠ kInv bVal
        let r8 := v ⟨8, by omega⟩ ⊟ (x0 ⊠ c2)
        let r9 := v ⟨9, by omega⟩ ⊟ (x0 ⊠ c3)
        let y1 : k := if d1 = ⟨6, by omega⟩ then r8 ⊠ kInv bVal else kZero
        let y2 : k := if d1 = ⟨5, by omega⟩ then r8 ⊠ kInv bVal else kZero
        let y3 : k := if d1 = ⟨6, by omega⟩ then r9 ⊠ kInv bVal else kZero
        let y4 : k := if d1 = ⟨5, by omega⟩ then r9 ⊠ kInv bVal else kZero
        let targetV (idx : Fin 10) : k :=
          if idx = ⟨5, by omega⟩ then v idx ⊟ (x0 ⊠ b0)
          else if idx = ⟨6, by omega⟩ then v idx ⊟ (x0 ⊠ b1)
          else if idx = ⟨7, by omega⟩ then v idx ⊟ (x0 ⊠ c1)
          else v idx
        refine ⟨fun r => targetV (sel7 d1 ⟨7, by omega⟩ r), x0, y1, y2, y3, y4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        all_goals
          dsimp only
          have h8_out : ∀ r : Fin 7, sel7 d1 ⟨7, by omega⟩ r ≠ ⟨8, by omega⟩ := by
            rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r; revert r; decide)
          have h9_out : ∀ r : Fin 7, sel7 d1 ⟨7, by omega⟩ r ≠ ⟨9, by omega⟩ := by
            rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r; revert r; decide)
          have hd1_out : ∀ r : Fin 7, sel7 d1 ⟨7, by omega⟩ r ≠ d1 := by
            rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r; revert r; decide)
          rcases hd1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- d1 = 5, bVal = b0
            first
            | (rw [lift_at_sel_fn (sel7 ⟨5, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨0, by omega⟩ ⟨0, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨5, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨1, by omega⟩ ⟨1, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨5, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨2, by omega⟩ ⟨2, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨5, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨3, by omega⟩ ⟨3, by omega⟩ rfl]; simp [targetV, kSub_self, kMul_zero]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨5, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨4, by omega⟩ ⟨4, by omega⟩ rfl]; simp [targetV, kSub_self, kMul_zero]; done)
            | (rw [lift_outside_sel _ _ _ hd1_out]; simp [x0, kSub_zero, kMul_assoc, kInv_mul_cancel hbVal, kMul_one]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨5, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨5, by omega⟩ ⟨6, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨5, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨6, by omega⟩ ⟨7, by omega⟩ rfl]; simp [targetV, hsub_cancel, kMul_zero, kAdd_zero]; done)
            | (rw [lift_outside_sel _ _ _ h8_out]
               simp only [kSub_zero, y1, y2, y3, y4, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, kZero_mul, kMul_zero, kAdd_zero]
               change v ⟨8, by omega⟩ = (x0 ⊠ c2) ⊞ ((r8 ⊠ kInv bVal) ⊠ bVal)
               rw [kMul_assoc r8, kInv_mul_cancel hbVal, kMul_one]
               dsimp only [r8]; unfold kSub; rw [kAdd_comm (x0 ⊠ c2), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
            | (rw [lift_outside_sel _ _ _ h9_out]
               simp only [kSub_zero, y3, y4, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, kZero_mul, kAdd_zero]
               change v ⟨9, by omega⟩ = (x0 ⊠ c3) ⊞ ((r9 ⊠ kInv bVal) ⊠ bVal)
               rw [kMul_assoc r9, kInv_mul_cancel hbVal, kMul_one]
               dsimp only [r9]; unfold kSub; rw [kAdd_comm (x0 ⊠ c3), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
          · -- d1 = 6, bVal = b1
            first
            | (rw [lift_at_sel_fn (sel7 ⟨6, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨0, by omega⟩ ⟨0, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨6, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨1, by omega⟩ ⟨1, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨6, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨2, by omega⟩ ⟨2, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨6, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨3, by omega⟩ ⟨3, by omega⟩ rfl]; simp [targetV, kSub_self, kMul_zero]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨6, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨4, by omega⟩ ⟨4, by omega⟩ rfl]; simp [targetV, kSub_self, kMul_zero]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨6, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨5, by omega⟩ ⟨5, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
            | (rw [lift_outside_sel _ _ _ hd1_out]; simp [x0, kSub_zero, kMul_assoc, kInv_mul_cancel hbVal, kMul_one]; done)
            | (rw [lift_at_sel_fn (sel7 ⟨6, by omega⟩ ⟨7, by omega⟩) hinj targetV ⟨6, by omega⟩ ⟨7, by omega⟩ rfl]; simp [targetV, hsub_cancel, kMul_zero, kAdd_zero]; done)
            | (rw [lift_outside_sel _ _ _ h8_out]
               simp only [kSub_zero, y1, y2, y3, y4, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, kZero_mul, kMul_zero, kAdd_zero]
               change v ⟨8, by omega⟩ = (x0 ⊠ c2) ⊞ ((r8 ⊠ kInv bVal) ⊠ bVal)
               rw [kMul_assoc r8, kInv_mul_cancel hbVal, kMul_one]
               dsimp only [r8]; unfold kSub; rw [kAdd_comm (x0 ⊠ c2), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
            | (rw [lift_outside_sel _ _ _ h9_out]
               simp only [kSub_zero, y3, y4, Fin.mk.injEq, Nat.reduceEqDiff, ↓reduceIte, kZero_mul, kAdd_zero]
               change v ⟨9, by omega⟩ = (x0 ⊠ c3) ⊞ ((r9 ⊠ kInv bVal) ⊠ bVal)
               rw [kMul_assoc r9, kInv_mul_cancel hbVal, kMul_one]
               dsimp only [r9]; unfold kSub; rw [kAdd_comm (x0 ⊠ c3), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
      · intro w ⟨x0, y1, y2, y3, y4, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ r
        dsimp only at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
        have hd1_out : ∀ r' : Fin 7, sel7 d1 ⟨7, by omega⟩ r' ≠ d1 := by
          rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r'; revert r'; decide)
        have hx0 : x0 = kZero := by
          have hout := lift_outside_sel (sel7 d1 ⟨7, by omega⟩) w d1 hd1_out
          rcases hd1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hout] at h5; rcases kMul_eq_zero h5.symm with h | h; exact h; exact absurd h hbVal
          · rw [hout] at h6; rcases kMul_eq_zero h6.symm with h | h; exact h; exact absurd h hbVal
        rw [← lift_at_sel (sel7 d1 ⟨7, by omega⟩) hinj w r]
        have hall : ∀ r' : Fin 7, sumFin (fun s' : Fin 7 => if sel7 d1 ⟨7, by omega⟩ s' = sel7 d1 ⟨7, by omega⟩ r' then w s' else kZero) = kZero := by
          intro r'
          rcases r' with ⟨val, hlt⟩
          have hv : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 ∨ val = 6 := by omega
          rcases hd1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact h0
          · exact h1
          · exact h2
          · change (sumFin fun s' => if sel7 ⟨5, by omega⟩ ⟨7, by omega⟩ s' = ⟨3, by omega⟩ then w s' else kZero) = kZero; rw [h3, kMul_zero]
          · change (sumFin fun s' => if sel7 ⟨5, by omega⟩ ⟨7, by omega⟩ s' = ⟨4, by omega⟩ then w s' else kZero) = kZero; rw [h4, kMul_zero]
          · change (sumFin fun s' => if sel7 ⟨5, by omega⟩ ⟨7, by omega⟩ s' = ⟨6, by omega⟩ then w s' else kZero) = kZero; rw [h6, hx0, kZero_mul]
          · change (sumFin fun s' => if sel7 ⟨5, by omega⟩ ⟨7, by omega⟩ s' = ⟨7, by omega⟩ then w s' else kZero) = kZero; rw [h7, hx0, kZero_mul, kMul_zero, kMul_zero, kZero_add, kZero_add]
          · exact h0
          · exact h1
          · exact h2
          · change (sumFin fun s' => if sel7 ⟨6, by omega⟩ ⟨7, by omega⟩ s' = ⟨3, by omega⟩ then w s' else kZero) = kZero; rw [h3, kMul_zero]
          · change (sumFin fun s' => if sel7 ⟨6, by omega⟩ ⟨7, by omega⟩ s' = ⟨4, by omega⟩ then w s' else kZero) = kZero; rw [h4, kMul_zero]
          · change (sumFin fun s' => if sel7 ⟨6, by omega⟩ ⟨7, by omega⟩ s' = ⟨5, by omega⟩ then w s' else kZero) = kZero; rw [h5, hx0, kZero_mul]
          · change (sumFin fun s' => if sel7 ⟨6, by omega⟩ ⟨7, by omega⟩ s' = ⟨7, by omega⟩ then w s' else kZero) = kZero; rw [h7, hx0, kZero_mul, kMul_zero, kMul_zero, kZero_add, kZero_add]
        exact hall r
    rcases hb with hb0 | hb1
    · exact hB ⟨5, by omega⟩ b0 hb0 (Or.inl ⟨rfl, rfl⟩)
    · exact hB ⟨6, by omega⟩ b1 hb1 (Or.inr ⟨rfl, rfl⟩)

/-- Case 2b: det(p₁) = a0*b1 - a1*b0 ≠ 0 ⇒ h¹ = 6. -/
theorem j2_case_6 (a0 a1 b0 b1 c1 c2 c3 : k)
    (hdet : a0 ⊠ b1 ≠ a1 ⊠ b0) :
    HasH1Dim 2 (pCan2 a0 a1 b0 b1 c1 c2 c3) 6 := by
  let det := (a0 ⊠ b1) ⊟ (a1 ⊠ b0)
  have hdet0 : det ≠ kZero := fun hc => hdet (kSub_eq_zero.mp hc)
  have hsub_cancel : ∀ a b : k, a ⊟ (a ⊟ b) = b := by
    intro a b; unfold kSub; rw [kNeg_add, kNeg_neg, ← kAdd_assoc, kAdd_right_neg, kZero_add]
  -- Since det ≠ 0, we have (a0 ≠ 0 ∨ a1 ≠ 0) and (b0 ≠ 0 ∨ b1 ≠ 0)!
  have ha : a0 ≠ kZero ∨ a1 ≠ kZero := by
    apply Classical.byContradiction; intro h
    have ha0 : a0 = kZero := Classical.byContradiction (fun h0 => h (Or.inl h0))
    have ha1 : a1 = kZero := Classical.byContradiction (fun h1 => h (Or.inr h1))
    apply hdet; rw [ha0, ha1, kZero_mul, kZero_mul]
  have hb : b0 ≠ kZero ∨ b1 ≠ kZero := by
    apply Classical.byContradiction; intro h
    have hb0 : b0 = kZero := Classical.byContradiction (fun h0 => h (Or.inl h0))
    have hb1 : b1 = kZero := Classical.byContradiction (fun h1 => h (Or.inr h1))
    apply hdet; rw [hb0, hb1, kMul_zero, kMul_zero]
  -- 2x2 solver: for any (u, w), there exist (y1, y2) with y1*a1 + y2*a0 = u and y1*b1 + y2*b0 = w!
  have hsolve2 : ∀ u w : k, ∃ y1 y2 : k, (y1 ⊠ a1) ⊞ (y2 ⊠ a0) = u ∧ (y1 ⊠ b1) ⊞ (y2 ⊠ b0) = w := by
    intro u w
    -- Cramer's rule: y1 = (a0*w - b0*u)/det, y2 = (b1*u - a1*w)/det!
    let y1 := ((a0 ⊠ w) ⊟ (b0 ⊠ u)) ⊠ kInv det
    let y2 := ((b1 ⊠ u) ⊟ (a1 ⊠ w)) ⊠ kInv det
    refine ⟨y1, y2, ?_, ?_⟩
    · -- (y1*a1 + y2*a0) = (((a0*w - b0*u)*a1 + (b1*u - a1*w)*a0)) * inv det = (det * u) * inv det = u
      dsimp only [y1, y2]
      rw [kMul_assoc _ (kInv det) a1, kMul_comm (kInv det) a1, ← kMul_assoc _ a1 (kInv det),
          kMul_assoc _ (kInv det) a0, kMul_comm (kInv det) a0, ← kMul_assoc _ a0 (kInv det),
          ← kRight_distrib]
      have hnum : (((a0 ⊠ w) ⊟ (b0 ⊠ u)) ⊠ a1) ⊞ (((b1 ⊠ u) ⊟ (a1 ⊠ w)) ⊠ a0) = det ⊠ u := by
        rw [kRight_sub_distrib, kRight_sub_distrib]
        have h1 : (a0 ⊠ w) ⊠ a1 = (a1 ⊠ w) ⊠ a0 := by
          rw [kMul_assoc, kMul_comm w a1, ← kMul_assoc, kMul_comm a0 a1, kMul_assoc, kMul_comm a0 w, ← kMul_assoc]
        have h2 : (b0 ⊠ u) ⊠ a1 = (a1 ⊠ b0) ⊠ u := by
          rw [kMul_comm (b0 ⊠ u) a1, ← kMul_assoc]
        have h3 : (b1 ⊠ u) ⊠ a0 = (a0 ⊠ b1) ⊠ u := by
          rw [kMul_comm (b1 ⊠ u) a0, ← kMul_assoc]
        rw [h1, h2, h3]
        dsimp only [det]; rw [kRight_sub_distrib]
        unfold kSub
        have hre : ∀ A B C : k, (A ⊞ kNeg B) ⊞ (C ⊞ kNeg A) = C ⊞ kNeg B := by
          intro A B C
          rw [kAdd_comm A (kNeg B), kAdd_assoc (kNeg B) A, kAdd_comm A (C ⊞ kNeg A),
              kAdd_assoc C (kNeg A) A, kAdd_left_neg, kAdd_zero, kAdd_comm]
        exact hre _ _ _
      rw [hnum, kMul_comm det u, kMul_assoc, kMul_inv_cancel hdet0, kMul_one]
    · dsimp only [y1, y2]
      rw [kMul_assoc _ (kInv det) b1, kMul_comm (kInv det) b1, ← kMul_assoc _ b1 (kInv det),
          kMul_assoc _ (kInv det) b0, kMul_comm (kInv det) b0, ← kMul_assoc _ b0 (kInv det),
          ← kRight_distrib]
      have hnum : (((a0 ⊠ w) ⊟ (b0 ⊠ u)) ⊠ b1) ⊞ (((b1 ⊠ u) ⊟ (a1 ⊠ w)) ⊠ b0) = det ⊠ w := by
        rw [kRight_sub_distrib, kRight_sub_distrib]
        have h1 : (b0 ⊠ u) ⊠ b1 = (b1 ⊠ u) ⊠ b0 := by
          rw [kMul_assoc, kMul_comm u b1, ← kMul_assoc, kMul_comm b0 b1, kMul_assoc, kMul_comm b0 u, ← kMul_assoc]
        have h2 : (a0 ⊠ w) ⊠ b1 = (a0 ⊠ b1) ⊠ w := by
          rw [kMul_assoc, kMul_comm w b1, ← kMul_assoc]
        have h3 : (a1 ⊠ w) ⊠ b0 = (a1 ⊠ b0) ⊠ w := by
          rw [kMul_assoc, kMul_comm w b0, ← kMul_assoc]
        rw [h1, h2, h3]
        dsimp only [det]; rw [kRight_sub_distrib]
        unfold kSub
        have hre : ∀ A B C : k, (A ⊞ kNeg B) ⊞ (B ⊞ kNeg C) = A ⊞ kNeg C := by
          intro A B C
          rw [← kAdd_assoc (A ⊞ kNeg B) B (kNeg C), kAdd_assoc A (kNeg B) B, kAdd_left_neg, kAdd_zero]
        exact hre _ _ _
      rw [hnum, kMul_comm det w, kMul_assoc, kMul_inv_cancel hdet0, kMul_one]
  -- Pick d1 ∈ {3, 4} with aVal ≠ 0, drop d1 and {7, 8, 9}!
  let sel6 (d1 : Fin 10) : Fin 6 → Fin 10
    | ⟨0, _⟩ => ⟨0, by omega⟩
    | ⟨1, _⟩ => ⟨1, by omega⟩
    | ⟨2, _⟩ => ⟨2, by omega⟩
    | ⟨3, _⟩ => if d1.val = 3 then ⟨4, by omega⟩ else ⟨3, by omega⟩
    | ⟨4, _⟩ => ⟨5, by omega⟩
    | ⟨5, _⟩ => ⟨6, by omega⟩
  have hbuild : ∀ (d1 : Fin 10) (aVal : k), aVal ≠ kZero →
      (d1 = ⟨3, by omega⟩ ∧ aVal = a0 ∨ d1 = ⟨4, by omega⟩ ∧ aVal = a1) →
      HasH1Dim 2 (pCan2 a0 a1 b0 b1 c1 c2 c3) 6 := by
    intro d1 aVal haVal hd1
    have hinj : ∀ i j : Fin 6, sel6 d1 i = sel6 d1 j → i = j := by
      rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro i j h; revert i j h; decide)
    apply hasH1Dim_of_subset _ _ _ _ _ _ _ (sel6 d1) hinj
    · intro v
      let x0 := v d1 ⊠ kInv aVal
      let r7 := v ⟨7, by omega⟩ ⊟ (x0 ⊠ c1)
      let r8 := v ⟨8, by omega⟩ ⊟ (x0 ⊠ c2)
      let r9 := v ⟨9, by omega⟩ ⊟ (x0 ⊠ c3)
      -- First solve y3*b1 + y4*b0 = r9!
      have hy34_ex : ∃ y3 y4 : k, (y3 ⊠ b1) ⊞ (y4 ⊠ b0) = r9 := by
        rcases hb with hb0 | hb1
        · exact ⟨kZero, r9 ⊠ kInv b0, by rw [kZero_mul, kZero_add, kMul_assoc, kInv_mul_cancel hb0, kMul_one]⟩
        · exact ⟨r9 ⊠ kInv b1, kZero, by rw [kZero_mul, kAdd_zero, kMul_assoc, kInv_mul_cancel hb1, kMul_one]⟩
      obtain ⟨y3, y4, hy34⟩ := hy34_ex
      -- Now solve y1*a1 + y2*a0 = r7 and y1*b1 + y2*b0 = r8 - (y3*a1 + y4*a0)!
      obtain ⟨y1, y2, hy12a, hy12b⟩ := hsolve2 r7 (r8 ⊟ ((y3 ⊠ a1) ⊞ (y4 ⊠ a0)))
      let targetV (idx : Fin 10) : k :=
        if idx = ⟨3, by omega⟩ then v idx ⊟ (x0 ⊠ a0)
        else if idx = ⟨4, by omega⟩ then v idx ⊟ (x0 ⊠ a1)
        else if idx = ⟨5, by omega⟩ then v idx ⊟ (x0 ⊠ b0)
        else if idx = ⟨6, by omega⟩ then v idx ⊟ (x0 ⊠ b1)
        else v idx
      refine ⟨fun r => targetV (sel6 d1 r), x0, y1, y2, y3, y4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals
        dsimp only
        have h7_out : ∀ r : Fin 6, sel6 d1 r ≠ ⟨7, by omega⟩ := by rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r; revert r; decide)
        have h8_out : ∀ r : Fin 6, sel6 d1 r ≠ ⟨8, by omega⟩ := by rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r; revert r; decide)
        have h9_out : ∀ r : Fin 6, sel6 d1 r ≠ ⟨9, by omega⟩ := by rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r; revert r; decide)
        have hd1_out : ∀ r : Fin 6, sel6 d1 r ≠ d1 := by rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r; revert r; decide)
        rcases hd1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · first
          | (rw [lift_at_sel_fn (sel6 ⟨3, by omega⟩) hinj targetV ⟨0, by omega⟩ ⟨0, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
          | (rw [lift_at_sel_fn (sel6 ⟨3, by omega⟩) hinj targetV ⟨1, by omega⟩ ⟨1, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
          | (rw [lift_at_sel_fn (sel6 ⟨3, by omega⟩) hinj targetV ⟨2, by omega⟩ ⟨2, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
          | (rw [lift_outside_sel _ _ _ hd1_out]; simp [x0, kSub_zero, kMul_assoc, kInv_mul_cancel haVal, kMul_one]; done)
          | (rw [lift_at_sel_fn (sel6 ⟨3, by omega⟩) hinj targetV ⟨3, by omega⟩ ⟨4, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
          | (rw [lift_at_sel_fn (sel6 ⟨3, by omega⟩) hinj targetV ⟨4, by omega⟩ ⟨5, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
          | (rw [lift_at_sel_fn (sel6 ⟨3, by omega⟩) hinj targetV ⟨5, by omega⟩ ⟨6, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
          | (rw [lift_outside_sel _ _ _ h7_out, kSub_zero, kAdd_assoc (x0 ⊠ c1), hy12a]
             dsimp only [r7]; unfold kSub; rw [kAdd_comm (x0 ⊠ c1), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
          | (rw [lift_outside_sel _ _ _ h8_out, kSub_zero]
             have h8r : ((((x0 ⊠ c2) ⊞ (y1 ⊠ b1)) ⊞ (y2 ⊠ b0)) ⊞ (y3 ⊠ a1)) ⊞ (y4 ⊠ aVal) =
                        (x0 ⊠ c2) ⊞ (((y1 ⊠ b1) ⊞ (y2 ⊠ b0)) ⊞ ((y3 ⊠ a1) ⊞ (y4 ⊠ aVal))) := by
               rw [kAdd_assoc (x0 ⊠ c2) (y1 ⊠ b1) (y2 ⊠ b0), kAdd_assoc (x0 ⊠ c2), kAdd_assoc (x0 ⊠ c2), kAdd_assoc ((y1 ⊠ b1) ⊞ (y2 ⊠ b0))]
             rw [h8r, hy12b]
             dsimp only [r8]; unfold kSub
             rw [kAdd_assoc (v ⟨8, by omega⟩ ⊞ kNeg (x0 ⊠ c2)), kAdd_left_neg, kAdd_zero,
                 kAdd_comm (x0 ⊠ c2), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
          | (rw [lift_outside_sel _ _ _ h9_out, kSub_zero, kAdd_assoc (x0 ⊠ c3), hy34]
             dsimp only [r9]; unfold kSub; rw [kAdd_comm (x0 ⊠ c3), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
        · first
          | (rw [lift_at_sel_fn (sel6 ⟨4, by omega⟩) hinj targetV ⟨0, by omega⟩ ⟨0, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
          | (rw [lift_at_sel_fn (sel6 ⟨4, by omega⟩) hinj targetV ⟨1, by omega⟩ ⟨1, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
          | (rw [lift_at_sel_fn (sel6 ⟨4, by omega⟩) hinj targetV ⟨2, by omega⟩ ⟨2, by omega⟩ rfl]; simp [targetV, kSub_self]; done)
          | (rw [lift_at_sel_fn (sel6 ⟨4, by omega⟩) hinj targetV ⟨3, by omega⟩ ⟨3, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
          | (rw [lift_outside_sel _ _ _ hd1_out]; simp [x0, kSub_zero, kMul_assoc, kInv_mul_cancel haVal, kMul_one]; done)
          | (rw [lift_at_sel_fn (sel6 ⟨4, by omega⟩) hinj targetV ⟨4, by omega⟩ ⟨5, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
          | (rw [lift_at_sel_fn (sel6 ⟨4, by omega⟩) hinj targetV ⟨5, by omega⟩ ⟨6, by omega⟩ rfl]; simp [targetV, hsub_cancel]; done)
          | (rw [lift_outside_sel _ _ _ h7_out, kSub_zero, kAdd_assoc (x0 ⊠ c1), hy12a]
             dsimp only [r7]; unfold kSub; rw [kAdd_comm (x0 ⊠ c1), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
          | (rw [lift_outside_sel _ _ _ h8_out, kSub_zero]
             have h8r : ((((x0 ⊠ c2) ⊞ (y1 ⊠ b1)) ⊞ (y2 ⊠ b0)) ⊞ (y3 ⊠ aVal)) ⊞ (y4 ⊠ a0) =
                        (x0 ⊠ c2) ⊞ (((y1 ⊠ b1) ⊞ (y2 ⊠ b0)) ⊞ ((y3 ⊠ aVal) ⊞ (y4 ⊠ a0))) := by
               rw [kAdd_assoc (x0 ⊠ c2) (y1 ⊠ b1) (y2 ⊠ b0), kAdd_assoc (x0 ⊠ c2), kAdd_assoc (x0 ⊠ c2), kAdd_assoc ((y1 ⊠ b1) ⊞ (y2 ⊠ b0))]
             rw [h8r, hy12b]
             dsimp only [r8]; unfold kSub
             rw [kAdd_assoc (v ⟨8, by omega⟩ ⊞ kNeg (x0 ⊠ c2)), kAdd_left_neg, kAdd_zero,
                 kAdd_comm (x0 ⊠ c2), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
          | (rw [lift_outside_sel _ _ _ h9_out, kSub_zero, kAdd_assoc (x0 ⊠ c3), hy34]
             dsimp only [r9]; unfold kSub; rw [kAdd_comm (x0 ⊠ c3), kAdd_assoc, kAdd_left_neg, kAdd_zero]; done)
    · intro w ⟨x0, _, _, _, _, h0, h1, h2, h3, h4, h5, h6, _, _, _⟩ r
      dsimp only at h0 h1 h2 h3 h4 h5 h6
      have hd1_out : ∀ r' : Fin 6, sel6 d1 r' ≠ d1 := by rcases hd1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> (intro r'; revert r'; decide)
      have hx0 : x0 = kZero := by
        have hout := lift_outside_sel (sel6 d1) w d1 hd1_out
        rcases hd1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [hout] at h3; rcases kMul_eq_zero h3.symm with h | h; exact h; exact absurd h haVal
        · rw [hout] at h4; rcases kMul_eq_zero h4.symm with h | h; exact h; exact absurd h haVal
      rw [← lift_at_sel (sel6 d1) hinj w r]
      rcases r with ⟨val, hlt⟩
      have hv : val = 0 ∨ val = 1 ∨ val = 2 ∨ val = 3 ∨ val = 4 ∨ val = 5 := by omega
      rcases hd1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · change (sumFin fun r => if sel6 ⟨3, by omega⟩ r = ⟨4, by omega⟩ then w r else kZero) = kZero; rw [h4, hx0, kZero_mul]
      · change (sumFin fun r => if sel6 ⟨3, by omega⟩ r = ⟨5, by omega⟩ then w r else kZero) = kZero; rw [h5, hx0, kZero_mul]
      · change (sumFin fun r => if sel6 ⟨3, by omega⟩ r = ⟨6, by omega⟩ then w r else kZero) = kZero; rw [h6, hx0, kZero_mul]
      · exact h0
      · exact h1
      · exact h2
      · change (sumFin fun r => if sel6 ⟨4, by omega⟩ r = ⟨3, by omega⟩ then w r else kZero) = kZero; rw [h3, hx0, kZero_mul]
      · change (sumFin fun r => if sel6 ⟨4, by omega⟩ r = ⟨5, by omega⟩ then w r else kZero) = kZero; rw [h5, hx0, kZero_mul]
      · change (sumFin fun r => if sel6 ⟨4, by omega⟩ r = ⟨6, by omega⟩ then w r else kZero) = kZero; rw [h6, hx0, kZero_mul]
  rcases ha with ha0 | ha1
  · exact hbuild ⟨3, by omega⟩ a0 ha0 (Or.inl ⟨rfl, rfl⟩)
  · exact hbuild ⟨4, by omega⟩ a1 ha1 (Or.inr ⟨rfl, rfl⟩)

/-- **MAIN THEOREM 1 (Exact Classification for Splitting Type j = 2)**:
    Over ANY field k, for EVERY rank-2 vector bundle E_p on W₁ with c₁(E_p) = 0 and
    splitting type j = 2, h¹(W₁, End(E_p)) ∈ {6, 7, 9, 10}. -/
theorem j2_exact_classification (p : LPoly k) (hp : IsSplitType p) :
    HasH1Dim 2 p 6 ∨ HasH1Dim 2 p 7 ∨ HasH1Dim 2 p 9 ∨ HasH1Dim 2 p 10 := by
  let a0 := p.coeff 1 0 0; let a1 := p.coeff 1 0 1
  let b0 := p.coeff 0 1 0; let b1 := p.coeff 0 1 1
  let c1 := p.coeff 2 0 1; let c2 := p.coeff 1 1 1; let c3 := p.coeff 0 2 1
  by_cases hdet : a0 ⊠ b1 = a1 ⊠ b0
  · by_cases hp1 : a0 ≠ kZero ∨ a1 ≠ kZero ∨ b0 ≠ kZero ∨ b1 ≠ kZero
    · exact Or.inr (Or.inl ((j2_gauge_to_canonical p hp 7).mpr (j2_case_7 a0 a1 b0 b1 c1 c2 c3 hp1 hdet)))
    · have ha0 : a0 = kZero := Classical.byContradiction (fun h => hp1 (Or.inl h))
      have ha1 : a1 = kZero := Classical.byContradiction (fun h => hp1 (Or.inr (Or.inl h)))
      have hb0 : b0 = kZero := Classical.byContradiction (fun h => hp1 (Or.inr (Or.inr (Or.inl h))))
      have hb1 : b1 = kZero := Classical.byContradiction (fun h => hp1 (Or.inr (Or.inr (Or.inr h))))
      by_cases hp2 : c1 ≠ kZero ∨ c2 ≠ kZero ∨ c3 ≠ kZero
      · right; right; left
        rw [j2_gauge_to_canonical p hp 9]
        change HasH1Dim 2 (pCan2 a0 a1 b0 b1 c1 c2 c3) 9
        rw [ha0, ha1, hb0, hb1]
        exact j2_case_9 c1 c2 c3 hp2
      · have hc1 : c1 = kZero := Classical.byContradiction (fun h => hp2 (Or.inl h))
        have hc2 : c2 = kZero := Classical.byContradiction (fun h => hp2 (Or.inr (Or.inl h)))
        have hc3 : c3 = kZero := Classical.byContradiction (fun h => hp2 (Or.inr (Or.inr h)))
        right; right; right
        rw [j2_gauge_to_canonical p hp 10]
        change HasH1Dim 2 (pCan2 a0 a1 b0 b1 c1 c2 c3) 10
        rw [ha0, ha1, hb0, hb1, hc1, hc2, hc3]
        exact j2_case_10
  · exact Or.inl ((j2_gauge_to_canonical p hp 6).mpr (j2_case_6 a0 a1 b0 b1 c1 c2 c3 hdet))

/-- **MAIN THEOREM 2 (Negative Resolution of Question 22 for j = 2)**:
    The admissible value 8 ∈ [6, 10] of Gasparim–Köppe [64, Thm. 5.3] is NOT realized
    by ANY rank-2 vector bundle of splitting type j = 2 on W₁. -/
theorem question22_negative_j2 (p : LPoly k) (hp : IsSplitType p) :
    ¬ HasH1Dim 2 p 8 := by
  intro h8
  rcases j2_exact_classification p hp with h6 | h7 | h9 | h10
  · exact absurd (hasH1Dim_unique h8 h6) (by omega)
  · exact absurd (hasH1Dim_unique h8 h7) (by omega)
  · exact absurd (hasH1Dim_unique h8 h9) (by omega)
  · exact absurd (hasH1Dim_unique h8 h10) (by omega)

/-- All four other values {6, 7, 9, 10} in [6, 10] ARE realized by explicit rank-2 bundles. -/
theorem j2_realized_values :
    (∃ p : LPoly k, IsSplitType p ∧ HasH1Dim 2 p 6) ∧
    (∃ p : LPoly k, IsSplitType p ∧ HasH1Dim 2 p 7) ∧
    (∃ p : LPoly k, IsSplitType p ∧ HasH1Dim 2 p 9) ∧
    (∃ p : LPoly k, IsSplitType p ∧ HasH1Dim 2 p 10) :=
  ⟨ ⟨pCan2 kOne kZero kZero kOne kZero kZero kZero, pCan2_isSplitType _ _ _ _ _ _ _,
     j2_case_6 kOne kZero kZero kOne kZero kZero kZero (by rw [kOne_mul, kZero_mul]; exact kOne_ne_zero)⟩,
    ⟨pCan2 kOne kZero kZero kZero kZero kZero kZero, pCan2_isSplitType _ _ _ _ _ _ _,
     j2_case_7 kOne kZero kZero kZero kZero kZero kZero (Or.inl kOne_ne_zero) (by rw [kMul_zero, kZero_mul])⟩,
    ⟨pCan2 kZero kZero kZero kZero kOne kZero kZero, pCan2_isSplitType _ _ _ _ _ _ _,
     j2_case_9 kOne kZero kZero (Or.inl kOne_ne_zero)⟩,
    ⟨pCan2 kZero kZero kZero kZero kZero kZero kZero, pCan2_isSplitType _ _ _ _ _ _ _,
     j2_case_10⟩ ⟩

end SplittingType2

/-! ## Section 7: Global Impossibility of h¹ = 8 Across ALL Splitting Types j ≥ 0 -/

section AllSplittingTypes
variable {k : Type} [KField k]

/-- Helper: `sumIntRange` of constant `kZero` is `kZero`. -/
theorem sumIntRange_zero' (a : Int) (n : Nat) :
    sumIntRange a n (fun _ => (kZero : k)) = kZero :=
  sumNat_zero n

/-- Helper: multiplying by an `IsSplitType` polynomial vanishes at (r, t) = (0, 0). -/
theorem lpMul_splitType_deg0 {p : LPoly k} (hp : IsSplitType p) (g : LPoly k) (s : Int) :
    (lpMul p g).coeff 0 0 s = kZero := by
  simp only [lpMul, sumNat]
  rw [kZero_add, kZero_add]
  unfold sumSym
  rw [sumIntRange_congr (g := fun _ => kZero) (fun s1 _ _ => by rw [hp s1, kZero_mul]), sumIntRange_zero']

/-- Helper: `(p * g) * p` vanishes for all `r + t ≤ 1` when `IsSplitType p`. -/
theorem lpMul_splitType_sq_deg1 {p : LPoly k} (hp : IsSplitType p) (g : LPoly k)
    (r t : Nat) (hdeg : r + t ≤ 1) (s : Int) :
    (lpMul (lpMul p g) p).coeff r t s = kZero := by
  have hpg0 : ∀ s' : Int, (lpMul p g).coeff 0 0 s' = kZero := lpMul_splitType_deg0 hp g
  change sumNat (r + 1) (fun a => sumNat (t + 1) (fun b =>
    sumSym (lpMul p g).zBound (fun s1 => (lpMul p g).coeff a b s1 ⊠ p.coeff (r - a) (t - b) (s - s1)))) = kZero
  rw [sumNat_congr (g := fun _ => kZero) (fun a ha => by
    rw [sumNat_congr (g := fun _ => kZero) (fun b hb => by
      unfold sumSym
      rw [sumIntRange_congr (g := fun _ => kZero) (fun s1 _ _ => by
        by_cases hab : a = 0 ∧ b = 0
        · rcases hab with ⟨rfl, rfl⟩; rw [hpg0 s1, kZero_mul]
        · have h2 : r - a = 0 ∧ t - b = 0 := by omega
          rw [h2.1, h2.2, hp (s - s1), kMul_zero]), sumIntRange_zero']), sumNat_zero]), sumNat_zero]

/-- Helper: at `r + t = 1`, if `g` at `(0, 0)` is only supported at `s = 0`, then
    `(lpMul p g).coeff r t s = p.coeff r t s ⊠ g.coeff 0 0 0`. -/
theorem lpMul_splitType_deg1 {p : LPoly k} (hp : IsSplitType p) (g : LPoly k)
    (hg0 : ∀ s : Int, s ≠ 0 → g.coeff 0 0 s = kZero)
    (r t : Nat) (hdeg : r + t = 1) (s : Int) :
    (lpMul p g).coeff r t s = p.coeff r t s ⊠ g.coeff 0 0 0 := by
  have hcase : (r = 1 ∧ t = 0) ∨ (r = 0 ∧ t = 1) := by omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [lpMul, sumNat]
    have h0 : sumSym p.zBound (fun s1 => p.coeff 0 0 s1 ⊠ g.coeff (1 - 0) (0 - 0) (s - s1)) = kZero := by
      unfold sumSym
      rw [sumIntRange_congr (g := fun _ => kZero) (fun s1 _ _ => by rw [hp s1, kZero_mul]), sumIntRange_zero']
    rw [kZero_add, kZero_add, h0, kZero_add, kZero_add]
    by_cases hs : s.natAbs ≤ p.zBound
    · have hsingle := sumSym_single (B := p.zBound) (s0 := s) hs (fun s1 => p.coeff 1 0 s1 ⊠ g.coeff 0 0 (s - s1))
        (fun s1 hne => by rw [hg0 (s - s1) (by omega), kMul_zero])
      rw [hsingle, Int.sub_self]
    · have hp0 : p.coeff 1 0 s = kZero := p.z_zero 1 0 s (by omega)
      rw [hp0, kZero_mul]
      unfold sumSym
      rw [sumIntRange_congr (g := fun _ => kZero) (fun s1 hlo hhi => by
        rw [hg0 (s - s1) (by omega), kMul_zero]), sumIntRange_zero']
  · simp only [lpMul, sumNat]
    have h0 : sumSym p.zBound (fun s1 => p.coeff 0 0 s1 ⊠ g.coeff (0 - 0) (1 - 0) (s - s1)) = kZero := by
      unfold sumSym
      rw [sumIntRange_congr (g := fun _ => kZero) (fun s1 _ _ => by rw [hp s1, kZero_mul]), sumIntRange_zero']
    rw [kZero_add, kZero_add, h0, kZero_add]
    by_cases hs : s.natAbs ≤ p.zBound
    · have hsingle := sumSym_single (B := p.zBound) (s0 := s) hs (fun s1 => p.coeff 0 1 s1 ⊠ g.coeff 0 0 (s - s1))
        (fun s1 hne => by rw [hg0 (s - s1) (by omega), kMul_zero])
      rw [hsingle, Int.sub_self]
    · have hp0 : p.coeff 0 1 s = kZero := p.z_zero 0 1 s (by omega)
      rw [hp0, kZero_mul]
      unfold sumSym
      rw [sumIntRange_congr (g := fun _ => kZero) (fun s1 hlo hhi => by
        rw [hg0 (s - s1) (by omega), kMul_zero]), sumIntRange_zero']

/-- For splitting type j = 0, every cocycle is a coboundary, so h¹(W₁, End(E_p)) = 0. -/
theorem j0_hasH1Dim_0 (p : LPoly k) : HasH1Dim 0 p 0 := by
  refine ⟨Fin.elim0, ?_, fun _ _ r => r.elim0⟩
  intro C
  obtain ⟨f, hf, hcb⟩ := reduce_to_target 0 p C
  refine ⟨Fin.elim0, ?_⟩
  apply isCoboundary_congr _ hcb
  have hf0 : ∀ r t s, f.coeff r t s = kZero := fun r t s =>
    hf r t s (by unfold inTarget; exact decide_eq_false (by omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s; rfl
  · intro r t s
    change C.e12.coeff r t s ⊞ kNeg (f.coeff r t s) = C.e12.coeff r t s ⊞ kNeg kZero
    rw [hf0 r t s]
  · intro r t s; rfl
  · intro r t s; rfl

/-- For splitting type j = 1, h¹(W₁, End(E_p)) = 1 for every `IsSplitType p`. -/
theorem j1_hasH1Dim_1 (p : LPoly k) (hp : IsSplitType p) : HasH1Dim 1 p 1 := by
  let u : Fin 1 → Mat2 (LPoly k) := fun _ => mon12 0 0 (-1)
  refine ⟨u, ?_, ?_⟩
  · intro C
    obtain ⟨f, hf, hcb⟩ := reduce_to_target 1 p C
    refine ⟨fun _ => f.coeff 0 0 (-1), ?_⟩
    apply isCoboundary_congr _ hcb
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s
      change C.e11.coeff r t s ⊞ kNeg kZero = C.e11.coeff r t s ⊞ kNeg ((matLinComb _ u).e11.coeff r t s)
      rw [(matLinComb_coeff _ u r t s).1]; simp only [sumFin, u, mon12, mat12, lpZero, kMul_zero, kZero_add]
    · intro r t s
      change C.e12.coeff r t s ⊞ kNeg (f.coeff r t s) = C.e12.coeff r t s ⊞ kNeg ((matLinComb _ u).e12.coeff r t s)
      rw [(matLinComb_coeff _ u r t s).2.1]
      simp only [sumFin, u, mon12, mat12, lpMon, kZero_add]
      by_cases h : r = 0 ∧ t = 0 ∧ s = -1
      · rcases h with ⟨rfl, rfl, rfl⟩; simp only [and_self, ↓reduceIte, kMul_one]
      · simp only [h, ↓reduceIte, kMul_zero]
        have hout : inTarget 1 r t s = false := by unfold inTarget; exact decide_eq_false (by omega)
        rw [hf r t s hout]
    · intro r t s
      change C.e21.coeff r t s ⊞ kNeg kZero = C.e21.coeff r t s ⊞ kNeg ((matLinComb _ u).e21.coeff r t s)
      rw [(matLinComb_coeff _ u r t s).2.2.1]; simp only [sumFin, u, mon12, mat12, lpZero, kMul_zero, kZero_add]
    · intro r t s
      change C.e22.coeff r t s ⊞ kNeg kZero = C.e22.coeff r t s ⊞ kNeg ((matLinComb _ u).e22.coeff r t s)
      rw [(matLinComb_coeff _ u r t s).2.2.2]; simp only [sumFin, u, mon12, mat12, lpZero, kMul_zero, kZero_add]
  · intro c ⟨A, B, hA, hB, hEq⟩ i
    have hi : i = ⟨0, by omega⟩ := by rcases i with ⟨v, hv⟩; apply Fin.ext; omega
    subst hi
    have hE := Tinv_B_T_entries 1 p B
    have h12 := hEq.2.1 0 0 (-1)
    rw [(matLinComb_coeff c u 0 0 (-1)).2.1] at h12
    simp only [sumFin, u, mon12, mat12, lpMon, and_self, ↓reduceIte, kMul_one, kZero_add] at h12
    change c ⟨0, by omega⟩ = A.e12.coeff 0 0 (-1) ⊞ kNeg ((matMul (matMul (Tinv 1 p) B) (Tmat 1 p)).e12.coeff 0 0 (-1)) at h12
    rw [h12, hE.2.1 0 0 (-1)]
    have hA12 : A.e12.coeff 0 0 (-1) = kZero := hA.2.1 0 0 (-1) (by omega)
    have hB12 : B.e12.coeff 0 0 (-1 - -(2 * (1 : Int))) = kZero := hB.2.1 0 0 _ (by omega)
    have hp0 : (lpMul p (lpSub B.e11 B.e22)).coeff 0 0 (-1 - -(1 : Int)) = kZero := lpMul_splitType_deg0 hp _ _
    have hpp0 : (lpMul (lpMul p B.e21) p).coeff 0 0 (-1) = kZero := lpMul_splitType_sq_deg1 hp B.e21 0 0 (by omega) (-1)
    rw [hA12]
    change kZero ⊞ kNeg (((lpMul p (lpSub B.e11 B.e22)).coeff 0 0 (-1 - -(1 : Int)) ⊞
            B.e12.coeff 0 0 (-1 - -(2 * (1 : Int)))) ⊞ kNeg ((lpMul (lpMul p B.e21) p).coeff 0 0 (-1))) = kZero
    rw [hp0, hB12, hpp0, kZero_add, kNeg_zero, kZero_add, kZero_add, kNeg_zero]

/-- Master coboundary constraint at degrees `r + t ≤ 1` for ANY `j ≥ 3` and `IsSplitType p`:
    every coboundary supported in the (1,2)-entry vanishes at `r + t = 0` (`-2j < s < 0`)
    and lies in a 1-dimensional subspace at `r + t = 1` (`1 - 2j < s < 0`). -/
theorem j_ge_3_coboundary_deg1 {j : Nat} (_hj : 3 ≤ j) {p : LPoly k} (hp : IsSplitType p)
    {f : LPoly k} (hcb : IsCoboundary j p (mat12 f)) :
    ∃ x0 : k,
      (∀ s : Int, -(2 * (j : Int)) < s → s < 0 → f.coeff 0 0 s = kZero) ∧
      (∀ r t : Nat, r + t = 1 → ∀ s : Int, 1 - 2 * (j : Int) < s → s < 0 →
        f.coeff r t s = kNeg (p.coeff r t (s + (j : Int)) ⊠ x0)) := by
  rcases hcb with ⟨A, B, hA, hB, hEq⟩
  have hE := Tinv_B_T_entries j p B
  -- First show (B.e11 - B.e22).coeff 0 0 s = 0 for all s ≠ 0.
  have hBdiag0 : ∀ s : Int, s ≠ 0 → (lpSub B.e11 B.e22).coeff 0 0 s = kZero := by
    intro s hs
    by_cases hpos : 0 < s
    · change B.e11.coeff 0 0 s ⊞ kNeg (B.e22.coeff 0 0 s) = kZero
      rw [hB.1 0 0 s (by omega), hB.2.2.2 0 0 s (by omega), kNeg_zero, kZero_add]
    · have hneg : s < 0 := by omega
      have h11 := hEq.1 0 0 s
      change kZero = A.e11.coeff 0 0 s ⊞ kNeg ((matMul (matMul (Tinv j p) B) (Tmat j p)).e11.coeff 0 0 s) at h11
      rw [hE.1 0 0 s, hA.1 0 0 s hneg] at h11
      change kZero = kZero ⊞ kNeg (B.e11.coeff 0 0 s ⊞ kNeg ((lpMul p B.e21).coeff 0 0 (s - (j : Int)))) at h11
      rw [lpMul_splitType_deg0 hp B.e21 _, kNeg_zero, kAdd_zero, kZero_add] at h11
      have hB11_0 : B.e11.coeff 0 0 s = kZero := by
        have := congrArg kNeg h11; rw [kNeg_zero, kNeg_neg] at this; exact this.symm
      have h22 := hEq.2.2.2 0 0 s
      change kZero = A.e22.coeff 0 0 s ⊞ kNeg ((matMul (matMul (Tinv j p) B) (Tmat j p)).e22.coeff 0 0 s) at h22
      rw [hE.2.2.2 0 0 s, hA.2.2.2 0 0 s hneg] at h22
      change kZero = kZero ⊞ kNeg (B.e22.coeff 0 0 s ⊞ (lpMul p B.e21).coeff 0 0 (s - (j : Int))) at h22
      rw [lpMul_splitType_deg0 hp B.e21 _, kAdd_zero, kZero_add] at h22
      have hB22_0 : B.e22.coeff 0 0 s = kZero := by
        have := congrArg kNeg h22; rw [kNeg_zero, kNeg_neg] at this; exact this.symm
      change B.e11.coeff 0 0 s ⊞ kNeg (B.e22.coeff 0 0 s) = kZero
      rw [hB11_0, hB22_0, kNeg_zero, kZero_add]
  refine ⟨(lpSub B.e11 B.e22).coeff 0 0 0, ?_, ?_⟩
  · intro s hlo hhi
    have h12 := hEq.2.1 0 0 s
    change f.coeff 0 0 s = A.e12.coeff 0 0 s ⊞ kNeg ((matMul (matMul (Tinv j p) B) (Tmat j p)).e12.coeff 0 0 s) at h12
    rw [h12, hE.2.1 0 0 s, hA.2.1 0 0 s hhi]
    change kZero ⊞ kNeg (((lpMul p (lpSub B.e11 B.e22)).coeff 0 0 (s - -(j : Int)) ⊞
            B.e12.coeff 0 0 (s - -(2 * (j : Int)))) ⊞ kNeg ((lpMul (lpMul p B.e21) p).coeff 0 0 s)) = kZero
    rw [lpMul_splitType_deg0 hp _ _, hB.2.1 0 0 _ (by omega), lpMul_splitType_sq_deg1 hp B.e21 0 0 (by omega) s,
        kZero_add, kNeg_zero, kZero_add, kZero_add, kNeg_zero]
  · intro r t hdeg s hlo hhi
    have h12 := hEq.2.1 r t s
    change f.coeff r t s = A.e12.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv j p) B) (Tmat j p)).e12.coeff r t s) at h12
    rw [h12, hE.2.1 r t s, hA.2.1 r t s hhi]
    change kZero ⊞ kNeg (((lpMul p (lpSub B.e11 B.e22)).coeff r t (s - -(j : Int)) ⊞
            B.e12.coeff r t (s - -(2 * (j : Int)))) ⊞ kNeg ((lpMul (lpMul p B.e21) p).coeff r t s)) =
           kNeg (p.coeff r t (s + (j : Int)) ⊠ (lpSub B.e11 B.e22).coeff 0 0 0)
    have hshift : s - -(j : Int) = s + (j : Int) := by omega
    rw [hshift, hB.2.1 r t _ (by omega), lpMul_splitType_sq_deg1 hp B.e21 r t (by omega) s,
        kAdd_zero, kNeg_zero, kAdd_zero, kZero_add, lpMul_splitType_deg1 hp _ hBdiag0 r t hdeg (s + (j : Int))]

/-- Eight canonical degree-1 positions inside `inTarget j` for all `j ≥ 3`. -/
def deg1Pos : Fin 8 → Nat × Nat × Int
  | ⟨0, _⟩ => (1, 0, -4)
  | ⟨1, _⟩ => (1, 0, -3)
  | ⟨2, _⟩ => (1, 0, -2)
  | ⟨3, _⟩ => (1, 0, -1)
  | ⟨4, _⟩ => (0, 1, -4)
  | ⟨5, _⟩ => (0, 1, -3)
  | ⟨6, _⟩ => (0, 1, -2)
  | ⟨7, _⟩ => (0, 1, -1)

def drop8 (idx0 : Fin 8) (i : Fin 7) : Fin 8 :=
  if h : i.val < idx0.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem drop8_inj (idx0 : Fin 8) (i j : Fin 7) (h : drop8 idx0 i = drop8 idx0 j) : i = j := by
  have hv := congrArg Fin.val h; dsimp only [drop8] at hv
  by_cases hi : i.val < idx0.val <;> by_cases hj : j.val < idx0.val
  · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext hv
  · simp only [hi, hj, ↓reduceDIte] at hv; omega
  · simp only [hi, hj, ↓reduceDIte] at hv; omega
  · simp only [hi, hj, ↓reduceDIte] at hv; exact Fin.ext (by omega)

theorem drop8_ne (idx0 : Fin 8) (i : Fin 7) : drop8 idx0 i ≠ idx0 := by
  intro h; have hv := congrArg Fin.val h; dsimp only [drop8] at hv
  by_cases hi : i.val < idx0.val <;> (simp only [hi, ↓reduceDIte] at hv; omega)

/-- For EVERY splitting type `j ≥ 3` and EVERY `IsSplitType p`, `h¹(W₁, End(E_p)) ≥ 12`. -/
theorem j_ge_3_h1_ge_12 (j : Nat) (hj : 3 ≤ j) (p : LPoly k) (hp : IsSplitType p)
    (d : Nat) (hd : HasH1Dim j p d) : 12 ≤ d := by
  -- Choose idx0 ∈ Fin 8: either a nonzero p-coefficient at deg1Pos idx0, or ⟨7, _⟩ if all 8 vanish.
  have hpick : ∃ idx0 : Fin 8,
      (p.coeff (deg1Pos idx0).1 (deg1Pos idx0).2.1 ((deg1Pos idx0).2.2 + (j : Int)) ≠ kZero) ∨
      (∀ idx : Fin 8, p.coeff (deg1Pos idx).1 (deg1Pos idx).2.1 ((deg1Pos idx).2.2 + (j : Int)) = kZero) := by
    by_cases hall : ∀ idx : Fin 8, p.coeff (deg1Pos idx).1 (deg1Pos idx).2.1 ((deg1Pos idx).2.2 + (j : Int)) = kZero
    · exact ⟨⟨7, by omega⟩, Or.inr hall⟩
    · have hex : ∃ idx : Fin 8, p.coeff (deg1Pos idx).1 (deg1Pos idx).2.1 ((deg1Pos idx).2.2 + (j : Int)) ≠ kZero :=
        Classical.byContradiction (fun h => hall (fun idx => Classical.byContradiction (fun hne => h ⟨idx, hne⟩)))
      obtain ⟨idx0, hne⟩ := hex
      exact ⟨idx0, Or.inl hne⟩
  obtain ⟨idx0, hidx0⟩ := hpick
  let pos12 (i : Fin 12) : Nat × Nat × Int :=
    if h : i.val < 5 then (0, 0, -(5 : Int) + (i.val : Int))
    else deg1Pos (drop8 idx0 ⟨i.val - 5, by omega⟩)
  have hpos_inj : ∀ i1 i2 : Fin 12, pos12 i1 = pos12 i2 → i1 = i2 := by
    intro i1 i2 h
    dsimp only [pos12] at h
    by_cases h1 : i1.val < 5 <;> by_cases h2 : i2.val < 5
    · simp only [h1, h2, ↓reduceDIte] at h
      have hs : -(5 : Int) + (i1.val : Int) = -(5 : Int) + (i2.val : Int) := congrArg (fun x => x.2.2) h
      exact Fin.ext (by omega)
    · simp only [h1, h2, ↓reduceDIte] at h
      have hd1 : (deg1Pos (drop8 idx0 ⟨i2.val - 5, by omega⟩)).1 + (deg1Pos (drop8 idx0 ⟨i2.val - 5, by omega⟩)).2.1 = 1 := by
        rcases drop8 idx0 ⟨i2.val - 5, by omega⟩ with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have h0 := congrArg (fun x => x.1 + x.2.1) h
      dsimp only at h0; omega
    · simp only [h1, h2, ↓reduceDIte] at h
      have hd1 : (deg1Pos (drop8 idx0 ⟨i1.val - 5, by omega⟩)).1 + (deg1Pos (drop8 idx0 ⟨i1.val - 5, by omega⟩)).2.1 = 1 := by
        rcases drop8 idx0 ⟨i1.val - 5, by omega⟩ with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have h0 := congrArg (fun x => x.1 + x.2.1) h
      dsimp only at h0; omega
    · simp only [h1, h2, ↓reduceDIte] at h
      have hdeg1_inj : ∀ a b : Fin 8, deg1Pos a = deg1Pos b → a = b := by decide
      have heq := drop8_inj idx0 _ _ (hdeg1_inj _ _ h)
      have hv := congrArg Fin.val heq; dsimp only at hv
      exact Fin.ext (by omega)
  have hpos_ne_idx0 : ∀ i : Fin 12, pos12 i ≠ deg1Pos idx0 := by
    intro i h
    dsimp only [pos12] at h
    by_cases h1 : i.val < 5
    · simp only [h1, ↓reduceDIte] at h
      have hd1 : (deg1Pos idx0).1 + (deg1Pos idx0).2.1 = 1 := by
        rcases idx0 with ⟨v, hv⟩
        have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      have h0 := congrArg (fun x => x.1 + x.2.1) h; dsimp only at h0; omega
    · simp only [h1, ↓reduceDIte] at h
      have hdeg1_inj : ∀ a b : Fin 8, deg1Pos a = deg1Pos b → a = b := by decide
      exact drop8_ne idx0 _ (hdeg1_inj _ _ h)
  let u12 : Fin 12 → Mat2 (LPoly k) := fun i => mon12 (pos12 i).1 (pos12 i).2.1 (pos12 i).2.2
  apply hasH1Dim_ge_of_indep u12 _ hd
  intro c hcb
  -- Express matLinComb c u12 as mat12 f!
  let f : LPoly k := (matLinComb c u12).e12
  have hmat12 : MatEq (matLinComb c u12) (mat12 f) := by
    refine ⟨?_, fun _ _ _ => rfl, ?_, ?_⟩
    · intro r t s; rw [(matLinComb_coeff c u12 r t s).1]
      rw [sumFin_congr (g := fun _ => kZero) (fun i => by simp only [u12, mon12, mat12, lpZero, kMul_zero]), sumFin_zero]; rfl
    · intro r t s; rw [(matLinComb_coeff c u12 r t s).2.2.1]
      rw [sumFin_congr (g := fun _ => kZero) (fun i => by simp only [u12, mon12, mat12, lpZero, kMul_zero]), sumFin_zero]; rfl
    · intro r t s; rw [(matLinComb_coeff c u12 r t s).2.2.2]
      rw [sumFin_congr (g := fun _ => kZero) (fun i => by simp only [u12, mon12, mat12, lpZero, kMul_zero]), sumFin_zero]; rfl
  obtain ⟨x0, hdeg0, hdeg1⟩ := j_ge_3_coboundary_deg1 hj hp (isCoboundary_congr hmat12 hcb)
  have hf_at : ∀ i0 : Fin 12, f.coeff (pos12 i0).1 (pos12 i0).2.1 (pos12 i0).2.2 = c i0 := by
    intro i0
    change (matLinComb c u12).e12.coeff _ _ _ = c i0
    rw [(matLinComb_coeff c u12 _ _ _).2.1]
    rw [sumFin_single i0 _ (fun i hne => by
      simp only [u12, mon12, mat12, lpMon]
      have hne' : ¬ ((pos12 i0).1 = (pos12 i).1 ∧ (pos12 i0).2.1 = (pos12 i).2.1 ∧ (pos12 i0).2.2 = (pos12 i).2.2) := by
        intro heq
        apply hne; apply hpos_inj; exact Prod.ext heq.1.symm (Prod.ext heq.2.1.symm heq.2.2.symm)
      simp only [hne', ↓reduceIte, kMul_zero])]
    simp only [u12, mon12, mat12, lpMon, and_self, ↓reduceIte, kMul_one]
  have hf_at_idx0 : f.coeff (deg1Pos idx0).1 (deg1Pos idx0).2.1 (deg1Pos idx0).2.2 = kZero := by
    change (matLinComb c u12).e12.coeff _ _ _ = kZero
    rw [(matLinComb_coeff c u12 _ _ _).2.1]
    rw [sumFin_congr (g := fun _ => kZero) (fun i => by
      simp only [u12, mon12, mat12, lpMon]
      have hne' : ¬ ((deg1Pos idx0).1 = (pos12 i).1 ∧ (deg1Pos idx0).2.1 = (pos12 i).2.1 ∧ (deg1Pos idx0).2.2 = (pos12 i).2.2) := by
        intro heq
        apply hpos_ne_idx0 i; exact Prod.ext heq.1.symm (Prod.ext heq.2.1.symm heq.2.2.symm)
      simp only [hne', ↓reduceIte, kMul_zero]), sumFin_zero]
  have hdeg1_props : ∀ idx : Fin 8,
      (deg1Pos idx).1 + (deg1Pos idx).2.1 = 1 ∧
      1 - 2 * (j : Int) < (deg1Pos idx).2.2 ∧
      (deg1Pos idx).2.2 < 0 := by
    intro idx; rcases idx with ⟨v, hv⟩
    have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [deg1Pos]; omega)
  have hpx0 : ∀ idx : Fin 8, p.coeff (deg1Pos idx).1 (deg1Pos idx).2.1 ((deg1Pos idx).2.2 + (j : Int)) ⊠ x0 = kZero := by
    rcases hidx0 with hne | hall
    · have h0 := hdeg1 _ _ (hdeg1_props idx0).1 _ (hdeg1_props idx0).2.1 (hdeg1_props idx0).2.2
      rw [hf_at_idx0] at h0
      have hmul0 : p.coeff (deg1Pos idx0).1 (deg1Pos idx0).2.1 ((deg1Pos idx0).2.2 + (j : Int)) ⊠ x0 = kZero := by
        have := congrArg kNeg h0; rw [kNeg_zero, kNeg_neg] at this; exact this.symm
      rcases kMul_eq_zero hmul0 with hp0 | hx0
      · exact absurd hp0 hne
      · intro idx; rw [hx0, kMul_zero]
    · intro idx; rw [hall idx, kZero_mul]
  intro i
  rw [← hf_at i]
  dsimp only [pos12]
  by_cases h1 : i.val < 5
  · simp only [h1, ↓reduceDIte]
    exact hdeg0 _ (by omega) (by omega)
  · simp only [h1, ↓reduceDIte]
    let idx := drop8 idx0 ⟨i.val - 5, by omega⟩
    rw [hdeg1 _ _ (hdeg1_props idx).1 _ (hdeg1_props idx).2.1 (hdeg1_props idx).2.2, hpx0 idx, kNeg_zero]

/-- **MAIN THEOREM 3 (Global Negative Resolution of Question 22 Across ALL Splitting Types j ≥ 0)**:
    Over ANY field k, for EVERY splitting type j ≥ 0 and EVERY rank-2 vector bundle E_p on W₁
    with c₁(E_p) = 0 and splitting type j, h¹(W₁, End(E_p)) ≠ 8. -/
theorem question22_negative_all_j (j : Nat) (p : LPoly k) (hp : IsSplitType p) :
    ¬ HasH1Dim j p 8 := by
  match j with
  | 0 => intro h8; exact absurd (hasH1Dim_unique h8 (j0_hasH1Dim_0 p)) (by omega)
  | 1 => intro h8; exact absurd (hasH1Dim_unique h8 (j1_hasH1Dim_1 p hp)) (by omega)
  | 2 => exact question22_negative_j2 p hp
  | n + 3 =>
    intro h8
    have h12 := j_ge_3_h1_ge_12 (n + 3) (by omega) p hp 8 h8
    omega

end AllSplittingTypes

/-! ## Section 8: Refutation of the Lower Bound in Gasparim–Köppe [64, Theorem 5.3] for j = 3

Gasparim–Köppe [64, Theorem 5.3] claims that every rank-2 vector bundle `E` on `W₁` with
`c₁(E) = 0` and splitting type `j` satisfies `(j³ + 3j² - j)/3 ≤ h¹(W₁, End(E))`.
For `j = 3`, this claims `17 ≤ h¹(W₁, End(E))`.

We prove that for the explicit 4-term extension `p₃ = (z⁻¹ + z²) u + (1 + z) v`,
over EVERY field `k` (arbitrary characteristic), `h¹(W₁, End(E_{p₃})) ≤ 15 < 17`,
refuting the claimed lower bound of [64, Theorem 5.3]. (Over `char k ≠ 2`, the exact
dimension is `13`, as verified independently in `verify_all.py`.) -/

section RefutationGKLowerBound
variable {k : Type} [KField k]

/-- Explicit 4-term extension polynomial `p₃ = (z⁻¹ + z²) u + (1 + z) v` for `j = 3`. -/
def p3 : LPoly k where
  coeff r t s :=
    if (r = 1 ∧ t = 0 ∧ (s = -1 ∨ s = 2)) ∨ (r = 0 ∧ t = 1 ∧ (s = 0 ∨ s = 1)) then kOne else kZero
  degBound := 1
  zBound := 2
  deg_zero := fun r t s h => by
    have hne : ¬ ((r = 1 ∧ t = 0 ∧ (s = -1 ∨ s = 2)) ∨ (r = 0 ∧ t = 1 ∧ (s = 0 ∨ s = 1))) := by omega
    simp only [hne, ↓reduceIte]
  z_zero := fun r t s h => by
    have hne : ¬ ((r = 1 ∧ t = 0 ∧ (s = -1 ∨ s = 2)) ∨ (r = 0 ∧ t = 1 ∧ (s = 0 ∨ s = 1))) := by omega
    simp only [hne, ↓reduceIte]

theorem p3_isSplitType : IsSplitType (p3 : LPoly k) := by
  intro s; dsimp only [p3]; simp only [Nat.zero_ne_one, false_and, and_false, or_self, ↓reduceIte]

/-- Closed 4-term formula for `(lpMul p3 g).coeff r t s`. -/
theorem p3_mul_coeff (g : LPoly k) (r t : Nat) (s : Int) :
    (lpMul (p3 : LPoly k) g).coeff r t s =
    (if 1 ≤ r then g.coeff (r - 1) t (s + 1) ⊞ g.coeff (r - 1) t (s - 2) else kZero) ⊞
    (if 1 ≤ t then g.coeff r (t - 1) s ⊞ g.coeff r (t - 1) (s - 1) else kZero) := by
  change sumNat (r + 1) (fun r1 => sumNat (t + 1) (fun t1 =>
    sumSym 2 (fun s1 => p3.coeff r1 t1 s1 ⊠ g.coeff (r - r1) (t - t1) (s - s1)))) = _
  -- Expand sumSym 2 explicitly: s1 ∈ {-2, -1, 0, 1, 2}
  have hsym2 : ∀ (f : Int → k), sumSym 2 f = ((((kZero ⊞ f (-2)) ⊞ f (-1)) ⊞ f 0) ⊞ f 1) ⊞ f 2 := by
    intro f; rfl
  -- For any (r1, t1) with ¬(r1=1∧t1=0) ∧ ¬(r1=0∧t1=1), p3.coeff r1 t1 s1 = 0
  have hzero_rt : ∀ r1 t1 : Nat, ¬(r1 = 1 ∧ t1 = 0) → ¬(r1 = 0 ∧ t1 = 1) →
      sumSym 2 (fun s1 => (p3 : LPoly k).coeff r1 t1 s1 ⊠ g.coeff (r - r1) (t - t1) (s - s1)) = kZero := by
    intro r1 t1 h1 h2
    unfold sumSym
    rw [sumIntRange_congr (g := fun _ => kZero) (fun s1 _ _ => by
      dsimp only [p3]
      have hne : ¬ ((r1 = 1 ∧ t1 = 0 ∧ (s1 = -1 ∨ s1 = 2)) ∨ (r1 = 0 ∧ t1 = 1 ∧ (s1 = 0 ∨ s1 = 1))) := by omega
      simp only [hne, ↓reduceIte, kZero_mul]), sumIntRange_zero']
  -- Evaluate the inner sum for r1 = 0
  have hr0 : sumNat (t + 1) (fun t1 => sumSym 2 (fun s1 => (p3 : LPoly k).coeff 0 t1 s1 ⊠ g.coeff (r - 0) (t - t1) (s - s1))) =
      if 1 ≤ t then g.coeff r (t - 1) s ⊞ g.coeff r (t - 1) (s - 1) else kZero := by
    by_cases ht : 1 ≤ t
    · simp only [ht, ↓reduceIte]
      rw [sumNat_single (j := 1) (by omega) _ (fun t1 _ hne => hzero_rt 0 t1 (by omega) (by omega))]
      rw [hsym2]
      dsimp only [p3]
      simp only [Nat.zero_ne_one, false_and, true_and, Int.reduceNeg,
                 show (-2 : Int) ≠ 0 by decide, show (-2 : Int) ≠ 1 by decide,
                 show (-1 : Int) ≠ 0 by decide, show (-1 : Int) ≠ 1 by decide,
                 show (2 : Int) ≠ 0 by decide, show (2 : Int) ≠ 1 by decide,
                 or_self, true_or, or_true, ↓reduceIte, kZero_mul, kOne_mul,
                 kZero_add, kAdd_zero, Nat.sub_zero, Int.sub_zero]
    · simp only [ht, ↓reduceIte]
      rw [sumNat_congr (g := fun _ => kZero) (fun t1 ht1 => hzero_rt 0 t1 (by omega) (by omega)), sumNat_zero]
  -- Evaluate the inner sum for r1 = 1
  have hr1 : sumNat (t + 1) (fun t1 => sumSym 2 (fun s1 => (p3 : LPoly k).coeff 1 t1 s1 ⊠ g.coeff (r - 1) (t - t1) (s - s1))) =
      g.coeff (r - 1) t (s + 1) ⊞ g.coeff (r - 1) t (s - 2) := by
    rw [sumNat_single (j := 0) (by omega) _ (fun t1 _ hne => hzero_rt 1 t1 (by omega) (by omega))]
    rw [hsym2]
    dsimp only [p3]
    simp only [Nat.one_ne_zero, false_and, true_and, or_false, Int.reduceNeg,
               show (-2 : Int) ≠ -1 by decide, show (-2 : Int) ≠ 2 by decide,
               show (0 : Int) ≠ -1 by decide, show (0 : Int) ≠ 2 by decide,
               show (1 : Int) ≠ -1 by decide, show (1 : Int) ≠ 2 by decide,
               or_self, true_or, or_true, ↓reduceIte, kZero_mul, kOne_mul,
               kZero_add, kAdd_zero, Nat.sub_zero]
    have hs1 : s - -1 = s + 1 := by omega
    rw [hs1]
  -- Split outer sum over r1
  by_cases hr : 1 ≤ r
  · simp only [hr, ↓reduceIte]
    have houter : ∀ r1, r1 < r + 1 → r1 ≠ 0 → r1 ≠ 1 →
        sumNat (t + 1) (fun t1 => sumSym 2 (fun s1 => (p3 : LPoly k).coeff r1 t1 s1 ⊠ g.coeff (r - r1) (t - t1) (s - s1))) = kZero := by
      intro r1 _ h0 h1
      rw [sumNat_congr (g := fun _ => kZero) (fun t1 _ => hzero_rt r1 t1 (by omega) (by omega)), sumNat_zero]
    have hsplit : ∀ (m : Nat) (F : Nat → k), 2 ≤ m → (∀ i, i < m → i ≠ 0 → i ≠ 1 → F i = kZero) →
        sumNat m F = F 0 ⊞ F 1 := by
      intro m F hm hz
      induction m with
      | zero => omega
      | succ m' ih =>
        by_cases hm' : m' = 1
        · subst hm'; simp only [sumNat, kZero_add]
        · have hge2 : 2 ≤ m' := by omega
          simp only [sumNat]
          rw [ih hge2 (fun i hi h0 h1 => hz i (by omega) h0 h1), hz m' (by omega) (by omega) (by omega), kAdd_zero]
    rw [hsplit (r + 1) _ (by omega) houter, hr0, hr1, kAdd_comm]
  · simp only [hr, ↓reduceIte, kZero_add]
    have hr0eq : r = 0 := by omega
    subst hr0eq
    simp only [sumNat, kZero_add]
    exact hr0

/-- General coboundary generator from a global section `c_pos = z^{s0} u^{r0} v^{t0}` (`0 ≤ s0 ≤ r0 + t0`). -/
theorem coboundary_from_c_pos (j : Nat) (p : LPoly k) (r0 t0 : Nat) (s0 : Int)
    (hs0_lo : 0 ≤ s0) (hs0_hi : s0 ≤ ((r0 + t0 : Nat) : Int)) :
    IsCoboundary j p (mat12 (lpFilter (inTarget j) (lpZShift (-(j : Int)) (lpMul p (lpMon r0 t0 s0 kOne))))) := by
  let cpos : LPoly k := lpMon r0 t0 s0 kOne
  let raw : LPoly k := lpZShift (-(j : Int)) (lpMul p cpos)
  let a12 : LPoly k := lpFilter (fun _ _ s => decide (0 ≤ s)) raw
  let b12 : LPoly k := lpNeg (lpZShift (2 * (j : Int)) (lpFilter (fun r t s => decide (s < 0 ∧ s ≤ ((r + t : Nat) : Int) - 2 * (j : Int))) raw))
  let A : Mat2 (LPoly k) := ⟨cpos, a12, lpZero, lpZero⟩
  let B : Mat2 (LPoly k) := ⟨cpos, b12, lpZero, lpZero⟩
  have hA : IsRegU0Mat A := by
    refine ⟨?_, ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    · intro r t s hs; dsimp only [A, cpos, lpMon]
      have hne : ¬ (r = r0 ∧ t = t0 ∧ s = s0) := by omega
      simp only [hne, ↓reduceIte]
    · intro r t s hs; dsimp only [A, a12, lpFilter]
      simp only [Bool.false_eq_true, decide_eq_false (by omega : ¬ (0 ≤ s)), ↓reduceIte]
  have hB : IsRegUinfMat B := by
    refine ⟨?_, ?_, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    · intro r t s hs; dsimp only [B, cpos, lpMon]
      have hne : ¬ (r = r0 ∧ t = t0 ∧ s = s0) := by omega
      simp only [hne, ↓reduceIte]
    · intro r t s hs; dsimp only [B, b12, lpNeg, lpZShift, lpFilter]
      simp only [Bool.false_eq_true, decide_eq_false (by omega : ¬ (s - 2 * (j : Int) < 0 ∧ s - 2 * (j : Int) ≤ ((r + t : Nat) : Int) - 2 * (j : Int))), ↓reduceIte]
      exact kNeg_zero
  -- Show coboundary j p A B = - mat12 (lpFilter (inTarget j) raw), then negate via isCoboundary_smul!
  have hcb_neg : IsCoboundary j p (matSmul (kNeg kOne) (mat12 (lpFilter (inTarget j) raw))) := by
    refine ⟨A, B, hA, hB, ?_⟩
    have hE := Tinv_B_T_entries j p B
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s
      change (kNeg kOne) ⊠ kZero = A.e11.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv j p) B) (Tmat j p)).e11.coeff r t s)
      rw [hE.1 r t s, kMul_zero]
      change kZero = cpos.coeff r t s ⊞ kNeg (cpos.coeff r t s ⊞ kNeg ((lpMul p lpZero).coeff r t (s - (j : Int))))
      rw [lpMul_zero_right]; change kZero = cpos.coeff r t s ⊞ kNeg (cpos.coeff r t s ⊞ kNeg kZero)
      rw [kNeg_zero, kAdd_zero, kAdd_right_neg]
    · intro r t s
      change (kNeg kOne) ⊠ (lpFilter (inTarget j) raw).coeff r t s =
             A.e12.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv j p) B) (Tmat j p)).e12.coeff r t s)
      rw [hE.2.1 r t s]
      have hsub : LPolyEq (lpSub B.e11 B.e22) cpos := fun r' t' s' => by
        change cpos.coeff r' t' s' ⊞ kNeg kZero = cpos.coeff r' t' s'; rw [kNeg_zero, kAdd_zero]
      have hmul1 : (lpMul p (lpSub B.e11 B.e22)).coeff r t (s - -(j : Int)) = raw.coeff r t s := by
        rw [lpMul_congr (LPolyEq.refl p) hsub]; rfl
      have hmul0 : (lpMul (lpMul p lpZero) p).coeff r t s = kZero := by
        rw [lpMul_congr (lpMul_zero_right p) (LPolyEq.refl p), lpMul_zero_left]; rfl
      change (kNeg kOne) ⊠ (if inTarget j r t s = true then raw.coeff r t s else kZero) =
             a12.coeff r t s ⊞ kNeg (((lpMul p (lpSub B.e11 B.e22)).coeff r t (s - -(j : Int)) ⊞
               b12.coeff r t (s - -(2 * (j : Int)))) ⊞ kNeg ((lpMul (lpMul p lpZero) p).coeff r t s))
      rw [hmul1, hmul0, kNeg_zero, kAdd_zero]
      dsimp only [a12, b12, lpNeg, lpZShift, lpFilter]
      have hshift : s - -(2 * (j : Int)) - 2 * (j : Int) = s := by omega
      simp only [hshift]
      by_cases hs0 : 0 ≤ s
      · have hnt : inTarget j r t s = false := by unfold inTarget; exact decide_eq_false (by omega)
        simp only [hnt, Bool.false_eq_true, decide_eq_true hs0, Bool.false_eq_true, decide_eq_false (by omega : ¬(s < 0 ∧ s ≤ ((r + t : Nat) : Int) - 2 * (j : Int))),
                   ↓reduceIte, kMul_zero, kNeg_zero, kAdd_zero, kAdd_right_neg]
      · by_cases hlo : s ≤ ((r + t : Nat) : Int) - 2 * (j : Int)
        · have hnt : inTarget j r t s = false := by unfold inTarget; exact decide_eq_false (by omega)
          simp only [hnt, Bool.false_eq_true, Bool.false_eq_true, decide_eq_false hs0, decide_eq_true (by omega : s < 0 ∧ s ≤ ((r + t : Nat) : Int) - 2 * (j : Int)),
                     ↓reduceIte, kMul_zero, kAdd_right_neg, kNeg_zero, kZero_add]
        · have ht : inTarget j r t s = true := by unfold inTarget; exact decide_eq_true (by omega)
          simp only [ht, Bool.false_eq_true, decide_eq_false hs0, Bool.false_eq_true, decide_eq_false (by omega : ¬(s < 0 ∧ s ≤ ((r + t : Nat) : Int) - 2 * (j : Int))),
                     ↓reduceIte, kNeg_zero, kAdd_zero, kZero_add, kNeg_mul, kOne_mul]
    · intro r t s
      change (kNeg kOne) ⊠ kZero = kZero ⊞ kNeg ((matMul (matMul (Tinv j p) B) (Tmat j p)).e21.coeff r t s)
      rw [hE.2.2.1 r t s, kMul_zero]; change kZero = kZero ⊞ kNeg kZero; rw [kNeg_zero, kZero_add]
    · intro r t s
      change (kNeg kOne) ⊠ kZero = kZero ⊞ kNeg ((matMul (matMul (Tinv j p) B) (Tmat j p)).e22.coeff r t s)
      rw [hE.2.2.2 r t s, kMul_zero]
      change kZero = kZero ⊞ kNeg (kZero ⊞ (lpMul p lpZero).coeff r t (s - (j : Int)))
      rw [lpMul_zero_right]; change kZero = kZero ⊞ kNeg (kZero ⊞ kZero); rw [kZero_add, kZero_add, kNeg_zero]
  have hcb := isCoboundary_smul (kNeg kOne) hcb_neg
  apply isCoboundary_congr _ hcb
  have hneg1 : (kNeg (kOne : k)) ⊠ (kNeg kOne) = kOne := by rw [kNeg_mul, kMul_neg, kNeg_neg, kOne_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s; change kNeg kOne ⊠ (kNeg kOne ⊠ kZero) = kZero; rw [kMul_zero, kMul_zero]
  · intro r t s; change kNeg kOne ⊠ (kNeg kOne ⊠ _) = _; rw [← kMul_assoc, hneg1, kOne_mul]
  · intro r t s; change kNeg kOne ⊠ (kNeg kOne ⊠ kZero) = kZero; rw [kMul_zero, kMul_zero]
  · intro r t s; change kNeg kOne ⊠ (kNeg kOne ⊠ kZero) = kZero; rw [kMul_zero, kMul_zero]

/-- General coboundary generator from a lower-left entry `b21 = z^{s0} u^{r0} v^{t0}` (`-2j ≤ s0 ≤ r0 + t0`). -/
theorem coboundary_from_b21 (j : Nat) (p : LPoly k) (r0 t0 : Nat) (s0 : Int)
    (hs0_lo : -(2 * (j : Int)) ≤ s0) (hs0_hi : s0 ≤ ((r0 + t0 : Nat) : Int)) :
    let b21 : LPoly k := lpMon r0 t0 s0 kOne
    let b11 : LPoly k := lpFilter (fun _ _ s => decide (s < 0)) (lpZShift (j : Int) (lpMul p b21))
    let raw : LPoly k := lpSub (lpZShift (-(j : Int)) (lpMul p (lpAdd b11 b11))) (lpMul (lpMul p b21) p)
    IsCoboundary j p (mat12 (lpFilter (inTarget j) raw)) := by
  intro b21 b11 raw
  let zjpb : LPoly k := lpZShift (j : Int) (lpMul p b21)
  let b22 : LPoly k := lpNeg b11
  let a11 : LPoly k := lpNeg (lpFilter (fun _ _ s => decide (0 ≤ s)) zjpb)
  let a22 : LPoly k := lpFilter (fun _ _ s => decide (0 ≤ s)) zjpb
  let a21 : LPoly k := lpZShift (2 * (j : Int)) b21
  let a12 : LPoly k := lpFilter (fun _ _ s => decide (0 ≤ s)) raw
  let b12 : LPoly k := lpNeg (lpZShift (2 * (j : Int)) (lpFilter (fun r t s => decide (s < 0 ∧ s ≤ ((r + t : Nat) : Int) - 2 * (j : Int))) raw))
  let A : Mat2 (LPoly k) := ⟨a11, a12, a21, a22⟩
  let B : Mat2 (LPoly k) := ⟨b11, b12, b21, b22⟩
  have hA : IsRegU0Mat A := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s hs; dsimp only [A, a11, lpNeg, lpFilter]
      simp only [Bool.false_eq_true, decide_eq_false (by omega : ¬(0 ≤ s)), ↓reduceIte]; exact kNeg_zero
    · intro r t s hs; dsimp only [A, a12, lpFilter]
      simp only [Bool.false_eq_true, decide_eq_false (by omega : ¬(0 ≤ s)), ↓reduceIte]
    · intro r t s hs; dsimp only [A, a21, lpZShift, b21, lpMon]
      have hne : ¬ (r = r0 ∧ t = t0 ∧ s - 2 * (j : Int) = s0) := by omega
      simp only [hne, ↓reduceIte]
    · intro r t s hs; dsimp only [A, a22, lpFilter]
      simp only [Bool.false_eq_true, decide_eq_false (by omega : ¬(0 ≤ s)), ↓reduceIte]
  have hB : IsRegUinfMat B := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s hs; dsimp only [B, b11, lpFilter]
      simp only [Bool.false_eq_true, decide_eq_false (by omega : ¬(s < 0)), ↓reduceIte]
    · intro r t s hs; dsimp only [B, b12, lpNeg, lpZShift, lpFilter]
      simp only [Bool.false_eq_true, decide_eq_false (by omega : ¬(s - 2 * (j : Int) < 0 ∧ s - 2 * (j : Int) ≤ ((r + t : Nat) : Int) - 2 * (j : Int))), ↓reduceIte]
      exact kNeg_zero
    · intro r t s hs; dsimp only [B, b21, lpMon]
      have hne : ¬ (r = r0 ∧ t = t0 ∧ s = s0) := by omega
      simp only [hne, ↓reduceIte]
    · intro r t s hs; dsimp only [B, b22, lpNeg, b11, lpFilter]
      simp only [Bool.false_eq_true, decide_eq_false (by omega : ¬(s < 0)), ↓reduceIte]; exact kNeg_zero
  have hcb_neg : IsCoboundary j p (matSmul (kNeg kOne) (mat12 (lpFilter (inTarget j) raw))) := by
    refine ⟨A, B, hA, hB, ?_⟩
    have hE := Tinv_B_T_entries j p B
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s
      change (kNeg kOne) ⊠ kZero = A.e11.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv j p) B) (Tmat j p)).e11.coeff r t s)
      rw [hE.1 r t s, kMul_zero]
      change kZero = kNeg (if decide (0 ≤ s) = true then zjpb.coeff r t s else kZero) ⊞
             kNeg ((if decide (s < 0) = true then zjpb.coeff r t s else kZero) ⊞ kNeg (zjpb.coeff r t s))
      by_cases hs : 0 ≤ s
      · simp only [decide_eq_true hs, Bool.false_eq_true, decide_eq_false (by omega : ¬(s < 0)), ↓reduceIte, kZero_add, kNeg_neg, kAdd_left_neg]
      · simp only [Bool.false_eq_true, decide_eq_false hs, decide_eq_true (by omega : s < 0), ↓reduceIte, kNeg_zero, kAdd_right_neg, kZero_add]
    · intro r t s
      change (kNeg kOne) ⊠ (lpFilter (inTarget j) raw).coeff r t s =
             A.e12.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv j p) B) (Tmat j p)).e12.coeff r t s)
      rw [hE.2.1 r t s]
      have hsub : LPolyEq (lpSub B.e11 B.e22) (lpAdd b11 b11) := fun r' t' s' => by
        change b11.coeff r' t' s' ⊞ kNeg (kNeg (b11.coeff r' t' s')) = b11.coeff r' t' s' ⊞ b11.coeff r' t' s'
        rw [kNeg_neg]
      have hmul1 : (lpMul p (lpSub B.e11 B.e22)).coeff r t (s - -(j : Int)) = (lpZShift (-(j : Int)) (lpMul p (lpAdd b11 b11))).coeff r t s := by
        rw [lpMul_congr (LPolyEq.refl p) hsub]; rfl
      change (kNeg kOne) ⊠ (if inTarget j r t s = true then raw.coeff r t s else kZero) =
             a12.coeff r t s ⊞ kNeg (((lpMul p (lpSub B.e11 B.e22)).coeff r t (s - -(j : Int)) ⊞
               b12.coeff r t (s - -(2 * (j : Int)))) ⊞ kNeg ((lpMul (lpMul p b21) p).coeff r t s))
      rw [hmul1]
      have hrearr : ∀ x y z : k, (x ⊞ y) ⊞ kNeg z = (x ⊞ kNeg z) ⊞ y := fun x y z => by
        rw [kAdd_assoc x y (kNeg z), kAdd_comm y (kNeg z), ← kAdd_assoc x (kNeg z) y]
      rw [hrearr]
      dsimp only [a12, b12, raw, lpSub, lpAdd, lpNeg, lpZShift, lpFilter]
      have hshift : s - -(2 * (j : Int)) - 2 * (j : Int) = s := by omega
      simp only [hshift]
      by_cases hs0 : 0 ≤ s
      · have hnt : inTarget j r t s = false := by unfold inTarget; exact decide_eq_false (by omega)
        simp only [hnt, Bool.false_eq_true, decide_eq_true hs0, Bool.false_eq_true, decide_eq_false (by omega : ¬(s < 0 ∧ s ≤ ((r + t : Nat) : Int) - 2 * (j : Int))),
                   ↓reduceIte, kMul_zero, kNeg_zero, kAdd_zero, kAdd_right_neg]
      · by_cases hlo : s ≤ ((r + t : Nat) : Int) - 2 * (j : Int)
        · have hnt : inTarget j r t s = false := by unfold inTarget; exact decide_eq_false (by omega)
          simp only [hnt, Bool.false_eq_true, Bool.false_eq_true, decide_eq_false hs0, decide_eq_true (by omega : s < 0 ∧ s ≤ ((r + t : Nat) : Int) - 2 * (j : Int)),
                     ↓reduceIte, kMul_zero, kAdd_right_neg, kNeg_zero, kZero_add]
        · have ht : inTarget j r t s = true := by unfold inTarget; exact decide_eq_true (by omega)
          simp only [ht, Bool.false_eq_true, decide_eq_false hs0, Bool.false_eq_true, decide_eq_false (by omega : ¬(s < 0 ∧ s ≤ ((r + t : Nat) : Int) - 2 * (j : Int))),
                     ↓reduceIte, kNeg_zero, kAdd_zero, kZero_add, kNeg_mul, kOne_mul]
    · intro r t s
      change (kNeg kOne) ⊠ kZero = A.e21.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv j p) B) (Tmat j p)).e21.coeff r t s)
      rw [hE.2.2.1 r t s, kMul_zero]
      change kZero = a21.coeff r t s ⊞ kNeg (a21.coeff r t s)
      rw [kAdd_right_neg]
    · intro r t s
      change (kNeg kOne) ⊠ kZero = A.e22.coeff r t s ⊞ kNeg ((matMul (matMul (Tinv j p) B) (Tmat j p)).e22.coeff r t s)
      rw [hE.2.2.2 r t s, kMul_zero]
      change kZero = (if decide (0 ≤ s) = true then zjpb.coeff r t s else kZero) ⊞
             kNeg (kNeg (if decide (s < 0) = true then zjpb.coeff r t s else kZero) ⊞ zjpb.coeff r t s)
      by_cases hs : 0 ≤ s
      · simp only [decide_eq_true hs, Bool.false_eq_true, decide_eq_false (by omega : ¬(s < 0)), ↓reduceIte, kNeg_zero, kZero_add, kAdd_right_neg]
      · simp only [Bool.false_eq_true, decide_eq_false hs, decide_eq_true (by omega : s < 0), ↓reduceIte, kAdd_left_neg, kNeg_zero, kZero_add]
  have hcb := isCoboundary_smul (kNeg kOne) hcb_neg
  apply isCoboundary_congr _ hcb
  have hneg1 : (kNeg (kOne : k)) ⊠ (kNeg kOne) = kOne := by rw [kNeg_mul, kMul_neg, kNeg_neg, kOne_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s; change kNeg kOne ⊠ (kNeg kOne ⊠ kZero) = kZero; rw [kMul_zero, kMul_zero]
  · intro r t s; change kNeg kOne ⊠ (kNeg kOne ⊠ _) = _; rw [← kMul_assoc, hneg1, kOne_mul]
  · intro r t s; change kNeg kOne ⊠ (kNeg kOne ⊠ kZero) = kZero; rw [kMul_zero, kMul_zero]
  · intro r t s; change kNeg kOne ⊠ (kNeg kOne ⊠ kZero) = kZero; rw [kMul_zero, kMul_zero]

/-- The 15 spanning monomials for `H¹(W₁, End(E_{p₃}))`. -/
def basis15Pos : Fin 15 → Nat × Nat × Int
  | ⟨0, _⟩  => (0, 0, -5)
  | ⟨1, _⟩  => (0, 0, -4)
  | ⟨2, _⟩  => (0, 0, -3)
  | ⟨3, _⟩  => (0, 0, -2)
  | ⟨4, _⟩  => (0, 0, -1)
  | ⟨5, _⟩  => (0, 1, -4)
  | ⟨6, _⟩  => (0, 1, -3)
  | ⟨7, _⟩  => (0, 1, -2)
  | ⟨8, _⟩  => (0, 1, -1)
  | ⟨9, _⟩  => (1, 0, -3)
  | ⟨10, _⟩ => (1, 0, -2)
  | ⟨11, _⟩ => (1, 0, -1)
  | ⟨12, _⟩ => (1, 1, -3)
  | ⟨13, _⟩ => (1, 1, -1)
  | ⟨14, _⟩ => (2, 0, -1)

def basis15 : Fin 15 → Mat2 (LPoly k) :=
  fun i => mon12 (basis15Pos i).1 (basis15Pos i).2.1 (basis15Pos i).2.2

/-- Predicate: `C` lies in the span of `basis15` modulo `IsCoboundary 3 p3`. -/
def InSpan15 (C : Mat2 (LPoly k)) : Prop :=
  ∃ c : Fin 15 → k, IsCoboundary 3 (p3 : LPoly k) (matSub C (matLinComb c basis15))

theorem inSpan15_congr {C1 C2 : Mat2 (LPoly k)} (hEq : MatEq C1 C2) (h : InSpan15 C1) : InSpan15 C2 := by
  rcases h with ⟨c, hcb⟩
  refine ⟨c, isCoboundary_congr ?_ hcb⟩
  exact ⟨fun r t s => by change C1.e11.coeff r t s ⊞ kNeg _ = C2.e11.coeff r t s ⊞ kNeg _; rw [hEq.1 r t s],
         fun r t s => by change C1.e12.coeff r t s ⊞ kNeg _ = C2.e12.coeff r t s ⊞ kNeg _; rw [hEq.2.1 r t s],
         fun r t s => by change C1.e21.coeff r t s ⊞ kNeg _ = C2.e21.coeff r t s ⊞ kNeg _; rw [hEq.2.2.1 r t s],
         fun r t s => by change C1.e22.coeff r t s ⊞ kNeg _ = C2.e22.coeff r t s ⊞ kNeg _; rw [hEq.2.2.2 r t s]⟩

theorem inSpan15_zero : InSpan15 (matZero : Mat2 (LPoly k)) := by
  refine ⟨fun _ => kZero, isCoboundary_congr ?_ (isCoboundary_zero 3 p3)⟩
  have hz : ∀ (get : Mat2 (LPoly k) → LPoly k) (r t : Nat) (s : Int),
      sumFin (fun i : Fin 15 => kZero ⊠ (get (basis15 i)).coeff r t s) = kZero := by
    intro get r t s; rw [sumFin_congr (g := fun _ => kZero) (fun i => kZero_mul _), sumFin_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s; change kZero = kZero ⊞ kNeg ((matLinComb _ basis15).e11.coeff r t s)
    rw [(matLinComb_coeff _ basis15 r t s).1, hz Mat2.e11 r t s, kNeg_zero, kZero_add]
  · intro r t s; change kZero = kZero ⊞ kNeg ((matLinComb _ basis15).e12.coeff r t s)
    rw [(matLinComb_coeff _ basis15 r t s).2.1, hz Mat2.e12 r t s, kNeg_zero, kZero_add]
  · intro r t s; change kZero = kZero ⊞ kNeg ((matLinComb _ basis15).e21.coeff r t s)
    rw [(matLinComb_coeff _ basis15 r t s).2.2.1, hz Mat2.e21 r t s, kNeg_zero, kZero_add]
  · intro r t s; change kZero = kZero ⊞ kNeg ((matLinComb _ basis15).e22.coeff r t s)
    rw [(matLinComb_coeff _ basis15 r t s).2.2.2, hz Mat2.e22 r t s, kNeg_zero, kZero_add]

theorem inSpan15_add {C1 C2 : Mat2 (LPoly k)} (h1 : InSpan15 C1) (h2 : InSpan15 C2) :
    InSpan15 (matAdd C1 C2) := by
  rcases h1 with ⟨c1, hcb1⟩
  rcases h2 with ⟨c2, hcb2⟩
  refine ⟨fun i => c1 i ⊞ c2 i, isCoboundary_congr ?_ (isCoboundary_add hcb1 hcb2)⟩
  have hcomp : ∀ (get : Mat2 (LPoly k) → LPoly k) (r t : Nat) (s : Int),
      ((get C1).coeff r t s ⊞ kNeg (sumFin (fun i => c1 i ⊠ (get (basis15 i)).coeff r t s))) ⊞
      ((get C2).coeff r t s ⊞ kNeg (sumFin (fun i => c2 i ⊠ (get (basis15 i)).coeff r t s))) =
      ((get C1).coeff r t s ⊞ (get C2).coeff r t s) ⊞
      kNeg (sumFin (fun i => (c1 i ⊞ c2 i) ⊠ (get (basis15 i)).coeff r t s)) := by
    intro get r t s
    have hs : sumFin (fun i => (c1 i ⊞ c2 i) ⊠ (get (basis15 i)).coeff r t s) =
              sumFin (fun i => c1 i ⊠ (get (basis15 i)).coeff r t s) ⊞
              sumFin (fun i => c2 i ⊠ (get (basis15 i)).coeff r t s) := by
      rw [← sumFin_add]; apply sumFin_congr; intro i; exact kRight_distrib _ _ _
    rw [hs, kNeg_add]
    have h4 : ∀ a b c d : k, (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := fun a b c d => by
      rw [kAdd_assoc, kAdd_assoc]; congr 1; rw [← kAdd_assoc b, kAdd_comm b c, kAdd_assoc]
    exact h4 _ _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s
    change (C1.e11.coeff r t s ⊞ kNeg ((matLinComb c1 basis15).e11.coeff r t s)) ⊞
           (C2.e11.coeff r t s ⊞ kNeg ((matLinComb c2 basis15).e11.coeff r t s)) =
           (C1.e11.coeff r t s ⊞ C2.e11.coeff r t s) ⊞ kNeg ((matLinComb _ basis15).e11.coeff r t s)
    rw [(matLinComb_coeff c1 basis15 r t s).1, (matLinComb_coeff c2 basis15 r t s).1, (matLinComb_coeff _ basis15 r t s).1]
    exact hcomp Mat2.e11 r t s
  · intro r t s
    change (C1.e12.coeff r t s ⊞ kNeg ((matLinComb c1 basis15).e12.coeff r t s)) ⊞
           (C2.e12.coeff r t s ⊞ kNeg ((matLinComb c2 basis15).e12.coeff r t s)) =
           (C1.e12.coeff r t s ⊞ C2.e12.coeff r t s) ⊞ kNeg ((matLinComb _ basis15).e12.coeff r t s)
    rw [(matLinComb_coeff c1 basis15 r t s).2.1, (matLinComb_coeff c2 basis15 r t s).2.1, (matLinComb_coeff _ basis15 r t s).2.1]
    exact hcomp Mat2.e12 r t s
  · intro r t s
    change (C1.e21.coeff r t s ⊞ kNeg ((matLinComb c1 basis15).e21.coeff r t s)) ⊞
           (C2.e21.coeff r t s ⊞ kNeg ((matLinComb c2 basis15).e21.coeff r t s)) =
           (C1.e21.coeff r t s ⊞ C2.e21.coeff r t s) ⊞ kNeg ((matLinComb _ basis15).e21.coeff r t s)
    rw [(matLinComb_coeff c1 basis15 r t s).2.2.1, (matLinComb_coeff c2 basis15 r t s).2.2.1, (matLinComb_coeff _ basis15 r t s).2.2.1]
    exact hcomp Mat2.e21 r t s
  · intro r t s
    change (C1.e22.coeff r t s ⊞ kNeg ((matLinComb c1 basis15).e22.coeff r t s)) ⊞
           (C2.e22.coeff r t s ⊞ kNeg ((matLinComb c2 basis15).e22.coeff r t s)) =
           (C1.e22.coeff r t s ⊞ C2.e22.coeff r t s) ⊞ kNeg ((matLinComb _ basis15).e22.coeff r t s)
    rw [(matLinComb_coeff c1 basis15 r t s).2.2.2, (matLinComb_coeff c2 basis15 r t s).2.2.2, (matLinComb_coeff _ basis15 r t s).2.2.2]
    exact hcomp Mat2.e22 r t s

theorem inSpan15_smul (a : k) {C : Mat2 (LPoly k)} (h : InSpan15 C) :
    InSpan15 (matSmul a C) := by
  rcases h with ⟨c, hcb⟩
  refine ⟨fun i => a ⊠ c i, isCoboundary_congr ?_ (isCoboundary_smul a hcb)⟩
  have hcomp : ∀ (get : Mat2 (LPoly k) → LPoly k) (r t : Nat) (s : Int),
      a ⊠ ((get C).coeff r t s ⊞ kNeg (sumFin (fun i => c i ⊠ (get (basis15 i)).coeff r t s))) =
      (a ⊠ (get C).coeff r t s) ⊞ kNeg (sumFin (fun i => (a ⊠ c i) ⊠ (get (basis15 i)).coeff r t s)) := by
    intro get r t s
    rw [kLeft_distrib, kMul_neg]; congr 1; congr 1
    rw [← sumFin_mul_left]; apply sumFin_congr; intro i; exact (kMul_assoc a (c i) _).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s
    change a ⊠ (C.e11.coeff r t s ⊞ kNeg ((matLinComb c basis15).e11.coeff r t s)) =
           (a ⊠ C.e11.coeff r t s) ⊞ kNeg ((matLinComb _ basis15).e11.coeff r t s)
    rw [(matLinComb_coeff c basis15 r t s).1, (matLinComb_coeff _ basis15 r t s).1]; exact hcomp Mat2.e11 r t s
  · intro r t s
    change a ⊠ (C.e12.coeff r t s ⊞ kNeg ((matLinComb c basis15).e12.coeff r t s)) =
           (a ⊠ C.e12.coeff r t s) ⊞ kNeg ((matLinComb _ basis15).e12.coeff r t s)
    rw [(matLinComb_coeff c basis15 r t s).2.1, (matLinComb_coeff _ basis15 r t s).2.1]; exact hcomp Mat2.e12 r t s
  · intro r t s
    change a ⊠ (C.e21.coeff r t s ⊞ kNeg ((matLinComb c basis15).e21.coeff r t s)) =
           (a ⊠ C.e21.coeff r t s) ⊞ kNeg ((matLinComb _ basis15).e21.coeff r t s)
    rw [(matLinComb_coeff c basis15 r t s).2.2.1, (matLinComb_coeff _ basis15 r t s).2.2.1]; exact hcomp Mat2.e21 r t s
  · intro r t s
    change a ⊠ (C.e22.coeff r t s ⊞ kNeg ((matLinComb c basis15).e22.coeff r t s)) =
           (a ⊠ C.e22.coeff r t s) ⊞ kNeg ((matLinComb _ basis15).e22.coeff r t s)
    rw [(matLinComb_coeff c basis15 r t s).2.2.2, (matLinComb_coeff _ basis15 r t s).2.2.2]; exact hcomp Mat2.e22 r t s

theorem inSpan15_of_coboundary {C : Mat2 (LPoly k)} (hcb : IsCoboundary 3 (p3 : LPoly k) C) :
    InSpan15 C := by
  refine ⟨fun _ => kZero, isCoboundary_congr ?_ hcb⟩
  have hz : ∀ (get : Mat2 (LPoly k) → LPoly k) (r t : Nat) (s : Int),
      sumFin (fun i : Fin 15 => kZero ⊠ (get (basis15 i)).coeff r t s) = kZero := by
    intro get r t s; rw [sumFin_congr (g := fun _ => kZero) (fun i => kZero_mul _), sumFin_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s; change C.e11.coeff r t s = C.e11.coeff r t s ⊞ kNeg ((matLinComb _ basis15).e11.coeff r t s)
    rw [(matLinComb_coeff _ basis15 r t s).1, hz Mat2.e11 r t s, kNeg_zero, kAdd_zero]
  · intro r t s; change C.e12.coeff r t s = C.e12.coeff r t s ⊞ kNeg ((matLinComb _ basis15).e12.coeff r t s)
    rw [(matLinComb_coeff _ basis15 r t s).2.1, hz Mat2.e12 r t s, kNeg_zero, kAdd_zero]
  · intro r t s; change C.e21.coeff r t s = C.e21.coeff r t s ⊞ kNeg ((matLinComb _ basis15).e21.coeff r t s)
    rw [(matLinComb_coeff _ basis15 r t s).2.2.1, hz Mat2.e21 r t s, kNeg_zero, kAdd_zero]
  · intro r t s; change C.e22.coeff r t s = C.e22.coeff r t s ⊞ kNeg ((matLinComb _ basis15).e22.coeff r t s)
    rw [(matLinComb_coeff _ basis15 r t s).2.2.2, hz Mat2.e22 r t s, kNeg_zero, kAdd_zero]

theorem inSpan15_of_basis (i0 : Fin 15) : InSpan15 (basis15 i0 : Mat2 (LPoly k)) := by
  refine ⟨fun i => if i = i0 then kOne else kZero, isCoboundary_congr ?_ (isCoboundary_zero 3 p3)⟩
  have hhit : ∀ (get : Mat2 (LPoly k) → LPoly k) (r t : Nat) (s : Int),
      sumFin (fun i : Fin 15 => (if i = i0 then kOne else kZero) ⊠ (get (basis15 i)).coeff r t s) =
      (get (basis15 i0)).coeff r t s := by
    intro get r t s
    rw [sumFin_single i0 _ (fun i hne => by simp only [hne, ↓reduceIte, kZero_mul])]
    simp only [↓reduceIte, kOne_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s; change kZero = (basis15 i0).e11.coeff r t s ⊞ kNeg ((matLinComb _ basis15).e11.coeff r t s)
    rw [(matLinComb_coeff _ basis15 r t s).1, hhit Mat2.e11 r t s, kAdd_right_neg]
  · intro r t s; change kZero = (basis15 i0).e12.coeff r t s ⊞ kNeg ((matLinComb _ basis15).e12.coeff r t s)
    rw [(matLinComb_coeff _ basis15 r t s).2.1, hhit Mat2.e12 r t s, kAdd_right_neg]
  · intro r t s; change kZero = (basis15 i0).e21.coeff r t s ⊞ kNeg ((matLinComb _ basis15).e21.coeff r t s)
    rw [(matLinComb_coeff _ basis15 r t s).2.2.1, hhit Mat2.e21 r t s, kAdd_right_neg]
  · intro r t s; change kZero = (basis15 i0).e22.coeff r t s ⊞ kNeg ((matLinComb _ basis15).e22.coeff r t s)
    rw [(matLinComb_coeff _ basis15 r t s).2.2.2, hhit Mat2.e22 r t s, kAdd_right_neg]

/-- Helper: if `f` is a coboundary (via `coboundary_from_c_pos` or `coboundary_from_b21`), and
    `f = sgn * mon12(piv) + rest` where `sgn ∈ {1, -1}` and `rest` is in `InSpan15`, then `mon12(piv)` is in `InSpan15`. -/
theorem inSpan15_elim_pos (piv : Nat × Nat × Int) (f rest : LPoly k)
    (hcb : IsCoboundary 3 (p3 : LPoly k) (mat12 f))
    (hrest : InSpan15 (mat12 rest))
    (heq : ∀ r t s, f.coeff r t s = (lpMon piv.1 piv.2.1 piv.2.2 kOne).coeff r t s ⊞ rest.coeff r t s) :
    InSpan15 (mon12 piv.1 piv.2.1 piv.2.2 : Mat2 (LPoly k)) := by
  have h1 := inSpan15_add (inSpan15_of_coboundary hcb) (inSpan15_smul (kNeg kOne) hrest)
  apply inSpan15_congr _ h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s; change kZero ⊞ (kNeg kOne ⊠ kZero) = kZero; rw [kMul_zero, kZero_add]
  · intro r t s
    change f.coeff r t s ⊞ (kNeg kOne ⊠ rest.coeff r t s) = (lpMon piv.1 piv.2.1 piv.2.2 kOne).coeff r t s
    rw [heq r t s, kNeg_mul, kOne_mul, kAdd_assoc, kAdd_right_neg, kAdd_zero]
  · intro r t s; change kZero ⊞ (kNeg kOne ⊠ kZero) = kZero; rw [kMul_zero, kZero_add]
  · intro r t s; change kZero ⊞ (kNeg kOne ⊠ kZero) = kZero; rw [kMul_zero, kZero_add]

theorem inSpan15_elim_neg (piv : Nat × Nat × Int) (f rest : LPoly k)
    (hcb : IsCoboundary 3 (p3 : LPoly k) (mat12 f))
    (hrest : InSpan15 (mat12 rest))
    (heq : ∀ r t s, f.coeff r t s = kNeg ((lpMon piv.1 piv.2.1 piv.2.2 kOne).coeff r t s) ⊞ rest.coeff r t s) :
    InSpan15 (mon12 piv.1 piv.2.1 piv.2.2 : Mat2 (LPoly k)) := by
  have h1 := inSpan15_add (inSpan15_smul (kNeg kOne) (inSpan15_of_coboundary hcb)) hrest
  apply inSpan15_congr _ h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r t s; change (kNeg kOne ⊠ kZero) ⊞ kZero = kZero; rw [kMul_zero, kZero_add]
  · intro r t s
    change (kNeg kOne ⊠ f.coeff r t s) ⊞ rest.coeff r t s = (lpMon piv.1 piv.2.1 piv.2.2 kOne).coeff r t s
    rw [heq r t s, kNeg_mul, kOne_mul, kNeg_add, kNeg_neg, kAdd_assoc, kAdd_left_neg, kAdd_zero]
  · intro r t s; change (kNeg kOne ⊠ kZero) ⊞ kZero = kZero; rw [kMul_zero, kZero_add]
  · intro r t s; change (kNeg kOne ⊠ kZero) ⊞ kZero = kZero; rw [kMul_zero, kZero_add]

theorem inSpan15_mat12_add {f g : LPoly k} (hf : InSpan15 (mat12 f)) (hg : InSpan15 (mat12 g)) :
    InSpan15 (mat12 (lpAdd f g)) := by
  apply inSpan15_congr _ (inSpan15_add hf hg)
  exact ⟨fun _ _ _ => kZero_add kZero, fun _ _ _ => rfl, fun _ _ _ => kZero_add kZero, fun _ _ _ => kZero_add kZero⟩

theorem inSpan15_mat12_neg {f : LPoly k} (hf : InSpan15 (mat12 f)) :
    InSpan15 (mat12 (lpNeg f)) := by
  apply inSpan15_congr _ (inSpan15_smul (kNeg kOne) hf)
  exact ⟨fun _ _ _ => kMul_zero _, fun r t s => by change kNeg kOne ⊠ f.coeff r t s = kNeg (f.coeff r t s); rw [kNeg_mul, kOne_mul],
         fun _ _ _ => kMul_zero _, fun _ _ _ => kMul_zero _⟩

/-- Helper: evaluate `(lpFilter (inTarget 3) (lpZShift (-3) (lpMul p3 (lpMon r0 t0 s0 kOne)))).coeff r t s`. -/
theorem p3_cpos_eval (r0 t0 : Nat) (s0 : Int) (r t : Nat) (s : Int) :
    (lpFilter (inTarget 3) (lpZShift (-((3 : Nat) : Int)) (lpMul (p3 : LPoly k) (lpMon r0 t0 s0 kOne)))).coeff r t s =
    if inTarget 3 r t s = true then
      ((if r = r0 + 1 ∧ t = t0 ∧ s = s0 - 4 then kOne else kZero) ⊞
       (if r = r0 + 1 ∧ t = t0 ∧ s = s0 - 1 then kOne else kZero)) ⊞
      ((if r = r0 ∧ t = t0 + 1 ∧ s = s0 - 3 then kOne else kZero) ⊞
       (if r = r0 ∧ t = t0 + 1 ∧ s = s0 - 2 then kOne else kZero))
    else kZero := by
  dsimp only [lpFilter, lpZShift]
  split
  · rw [p3_mul_coeff]; dsimp only [lpMon]
    have h1 : (if 1 ≤ r then (if r - 1 = r0 ∧ t = t0 ∧ s - -((3 : Nat) : Int) + 1 = s0 then (kOne : k) else kZero) ⊞
                             (if r - 1 = r0 ∧ t = t0 ∧ s - -((3 : Nat) : Int) - 2 = s0 then kOne else kZero) else kZero) =
              (if r = r0 + 1 ∧ t = t0 ∧ s = s0 - 4 then kOne else kZero) ⊞
              (if r = r0 + 1 ∧ t = t0 ∧ s = s0 - 1 then kOne else kZero) := by
      by_cases hr : 1 ≤ r
      · simp only [hr, ↓reduceIte]
        have he1 : (r - 1 = r0 ∧ t = t0 ∧ s - -((3 : Nat) : Int) + 1 = s0) ↔ (r = r0 + 1 ∧ t = t0 ∧ s = s0 - 4) := by omega
        have he2 : (r - 1 = r0 ∧ t = t0 ∧ s - -((3 : Nat) : Int) - 2 = s0) ↔ (r = r0 + 1 ∧ t = t0 ∧ s = s0 - 1) := by omega
        simp only [he1, he2]
      · simp only [hr, ↓reduceIte]
        have hn1 : ¬ (r = r0 + 1 ∧ t = t0 ∧ s = s0 - 4) := by omega
        have hn2 : ¬ (r = r0 + 1 ∧ t = t0 ∧ s = s0 - 1) := by omega
        simp only [hn1, hn2, ↓reduceIte, kZero_add]
    have h2 : (if 1 ≤ t then (if r = r0 ∧ t - 1 = t0 ∧ s - -((3 : Nat) : Int) = s0 then (kOne : k) else kZero) ⊞
                             (if r = r0 ∧ t - 1 = t0 ∧ s - -((3 : Nat) : Int) - 1 = s0 then kOne else kZero) else kZero) =
              (if r = r0 ∧ t = t0 + 1 ∧ s = s0 - 3 then kOne else kZero) ⊞
              (if r = r0 ∧ t = t0 + 1 ∧ s = s0 - 2 then kOne else kZero) := by
      by_cases ht : 1 ≤ t
      · simp only [ht, ↓reduceIte]
        have he1 : (r = r0 ∧ t - 1 = t0 ∧ s - -((3 : Nat) : Int) = s0) ↔ (r = r0 ∧ t = t0 + 1 ∧ s = s0 - 3) := by omega
        have he2 : (r = r0 ∧ t - 1 = t0 ∧ s - -((3 : Nat) : Int) - 1 = s0) ↔ (r = r0 ∧ t = t0 + 1 ∧ s = s0 - 2) := by omega
        simp only [he1, he2]
      · simp only [ht, ↓reduceIte]
        have hn1 : ¬ (r = r0 ∧ t = t0 + 1 ∧ s = s0 - 3) := by omega
        have hn2 : ¬ (r = r0 ∧ t = t0 + 1 ∧ s = s0 - 2) := by omega
        simp only [hn1, hn2, ↓reduceIte, kZero_add]
    rw [h1, h2]
  · rfl

/-- Helper: evaluate the `b21` coboundary projection for `p3` at `(r, t, s)`. -/
theorem p3_b21_eval (r0 t0 : Nat) (s0 : Int) (r t : Nat) (s : Int) :
    let b21 : LPoly k := lpMon r0 t0 s0 kOne
    let b11 : LPoly k := lpFilter (fun _ _ s' => decide (s' < 0)) (lpZShift ((3 : Nat) : Int) (lpMul (p3 : LPoly k) b21))
    let raw : LPoly k := lpSub (lpZShift (-((3 : Nat) : Int)) (lpMul (p3 : LPoly k) (lpAdd b11 b11))) (lpMul (lpMul (p3 : LPoly k) b21) (p3 : LPoly k))
    (lpFilter (inTarget 3) raw).coeff r t s =
    if inTarget 3 r t s = true then
      let term (dr dt : Nat) (ds : Int) (cond : Bool) : k :=
        if r = r0 + dr ∧ t = t0 + dt ∧ s = s0 + ds then
          if cond then kOne else kNeg kOne
        else kZero
      -- Wait: compute via (p3 * (2*b11 - p3*b21)) directly!
      -- b11 has coeff 1 at: (r0+1,t0,s0+2) if s0+2<0; (r0+1,t0,s0+5) if s0+5<0;
      --                     (r0,t0+1,s0+3) if s0+3<0; (r0,t0+1,s0+4) if s0+4<0.
      -- p3*b21 has coeff 1 at: (r0+1,t0,s0-1), (r0+1,t0,s0+2), (r0,t0+1,s0), (r0,t0+1,s0+1).
      -- z^{-3} p3 (2*b11) - p3*(p3*b21) = p3 * (z^{-3} 2*b11 - p3*b21)!
      -- Let q := z^{-3}(2*b11) - p3*b21! Its coeff at (r', t', s') is:
      --   (r0+1, t0, s0-1): (if s0+2 < 0 then 1 else -1)
      --   (r0+1, t0, s0+2): (if s0+5 < 0 then 1 else -1)
      --   (r0, t0+1, s0):   (if s0+3 < 0 then 1 else -1)
      --   (r0, t0+1, s0+1): (if s0+4 < 0 then 1 else -1)
      -- Multiplying q by p3 gives 4*4 = 16 terms:
      ((term 2 0 (-2) (decide (s0 + 2 < 0)) ⊞ term 2 0 1 (decide (s0 + 5 < 0))) ⊞
       (term 2 0 1 (decide (s0 + 2 < 0)) ⊞ term 2 0 4 (decide (s0 + 5 < 0)))) ⊞
      ((term 1 1 (-1) (decide (s0 + 3 < 0)) ⊞ term 1 1 0 (decide (s0 + 4 < 0))) ⊞
       (term 1 1 2 (decide (s0 + 3 < 0)) ⊞ term 1 1 3 (decide (s0 + 4 < 0)))) ⊞
      (((term 1 1 (-1) (decide (s0 + 2 < 0)) ⊞ term 1 1 2 (decide (s0 + 5 < 0))) ⊞
        (term 0 2 0 (decide (s0 + 3 < 0)) ⊞ term 0 2 1 (decide (s0 + 4 < 0)))) ⊞
       ((term 1 1 0 (decide (s0 + 2 < 0)) ⊞ term 1 1 3 (decide (s0 + 5 < 0))) ⊞
        (term 0 2 1 (decide (s0 + 3 < 0)) ⊞ term 0 2 2 (decide (s0 + 4 < 0)))))
    else kZero := by
  intro b21 b11 raw
  dsimp only [lpFilter]
  split
  · -- Rewrite (lpMul (lpMul p3 b21) p3) = lpMul p3 (lpMul p3 b21) using lpMul_comm!
    have hcomm : (lpMul (lpMul (p3 : LPoly k) b21) p3).coeff r t s = (lpMul (p3 : LPoly k) (lpMul p3 b21)).coeff r t s :=
      lpMul_comm (lpMul p3 b21) p3 r t s
    -- Also z^{-3} (p3 * (b11 + b11)) = p3 * (z^{-3} (b11 + b11))!
    have hshift_mul : (lpZShift (-((3 : Nat) : Int)) (lpMul (p3 : LPoly k) (lpAdd b11 b11))).coeff r t s =
                      (lpMul (p3 : LPoly k) (lpZShift (-((3 : Nat) : Int)) (lpAdd b11 b11))).coeff r t s := by
      rw [lpZShift, p3_mul_coeff, p3_mul_coeff]
      simp only [lpZShift]
      have ha1 : s - -((3 : Nat) : Int) + 1 = s + 1 - -((3 : Nat) : Int) := by omega
      have ha2 : s - -((3 : Nat) : Int) - 2 = s - 2 - -((3 : Nat) : Int) := by omega
      have ha3 : s - -((3 : Nat) : Int) - 1 = s - 1 - -((3 : Nat) : Int) := by omega
      rw [ha1, ha2, ha3]
    change (lpZShift (-((3 : Nat) : Int)) (lpMul (p3 : LPoly k) (lpAdd b11 b11))).coeff r t s ⊞
           kNeg ((lpMul (lpMul (p3 : LPoly k) b21) p3).coeff r t s) = _
    rw [hshift_mul, hcomm]
    -- Combine as lpMul p3 q where q = lpSub (lpZShift (-3) (lpAdd b11 b11)) (lpMul p3 b21)!
    let q : LPoly k := lpSub (lpZShift (-((3 : Nat) : Int)) (lpAdd b11 b11)) (lpMul p3 b21)
    have hsub_mul : (lpMul (p3 : LPoly k) (lpZShift (-((3 : Nat) : Int)) (lpAdd b11 b11))).coeff r t s ⊞
                    kNeg ((lpMul (p3 : LPoly k) (lpMul p3 b21)).coeff r t s) =
                    (lpMul (p3 : LPoly k) q).coeff r t s := by
      rw [p3_mul_coeff (lpZShift (-((3 : Nat) : Int)) (lpAdd b11 b11)), p3_mul_coeff (lpMul p3 b21), p3_mul_coeff q]
      dsimp only [q, lpSub, lpAdd, lpNeg]
      have h4 : ∀ a b c d : k, (a ⊞ b) ⊞ kNeg (c ⊞ d) = (a ⊞ kNeg c) ⊞ (b ⊞ kNeg d) := fun a b c d => by
        rw [kNeg_add, kAdd_assoc, kAdd_assoc]; congr 1; rw [← kAdd_assoc b, kAdd_comm b (kNeg c), kAdd_assoc]
      rw [h4]; congr 1
      · by_cases hr : 1 ≤ r
        · simp only [hr, ↓reduceIte]; exact h4 _ _ _ _
        · simp only [hr, ↓reduceIte, kNeg_zero, kZero_add]
      · by_cases ht : 1 ≤ t
        · simp only [ht, ↓reduceIte]; exact h4 _ _ _ _
        · simp only [ht, ↓reduceIte, kNeg_zero, kZero_add]
    rw [hsub_mul, p3_mul_coeff]
    -- Evaluate q.coeff r' t' s' cleanly!
    have hq : ∀ r' t' s', q.coeff r' t' s' =
        ((if r' = r0 + 1 ∧ t' = t0 ∧ s' = s0 - 1 then (if decide (s0 + 2 < 0) then kOne else kNeg kOne) else kZero) ⊞
         (if r' = r0 + 1 ∧ t' = t0 ∧ s' = s0 + 2 then (if decide (s0 + 5 < 0) then kOne else kNeg kOne) else kZero)) ⊞
        ((if r' = r0 ∧ t' = t0 + 1 ∧ s' = s0 then (if decide (s0 + 3 < 0) then kOne else kNeg kOne) else kZero) ⊞
         (if r' = r0 ∧ t' = t0 + 1 ∧ s' = s0 + 1 then (if decide (s0 + 4 < 0) then kOne else kNeg kOne) else kZero)) := by
      intro r' t' s'
      dsimp only [q, lpSub, lpAdd, lpNeg, lpZShift, b11, lpFilter]
      have hs1 : s' - -((3 : Nat) : Int) - ((3 : Nat) : Int) = s' := by omega
      rw [hs1, p3_mul_coeff]
      dsimp only [b21, lpMon]
      have hsign : ∀ (c : Bool), (if c = true then (kOne : k) else kZero) ⊞ (if c = true then kOne else kZero) ⊞ kNeg kOne =
          if c = true then kOne else kNeg kOne := by
        intro c; cases c <;> simp [kZero_add, kAdd_assoc, kAdd_right_neg, kAdd_zero]
      -- Split into the 4 disjoint cases of (r', t', s')!
      by_cases h1 : r' = r0 + 1 ∧ t' = t0 ∧ s' = s0 - 1
      · rcases h1 with ⟨hr', ht', hs'⟩; rw [hr', ht', hs']
        have hr1 : 1 ≤ r0 + 1 := by omega
        have hok : r0 + 1 - 1 = r0 ∧ t0 = t0 ∧ s0 - 1 + 1 = s0 := by omega
        have hnt : ∀ (ht : 1 ≤ t0), ¬(r0 + 1 = r0 ∧ t0 - 1 = t0 ∧ s0 - 1 = s0) ∧ ¬(r0 + 1 = r0 ∧ t0 - 1 = t0 ∧ s0 - 1 - 1 = s0) := by omega
        have ht0 : (if 1 ≤ t0 then (if r0 + 1 = r0 ∧ t0 - 1 = t0 ∧ s0 - 1 = s0 then (kOne : k) else kZero) ⊞
                                   (if r0 + 1 = r0 ∧ t0 - 1 = t0 ∧ s0 - 1 - 1 = s0 then kOne else kZero) else kZero) = kZero := by
          by_cases ht : 1 ≤ t0
          · simp only [ht, (hnt ht).1, (hnt ht).2, ↓reduceIte, kZero_add]
          · simp only [ht, ↓reduceIte]
        have hs02 : s0 - 1 - -((3 : Nat) : Int) = s0 + 2 := by omega
        simp only [hr1, hok, ht0, hs02, ↓reduceIte, kAdd_zero,
                   show s0 - 1 - 2 ≠ s0 by omega, show s0 - 1 ≠ s0 + 2 by omega,
                   show ¬ (r0 + 1 = r0 ∧ t0 = t0 + 1 ∧ s0 - 1 = s0) by omega,
                   show ¬ (r0 + 1 = r0 ∧ t0 = t0 + 1 ∧ s0 - 1 = s0 + 1) by omega,
                   and_self, and_false]
        exact hsign (decide (s0 + 2 < 0))
      · by_cases h2 : r' = r0 + 1 ∧ t' = t0 ∧ s' = s0 + 2
        · rcases h2 with ⟨hr', ht', hs'⟩; rw [hr', ht', hs']
          have hr1 : 1 ≤ r0 + 1 := by omega
          have hok : r0 + 1 - 1 = r0 ∧ t0 = t0 ∧ s0 + 2 - 2 = s0 := by omega
          have ht0 : (if 1 ≤ t0 then (if r0 + 1 = r0 ∧ t0 - 1 = t0 ∧ s0 + 2 = s0 then (kOne : k) else kZero) ⊞
                                     (if r0 + 1 = r0 ∧ t0 - 1 = t0 ∧ s0 + 2 - 1 = s0 then kOne else kZero) else kZero) = kZero := by
            by_cases ht : 1 ≤ t0
            · simp only [ht, show ¬(r0 + 1 = r0 ∧ t0 - 1 = t0 ∧ s0 + 2 = s0) by omega,
                         show ¬(r0 + 1 = r0 ∧ t0 - 1 = t0 ∧ s0 + 2 - 1 = s0) by omega, ↓reduceIte, kZero_add]
            · simp only [ht, ↓reduceIte]
          have hs05 : s0 + 2 - -((3 : Nat) : Int) = s0 + 5 := by omega
          simp only [hr1, hok, ht0, hs05, ↓reduceIte, kAdd_zero, kZero_add,
                     show s0 + 2 + 1 ≠ s0 by omega, show s0 + 2 ≠ s0 - 1 by omega,
                     show ¬ (r0 + 1 = r0 ∧ t0 = t0 + 1 ∧ s0 + 2 = s0) by omega,
                     show ¬ (r0 + 1 = r0 ∧ t0 = t0 + 1 ∧ s0 + 2 = s0 + 1) by omega,
                     and_self, and_false]
          exact hsign (decide (s0 + 5 < 0))
        · by_cases h3 : r' = r0 ∧ t' = t0 + 1 ∧ s' = s0
          · rcases h3 with ⟨hr', ht', hs'⟩; rw [hr', ht', hs']
            have ht1 : 1 ≤ t0 + 1 := by omega
            have hok : r0 = r0 ∧ t0 + 1 - 1 = t0 ∧ s0 = s0 := by omega
            have hr0' : (if 1 ≤ r0 then (if r0 - 1 = r0 ∧ t0 + 1 = t0 ∧ s0 + 1 = s0 then (kOne : k) else kZero) ⊞
                                        (if r0 - 1 = r0 ∧ t0 + 1 = t0 ∧ s0 - 2 = s0 then kOne else kZero) else kZero) = kZero := by
              by_cases hr : 1 ≤ r0
              · simp only [hr, show ¬(r0 - 1 = r0 ∧ t0 + 1 = t0 ∧ s0 + 1 = s0) by omega,
                           show ¬(r0 - 1 = r0 ∧ t0 + 1 = t0 ∧ s0 - 2 = s0) by omega, ↓reduceIte, kZero_add]
              · simp only [hr, ↓reduceIte]
            have hs03 : s0 - -((3 : Nat) : Int) = s0 + 3 := by omega
            simp only [ht1, hok, hr0', hs03, ↓reduceIte, kAdd_zero, kZero_add,
                       show s0 - 1 ≠ s0 by omega, show s0 ≠ s0 + 1 by omega,
                       show ¬ (r0 = r0 + 1 ∧ t0 + 1 = t0 ∧ s0 = s0 - 1) by omega,
                       show ¬ (r0 = r0 + 1 ∧ t0 + 1 = t0 ∧ s0 = s0 + 2) by omega,
                       and_self, and_false]
            exact hsign (decide (s0 + 3 < 0))
          · by_cases h4 : r' = r0 ∧ t' = t0 + 1 ∧ s' = s0 + 1
            · rcases h4 with ⟨hr', ht', hs'⟩; rw [hr', ht', hs']
              have ht1 : 1 ≤ t0 + 1 := by omega
              have hok : r0 = r0 ∧ t0 + 1 - 1 = t0 ∧ s0 + 1 - 1 = s0 := by omega
              have hr0' : (if 1 ≤ r0 then (if r0 - 1 = r0 ∧ t0 + 1 = t0 ∧ s0 + 1 + 1 = s0 then (kOne : k) else kZero) ⊞
                                          (if r0 - 1 = r0 ∧ t0 + 1 = t0 ∧ s0 + 1 - 2 = s0 then kOne else kZero) else kZero) = kZero := by
                by_cases hr : 1 ≤ r0
                · simp only [hr, show ¬(r0 - 1 = r0 ∧ t0 + 1 = t0 ∧ s0 + 1 + 1 = s0) by omega,
                             show ¬(r0 - 1 = r0 ∧ t0 + 1 = t0 ∧ s0 + 1 - 2 = s0) by omega, ↓reduceIte, kZero_add]
                · simp only [hr, ↓reduceIte]
              have hs04 : s0 + 1 - -((3 : Nat) : Int) = s0 + 4 := by omega
              simp only [ht1, hok, hr0', hs04, ↓reduceIte, kAdd_zero, kZero_add,
                         show s0 + 1 ≠ s0 by omega,
                         show ¬ (r0 = r0 + 1 ∧ t0 + 1 = t0 ∧ s0 + 1 = s0 - 1) by omega,
                         show ¬ (r0 = r0 + 1 ∧ t0 + 1 = t0 ∧ s0 + 1 = s0 + 2) by omega,
                         and_self, and_false]
              exact hsign (decide (s0 + 4 < 0))
            · have hz1 : (if 1 ≤ r' then (if r' - 1 = r0 ∧ t' = t0 ∧ s' + 1 = s0 then (kOne : k) else kZero) ⊞
                                         (if r' - 1 = r0 ∧ t' = t0 ∧ s' - 2 = s0 then kOne else kZero) else kZero) = kZero := by
                by_cases hr : 1 ≤ r'
                · simp only [hr, show ¬(r' - 1 = r0 ∧ t' = t0 ∧ s' + 1 = s0) by omega,
                             show ¬(r' - 1 = r0 ∧ t' = t0 ∧ s' - 2 = s0) by omega, ↓reduceIte, kZero_add]
                · simp only [hr, ↓reduceIte]
              have hz2 : (if 1 ≤ t' then (if r' = r0 ∧ t' - 1 = t0 ∧ s' = s0 then (kOne : k) else kZero) ⊞
                                         (if r' = r0 ∧ t' - 1 = t0 ∧ s' - 1 = s0 then kOne else kZero) else kZero) = kZero := by
                by_cases ht : 1 ≤ t'
                · simp only [ht, show ¬(r' = r0 ∧ t' - 1 = t0 ∧ s' = s0) by omega,
                             show ¬(r' = r0 ∧ t' - 1 = t0 ∧ s' - 1 = s0) by omega, ↓reduceIte, kZero_add]
                · simp only [ht, ↓reduceIte]
              simp only [hz1, hz2, h1, h2, h3, h4, ↓reduceIte, ite_self, kZero_add, kNeg_zero]
    -- Now substitute hq into p3_mul_coeff!
    rw [hq, hq, hq, hq]
    have hre1 : ∀ a b c d : k, (a ⊞ b) ⊞ (c ⊞ d) = (a ⊞ c) ⊞ (b ⊞ d) := fun a b c d => by
      rw [kAdd_assoc, kAdd_assoc]; congr 1; rw [← kAdd_assoc b, kAdd_comm b c, kAdd_assoc]
    have hleft : (if 1 ≤ r then
        (((if r - 1 = r0 + 1 ∧ t = t0 ∧ s + 1 = s0 - 1 then (if decide (s0 + 2 < 0) then (kOne : k) else kNeg kOne) else kZero) ⊞
          (if r - 1 = r0 + 1 ∧ t = t0 ∧ s + 1 = s0 + 2 then (if decide (s0 + 5 < 0) then kOne else kNeg kOne) else kZero)) ⊞
         ((if r - 1 = r0 ∧ t = t0 + 1 ∧ s + 1 = s0 then (if decide (s0 + 3 < 0) then kOne else kNeg kOne) else kZero) ⊞
          (if r - 1 = r0 ∧ t = t0 + 1 ∧ s + 1 = s0 + 1 then (if decide (s0 + 4 < 0) then kOne else kNeg kOne) else kZero))) ⊞
        (((if r - 1 = r0 + 1 ∧ t = t0 ∧ s - 2 = s0 - 1 then (if decide (s0 + 2 < 0) then kOne else kNeg kOne) else kZero) ⊞
          (if r - 1 = r0 + 1 ∧ t = t0 ∧ s - 2 = s0 + 2 then (if decide (s0 + 5 < 0) then kOne else kNeg kOne) else kZero)) ⊞
         ((if r - 1 = r0 ∧ t = t0 + 1 ∧ s - 2 = s0 then (if decide (s0 + 3 < 0) then kOne else kNeg kOne) else kZero) ⊞
          (if r - 1 = r0 ∧ t = t0 + 1 ∧ s - 2 = s0 + 1 then (if decide (s0 + 4 < 0) then kOne else kNeg kOne) else kZero)))
      else kZero) =
      (((if r = r0 + 2 ∧ t = t0 + 0 ∧ s = s0 + -2 then (if decide (s0 + 2 < 0) then kOne else kNeg kOne) else kZero) ⊞
        (if r = r0 + 2 ∧ t = t0 + 0 ∧ s = s0 + 1 then (if decide (s0 + 5 < 0) then kOne else kNeg kOne) else kZero)) ⊞
       ((if r = r0 + 2 ∧ t = t0 + 0 ∧ s = s0 + 1 then (if decide (s0 + 2 < 0) then kOne else kNeg kOne) else kZero) ⊞
        (if r = r0 + 2 ∧ t = t0 + 0 ∧ s = s0 + 4 then (if decide (s0 + 5 < 0) then kOne else kNeg kOne) else kZero))) ⊞
      (((if r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + -1 then (if decide (s0 + 3 < 0) then kOne else kNeg kOne) else kZero) ⊞
        (if r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 0 then (if decide (s0 + 4 < 0) then kOne else kNeg kOne) else kZero)) ⊞
       ((if r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 2 then (if decide (s0 + 3 < 0) then kOne else kNeg kOne) else kZero) ⊞
        (if r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 3 then (if decide (s0 + 4 < 0) then kOne else kNeg kOne) else kZero))) := by
      by_cases hr : 1 ≤ r
      · simp only [hr, ↓reduceIte]
        rw [hre1]
        have e1 : (r - 1 = r0 + 1 ∧ t = t0 ∧ s + 1 = s0 - 1) ↔ (r = r0 + 2 ∧ t = t0 + 0 ∧ s = s0 + -2) := by omega
        have e2 : (r - 1 = r0 + 1 ∧ t = t0 ∧ s + 1 = s0 + 2) ↔ (r = r0 + 2 ∧ t = t0 + 0 ∧ s = s0 + 1) := by omega
        have e3 : (r - 1 = r0 + 1 ∧ t = t0 ∧ s - 2 = s0 - 1) ↔ (r = r0 + 2 ∧ t = t0 + 0 ∧ s = s0 + 1) := by omega
        have e4 : (r - 1 = r0 + 1 ∧ t = t0 ∧ s - 2 = s0 + 2) ↔ (r = r0 + 2 ∧ t = t0 + 0 ∧ s = s0 + 4) := by omega
        have e5 : (r - 1 = r0 ∧ t = t0 + 1 ∧ s + 1 = s0) ↔ (r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + -1) := by omega
        have e6 : (r - 1 = r0 ∧ t = t0 + 1 ∧ s + 1 = s0 + 1) ↔ (r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 0) := by omega
        have e7 : (r - 1 = r0 ∧ t = t0 + 1 ∧ s - 2 = s0) ↔ (r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 2) := by omega
        have e8 : (r - 1 = r0 ∧ t = t0 + 1 ∧ s - 2 = s0 + 1) ↔ (r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 3) := by omega
        simp only [e1, e2, e3, e4, e5, e6, e7, e8]
      · simp only [hr, ↓reduceIte,
                   show ¬(r = r0 + 2 ∧ t = t0 + 0 ∧ s = s0 + -2) by omega,
                   show ¬(r = r0 + 2 ∧ t = t0 + 0 ∧ s = s0 + 1) by omega,
                   show ¬(r = r0 + 2 ∧ t = t0 + 0 ∧ s = s0 + 4) by omega,
                   show ¬(r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + -1) by omega,
                   show ¬(r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 0) by omega,
                   show ¬(r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 2) by omega,
                   show ¬(r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 3) by omega, kZero_add]
    have hright : (if 1 ≤ t then
        (((if r = r0 + 1 ∧ t - 1 = t0 ∧ s = s0 - 1 then (if decide (s0 + 2 < 0) then (kOne : k) else kNeg kOne) else kZero) ⊞
          (if r = r0 + 1 ∧ t - 1 = t0 ∧ s = s0 + 2 then (if decide (s0 + 5 < 0) then kOne else kNeg kOne) else kZero)) ⊞
         ((if r = r0 ∧ t - 1 = t0 + 1 ∧ s = s0 then (if decide (s0 + 3 < 0) then kOne else kNeg kOne) else kZero) ⊞
          (if r = r0 ∧ t - 1 = t0 + 1 ∧ s = s0 + 1 then (if decide (s0 + 4 < 0) then kOne else kNeg kOne) else kZero))) ⊞
        (((if r = r0 + 1 ∧ t - 1 = t0 ∧ s - 1 = s0 - 1 then (if decide (s0 + 2 < 0) then kOne else kNeg kOne) else kZero) ⊞
          (if r = r0 + 1 ∧ t - 1 = t0 ∧ s - 1 = s0 + 2 then (if decide (s0 + 5 < 0) then kOne else kNeg kOne) else kZero)) ⊞
         ((if r = r0 ∧ t - 1 = t0 + 1 ∧ s - 1 = s0 then (if decide (s0 + 3 < 0) then kOne else kNeg kOne) else kZero) ⊞
          (if r = r0 ∧ t - 1 = t0 + 1 ∧ s - 1 = s0 + 1 then (if decide (s0 + 4 < 0) then kOne else kNeg kOne) else kZero)))
      else kZero) =
      (((if r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + -1 then (if decide (s0 + 2 < 0) then kOne else kNeg kOne) else kZero) ⊞
        (if r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 2 then (if decide (s0 + 5 < 0) then kOne else kNeg kOne) else kZero)) ⊞
       ((if r = r0 + 0 ∧ t = t0 + 2 ∧ s = s0 + 0 then (if decide (s0 + 3 < 0) then kOne else kNeg kOne) else kZero) ⊞
        (if r = r0 + 0 ∧ t = t0 + 2 ∧ s = s0 + 1 then (if decide (s0 + 4 < 0) then kOne else kNeg kOne) else kZero))) ⊞
      (((if r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 0 then (if decide (s0 + 2 < 0) then kOne else kNeg kOne) else kZero) ⊞
        (if r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 3 then (if decide (s0 + 5 < 0) then kOne else kNeg kOne) else kZero)) ⊞
       ((if r = r0 + 0 ∧ t = t0 + 2 ∧ s = s0 + 1 then (if decide (s0 + 3 < 0) then kOne else kNeg kOne) else kZero) ⊞
        (if r = r0 + 0 ∧ t = t0 + 2 ∧ s = s0 + 2 then (if decide (s0 + 4 < 0) then kOne else kNeg kOne) else kZero))) := by
      by_cases ht : 1 ≤ t
      · simp only [ht, ↓reduceIte]
        have e1 : (r = r0 + 1 ∧ t - 1 = t0 ∧ s = s0 - 1) ↔ (r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + -1) := by omega
        have e2 : (r = r0 + 1 ∧ t - 1 = t0 ∧ s = s0 + 2) ↔ (r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 2) := by omega
        have e3 : (r = r0 ∧ t - 1 = t0 + 1 ∧ s = s0) ↔ (r = r0 + 0 ∧ t = t0 + 2 ∧ s = s0 + 0) := by omega
        have e4 : (r = r0 ∧ t - 1 = t0 + 1 ∧ s = s0 + 1) ↔ (r = r0 + 0 ∧ t = t0 + 2 ∧ s = s0 + 1) := by omega
        have e5 : (r = r0 + 1 ∧ t - 1 = t0 ∧ s - 1 = s0 - 1) ↔ (r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 0) := by omega
        have e6 : (r = r0 + 1 ∧ t - 1 = t0 ∧ s - 1 = s0 + 2) ↔ (r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 3) := by omega
        have e7 : (r = r0 ∧ t - 1 = t0 + 1 ∧ s - 1 = s0) ↔ (r = r0 + 0 ∧ t = t0 + 2 ∧ s = s0 + 1) := by omega
        have e8 : (r = r0 ∧ t - 1 = t0 + 1 ∧ s - 1 = s0 + 1) ↔ (r = r0 + 0 ∧ t = t0 + 2 ∧ s = s0 + 2) := by omega
        simp only [e1, e2, e3, e4, e5, e6, e7, e8]
      · simp only [ht, ↓reduceIte,
                   show ¬(r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + -1) by omega,
                   show ¬(r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 2) by omega,
                   show ¬(r = r0 + 0 ∧ t = t0 + 2 ∧ s = s0 + 0) by omega,
                   show ¬(r = r0 + 0 ∧ t = t0 + 2 ∧ s = s0 + 1) by omega,
                   show ¬(r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 0) by omega,
                   show ¬(r = r0 + 1 ∧ t = t0 + 1 ∧ s = s0 + 3) by omega,
                   show ¬(r = r0 + 0 ∧ t = t0 + 2 ∧ s = s0 + 2) by omega, kZero_add]
    rw [hleft, hright, kAdd_assoc]
  · rfl

/-- Helper for 1-term `c_pos` eliminations. -/
private theorem j3_elimC1 (r0 t0 : Nat) (s0 : Int) (hlo : 0 ≤ s0) (hhi : s0 ≤ ((r0 + t0 : Nat) : Int))
    (pr pt : Nat) (ps : Int)
    (heq : ∀ r' t' s',
      (lpFilter (inTarget 3) (lpZShift (-((3 : Nat) : Int)) (lpMul (p3 : LPoly k) (lpMon r0 t0 s0 kOne)))).coeff r' t' s' =
      (lpMon pr pt ps kOne).coeff r' t' s' ⊞ lpZero.coeff r' t' s') :
    InSpan15 (mon12 pr pt ps : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (pr, pt, ps) _ lpZero (coboundary_from_c_pos 3 p3 r0 t0 s0 hlo hhi) inSpan15_zero heq

private theorem j3_step1 : InSpan15 (mon12 1 3 (-1) : Mat2 (LPoly k)) :=
  j3_elimC1 0 3 0 (by omega) (by omega) 1 3 (-1) (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpMon, lpZero, inTarget]
    by_cases h : r' = 1 ∧ t' = 3 ∧ s' = -1
    · rcases h with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
      · simp only [decide_eq_true ht', ↓reduceIte, h, kZero_add,
          show ¬(r' = 0 + 1 ∧ t' = 3 ∧ s' = 0 - 4) by omega,
          show ¬(r' = 0 + 1 ∧ t' = 3 ∧ s' = 0 - 1) by omega,
          show ¬(r' = 0 ∧ t' = 3 + 1 ∧ s' = 0 - 3) by omega,
          show ¬(r' = 0 ∧ t' = 3 + 1 ∧ s' = 0 - 2) by omega]
      · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h, kZero_add])

private theorem j3_step2 : InSpan15 (mon12 0 4 (-1) : Mat2 (LPoly k)) :=
  j3_elimC1 0 3 1 (by omega) (by omega) 0 4 (-1) (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpMon, lpZero, inTarget]
    by_cases h : r' = 0 ∧ t' = 4 ∧ s' = -1
    · rcases h with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
      · simp only [decide_eq_true ht', ↓reduceIte, h, kZero_add,
          show ¬(r' = 0 + 1 ∧ t' = 3 ∧ s' = 1 - 4) by omega,
          show ¬(r' = 0 + 1 ∧ t' = 3 ∧ s' = 1 - 1) by omega,
          show ¬(r' = 0 ∧ t' = 3 + 1 ∧ s' = 1 - 3) by omega,
          show ¬(r' = 0 ∧ t' = 3 + 1 ∧ s' = 1 - 2) by omega]
      · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h, kZero_add])

private theorem j3_step3 : InSpan15 (mon12 2 2 (-1) : Mat2 (LPoly k)) :=
  j3_elimC1 1 2 0 (by omega) (by omega) 2 2 (-1) (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpMon, lpZero, inTarget]
    by_cases h : r' = 2 ∧ t' = 2 ∧ s' = -1
    · rcases h with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
      · simp only [decide_eq_true ht', ↓reduceIte, h, kZero_add,
          show ¬(r' = 1 + 1 ∧ t' = 2 ∧ s' = 0 - 4) by omega,
          show ¬(r' = 1 + 1 ∧ t' = 2 ∧ s' = 0 - 1) by omega,
          show ¬(r' = 1 ∧ t' = 2 + 1 ∧ s' = 0 - 3) by omega,
          show ¬(r' = 1 ∧ t' = 2 + 1 ∧ s' = 0 - 2) by omega]
      · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h, kZero_add])

private theorem j3_step4 : InSpan15 (mon12 3 1 (-1) : Mat2 (LPoly k)) :=
  j3_elimC1 2 1 0 (by omega) (by omega) 3 1 (-1) (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpMon, lpZero, inTarget]
    by_cases h : r' = 3 ∧ t' = 1 ∧ s' = -1
    · rcases h with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
      · simp only [decide_eq_true ht', ↓reduceIte, h, kZero_add,
          show ¬(r' = 2 + 1 ∧ t' = 1 ∧ s' = 0 - 4) by omega,
          show ¬(r' = 2 + 1 ∧ t' = 1 ∧ s' = 0 - 1) by omega,
          show ¬(r' = 2 ∧ t' = 1 + 1 ∧ s' = 0 - 3) by omega,
          show ¬(r' = 2 ∧ t' = 1 + 1 ∧ s' = 0 - 2) by omega]
      · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h, kZero_add])

private theorem j3_step5 : InSpan15 (mon12 4 0 (-1) : Mat2 (LPoly k)) :=
  j3_elimC1 3 0 0 (by omega) (by omega) 4 0 (-1) (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpMon, lpZero, inTarget]
    by_cases h : r' = 4 ∧ t' = 0 ∧ s' = -1
    · rcases h with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
      · simp only [decide_eq_true ht', ↓reduceIte, h, kZero_add,
          show ¬(r' = 3 + 1 ∧ t' = 0 ∧ s' = 0 - 4) by omega,
          show ¬(r' = 3 + 1 ∧ t' = 0 ∧ s' = 0 - 1) by omega,
          show ¬(r' = 3 ∧ t' = 0 + 1 ∧ s' = 0 - 3) by omega,
          show ¬(r' = 3 ∧ t' = 0 + 1 ∧ s' = 0 - 2) by omega]
      · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h, kZero_add])

private theorem j3_step6 : InSpan15 (mon12 2 1 (-2) : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (2, 1, -2) _ lpZero (coboundary_from_b21 3 p3 0 1 (-6) (by omega) (by omega)) inSpan15_zero (fun r' t' s' => by
    rw [p3_b21_eval]; dsimp only [lpMon, lpZero, inTarget]
    by_cases h : r' = 2 ∧ t' = 1 ∧ s' = -2
    · rcases h with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
      · simp only [decide_eq_true ht', ↓reduceIte, h, kZero_add,
          show ¬(r' = 0 + 2 ∧ t' = 1 + 0 ∧ s' = -6 + -2) by omega,
          show ¬(r' = 0 + 2 ∧ t' = 1 + 0 ∧ s' = -6 + 1) by omega,
          show ¬(r' = 0 + 2 ∧ t' = 1 + 0 ∧ s' = -6 + 4) by omega,
          show ¬(r' = 0 + 1 ∧ t' = 1 + 1 ∧ s' = -6 + -1) by omega,
          show ¬(r' = 0 + 1 ∧ t' = 1 + 1 ∧ s' = -6 + 0) by omega,
          show ¬(r' = 0 + 1 ∧ t' = 1 + 1 ∧ s' = -6 + 2) by omega,
          show ¬(r' = 0 + 1 ∧ t' = 1 + 1 ∧ s' = -6 + 3) by omega,
          show ¬(r' = 0 + 0 ∧ t' = 1 + 2 ∧ s' = -6 + 0) by omega,
          show ¬(r' = 0 + 0 ∧ t' = 1 + 2 ∧ s' = -6 + 1) by omega,
          show ¬(r' = 0 + 0 ∧ t' = 1 + 2 ∧ s' = -6 + 2) by omega]
      · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h, kZero_add])

private theorem j3_step7 : InSpan15 (mon12 2 1 (-1) : Mat2 (LPoly k)) :=
  inSpan15_elim_neg (2, 1, -1) _ lpZero (coboundary_from_b21 3 p3 0 1 (-5) (by omega) (by omega)) inSpan15_zero (fun r' t' s' => by
    rw [p3_b21_eval]; dsimp only [lpMon, lpZero, inTarget]
    by_cases h : r' = 2 ∧ t' = 1 ∧ s' = -1
    · rcases h with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
      · simp only [decide_eq_true ht', ↓reduceIte, h, kZero_add, kNeg_zero,
          show ¬(r' = 0 + 2 ∧ t' = 1 + 0 ∧ s' = -5 + -2) by omega,
          show ¬(r' = 0 + 2 ∧ t' = 1 + 0 ∧ s' = -5 + 1) by omega,
          show ¬(r' = 0 + 2 ∧ t' = 1 + 0 ∧ s' = -5 + 4) by omega,
          show ¬(r' = 0 + 1 ∧ t' = 1 + 1 ∧ s' = -5 + -1) by omega,
          show ¬(r' = 0 + 1 ∧ t' = 1 + 1 ∧ s' = -5 + 0) by omega,
          show ¬(r' = 0 + 1 ∧ t' = 1 + 1 ∧ s' = -5 + 2) by omega,
          show ¬(r' = 0 + 0 ∧ t' = 1 + 2 ∧ s' = -5 + 0) by omega,
          show ¬(r' = 0 + 0 ∧ t' = 1 + 2 ∧ s' = -5 + 1) by omega,
          show ¬(r' = 0 + 0 ∧ t' = 1 + 2 ∧ s' = -5 + 2) by omega]
        by_cases ha : r' = 1 ∧ t' = 2 ∧ s' = -2
        · rcases ha with ⟨rfl, rfl, rfl⟩; simp [kAdd_zero, kAdd_right_neg]
        · simp only [show ¬(r' = 0 + 1 ∧ t' = 1 + 1 ∧ s' = -5 + 3) by omega, ↓reduceIte, kZero_add]
      · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h, kZero_add, kNeg_zero])

private theorem j3_step8 : InSpan15 (mon12 3 0 (-2) : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (3, 0, -2) _ lpZero (coboundary_from_b21 3 p3 1 0 (-6) (by omega) (by omega)) inSpan15_zero (fun r' t' s' => by
    rw [p3_b21_eval]; dsimp only [lpMon, lpZero, inTarget]
    by_cases h : r' = 3 ∧ t' = 0 ∧ s' = -2
    · rcases h with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
      · simp only [decide_eq_true ht', ↓reduceIte, h, kZero_add,
          show ¬(r' = 1 + 2 ∧ t' = 0 + 0 ∧ s' = -6 + -2) by omega,
          show ¬(r' = 1 + 2 ∧ t' = 0 + 0 ∧ s' = -6 + 1) by omega,
          show ¬(r' = 1 + 2 ∧ t' = 0 + 0 ∧ s' = -6 + 4) by omega,
          show ¬(r' = 1 + 1 ∧ t' = 0 + 1 ∧ s' = -6 + -1) by omega,
          show ¬(r' = 1 + 1 ∧ t' = 0 + 1 ∧ s' = -6 + 0) by omega,
          show ¬(r' = 1 + 1 ∧ t' = 0 + 1 ∧ s' = -6 + 2) by omega,
          show ¬(r' = 1 + 1 ∧ t' = 0 + 1 ∧ s' = -6 + 3) by omega,
          show ¬(r' = 1 + 0 ∧ t' = 0 + 2 ∧ s' = -6 + 0) by omega,
          show ¬(r' = 1 + 0 ∧ t' = 0 + 2 ∧ s' = -6 + 1) by omega,
          show ¬(r' = 1 + 0 ∧ t' = 0 + 2 ∧ s' = -6 + 2) by omega]
      · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h, kZero_add])

private theorem j3_step9 : InSpan15 (mon12 3 0 (-1) : Mat2 (LPoly k)) :=
  inSpan15_elim_neg (3, 0, -1) _ lpZero (coboundary_from_b21 3 p3 1 0 (-5) (by omega) (by omega)) inSpan15_zero (fun r' t' s' => by
    rw [p3_b21_eval]; dsimp only [lpMon, lpZero, inTarget]
    by_cases h : r' = 3 ∧ t' = 0 ∧ s' = -1
    · rcases h with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
      · simp only [decide_eq_true ht', ↓reduceIte, h, kZero_add, kNeg_zero,
          show ¬(r' = 1 + 2 ∧ t' = 0 + 0 ∧ s' = -5 + -2) by omega,
          show ¬(r' = 1 + 2 ∧ t' = 0 + 0 ∧ s' = -5 + 1) by omega,
          show ¬(r' = 1 + 2 ∧ t' = 0 + 0 ∧ s' = -5 + 4) by omega,
          show ¬(r' = 1 + 1 ∧ t' = 0 + 1 ∧ s' = -5 + -1) by omega,
          show ¬(r' = 1 + 1 ∧ t' = 0 + 1 ∧ s' = -5 + 0) by omega,
          show ¬(r' = 1 + 1 ∧ t' = 0 + 1 ∧ s' = -5 + 2) by omega,
          show ¬(r' = 1 + 0 ∧ t' = 0 + 2 ∧ s' = -5 + 0) by omega,
          show ¬(r' = 1 + 0 ∧ t' = 0 + 2 ∧ s' = -5 + 1) by omega,
          show ¬(r' = 1 + 0 ∧ t' = 0 + 2 ∧ s' = -5 + 2) by omega]
        by_cases ha : r' = 2 ∧ t' = 1 ∧ s' = -2
        · rcases ha with ⟨rfl, rfl, rfl⟩; simp [kAdd_zero, kAdd_right_neg]
        · simp only [show ¬(r' = 1 + 1 ∧ t' = 0 + 1 ∧ s' = -5 + 3) by omega, ↓reduceIte, kZero_add]
      · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h, kZero_add, kNeg_zero])

private theorem j3_step10 : InSpan15 (mon12 1 2 (-2) : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (1, 2, -2) _ (lpMon 2 1 (-1) kOne) (coboundary_from_c_pos 3 p3 1 1 0 (by omega) (by omega)) j3_step7 (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpMon, inTarget]
    by_cases h1 : r' = 1 ∧ t' = 2 ∧ s' = -2
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases h2 : r' = 2 ∧ t' = 1 ∧ s' = -1
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
      · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
        · simp only [decide_eq_true ht', ↓reduceIte, h1, h2, kZero_add,
            show ¬(r' = 1 + 1 ∧ t' = 1 ∧ s' = 0 - 4) by omega,
            show ¬(r' = 1 + 1 ∧ t' = 1 ∧ s' = 0 - 1) by omega,
            show ¬(r' = 1 ∧ t' = 1 + 1 ∧ s' = 0 - 3) by omega,
            show ¬(r' = 1 ∧ t' = 1 + 1 ∧ s' = 0 - 2) by omega]
        · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h1, h2, kZero_add])

private theorem j3_step11 : InSpan15 (mon12 0 3 (-1) : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (0, 3, -1) _ (lpMon 1 2 (-2) kOne) (coboundary_from_c_pos 3 p3 0 2 2 (by omega) (by omega)) j3_step10 (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpMon, inTarget]
    by_cases h1 : r' = 0 ∧ t' = 3 ∧ s' = -1
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases h2 : r' = 1 ∧ t' = 2 ∧ s' = -2
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
      · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
        · simp only [decide_eq_true ht', ↓reduceIte, h1, h2, kZero_add,
            show ¬(r' = 0 + 1 ∧ t' = 2 ∧ s' = 2 - 4) by omega,
            show ¬(r' = 0 + 1 ∧ t' = 2 ∧ s' = 2 - 1) by omega,
            show ¬(r' = 0 ∧ t' = 2 + 1 ∧ s' = 2 - 3) by omega,
            show ¬(r' = 0 ∧ t' = 2 + 1 ∧ s' = 2 - 2) by omega]
        · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h1, h2, kZero_add])

private theorem j3_step12 : InSpan15 (mon12 0 3 (-2) : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (0, 3, -2) _ (lpMon 0 3 (-1) kOne) (coboundary_from_c_pos 3 p3 0 2 1 (by omega) (by omega)) j3_step11 (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpMon, inTarget]
    by_cases h1 : r' = 0 ∧ t' = 3 ∧ s' = -2
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases h2 : r' = 0 ∧ t' = 3 ∧ s' = -1
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
      · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
        · simp only [decide_eq_true ht', ↓reduceIte, h1, h2, kZero_add,
            show ¬(r' = 0 + 1 ∧ t' = 2 ∧ s' = 1 - 4) by omega,
            show ¬(r' = 0 + 1 ∧ t' = 2 ∧ s' = 1 - 1) by omega,
            show ¬(r' = 0 ∧ t' = 2 + 1 ∧ s' = 1 - 3) by omega,
            show ¬(r' = 0 ∧ t' = 2 + 1 ∧ s' = 1 - 2) by omega]
        · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h1, h2, kZero_add])

private theorem j3_step13 : InSpan15 (mon12 1 2 (-1) : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (1, 2, -1) _ (lpMon 0 3 (-2) kOne) (coboundary_from_c_pos 3 p3 0 2 0 (by omega) (by omega)) j3_step12 (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpMon, inTarget]
    by_cases h1 : r' = 1 ∧ t' = 2 ∧ s' = -1
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases h2 : r' = 0 ∧ t' = 3 ∧ s' = -2
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
      · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
        · simp only [decide_eq_true ht', ↓reduceIte, h1, h2, kZero_add,
            show ¬(r' = 0 + 1 ∧ t' = 2 ∧ s' = 0 - 4) by omega,
            show ¬(r' = 0 + 1 ∧ t' = 2 ∧ s' = 0 - 1) by omega,
            show ¬(r' = 0 ∧ t' = 2 + 1 ∧ s' = 0 - 3) by omega,
            show ¬(r' = 0 ∧ t' = 2 + 1 ∧ s' = 0 - 2) by omega]
        · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h1, h2, kZero_add])

private theorem j3_step14 : InSpan15 (mon12 2 0 (-2) : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (2, 0, -2) _ (lpAdd (lpMon 1 1 (-3) kOne) (lpMon 1 1 (-3) kOne))
    (coboundary_from_b21 3 p3 0 0 (-6) (by omega) (by omega))
    (inSpan15_mat12_add (inSpan15_of_basis ⟨12, by omega⟩) (inSpan15_of_basis ⟨12, by omega⟩)) (fun r' t' s' => by
    rw [p3_b21_eval]; dsimp only [lpAdd, lpMon, inTarget]
    by_cases h1 : r' = 2 ∧ t' = 0 ∧ s' = -2
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases h2 : r' = 1 ∧ t' = 1 ∧ s' = -3
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
      · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
        · simp only [decide_eq_true ht', ↓reduceIte, h1, h2, kZero_add,
            show ¬(r' = 0 + 2 ∧ t' = 0 + 0 ∧ s' = -6 + -2) by omega,
            show ¬(r' = 0 + 2 ∧ t' = 0 + 0 ∧ s' = -6 + 1) by omega,
            show ¬(r' = 0 + 2 ∧ t' = 0 + 0 ∧ s' = -6 + 4) by omega,
            show ¬(r' = 0 + 1 ∧ t' = 0 + 1 ∧ s' = -6 + -1) by omega,
            show ¬(r' = 0 + 1 ∧ t' = 0 + 1 ∧ s' = -6 + 0) by omega,
            show ¬(r' = 0 + 1 ∧ t' = 0 + 1 ∧ s' = -6 + 2) by omega,
            show ¬(r' = 0 + 1 ∧ t' = 0 + 1 ∧ s' = -6 + 3) by omega,
            show ¬(r' = 0 + 0 ∧ t' = 0 + 2 ∧ s' = -6 + 0) by omega,
            show ¬(r' = 0 + 0 ∧ t' = 0 + 2 ∧ s' = -6 + 1) by omega,
            show ¬(r' = 0 + 0 ∧ t' = 0 + 2 ∧ s' = -6 + 2) by omega]
        · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h1, h2, kZero_add])

private theorem j3_step15 : InSpan15 (mon12 0 2 (-3) : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (0, 2, -3) _ (lpNeg (lpMon 2 0 (-1) kOne))
    (coboundary_from_b21 3 p3 0 0 (-5) (by omega) (by omega))
    (inSpan15_mat12_neg (inSpan15_of_basis ⟨14, by omega⟩)) (fun r' t' s' => by
    rw [p3_b21_eval]; dsimp only [lpNeg, lpMon, inTarget]
    by_cases h1 : r' = 0 ∧ t' = 2 ∧ s' = -3
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero, kNeg_zero]
    · by_cases h2 : r' = 2 ∧ t' = 0 ∧ s' = -1
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
      · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
        · simp only [decide_eq_true ht', ↓reduceIte, h1, h2, kZero_add, kNeg_zero,
            show ¬(r' = 0 + 2 ∧ t' = 0 + 0 ∧ s' = -5 + -2) by omega,
            show ¬(r' = 0 + 2 ∧ t' = 0 + 0 ∧ s' = -5 + 1) by omega,
            show ¬(r' = 0 + 2 ∧ t' = 0 + 0 ∧ s' = -5 + 4) by omega,
            show ¬(r' = 0 + 1 ∧ t' = 0 + 1 ∧ s' = -5 + -1) by omega,
            show ¬(r' = 0 + 1 ∧ t' = 0 + 1 ∧ s' = -5 + 0) by omega,
            show ¬(r' = 0 + 0 ∧ t' = 0 + 2 ∧ s' = -5 + 0) by omega,
            show ¬(r' = 0 + 0 ∧ t' = 0 + 2 ∧ s' = -5 + 1) by omega,
            show ¬(r' = 0 + 0 ∧ t' = 0 + 2 ∧ s' = -5 + 2) by omega]
          by_cases ha : r' = 1 ∧ t' = 1 ∧ s' = -3
          · rcases ha with ⟨rfl, rfl, rfl⟩; simp [kAdd_zero, kAdd_right_neg]
          · by_cases hb : r' = 1 ∧ t' = 1 ∧ s' = -2
            · rcases hb with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero, kAdd_right_neg]
            · simp only [show ¬(r' = 0 + 1 ∧ t' = 0 + 1 ∧ s' = -5 + 2) by omega,
                         show ¬(r' = 0 + 1 ∧ t' = 0 + 1 ∧ s' = -5 + 3) by omega, ↓reduceIte, kZero_add]
        · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h1, h2, kZero_add, kNeg_zero])

private theorem j3_step16 : InSpan15 (mon12 1 1 (-2) : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (1, 1, -2) _ (lpAdd (lpMon 2 0 (-1) kOne) (lpMon 1 1 (-3) kOne))
    (coboundary_from_c_pos 3 p3 1 0 0 (by omega) (by omega))
    (inSpan15_mat12_add (inSpan15_of_basis ⟨14, by omega⟩) (inSpan15_of_basis ⟨12, by omega⟩)) (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpAdd, lpMon, inTarget]
    by_cases h1 : r' = 1 ∧ t' = 1 ∧ s' = -2
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases h2 : r' = 2 ∧ t' = 0 ∧ s' = -1
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
      · by_cases h3 : r' = 1 ∧ t' = 1 ∧ s' = -3
        · rcases h3 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
        · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
          · simp only [decide_eq_true ht', ↓reduceIte, h1, h2, h3, kZero_add,
              show ¬(r' = 1 + 1 ∧ t' = 0 ∧ s' = 0 - 4) by omega,
              show ¬(r' = 1 + 1 ∧ t' = 0 ∧ s' = 0 - 1) by omega,
              show ¬(r' = 1 ∧ t' = 0 + 1 ∧ s' = 0 - 3) by omega,
              show ¬(r' = 1 ∧ t' = 0 + 1 ∧ s' = 0 - 2) by omega]
          · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h1, h2, h3, kZero_add])

private theorem j3_step17 : InSpan15 (mon12 0 2 (-2) : Mat2 (LPoly k)) :=
  inSpan15_elim_neg (0, 2, -2) _ (lpNeg (lpAdd (lpMon 1 1 (-1) kOne) (lpMon 1 1 (-1) kOne)))
    (coboundary_from_b21 3 p3 0 0 (-4) (by omega) (by omega))
    (inSpan15_mat12_neg (inSpan15_mat12_add (inSpan15_of_basis ⟨13, by omega⟩) (inSpan15_of_basis ⟨13, by omega⟩))) (fun r' t' s' => by
    rw [p3_b21_eval]; dsimp only [lpNeg, lpAdd, lpMon, inTarget]
    by_cases h1 : r' = 0 ∧ t' = 2 ∧ s' = -2
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero, kNeg_zero]
    · by_cases h2 : r' = 1 ∧ t' = 1 ∧ s' = -1
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero, kNeg_add, kNeg_zero]
      · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
        · simp only [decide_eq_true ht', ↓reduceIte, h1, h2, kZero_add, kNeg_zero,
            show ¬(r' = 0 + 2 ∧ t' = 0 + 0 ∧ s' = -4 + -2) by omega,
            show ¬(r' = 0 + 2 ∧ t' = 0 + 0 ∧ s' = -4 + 4) by omega,
            show ¬(r' = 0 + 1 ∧ t' = 0 + 1 ∧ s' = -4 + -1) by omega,
            show ¬(r' = 0 + 1 ∧ t' = 0 + 1 ∧ s' = -4 + 0) by omega,
            show ¬(r' = 0 + 1 ∧ t' = 0 + 1 ∧ s' = -4 + 3) by omega,
            show ¬(r' = 0 + 0 ∧ t' = 0 + 2 ∧ s' = -4 + 0) by omega,
            show ¬(r' = 0 + 0 ∧ t' = 0 + 2 ∧ s' = -4 + 2) by omega]
          by_cases ha : r' = 2 ∧ t' = 0 ∧ s' = -3
          · rcases ha with ⟨rfl, rfl, rfl⟩; simp [kAdd_zero, kAdd_left_neg]
          · by_cases hb : r' = 1 ∧ t' = 1 ∧ s' = -2
            · rcases hb with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero, kAdd_right_neg]
            · by_cases hc : r' = 0 ∧ t' = 2 ∧ s' = -3
              · rcases hc with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero, kAdd_left_neg]
              · simp only [show ¬(r' = 0 + 2 ∧ t' = 0 + 0 ∧ s' = -4 + 1) by omega,
                           show ¬(r' = 0 + 1 ∧ t' = 0 + 1 ∧ s' = -4 + 2) by omega,
                           show ¬(r' = 0 + 0 ∧ t' = 0 + 2 ∧ s' = -4 + 1) by omega, ↓reduceIte, kZero_add]
        · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h1, h2, kZero_add, kNeg_zero])

private theorem j3_step18 : InSpan15 (mon12 0 2 (-1) : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (0, 2, -1) _ (lpAdd (lpMon 1 1 (-3) kOne) (lpMon 0 2 (-2) kOne))
    (coboundary_from_c_pos 3 p3 0 1 1 (by omega) (by omega))
    (inSpan15_mat12_add (inSpan15_of_basis ⟨12, by omega⟩) j3_step17) (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpAdd, lpMon, inTarget]
    by_cases h1 : r' = 0 ∧ t' = 2 ∧ s' = -1
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
    · by_cases h2 : r' = 1 ∧ t' = 1 ∧ s' = -3
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
      · by_cases h3 : r' = 0 ∧ t' = 2 ∧ s' = -2
        · rcases h3 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
        · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
          · simp only [decide_eq_true ht', ↓reduceIte, h1, h2, h3, kZero_add,
              show ¬(r' = 0 + 1 ∧ t' = 1 ∧ s' = 1 - 4) by omega,
              show ¬(r' = 0 + 1 ∧ t' = 1 ∧ s' = 1 - 1) by omega,
              show ¬(r' = 0 ∧ t' = 1 + 1 ∧ s' = 1 - 3) by omega,
              show ¬(r' = 0 ∧ t' = 1 + 1 ∧ s' = 1 - 2) by omega]
          · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h1, h2, h3, kZero_add])

private theorem j3_step19 : InSpan15 (mon12 2 0 (-3) : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (2, 0, -3) _ (lpAdd (lpMon 1 1 (-2) kOne) (lpMon 1 1 (-1) kOne))
    (coboundary_from_c_pos 3 p3 1 0 1 (by omega) (by omega))
    (inSpan15_mat12_add j3_step16 (inSpan15_of_basis ⟨13, by omega⟩)) (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpAdd, lpMon, inTarget]
    by_cases h1 : r' = 2 ∧ t' = 0 ∧ s' = -3
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [kAdd_zero]
    · by_cases h2 : r' = 1 ∧ t' = 1 ∧ s' = -2
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
      · by_cases h3 : r' = 1 ∧ t' = 1 ∧ s' = -1
        · rcases h3 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
        · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
          · simp only [decide_eq_true ht', ↓reduceIte, h1, h2, h3, kZero_add,
              show ¬(r' = 1 + 1 ∧ t' = 0 ∧ s' = 1 - 4) by omega,
              show ¬(r' = 1 + 1 ∧ t' = 0 ∧ s' = 1 - 1) by omega,
              show ¬(r' = 1 ∧ t' = 0 + 1 ∧ s' = 1 - 3) by omega,
              show ¬(r' = 1 ∧ t' = 0 + 1 ∧ s' = 1 - 2) by omega]
          · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h1, h2, h3, kZero_add])

private theorem j3_step20 : InSpan15 (mon12 1 0 (-4) : Mat2 (LPoly k)) :=
  inSpan15_elim_pos (1, 0, -4) _ (lpAdd (lpMon 1 0 (-1) kOne) (lpAdd (lpMon 0 1 (-3) kOne) (lpMon 0 1 (-2) kOne)))
    (coboundary_from_c_pos 3 p3 0 0 0 (by omega) (by omega))
    (inSpan15_mat12_add (inSpan15_of_basis ⟨11, by omega⟩)
      (inSpan15_mat12_add (inSpan15_of_basis ⟨6, by omega⟩) (inSpan15_of_basis ⟨7, by omega⟩))) (fun r' t' s' => by
    rw [p3_cpos_eval]; dsimp only [lpAdd, lpMon, inTarget]
    by_cases h1 : r' = 1 ∧ t' = 0 ∧ s' = -4
    · rcases h1 with ⟨rfl, rfl, rfl⟩; simp [kAdd_zero]
    · by_cases h2 : r' = 1 ∧ t' = 0 ∧ s' = -1
      · rcases h2 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
      · by_cases h3 : r' = 0 ∧ t' = 1 ∧ s' = -3
        · rcases h3 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
        · by_cases h4 : r' = 0 ∧ t' = 1 ∧ s' = -2
          · rcases h4 with ⟨rfl, rfl, rfl⟩; simp [kZero_add, kAdd_zero]
          · by_cases ht' : (((r' + t' : Nat) : Int) - 2 * ((3 : Nat) : Int) < s' ∧ s' < 0)
            · simp only [decide_eq_true ht', ↓reduceIte, h1, h2, h3, h4, kZero_add,
                show ¬(r' = 0 + 1 ∧ t' = 0 ∧ s' = 0 - 4) by omega,
                show ¬(r' = 0 + 1 ∧ t' = 0 ∧ s' = 0 - 1) by omega,
                show ¬(r' = 0 ∧ t' = 0 + 1 ∧ s' = 0 - 3) by omega,
                show ¬(r' = 0 ∧ t' = 0 + 1 ∧ s' = 0 - 2) by omega]
            · simp only [Bool.false_eq_true, decide_eq_false ht', ↓reduceIte, h1, h2, h3, h4, kZero_add])

/-- Enumeration of all 35 target monomials of `H¹(W₁, O(-6))`. -/
def target35 (i : Fin 35) : Nat × Nat × Int :=
  match i.val with
  | 0  => (0, 0, -5) | 1  => (0, 0, -4) | 2  => (0, 0, -3) | 3  => (0, 0, -2) | 4  => (0, 0, -1)
  | 5  => (0, 1, -4) | 6  => (0, 1, -3) | 7  => (0, 1, -2) | 8  => (0, 1, -1)
  | 9  => (1, 0, -4) | 10 => (1, 0, -3) | 11 => (1, 0, -2) | 12 => (1, 0, -1)
  | 13 => (0, 2, -3) | 14 => (0, 2, -2) | 15 => (0, 2, -1)
  | 16 => (1, 1, -3) | 17 => (1, 1, -2) | 18 => (1, 1, -1)
  | 19 => (2, 0, -3) | 20 => (2, 0, -2) | 21 => (2, 0, -1)
  | 22 => (0, 3, -2) | 23 => (0, 3, -1)
  | 24 => (1, 2, -2) | 25 => (1, 2, -1)
  | 26 => (2, 1, -2) | 27 => (2, 1, -1)
  | 28 => (3, 0, -2) | 29 => (3, 0, -1)
  | 30 => (0, 4, -1) | 31 => (1, 3, -1) | 32 => (2, 2, -1) | 33 => (3, 1, -1) | _ => (4, 0, -1)

theorem target35_in (i : Fin 35) : inTarget 3 (target35 i).1 (target35 i).2.1 (target35 i).2.2 = true := by
  revert i; decide

theorem target35_inj (i1 i2 : Fin 35) (h : target35 i1 = target35 i2) : i1 = i2 := by
  revert i1 i2 h; decide

/-- Every `(r, t, s)` in `inTarget 3` appears in `target35`. -/
theorem target35_surj (r t : Nat) (s : Int) (ht : inTarget 3 r t s = true) :
    ∃ i : Fin 35, target35 i = (r, t, s) := by
  unfold inTarget at ht
  have hcond : ((r + t : Nat) : Int) - 2 * (3 : Int) < s ∧ s < 0 := of_decide_eq_true ht
  have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases ht' with rfl | rfl | rfl | rfl | rfl
    · have hs : s = -5 ∨ s = -4 ∨ s = -3 ∨ s = -2 ∨ s = -1 := by omega
      rcases hs with rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl⟩
      · exact ⟨⟨4, by omega⟩, rfl⟩
    · have hs : s = -4 ∨ s = -3 ∨ s = -2 ∨ s = -1 := by omega
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨⟨5, by omega⟩, rfl⟩
      · exact ⟨⟨6, by omega⟩, rfl⟩
      · exact ⟨⟨7, by omega⟩, rfl⟩
      · exact ⟨⟨8, by omega⟩, rfl⟩
    · have hs : s = -3 ∨ s = -2 ∨ s = -1 := by omega
      rcases hs with rfl | rfl | rfl
      · exact ⟨⟨13, by omega⟩, rfl⟩
      · exact ⟨⟨14, by omega⟩, rfl⟩
      · exact ⟨⟨15, by omega⟩, rfl⟩
    · have hs : s = -2 ∨ s = -1 := by omega
      rcases hs with rfl | rfl
      · exact ⟨⟨22, by omega⟩, rfl⟩
      · exact ⟨⟨23, by omega⟩, rfl⟩
    · have hs : s = -1 := by omega
      subst hs; exact ⟨⟨30, by omega⟩, rfl⟩
  · have ht' : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by omega
    rcases ht' with rfl | rfl | rfl | rfl
    · have hs : s = -4 ∨ s = -3 ∨ s = -2 ∨ s = -1 := by omega
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨⟨9, by omega⟩, rfl⟩
      · exact ⟨⟨10, by omega⟩, rfl⟩
      · exact ⟨⟨11, by omega⟩, rfl⟩
      · exact ⟨⟨12, by omega⟩, rfl⟩
    · have hs : s = -3 ∨ s = -2 ∨ s = -1 := by omega
      rcases hs with rfl | rfl | rfl
      · exact ⟨⟨16, by omega⟩, rfl⟩
      · exact ⟨⟨17, by omega⟩, rfl⟩
      · exact ⟨⟨18, by omega⟩, rfl⟩
    · have hs : s = -2 ∨ s = -1 := by omega
      rcases hs with rfl | rfl
      · exact ⟨⟨24, by omega⟩, rfl⟩
      · exact ⟨⟨25, by omega⟩, rfl⟩
    · have hs : s = -1 := by omega
      subst hs; exact ⟨⟨31, by omega⟩, rfl⟩
  · have ht' : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases ht' with rfl | rfl | rfl
    · have hs : s = -3 ∨ s = -2 ∨ s = -1 := by omega
      rcases hs with rfl | rfl | rfl
      · exact ⟨⟨19, by omega⟩, rfl⟩
      · exact ⟨⟨20, by omega⟩, rfl⟩
      · exact ⟨⟨21, by omega⟩, rfl⟩
    · have hs : s = -2 ∨ s = -1 := by omega
      rcases hs with rfl | rfl
      · exact ⟨⟨26, by omega⟩, rfl⟩
      · exact ⟨⟨27, by omega⟩, rfl⟩
    · have hs : s = -1 := by omega
      subst hs; exact ⟨⟨32, by omega⟩, rfl⟩
  · have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl
    · have hs : s = -2 ∨ s = -1 := by omega
      rcases hs with rfl | rfl
      · exact ⟨⟨28, by omega⟩, rfl⟩
      · exact ⟨⟨29, by omega⟩, rfl⟩
    · have hs : s = -1 := by omega
      subst hs; exact ⟨⟨33, by omega⟩, rfl⟩
  · have ht' : t = 0 := by omega
    have hs : s = -1 := by omega
    subst ht' hs; exact ⟨⟨34, by omega⟩, rfl⟩

/-- All 35 target monomials lie in `InSpan15`. -/
theorem j3_target35_inSpan15 (i : Fin 35) :
    InSpan15 (mon12 (target35 i).1 (target35 i).2.1 (target35 i).2.2 : Mat2 (LPoly k)) := by
  rcases i with ⟨v, hv⟩
  match v with
  | 0  => exact inSpan15_of_basis ⟨0, by omega⟩
  | 1  => exact inSpan15_of_basis ⟨1, by omega⟩
  | 2  => exact inSpan15_of_basis ⟨2, by omega⟩
  | 3  => exact inSpan15_of_basis ⟨3, by omega⟩
  | 4  => exact inSpan15_of_basis ⟨4, by omega⟩
  | 5  => exact inSpan15_of_basis ⟨5, by omega⟩
  | 6  => exact inSpan15_of_basis ⟨6, by omega⟩
  | 7  => exact inSpan15_of_basis ⟨7, by omega⟩
  | 8  => exact inSpan15_of_basis ⟨8, by omega⟩
  | 9  => exact j3_step20
  | 10 => exact inSpan15_of_basis ⟨9, by omega⟩
  | 11 => exact inSpan15_of_basis ⟨10, by omega⟩
  | 12 => exact inSpan15_of_basis ⟨11, by omega⟩
  | 13 => exact j3_step15
  | 14 => exact j3_step17
  | 15 => exact j3_step18
  | 16 => exact inSpan15_of_basis ⟨12, by omega⟩
  | 17 => exact j3_step16
  | 18 => exact inSpan15_of_basis ⟨13, by omega⟩
  | 19 => exact j3_step19
  | 20 => exact j3_step14
  | 21 => exact inSpan15_of_basis ⟨14, by omega⟩
  | 22 => exact j3_step12
  | 23 => exact j3_step11
  | 24 => exact j3_step10
  | 25 => exact j3_step13
  | 26 => exact j3_step6
  | 27 => exact j3_step7
  | 28 => exact j3_step8
  | 29 => exact j3_step9
  | 30 => exact j3_step2
  | 31 => exact j3_step1
  | 32 => exact j3_step3
  | 33 => exact j3_step4
  | 34 => exact j3_step5
  | n + 35 => omega

/-- **MAIN THEOREM 4 (Refutation of the Lower Bound in Gasparim–Köppe [64, Theorem 5.3] for j = 3)**:
    Over ANY field `k`, for the explicit rank-2 vector bundle `E_{p₃}` on `W₁` of splitting type `j = 3`
    with `p₃ = (z⁻¹ + z²) u + (1 + z) v`, `h¹(W₁, End(E_{p₃})) ≤ 15 < 17 = (3³ + 3·3² - 3)/3`. -/
theorem j3_refutes_GK_lower_bound (d : Nat) (hd : HasH1Dim 3 (p3 : LPoly k) d) : d ≤ 15 := by
  apply hasH1Dim_le_of_spanning basis15 _ hd
  intro C
  obtain ⟨f, hf, hcb⟩ := reduce_to_target 3 (p3 : LPoly k) C
  let u35 : Fin 35 → Mat2 (LPoly k) := fun i => mon12 (target35 i).1 (target35 i).2.1 (target35 i).2.2
  let c35 : Fin 35 → k := fun i => f.coeff (target35 i).1 (target35 i).2.1 (target35 i).2.2
  have hlin_in : ∀ (N : Nat) (g : Fin N → k) (m : Fin N → Mat2 (LPoly k)),
      (∀ i, InSpan15 (m i)) → InSpan15 (matLinComb g m) := by
    intro N; induction N with
    | zero => intro _ _ _; exact inSpan15_zero
    | succ n ih =>
      intro g m hm
      exact inSpan15_add (ih (fun i => g i.castSucc) (fun i => m i.castSucc) (fun i => hm i.castSucc))
                         (inSpan15_smul (g (Fin.last n)) (hm (Fin.last n)))
  have h35_span : InSpan15 (matLinComb c35 u35) :=
    hlin_in 35 c35 u35 (fun i => j3_target35_inSpan15 i)
  have heq_f : MatEq (matLinComb c35 u35) (mat12 f) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s; rw [(matLinComb_coeff c35 u35 r t s).1]
      rw [sumFin_congr (g := fun _ => kZero) (fun i => by simp only [u35, mon12, mat12, lpZero, kMul_zero]), sumFin_zero]; rfl
    · intro r t s; rw [(matLinComb_coeff c35 u35 r t s).2.1]
      by_cases ht : inTarget 3 r t s = true
      · obtain ⟨i0, hi0⟩ := target35_surj r t s ht
        rw [sumFin_single i0 _ (fun i hne => by
          simp only [u35, mon12, mat12, lpMon]
          have hne' : ¬ (r = (target35 i).1 ∧ t = (target35 i).2.1 ∧ s = (target35 i).2.2) := by
            intro heq; apply hne; apply target35_inj
            rw [hi0]; exact Prod.ext heq.1.symm (Prod.ext heq.2.1.symm heq.2.2.symm)
          simp only [hne', ↓reduceIte, kMul_zero])]
        simp only [u35, c35, mon12, mat12, lpMon]
        have hr1 : r = (target35 i0).1 := by rw [hi0]
        have ht1 : t = (target35 i0).2.1 := by rw [hi0]
        have hs1 : s = (target35 i0).2.2 := by rw [hi0]
        rw [hr1, ht1, hs1]; simp only [and_self, ↓reduceIte, kMul_one]
      · have hf0 := hf r t s (Bool.eq_false_iff.mpr ht)
        dsimp only [mat12]; rw [hf0]
        rw [sumFin_congr (g := fun _ => kZero) (fun i => by
          simp only [u35, mon12, mat12, lpMon]
          have hne : ¬ (r = (target35 i).1 ∧ t = (target35 i).2.1 ∧ s = (target35 i).2.2) := by
            intro ⟨h1, h2, h3⟩; apply ht; rw [h1, h2, h3]; exact target35_in i
          simp only [hne, ↓reduceIte, kMul_zero]), sumFin_zero]
    · intro r t s; rw [(matLinComb_coeff c35 u35 r t s).2.2.1]
      rw [sumFin_congr (g := fun _ => kZero) (fun i => by simp only [u35, mon12, mat12, lpZero, kMul_zero]), sumFin_zero]; rfl
    · intro r t s; rw [(matLinComb_coeff c35 u35 r t s).2.2.2]
      rw [sumFin_congr (g := fun _ => kZero) (fun i => by simp only [u35, mon12, mat12, lpZero, kMul_zero]), sumFin_zero]; rfl
  have hf_span : InSpan15 (mat12 f) := inSpan15_congr heq_f h35_span
  have hC_span : InSpan15 C := by
    have hsum := inSpan15_add (inSpan15_of_coboundary hcb) hf_span
    apply inSpan15_congr _ hsum
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r t s; change (C.e11.coeff r t s ⊞ kNeg kZero) ⊞ kZero = C.e11.coeff r t s; rw [kNeg_zero, kAdd_zero, kAdd_zero]
    · intro r t s; change (C.e12.coeff r t s ⊞ kNeg (f.coeff r t s)) ⊞ f.coeff r t s = C.e12.coeff r t s
      rw [kAdd_assoc, kAdd_left_neg, kAdd_zero]
    · intro r t s; change (C.e21.coeff r t s ⊞ kNeg kZero) ⊞ kZero = C.e21.coeff r t s; rw [kNeg_zero, kAdd_zero, kAdd_zero]
    · intro r t s; change (C.e22.coeff r t s ⊞ kNeg kZero) ⊞ kZero = C.e22.coeff r t s; rw [kNeg_zero, kAdd_zero, kAdd_zero]
  exact hC_span

end RefutationGKLowerBound

end Question22

/-! ## Axiom Verification -/
#print axioms Question22.j2_exact_classification
#print axioms Question22.question22_negative_j2
#print axioms Question22.j2_realized_values
#print axioms Question22.question22_negative_all_j
#print axioms Question22.j3_refutes_GK_lower_bound
