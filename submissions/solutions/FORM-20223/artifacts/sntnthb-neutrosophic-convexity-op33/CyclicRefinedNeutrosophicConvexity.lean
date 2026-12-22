/-!
# Convexity in n-Cyclic Refined Neutrosophic Vector Spaces

Complete, loophole-free formal resolution of Open Problem 33 from
A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37-42 (2022),
DOI 10.54216/jnfs.030204:

  Open Problem 33: "Define convexity in n-cyclic refined neutrosophic vector spaces."

Standalone pure Lean 4 (v4.36.0), `Init`-only (zero external imports),
zero custom axioms.
-/

namespace CyclicRefinedNeutrosophicConvexity

/-! ## Section 1: Linearly Ordered Fields, Vector Spaces, and Finite Sums -/

class OrderedField (F : Type u) where
  fZero : F
  fOne : F
  fAdd : F → F → F
  fNeg : F → F
  fMul : F → F → F
  fInv : F → F
  fLe : F → F → Prop
  fAdd_assoc : ∀ a b c : F, fAdd (fAdd a b) c = fAdd a (fAdd b c)
  fAdd_comm : ∀ a b : F, fAdd a b = fAdd b a
  fZero_add : ∀ a : F, fAdd fZero a = a
  fAdd_left_neg : ∀ a : F, fAdd (fNeg a) a = fZero
  fMul_assoc : ∀ a b c : F, fMul (fMul a b) c = fMul a (fMul b c)
  fMul_comm : ∀ a b : F, fMul a b = fMul b a
  fOne_mul : ∀ a : F, fMul fOne a = a
  fLeft_distrib : ∀ a b c : F, fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c)
  fZero_ne_one : fZero ≠ fOne
  fMul_inv_cancel : ∀ a : F, a ≠ fZero → fMul a (fInv a) = fOne
  fLe_refl : ∀ a : F, fLe a a
  fLe_antisymm : ∀ a b : F, fLe a b → fLe b a → a = b
  fLe_trans : ∀ a b c : F, fLe a b → fLe b c → fLe a c
  fLe_total : ∀ a b : F, fLe a b ∨ fLe b a
  fAdd_le_add_right : ∀ a b c : F, fLe a b → fLe (fAdd a c) (fAdd b c)
  fMul_nonneg : ∀ a b : F, fLe fZero a → fLe fZero b → fLe fZero (fMul a b)

open OrderedField

section OrderedFieldLemmas

variable {F : Type u} [OrderedField F]

def fSub (a b : F) : F := fAdd a (fNeg b)
def fLt (a b : F) : Prop := fLe a b ∧ a ≠ b

def fOfNat : Nat → F
  | 0 => fZero
  | n + 1 => fAdd (fOfNat n) fOne

theorem fAdd_zero (a : F) : fAdd a fZero = a := by
  rw [fAdd_comm, fZero_add]

theorem fAdd_right_neg (a : F) : fAdd a (fNeg a) = fZero := by
  rw [fAdd_comm, fAdd_left_neg]

theorem fMul_one (a : F) : fMul a fOne = a := by
  rw [fMul_comm, fOne_mul]

theorem fRight_distrib (a b c : F) : fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
  rw [fMul_comm, fLeft_distrib, fMul_comm c a, fMul_comm c b]

theorem fAdd_left_cancel {a b c : F} (h : fAdd a b = fAdd a c) : b = c := by
  have h1 := congrArg (fAdd (fNeg a)) h
  rw [← fAdd_assoc, ← fAdd_assoc, fAdd_left_neg, fZero_add, fZero_add] at h1
  exact h1

theorem fAdd_right_cancel {a b c : F} (h : fAdd a c = fAdd b c) : a = b := by
  rw [fAdd_comm a c, fAdd_comm b c] at h
  exact fAdd_left_cancel h

theorem fNeg_zero : fNeg (fZero : F) = fZero := by
  apply fAdd_left_cancel (a := fZero)
  rw [fAdd_right_neg, fZero_add]

theorem fNeg_neg (a : F) : fNeg (fNeg a) = a := by
  apply fAdd_left_cancel (a := fNeg a)
  rw [fAdd_right_neg, fAdd_left_neg]

theorem fNeg_add (a b : F) : fNeg (fAdd a b) = fAdd (fNeg a) (fNeg b) := by
  apply fAdd_left_cancel (a := fAdd a b)
  rw [fAdd_right_neg]
  have h : fAdd (fAdd a b) (fAdd (fNeg a) (fNeg b)) =
      fAdd (fAdd a (fNeg a)) (fAdd b (fNeg b)) := by
    rw [fAdd_assoc, ← fAdd_assoc b, fAdd_comm b (fNeg a), fAdd_assoc (fNeg a), ← fAdd_assoc a]
  rw [h, fAdd_right_neg, fAdd_right_neg, fZero_add]

theorem fMul_zero (a : F) : fMul a fZero = fZero := by
  apply fAdd_left_cancel (a := fMul a fZero)
  rw [← fLeft_distrib, fZero_add, fAdd_zero]

theorem fZero_mul (a : F) : fMul fZero a = fZero := by
  rw [fMul_comm, fMul_zero]

theorem fMul_neg (a b : F) : fMul a (fNeg b) = fNeg (fMul a b) := by
  apply fAdd_left_cancel (a := fMul a b)
  rw [← fLeft_distrib, fAdd_right_neg, fMul_zero, fAdd_right_neg]

theorem fNeg_mul (a b : F) : fMul (fNeg a) b = fNeg (fMul a b) := by
  rw [fMul_comm, fMul_neg, fMul_comm]

theorem fNeg_mul_neg (a b : F) : fMul (fNeg a) (fNeg b) = fMul a b := by
  rw [fNeg_mul, fMul_neg, fNeg_neg]

theorem fSub_self (a : F) : fSub a a = fZero := fAdd_right_neg a

theorem fSub_eq_zero {a b : F} : fSub a b = fZero ↔ a = b := by
  constructor
  · intro h
    apply fAdd_right_cancel (c := fNeg b)
    rw [fAdd_right_neg]
    exact h
  · intro h
    rw [h, fSub_self]

theorem fAdd_sub_cancel (a b : F) : fSub (fAdd a b) b = a := by
  unfold fSub
  rw [fAdd_assoc, fAdd_right_neg, fAdd_zero]

theorem fSub_add_cancel (a b : F) : fAdd (fSub a b) b = a := by
  unfold fSub
  rw [fAdd_assoc, fAdd_left_neg, fAdd_zero]

theorem fMul_left_cancel {a b c : F} (ha : a ≠ fZero) (h : fMul a b = fMul a c) : b = c := by
  have h1 := congrArg (fMul (fInv a)) h
  rw [← fMul_assoc, ← fMul_assoc, fMul_comm (fInv a) a, fMul_inv_cancel a ha,
      fOne_mul, fOne_mul] at h1
  exact h1

theorem fMul_eq_zero {a b : F} (h : fMul a b = fZero) : a = fZero ∨ b = fZero := by
  by_cases ha : a = fZero
  · exact Or.inl ha
  · right
    apply fMul_left_cancel ha
    rw [h, fMul_zero]

theorem fAdd_le_add_left {a b : F} (c : F) (h : fLe a b) : fLe (fAdd c a) (fAdd c b) := by
  rw [fAdd_comm c a, fAdd_comm c b]
  exact fAdd_le_add_right a b c h

theorem fAdd_le_add {a b c d : F} (h1 : fLe a b) (h2 : fLe c d) :
    fLe (fAdd a c) (fAdd b d) :=
  fLe_trans _ _ _ (fAdd_le_add_right a b c h1) (fAdd_le_add_left b h2)

theorem fAdd_nonneg {a b : F} (ha : fLe fZero a) (hb : fLe fZero b) :
    fLe fZero (fAdd a b) := by
  have h := fAdd_le_add ha hb
  rw [fZero_add] at h
  exact h

theorem fNeg_le_neg {a b : F} (h : fLe a b) : fLe (fNeg b) (fNeg a) := by
  have h1 := fAdd_le_add_right a b (fAdd (fNeg a) (fNeg b)) h
  have hl : fAdd a (fAdd (fNeg a) (fNeg b)) = fNeg b := by
    rw [← fAdd_assoc, fAdd_right_neg, fZero_add]
  have hr : fAdd b (fAdd (fNeg a) (fNeg b)) = fNeg a := by
    rw [fAdd_comm (fNeg a) (fNeg b), ← fAdd_assoc, fAdd_right_neg, fZero_add]
  rw [hl, hr] at h1
  exact h1

theorem fSub_nonneg {a b : F} : fLe fZero (fSub b a) ↔ fLe a b := by
  constructor
  · intro h
    have h1 := fAdd_le_add_right fZero (fSub b a) a h
    rw [fZero_add, fSub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := fAdd_le_add_right a b (fNeg a) h
    rw [fAdd_right_neg] at h1
    exact h1

theorem fSq_nonneg (a : F) : fLe fZero (fMul a a) := by
  rcases fLe_total fZero a with ha | ha
  · exact fMul_nonneg a a ha ha
  · have hna : fLe fZero (fNeg a) := by
      have h := fNeg_le_neg ha
      rw [fNeg_zero] at h
      exact h
    have hsq := fMul_nonneg (fNeg a) (fNeg a) hna hna
    rw [fNeg_mul_neg] at hsq
    exact hsq

theorem fZero_le_one : fLe (fZero : F) fOne := by
  have h := fSq_nonneg (fOne : F)
  rw [fOne_mul] at h
  exact h

theorem fZero_lt_one : fLt (fZero : F) fOne :=
  ⟨fZero_le_one, fZero_ne_one⟩

theorem fOfNat_nonneg (n : Nat) : fLe (fZero : F) (fOfNat n) := by
  induction n with
  | zero => exact fLe_refl fZero
  | succ k ih => exact fAdd_nonneg ih fZero_le_one

theorem fOfNat_pos {n : Nat} (hn : n ≥ 1) : fLt (fZero : F) (fOfNat n) := by
  cases n with
  | zero => omega
  | succ k =>
    refine ⟨fOfNat_nonneg (k + 1), ?_⟩
    intro heq
    have h1 : fLe (fOne : F) (fAdd (fOfNat k) fOne) := by
      have h := fAdd_le_add_right (fZero : F) (fOfNat k) fOne (fOfNat_nonneg k)
      rw [fZero_add] at h
      exact h
    change fZero = fAdd (fOfNat k) fOne at heq
    rw [← heq] at h1
    exact fZero_ne_one (fLe_antisymm fZero fOne fZero_le_one h1)

theorem fOfNat_ne_zero {n : Nat} (hn : n ≥ 1) : (fOfNat n : F) ≠ fZero :=
  fun h => (fOfNat_pos hn).2 h.symm

theorem fOfNat_add (m n : Nat) : (fOfNat (m + n) : F) = fAdd (fOfNat m) (fOfNat n) := by
  induction n with
  | zero => simp [fOfNat, fAdd_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    change fAdd (fOfNat (m + k)) fOne = fAdd (fOfNat m) (fAdd (fOfNat k) fOne)
    rw [ih, fAdd_assoc]

theorem fInv_pos {a : F} (ha : fLt fZero a) : fLt fZero (fInv a) := by
  have hne : a ≠ fZero := fun h => ha.2 h.symm
  have hinv_ne : fInv a ≠ fZero := by
    intro h
    have h1 := fMul_inv_cancel a hne
    rw [h, fMul_zero] at h1
    exact fZero_ne_one h1
  refine ⟨?_, fun h => hinv_ne h.symm⟩
  rcases fLe_total fZero (fInv a) with h | h
  · exact h
  · have hneg : fLe fZero (fNeg (fInv a)) := by
      have h1 := fNeg_le_neg h
      rw [fNeg_zero] at h1
      exact h1
    have hmul := fMul_nonneg a (fNeg (fInv a)) ha.1 hneg
    rw [fMul_neg, fMul_inv_cancel a hne] at hmul
    have h1 := fAdd_le_add_right fZero (fNeg fOne) fOne hmul
    rw [fZero_add, fAdd_left_neg] at h1
    exact False.elim (fZero_ne_one (fLe_antisymm fZero fOne fZero_le_one h1))

theorem fAdd_eq_zero_of_nonneg {a b : F} (ha : fLe fZero a) (hb : fLe fZero b)
    (hab : fAdd a b = fZero) : a = fZero ∧ b = fZero := by
  have ha0 : fLe a fZero := by
    have h1 := fAdd_le_add_left a hb
    rw [fAdd_zero, hab] at h1
    exact h1
  have haeq : a = fZero := fLe_antisymm a fZero ha0 ha
  rw [haeq, fZero_add] at hab
  exact ⟨haeq, hab⟩

theorem fMul_le_mul_of_nonneg_left {a b c : F} (hc : fLe fZero c) (h : fLe a b) :
    fLe (fMul c a) (fMul c b) := by
  have h1 : fLe fZero (fSub b a) := fSub_nonneg.mpr h
  have h2 := fMul_nonneg c (fSub b a) hc h1
  have h3 : fMul c (fSub b a) = fSub (fMul c b) (fMul c a) := by
    unfold fSub
    rw [fLeft_distrib, fMul_neg]
  rw [h3] at h2
  exact fSub_nonneg.mp h2

end OrderedFieldLemmas

/-! ### Vector Spaces over an Ordered Field -/

class VecSpace (F : Type u) [OrderedField F] (V : Type v) where
  vZero : V
  vAdd : V → V → V
  vNeg : V → V
  vSmul : F → V → V
  vAdd_assoc : ∀ u v w : V, vAdd (vAdd u v) w = vAdd u (vAdd v w)
  vAdd_comm : ∀ u v : V, vAdd u v = vAdd v u
  vZero_add : ∀ v : V, vAdd vZero v = v
  vAdd_left_neg : ∀ v : V, vAdd (vNeg v) v = vZero
  vOne_smul : ∀ v : V, vSmul fOne v = v
  vMul_smul : ∀ a b : F, ∀ v : V, vSmul (fMul a b) v = vSmul a (vSmul b v)
  vSmul_add : ∀ a : F, ∀ u v : V, vSmul a (vAdd u v) = vAdd (vSmul a u) (vSmul a v)
  vAdd_smul : ∀ a b : F, ∀ v : V, vSmul (fAdd a b) v = vAdd (vSmul a v) (vSmul b v)

open VecSpace

section VecSpaceLemmas

variable {F : Type u} [OrderedField F] {V : Type v} [VecSpace F V]

def vSub (u v : V) : V := vAdd (F := F) u (vNeg (F := F) v)

theorem vAdd_zero (v : V) : vAdd (F := F) v (vZero (F := F)) = v := by
  rw [vAdd_comm, vZero_add]

theorem vAdd_right_neg (v : V) : vAdd (F := F) v (vNeg (F := F) v) = vZero (F := F) := by
  rw [vAdd_comm, vAdd_left_neg]

theorem vAdd_left_cancel {u v w : V} (h : vAdd (F := F) u v = vAdd (F := F) u w) : v = w := by
  have h1 := congrArg (vAdd (F := F) (vNeg (F := F) u)) h
  rw [← vAdd_assoc, ← vAdd_assoc, vAdd_left_neg, vZero_add, vZero_add] at h1
  exact h1

theorem vZero_smul (v : V) : vSmul (fZero : F) v = vZero (F := F) := by
  apply vAdd_left_cancel (F := F) (u := vSmul (fZero : F) v)
  rw [← vAdd_smul, fZero_add, vAdd_zero]

theorem vSmul_zero (a : F) : vSmul a (vZero (F := F) : V) = vZero (F := F) := by
  apply vAdd_left_cancel (F := F) (u := vSmul a (vZero (F := F) : V))
  rw [← vSmul_add, vZero_add, vAdd_zero]

theorem vNeg_smul (a : F) (v : V) : vSmul (fNeg a) v = vNeg (F := F) (vSmul a v) := by
  apply vAdd_left_cancel (F := F) (u := vSmul a v)
  rw [← vAdd_smul, fAdd_right_neg, vZero_smul, vAdd_right_neg]

theorem vSmul_neg (a : F) (v : V) : vSmul a (vNeg (F := F) v) = vNeg (F := F) (vSmul a v) := by
  apply vAdd_left_cancel (F := F) (u := vSmul a v)
  rw [← vSmul_add, vAdd_right_neg, vSmul_zero, vAdd_right_neg]

theorem vNeg_vAdd (u v : V) :
    vNeg (F := F) (vAdd (F := F) u v) = vAdd (F := F) (vNeg (F := F) u) (vNeg (F := F) v) := by
  apply vAdd_left_cancel (F := F) (u := vAdd (F := F) u v)
  rw [vAdd_right_neg]
  have h : vAdd (F := F) (vAdd (F := F) u v)
        (vAdd (F := F) (vNeg (F := F) u) (vNeg (F := F) v)) =
      vAdd (F := F) (vAdd (F := F) u (vNeg (F := F) u))
        (vAdd (F := F) v (vNeg (F := F) v)) := by
    rw [vAdd_assoc, ← vAdd_assoc v, vAdd_comm v (vNeg (F := F) u),
        vAdd_assoc (vNeg (F := F) u), ← vAdd_assoc u]
  rw [h, vAdd_right_neg, vAdd_right_neg, vZero_add]

theorem vNeg_zero : vNeg (F := F) (vZero (F := F) : V) = vZero (F := F) := by
  apply vAdd_left_cancel (F := F) (u := vZero (F := F))
  rw [vAdd_right_neg, vZero_add]

theorem vSmul_eq_zero {a : F} {v : V} (ha : a ≠ fZero) (h : vSmul a v = vZero (F := F)) :
    v = vZero (F := F) := by
  have h1 := congrArg (vSmul (fInv a)) h
  rw [← vMul_smul, fMul_comm (fInv a) a, fMul_inv_cancel a ha, vOne_smul, vSmul_zero] at h1
  exact h1

end VecSpaceLemmas

instance orderedFieldVecSpace (F : Type u) [OrderedField F] : VecSpace F F where
  vZero := fZero
  vAdd := fAdd
  vNeg := fNeg
  vSmul := fMul
  vAdd_assoc := fAdd_assoc
  vAdd_comm := fAdd_comm
  vZero_add := fZero_add
  vAdd_left_neg := fAdd_left_neg
  vOne_smul := fOne_mul
  vMul_smul := fMul_assoc
  vSmul_add := fLeft_distrib
  vAdd_smul := fRight_distrib

/-! ### Finite Sums over `Fin n` in Any `VecSpace` -/

def natSum {F : Type u} [OrderedField F] {V : Type v} [VecSpace F V] :
    Nat → (Nat → V) → V
  | 0, _ => vZero (F := F)
  | k + 1, f => vAdd (F := F) (natSum (F := F) k f) (f k)

def finSum {F : Type u} [OrderedField F] {V : Type v} [VecSpace F V]
    (n : Nat) (f : Fin n → V) : V :=
  natSum (F := F) n (fun k => if h : k < n then f ⟨k, h⟩ else vZero (F := F))

section SumLemmas

variable {F : Type u} [OrderedField F] {V : Type v} [VecSpace F V]

theorem natSum_congr {k : Nat} {f g : Nat → V} (h : ∀ i, i < k → f i = g i) :
    natSum (F := F) k f = natSum (F := F) k g := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [natSum]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

theorem natSum_zero (k : Nat) :
    natSum (F := F) k (fun _ => (vZero (F := F) : V)) = vZero (F := F) := by
  induction k with
  | zero => rfl
  | succ m ih => simp only [natSum, ih, vZero_add]

theorem natSum_add (k : Nat) (f g : Nat → V) :
    natSum (F := F) k (fun i => vAdd (F := F) (f i) (g i)) =
      vAdd (F := F) (natSum (F := F) k f) (natSum (F := F) k g) := by
  induction k with
  | zero => simp [natSum, vZero_add]
  | succ m ih =>
    simp only [natSum, ih]
    rw [vAdd_assoc, ← vAdd_assoc (natSum (F := F) m g),
        vAdd_comm (natSum (F := F) m g) (f m),
        vAdd_assoc (f m), ← vAdd_assoc (natSum (F := F) m f)]

theorem natSum_neg (k : Nat) (f : Nat → V) :
    natSum (F := F) k (fun i => vNeg (F := F) (f i)) =
      vNeg (F := F) (natSum (F := F) k f) := by
  induction k with
  | zero => simp [natSum, vNeg_zero]
  | succ m ih => simp only [natSum, ih, vNeg_vAdd]

theorem natSum_smul (k : Nat) (a : F) (f : Nat → V) :
    natSum (F := F) k (fun i => vSmul a (f i)) =
      vSmul a (natSum (F := F) k f) := by
  induction k with
  | zero => simp [natSum, vSmul_zero]
  | succ m ih => simp only [natSum, ih, vSmul_add]

theorem natSum_smul_left (k : Nat) (f : Nat → F) (v : V) :
    natSum (F := F) k (fun i => vSmul (f i) v) =
      vSmul (natSum (F := F) k f) v := by
  induction k with
  | zero =>
    change vZero (F := F) = vSmul (fZero : F) v
    exact (vZero_smul v).symm
  | succ m ih =>
    simp only [natSum, ih]
    change vAdd (F := F) (vSmul (natSum (F := F) m f) v) (vSmul (f m) v) =
      vSmul (fAdd (natSum (F := F) m f) (f m)) v
    rw [vAdd_smul]

theorem natSum_comm (m n : Nat) (f : Nat → Nat → V) :
    natSum (F := F) m (fun i => natSum (F := F) n (fun j => f i j)) =
      natSum (F := F) n (fun j => natSum (F := F) m (fun i => f i j)) := by
  induction m with
  | zero => simp [natSum, natSum_zero]
  | succ k ih =>
    simp only [natSum, ih, natSum_add]

theorem natSum_single {k : Nat} (i0 : Nat) (hi0 : i0 < k) (v : V) :
    natSum (F := F) k (fun i => if i = i0 then v else vZero (F := F)) = v := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [natSum]
    by_cases h : i0 = m
    · subst h
      have hz : natSum (F := F) i0 (fun i => if i = i0 then v else vZero (F := F)) =
          vZero (F := F) := by
        rw [natSum_congr (g := fun _ => vZero (F := F))]
        · exact natSum_zero i0
        · intro i hi
          have hne : i ≠ i0 := Nat.ne_of_lt hi
          simp [hne]
      rw [hz, vZero_add]
      simp
    · have hlt : i0 < m := by omega
      have hne : m ≠ i0 := Ne.symm h
      rw [ih hlt]
      simp [hne, vAdd_zero]

theorem finSum_congr {n : Nat} {f g : Fin n → V} (h : ∀ i : Fin n, f i = g i) :
    finSum (F := F) n f = finSum (F := F) n g := by
  apply natSum_congr
  intro i hi
  simp [hi, h ⟨i, hi⟩]

theorem finSum_zero (n : Nat) :
    finSum (F := F) n (fun _ => (vZero (F := F) : V)) = vZero (F := F) := by
  unfold finSum
  rw [natSum_congr (g := fun _ => vZero (F := F))]
  · exact natSum_zero n
  · intro i hi; simp [hi]

theorem finSum_add {n : Nat} (f g : Fin n → V) :
    finSum (F := F) n (fun i => vAdd (F := F) (f i) (g i)) =
      vAdd (F := F) (finSum (F := F) n f) (finSum (F := F) n g) := by
  unfold finSum
  rw [← natSum_add]
  apply natSum_congr
  intro i hi; simp [hi]

theorem finSum_neg {n : Nat} (f : Fin n → V) :
    finSum (F := F) n (fun i => vNeg (F := F) (f i)) =
      vNeg (F := F) (finSum (F := F) n f) := by
  unfold finSum
  rw [← natSum_neg]
  apply natSum_congr
  intro i hi; simp [hi]

theorem finSum_smul {n : Nat} (a : F) (f : Fin n → V) :
    finSum (F := F) n (fun i => vSmul a (f i)) =
      vSmul a (finSum (F := F) n f) := by
  unfold finSum
  rw [← natSum_smul]
  apply natSum_congr
  intro i hi; simp [hi]

theorem finSum_smul_left {n : Nat} (f : Fin n → F) (v : V) :
    finSum (F := F) n (fun i => vSmul (f i) v) =
      vSmul (finSum (F := F) n f) v := by
  unfold finSum
  rw [← natSum_smul_left]
  apply natSum_congr
  intro i hi; simp [hi]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → V) :
    finSum (F := F) m (fun i => finSum (F := F) n (fun j => f i j)) =
      finSum (F := F) n (fun j => finSum (F := F) m (fun i => f i j)) := by
  unfold finSum
  have h1 : ∀ i, i < m →
      (if h : i < m then natSum (F := F) n (fun j => if hj : j < n then f ⟨i, h⟩ ⟨j, hj⟩ else vZero (F := F)) else vZero (F := F)) =
      natSum (F := F) n (fun j => if hi : i < m then if hj : j < n then f ⟨i, hi⟩ ⟨j, hj⟩ else vZero (F := F) else vZero (F := F)) := by
    intro i hi; simp [hi]
  rw [natSum_congr h1, natSum_comm]
  apply natSum_congr
  intro j hj
  simp only [hj, dite_true]

theorem finSum_single {n : Nat} (i0 : Fin n) (v : V) :
    finSum (F := F) n (fun i => if i = i0 then v else vZero (F := F)) = v := by
  unfold finSum
  rw [natSum_congr (g := fun i => if i = i0.val then v else vZero (F := F))]
  · exact natSum_single i0.val i0.isLt v
  · intro i hi
    simp only [hi, dite_true]
    by_cases heq : i = i0.val
    · simp only [heq, ite_true]
    · have hfin : (⟨i, hi⟩ : Fin n) ≠ i0 := fun h => heq (congrArg Fin.val h)
      simp only [heq, ite_false, hfin]

theorem finSum_bijective {n : Nat} (e : Fin n → Fin n) (eInv : Fin n → Fin n)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ j, e (eInv j) = j) (f : Fin n → V) :
    finSum (F := F) n (fun i => f (e i)) = finSum (F := F) n f := by
  have h1 : ∀ i : Fin n, f (e i) =
      finSum (F := F) n (fun j => if j = e i then f j else vZero (F := F)) := by
    intro i
    rw [finSum_congr (g := fun j => if j = e i then f (e i) else vZero (F := F))]
    · exact (finSum_single (e i) (f (e i))).symm
    · intro j; by_cases h : j = e i <;> simp [h]
  rw [finSum_congr h1, finSum_comm]
  apply finSum_congr
  intro j
  rw [finSum_congr (g := fun i => if i = eInv j then f j else vZero (F := F))]
  · exact finSum_single (eInv j) (f j)
  · intro i
    by_cases h : i = eInv j
    · subst h; simp [hr j]
    · have hne : j ≠ e i := fun heq => h (by rw [heq, hl])
      simp [h, hne]

theorem finSum_nonneg {n : Nat} (f : Fin n → F) (hf : ∀ i : Fin n, fLe fZero (f i)) :
    fLe fZero (finSum (F := F) n f) := by
  unfold finSum
  suffices ∀ k (g : Nat → F), (∀ i, i < k → fLe fZero (g i)) → fLe fZero (natSum (F := F) k g) by
    apply this
    intro i hi
    simp only [hi, dite_true]
    exact hf ⟨i, hi⟩
  intro k g hg
  induction k with
  | zero => exact fLe_refl fZero
  | succ m ih =>
    simp only [natSum]
    exact fAdd_nonneg (ih (fun i hi => hg i (Nat.lt_succ_of_lt hi))) (hg m (Nat.lt_succ_self m))

theorem finSum_const_one (n : Nat) :
    finSum (F := F) n (fun _ => (fOne : F)) = fOfNat n := by
  unfold finSum
  suffices ∀ k, natSum (F := F) k (fun _ => (fOne : F)) = fOfNat k by
    rw [natSum_congr (g := fun _ => (fOne : F))]
    · exact this n
    · intro i hi; simp [hi]
  intro k
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [natSum, ih]
    rfl

theorem fFinSum_add {n : Nat} (f g : Fin n → F) :
    finSum (F := F) n (fun i => fAdd (f i) (g i)) =
      fAdd (finSum (F := F) n f) (finSum (F := F) n g) :=
  finSum_add (F := F) (V := F) f g

theorem fFinSum_neg {n : Nat} (f : Fin n → F) :
    finSum (F := F) n (fun i => fNeg (f i)) = fNeg (finSum (F := F) n f) :=
  finSum_neg (F := F) (V := F) f

theorem fFinSum_smul {n : Nat} (a : F) (f : Fin n → F) :
    finSum (F := F) n (fun i => fMul a (f i)) = fMul a (finSum (F := F) n f) :=
  finSum_smul (F := F) (V := F) a f

theorem fFinSum_smul_left {n : Nat} (f : Fin n → F) (v : F) :
    finSum (F := F) n (fun i => fMul (f i) v) = fMul (finSum (F := F) n f) v :=
  finSum_smul_left (F := F) (V := F) f v

theorem fFinSum_single {n : Nat} (i0 : Fin n) (v : F) :
    finSum (F := F) n (fun i => if i = i0 then v else fZero) = v :=
  finSum_single (F := F) (V := F) i0 v

end SumLemmas

/-! ## Section 2: Cyclic Group Ring F[C_n], Module V[C_n], and n-Cyclic Refined Neutrosophic Spaces -/

def finAdd {n : Nat} (i j : Fin n) : Fin n :=
  ⟨(i.val + j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def finSub {n : Nat} (i j : Fin n) : Fin n :=
  ⟨(i.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

def finNeg {n : Nat} (i : Fin n) : Fin n :=
  ⟨(n - i.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem finAdd_comm {n : Nat} (i j : Fin n) : finAdd i j = finAdd j i := by
  apply Fin.ext; simp [finAdd, Nat.add_comm]

theorem finAdd_assoc {n : Nat} (i j k : Fin n) :
    finAdd (finAdd i j) k = finAdd i (finAdd j k) := by
  apply Fin.ext
  simp only [finAdd]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem finSub_add_cancel {n : Nat} (i j : Fin n) : finAdd (finSub i j) j = i := by
  apply Fin.ext
  simp only [finAdd, finSub]
  have hj : j.val < n := j.isLt
  have hi : i.val < n := i.isLt
  rw [Nat.mod_add_mod]
  have h1 : i.val + n - j.val + j.val = i.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem finAdd_sub_cancel {n : Nat} (i j : Fin n) : finSub (finAdd i j) j = i := by
  apply Fin.ext
  simp only [finAdd, finSub]
  have hj : j.val < n := j.isLt
  have hi : i.val < n := i.isLt
  have hmod : (i.val + j.val) % n + n - j.val =
      ((i.val + j.val) % n) + (n - j.val) := by omega
  rw [hmod, Nat.mod_add_mod]
  have h1 : i.val + j.val + (n - j.val) = i.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem finSub_sub_eq {n : Nat} (m i j : Fin n) :
    finSub (finSub m i) j = finSub m (finAdd i j) := by
  have h : finAdd (finSub (finSub m i) j) (finAdd i j) = m := by
    rw [finAdd_comm i j, ← finAdd_assoc, finSub_add_cancel, finSub_add_cancel]
  have h2 := congrArg (fun x => finSub x (finAdd i j)) h
  rw [finAdd_sub_cancel] at h2
  exact h2

theorem finSub_self {n : Nat} (hn : n ≥ 1) (i : Fin n) : finSub i i = ⟨0, hn⟩ := by
  apply Fin.ext
  simp only [finSub]
  have h1 : i.val + n - i.val = n := by omega
  rw [h1, Nat.mod_self]

theorem finSub_zero {n : Nat} (hn : n ≥ 1) (i : Fin n) : finSub i ⟨0, hn⟩ = i := by
  apply Fin.ext
  simp only [finSub, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

theorem finNeg_neg {n : Nat} (i : Fin n) : finNeg (finNeg i) = i := by
  apply Fin.ext
  simp only [finNeg]
  have hi : i.val < n := i.isLt
  by_cases h0 : i.val = 0
  · simp [h0, Nat.mod_self]
  · have hlt : n - i.val < n := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have h2 : n - (n - i.val) = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

theorem finAdd_neg_eq_sub {n : Nat} (i j : Fin n) : finAdd i (finNeg j) = finSub i j := by
  apply Fin.ext
  simp only [finAdd, finNeg, finSub]
  rw [Nat.add_mod_mod]
  have hj : j.val < n := j.isLt
  have h : i.val + (n - j.val) = i.val + n - j.val := by omega
  rw [h]

theorem finSub_zero_left {n : Nat} (hn : n ≥ 1) (i : Fin n) : finSub ⟨0, hn⟩ i = finNeg i := by
  apply Fin.ext
  simp [finSub, finNeg]

abbrev GroupRing (F : Type u) (n : Nat) := Fin n → F
abbrev GroupVec (V : Type v) (n : Nat) := Fin n → V

section GroupRingOps

variable {F : Type u} [OrderedField F] {V : Type v} [VecSpace F V]

def grZero (n : Nat) : GroupRing F n := fun _ => fZero

def grOne {n : Nat} (_hn : n ≥ 1) : GroupRing F n :=
  fun m => if m.val = 0 then fOne else fZero

def grAdd {n : Nat} (a b : GroupRing F n) : GroupRing F n :=
  fun m => fAdd (a m) (b m)

def grNeg {n : Nat} (a : GroupRing F n) : GroupRing F n :=
  fun m => fNeg (a m)

def grSub {n : Nat} (a b : GroupRing F n) : GroupRing F n :=
  grAdd a (grNeg b)

def grMul {n : Nat} (a b : GroupRing F n) : GroupRing F n :=
  fun m => finSum (F := F) n (fun j => fMul (a j) (b (finSub m j)))

def grBasis {n : Nat} (k : Fin n) : GroupRing F n :=
  fun m => if m = k then fOne else fZero

def grEmbedF {n : Nat} (_hn : n ≥ 1) (c : F) : GroupRing F n :=
  fun m => if m.val = 0 then c else fZero

def gvZero (n : Nat) : GroupVec V n := fun _ => vZero (F := F)

def gvAdd {n : Nat} (u v : GroupVec V n) : GroupVec V n :=
  fun m => vAdd (F := F) (u m) (v m)

def gvNeg {n : Nat} (u : GroupVec V n) : GroupVec V n :=
  fun m => vNeg (F := F) (u m)

def gvSmul {n : Nat} (a : GroupRing F n) (u : GroupVec V n) : GroupVec V n :=
  fun m => finSum (F := F) n (fun j => vSmul (a j) (u (finSub m j)))

def gvFSmul {n : Nat} (c : F) (u : GroupVec V n) : GroupVec V n :=
  fun m => vSmul c (u m)

instance groupVecSpace (F : Type u) [OrderedField F] (V : Type v) [VecSpace F V] (n : Nat) :
    VecSpace F (GroupVec V n) where
  vZero := gvZero (F := F) n
  vAdd := gvAdd (F := F)
  vNeg := gvNeg (F := F)
  vSmul := gvFSmul
  vAdd_assoc _ _ _ := funext fun _ => vAdd_assoc _ _ _
  vAdd_comm _ _ := funext fun _ => vAdd_comm _ _
  vZero_add _ := funext fun _ => vZero_add _
  vAdd_left_neg _ := funext fun _ => vAdd_left_neg _
  vOne_smul _ := funext fun _ => vOne_smul _
  vMul_smul _ _ _ := funext fun _ => vMul_smul _ _ _
  vSmul_add _ _ _ := funext fun _ => vSmul_add _ _ _
  vAdd_smul _ _ _ := funext fun _ => vAdd_smul _ _ _

theorem grMul_comm {n : Nat} (a b : GroupRing F n) : grMul a b = grMul b a := by
  funext m
  unfold grMul
  have hinv : ∀ j : Fin n, finSub m (finSub m j) = j := fun j => by
    have h1 : finAdd (finSub m (finSub m j)) (finSub m j) = finAdd j (finSub m j) := by
      rw [finSub_add_cancel, finAdd_comm, finSub_add_cancel]
    have h3 := congrArg (fun x => finSub x (finSub m j)) h1
    rw [finAdd_sub_cancel, finAdd_sub_cancel] at h3
    exact h3
  have hbij := finSum_bijective (F := F) (n := n)
    (e := fun j => finSub m j) (eInv := fun j => finSub m j)
    (hl := hinv) (hr := hinv)
    (f := fun j => fMul (b j) (a (finSub m j)))
  rw [← hbij]
  apply finSum_congr
  intro j
  rw [hinv j, fMul_comm]

theorem gvSmul_assoc {n : Nat} (a b : GroupRing F n) (u : GroupVec V n) :
    gvSmul (grMul a b) u = gvSmul a (gvSmul b u) := by
  funext m
  unfold gvSmul grMul
  have h1 : ∀ k : Fin n,
      vSmul (finSum (F := F) n (fun j => fMul (a j) (b (finSub k j)))) (u (finSub m k)) =
      finSum (F := F) n (fun j => vSmul (a j) (vSmul (b (finSub k j)) (u (finSub m k)))) := by
    intro k
    rw [← finSum_smul_left]
    apply finSum_congr
    intro j
    rw [vMul_smul]
  rw [finSum_congr h1, finSum_comm]
  apply finSum_congr
  intro j
  rw [← finSum_smul]
  have hbij := finSum_bijective (F := F) (n := n)
    (e := fun r => finAdd j r) (eInv := fun k => finSub k j)
    (hl := fun r => by rw [finAdd_comm, finAdd_sub_cancel])
    (hr := fun k => by rw [finAdd_comm, finSub_add_cancel])
    (f := fun k => vSmul (a j) (vSmul (b (finSub k j)) (u (finSub m k))))
  rw [← hbij]
  apply finSum_congr
  intro r
  have hsub1 : finSub (finAdd j r) j = r := by rw [finAdd_comm, finAdd_sub_cancel]
  have hsub2 : finSub m (finAdd j r) = finSub (finSub m j) r := (finSub_sub_eq m j r).symm
  rw [hsub1, hsub2]

theorem grMul_assoc {n : Nat} (a b c : GroupRing F n) :
    grMul (grMul a b) c = grMul a (grMul b c) :=
  gvSmul_assoc (F := F) (V := F) a b c

theorem grOne_smul {n : Nat} (hn : n ≥ 1) (u : GroupVec V n) :
    gvSmul (grOne (F := F) hn) u = u := by
  funext m
  unfold gvSmul grOne
  rw [finSum_congr (g := fun j => if j = ⟨0, hn⟩ then u m else vZero (F := F))]
  · exact finSum_single ⟨0, hn⟩ (u m)
  · intro j
    by_cases h0 : j.val = 0
    · have hfin : j = ⟨0, hn⟩ := Fin.ext h0
      subst hfin
      simp [vOne_smul, finSub_zero]
    · have hne : j ≠ ⟨0, hn⟩ := fun h => h0 (congrArg Fin.val h)
      simp [h0, hne, vZero_smul]

theorem grOne_mul {n : Nat} (hn : n ≥ 1) (a : GroupRing F n) :
    grMul (grOne (F := F) hn) a = a :=
  grOne_smul (F := F) (V := F) hn a

theorem gvSmul_add {n : Nat} (a : GroupRing F n) (u v : GroupVec V n) :
    gvSmul a (gvAdd (F := F) u v) = gvAdd (F := F) (gvSmul a u) (gvSmul a v) := by
  funext m
  unfold gvSmul gvAdd
  rw [← finSum_add]
  apply finSum_congr
  intro j
  rw [vSmul_add]

theorem gvAdd_smul {n : Nat} (a b : GroupRing F n) (u : GroupVec V n) :
    gvSmul (grAdd a b) u = gvAdd (F := F) (gvSmul a u) (gvSmul b u) := by
  funext m
  unfold gvSmul grAdd gvAdd
  rw [← finSum_add]
  apply finSum_congr
  intro j
  rw [vAdd_smul]

theorem grLeft_distrib {n : Nat} (a b c : GroupRing F n) :
    grMul a (grAdd b c) = grAdd (grMul a b) (grMul a c) :=
  gvSmul_add (F := F) (V := F) a b c

theorem grBasis_mul {n : Nat} (i j : Fin n) :
    grMul (grBasis (F := F) i) (grBasis (F := F) j) = grBasis (F := F) (finAdd i j) := by
  funext m
  unfold grMul grBasis
  rw [finSum_congr (g := fun k => if k = i then (if finSub m i = j then fOne else fZero) else vZero (F := F))]
  · rw [finSum_single (F := F) (V := F) i]
    by_cases h : finSub m i = j
    · have hm : m = finAdd i j := by rw [← h, finAdd_comm, finSub_add_cancel]
      simp only [h, ite_true]
      simp only [hm, ite_true]
    · have hm : m ≠ finAdd i j := fun heq => h (by rw [heq, finAdd_comm, finAdd_sub_cancel])
      simp only [h, ite_false]
      simp only [hm, ite_false]
  · intro k
    by_cases hk : k = i
    · subst hk; by_cases h2 : finSub m k = j <;> simp [h2, fOne_mul, fMul_zero]
    · simp [hk, fZero_mul]; rfl

theorem grEmbedF_smul {n : Nat} (hn : n ≥ 1) (c : F) (u : GroupVec V n) :
    gvSmul (grEmbedF hn c) u = gvFSmul c u := by
  funext m
  unfold gvSmul grEmbedF gvFSmul
  rw [finSum_congr (g := fun j => if j = ⟨0, hn⟩ then vSmul c (u m) else vZero (F := F))]
  · exact finSum_single ⟨0, hn⟩ (vSmul c (u m))
  · intro j
    by_cases h0 : j.val = 0
    · have hfin : j = ⟨0, hn⟩ := Fin.ext h0
      subst hfin; simp [finSub_zero]
    · have hne : j ≠ ⟨0, hn⟩ := fun h => h0 (congrArg Fin.val h)
      simp [h0, hne, vZero_smul]

end GroupRingOps

/-! ### The n-Cyclic Refined Neutrosophic Ring `F_n(I)` and Vector Space `V_n(I)` -/

structure CyclicRing (F : Type u) (n : Nat) where
  a0 : F
  aI : Fin n → F

structure CyclicVec (V : Type v) (n : Nat) where
  v0 : V
  vI : Fin n → V

section CyclicRingAndVec

variable {F : Type u} [OrderedField F] {V : Type v} [VecSpace F V]

def crZero (n : Nat) : CyclicRing F n := ⟨fZero, fun _ => fZero⟩
def crOne (n : Nat) : CyclicRing F n := ⟨fOne, fun _ => fZero⟩
def crEmbedF (n : Nat) (c : F) : CyclicRing F n := ⟨c, fun _ => fZero⟩
def crI {n : Nat} (k : Fin n) : CyclicRing F n := ⟨fZero, fun m => if m = k then fOne else fZero⟩

def crAdd {n : Nat} (x y : CyclicRing F n) : CyclicRing F n :=
  ⟨fAdd x.a0 y.a0, fun m => fAdd (x.aI m) (y.aI m)⟩

def crNeg {n : Nat} (x : CyclicRing F n) : CyclicRing F n :=
  ⟨fNeg x.a0, fun m => fNeg (x.aI m)⟩

def crSub {n : Nat} (x y : CyclicRing F n) : CyclicRing F n :=
  crAdd x (crNeg y)

def crMul {n : Nat} (x y : CyclicRing F n) : CyclicRing F n :=
  ⟨fMul x.a0 y.a0,
   fun m => fAdd (fAdd (fMul x.a0 (y.aI m)) (fMul (x.aI m) y.a0))
     (finSum (F := F) n (fun j => fMul (x.aI j) (y.aI (finSub m j))))⟩

def cvZero (n : Nat) : CyclicVec V n := ⟨vZero (F := F), fun _ => vZero (F := F)⟩

def cvAdd {n : Nat} (u v : CyclicVec V n) : CyclicVec V n :=
  ⟨vAdd (F := F) u.v0 v.v0, fun m => vAdd (F := F) (u.vI m) (v.vI m)⟩

def cvNeg {n : Nat} (u : CyclicVec V n) : CyclicVec V n :=
  ⟨vNeg (F := F) u.v0, fun m => vNeg (F := F) (u.vI m)⟩

def cvSub {n : Nat} (u v : CyclicVec V n) : CyclicVec V n :=
  cvAdd (F := F) u (cvNeg (F := F) v)

def cvSmul {n : Nat} (c : CyclicRing F n) (u : CyclicVec V n) : CyclicVec V n :=
  ⟨vSmul c.a0 u.v0,
   fun m => vAdd (F := F) (vAdd (F := F) (vSmul c.a0 (u.vI m)) (vSmul (c.aI m) u.v0))
     (finSum (F := F) n (fun j => vSmul (c.aI j) (u.vI (finSub m j))))⟩

def phiF {n : Nat} (x : CyclicRing F n) : F × GroupRing F n :=
  (x.a0, fun m => if m.val = 0 then fAdd x.a0 (x.aI m) else x.aI m)

def phiFInv {n : Nat} (p : F × GroupRing F n) : CyclicRing F n :=
  ⟨p.1, fun m => if m.val = 0 then fSub (p.2 m) p.1 else p.2 m⟩

def phiV {n : Nat} (u : CyclicVec V n) : V × GroupVec V n :=
  (u.v0, fun m => if m.val = 0 then vAdd (F := F) u.v0 (u.vI m) else u.vI m)

def phiVInv {n : Nat} (p : V × GroupVec V n) : CyclicVec V n :=
  ⟨p.1, fun m => if m.val = 0 then vSub (F := F) (p.2 m) p.1 else p.2 m⟩

theorem phiF_phiFInv {n : Nat} (p : F × GroupRing F n) : phiF (phiFInv p) = p := by
  rcases p with ⟨c0, f⟩
  apply Prod.ext
  · rfl
  · funext m
    simp only [phiF, phiFInv]
    by_cases h0 : m.val = 0
    · simp only [h0, ite_true]
      rw [fAdd_comm, fSub_add_cancel]
    · simp [h0]

theorem phiFInv_phiF {n : Nat} (x : CyclicRing F n) : phiFInv (phiF x) = x := by
  cases x with | mk a0 aI =>
  simp only [phiF, phiFInv, CyclicRing.mk.injEq, true_and]
  funext m
  by_cases h0 : m.val = 0
  · simp only [h0, ite_true]
    rw [fAdd_comm a0 (aI m), fAdd_sub_cancel]
  · simp [h0]

theorem phiF_injective {n : Nat} {x y : CyclicRing F n} (h : phiF x = phiF y) : x = y := by
  rw [← phiFInv_phiF x, ← phiFInv_phiF y, h]

theorem phiV_phiVInv {n : Nat} (p : V × GroupVec V n) :
    phiV (F := F) (phiVInv (F := F) p) = p := by
  rcases p with ⟨v0, w⟩
  apply Prod.ext
  · rfl
  · funext m
    simp only [phiV, phiVInv, vSub]
    by_cases h0 : m.val = 0
    · simp only [h0, ite_true]
      rw [vAdd_comm v0, vAdd_assoc, vAdd_left_neg, vAdd_zero]
    · simp [h0]

theorem phiVInv_phiV {n : Nat} (u : CyclicVec V n) :
    phiVInv (F := F) (phiV (F := F) u) = u := by
  cases u with | mk v0 vI =>
  simp only [phiV, phiVInv, vSub, CyclicVec.mk.injEq, true_and]
  funext m
  by_cases h0 : m.val = 0
  · simp only [h0, ite_true]
    rw [vAdd_comm v0 (vI m), vAdd_assoc, vAdd_right_neg, vAdd_zero]
  · simp [h0]

theorem phiV_injective {n : Nat} {u v : CyclicVec V n}
    (h : phiV (F := F) u = phiV (F := F) v) : u = v := by
  rw [← phiVInv_phiV (F := F) u, ← phiVInv_phiV (F := F) v, h]

theorem phiF_zero (n : Nat) : phiF (crZero (F := F) n) = (fZero, grZero n) := by
  apply Prod.ext
  · rfl
  · funext m; simp [phiF, crZero, grZero, fZero_add]

theorem phiF_one {n : Nat} (hn : n ≥ 1) : phiF (crOne (F := F) n) = (fOne, grOne hn) := by
  apply Prod.ext
  · rfl
  · funext m; simp [phiF, crOne, grOne, fAdd_zero]

theorem phiF_embedF {n : Nat} (hn : n ≥ 1) (c : F) :
    phiF (crEmbedF n c) = (c, grEmbedF hn c) := by
  apply Prod.ext
  · rfl
  · funext m; simp [phiF, crEmbedF, grEmbedF, fAdd_zero]

theorem phiF_I {n : Nat} (k : Fin n) :
    phiF (crI (F := F) k) = (fZero, grBasis k) := by
  apply Prod.ext
  · rfl
  · funext m; simp [phiF, crI, grBasis, fZero_add]

theorem phiF_add {n : Nat} (x y : CyclicRing F n) :
    phiF (crAdd x y) = (fAdd (phiF x).1 (phiF y).1, grAdd (phiF x).2 (phiF y).2) := by
  apply Prod.ext
  · rfl
  · funext m
    simp only [phiF, crAdd, grAdd]
    by_cases h0 : m.val = 0
    · simp only [h0, ite_true]
      rw [fAdd_assoc, ← fAdd_assoc y.a0, fAdd_comm y.a0 (x.aI m),
          fAdd_assoc (x.aI m), ← fAdd_assoc x.a0]
    · simp [h0]

theorem phiF_neg {n : Nat} (x : CyclicRing F n) :
    phiF (crNeg x) = (fNeg (phiF x).1, grNeg (phiF x).2) := by
  apply Prod.ext
  · rfl
  · funext m
    simp only [phiF, crNeg, grNeg]
    by_cases h0 : m.val = 0
    · simp only [h0, ite_true, fNeg_add]
    · simp [h0]

theorem phiF_sub {n : Nat} (x y : CyclicRing F n) :
    phiF (crSub x y) = (fSub (phiF x).1 (phiF y).1, grSub (phiF x).2 (phiF y).2) := by
  unfold crSub fSub grSub
  rw [phiF_add, phiF_neg]

theorem phiV_zero (n : Nat) :
    phiV (F := F) (cvZero (F := F) (V := V) n) = (vZero (F := F), gvZero (F := F) n) := by
  apply Prod.ext
  · rfl
  · funext m; simp [phiV, cvZero, gvZero, vZero_add]

theorem phiV_add {n : Nat} (u v : CyclicVec V n) :
    phiV (F := F) (cvAdd (F := F) u v) =
      (vAdd (F := F) (phiV (F := F) u).1 (phiV (F := F) v).1,
       gvAdd (F := F) (phiV (F := F) u).2 (phiV (F := F) v).2) := by
  apply Prod.ext
  · rfl
  · funext m
    simp only [phiV, cvAdd, gvAdd]
    by_cases h0 : m.val = 0
    · simp only [h0, ite_true]
      rw [vAdd_assoc, ← vAdd_assoc v.v0, vAdd_comm v.v0 (u.vI m),
          vAdd_assoc (u.vI m), ← vAdd_assoc u.v0]
    · simp [h0]

theorem phiV_neg {n : Nat} (u : CyclicVec V n) :
    phiV (F := F) (cvNeg (F := F) u) =
      (vNeg (F := F) (phiV (F := F) u).1, gvNeg (F := F) (phiV (F := F) u).2) := by
  apply Prod.ext
  · rfl
  · funext m
    simp only [phiV, cvNeg, gvNeg]
    by_cases h0 : m.val = 0
    · simp only [h0, ite_true, vNeg_vAdd]
    · simp [h0]

theorem phiV_smul {n : Nat} (hn : n ≥ 1) (c : CyclicRing F n) (u : CyclicVec V n) :
    phiV (F := F) (cvSmul c u) =
      (vSmul (phiF c).1 (phiV (F := F) u).1,
       gvSmul (phiF c).2 (phiV (F := F) u).2) := by
  apply Prod.ext
  · rfl
  · funext m
    have hc : (phiF c).2 = grAdd (grEmbedF hn c.a0) c.aI := by
      funext k
      simp only [phiF, grAdd, grEmbedF]
      by_cases h0 : k.val = 0
      · simp [h0]
      · simp [h0, fZero_add]
    have hu : (phiV (F := F) u).2 = gvAdd (F := F) (fun k => if k.val = 0 then u.v0 else vZero (F := F)) u.vI := by
      funext k
      simp only [phiV, gvAdd]
      by_cases h0 : k.val = 0
      · simp [h0]
      · simp [h0, vZero_add]
    rw [hc, hu, gvAdd_smul, gvSmul_add, gvSmul_add]
    simp only [gvAdd]
    have t1 : gvSmul (grEmbedF hn c.a0) (fun k => if k.val = 0 then u.v0 else vZero (F := F)) m =
        if m.val = 0 then vSmul c.a0 u.v0 else vZero (F := F) := by
      rw [grEmbedF_smul]
      simp only [gvFSmul]
      by_cases h0 : m.val = 0
      · simp [h0]
      · simp [h0, vSmul_zero]
    have t2 : gvSmul (grEmbedF hn c.a0) u.vI m = vSmul c.a0 (u.vI m) := by
      rw [grEmbedF_smul]; rfl
    have t3 : gvSmul c.aI (fun k => if k.val = 0 then u.v0 else vZero (F := F)) m =
        vSmul (c.aI m) u.v0 := by
      unfold gvSmul
      rw [finSum_congr (g := fun j => if j = m then vSmul (c.aI m) u.v0 else vZero (F := F))]
      · exact finSum_single m _
      · intro j
        by_cases hjm : j = m
        · subst hjm
          have hsub : finSub j j = ⟨0, hn⟩ := finSub_self hn j
          rw [hsub]; simp
        · have hne : (finSub m j).val ≠ 0 := by
            intro h0
            have hfin : finSub m j = ⟨0, hn⟩ := Fin.ext h0
            have h1 := finSub_add_cancel m j
            rw [hfin] at h1
            have hj : finAdd ⟨0, hn⟩ j = j := by
              apply Fin.ext; simp [finAdd, Nat.mod_eq_of_lt j.isLt]
            rw [hj] at h1
            exact hjm h1
          simp [hjm, hne, vSmul_zero]
    rw [t1, t2, t3]
    simp only [phiV, cvSmul]
    by_cases h0 : m.val = 0
    · simp only [h0, ite_true]
      rw [vAdd_assoc, vAdd_assoc]
      rfl
    · simp only [h0, ite_false, vZero_add]
      rw [vAdd_assoc]
      rfl

theorem phiF_mul {n : Nat} (hn : n ≥ 1) (x y : CyclicRing F n) :
    phiF (crMul x y) = (fMul (phiF x).1 (phiF y).1, grMul (phiF x).2 (phiF y).2) :=
  phiV_smul (F := F) (V := F) hn x ⟨y.a0, y.aI⟩

theorem crAdd_assoc {n : Nat} (x y z : CyclicRing F n) :
    crAdd (crAdd x y) z = crAdd x (crAdd y z) := by
  apply phiF_injective
  simp only [phiF_add]
  apply Prod.ext
  · exact fAdd_assoc _ _ _
  · funext m; exact fAdd_assoc _ _ _

theorem crAdd_comm {n : Nat} (x y : CyclicRing F n) : crAdd x y = crAdd y x := by
  apply phiF_injective
  simp only [phiF_add]
  apply Prod.ext
  · exact fAdd_comm _ _
  · funext m; exact fAdd_comm _ _

theorem crZero_add {n : Nat} (x : CyclicRing F n) : crAdd (crZero n) x = x := by
  apply phiF_injective
  simp only [phiF_add, phiF_zero]
  apply Prod.ext
  · exact fZero_add _
  · funext m; exact fZero_add _

theorem crAdd_zero {n : Nat} (x : CyclicRing F n) : crAdd x (crZero n) = x := by
  rw [crAdd_comm, crZero_add]

theorem crAdd_left_neg {n : Nat} (x : CyclicRing F n) : crAdd (crNeg x) x = crZero n := by
  apply phiF_injective
  simp only [phiF_add, phiF_neg, phiF_zero]
  apply Prod.ext
  · exact fAdd_left_neg _
  · funext m; exact fAdd_left_neg _

theorem crAdd_right_neg {n : Nat} (x : CyclicRing F n) : crAdd x (crNeg x) = crZero n := by
  rw [crAdd_comm, crAdd_left_neg]

theorem crMul_comm {n : Nat} (hn : n ≥ 1) (x y : CyclicRing F n) :
    crMul x y = crMul y x := by
  apply phiF_injective
  rw [phiF_mul hn, phiF_mul hn, fMul_comm, grMul_comm]

theorem crMul_assoc {n : Nat} (hn : n ≥ 1) (x y z : CyclicRing F n) :
    crMul (crMul x y) z = crMul x (crMul y z) := by
  apply phiF_injective
  rw [phiF_mul hn, phiF_mul hn, phiF_mul hn, phiF_mul hn, fMul_assoc, grMul_assoc]

theorem crOne_mul {n : Nat} (hn : n ≥ 1) (x : CyclicRing F n) :
    crMul (crOne n) x = x := by
  apply phiF_injective
  rw [phiF_mul hn, phiF_one hn, fOne_mul, grOne_mul hn]

theorem crMul_one {n : Nat} (hn : n ≥ 1) (x : CyclicRing F n) :
    crMul x (crOne n) = x := by
  rw [crMul_comm hn, crOne_mul hn]

theorem crLeft_distrib {n : Nat} (hn : n ≥ 1) (x y z : CyclicRing F n) :
    crMul x (crAdd y z) = crAdd (crMul x y) (crMul x z) := by
  apply phiF_injective
  rw [phiF_mul hn, phiF_add, phiF_add, phiF_mul hn, phiF_mul hn, fLeft_distrib, grLeft_distrib]

theorem crRight_distrib {n : Nat} (hn : n ≥ 1) (x y z : CyclicRing F n) :
    crMul (crAdd x y) z = crAdd (crMul x z) (crMul y z) := by
  rw [crMul_comm hn, crLeft_distrib hn, crMul_comm hn z x, crMul_comm hn z y]

theorem crMul_zero {n : Nat} (hn : n ≥ 1) (x : CyclicRing F n) :
    crMul x (crZero n) = crZero n := by
  apply phiF_injective
  rw [phiF_mul hn, phiF_zero]
  apply Prod.ext
  · exact fMul_zero _
  · funext m
    simp only [grMul, grZero, fMul_zero]
    exact finSum_zero (F := F) n

theorem crZero_mul {n : Nat} (hn : n ≥ 1) (x : CyclicRing F n) :
    crMul (crZero n) x = crZero n := by
  rw [crMul_comm hn, crMul_zero hn]

theorem crMul_neg {n : Nat} (hn : n ≥ 1) (x y : CyclicRing F n) :
    crMul x (crNeg y) = crNeg (crMul x y) := by
  apply phiF_injective
  rw [phiF_mul hn, phiF_neg, phiF_neg, phiF_mul hn]
  apply Prod.ext
  · exact fMul_neg _ _
  · funext m
    simp only [grMul, grNeg]
    change finSum (F := F) (V := F) n (fun j => fMul ((phiF x).2 j) (fNeg ((phiF y).2 (finSub m j)))) =
      vNeg (F := F) (finSum (F := F) (V := F) n (fun j => fMul ((phiF x).2 j) ((phiF y).2 (finSub m j))))
    rw [← finSum_neg (F := F) (V := F)]
    apply finSum_congr
    intro j; exact fMul_neg _ _

theorem crNeg_mul {n : Nat} (hn : n ≥ 1) (x y : CyclicRing F n) :
    crMul (crNeg x) y = crNeg (crMul x y) := by
  rw [crMul_comm hn, crMul_neg hn, crMul_comm hn]

theorem crNeg_neg {n : Nat} (x : CyclicRing F n) : crNeg (crNeg x) = x := by
  apply phiF_injective
  rw [phiF_neg, phiF_neg]
  apply Prod.ext
  · exact fNeg_neg _
  · funext m; exact fNeg_neg _

theorem crNeg_add {n : Nat} (x y : CyclicRing F n) :
    crNeg (crAdd x y) = crAdd (crNeg x) (crNeg y) := by
  apply phiF_injective
  rw [phiF_neg, phiF_add, phiF_add, phiF_neg, phiF_neg]
  apply Prod.ext
  · exact fNeg_add _ _
  · funext m; exact fNeg_add _ _

theorem cvAdd_assoc {n : Nat} (u v w : CyclicVec V n) :
    cvAdd (F := F) (cvAdd (F := F) u v) w = cvAdd (F := F) u (cvAdd (F := F) v w) := by
  apply phiV_injective (F := F)
  simp only [phiV_add]
  apply Prod.ext
  · exact vAdd_assoc _ _ _
  · funext m; exact vAdd_assoc _ _ _

theorem cvAdd_comm {n : Nat} (u v : CyclicVec V n) :
    cvAdd (F := F) u v = cvAdd (F := F) v u := by
  apply phiV_injective (F := F)
  simp only [phiV_add]
  apply Prod.ext
  · exact vAdd_comm _ _
  · funext m; exact vAdd_comm _ _

theorem cvZero_add {n : Nat} (u : CyclicVec V n) :
    cvAdd (F := F) (cvZero (F := F) n) u = u := by
  apply phiV_injective (F := F)
  simp only [phiV_add, phiV_zero]
  apply Prod.ext
  · exact vZero_add _
  · funext m; exact vZero_add _

theorem cvAdd_zero {n : Nat} (u : CyclicVec V n) :
    cvAdd (F := F) u (cvZero (F := F) n) = u := by
  rw [cvAdd_comm, cvZero_add]

theorem cvOne_smul {n : Nat} (hn : n ≥ 1) (u : CyclicVec V n) :
    cvSmul (crOne (F := F) n) u = u := by
  apply phiV_injective (F := F)
  rw [phiV_smul hn, phiF_one hn]
  apply Prod.ext
  · exact vOne_smul _
  · exact grOne_smul hn _

theorem cvMul_smul {n : Nat} (hn : n ≥ 1) (a b : CyclicRing F n) (u : CyclicVec V n) :
    cvSmul (crMul a b) u = cvSmul a (cvSmul b u) := by
  apply phiV_injective (F := F)
  rw [phiV_smul hn, phiF_mul hn, phiV_smul hn, phiV_smul hn]
  apply Prod.ext
  · exact vMul_smul _ _ _
  · exact gvSmul_assoc _ _ _

theorem cvSmul_add {n : Nat} (hn : n ≥ 1) (a : CyclicRing F n) (u v : CyclicVec V n) :
    cvSmul a (cvAdd (F := F) u v) = cvAdd (F := F) (cvSmul a u) (cvSmul a v) := by
  apply phiV_injective (F := F)
  rw [phiV_smul hn, phiV_add, phiV_add, phiV_smul hn, phiV_smul hn]
  apply Prod.ext
  · exact vSmul_add _ _ _
  · exact gvSmul_add _ _ _

theorem cvAdd_smul {n : Nat} (hn : n ≥ 1) (a b : CyclicRing F n) (u : CyclicVec V n) :
    cvSmul (crAdd a b) u = cvAdd (F := F) (cvSmul a u) (cvSmul b u) := by
  apply phiV_injective (F := F)
  rw [phiV_smul hn, phiF_add, phiV_add, phiV_smul hn, phiV_smul hn]
  apply Prod.ext
  · exact vAdd_smul _ _ _
  · exact gvAdd_smul _ _ _

theorem cvZero_smul {n : Nat} (hn : n ≥ 1) (u : CyclicVec V n) :
    cvSmul (crZero (F := F) n) u = cvZero (F := F) n := by
  apply phiV_injective (F := F)
  rw [phiV_smul hn, phiF_zero, phiV_zero]
  apply Prod.ext
  · exact vZero_smul _
  · funext m
    simp only [gvSmul, grZero, vZero_smul, gvZero]
    exact finSum_zero (F := F) n

end CyclicRingAndVec

/-! ## Section 3: Order-Theoretic Obstructions & Sharp Square-Positive Dichotomy -/

/-- A ring-compatible positive cone on `F_n(I)`, inducing a ring partial order extending `F`. -/
structure RingCone (F : Type u) [OrderedField F] (n : Nat) where
  mem : CyclicRing F n → Prop
  zero_mem : mem (crZero n)
  one_mem : mem (crOne n)
  add_mem : ∀ x y, mem x → mem y → mem (crAdd x y)
  mul_mem : ∀ x y, mem x → mem y → mem (crMul x y)
  antisymm : ∀ x, mem x → mem (crNeg x) → x = crZero n
  embedF_mem : ∀ a : F, fLe fZero a → mem (crEmbedF n a)

section OrderObstructions

variable {F : Type u} [OrderedField F]

def coneLe {n : Nat} (P : RingCone F n) (x y : CyclicRing F n) : Prop :=
  P.mem (crSub y x)

def unitInterval {n : Nat} (P : RingCone F n) (t : CyclicRing F n) : Prop :=
  P.mem t ∧ P.mem (crSub (crOne n) t)

def IsTotalCone {n : Nat} (P : RingCone F n) : Prop :=
  ∀ x : CyclicRing F n, P.mem x ∨ P.mem (crNeg x)

def IsSquarePos {n : Nat} (P : RingCone F n) : Prop :=
  ∀ x : CyclicRing F n, P.mem (crMul x x)

/-- Every total `RingCone` is square-positive. -/
theorem totalCone_isSquarePos {n : Nat} (hn : n ≥ 1) (P : RingCone F n) (hT : IsTotalCone P) :
    IsSquarePos P := by
  intro x
  rcases hT x with hx | hnx
  · exact P.mul_mem x x hx hx
  · have h := P.mul_mem (crNeg x) (crNeg x) hnx hnx
    rw [crNeg_mul hn, crMul_neg hn, crNeg_neg] at h
    exact h

/-- Theorem 1 (No Total Ring Order): For every ordered field `F` and every `n ≥ 1`,
`F_n(I)` has NO total ring-compatible order cone. -/
theorem no_total_ringCone {n : Nat} (hn : n ≥ 1) (P : RingCone F n) : ¬ IsTotalCone P := by
  intro hT
  have hSq := totalCone_isSquarePos hn P hT
  let e2 : CyclicRing F n := crI ⟨0, hn⟩
  let e1 : CyclicRing F n := crSub (crOne n) e2
  have he2_sq : crMul e2 e2 = e2 := by
    apply phiF_injective
    rw [phiF_mul hn, phiF_I, fMul_zero, grBasis_mul]
    have h0 : finAdd (⟨0, hn⟩ : Fin n) ⟨0, hn⟩ = ⟨0, hn⟩ := by
      apply Fin.ext; simp [finAdd, Nat.zero_mod]
    rw [h0]
  have he1_sq : crMul e1 e1 = e1 := by
    apply phiF_injective
    rw [phiF_mul hn, phiF_sub, phiF_one hn, phiF_I]
    apply Prod.ext
    · change fMul (fAdd fOne (fNeg fZero)) (fAdd fOne (fNeg fZero)) = fAdd fOne (fNeg fZero)
      rw [fNeg_zero, fAdd_zero, fOne_mul]
    · funext m
      have hzero : grSub (grOne (F := F) hn) (grBasis ⟨0, hn⟩) = grZero n := by
        funext k
        simp only [grSub, grAdd, grNeg, grOne, grBasis, grZero]
        by_cases h0 : k.val = 0
        · have hfin : k = ⟨0, hn⟩ := Fin.ext h0
          simp [hfin, fAdd_right_neg]
        · have hne : k ≠ ⟨0, hn⟩ := fun h => h0 (congrArg Fin.val h)
          simp [h0, hne, fNeg_zero, fZero_add]
      rw [hzero]
      simp only [grMul, grZero, fZero_mul]
      exact finSum_zero (F := F) n
  have he1e2 : crMul e1 e2 = crZero n := by
    apply phiF_injective
    rw [phiF_mul hn, phiF_sub, phiF_one hn, phiF_I, phiF_zero]
    apply Prod.ext
    · exact fMul_zero _
    · funext m
      have hzero : grSub (grOne (F := F) hn) (grBasis ⟨0, hn⟩) = grZero n := by
        funext k
        simp only [grSub, grAdd, grNeg, grOne, grBasis, grZero]
        by_cases h0 : k.val = 0
        · have hfin : k = ⟨0, hn⟩ := Fin.ext h0
          simp [hfin, fAdd_right_neg]
        · have hne : k ≠ ⟨0, hn⟩ := fun h => h0 (congrArg Fin.val h)
          simp [h0, hne, fNeg_zero, fZero_add]
      rw [hzero]
      simp only [grMul, grZero, fZero_mul]
      exact finSum_zero (F := F) n
  have he1_mem : P.mem e1 := by rw [← he1_sq]; exact hSq e1
  have he2_mem : P.mem e2 := by rw [← he2_sq]; exact hSq e2
  rcases hT (crSub e1 e2) with h12 | h21
  · have hm := P.mul_mem (crSub e1 e2) e2 h12 he2_mem
    have hcalc : crMul (crSub e1 e2) e2 = crNeg e2 := by
      unfold crSub
      rw [crRight_distrib hn, he1e2, crNeg_mul hn, he2_sq, crZero_add]
    rw [hcalc] at hm
    have he2_zero := P.antisymm e2 he2_mem hm
    have hval := congrArg (fun x => x.aI ⟨0, hn⟩) he2_zero
    simp only [e2, crI, crZero, ite_true] at hval
    exact fZero_ne_one hval.symm
  · have hm := P.mul_mem (crNeg (crSub e1 e2)) e1 h21 he1_mem
    have hcalc : crMul (crNeg (crSub e1 e2)) e1 = crNeg e1 := by
      unfold crSub
      rw [crNeg_add, crNeg_neg, crRight_distrib hn, crNeg_mul hn, he1_sq,
          crMul_comm hn e2 e1, he1e2, crAdd_zero]
    rw [hcalc] at hm
    have he1_zero := P.antisymm e1 he1_mem hm
    have hval := congrArg (fun x => x.a0) he1_zero
    simp only [e1, e2, crSub, crAdd, crNeg, crOne, crI, crZero, fNeg_zero, fAdd_zero] at hval
    exact fZero_ne_one hval.symm

/-- Canonical square-positive cone for `n = 1` (`F_1(I) ≃ F × F`). -/
def sqPosCone1 : RingCone F 1 where
  mem x := fLe fZero (phiF x).1 ∧ fLe fZero ((phiF x).2 ⟨0, by decide⟩)
  zero_mem := by simp [phiF_zero, grZero, fLe_refl]
  one_mem := by
    rw [phiF_one (Nat.le_refl 1)]
    exact ⟨fZero_le_one, by simp [grOne, fZero_le_one]⟩
  add_mem x y hx hy := by
    rw [phiF_add]
    exact ⟨fAdd_nonneg hx.1 hy.1, fAdd_nonneg hx.2 hy.2⟩
  mul_mem x y hx hy := by
    rw [phiF_mul (Nat.le_refl 1)]
    refine ⟨fMul_nonneg _ _ hx.1 hy.1, ?_⟩
    change fLe fZero (grMul (phiF x).2 (phiF y).2 ⟨0, by decide⟩)
    have h0 : finSub (⟨0, by decide⟩ : Fin 1) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
    have hgr : grMul (phiF x).2 (phiF y).2 ⟨0, by decide⟩ =
        fMul ((phiF x).2 ⟨0, by decide⟩) ((phiF y).2 ⟨0, by decide⟩) := by
      unfold grMul finSum natSum
      change fAdd fZero (if h : 0 < 1 then fMul ((phiF x).2 ⟨0, h⟩) ((phiF y).2 (finSub ⟨0, by decide⟩ ⟨0, h⟩)) else fZero) = _
      simp only [Nat.zero_lt_one, dite_true, fZero_add, h0]
    rw [hgr]
    exact fMul_nonneg _ _ hx.2 hy.2
  antisymm x hx hnx := by
    rw [phiF_neg] at hnx
    have h1 : (phiF x).1 = fZero := by
      have hle : fLe ((phiF x).1) fZero := by
        have h := fNeg_le_neg hnx.1
        rw [fNeg_neg, fNeg_zero] at h; exact h
      exact fLe_antisymm _ _ hle hx.1
    have h2 : (phiF x).2 ⟨0, by decide⟩ = fZero := by
      have hle : fLe ((phiF x).2 ⟨0, by decide⟩) fZero := by
        have h := fNeg_le_neg hnx.2
        change fLe (fNeg (fNeg ((phiF x).2 ⟨0, by decide⟩))) (fNeg fZero) at h
        rw [fNeg_neg, fNeg_zero] at h; exact h
      exact fLe_antisymm _ _ hle hx.2
    apply phiF_injective
    rw [phiF_zero]
    apply Prod.ext h1
    funext m
    have hm : m = ⟨0, by decide⟩ := Fin.ext (by omega)
    rw [hm, h2]; rfl
  embedF_mem a ha := by
    rw [phiF_embedF (Nat.le_refl 1)]
    exact ⟨ha, by simp [grEmbedF, ha]⟩

theorem sqPosCone1_isSquarePos : IsSquarePos (sqPosCone1 (F := F)) := by
  intro x
  change fLe fZero (phiF (crMul x x)).1 ∧ fLe fZero ((phiF (crMul x x)).2 ⟨0, by decide⟩)
  rw [phiF_mul (Nat.le_refl 1)]
  refine ⟨fSq_nonneg _, ?_⟩
  change fLe fZero (grMul (phiF x).2 (phiF x).2 ⟨0, by decide⟩)
  have h0 : finSub (⟨0, by decide⟩ : Fin 1) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
  have hgr : grMul (phiF x).2 (phiF x).2 ⟨0, by decide⟩ =
      fMul ((phiF x).2 ⟨0, by decide⟩) ((phiF x).2 ⟨0, by decide⟩) := by
    unfold grMul finSum natSum
    change fAdd fZero (if h : 0 < 1 then fMul ((phiF x).2 ⟨0, h⟩) ((phiF x).2 (finSub ⟨0, by decide⟩ ⟨0, h⟩)) else fZero) = _
    simp only [Nat.zero_lt_one, dite_true, fZero_add, h0]
  rw [hgr]
  exact fSq_nonneg _

/-- Helper: evaluation of `grMul` on `Fin 2` via the two real characters `c0 + c1` and `c0 - c1`. -/
private theorem grMul_fin2_eval_plus (a b : GroupRing F 2) :
    fAdd (grMul a b ⟨0, by decide⟩) (grMul a b ⟨1, by decide⟩) =
      fMul (fAdd (a ⟨0, by decide⟩) (a ⟨1, by decide⟩))
           (fAdd (b ⟨0, by decide⟩) (b ⟨1, by decide⟩)) := by
  unfold grMul finSum natSum
  have h00 : finSub (⟨0, by decide⟩ : Fin 2) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
  have h01 : finSub (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩ = ⟨1, by decide⟩ := by decide
  have h10 : finSub (⟨1, by decide⟩ : Fin 2) ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
  have h11 : finSub (⟨1, by decide⟩ : Fin 2) ⟨1, by decide⟩ = ⟨0, by decide⟩ := by decide
  change fAdd
    (fAdd (fAdd fZero (if h : 0 < 2 then fMul (a ⟨0, h⟩) (b (finSub ⟨0, by decide⟩ ⟨0, h⟩)) else fZero))
          (if h : 1 < 2 then fMul (a ⟨1, h⟩) (b (finSub ⟨0, by decide⟩ ⟨1, h⟩)) else fZero))
    (fAdd (fAdd fZero (if h : 0 < 2 then fMul (a ⟨0, h⟩) (b (finSub ⟨1, by decide⟩ ⟨0, h⟩)) else fZero))
          (if h : 1 < 2 then fMul (a ⟨1, h⟩) (b (finSub ⟨1, by decide⟩ ⟨1, h⟩)) else fZero)) = _
  simp only [show 0 < 2 by decide, show 1 < 2 by decide, dite_true, h00, h01, h10, h11, fZero_add]
  rw [fLeft_distrib, fRight_distrib, fRight_distrib]
  rw [fAdd_assoc, ← fAdd_assoc (fMul (a ⟨1, by decide⟩) (b ⟨1, by decide⟩)),
      fAdd_comm (fMul (a ⟨1, by decide⟩) (b ⟨1, by decide⟩)) (fMul (a ⟨0, by decide⟩) (b ⟨1, by decide⟩)),
      fAdd_assoc (fMul (a ⟨0, by decide⟩) (b ⟨1, by decide⟩)), ← fAdd_assoc (fMul (a ⟨0, by decide⟩) (b ⟨0, by decide⟩)),
      fAdd_comm (fMul (a ⟨1, by decide⟩) (b ⟨1, by decide⟩)) (fMul (a ⟨1, by decide⟩) (b ⟨0, by decide⟩))]
  rw [fAdd_assoc, ← fAdd_assoc (fMul (a ⟨0, by decide⟩) (b ⟨1, by decide⟩)),
      fAdd_comm (fMul (a ⟨0, by decide⟩) (b ⟨1, by decide⟩)) (fMul (a ⟨1, by decide⟩) (b ⟨0, by decide⟩)),
      fAdd_assoc (fMul (a ⟨1, by decide⟩) (b ⟨0, by decide⟩)), ← fAdd_assoc (fMul (a ⟨0, by decide⟩) (b ⟨0, by decide⟩))]

private theorem grMul_fin2_eval_minus (a b : GroupRing F 2) :
    fSub (grMul a b ⟨0, by decide⟩) (grMul a b ⟨1, by decide⟩) =
      fMul (fSub (a ⟨0, by decide⟩) (a ⟨1, by decide⟩))
           (fSub (b ⟨0, by decide⟩) (b ⟨1, by decide⟩)) := by
  unfold grMul finSum natSum fSub
  have h00 : finSub (⟨0, by decide⟩ : Fin 2) ⟨0, by decide⟩ = ⟨0, by decide⟩ := by decide
  have h01 : finSub (⟨0, by decide⟩ : Fin 2) ⟨1, by decide⟩ = ⟨1, by decide⟩ := by decide
  have h10 : finSub (⟨1, by decide⟩ : Fin 2) ⟨0, by decide⟩ = ⟨1, by decide⟩ := by decide
  have h11 : finSub (⟨1, by decide⟩ : Fin 2) ⟨1, by decide⟩ = ⟨0, by decide⟩ := by decide
  change fAdd
    (fAdd (fAdd fZero (if h : 0 < 2 then fMul (a ⟨0, h⟩) (b (finSub ⟨0, by decide⟩ ⟨0, h⟩)) else fZero))
          (if h : 1 < 2 then fMul (a ⟨1, h⟩) (b (finSub ⟨0, by decide⟩ ⟨1, h⟩)) else fZero))
    (fNeg (fAdd (fAdd fZero (if h : 0 < 2 then fMul (a ⟨0, h⟩) (b (finSub ⟨1, by decide⟩ ⟨0, h⟩)) else fZero))
          (if h : 1 < 2 then fMul (a ⟨1, h⟩) (b (finSub ⟨1, by decide⟩ ⟨1, h⟩)) else fZero))) = _
  simp only [show 0 < 2 by decide, show 1 < 2 by decide, dite_true, h00, h01, h10, h11, fZero_add]
  rw [fNeg_add, fLeft_distrib, fRight_distrib, fRight_distrib, fMul_neg, fNeg_mul, fNeg_mul_neg]
  rw [fAdd_assoc, ← fAdd_assoc (fMul (a ⟨1, by decide⟩) (b ⟨1, by decide⟩)),
      fAdd_comm (fMul (a ⟨1, by decide⟩) (b ⟨1, by decide⟩)) (fNeg (fMul (a ⟨0, by decide⟩) (b ⟨1, by decide⟩))),
      fAdd_assoc (fNeg (fMul (a ⟨0, by decide⟩) (b ⟨1, by decide⟩))),
      ← fAdd_assoc (fMul (a ⟨0, by decide⟩) (b ⟨0, by decide⟩)),
      fAdd_comm (fMul (a ⟨1, by decide⟩) (b ⟨1, by decide⟩)) (fNeg (fMul (a ⟨1, by decide⟩) (b ⟨0, by decide⟩)))]
  rw [fAdd_assoc, ← fAdd_assoc (fNeg (fMul (a ⟨0, by decide⟩) (b ⟨1, by decide⟩))),
      fAdd_comm (fNeg (fMul (a ⟨0, by decide⟩) (b ⟨1, by decide⟩))) (fNeg (fMul (a ⟨1, by decide⟩) (b ⟨0, by decide⟩))),
      fAdd_assoc (fNeg (fMul (a ⟨1, by decide⟩) (b ⟨0, by decide⟩))),
      ← fAdd_assoc (fMul (a ⟨0, by decide⟩) (b ⟨0, by decide⟩))]

/-- Canonical square-positive cone for `n = 2` (`F_2(I) ≃ F × F × F`). -/
def sqPosCone2 : RingCone F 2 where
  mem x :=
    fLe fZero (phiF x).1 ∧
    fLe fZero (fAdd ((phiF x).2 ⟨0, by decide⟩) ((phiF x).2 ⟨1, by decide⟩)) ∧
    fLe fZero (fSub ((phiF x).2 ⟨0, by decide⟩) ((phiF x).2 ⟨1, by decide⟩))
  zero_mem := by
    simp [phiF_zero, grZero, fSub, fNeg_zero, fZero_add, fLe_refl]
  one_mem := by
    rw [phiF_one (by decide : 2 ≥ 1)]
    refine ⟨fZero_le_one, ?_, ?_⟩
    · simp [grOne, fAdd_zero, fZero_le_one]
    · simp [grOne, fSub, fNeg_zero, fAdd_zero, fZero_le_one]
  add_mem x y hx hy := by
    rw [phiF_add]
    refine ⟨fAdd_nonneg hx.1 hy.1, ?_, ?_⟩
    · simp only [grAdd]
      have h : fAdd (fAdd ((phiF x).2 ⟨0, by omega⟩) ((phiF y).2 ⟨0, by omega⟩))
                    (fAdd ((phiF x).2 ⟨1, by omega⟩) ((phiF y).2 ⟨1, by omega⟩)) =
               fAdd (fAdd ((phiF x).2 ⟨0, by omega⟩) ((phiF x).2 ⟨1, by omega⟩))
                    (fAdd ((phiF y).2 ⟨0, by omega⟩) ((phiF y).2 ⟨1, by omega⟩)) := by
        rw [fAdd_assoc, ← fAdd_assoc ((phiF y).2 ⟨0, by omega⟩),
            fAdd_comm ((phiF y).2 ⟨0, by omega⟩) ((phiF x).2 ⟨1, by omega⟩),
            fAdd_assoc ((phiF x).2 ⟨1, by omega⟩), ← fAdd_assoc ((phiF x).2 ⟨0, by omega⟩)]
      rw [h]; exact fAdd_nonneg hx.2.1 hy.2.1
    · simp only [grAdd, fSub, fNeg_add]
      have h : fAdd (fAdd ((phiF x).2 ⟨0, by omega⟩) ((phiF y).2 ⟨0, by omega⟩))
                    (fAdd (fNeg ((phiF x).2 ⟨1, by omega⟩)) (fNeg ((phiF y).2 ⟨1, by omega⟩))) =
               fAdd (fAdd ((phiF x).2 ⟨0, by omega⟩) (fNeg ((phiF x).2 ⟨1, by omega⟩)))
                    (fAdd ((phiF y).2 ⟨0, by omega⟩) (fNeg ((phiF y).2 ⟨1, by omega⟩))) := by
        rw [fAdd_assoc, ← fAdd_assoc ((phiF y).2 ⟨0, by omega⟩),
            fAdd_comm ((phiF y).2 ⟨0, by omega⟩) (fNeg ((phiF x).2 ⟨1, by omega⟩)),
            fAdd_assoc (fNeg ((phiF x).2 ⟨1, by omega⟩)), ← fAdd_assoc ((phiF x).2 ⟨0, by omega⟩)]
      rw [h]; exact fAdd_nonneg hx.2.2 hy.2.2
  mul_mem x y hx hy := by
    rw [phiF_mul (by omega)]
    refine ⟨fMul_nonneg _ _ hx.1 hy.1, ?_, ?_⟩
    · rw [grMul_fin2_eval_plus]; exact fMul_nonneg _ _ hx.2.1 hy.2.1
    · rw [grMul_fin2_eval_minus]; exact fMul_nonneg _ _ hx.2.2 hy.2.2
  antisymm x hx hnx := by
    rw [phiF_neg] at hnx
    have h0 : (phiF x).1 = fZero := by
      have hle : fLe ((phiF x).1) fZero := by
        have h := fNeg_le_neg hnx.1; rw [fNeg_neg, fNeg_zero] at h; exact h
      exact fLe_antisymm _ _ hle hx.1
    have hp : fAdd ((phiF x).2 ⟨0, by omega⟩) ((phiF x).2 ⟨1, by omega⟩) = fZero := by
      have hle : fLe (fAdd ((phiF x).2 ⟨0, by omega⟩) ((phiF x).2 ⟨1, by omega⟩)) fZero := by
        have h := fNeg_le_neg hnx.2.1
        simp only [grNeg] at h
        rw [← fNeg_add, fNeg_neg, fNeg_zero] at h; exact h
      exact fLe_antisymm _ _ hle hx.2.1
    have hm : fSub ((phiF x).2 ⟨0, by omega⟩) ((phiF x).2 ⟨1, by omega⟩) = fZero := by
      have hle : fLe (fSub ((phiF x).2 ⟨0, by omega⟩) ((phiF x).2 ⟨1, by omega⟩)) fZero := by
        have h := fNeg_le_neg hnx.2.2
        simp only [grNeg, fSub] at h
        rw [← fNeg_add, fNeg_neg, fNeg_zero] at h; exact h
      exact fLe_antisymm _ _ hle hx.2.2
    have hsum : fAdd (fAdd ((phiF x).2 ⟨0, by omega⟩) ((phiF x).2 ⟨1, by omega⟩))
                     (fSub ((phiF x).2 ⟨0, by omega⟩) ((phiF x).2 ⟨1, by omega⟩)) = fZero := by
      rw [hp, hm, fZero_add]
    have hc0_2 : fMul (fOfNat 2) ((phiF x).2 ⟨0, by omega⟩) = fZero := by
      have h2 : fMul (fOfNat 2) ((phiF x).2 ⟨0, by omega⟩) =
          fAdd ((phiF x).2 ⟨0, by omega⟩) ((phiF x).2 ⟨0, by omega⟩) := by
        change fMul (fAdd (fAdd fZero fOne) fOne) _ = _
        rw [fZero_add, fRight_distrib, fOne_mul]
      rw [h2]
      have heq : fAdd ((phiF x).2 ⟨0, by omega⟩) ((phiF x).2 ⟨0, by omega⟩) =
          fAdd (fAdd ((phiF x).2 ⟨0, by omega⟩) ((phiF x).2 ⟨1, by omega⟩))
               (fSub ((phiF x).2 ⟨0, by omega⟩) ((phiF x).2 ⟨1, by omega⟩)) := by
        unfold fSub
        rw [fAdd_assoc, ← fAdd_assoc ((phiF x).2 ⟨1, by omega⟩),
            fAdd_comm ((phiF x).2 ⟨1, by omega⟩) ((phiF x).2 ⟨0, by omega⟩),
            fAdd_assoc ((phiF x).2 ⟨0, by omega⟩), fAdd_right_neg, fAdd_zero]
      rw [heq, hsum]
    have hc0 : (phiF x).2 ⟨0, by omega⟩ = fZero := by
      rcases fMul_eq_zero hc0_2 with h2z | hz
      · exact False.elim (fOfNat_ne_zero (by decide : 2 ≥ 1) h2z)
      · exact hz
    have hc1 : (phiF x).2 ⟨1, by omega⟩ = fZero := by
      rw [hc0, fZero_add] at hp; exact hp
    apply phiF_injective
    rw [phiF_zero]
    apply Prod.ext h0
    funext m
    have hm2 : m = ⟨0, by omega⟩ ∨ m = ⟨1, by omega⟩ := by
      rcases m with ⟨v, hv⟩
      by_cases hv0 : v = 0
      · left; exact Fin.ext hv0
      · right; have hv1 : v = 1 := by omega
        exact Fin.ext hv1
    rcases hm2 with rfl | rfl
    · exact hc0
    · exact hc1
  embedF_mem a ha := by
    rw [phiF_embedF (by decide : 2 ≥ 1)]
    refine ⟨ha, ?_, ?_⟩
    · simp [grEmbedF, fAdd_zero, ha]
    · simp [grEmbedF, fSub, fNeg_zero, fAdd_zero, ha]

theorem sqPosCone2_isSquarePos : IsSquarePos (sqPosCone2 (F := F)) := by
  intro x
  change fLe fZero (phiF (crMul x x)).1 ∧
    fLe fZero (fAdd ((phiF (crMul x x)).2 ⟨0, by decide⟩) ((phiF (crMul x x)).2 ⟨1, by decide⟩)) ∧
    fLe fZero (fSub ((phiF (crMul x x)).2 ⟨0, by decide⟩) ((phiF (crMul x x)).2 ⟨1, by decide⟩))
  rw [phiF_mul (by decide : 2 ≥ 1)]
  refine ⟨fSq_nonneg _, ?_, ?_⟩
  · rw [grMul_fin2_eval_plus]; exact fSq_nonneg _
  · rw [grMul_fin2_eval_minus]; exact fSq_nonneg _

/-! ### Unified Zero-Case-Split Sum-of-Squares Obstruction for ALL `n ≥ 3` -/

/-- The canonical idempotent `q = (1/n) ∑_{k=0}^{n-1} g^{2k}` in `F[C_n]`. -/
def grEvenAvg {n : Nat} (_hn : n ≥ 1) : GroupRing F n :=
  fun m => fMul (fInv (fOfNat n))
    (finSum (F := F) n (fun k => if finAdd k k = m then fOne else fZero))

/-- The canonical cyclic-obstruction idempotent `e_cyc = 1 - q` in `F[C_n]`. -/
def grEcyc {n : Nat} (hn : n ≥ 1) : GroupRing F n :=
  grSub (grOne hn) (grEvenAvg hn)

/-- Helper: `finSum` over `CyclicRing` using `VecSpace F (CyclicRing F n)`. -/
instance cyclicRingVecSpace (F : Type u) [OrderedField F] (n : Nat) :
    VecSpace F (CyclicRing F n) where
  vZero := crZero n
  vAdd := crAdd
  vNeg := crNeg
  vSmul c x := ⟨fMul c x.a0, fun m => fMul c (x.aI m)⟩
  vAdd_assoc := crAdd_assoc
  vAdd_comm := crAdd_comm
  vZero_add := crZero_add
  vAdd_left_neg := crAdd_left_neg
  vOne_smul x := by
    cases x; simp only [CyclicRing.mk.injEq]; exact ⟨fOne_mul _, funext fun _ => fOne_mul _⟩
  vMul_smul a b x := by
    cases x; simp only [CyclicRing.mk.injEq]; exact ⟨fMul_assoc _ _ _, funext fun _ => fMul_assoc _ _ _⟩
  vSmul_add a x y := by
    cases x; cases y; simp only [crAdd, CyclicRing.mk.injEq]
    exact ⟨fLeft_distrib _ _ _, funext fun _ => fLeft_distrib _ _ _⟩
  vAdd_smul a b x := by
    cases x; simp only [crAdd, CyclicRing.mk.injEq]
    exact ⟨fRight_distrib _ _ _, funext fun _ => fRight_distrib _ _ _⟩

theorem phiF_finSum {n m : Nat} (f : Fin m → CyclicRing F n) :
    phiF (finSum (F := F) m f) =
      (finSum (F := F) m (fun i => (phiF (f i)).1),
       fun k => finSum (F := F) m (fun i => (phiF (f i)).2 k)) := by
  unfold finSum
  suffices ∀ (k : Nat) (g : Nat → CyclicRing F n),
      phiF (natSum (F := F) k g) =
        (natSum (F := F) k (fun i => (phiF (g i)).1),
         fun r => natSum (F := F) k (fun i => (phiF (g i)).2 r)) by
    have h := this m (fun i => if hi : i < m then f ⟨i, hi⟩ else crZero n)
    change phiF (natSum (F := F) m (fun i => if hi : i < m then f ⟨i, hi⟩ else crZero n)) = _
    rw [h]
    apply Prod.ext
    · apply natSum_congr; intro i hi; simp [hi]
    · funext r; apply natSum_congr; intro i hi; simp [hi]
  intro k g
  induction k with
  | zero =>
    change phiF (crZero n) = (fZero, fun _ => fZero)
    rw [phiF_zero]; rfl
  | succ j ih =>
    simp only [natSum]
    change phiF (crAdd (natSum (F := F) j g) (g j)) = _
    rw [phiF_add, ih]
    rfl

theorem ringCone_finSum_mem {n m : Nat} (P : RingCone F n) (f : Fin m → CyclicRing F n)
    (hf : ∀ i : Fin m, P.mem (f i)) : P.mem (finSum (F := F) m f) := by
  unfold finSum
  suffices ∀ (k : Nat) (g : Nat → CyclicRing F n),
      (∀ i, i < k → P.mem (g i)) → P.mem (natSum (F := F) k g) by
    apply this
    intro i hi; simp only [hi, dite_true]; exact hf ⟨i, hi⟩
  intro k g hg
  induction k with
  | zero => exact P.zero_mem
  | succ j ih =>
    exact P.add_mem _ _ (ih (fun i hi => hg i (Nat.lt_succ_of_lt hi))) (hg j (Nat.lt_succ_self j))

/-- `q = (1/n) ∑_k g^{2k}` is idempotent in `F[C_n]` for EVERY `n ≥ 1`. -/
theorem grEvenAvg_idemp {n : Nat} (hn : n ≥ 1) :
    grMul (grEvenAvg (F := F) hn) (grEvenAvg (F := F) hn) = grEvenAvg (F := F) hn := by
  funext m
  unfold grMul grEvenAvg
  have h1 : ∀ j : Fin n,
      fMul (fMul (fInv (fOfNat n)) (finSum (F := F) n (fun k => if finAdd k k = j then (fOne : F) else fZero)))
           (fMul (fInv (fOfNat n)) (finSum (F := F) n (fun r => if finAdd r r = finSub m j then (fOne : F) else fZero))) =
      fMul (fMul (fInv (fOfNat n)) (fInv (fOfNat n)))
           (finSum (F := F) n (fun k => finSum (F := F) n (fun r =>
             if finAdd k k = j then (if finAdd r r = finSub m j then (fOne : F) else fZero) else fZero))) := by
    intro j
    rw [fMul_assoc, ← fMul_assoc (finSum (F := F) n _), fMul_comm (finSum (F := F) n _) (fInv (fOfNat n)),
        fMul_assoc (fInv (fOfNat n)), ← fMul_assoc (fInv (fOfNat n)) (fInv (fOfNat n))]
    apply congrArg (fMul _)
    rw [← fFinSum_smul_left]
    apply finSum_congr
    intro k
    by_cases hk : finAdd k k = j
    · simp only [hk, ite_true, fOne_mul]
    · simp only [hk, ite_false, fZero_mul]
      exact (finSum_zero (F := F) n).symm
  rw [finSum_congr h1, fFinSum_smul]
  rw [finSum_comm (F := F) (V := F)]
  have h2 : ∀ k : Fin n,
      finSum (F := F) n (fun j => finSum (F := F) n (fun r =>
        if finAdd k k = j then (if finAdd r r = finSub m j then (fOne : F) else fZero) else fZero)) =
      finSum (F := F) n (fun r => if finAdd r r = finSub m (finAdd k k) then (fOne : F) else fZero) := by
    intro k
    rw [finSum_congr (g := fun j => if j = finAdd k k then
        finSum (F := F) n (fun r => if finAdd r r = finSub m (finAdd k k) then (fOne : F) else fZero)
        else fZero)]
    · exact fFinSum_single (finAdd k k) _
    · intro j
      by_cases hjk : j = finAdd k k
      · subst hjk; simp
      · have hne : finAdd k k ≠ j := Ne.symm hjk
        simp only [hjk, hne, ite_false]
        exact finSum_zero (F := F) n
  rw [finSum_congr h2]
  have h3 : ∀ k : Fin n,
      finSum (F := F) n (fun r => if finAdd r r = finSub m (finAdd k k) then (fOne : F) else fZero) =
      finSum (F := F) n (fun s => if finAdd s s = m then (fOne : F) else fZero) := by
    intro k
    have hbij := finSum_bijective (F := F) (n := n)
      (e := fun r => finAdd r k) (eInv := fun s => finSub s k)
      (hl := fun r => finAdd_sub_cancel r k)
      (hr := fun s => finSub_add_cancel s k)
      (f := fun s => if finAdd s s = m then (fOne : F) else fZero)
    rw [← hbij]
    apply finSum_congr
    intro r
    have hiff : finAdd r r = finSub m (finAdd k k) ↔ finAdd (finAdd r k) (finAdd r k) = m := by
      have hcomm : finAdd (finAdd r k) (finAdd r k) = finAdd (finAdd r r) (finAdd k k) := by
        rw [finAdd_assoc, ← finAdd_assoc k r k, finAdd_comm k r, finAdd_assoc r k k, ← finAdd_assoc r]
      rw [hcomm]
      constructor
      · intro h; rw [h, finSub_add_cancel]
      · intro h; rw [← h, finAdd_sub_cancel]
    by_cases h : finAdd r r = finSub m (finAdd k k)
    · simp [h, hiff.mp h]
    · have h' : ¬ finAdd (finAdd r k) (finAdd r k) = m := fun hc => h (hiff.mpr hc)
      simp [h, h']
  rw [finSum_congr h3]
  have hconst : finSum (F := F) n (fun (_ : Fin n) =>
      finSum (F := F) n (fun s => if finAdd s s = m then (fOne : F) else fZero)) =
      fMul (fOfNat n) (finSum (F := F) n (fun s => if finAdd s s = m then (fOne : F) else fZero)) := by
    rw [← finSum_const_one (F := F) n, ← fFinSum_smul_left]
    apply finSum_congr; intro _; exact (fOne_mul _).symm
  rw [hconst]
  change fMul (fMul (fInv (fOfNat n)) (fInv (fOfNat n))) (fMul (fOfNat n) _) = _
  rw [← fMul_assoc, fMul_assoc (fInv (fOfNat n)) (fInv (fOfNat n)) (fOfNat n),
      fMul_comm (fInv (fOfNat n)) (fOfNat n), fMul_inv_cancel _ (fOfNat_ne_zero hn), fMul_one]

/-- `e_cyc = 1 - q` is idempotent in `F[C_n]` for EVERY `n ≥ 1`. -/
theorem grEcyc_idemp {n : Nat} (hn : n ≥ 1) :
    grMul (grEcyc (F := F) hn) (grEcyc (F := F) hn) = grEcyc (F := F) hn := by
  let e := grOne (F := F) hn
  let q := grEvenAvg (F := F) hn
  have hq2 : grMul q q = q := grEvenAvg_idemp hn
  have heq : grMul (grSub e q) (grSub e q) = grSub e q := by
    unfold grSub
    rw [grLeft_distrib, grMul_comm (grAdd e (grNeg q)) e, grLeft_distrib, grOne_mul hn,
        grMul_comm (grAdd e (grNeg q)) (grNeg q), grLeft_distrib]
    have hneg1 : grMul e (grNeg q) = grNeg q := by
      rw [grOne_mul hn]
    have hneg2 : grMul (grNeg q) e = grNeg q := by
      rw [grMul_comm, grOne_mul hn]
    have hneg3 : grMul (grNeg q) (grNeg q) = q := by
      funext m
      unfold grMul grNeg
      rw [finSum_congr (g := fun j => fMul (q j) (q (finSub m j)))]
      · exact congrFun hq2 m
      · intro j; exact fNeg_mul_neg _ _
    rw [hneg1, hneg2, hneg3]
    funext m
    simp only [grAdd, grNeg]
    rw [fAdd_assoc, ← fAdd_assoc (fNeg (q m)) (fNeg (q m)) (q m),
        fAdd_assoc (fNeg (q m)) (fNeg (q m)) (q m), fAdd_left_neg, fAdd_zero]
  exact heq

/-- Unified sum-of-squares identity (valid for ALL `n ≥ 1`, no odd/even case split!):
    `∑_{k=0}^{n-1} (g^k - g^{-k})^2 = -(2n) * e_cyc` in `F[C_n]`. -/
theorem gr_sum_of_squares_eq_neg_ecyc {n : Nat} (hn : n ≥ 1) :
    (fun m => finSum (F := F) n (fun k =>
      grMul (grSub (grBasis k) (grBasis (finNeg k)))
            (grSub (grBasis k) (grBasis (finNeg k))) m)) =
    (fun m => fMul (fNeg (fOfNat (2 * n))) (grEcyc (F := F) hn m)) := by
  have hterm : ∀ k m : Fin n,
      grMul (grSub (grBasis (F := F) k) (grBasis (finNeg k)))
            (grSub (grBasis (F := F) k) (grBasis (finNeg k))) m =
      fAdd (fAdd (if m = finAdd k k then fOne else fZero)
                 (if m = finAdd (finNeg k) (finNeg k) then fOne else fZero))
           (fNeg (fAdd (if m.val = 0 then fOne else fZero)
                       (if m.val = 0 then fOne else fZero))) := by
    intro k m
    have hmul_sub : ∀ a b : GroupRing F n,
        grMul (grSub a b) (grSub a b) m =
        fAdd (fAdd (grMul a a m) (grMul b b m))
             (fNeg (fAdd (grMul a b m) (grMul a b m))) := by
      intro a b
      unfold grSub
      rw [grLeft_distrib, grMul_comm (grAdd a (grNeg b)) a, grLeft_distrib,
          grMul_comm (grAdd a (grNeg b)) (grNeg b), grLeft_distrib]
      have hnb1 : grMul a (grNeg b) m = fNeg (grMul a b m) := by
        unfold grMul grNeg
        change finSum (F := F) (V := F) n (fun j => fMul (a j) (fNeg (b (finSub m j)))) =
          vNeg (F := F) (finSum (F := F) (V := F) n (fun j => fMul (a j) (b (finSub m j))))
        rw [← finSum_neg (F := F) (V := F)]
        apply finSum_congr; intro j; exact fMul_neg _ _
      have hnb2 : grMul (grNeg b) a m = fNeg (grMul a b m) := by
        rw [grMul_comm]; exact hnb1
      have hnb3 : grMul (grNeg b) (grNeg b) m = grMul b b m := by
        unfold grMul grNeg
        apply finSum_congr; intro j; exact fNeg_mul_neg _ _
      simp only [grAdd]
      rw [hnb1, hnb2, hnb3, fNeg_add]
      rw [fAdd_assoc, fAdd_comm (fNeg (grMul a b m)) (fAdd (fNeg (grMul a b m)) (grMul b b m)),
          fAdd_assoc (fNeg (grMul a b m)), fAdd_comm (grMul b b m) (fNeg (grMul a b m)),
          ← fAdd_assoc (fNeg (grMul a b m)),
          fAdd_comm (fAdd (fNeg (grMul a b m)) (fNeg (grMul a b m))) (grMul b b m),
          ← fAdd_assoc (grMul a a m)]
    rw [hmul_sub, grBasis_mul, grBasis_mul, grBasis_mul]
    have hkn : finAdd k (finNeg k) = ⟨0, hn⟩ := by
      rw [finAdd_neg_eq_sub, finSub_self hn]
    rw [hkn]
    simp only [grBasis]
    have hiff0 : m = ⟨0, hn⟩ ↔ m.val = 0 := ⟨fun h => by rw [h], fun h => Fin.ext h⟩
    by_cases hm0 : m.val = 0
    · simp [hiff0.mpr hm0]
    · have hne : m ≠ ⟨0, hn⟩ := fun h => hm0 (hiff0.mp h)
      simp [hm0, hne]
  funext m
  rw [finSum_congr (fun k => hterm k m)]
  rw [fFinSum_add, fFinSum_add, fFinSum_neg]
  have hsum2 : finSum (F := F) n (fun k => if m = finAdd (finNeg k) (finNeg k) then (fOne : F) else fZero) =
      finSum (F := F) n (fun k => if m = finAdd k k then (fOne : F) else fZero) :=
    finSum_bijective (F := F) (n := n) (e := finNeg) (eInv := finNeg)
      finNeg_neg finNeg_neg (fun k => if m = finAdd k k then (fOne : F) else fZero)
  rw [hsum2]
  have hsym : ∀ k : Fin n, (if m = finAdd k k then (fOne : F) else fZero) =
      (if finAdd k k = m then fOne else fZero) := by
    intro k; by_cases h : m = finAdd k k
    · simp [h]
    · have h' : finAdd k k ≠ m := Ne.symm h; simp [h, h']
  rw [finSum_congr hsym]
  let S : F := finSum (F := F) n (fun k => if finAdd k k = m then (fOne : F) else fZero)
  have hsum_const : finSum (F := F) n (fun (_ : Fin n) =>
      fAdd (if m.val = 0 then (fOne : F) else fZero) (if m.val = 0 then fOne else fZero)) =
      fMul (fOfNat (2 * n)) (grOne (F := F) hn m) := by
    have h2n : (fOfNat (2 * n) : F) = fAdd (fOfNat n) (fOfNat n) := by
      have h : 2 * n = n + n := by omega
      rw [h, fOfNat_add]
    rw [h2n, fRight_distrib, fFinSum_add]
    have h1 : finSum (F := F) n (fun (_ : Fin n) => if m.val = 0 then (fOne : F) else fZero) =
        fMul (fOfNat n) (grOne (F := F) hn m) := by
      unfold grOne
      by_cases hm0 : m.val = 0
      · simp only [hm0, ite_true, finSum_const_one, fMul_one]
      · simp only [hm0, ite_false, fMul_zero]
        exact finSum_zero (F := F) (V := F) n
    rw [h1]
  rw [hsum_const]
  unfold grEcyc grSub grAdd grNeg grEvenAvg
  change fAdd (fAdd S S) (fNeg (fMul (fOfNat (2 * n)) (grOne hn m))) =
    fMul (fNeg (fOfNat (2 * n))) (fAdd (grOne hn m) (fNeg (fMul (fInv (fOfNat n)) S)))
  rw [fLeft_distrib, fMul_neg, fNeg_mul, fNeg_mul, fNeg_neg]
  have h2nS : fMul (fOfNat (2 * n)) (fMul (fInv (fOfNat n)) S) = fAdd S S := by
    have h : 2 * n = n + n := by omega
    rw [h, fOfNat_add, fRight_distrib, ← fMul_assoc,
        fMul_inv_cancel _ (fOfNat_ne_zero hn), fOne_mul]
  rw [h2nS, fAdd_comm]

/-- For every `n ≥ 3`, `e_cyc(0) ≠ 0`, hence `e_cyc ≠ 0`. -/
theorem grEcyc_zero_ne_zero {n : Nat} (hn3 : n ≥ 3) :
    grEcyc (F := F) (by omega : n ≥ 1) ⟨0, by omega⟩ ≠ fZero := by
  have hn : n ≥ 1 := by omega
  unfold grEcyc grSub grAdd grNeg grOne grEvenAvg
  simp only [ite_true]
  intro hzero
  have h1 : fMul (fInv (fOfNat n))
      (finSum (F := F) n (fun k => if finAdd k k = ⟨0, hn⟩ then (fOne : F) else fZero)) = fOne := by
    have hsub : fSub (fOne : F) (fMul (fInv (fOfNat n))
        (finSum (F := F) n (fun k => if finAdd k k = ⟨0, hn⟩ then (fOne : F) else fZero))) = fZero := hzero
    exact (fSub_eq_zero.mp hsub).symm
  have hmul := congrArg (fMul (fOfNat n)) h1
  rw [← fMul_assoc, fMul_inv_cancel _ (fOfNat_ne_zero hn), fOne_mul, fMul_one] at hmul
  -- Count solutions to `2*k ≡ 0 (mod n)` in `Fin n`: at most 2 (namely `0` and `n/2` if even).
  have hle2 : fLe (finSum (F := F) n (fun k => if finAdd k k = ⟨0, hn⟩ then (fOne : F) else fZero))
      (fOfNat 2) := by
    have hbound : ∀ k : Fin n,
        fLe (if finAdd k k = ⟨0, hn⟩ then (fOne : F) else fZero)
            (fAdd (if k = ⟨0, hn⟩ then (fOne : F) else fZero)
                  (if k = ⟨n / 2, by omega⟩ then (fOne : F) else fZero)) := by
      intro k
      by_cases hk : finAdd k k = ⟨0, hn⟩
      · simp only [hk, ite_true]
        have hmod : (k.val + k.val) % n = 0 := congrArg Fin.val hk
        have hlt2 : k.val + k.val < 2 * n := by have := k.isLt; omega
        have hor : k.val = 0 ∨ k.val = n / 2 := by
          have hdiv : n ∣ (k.val + k.val) := Nat.dvd_of_mod_eq_zero hmod
          rcases hdiv with ⟨q, hq⟩
          have hq2 : q = 0 ∨ q = 1 := by
            by_cases h0 : q = 0
            · exact Or.inl h0
            · by_cases h1 : q = 1
              · exact Or.inr h1
              · have hge2 : q ≥ 2 := by omega
                have h2n : n * q ≥ n * 2 := Nat.mul_le_mul_left n hge2
                omega
          rcases hq2 with rfl | rfl <;> omega
        rcases hor with h0 | hhalf
        · have hf0 : k = ⟨0, hn⟩ := Fin.ext h0
          simp only [hf0, ite_true]
          have hnn : fLe fZero (if (⟨0, hn⟩ : Fin n) = ⟨n / 2, by omega⟩ then (fOne : F) else fZero) := by
            split
            · exact fZero_le_one
            · exact fLe_refl _
          have h := fAdd_le_add_left (fOne : F) hnn
          rw [fAdd_zero] at h; exact h
        · have hfh : k = ⟨n / 2, by omega⟩ := Fin.ext hhalf
          simp only [hfh, ite_true]
          have hnn : fLe fZero (if (⟨n / 2, by omega⟩ : Fin n) = ⟨0, hn⟩ then (fOne : F) else fZero) := by
            split
            · exact fZero_le_one
            · exact fLe_refl _
          have h := fAdd_le_add_right fZero _ (fOne : F) hnn
          rw [fZero_add] at h; exact h
      · simp only [hk, ite_false]
        apply fAdd_nonneg
        · split
          · exact fZero_le_one
          · exact fLe_refl _
        · split
          · exact fZero_le_one
          · exact fLe_refl _
    have hsum_le : ∀ (f g : Fin n → F), (∀ k, fLe (f k) (g k)) →
        fLe (finSum (F := F) n f) (finSum (F := F) n g) := by
      intro f g hfg
      have hdiff : fLe fZero (finSum (F := F) n (fun k => fSub (g k) (f k))) :=
        finSum_nonneg _ (fun k => fSub_nonneg.mpr (hfg k))
      have heq : finSum (F := F) n (fun k => fSub (g k) (f k)) =
          fSub (finSum (F := F) n g) (finSum (F := F) n f) := by
        unfold fSub
        rw [fFinSum_add, fFinSum_neg]
      rw [heq] at hdiff
      exact fSub_nonneg.mp hdiff
    have hle := hsum_le _ _ hbound
    rw [fFinSum_add] at hle
    have hs1 : finSum (F := F) n (fun k => if k = ⟨0, hn⟩ then (fOne : F) else fZero) = fOne :=
      finSum_single (F := F) (V := F) ⟨0, hn⟩ fOne
    have hs2 : finSum (F := F) n (fun k => if k = ⟨n / 2, by omega⟩ then (fOne : F) else fZero) = fOne :=
      finSum_single (F := F) (V := F) ⟨n / 2, by omega⟩ fOne
    rw [hs1, hs2] at hle
    have h2eq : fAdd (fOne : F) fOne = fOfNat 2 := by
      change fAdd fOne fOne = fAdd (fAdd fZero fOne) fOne
      rw [fZero_add]
    rw [h2eq] at hle
    exact hle
  rw [hmul] at hle2
  have hge3 : fLe (fOfNat 3 : F) (fOfNat n) := by
    have hdiff : n = 3 + (n - 3) := by omega
    rw [hdiff, fOfNat_add]
    have h := fAdd_le_add_left (fOfNat 3 : F) (fOfNat_nonneg (F := F) (n - 3))
    rw [fAdd_zero] at h; exact h
  have h32 : fLe (fOfNat 3 : F) (fOfNat 2) := fLe_trans _ _ _ hge3 hle2
  have h1le0 : fLe (fOne : F) fZero := by
    have h3 : (fOfNat 3 : F) = fAdd (fOfNat 2) fOne := rfl
    rw [h3] at h32
    have h := fAdd_le_add_left (fNeg (fOfNat 2 : F)) h32
    rw [← fAdd_assoc, fAdd_left_neg, fZero_add] at h
    exact h
  exact fZero_ne_one (fLe_antisymm fZero fOne fZero_le_one h1le0)

/-- Theorem 2a (Impossibility of Square-Positive Cones for `n ≥ 3`):
For EVERY ordered field `F` and EVERY `n ≥ 3`, `F_n(I)` has NO square-positive `RingCone`. -/
theorem no_sqPos_ringCone_ge_three {n : Nat} (hn3 : n ≥ 3) (P : RingCone F n) :
    ¬ IsSquarePos P := by
  intro hSq
  have hn : n ≥ 1 := by omega
  let eCyc : CyclicRing F n := phiFInv (fZero, grEcyc hn)
  have heCyc_sq : crMul eCyc eCyc = eCyc := by
    apply phiF_injective
    rw [phiF_mul hn, phiF_phiFInv, fMul_zero, grEcyc_idemp hn]
  have heCyc_mem : P.mem eCyc := by rw [← heCyc_sq]; exact hSq eCyc
  have hpos : P.mem (crMul (crEmbedF n (fOfNat (2 * n))) eCyc) :=
    P.mul_mem _ _ (P.embedF_mem _ (fOfNat_nonneg _)) heCyc_mem
  let sos : CyclicRing F n := finSum (F := F) n (fun k =>
    crMul (crSub (crI k) (crI (finNeg k))) (crSub (crI k) (crI (finNeg k))))
  have hsos_mem : P.mem sos :=
    ringCone_finSum_mem P _ (fun k => hSq _)
  have hsos_eq : sos = crNeg (crMul (crEmbedF n (fOfNat (2 * n))) eCyc) := by
    apply phiF_injective
    rw [phiF_finSum, phiF_neg, phiF_mul hn, phiF_embedF hn, phiF_phiFInv]
    apply Prod.ext
    · rw [fMul_zero, fNeg_zero]
      have h0 : ∀ k : Fin n, (phiF (crMul (crSub (crI (F := F) k) (crI (finNeg k)))
          (crSub (crI k) (crI (finNeg k))))).1 = fZero := by
        intro k
        rw [phiF_mul hn, phiF_sub, phiF_I, phiF_I]
        change fMul (fSub fZero fZero) (fSub fZero fZero) = fZero
        rw [fSub_self, fMul_zero]
      rw [finSum_congr h0]; exact finSum_zero (F := F) n
    · funext m
      have hterm : ∀ k : Fin n, (phiF (crMul (crSub (crI (F := F) k) (crI (finNeg k)))
          (crSub (crI k) (crI (finNeg k))))).2 m =
          grMul (grSub (grBasis k) (grBasis (finNeg k)))
                (grSub (grBasis k) (grBasis (finNeg k))) m := by
        intro k; rw [phiF_mul hn, phiF_sub, phiF_I, phiF_I]
      change finSum (F := F) n (fun k => (phiF (crMul (crSub (crI (F := F) k) (crI (finNeg k)))
          (crSub (crI k) (crI (finNeg k))))).2 m) =
        grNeg (grMul (grEmbedF hn (fOfNat (2 * n))) (grEcyc hn)) m
      rw [finSum_congr hterm]
      have hgr := congrFun (gr_sum_of_squares_eq_neg_ecyc (F := F) hn) m
      rw [hgr]
      have hsc : grMul (grEmbedF hn (fOfNat (2 * n))) (grEcyc hn) m =
          fMul (fOfNat (2 * n) : F) (grEcyc hn m) :=
        congrFun (grEmbedF_smul (F := F) (V := F) hn (fOfNat (2 * n)) (grEcyc hn)) m
      simp only [grNeg]
      rw [hsc, fNeg_mul]
  rw [hsos_eq] at hsos_mem
  have hzero := P.antisymm _ hpos hsos_mem
  have h0val := congrArg (fun x => (phiF x).2 ⟨0, hn⟩) hzero
  rw [phiF_mul hn, phiF_embedF hn, phiF_phiFInv, phiF_zero] at h0val
  change grMul (grEmbedF hn (fOfNat (2 * n))) (grEcyc hn) ⟨0, hn⟩ = fZero at h0val
  have hsc : grMul (grEmbedF hn (fOfNat (2 * n))) (grEcyc hn) ⟨0, hn⟩ =
      fMul (fOfNat (2 * n)) (grEcyc hn ⟨0, hn⟩) :=
    congrFun (grEmbedF_smul (F := F) (V := F) hn (fOfNat (2 * n)) (grEcyc hn)) ⟨0, hn⟩
  rw [hsc] at h0val
  rcases fMul_eq_zero h0val with h2n | hec
  · exact fOfNat_ne_zero (by omega) h2n
  · exact grEcyc_zero_ne_zero hn3 hec

/-- Theorem 2 (Sharp Square-Positive Cone Dichotomy):
For every ordered field `F` and every `n ≥ 1`, `F_n(I)` has a square-positive
ring-compatible cone IF AND ONLY IF `n = 1` or `n = 2`. -/
theorem sqPos_ringCone_dichotomy {n : Nat} (hn : n ≥ 1) :
    (∃ P : RingCone F n, IsSquarePos P) ↔ (n = 1 ∨ n = 2) := by
  constructor
  · rintro ⟨P, hSq⟩
    by_cases h1 : n = 1
    · exact Or.inl h1
    · by_cases h2 : n = 2
      · exact Or.inr h2
      · exact False.elim (no_sqPos_ringCone_ge_three (by omega) P hSq)
  · rintro (rfl | rfl)
    · exact ⟨sqPosCone1, sqPosCone1_isSquarePos⟩
    · exact ⟨sqPosCone2, sqPosCone2_isSquarePos⟩

end OrderObstructions

/-! ## Section 4: Canonical Order Cones & Definitions of Convexity in `V_n(I)` -/

section ConvexityDefinitions

variable {F : Type u} [OrderedField F] {V : Type v} [VecSpace F V]

/-- Classical `F`-convexity in any `F`-vector space `W`. -/
def IsFConvex {W : Type w} [VecSpace F W] (S : W → Prop) : Prop :=
  ∀ u v : W, S u → S v → ∀ t : F, fLe fZero t → fLe t fOne →
    S (vAdd (F := F) (vSmul t u) (vSmul (fSub fOne t) v))

/-- Weak convexity in `V_n(I)` (convexity over the scalar subfield `F ↪ F_n(I)`). -/
def IsWeakConvex {n : Nat} (S : CyclicVec V n → Prop) : Prop :=
  ∀ u v : CyclicVec V n, S u → S v → ∀ t : F, fLe fZero t → fLe t fOne →
    S (cvAdd (F := F) (cvSmul (crEmbedF n t) u) (cvSmul (crEmbedF n (fSub fOne t)) v))

/-- Strong `P`-convexity in `V_n(I)` relative to any ring-compatible positive cone `P`. -/
def IsPConvex {n : Nat} (P : RingCone F n) (S : CyclicVec V n → Prop) : Prop :=
  ∀ u v : CyclicVec V n, S u → S v → ∀ t : CyclicRing F n, unitInterval P t →
    S (cvAdd (F := F) (cvSmul t u) (cvSmul (crSub (crOne n) t) v))

/-- Canonical cyclic/group-ring positive cone `P_cyc = Phi_F⁻¹(F_{≥0} × F_{≥0}[C_n])`,
valid for EVERY ordered field `F` and EVERY `n ≥ 1`. -/
def cycCone (F : Type u) [OrderedField F] {n : Nat} (hn : n ≥ 1) : RingCone F n where
  mem x := fLe fZero (phiF x).1 ∧ ∀ m : Fin n, fLe fZero ((phiF x).2 m)
  zero_mem := by simp [phiF_zero, grZero, fLe_refl]
  one_mem := by
    rw [phiF_one hn]
    refine ⟨fZero_le_one, fun m => ?_⟩
    dsimp only [grOne]
    split
    · exact fZero_le_one
    · exact fLe_refl _
  add_mem x y hx hy := by
    rw [phiF_add]
    exact ⟨fAdd_nonneg hx.1 hy.1, fun m => fAdd_nonneg (hx.2 m) (hy.2 m)⟩
  mul_mem x y hx hy := by
    rw [phiF_mul hn]
    refine ⟨fMul_nonneg _ _ hx.1 hy.1, fun m => ?_⟩
    exact finSum_nonneg _ (fun j => fMul_nonneg _ _ (hx.2 j) (hy.2 (finSub m j)))
  antisymm x hx hnx := by
    rw [phiF_neg] at hnx
    apply phiF_injective
    rw [phiF_zero]
    apply Prod.ext
    · have hle : fLe ((phiF x).1) fZero := by
        have h := fNeg_le_neg hnx.1; rw [fNeg_neg, fNeg_zero] at h; exact h
      exact fLe_antisymm _ _ hle hx.1
    · funext m
      have hle : fLe ((phiF x).2 m) fZero := by
        have h := fNeg_le_neg (hnx.2 m)
        change fLe (fNeg (fNeg ((phiF x).2 m))) (fNeg fZero) at h
        rw [fNeg_neg, fNeg_zero] at h; exact h
      exact fLe_antisymm _ _ hle (hx.2 m)
  embedF_mem a ha := by
    rw [phiF_embedF hn]
    refine ⟨ha, fun m => ?_⟩
    dsimp only [grEmbedF]
    split
    · exact ha
    · exact fLe_refl _

/-- Theorem 3 (Exact Unit Interval of `P_cyc`):
`t ∈ [0, 1]_{P_cyc}` iff `Phi_F(t) = (t0, t1 · δ_0)` with `t0, t1 ∈ [0, 1]_F`. -/
theorem mem_unitInterval_cycCone {n : Nat} (hn : n ≥ 1) (t : CyclicRing F n) :
    unitInterval (cycCone F hn) t ↔
      ∃ t0 t1 : F, fLe fZero t0 ∧ fLe t0 fOne ∧ fLe fZero t1 ∧ fLe t1 fOne ∧
        phiF t = (t0, grEmbedF hn t1) := by
  constructor
  · rintro ⟨ht, h1t⟩
    change fLe fZero (phiF (crSub (crOne n) t)).1 ∧ ∀ m, fLe fZero ((phiF (crSub (crOne n) t)).2 m) at h1t
    rw [phiF_sub, phiF_one hn] at h1t
    refine ⟨(phiF t).1, (phiF t).2 ⟨0, hn⟩, ht.1, fSub_nonneg.mp h1t.1, ht.2 ⟨0, hn⟩, ?_, ?_⟩
    · have h0 := h1t.2 ⟨0, hn⟩
      simp only [grSub, grAdd, grNeg, grOne, ite_true] at h0
      exact fSub_nonneg.mp h0
    · apply Prod.ext
      · rfl
      · funext m
        unfold grEmbedF
        by_cases hm0 : m.val = 0
        · have hfin : m = ⟨0, hn⟩ := Fin.ext hm0
          simp [hfin]
        · simp only [hm0, ite_false]
          have hge := ht.2 m
          have hle0 := h1t.2 m
          simp only [grSub, grAdd, grNeg, grOne, hm0, ite_false, fZero_add] at hle0
          have hle : fLe ((phiF t).2 m) fZero := by
            have h := fNeg_le_neg hle0; rw [fNeg_neg, fNeg_zero] at h; exact h
          exact fLe_antisymm _ _ hle hge
  · rintro ⟨t0, t1, ht0_0, ht0_1, ht1_0, ht1_1, hphi⟩
    constructor
    · change fLe fZero (phiF t).1 ∧ ∀ m, fLe fZero ((phiF t).2 m)
      rw [hphi]
      refine ⟨ht0_0, fun m => ?_⟩
      dsimp only [grEmbedF]
      split
      · exact ht1_0
      · exact fLe_refl _
    · change fLe fZero (phiF (crSub (crOne n) t)).1 ∧ ∀ m, fLe fZero ((phiF (crSub (crOne n) t)).2 m)
      rw [phiF_sub, phiF_one hn, hphi]
      refine ⟨fSub_nonneg.mpr ht0_1, fun m => ?_⟩
      simp only [grSub, grAdd, grNeg, grOne, grEmbedF]
      by_cases hm0 : m.val = 0
      · simp only [hm0, ite_true]; exact fSub_nonneg.mpr ht1_1
      · simp only [hm0, ite_false, fNeg_zero, fZero_add, fLe_refl]

/-- Theorem 4 (Product-Factorization Structure Theorem for Strong `P_cyc`-Convexity):
A subset `S ⊆ V_n(I)` is `P_cyc`-convex IF AND ONLY IF `Phi_V(S) = S0 × S1`
for classical `F`-convex subsets `S0 ⊆ V` and `S1 ⊆ V[C_n]`. -/
theorem isPConvex_cycCone_iff {n : Nat} (hn : n ≥ 1) (S : CyclicVec V n → Prop) :
    IsPConvex (F := F) (cycCone F hn) S ↔
      ∃ (S0 : V → Prop) (S1 : GroupVec V n → Prop),
        IsFConvex (F := F) S0 ∧ IsFConvex (F := F) S1 ∧
        ∀ u : CyclicVec V n, S u ↔ S0 (phiV (F := F) u).1 ∧ S1 (phiV (F := F) u).2 := by
  constructor
  · intro hS
    let S0 : V → Prop := fun x => ∃ u, S u ∧ (phiV (F := F) u).1 = x
    let S1 : GroupVec V n → Prop := fun w => ∃ u, S u ∧ (phiV (F := F) u).2 = w
    refine ⟨S0, S1, ?_, ?_, ?_⟩
    · intro x y ⟨u, hu, hux⟩ ⟨v, hv, hvy⟩ t ht0 ht1
      have ht_mem : unitInterval (cycCone F hn) (crEmbedF n t) :=
        (mem_unitInterval_cycCone hn _).mpr ⟨t, t, ht0, ht1, ht0, ht1, phiF_embedF hn t⟩
      refine ⟨cvAdd (F := F) (cvSmul (crEmbedF n t) u) (cvSmul (crSub (crOne n) (crEmbedF n t)) v),
              hS u v hu hv _ ht_mem, ?_⟩
      rw [phiV_add, phiV_smul hn, phiV_smul hn, phiF_sub, phiF_one hn, phiF_embedF hn, hux, hvy]
    · intro w1 w2 ⟨u, hu, huw⟩ ⟨v, hv, hvw⟩ t ht0 ht1
      have ht_mem : unitInterval (cycCone F hn) (crEmbedF n t) :=
        (mem_unitInterval_cycCone hn _).mpr ⟨t, t, ht0, ht1, ht0, ht1, phiF_embedF hn t⟩
      refine ⟨cvAdd (F := F) (cvSmul (crEmbedF n t) u) (cvSmul (crSub (crOne n) (crEmbedF n t)) v),
              hS u v hu hv _ ht_mem, ?_⟩
      rw [phiV_add, phiV_smul hn, phiV_smul hn, phiF_sub, phiF_one hn, phiF_embedF hn, huw, hvw]
      have hsub : grSub (grOne (F := F) hn) (grEmbedF hn t) = grEmbedF hn (fSub fOne t) := by
        funext m
        simp only [grSub, grAdd, grNeg, grOne, grEmbedF, fSub]
        by_cases hm0 : m.val = 0
        · simp [hm0]
        · simp [hm0, fNeg_zero, fZero_add]
      rw [hsub, grEmbedF_smul hn, grEmbedF_smul hn]
      rfl
    · intro u
      constructor
      · intro hu; exact ⟨⟨u, hu, rfl⟩, ⟨u, hu, rfl⟩⟩
      · rintro ⟨⟨u1, hu1, h1⟩, ⟨u2, hu2, h2⟩⟩
        let t : CyclicRing F n := phiFInv (fOne, grZero n)
        have ht_mem : unitInterval (cycCone F hn) t := by
          rw [mem_unitInterval_cycCone hn]
          refine ⟨fOne, fZero, fZero_le_one, fLe_refl fOne, fLe_refl fZero, fZero_le_one, ?_⟩
          rw [phiF_phiFInv]
          apply Prod.ext
          · rfl
          · funext m; simp [grZero, grEmbedF]
        have hcomb := hS u1 u2 hu1 hu2 t ht_mem
        have heq : cvAdd (F := F) (cvSmul t u1) (cvSmul (crSub (crOne n) t) u2) = u := by
          apply phiV_injective (F := F)
          rw [phiV_add, phiV_smul hn, phiV_smul hn, phiF_sub, phiF_one hn, phiF_phiFInv, h1, h2]
          apply Prod.ext
          · simp only [vOne_smul, fSub_self, vZero_smul, vAdd_zero]
          · have hgz : gvSmul (grZero (F := F) n) (phiV (F := F) u1).2 = gvZero (F := F) n := by
              funext m; simp only [gvSmul, grZero, vZero_smul, gvZero]; exact finSum_zero (F := F) n
            have hsub : grSub (grOne (F := F) hn) (grZero n) = grOne hn := by
              funext m; simp [grSub, grAdd, grNeg, grZero, fNeg_zero, fAdd_zero]
            rw [hgz, hsub, grOne_smul hn]
            funext m; exact vZero_add _
        rw [heq] at hcomb
        exact hcomb
  · rintro ⟨S0, S1, hS0, hS1, hiff⟩ u v hu hv t ht
    rw [mem_unitInterval_cycCone hn] at ht
    rcases ht with ⟨t0, t1, ht0_0, ht0_1, ht1_0, ht1_1, hphi⟩
    rw [hiff] at hu hv ⊢
    rw [phiV_add, phiV_smul hn, phiV_smul hn, phiF_sub, phiF_one hn, hphi]
    constructor
    · exact hS0 _ _ hu.1 hv.1 t0 ht0_0 ht0_1
    · have hsub : grSub (grOne (F := F) hn) (grEmbedF hn t1) = grEmbedF hn (fSub fOne t1) := by
        funext m
        simp only [grSub, grAdd, grNeg, grOne, grEmbedF, fSub]
        by_cases hm0 : m.val = 0
        · simp [hm0]
        · simp [hm0, fNeg_zero, fZero_add]
      rw [hsub, grEmbedF_smul hn, grEmbedF_smul hn]
      exact hS1 _ _ hu.2 hv.2 t1 ht1_0 ht1_1

/-! ### Canonical Spectral Idempotent Cone `P_spec` (for ALL `n ≥ 1`) -/

/-- The trivial-character idempotent `e_triv = (1/n) ∑_{k=0}^{n-1} g^k` in `F[C_n]`. -/
def grTrivIdemp {n : Nat} (_hn : n ≥ 1) : GroupRing F n :=
  fun _ => fInv (fOfNat n)

/-- The complementary idempotent `e_perp = 1 - e_triv` in `F[C_n]`. -/
def grPerpIdemp {n : Nat} (hn : n ≥ 1) : GroupRing F n :=
  grSub (grOne hn) (grTrivIdemp hn)

theorem grTrivIdemp_idemp {n : Nat} (hn : n ≥ 1) :
    grMul (grTrivIdemp (F := F) hn) (grTrivIdemp (F := F) hn) = grTrivIdemp (F := F) hn := by
  funext m
  unfold grMul grTrivIdemp
  have h1 : finSum (F := F) n (fun (_ : Fin n) => fMul (fInv (fOfNat n : F)) (fInv (fOfNat n : F))) =
      fMul (fOfNat n) (fMul (fInv (fOfNat n : F)) (fInv (fOfNat n : F))) := by
    rw [← finSum_const_one (F := F) n, ← fFinSum_smul_left]
    apply finSum_congr; intro _; exact (fOne_mul _).symm
  rw [h1, ← fMul_assoc, fMul_inv_cancel _ (fOfNat_ne_zero hn), fOne_mul]

theorem grTrivIdemp_mul_perp {n : Nat} (hn : n ≥ 1) :
    grMul (grTrivIdemp (F := F) hn) (grPerpIdemp (F := F) hn) = grZero n := by
  unfold grPerpIdemp grSub
  rw [grLeft_distrib, grMul_comm (grTrivIdemp hn) (grOne hn), grOne_mul hn]
  funext m
  simp only [grAdd, grZero]
  have hneg : grMul (grTrivIdemp (F := F) hn) (grNeg (grTrivIdemp hn)) m =
      fNeg (grTrivIdemp (F := F) hn m) := by
    unfold grMul grNeg
    change finSum (F := F) (V := F) n (fun j => fMul (grTrivIdemp hn j) (fNeg (grTrivIdemp hn (finSub m j)))) =
      vNeg (F := F) (grTrivIdemp hn m)
    rw [← congrFun (grTrivIdemp_idemp hn) m]
    unfold grMul
    rw [← finSum_neg (F := F) (V := F)]
    apply finSum_congr; intro j; exact fMul_neg _ _
  rw [hneg, fAdd_right_neg]

theorem grPerpIdemp_idemp {n : Nat} (hn : n ≥ 1) :
    grMul (grPerpIdemp (F := F) hn) (grPerpIdemp (F := F) hn) = grPerpIdemp (F := F) hn := by
  have h1 : grAdd (grMul (grTrivIdemp (F := F) hn) (grPerpIdemp hn))
                  (grMul (grPerpIdemp hn) (grPerpIdemp hn)) = grPerpIdemp hn := by
    have hsum : grAdd (grTrivIdemp (F := F) hn) (grPerpIdemp hn) = grOne hn := by
      funext m; simp only [grPerpIdemp, grSub, grAdd, grNeg]
      rw [fAdd_comm (grOne hn m), ← fAdd_assoc, fAdd_right_neg, fZero_add]
    rw [grMul_comm (grTrivIdemp hn), grMul_comm (grPerpIdemp hn) (grPerpIdemp hn),
        ← grLeft_distrib, hsum, grMul_comm, grOne_mul hn]
  rw [grTrivIdemp_mul_perp hn] at h1
  funext m
  have hm := congrFun h1 m
  simp only [grAdd, grZero, fZero_add] at hm
  exact hm

/-- Canonical spectral idempotent cone `P_spec` spanned by `{1 - I_0, e_triv, e_perp}`:
`x ∈ P_spec` iff `Phi_F(x) = (c0, c1 · e_triv + c2 · e_perp)` with `c0, c1, c2 ≥ 0`.
For `n = 1` this agrees with `P_cyc`; for `n = 2` it is the 3-factor square-positive cone `P_2`;
for every `n ≥ 2` it yields strictly stronger convexity than `P_cyc`. -/
def specCone (F : Type u) [OrderedField F] {n : Nat} (hn : n ≥ 1) : RingCone F n where
  mem x := ∃ c0 c1 c2 : F, fLe fZero c0 ∧ fLe fZero c1 ∧ fLe fZero c2 ∧
    phiF x = (c0, grAdd (gvFSmul c1 (grTrivIdemp hn)) (gvFSmul c2 (grPerpIdemp hn)))
  zero_mem := by
    refine ⟨fZero, fZero, fZero, fLe_refl _, fLe_refl _, fLe_refl _, ?_⟩
    rw [phiF_zero]
    apply Prod.ext
    · rfl
    · funext m
      change grZero n m = fAdd (fMul fZero (grTrivIdemp hn m)) (fMul fZero (grPerpIdemp hn m))
      rw [fZero_mul, fZero_mul, fZero_add]; rfl
  one_mem := by
    refine ⟨fOne, fOne, fOne, fZero_le_one, fZero_le_one, fZero_le_one, ?_⟩
    rw [phiF_one hn]
    apply Prod.ext
    · rfl
    · funext m
      simp only [grAdd, gvFSmul, grPerpIdemp, grSub, grNeg]
      change grOne hn m = fAdd (fMul fOne (grTrivIdemp hn m)) (fMul fOne (fAdd (grOne hn m) (fNeg (grTrivIdemp hn m))))
      rw [fOne_mul, fOne_mul, fAdd_comm (grOne hn m), ← fAdd_assoc, fAdd_right_neg, fZero_add]
  add_mem x y := by
    rintro ⟨a0, a1, a2, ha0, ha1, ha2, hx⟩ ⟨b0, b1, b2, hb0, hb1, hb2, hy⟩
    refine ⟨fAdd a0 b0, fAdd a1 b1, fAdd a2 b2,
            fAdd_nonneg ha0 hb0, fAdd_nonneg ha1 hb1, fAdd_nonneg ha2 hb2, ?_⟩
    rw [phiF_add, hx, hy]
    apply Prod.ext
    · rfl
    · funext m
      simp only [grAdd, gvFSmul]
      change fAdd (fAdd (fMul a1 _) (fMul a2 _)) (fAdd (fMul b1 _) (fMul b2 _)) =
             fAdd (fMul (fAdd a1 b1) _) (fMul (fAdd a2 b2) _)
      rw [fRight_distrib, fRight_distrib, fAdd_assoc, ← fAdd_assoc (fMul a2 _),
          fAdd_comm (fMul a2 _) (fMul b1 _), fAdd_assoc (fMul b1 _), ← fAdd_assoc (fMul a1 _)]
  mul_mem x y := by
    rintro ⟨a0, a1, a2, ha0, ha1, ha2, hx⟩ ⟨b0, b1, b2, hb0, hb1, hb2, hy⟩
    refine ⟨fMul a0 b0, fMul a1 b1, fMul a2 b2,
            fMul_nonneg _ _ ha0 hb0, fMul_nonneg _ _ ha1 hb1, fMul_nonneg _ _ ha2 hb2, ?_⟩
    rw [phiF_mul hn, hx, hy]
    apply Prod.ext
    · rfl
    · have hsmul : ∀ (c : F) (u v : GroupRing F n),
          grMul (gvFSmul c u) v = gvFSmul c (grMul u v) := by
        intro c u v; funext m; unfold grMul gvFSmul
        change finSum (F := F) (V := F) n (fun j => fMul (fMul c (u j)) (v (finSub m j))) =
          vSmul c (finSum (F := F) (V := F) n (fun j => fMul (u j) (v (finSub m j))))
        rw [← finSum_smul (F := F) (V := F)]
        apply finSum_congr; intro j; exact fMul_assoc _ _ _
      rw [grLeft_distrib, grMul_comm (grAdd (gvFSmul a1 _) (gvFSmul a2 _)) (gvFSmul b1 _), grLeft_distrib,
          grMul_comm (grAdd (gvFSmul a1 _) (gvFSmul a2 _)) (gvFSmul b2 _), grLeft_distrib]
      rw [hsmul, grMul_comm (grTrivIdemp hn) (gvFSmul a1 _), hsmul, grTrivIdemp_idemp hn]
      rw [grMul_comm (gvFSmul b1 _) (gvFSmul a2 _), hsmul, grMul_comm (grPerpIdemp hn) (gvFSmul b1 _),
          hsmul, grTrivIdemp_mul_perp hn]
      rw [hsmul, grMul_comm (grPerpIdemp hn) (gvFSmul a1 _), hsmul,
          grTrivIdemp_mul_perp hn]
      rw [hsmul, grMul_comm (grPerpIdemp hn) (gvFSmul a2 _), hsmul, grPerpIdemp_idemp hn]
      funext m
      simp only [grAdd, gvFSmul, grZero]
      change fAdd (fAdd (fMul b1 (fMul a1 _)) (fMul a2 (fMul b1 fZero)))
                  (fAdd (fMul b2 (fMul a1 fZero)) (fMul b2 (fMul a2 _))) =
             fAdd (fMul (fMul a1 b1) _) (fMul (fMul a2 b2) _)
      rw [fMul_zero, fMul_zero, fMul_zero, fMul_zero, fAdd_zero, fZero_add,
          ← fMul_assoc, ← fMul_assoc, fMul_comm b1 a1, fMul_comm b2 a2]
  antisymm x := by
    rintro ⟨a0, a1, a2, ha0, ha1, ha2, hx⟩ ⟨b0, b1, b2, hb0, hb1, hb2, hnx⟩
    rw [phiF_neg, hx] at hnx
    have h0eq : fNeg a0 = b0 := congrArg Prod.fst hnx
    have ha0_zero : a0 = fZero := by
      have hsum : fAdd a0 b0 = fZero := by rw [← h0eq, fAdd_right_neg]
      exact (fAdd_eq_zero_of_nonneg ha0 hb0 hsum).1
    have h2eq := congrArg Prod.snd hnx
    have hsum_gr : grAdd (gvFSmul (fAdd a1 b1) (grTrivIdemp (F := F) hn))
                         (gvFSmul (fAdd a2 b2) (grPerpIdemp (F := F) hn)) = grZero (F := F) n := by
      funext m
      have hm := congrFun h2eq m
      simp only [grNeg, grAdd, gvFSmul] at hm ⊢
      change fAdd (fMul (fAdd a1 b1) _) (fMul (fAdd a2 b2) _) = fZero
      rw [fRight_distrib, fRight_distrib]
      have hre : fAdd (fAdd (fMul a1 (grTrivIdemp hn m)) (fMul b1 (grTrivIdemp hn m)))
                      (fAdd (fMul a2 (grPerpIdemp hn m)) (fMul b2 (grPerpIdemp hn m))) =
                 fAdd (fAdd (fMul a1 (grTrivIdemp hn m)) (fMul a2 (grPerpIdemp hn m)))
                      (fAdd (fMul b1 (grTrivIdemp hn m)) (fMul b2 (grPerpIdemp hn m))) := by
        rw [fAdd_assoc, ← fAdd_assoc (fMul b1 _), fAdd_comm (fMul b1 _) (fMul a2 _),
            fAdd_assoc (fMul a2 _), ← fAdd_assoc (fMul a1 _)]
      change fNeg (fAdd (fMul a1 (grTrivIdemp hn m)) (fMul a2 (grPerpIdemp hn m))) =
        fAdd (fMul b1 (grTrivIdemp hn m)) (fMul b2 (grPerpIdemp hn m)) at hm
      rw [hre, ← hm, fAdd_right_neg]
    -- Multiply by `grTrivIdemp hn` to isolate `a1 + b1 = 0`
    have htriv : gvFSmul (fAdd a1 b1) (grTrivIdemp (F := F) hn) = grZero (F := F) n := by
      have hm := congrArg (grMul (grTrivIdemp (F := F) hn)) hsum_gr
      have hsmul : ∀ (c : F) (u v : GroupRing F n),
          grMul u (gvFSmul c v) = gvFSmul c (grMul u v) := by
        intro c u v; funext m; unfold grMul gvFSmul
        change finSum (F := F) (V := F) n (fun j => fMul (u j) (fMul c (v (finSub m j)))) =
          vSmul c (finSum (F := F) (V := F) n (fun j => fMul (u j) (v (finSub m j))))
        rw [← finSum_smul (F := F) (V := F)]
        apply finSum_congr; intro j; rw [← fMul_assoc, fMul_comm (u j) c, fMul_assoc]; rfl
      rw [grLeft_distrib, hsmul, hsmul, grTrivIdemp_idemp hn, grTrivIdemp_mul_perp hn] at hm
      funext m
      have hmm := congrFun hm m
      simp only [grAdd, gvFSmul, grZero] at hmm ⊢
      have hz : grMul (grTrivIdemp (F := F) hn) (grZero n) m = fZero := by
        unfold grMul grZero; simp only [fMul_zero]; exact finSum_zero (F := F) n
      rw [hz] at hmm
      change fMul (fAdd a1 b1) (grTrivIdemp hn m) = fZero
      change fAdd (fMul (fAdd a1 b1) (grTrivIdemp hn m)) (fMul (fAdd a2 b2) fZero) = fZero at hmm
      rw [fMul_zero, fAdd_zero] at hmm
      exact hmm
    have hab1 : fAdd a1 b1 = fZero := by
      have h0 := congrFun htriv ⟨0, hn⟩
      change fMul (fAdd a1 b1) (fInv (fOfNat n)) = fZero at h0
      rcases fMul_eq_zero h0 with hz | hinv
      · exact hz
      · exact False.elim ((fInv_pos (fOfNat_pos hn)).2 hinv.symm)
    have ha1_zero : a1 = fZero := (fAdd_eq_zero_of_nonneg ha1 hb1 hab1).1
    have hperp : gvFSmul (fAdd a2 b2) (grPerpIdemp (F := F) hn) = grZero (F := F) n := by
      rw [hab1] at hsum_gr
      funext m
      have hm := congrFun hsum_gr m
      simp only [grAdd, gvFSmul, grZero] at hm ⊢
      change fAdd (fMul fZero _) (fMul (fAdd a2 b2) _) = fZero at hm
      rw [fZero_mul, fZero_add] at hm
      exact hm
    have ha2_perp : gvFSmul a2 (grPerpIdemp (F := F) hn) = grZero (F := F) n := by
      by_cases hp0 : grPerpIdemp (F := F) hn = grZero n
      · funext m; rw [hp0]; change fMul a2 fZero = fZero; exact fMul_zero _
      · have hex : ∃ m : Fin n, grPerpIdemp (F := F) hn m ≠ fZero := by
          by_cases h : ∀ m, grPerpIdemp (F := F) hn m = fZero
          · exact False.elim (hp0 (funext h))
          · exact Classical.not_forall.mp h
        rcases hex with ⟨m0, hm0⟩
        have h0 := congrFun hperp m0
        change fMul (fAdd a2 b2) (grPerpIdemp hn m0) = fZero at h0
        rcases fMul_eq_zero h0 with hab2 | hpm
        · have ha2z : a2 = fZero := (fAdd_eq_zero_of_nonneg ha2 hb2 hab2).1
          funext m; rw [ha2z]; exact fZero_mul _
        · exact False.elim (hm0 hpm)
    apply phiF_injective
    rw [hx, phiF_zero, ha0_zero, ha1_zero, ha2_perp]
    apply Prod.ext
    · rfl
    · funext m
      change fAdd (fMul fZero (grTrivIdemp hn m)) (grZero n m) = grZero n m
      rw [fZero_mul, fZero_add]
  embedF_mem a ha := by
    refine ⟨a, a, a, ha, ha, ha, ?_⟩
    rw [phiF_embedF hn]
    apply Prod.ext
    · rfl
    · funext m
      simp only [grAdd, gvFSmul, grPerpIdemp, grSub, grNeg, grOne, grEmbedF]
      change (if m.val = 0 then a else fZero) =
        fAdd (fMul a (grTrivIdemp hn m)) (fMul a (fAdd (if m.val = 0 then fOne else fZero) (fNeg (grTrivIdemp hn m))))
      rw [← fLeft_distrib, fAdd_comm (if m.val = 0 then fOne else fZero),
          ← fAdd_assoc, fAdd_right_neg, fZero_add]
      by_cases hm0 : m.val = 0
      · simp [hm0, fMul_one]
      · simp [hm0, fMul_zero]

/-- Every element of `[0, 1]_{P_cyc}` lies in `[0, 1]_{P_spec}`, hence `P_spec`-convexity implies `P_cyc`-convexity. -/
theorem unitInterval_cycCone_sub_specCone {n : Nat} (hn : n ≥ 1) {t : CyclicRing F n}
    (ht : unitInterval (cycCone F hn) t) : unitInterval (specCone F hn) t := by
  rw [mem_unitInterval_cycCone hn] at ht
  rcases ht with ⟨t0, t1, ht0_0, ht0_1, ht1_0, ht1_1, hphi⟩
  have hemb : ∀ c : F, grEmbedF hn c =
      grAdd (gvFSmul c (grTrivIdemp hn)) (gvFSmul c (grPerpIdemp hn)) := by
    intro c; funext m
    simp only [grAdd, gvFSmul, grPerpIdemp, grSub, grNeg, grOne, grEmbedF]
    change (if m.val = 0 then c else fZero) =
      fAdd (fMul c (grTrivIdemp hn m)) (fMul c (fAdd (if m.val = 0 then fOne else fZero) (fNeg (grTrivIdemp hn m))))
    rw [← fLeft_distrib, fAdd_comm (if m.val = 0 then fOne else fZero),
        ← fAdd_assoc, fAdd_right_neg, fZero_add]
    by_cases hm0 : m.val = 0
    · simp [hm0, fMul_one]
    · simp [hm0, fMul_zero]
  constructor
  · exact ⟨t0, t1, t1, ht0_0, ht1_0, ht1_0, by rw [hphi, hemb]⟩
  · refine ⟨fSub fOne t0, fSub fOne t1, fSub fOne t1,
            fSub_nonneg.mpr ht0_1, fSub_nonneg.mpr ht1_1, fSub_nonneg.mpr ht1_1, ?_⟩
    rw [phiF_sub, phiF_one hn, hphi]
    apply Prod.ext
    · rfl
    · rw [← hemb]
      funext m
      simp only [grSub, grAdd, grNeg, grOne, grEmbedF, fSub]
      by_cases hm0 : m.val = 0
      · simp [hm0]
      · simp [hm0, fNeg_zero, fZero_add]

theorem isPConvex_specCone_imp_cycCone {n : Nat} (hn : n ≥ 1) {S : CyclicVec V n → Prop}
    (hS : IsPConvex (F := F) (specCone F hn) S) : IsPConvex (F := F) (cycCone F hn) S :=
  fun u v hu hv t ht => hS u v hu hv t (unitInterval_cycCone_sub_specCone hn ht)

end ConvexityDefinitions

/-! ## Section 5: Full Convexity Calculus in `V_n(I)` -/

section ConvexityCalculus

variable {F : Type u} [OrderedField F] {V : Type v} [VecSpace F V]

/-! ### Universal Theorems for ANY `RingCone P` -/

/-- Every `P`-convex set is weakly convex (for ANY `RingCone P`). -/
theorem isPConvex_imp_isWeakConvex {n : Nat} (P : RingCone F n) {S : CyclicVec V n → Prop}
    (hS : IsPConvex (F := F) P S) : IsWeakConvex (F := F) S := by
  intro u v hu hv t ht0 ht1
  have h1t : crSub (crOne n) (crEmbedF n t) = crEmbedF n (fSub fOne t) := by
    apply phiF_injective
    apply Prod.ext
    · rfl
    · funext m
      simp only [phiF, crSub, crAdd, crNeg, crOne, crEmbedF, fSub, fNeg_zero, fAdd_zero]
  have ht_mem : unitInterval P (crEmbedF n t) :=
    ⟨P.embedF_mem t ht0, by rw [h1t]; exact P.embedF_mem _ (fSub_nonneg.mpr ht1)⟩
  have h := hS u v hu hv (crEmbedF n t) ht_mem
  rw [h1t] at h
  exact h

theorem isPConvex_empty {n : Nat} (P : RingCone F n) :
    IsPConvex (F := F) (V := V) P (fun _ => False) :=
  fun _ _ hu => False.elim hu

theorem isPConvex_univ {n : Nat} (P : RingCone F n) :
    IsPConvex (F := F) (V := V) P (fun _ => True) :=
  fun _ _ _ _ _ _ => trivial

theorem isPConvex_singleton {n : Nat} (hn : n ≥ 1) (P : RingCone F n) (w : CyclicVec V n) :
    IsPConvex (F := F) P (fun u => u = w) := by
  intro u v hu hv t _
  subst hu; subst hv
  rw [← cvAdd_smul hn]
  have h1 : crAdd t (crSub (crOne n) t) = crOne n := by
    unfold crSub
    rw [crAdd_comm t, crAdd_assoc, crAdd_left_neg, crAdd_zero]
  rw [h1, cvOne_smul hn]

/-- Arbitrary intersections of `P`-convex sets are `P`-convex. -/
theorem isPConvex_iInter {n : Nat} (P : RingCone F n) {ι : Type w}
    (Fset : ι → CyclicVec V n → Prop) (hF : ∀ i, IsPConvex (F := F) P (Fset i)) :
    IsPConvex (F := F) P (fun u => ∀ i, Fset i u) :=
  fun u v hu hv t ht i => hF i u v (hu i) (hv i) t ht

/-- Every `F_n(I)`-submodule of `V_n(I)` is `P`-convex for every `RingCone P`. -/
theorem isPConvex_submodule {n : Nat} (P : RingCone F n) (M : CyclicVec V n → Prop)
    (hadd : ∀ u v, M u → M v → M (cvAdd (F := F) u v))
    (hsmul : ∀ (c : CyclicRing F n) (u : CyclicVec V n), M u → M (cvSmul (F := F) c u)) :
    IsPConvex (F := F) P M :=
  fun u v hu hv t _ => hadd _ _ (hsmul t u hu) (hsmul _ v hv)

/-- An `F_n(I)`-linear map between `n`-cyclic refined neutrosophic vector spaces. -/
structure CyclicLinearMap (F : Type u) [OrderedField F] (V : Type v) [VecSpace F V]
    (W : Type w) [VecSpace F W] (n : Nat) where
  toFun : CyclicVec V n → CyclicVec W n
  map_add : ∀ u v, toFun (cvAdd (F := F) u v) = cvAdd (F := F) (toFun u) (toFun v)
  map_smul : ∀ (c : CyclicRing F n) (u : CyclicVec V n), toFun (cvSmul (F := F) c u) = cvSmul (F := F) c (toFun u)

/-- Preimages of `P`-convex sets under `F_n(I)`-linear maps are `P`-convex. -/
theorem isPConvex_preimage_linear {W : Type w} [VecSpace F W] {n : Nat}
    (P : RingCone F n) (L : CyclicLinearMap F V W n) {T : CyclicVec W n → Prop}
    (hT : IsPConvex (F := F) P T) : IsPConvex (F := F) P (fun u => T (L.toFun u)) := by
  intro u v hu hv t ht
  rw [L.map_add, L.map_smul, L.map_smul]
  exact hT _ _ hu hv t ht

/-- Images of `P`-convex sets under `F_n(I)`-linear maps are `P`-convex. -/
theorem isPConvex_image_linear {W : Type w} [VecSpace F W] {n : Nat}
    (P : RingCone F n) (L : CyclicLinearMap F V W n) {S : CyclicVec V n → Prop}
    (hS : IsPConvex (F := F) P S) :
    IsPConvex (F := F) P (fun w => ∃ u, S u ∧ L.toFun u = w) := by
  rintro w1 w2 ⟨u1, hu1, hw1⟩ ⟨u2, hu2, hw2⟩ t ht
  refine ⟨cvAdd (F := F) (cvSmul t u1) (cvSmul (crSub (crOne n) t) u2),
          hS u1 u2 hu1 hu2 t ht, ?_⟩
  rw [L.map_add, L.map_smul, L.map_smul, hw1, hw2]

/-- Minkowski sum of two `P`-convex sets is `P`-convex. -/
theorem isPConvex_minkowskiAdd {n : Nat} (hn : n ≥ 1) (P : RingCone F n)
    {S T : CyclicVec V n → Prop} (hS : IsPConvex (F := F) P S) (hT : IsPConvex (F := F) P T) :
    IsPConvex (F := F) P (fun w => ∃ u v, S u ∧ T v ∧ cvAdd (F := F) u v = w) := by
  rintro w1 w2 ⟨u1, v1, hu1, hv1, rfl⟩ ⟨u2, v2, hu2, hv2, rfl⟩ t ht
  refine ⟨cvAdd (F := F) (cvSmul t u1) (cvSmul (crSub (crOne n) t) u2),
          cvAdd (F := F) (cvSmul t v1) (cvSmul (crSub (crOne n) t) v2),
          hS u1 u2 hu1 hu2 t ht, hT v1 v2 hv1 hv2 t ht, ?_⟩
  rw [cvSmul_add hn, cvSmul_add hn]
  rw [cvAdd_assoc, ← cvAdd_assoc (cvSmul (crSub (crOne n) t) u2),
      cvAdd_comm (cvSmul (crSub (crOne n) t) u2) (cvSmul t v1),
      cvAdd_assoc (cvSmul t v1), ← cvAdd_assoc (cvSmul t u1)]

/-- Scalar multiple of a `P`-convex set by any `c ∈ F_n(I)` is `P`-convex. -/
theorem isPConvex_smulSet {n : Nat} (hn : n ≥ 1) (P : RingCone F n) (c : CyclicRing F n)
    {S : CyclicVec V n → Prop} (hS : IsPConvex (F := F) P S) :
    IsPConvex (F := F) P (fun w => ∃ u, S u ∧ cvSmul c u = w) := by
  rintro w1 w2 ⟨u1, hu1, rfl⟩ ⟨u2, hu2, rfl⟩ t ht
  refine ⟨cvAdd (F := F) (cvSmul t u1) (cvSmul (crSub (crOne n) t) u2),
          hS u1 u2 hu1 hu2 t ht, ?_⟩
  rw [cvSmul_add hn, ← cvMul_smul hn, ← cvMul_smul hn, crMul_comm hn c t,
      crMul_comm hn c (crSub (crOne n) t), cvMul_smul hn, cvMul_smul hn]

/-! ### Convex Hulls & Product-Factorization of `conv_{P_cyc}` -/

def fConvexHull {W : Type w} [VecSpace F W] (A : W → Prop) : W → Prop :=
  fun x => ∀ C : W → Prop, IsFConvex (F := F) C → (∀ a, A a → C a) → C x

def pConvexHull {n : Nat} (P : RingCone F n) (A : CyclicVec V n → Prop) : CyclicVec V n → Prop :=
  fun u => ∀ C : CyclicVec V n → Prop, IsPConvex (F := F) P C → (∀ a, A a → C a) → C u

theorem fConvexHull_isFConvex {W : Type w} [VecSpace F W] (A : W → Prop) :
    IsFConvex (F := F) (fConvexHull (F := F) A) :=
  fun u v hu hv t ht0 ht1 C hC hAC => hC u v (hu C hC hAC) (hv C hC hAC) t ht0 ht1

theorem fConvexHull_subset {W : Type w} [VecSpace F W] {A : W → Prop} {a : W} (ha : A a) :
    fConvexHull (F := F) A a :=
  fun _ _ hAC => hAC a ha

theorem pConvexHull_isPConvex {n : Nat} (P : RingCone F n) (A : CyclicVec V n → Prop) :
    IsPConvex (F := F) P (pConvexHull (F := F) P A) :=
  fun u v hu hv t ht C hC hAC => hC u v (hu C hC hAC) (hv C hC hAC) t ht

theorem pConvexHull_subset {n : Nat} (P : RingCone F n) {A : CyclicVec V n → Prop}
    {a : CyclicVec V n} (ha : A a) : pConvexHull (F := F) P A a :=
  fun _ _ hAC => hAC a ha

/-- Theorem 5 (Product Formula for the `P_cyc`-Convex Hull):
`conv_{P_cyc}(A) = Phi_V⁻¹(conv_F(π_0(Phi_V(A))) × conv_F(π_1(Phi_V(A))))`. -/
theorem pConvexHull_cycCone_eq_product {n : Nat} (hn : n ≥ 1) (A : CyclicVec V n → Prop)
    (u : CyclicVec V n) :
    pConvexHull (F := F) (cycCone F hn) A u ↔
      fConvexHull (F := F) (fun x => ∃ a, A a ∧ (phiV (F := F) a).1 = x) (phiV (F := F) u).1 ∧
      fConvexHull (F := F) (fun w => ∃ a, A a ∧ (phiV (F := F) a).2 = w) (phiV (F := F) u).2 := by
  let A0 : V → Prop := fun x => ∃ a, A a ∧ (phiV (F := F) a).1 = x
  let A1 : GroupVec V n → Prop := fun w => ∃ a, A a ∧ (phiV (F := F) a).2 = w
  constructor
  · intro hu
    let C : CyclicVec V n → Prop := fun z =>
      fConvexHull (F := F) A0 (phiV (F := F) z).1 ∧ fConvexHull (F := F) A1 (phiV (F := F) z).2
    have hC : IsPConvex (F := F) (cycCone F hn) C :=
      (isPConvex_cycCone_iff hn C).mpr
        ⟨fConvexHull (F := F) A0, fConvexHull (F := F) A1,
         fConvexHull_isFConvex A0, fConvexHull_isFConvex A1, fun _ => Iff.rfl⟩
    have hAC : ∀ a, A a → C a := fun a ha =>
      ⟨fConvexHull_subset ⟨a, ha, rfl⟩, fConvexHull_subset ⟨a, ha, rfl⟩⟩
    exact hu C hC hAC
  · rintro ⟨hu0, hu1⟩ C hC hAC
    rw [isPConvex_cycCone_iff hn] at hC
    rcases hC with ⟨S0, S1, hS0, hS1, hiff⟩
    rw [hiff]
    refine ⟨hu0 S0 hS0 ?_, hu1 S1 hS1 ?_⟩
    · rintro x ⟨a, ha, rfl⟩; exact ((hiff a).mp (hAC a ha)).1
    · rintro w ⟨a, ha, rfl⟩; exact ((hiff a).mp (hAC a ha)).2

/-! ### Finite `F`-Convex Combinations & Finite `P_cyc`-Convex Combinations -/

/-- Classical finite `F`-convex combination theorem (by induction on `m`). -/
theorem isFConvex_finSum {W : Type w} [VecSpace F W] {S : W → Prop} (hS : IsFConvex (F := F) S) :
    ∀ (m : Nat) (lam : Fin m → F) (u : Fin m → W),
      (∀ i, fLe fZero (lam i)) →
      finSum (F := F) m lam = fOne →
      (∀ i, S (u i)) →
      S (finSum (F := F) m (fun i => vSmul (lam i) (u i))) := by
  intro m
  induction m with
  | zero =>
    intro _ _ _ hsum _
    exact False.elim (fZero_ne_one hsum)
  | succ k ih =>
    intro lam u hnn hsum hu
    let last : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let lam' : Fin k → F := fun i => lam ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let u' : Fin k → W := fun i => u ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hsplit_lam : finSum (F := F) (k + 1) lam = fAdd (finSum (F := F) k lam') (lam last) := by
      unfold finSum
      simp only [natSum, Nat.lt_succ_self, dite_true]
      congr 1
      apply natSum_congr
      intro i hi
      have hi' : i < k + 1 := Nat.lt_succ_of_lt hi
      simp [hi, hi', lam']
    have hsplit_u : finSum (F := F) (k + 1) (fun i => vSmul (lam i) (u i)) =
        vAdd (F := F) (finSum (F := F) k (fun i => vSmul (lam' i) (u' i)))
             (vSmul (lam last) (u last)) := by
      unfold finSum
      simp only [natSum, Nat.lt_succ_self, dite_true]
      congr 1
      apply natSum_congr
      intro i hi
      have hi' : i < k + 1 := Nat.lt_succ_of_lt hi
      simp [hi, hi', lam', u']
    rw [hsplit_lam] at hsum
    rw [hsplit_u]
    let s : F := finSum (F := F) k lam'
    have hs_nn : fLe fZero s := finSum_nonneg lam' (fun i => hnn ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    by_cases hs0 : s = fZero
    · have hlam_last : lam last = fOne := by
        change fAdd s (lam last) = fOne at hsum
        rw [hs0, fZero_add] at hsum; exact hsum
      have hall0 : ∀ i : Fin k, lam' i = fZero := by
        intro i
        have hle_s : fLe (lam' i) s := by
          have hrest : fLe fZero (finSum (F := F) k (fun j => if j = i then fZero else lam' j)) :=
            finSum_nonneg _ (fun j => by
              by_cases hj : j = i
              · simp [hj, fLe_refl]
              · simp [hj]; exact hnn ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
          have hdecomp : fAdd (lam' i) (finSum (F := F) k (fun j => if j = i then fZero else lam' j)) = s := by
            rw [← fFinSum_single i (lam' i), ← fFinSum_add]
            apply finSum_congr
            intro j; by_cases hj : j = i <;> simp [hj, fAdd_zero, fZero_add]
          have h := fAdd_le_add_left (lam' i) hrest
          rw [fAdd_zero, hdecomp] at h; exact h
        rw [hs0] at hle_s
        exact fLe_antisymm _ _ hle_s (hnn _)
      have hzero_sum : finSum (F := F) k (fun i => vSmul (lam' i) (u' i)) = vZero (F := F) := by
        rw [finSum_congr (fun i => by rw [hall0 i, vZero_smul])]
        exact finSum_zero (F := F) k
      rw [hzero_sum, vZero_add, hlam_last, vOne_smul]
      exact hu last
    · have hs_pos : fLt fZero s := ⟨hs_nn, fun h => hs0 h.symm⟩
      have hinv_pos : fLt fZero (fInv s) := fInv_pos hs_pos
      let mu : Fin k → F := fun i => fMul (fInv s) (lam' i)
      have hmu_nn : ∀ i, fLe fZero (mu i) := fun i => fMul_nonneg _ _ hinv_pos.1 (hnn _)
      have hmu_sum : finSum (F := F) k mu = fOne := by
        change finSum (F := F) (V := F) k (fun i => vSmul (fInv s) (lam' i)) = fOne
        rw [finSum_smul (F := F) (V := F)]
        change fMul (fInv s) s = fOne
        rw [fMul_comm, fMul_inv_cancel s hs0]
      have hprev : S (finSum (F := F) k (fun i => vSmul (mu i) (u' i))) :=
        ih mu u' hmu_nn hmu_sum (fun i => hu _)
      have hs_le1 : fLe s fOne := by
        have h := fAdd_le_add_left s (hnn last)
        rw [fAdd_zero, hsum] at h; exact h
      have hlam_eq : lam last = fSub fOne s := by
        rw [← hsum, fAdd_comm, fAdd_sub_cancel]
      have hcomb := hS _ (u last) hprev (hu last) s hs_nn hs_le1
      have hrew : vSmul s (finSum (F := F) k (fun i => vSmul (mu i) (u' i))) =
          finSum (F := F) k (fun i => vSmul (lam' i) (u' i)) := by
        rw [← finSum_smul]
        apply finSum_congr
        intro i
        rw [← vMul_smul, ← fMul_assoc, fMul_inv_cancel s hs0, fOne_mul]
      rw [hrew, ← hlam_eq] at hcomb
      exact hcomb

/-- Weak `F`-vector space instance on `CyclicVec V n` (via `crEmbedF`). -/
instance cyclicVecVecSpace (F : Type u) [OrderedField F] (V : Type v) [VecSpace F V] (n : Nat) :
    VecSpace F (CyclicVec V n) where
  vZero := cvZero (F := F) n
  vAdd := cvAdd (F := F)
  vNeg := cvNeg (F := F)
  vSmul c u := ⟨vSmul c u.v0, fun m => vSmul c (u.vI m)⟩
  vAdd_assoc := cvAdd_assoc (F := F)
  vAdd_comm := cvAdd_comm (F := F)
  vZero_add := cvZero_add (F := F)
  vAdd_left_neg u := by
    apply phiV_injective (F := F)
    simp only [phiV_add, phiV_neg, phiV_zero]
    apply Prod.ext
    · exact vAdd_left_neg _
    · funext m; exact vAdd_left_neg _
  vOne_smul u := by
    cases u; simp only [CyclicVec.mk.injEq]; exact ⟨vOne_smul _, funext fun _ => vOne_smul _⟩
  vMul_smul a b u := by
    cases u; simp only [CyclicVec.mk.injEq]; exact ⟨vMul_smul _ _ _, funext fun _ => vMul_smul _ _ _⟩
  vSmul_add a u v := by
    cases u; cases v; simp only [cvAdd, CyclicVec.mk.injEq]
    exact ⟨vSmul_add _ _ _, funext fun _ => vSmul_add _ _ _⟩
  vAdd_smul a b u := by
    cases u; simp only [cvAdd, CyclicVec.mk.injEq]
    exact ⟨vAdd_smul _ _ _, funext fun _ => vAdd_smul _ _ _⟩

theorem phiV_finSum {n m : Nat} (f : Fin m → CyclicVec V n) :
    phiV (F := F) (finSum (F := F) m f) =
      (finSum (F := F) m (fun i => (phiV (F := F) (f i)).1),
       finSum (F := F) m (fun i => (phiV (F := F) (f i)).2)) := by
  unfold finSum
  suffices ∀ (k : Nat) (g : Nat → CyclicVec V n),
      phiV (F := F) (natSum (F := F) k g) =
        (natSum (F := F) k (fun i => (phiV (F := F) (g i)).1),
         natSum (F := F) k (fun i => (phiV (F := F) (g i)).2)) by
    have h := this m (fun i => if hi : i < m then f ⟨i, hi⟩ else cvZero (F := F) n)
    change phiV (F := F) (natSum (F := F) m (fun i => if hi : i < m then f ⟨i, hi⟩ else cvZero (F := F) n)) = _
    rw [h]
    apply Prod.ext
    · apply natSum_congr; intro i hi; simp [hi]
    · apply natSum_congr; intro i hi; simp [hi]
  intro k g
  induction k with
  | zero =>
    change phiV (F := F) (cvZero (F := F) n) = (vZero (F := F), gvZero (F := F) n)
    rw [phiV_zero]
  | succ j ih =>
    simp only [natSum]
    change phiV (F := F) (cvAdd (F := F) (natSum (F := F) j g) (g j)) = _
    rw [phiV_add, ih]
    rfl

/-- Theorem 6 (Finite `P_cyc`-Convex Combinations Theorem):
If `S` is `P_cyc`-convex, then `S` is closed under ALL finite `P_cyc`-convex combinations
`∑_{i=0}^{m-1} λ_i · u_i` with `λ_i ∈ P_cyc` and `∑ λ_i = 1`. -/
theorem isPConvex_cycCone_finSum {n : Nat} (hn : n ≥ 1) {S : CyclicVec V n → Prop}
    (hS : IsPConvex (F := F) (cycCone F hn) S)
    {m : Nat} (lam : Fin m → CyclicRing F n) (u : Fin m → CyclicVec V n)
    (hlam_mem : ∀ i, (cycCone F hn).mem (lam i))
    (hlam_sum : finSum (F := F) m lam = crOne n)
    (hu : ∀ i, S (u i)) :
    S (finSum (F := F) m (fun i => cvSmul (lam i) (u i))) := by
  have hphi_sum := congrArg phiF hlam_sum
  rw [phiF_finSum, phiF_one hn] at hphi_sum
  have hsum0 : finSum (F := F) m (fun i => (phiF (lam i)).1) = fOne :=
    congrArg Prod.fst hphi_sum
  have hsum_gr := congrArg Prod.snd hphi_sum
  -- For every `k ≠ 0`, `∑_i (phiF (lam i)).2 k = 0` with all terms `≥ 0`, so every term is `0`!
  have hlam_off : ∀ (i : Fin m) (k : Fin n), k.val ≠ 0 → (phiF (lam i)).2 k = fZero := by
    intro i k hk0
    have hk_sum : finSum (F := F) m (fun j => (phiF (lam j)).2 k) = fZero := by
      have h := congrFun hsum_gr k
      simp only [grOne, hk0, ite_false] at h
      exact h
    have hrest : fLe fZero (finSum (F := F) m (fun j => if j = i then fZero else (phiF (lam j)).2 k)) :=
      finSum_nonneg _ (fun j => by
        by_cases hj : j = i
        · simp [hj, fLe_refl]
        · simp [hj, (hlam_mem j).2 k])
    have hdecomp : fAdd ((phiF (lam i)).2 k)
        (finSum (F := F) m (fun j => if j = i then fZero else (phiF (lam j)).2 k)) = fZero := by
      have h1 : fAdd ((phiF (lam i)).2 k)
          (finSum (F := F) m (fun j => if j = i then fZero else (phiF (lam j)).2 k)) =
          finSum (F := F) m (fun j => (phiF (lam j)).2 k) := by
        rw [← fFinSum_single i ((phiF (lam i)).2 k), ← fFinSum_add]
        apply finSum_congr
        intro j; by_cases hj : j = i <;> simp [hj, fAdd_zero, fZero_add]
      rw [h1, hk_sum]
    exact (fAdd_eq_zero_of_nonneg ((hlam_mem i).2 k) hrest hdecomp).1
  have hsum1 : finSum (F := F) m (fun i => (phiF (lam i)).2 ⟨0, hn⟩) = fOne := by
    have h := congrFun hsum_gr ⟨0, hn⟩
    simp only [grOne, ite_true] at h
    exact h
  have hlam_gr : ∀ i : Fin m, (phiF (lam i)).2 = grEmbedF hn ((phiF (lam i)).2 ⟨0, hn⟩) := by
    intro i; funext k; unfold grEmbedF
    by_cases hk0 : k.val = 0
    · have hfin : k = ⟨0, hn⟩ := Fin.ext hk0
      simp [hfin]
    · simp [hk0, hlam_off i k hk0]
  rw [isPConvex_cycCone_iff hn] at hS
  rcases hS with ⟨S0, S1, hS0, hS1, hiff⟩
  rw [hiff, phiV_finSum]
  constructor
  · have h0 : finSum (F := F) m (fun i => (phiV (F := F) (cvSmul (lam i) (u i))).1) =
        finSum (F := F) m (fun i => vSmul ((phiF (lam i)).1) (phiV (F := F) (u i)).1) := by
      apply finSum_congr; intro i; rw [phiV_smul hn]
    rw [h0]
    exact isFConvex_finSum hS0 m (fun i => (phiF (lam i)).1)
      (fun i => (phiV (F := F) (u i)).1) (fun i => (hlam_mem i).1) hsum0
      (fun i => ((hiff (u i)).mp (hu i)).1)
  · have h1 : finSum (F := F) m (fun i => (phiV (F := F) (cvSmul (lam i) (u i))).2) =
        finSum (F := F) m (fun i => vSmul ((phiF (lam i)).2 ⟨0, hn⟩) (phiV (F := F) (u i)).2) := by
      apply finSum_congr
      intro i
      rw [phiV_smul hn, hlam_gr i, grEmbedF_smul hn]
      rfl
    rw [h1]
    exact isFConvex_finSum hS1 m (fun i => (phiF (lam i)).2 ⟨0, hn⟩)
      (fun i => (phiV (F := F) (u i)).2) (fun i => (hlam_mem i).2 ⟨0, hn⟩) hsum1
      (fun i => ((hiff (u i)).mp (hu i)).2)

/-! ### `P`-Convex Functions, Epigraph Theorem, Sublevel Sets, and Jensen's Inequality -/

/-- A function `f : V_n(I) → F_n(I)` is `P`-convex on `S` if for all `u, v ∈ S` and `t ∈ [0, 1]_P`,
    `f(t u + (1 - t) v) ≤_P t f(u) + (1 - t) f(v)`. -/
def IsPConvexFn {n : Nat} (P : RingCone F n) (S : CyclicVec V n → Prop)
    (f : CyclicVec V n → CyclicRing F n) : Prop :=
  ∀ u v : CyclicVec V n, S u → S v → ∀ t : CyclicRing F n, unitInterval P t →
    coneLe P (f (cvAdd (F := F) (cvSmul t u) (cvSmul (crSub (crOne n) t) v)))
             (crAdd (crMul t (f u)) (crMul (crSub (crOne n) t) (f v)))

/-- The `P`-epigraph of `f` over `S` in `V_n(I) × F_n(I)`. -/
def epigraphP {n : Nat} (P : RingCone F n) (S : CyclicVec V n → Prop)
    (f : CyclicVec V n → CyclicRing F n) : CyclicVec V n × CyclicRing F n → Prop :=
  fun p => S p.1 ∧ coneLe P (f p.1) p.2

/-- Product-module `P`-convexity in `V_n(I) × F_n(I)`. -/
def IsPConvexProd {n : Nat} (P : RingCone F n)
    (E : CyclicVec V n × CyclicRing F n → Prop) : Prop :=
  ∀ p q : CyclicVec V n × CyclicRing F n, E p → E q →
    ∀ t : CyclicRing F n, unitInterval P t →
      E (cvAdd (F := F) (cvSmul t p.1) (cvSmul (crSub (crOne n) t) q.1),
         crAdd (crMul t p.2) (crMul (crSub (crOne n) t) q.2))

/-- Theorem 7 (Epigraph Characterization for ANY `RingCone P`):
For a `P`-convex domain `S`, a function `f : V_n(I) → F_n(I)` is `P`-convex on `S`
IF AND ONLY IF its `P`-epigraph `epi_P(f, S)` is `P`-convex in `V_n(I) × F_n(I)`. -/
theorem isPConvexFn_iff_epigraph {n : Nat} (hn : n ≥ 1) (P : RingCone F n)
    {S : CyclicVec V n → Prop} (hS : IsPConvex (F := F) P S)
    (f : CyclicVec V n → CyclicRing F n) :
    IsPConvexFn (F := F) P S f ↔ IsPConvexProd (F := F) P (epigraphP P S f) := by
  constructor
  · intro hf p q ⟨hpS, hpf⟩ ⟨hqS, hqf⟩ t ht
    refine ⟨hS p.1 q.1 hpS hqS t ht, ?_⟩
    have h1 := hf p.1 q.1 hpS hqS t ht
    have h2 : P.mem (crMul t (crSub p.2 (f p.1))) := P.mul_mem _ _ ht.1 hpf
    have h3 : P.mem (crMul (crSub (crOne n) t) (crSub q.2 (f q.1))) :=
      P.mul_mem _ _ ht.2 hqf
    have hsum := P.add_mem _ _ h1 (P.add_mem _ _ h2 h3)
    have hcalc : crAdd (crSub (crAdd (crMul t (f p.1)) (crMul (crSub (crOne n) t) (f q.1)))
                               (f (cvAdd (F := F) (cvSmul t p.1) (cvSmul (crSub (crOne n) t) q.1))))
                       (crAdd (crMul t (crSub p.2 (f p.1)))
                              (crMul (crSub (crOne n) t) (crSub q.2 (f q.1)))) =
                 crSub (crAdd (crMul t p.2) (crMul (crSub (crOne n) t) q.2))
                       (f (cvAdd (F := F) (cvSmul t p.1) (cvSmul (crSub (crOne n) t) q.1))) := by
      apply phiF_injective
      simp only [phiF_add, phiF_sub, phiF_mul hn]
      apply Prod.ext
      · unfold fSub
        rw [fLeft_distrib, fLeft_distrib, fMul_neg, fMul_neg]
        -- Cancel `t * f(p.1)` and `(1-t) * f(q.1)`
        let A := fMul (phiF t).1 (phiF (f p.1)).1
        let B := fMul (fSub (phiF (crOne n)).1 (phiF t).1) (phiF (f q.1)).1
        let C := (phiF (f (cvAdd (F := F) (cvSmul t p.1) (cvSmul (crSub (crOne n) t) q.1)))).1
        let D := fMul (phiF t).1 (phiF p.2).1
        let E := fMul (fSub (phiF (crOne n)).1 (phiF t).1) (phiF q.2).1
        have hstep : fAdd (fAdd (fAdd A B) (fNeg C)) (fAdd (fAdd D (fNeg A)) (fAdd E (fNeg B))) =
            fAdd (fAdd D E) (fNeg C) := by
          have h1 : fAdd (fAdd D (fNeg A)) (fAdd E (fNeg B)) =
              fAdd (fAdd D E) (fAdd (fNeg A) (fNeg B)) := by
            rw [fAdd_assoc, ← fAdd_assoc (fNeg A), fAdd_comm (fNeg A) E,
                fAdd_assoc E, ← fAdd_assoc D]
          rw [h1, fAdd_comm (fAdd A B) (fNeg C), fAdd_assoc (fNeg C),
              ← fAdd_assoc (fAdd A B), fAdd_comm (fAdd A B) (fAdd D E),
              fAdd_assoc (fAdd D E), ← fNeg_add A B, fAdd_right_neg, fAdd_zero, fAdd_comm]
        exact hstep
      · funext m
        have hdist1 : grMul (phiF t).2 (grSub (phiF p.2).2 (phiF (f p.1)).2) m =
            fAdd (grMul (phiF t).2 (phiF p.2).2 m) (fNeg (grMul (phiF t).2 (phiF (f p.1)).2 m)) := by
          unfold grSub; rw [grLeft_distrib]; simp only [grAdd]
          apply congrArg (fAdd _)
          unfold grMul grNeg
          rw [← fFinSum_neg]
          apply finSum_congr; intro j; exact fMul_neg _ _
        have hdist2 : grMul (grSub (phiF (crOne n)).2 (phiF t).2) (grSub (phiF q.2).2 (phiF (f q.1)).2) m =
            fAdd (grMul (grSub (phiF (crOne n)).2 (phiF t).2) (phiF q.2).2 m)
                 (fNeg (grMul (grSub (phiF (crOne n)).2 (phiF t).2) (phiF (f q.1)).2 m)) := by
          unfold grSub; rw [grLeft_distrib]; simp only [grAdd]
          apply congrArg (fAdd _)
          unfold grMul grNeg
          rw [← fFinSum_neg]
          apply finSum_congr; intro j; exact fMul_neg _ _
        change fAdd (fAdd (fAdd (grMul (phiF t).2 (phiF (f p.1)).2 m)
                                (grMul (grSub (phiF (crOne n)).2 (phiF t).2) (phiF (f q.1)).2 m))
                          (fNeg ((phiF (f (cvAdd (F := F) (cvSmul t p.1) (cvSmul (crSub (crOne n) t) q.1)))).2 m)))
                    (fAdd (grMul (phiF t).2 (grSub (phiF p.2).2 (phiF (f p.1)).2) m)
                          (grMul (grSub (phiF (crOne n)).2 (phiF t).2) (grSub (phiF q.2).2 (phiF (f q.1)).2) m)) =
               fAdd (fAdd (grMul (phiF t).2 (phiF p.2).2 m)
                          (grMul (grSub (phiF (crOne n)).2 (phiF t).2) (phiF q.2).2 m))
                    (fNeg ((phiF (f (cvAdd (F := F) (cvSmul t p.1) (cvSmul (crSub (crOne n) t) q.1)))).2 m))
        rw [hdist1, hdist2]
        let A := grMul (phiF t).2 (phiF (f p.1)).2 m
        let B := grMul (grSub (phiF (crOne n)).2 (phiF t).2) (phiF (f q.1)).2 m
        let C := (phiF (f (cvAdd (F := F) (cvSmul t p.1) (cvSmul (crSub (crOne n) t) q.1)))).2 m
        let D := grMul (phiF t).2 (phiF p.2).2 m
        let E := grMul (grSub (phiF (crOne n)).2 (phiF t).2) (phiF q.2).2 m
        have hstep : fAdd (fAdd (fAdd A B) (fNeg C)) (fAdd (fAdd D (fNeg A)) (fAdd E (fNeg B))) =
            fAdd (fAdd D E) (fNeg C) := by
          have h1 : fAdd (fAdd D (fNeg A)) (fAdd E (fNeg B)) =
              fAdd (fAdd D E) (fAdd (fNeg A) (fNeg B)) := by
            rw [fAdd_assoc, ← fAdd_assoc (fNeg A), fAdd_comm (fNeg A) E,
                fAdd_assoc E, ← fAdd_assoc D]
          rw [h1, fAdd_comm (fAdd A B) (fNeg C), fAdd_assoc (fNeg C),
              ← fAdd_assoc (fAdd A B), fAdd_comm (fAdd A B) (fAdd D E),
              fAdd_assoc (fAdd D E), ← fNeg_add A B, fAdd_right_neg, fAdd_zero, fAdd_comm]
        exact hstep
    rw [hcalc] at hsum
    exact hsum
  · intro hepi u v hu hv t ht
    have hpu : epigraphP P S f (u, f u) := ⟨hu, by
      unfold coneLe crSub; rw [crAdd_right_neg]; exact P.zero_mem⟩
    have hpv : epigraphP P S f (v, f v) := ⟨hv, by
      unfold coneLe crSub; rw [crAdd_right_neg]; exact P.zero_mem⟩
    exact (hepi (u, f u) (v, f v) hpu hpv t ht).2

/-- Theorem 8 (Sublevel Set Theorem for ANY `RingCone P`):
For any `P`-convex function `f` on a `P`-convex set `S` and any threshold `c ∈ F_n(I)`,
the sublevel set `{u ∈ S : f(u) ≤_P c}` is `P`-convex. -/
theorem isPConvex_sublevel {n : Nat} (hn : n ≥ 1) (P : RingCone F n)
    {S : CyclicVec V n → Prop} (hS : IsPConvex (F := F) P S)
    {f : CyclicVec V n → CyclicRing F n} (hf : IsPConvexFn (F := F) P S f)
    (c : CyclicRing F n) :
    IsPConvex (F := F) P (fun u => S u ∧ coneLe P (f u) c) := by
  intro u v ⟨huS, huc⟩ ⟨hvS, hvc⟩ t ht
  have hepi := (isPConvexFn_iff_epigraph hn P hS f).mp hf (u, c) (v, c) ⟨huS, huc⟩ ⟨hvS, hvc⟩ t ht
  have hc_eq : crAdd (crMul t c) (crMul (crSub (crOne n) t) c) = c := by
    rw [← crRight_distrib hn]
    have h1 : crAdd t (crSub (crOne n) t) = crOne n := by
      unfold crSub; rw [crAdd_comm t, crAdd_assoc, crAdd_left_neg, crAdd_zero]
    rw [h1, crOne_mul hn]
  rw [hc_eq] at hepi
  exact hepi

/-- Theorem 9 (Finite Jensen's Inequality for `P_cyc`-Convex Functions):
For any `P_cyc`-convex function `f` on a `P_cyc`-convex set `S` and any finite
`P_cyc`-convex combination `∑ λ_i u_i`, `f(∑ λ_i u_i) ≤_{P_cyc} ∑ λ_i f(u_i)`. -/
theorem jensen_cycCone {n : Nat} (hn : n ≥ 1)
    {S : CyclicVec V n → Prop} (hS : IsPConvex (F := F) (cycCone F hn) S)
    {f : CyclicVec V n → CyclicRing F n} (hf : IsPConvexFn (F := F) (cycCone F hn) S f)
    {m : Nat} (lam : Fin m → CyclicRing F n) (u : Fin m → CyclicVec V n)
    (hlam_mem : ∀ i, (cycCone F hn).mem (lam i))
    (hlam_sum : finSum (F := F) m lam = crOne n)
    (hu : ∀ i, S (u i)) :
    coneLe (cycCone F hn)
      (f (finSum (F := F) m (fun i => cvSmul (lam i) (u i))))
      (finSum (F := F) m (fun i => crMul (lam i) (f (u i)))) := by
  -- Proof via induction on `m` on the `P_cyc`-epigraph (which is `P_cyc`-convex by Theorem 7!)
  have hphi_sum := congrArg phiF hlam_sum
  rw [phiF_finSum, phiF_one hn] at hphi_sum
  have hsum0 : finSum (F := F) m (fun i => (phiF (lam i)).1) = fOne := congrArg Prod.fst hphi_sum
  have hsum_gr := congrArg Prod.snd hphi_sum
  have hlam_off : ∀ (i : Fin m) (k : Fin n), k.val ≠ 0 → (phiF (lam i)).2 k = fZero := by
    intro i k hk0
    have hk_sum : finSum (F := F) m (fun j => (phiF (lam j)).2 k) = fZero := by
      have h := congrFun hsum_gr k; simp only [grOne, hk0, ite_false] at h; exact h
    have hrest : fLe fZero (finSum (F := F) m (fun j => if j = i then fZero else (phiF (lam j)).2 k)) :=
      finSum_nonneg _ (fun j => by
        by_cases hj : j = i
        · simp [hj, fLe_refl]
        · simp [hj, (hlam_mem j).2 k])
    have hdecomp : fAdd ((phiF (lam i)).2 k)
        (finSum (F := F) m (fun j => if j = i then fZero else (phiF (lam j)).2 k)) = fZero := by
      have h1 : fAdd ((phiF (lam i)).2 k)
          (finSum (F := F) m (fun j => if j = i then fZero else (phiF (lam j)).2 k)) =
          finSum (F := F) m (fun j => (phiF (lam j)).2 k) := by
        rw [← fFinSum_single i ((phiF (lam i)).2 k), ← fFinSum_add]
        apply finSum_congr; intro j; by_cases hj : j = i <;> simp [hj, fAdd_zero, fZero_add]
      rw [h1, hk_sum]
    exact (fAdd_eq_zero_of_nonneg ((hlam_mem i).2 k) hrest hdecomp).1
  have hsum1 : finSum (F := F) m (fun i => (phiF (lam i)).2 ⟨0, hn⟩) = fOne := by
    have h := congrFun hsum_gr ⟨0, hn⟩; simp only [grOne, ite_true] at h; exact h
  have hlam_eq : ∀ i : Fin m, phiF (lam i) = ((phiF (lam i)).1, grEmbedF hn ((phiF (lam i)).2 ⟨0, hn⟩)) := by
    intro i
    apply Prod.ext
    · rfl
    · funext k; unfold grEmbedF
      by_cases hk0 : k.val = 0
      · have hfin : k = ⟨0, hn⟩ := Fin.ext hk0; simp [hfin]
      · simp [hk0, hlam_off i k hk0]
  -- Embed `V × F` into a `VecSpace` and apply `isPConvex_cycCone_finSum` to `epigraphP`!
  -- Even simpler: prove directly by induction on `m` using `IsPConvexProd`!
  suffices ∀ (k : Nat) (a0 a1 : Fin k → F) (p : Fin k → CyclicVec V n × CyclicRing F n),
      (∀ i, fLe fZero (a0 i)) → finSum (F := F) k a0 = fOne →
      (∀ i, fLe fZero (a1 i)) → finSum (F := F) k a1 = fOne →
      (∀ i, epigraphP (cycCone F hn) S f (p i)) →
      epigraphP (cycCone F hn) S f
        (finSum (F := F) k (fun i => cvSmul (phiFInv (a0 i, grEmbedF hn (a1 i))) (p i).1),
         finSum (F := F) k (fun i => crMul (phiFInv (a0 i, grEmbedF hn (a1 i))) (p i).2)) by
    have hres := this m (fun i => (phiF (lam i)).1) (fun i => (phiF (lam i)).2 ⟨0, hn⟩)
      (fun i => (u i, f (u i))) (fun i => (hlam_mem i).1) hsum0
      (fun i => (hlam_mem i).2 ⟨0, hn⟩) hsum1
      (fun i => ⟨hu i, by unfold coneLe crSub; rw [crAdd_right_neg]; exact (cycCone F hn).zero_mem⟩)
    have hrew_lam : ∀ i : Fin m, phiFInv ((phiF (lam i)).1, grEmbedF hn ((phiF (lam i)).2 ⟨0, hn⟩)) = lam i := by
      intro i; apply phiF_injective; rw [phiF_phiFInv, ← hlam_eq i]
    have hrew1 : finSum (F := F) m (fun i => cvSmul (phiFInv ((phiF (lam i)).1, grEmbedF hn ((phiF (lam i)).2 ⟨0, hn⟩))) (u i)) =
        finSum (F := F) m (fun i => cvSmul (lam i) (u i)) :=
      finSum_congr (fun i => by rw [hrew_lam i])
    have hrew2 : finSum (F := F) m (fun i => crMul (phiFInv ((phiF (lam i)).1, grEmbedF hn ((phiF (lam i)).2 ⟨0, hn⟩))) (f (u i))) =
        finSum (F := F) m (fun i => crMul (lam i) (f (u i))) :=
      finSum_congr (fun i => by rw [hrew_lam i])
    rw [hrew1, hrew2] at hres
    exact hres.2
  -- Prove the general `k`-fold epigraph closure by induction on `k`
  intro k
  have hepi := (isPConvexFn_iff_epigraph hn (cycCone F hn) hS f).mp hf
  -- Use `Prod` vector space for `CyclicVec V n × CyclicRing F n`? Even cleaner: direct induction on `k`!
  induction k with
  | zero =>
    intro _ _ _ _ h0 _ _ _
    exact False.elim (fZero_ne_one h0)
  | succ r ih =>
    intro a0 a1 p ha0 hsum0 ha1 hsum1 hp
    let last : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
    let a0' : Fin r → F := fun i => a0 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let a1' : Fin r → F := fun i => a1 ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    let p' : Fin r → CyclicVec V n × CyclicRing F n := fun i => p ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hsp0 : finSum (F := F) (r + 1) a0 = fAdd (finSum (F := F) r a0') (a0 last) := by
      unfold finSum; simp only [natSum, Nat.lt_succ_self, dite_true]; congr 1
      apply natSum_congr; intro i hi; have hi' : i < r + 1 := Nat.lt_succ_of_lt hi; simp [hi, hi', a0']
    have hsp1 : finSum (F := F) (r + 1) a1 = fAdd (finSum (F := F) r a1') (a1 last) := by
      unfold finSum; simp only [natSum, Nat.lt_succ_self, dite_true]; congr 1
      apply natSum_congr; intro i hi; have hi' : i < r + 1 := Nat.lt_succ_of_lt hi; simp [hi, hi', a1']
    have hspV : finSum (F := F) (r + 1) (fun i => cvSmul (phiFInv (a0 i, grEmbedF hn (a1 i))) (p i).1) =
        cvAdd (F := F) (finSum (F := F) r (fun i => cvSmul (phiFInv (a0' i, grEmbedF hn (a1' i))) (p' i).1))
          (cvSmul (phiFInv (a0 last, grEmbedF hn (a1 last))) (p last).1) := by
      unfold finSum; simp only [natSum, Nat.lt_succ_self, dite_true]; congr 1
      apply natSum_congr; intro i hi; have hi' : i < r + 1 := Nat.lt_succ_of_lt hi; simp [hi, hi', a0', a1', p']
    have hspR : finSum (F := F) (r + 1) (fun i => crMul (phiFInv (a0 i, grEmbedF hn (a1 i))) (p i).2) =
        crAdd (finSum (F := F) r (fun i => crMul (phiFInv (a0' i, grEmbedF hn (a1' i))) (p' i).2))
          (crMul (phiFInv (a0 last, grEmbedF hn (a1 last))) (p last).2) := by
      unfold finSum; simp only [natSum, Nat.lt_succ_self, dite_true]; congr 1
      apply natSum_congr; intro i hi; have hi' : i < r + 1 := Nat.lt_succ_of_lt hi; simp [hi, hi', a0', a1', p']
    rw [hsp0] at hsum0; rw [hsp1] at hsum1; rw [hspV, hspR]
    let s0 : F := finSum (F := F) r a0'
    let s1 : F := finSum (F := F) r a1'
    have hs0_nn : fLe fZero s0 := finSum_nonneg a0' (fun i => ha0 _)
    have hs1_nn : fLe fZero s1 := finSum_nonneg a1' (fun i => ha1 _)
    have hs0_le1 : fLe s0 fOne := by
      have h := fAdd_le_add_left s0 (ha0 last); rw [fAdd_zero, hsum0] at h; exact h
    have hs1_le1 : fLe s1 fOne := by
      have h := fAdd_le_add_left s1 (ha1 last); rw [fAdd_zero, hsum1] at h; exact h
    have hall0_of : ∀ (a : Fin r → F), (∀ i, fLe fZero (a i)) → finSum (F := F) r a = fZero →
        ∀ i, a i = fZero := by
      intro a ha hsz i
      have hrest : fLe fZero (finSum (F := F) r (fun j => if j = i then fZero else a j)) :=
        finSum_nonneg _ (fun j => by
          by_cases hj : j = i
          · simp [hj, fLe_refl]
          · simp [hj, ha j])
      have hdecomp : fAdd (a i) (finSum (F := F) r (fun j => if j = i then fZero else a j)) = fZero := by
        have h1 : fAdd (a i) (finSum (F := F) r (fun j => if j = i then fZero else a j)) = finSum (F := F) r a := by
          rw [← fFinSum_single i (a i), ← fFinSum_add]
          apply finSum_congr; intro j; by_cases hj : j = i <;> simp [hj, fAdd_zero, fZero_add]
        rw [h1, hsz]
      exact (fAdd_eq_zero_of_nonneg (ha i) hrest hdecomp).1
    by_cases hr0 : r = 0
    · subst hr0
      have hl0 : a0 last = fOne := by
        change fAdd fZero (a0 last) = fOne at hsum0; rw [fZero_add] at hsum0; exact hsum0
      have hl1 : a1 last = fOne := by
        change fAdd fZero (a1 last) = fOne at hsum1; rw [fZero_add] at hsum1; exact hsum1
      have h1 : phiFInv (a0 last, grEmbedF hn (a1 last)) = crOne n := by
        apply phiF_injective; rw [phiF_phiFInv, phiF_one hn, hl0, hl1]; rfl
      rw [h1]
      change epigraphP (cycCone F hn) S f
        (cvAdd (F := F) (cvZero (F := F) n) (cvSmul (crOne n) (p last).1),
         crAdd (crZero n) (crMul (crOne n) (p last).2))
      rw [cvZero_add, crZero_add, cvOne_smul hn, crOne_mul hn]
      exact hp last
    · have hrpos : r ≥ 1 := by omega
      classical
      let b0 : Fin r → F := if _ : s0 = fZero then (fun i => if i.val = 0 then fOne else fZero)
                            else (fun i => fMul (fInv s0) (a0' i))
      let b1 : Fin r → F := if _ : s1 = fZero then (fun i => if i.val = 0 then fOne else fZero)
                            else (fun i => fMul (fInv s1) (a1' i))
      have hb0_nn : ∀ i, fLe fZero (b0 i) := by
        intro i; dsimp only [b0]; split
        · dsimp only; split
          · exact fZero_le_one
          · exact fLe_refl _
        · exact fMul_nonneg _ _ (fInv_pos ⟨hs0_nn, fun h => ‹s0 ≠ fZero› h.symm⟩).1 (ha0 _)
      have hb1_nn : ∀ i, fLe fZero (b1 i) := by
        intro i; dsimp only [b1]; split
        · dsimp only; split
          · exact fZero_le_one
          · exact fLe_refl _
        · exact fMul_nonneg _ _ (fInv_pos ⟨hs1_nn, fun h => ‹s1 ≠ fZero› h.symm⟩).1 (ha1 _)
      have hb0_sum : finSum (F := F) r b0 = fOne := by
        dsimp only [b0]; split
        · rw [finSum_congr (g := fun i => if i = ⟨0, hrpos⟩ then (fOne : F) else fZero)]
          · exact fFinSum_single ⟨0, hrpos⟩ fOne
          · intro i; by_cases h0 : i.val = 0
            · have hf : i = ⟨0, hrpos⟩ := Fin.ext h0; simp [hf]
            · have hf : i ≠ ⟨0, hrpos⟩ := fun h => h0 (congrArg Fin.val h); simp [h0, hf]
        · rw [fFinSum_smul]
          rw [fMul_comm, fMul_inv_cancel s0 ‹s0 ≠ fZero›]
      have hb1_sum : finSum (F := F) r b1 = fOne := by
        dsimp only [b1]; split
        · rw [finSum_congr (g := fun i => if i = ⟨0, hrpos⟩ then (fOne : F) else fZero)]
          · exact fFinSum_single ⟨0, hrpos⟩ fOne
          · intro i; by_cases h0 : i.val = 0
            · have hf : i = ⟨0, hrpos⟩ := Fin.ext h0; simp [hf]
            · have hf : i ≠ ⟨0, hrpos⟩ := fun h => h0 (congrArg Fin.val h); simp [h0, hf]
        · rw [fFinSum_smul]
          rw [fMul_comm, fMul_inv_cancel s1 ‹s1 ≠ fZero›]
      have hprev := ih b0 b1 p' hb0_nn hb0_sum hb1_nn hb1_sum (fun i => hp _)
      let t : CyclicRing F n := phiFInv (s0, grEmbedF hn s1)
      have ht_mem : unitInterval (cycCone F hn) t :=
        (mem_unitInterval_cycCone hn t).mpr ⟨s0, s1, hs0_nn, hs0_le1, hs1_nn, hs1_le1, phiF_phiFInv _⟩
      have hcomb := hepi _ (p last) hprev (hp last) t ht_mem
      have h1mt : crSub (crOne n) t = phiFInv (a0 last, grEmbedF hn (a1 last)) := by
        apply phiF_injective
        rw [phiF_sub, phiF_one hn, phiF_phiFInv, phiF_phiFInv]
        apply Prod.ext
        · rw [← hsum0, fAdd_comm, fAdd_sub_cancel]
        · funext m; simp only [grSub, grAdd, grNeg, grOne, grEmbedF]
          by_cases hm0 : m.val = 0
          · simp only [hm0, ite_true]
            change fSub fOne s1 = a1 last
            rw [← hsum1, fAdd_comm, fAdd_sub_cancel]
          · simp [hm0, fNeg_zero, fZero_add]
      have hsc_lam : ∀ i : Fin r, crMul t (phiFInv (b0 i, grEmbedF hn (b1 i))) =
          phiFInv (a0' i, grEmbedF hn (a1' i)) := by
        intro i; apply phiF_injective
        rw [phiF_mul hn, phiF_phiFInv, phiF_phiFInv, phiF_phiFInv]
        apply Prod.ext
        · dsimp only [b0]; split
          · rename_i hs0z
            rw [hs0z, fZero_mul, hall0_of a0' (fun j => ha0 _) hs0z i]
          · rename_i hs0nz
            rw [← fMul_assoc, fMul_inv_cancel s0 hs0nz, fOne_mul]
        · funext m
          change grMul (grEmbedF hn s1) (grEmbedF hn (b1 i)) m = grEmbedF hn (a1' i) m
          have hgm : grMul (grEmbedF hn s1) (grEmbedF hn (b1 i)) m =
              grEmbedF hn (fMul s1 (b1 i)) m := by
            have h : grMul (grEmbedF hn s1) (grEmbedF hn (b1 i)) m =
                fMul s1 (grEmbedF hn (b1 i) m) :=
              congrFun (grEmbedF_smul (F := F) (V := F) hn s1 (grEmbedF hn (b1 i))) m
            rw [h]; dsimp only [grEmbedF]
            by_cases hm0 : m.val = 0
            · simp [hm0]
            · simp [hm0, fMul_zero]
          rw [hgm]
          have hsb1 : fMul s1 (b1 i) = a1' i := by
            dsimp only [b1]; split
            · rename_i hs1z
              rw [hs1z, fZero_mul, hall0_of a1' (fun j => ha1 _) hs1z i]
            · rename_i hs1nz
              rw [← fMul_assoc, fMul_inv_cancel s1 hs1nz, fOne_mul]
          rw [hsb1]
      have hrewV : cvSmul t (finSum (F := F) r (fun i => cvSmul (phiFInv (b0 i, grEmbedF hn (b1 i))) (p' i).1)) =
          finSum (F := F) r (fun i => cvSmul (phiFInv (a0' i, grEmbedF hn (a1' i))) (p' i).1) := by
        have hdist : ∀ (k : Nat) (g : Fin k → CyclicVec V n),
            cvSmul t (finSum (F := F) k g) = finSum (F := F) k (fun i => cvSmul t (g i)) := by
          intro k g
          unfold finSum
          suffices ∀ (j : Nat) (h : Nat → CyclicVec V n),
              cvSmul t (natSum (F := F) j h) = natSum (F := F) j (fun i => cvSmul t (h i)) by
            rw [this]
            apply natSum_congr; intro i hi; simp [hi]
          intro j h
          induction j with
          | zero =>
            change cvSmul t (cvZero (F := F) n) = cvZero (F := F) n
            apply phiV_injective (F := F)
            rw [phiV_smul hn, phiV_zero]
            apply Prod.ext
            · exact vSmul_zero _
            · funext m; simp only [gvSmul, gvZero, vSmul_zero]; exact finSum_zero (F := F) n
          | succ q ihq =>
            simp only [natSum]
            change cvSmul t (cvAdd (F := F) (natSum (F := F) q h) (h q)) =
              cvAdd (F := F) (natSum (F := F) q (fun i => cvSmul t (h i))) (cvSmul t (h q))
            rw [cvSmul_add hn, ihq]
        rw [hdist]
        apply finSum_congr; intro i; rw [← cvMul_smul hn, hsc_lam i]
      have hrewR : crMul t (finSum (F := F) r (fun i => crMul (phiFInv (b0 i, grEmbedF hn (b1 i))) (p' i).2)) =
          finSum (F := F) r (fun i => crMul (phiFInv (a0' i, grEmbedF hn (a1' i))) (p' i).2) := by
        have hdist : ∀ (k : Nat) (g : Fin k → CyclicRing F n),
            crMul t (finSum (F := F) k g) = finSum (F := F) k (fun i => crMul t (g i)) := by
          intro k g
          unfold finSum
          suffices ∀ (j : Nat) (h : Nat → CyclicRing F n),
              crMul t (natSum (F := F) j h) = natSum (F := F) j (fun i => crMul t (h i)) by
            rw [this]
            apply natSum_congr; intro i hi; simp [hi]
          intro j h
          induction j with
          | zero => exact crMul_zero hn t
          | succ q ihq =>
            simp only [natSum]
            change crMul t (crAdd (natSum (F := F) q h) (h q)) =
              crAdd (natSum (F := F) q (fun i => crMul t (h i))) (crMul t (h q))
            rw [crLeft_distrib hn, ihq]
        rw [hdist]
        apply finSum_congr; intro i; rw [← crMul_assoc hn, hsc_lam i]
      rw [h1mt, hrewV, hrewR] at hcomb
      exact hcomb

/-! ### Extreme Points Characterization for `P_cyc`-Convex Sets -/

/-- Classical extreme point of a subset `S ⊆ W`. -/
def IsFExtreme {W : Type w} [VecSpace F W] (S : W → Prop) (x : W) : Prop :=
  S x ∧ ∀ u v : W, S u → S v → ∀ t : F, fLt fZero t → fLt t fOne →
    x = vAdd (F := F) (vSmul t u) (vSmul (fSub fOne t) v) → u = x ∧ v = x

/-- Strictly interior scalars `(0, 1)_{P_cyc}`: `Phi_F(t) = (t0, t1 · δ_0)` with `0 < t0 < 1` and `0 < t1 < 1`. -/
def openUnitIntervalCyc {n : Nat} (hn : n ≥ 1) (t : CyclicRing F n) : Prop :=
  ∃ t0 t1 : F, fLt fZero t0 ∧ fLt t0 fOne ∧ fLt fZero t1 ∧ fLt t1 fOne ∧
    phiF t = (t0, grEmbedF hn t1)

/-- `P_cyc`-extreme point of a subset `S ⊆ V_n(I)`. -/
def IsPExtremeCyc {n : Nat} (hn : n ≥ 1) (S : CyclicVec V n → Prop) (x : CyclicVec V n) : Prop :=
  S x ∧ ∀ u v : CyclicVec V n, S u → S v → ∀ t : CyclicRing F n, openUnitIntervalCyc hn t →
    x = cvAdd (F := F) (cvSmul t u) (cvSmul (crSub (crOne n) t) v) → u = x ∧ v = x

/-- Theorem 10 (Extreme Points Product Characterization):
For a `P_cyc`-convex set `S = Phi_V⁻¹(S0 × S1)`,
`x ∈ ext_{P_cyc}(S)` IF AND ONLY IF `(Phi_V x).1 ∈ ext_F(S0)` and `(Phi_V x).2 ∈ ext_F(S1)`. -/
theorem isPExtreme_cycCone_iff {n : Nat} (hn : n ≥ 1) {S : CyclicVec V n → Prop}
    {S0 : V → Prop} {S1 : GroupVec V n → Prop}
    (hiff : ∀ u : CyclicVec V n, S u ↔ S0 (phiV (F := F) u).1 ∧ S1 (phiV (F := F) u).2)
    (x : CyclicVec V n) :
    IsPExtremeCyc (F := F) hn S x ↔
      IsFExtreme (F := F) S0 (phiV (F := F) x).1 ∧ IsFExtreme (F := F) S1 (phiV (F := F) x).2 := by
  -- Helper: `1/2 ∈ (0, 1)_F`
  have h2pos : fLt (fZero : F) (fOfNat 2) := fOfNat_pos (by omega)
  let half : F := fInv (fOfNat 2)
  have hhalf_pos : fLt fZero half := fInv_pos h2pos
  have hhalf_add : fAdd half half = fOne := by
    have h2eq : (fOfNat 2 : F) = fAdd fOne fOne := by
      change fAdd (fAdd fZero fOne) fOne = fAdd fOne fOne; rw [fZero_add]
    have h : fMul (fAdd fOne fOne) half = fOne := by
      rw [← h2eq]; exact fMul_inv_cancel (fOfNat 2 : F) (fOfNat_ne_zero (by omega))
    rw [fRight_distrib, fOne_mul] at h
    exact h
  have hhalf_lt1 : fLt half fOne := by
    refine ⟨?_, ?_⟩
    · have h := fAdd_le_add_left half hhalf_pos.1
      rw [fAdd_zero, hhalf_add] at h; exact h
    · intro heq
      rw [heq] at hhalf_add
      have h := fAdd_left_cancel (a := fOne) (b := fOne) (c := fZero) (by rw [hhalf_add, fAdd_zero])
      exact fZero_ne_one h.symm
  constructor
  · rintro ⟨hxS, hExt⟩
    have hx01 := (hiff x).mp hxS
    constructor
    · refine ⟨hx01.1, fun u0 v0 hu0 hv0 t ht0 ht1 hcomb => ?_⟩
      let u := phiVInv (F := F) (u0, (phiV (F := F) x).2)
      let v := phiVInv (F := F) (v0, (phiV (F := F) x).2)
      let tCyc := phiFInv (t, grEmbedF hn half)
      have huS : S u := (hiff u).mpr (by rw [phiV_phiVInv]; exact ⟨hu0, hx01.2⟩)
      have hvS : S v := (hiff v).mpr (by rw [phiV_phiVInv]; exact ⟨hv0, hx01.2⟩)
      have ht_open : openUnitIntervalCyc hn tCyc :=
        ⟨t, half, ht0, ht1, hhalf_pos, hhalf_lt1, phiF_phiFInv _⟩
      have hxeq : x = cvAdd (F := F) (cvSmul tCyc u) (cvSmul (crSub (crOne n) tCyc) v) := by
        apply phiV_injective (F := F)
        rw [phiV_add, phiV_smul hn, phiV_smul hn, phiF_sub, phiF_one hn, phiF_phiFInv,
            phiV_phiVInv, phiV_phiVInv]
        apply Prod.ext hcomb
        have hsub : grSub (grOne (F := F) hn) (grEmbedF hn half) = grEmbedF hn (fSub fOne half) := by
          funext m; simp only [grSub, grAdd, grNeg, grOne, grEmbedF, fSub]
          by_cases hm0 : m.val = 0
          · simp [hm0]
          · simp [hm0, fNeg_zero, fZero_add]
        rw [hsub, grEmbedF_smul hn, grEmbedF_smul hn]
        change (phiV (F := F) x).2 =
          vAdd (F := F) (vSmul half (phiV (F := F) x).2) (vSmul (fSub fOne half) (phiV (F := F) x).2)
        rw [← vAdd_smul, fAdd_comm, fSub_add_cancel, vOne_smul]
      rcases hExt u v huS hvS tCyc ht_open hxeq with ⟨hux, hvx⟩
      have h1 := congrArg (fun z => (phiV (F := F) z).1) hux
      have h2 := congrArg (fun z => (phiV (F := F) z).1) hvx
      rw [phiV_phiVInv] at h1 h2
      exact ⟨h1, h2⟩
    · refine ⟨hx01.2, fun u1 v1 hu1 hv1 t ht0 ht1 hcomb => ?_⟩
      let u := phiVInv (F := F) ((phiV (F := F) x).1, u1)
      let v := phiVInv (F := F) ((phiV (F := F) x).1, v1)
      let tCyc := phiFInv (half, grEmbedF hn t)
      have huS : S u := (hiff u).mpr (by rw [phiV_phiVInv]; exact ⟨hx01.1, hu1⟩)
      have hvS : S v := (hiff v).mpr (by rw [phiV_phiVInv]; exact ⟨hx01.1, hv1⟩)
      have ht_open : openUnitIntervalCyc hn tCyc :=
        ⟨half, t, hhalf_pos, hhalf_lt1, ht0, ht1, phiF_phiFInv _⟩
      have hxeq : x = cvAdd (F := F) (cvSmul tCyc u) (cvSmul (crSub (crOne n) tCyc) v) := by
        apply phiV_injective (F := F)
        rw [phiV_add, phiV_smul hn, phiV_smul hn, phiF_sub, phiF_one hn, phiF_phiFInv,
            phiV_phiVInv, phiV_phiVInv]
        apply Prod.ext
        · rw [← vAdd_smul, fAdd_comm, fSub_add_cancel, vOne_smul]
        · have hsub : grSub (grOne (F := F) hn) (grEmbedF hn t) = grEmbedF hn (fSub fOne t) := by
            funext m; simp only [grSub, grAdd, grNeg, grOne, grEmbedF, fSub]
            by_cases hm0 : m.val = 0
            · simp [hm0]
            · simp [hm0, fNeg_zero, fZero_add]
          rw [hsub, grEmbedF_smul hn, grEmbedF_smul hn]
          exact hcomb
      rcases hExt u v huS hvS tCyc ht_open hxeq with ⟨hux, hvx⟩
      have h1 := congrArg (fun z => (phiV (F := F) z).2) hux
      have h2 := congrArg (fun z => (phiV (F := F) z).2) hvx
      rw [phiV_phiVInv] at h1 h2
      exact ⟨h1, h2⟩
  · rintro ⟨⟨hx0, hExt0⟩, ⟨hx1, hExt1⟩⟩
    refine ⟨(hiff x).mpr ⟨hx0, hx1⟩, fun u v huS hvS t ht hxeq => ?_⟩
    rcases ht with ⟨t0, t1, ht0_0, ht0_1, ht1_0, ht1_1, hphi⟩
    have hu01 := (hiff u).mp huS
    have hv01 := (hiff v).mp hvS
    have hphiV := congrArg (phiV (F := F)) hxeq
    rw [phiV_add, phiV_smul hn, phiV_smul hn, phiF_sub, phiF_one hn, hphi] at hphiV
    have h1 := congrArg Prod.fst hphiV
    have h2 := congrArg Prod.snd hphiV
    have hsub : grSub (grOne (F := F) hn) (grEmbedF hn t1) = grEmbedF hn (fSub fOne t1) := by
      funext m; simp only [grSub, grAdd, grNeg, grOne, grEmbedF, fSub]
      by_cases hm0 : m.val = 0
      · simp [hm0]
      · simp [hm0, fNeg_zero, fZero_add]
    rw [hsub, grEmbedF_smul hn, grEmbedF_smul hn] at h2
    rcases hExt0 _ _ hu01.1 hv01.1 t0 ht0_0 ht0_1 h1 with ⟨hu0, hv0⟩
    rcases hExt1 _ _ hu01.2 hv01.2 t1 ht1_0 ht1_1 h2 with ⟨hu1, hv1⟩
    exact ⟨phiV_injective (F := F) (Prod.ext hu0 hu1),
           phiV_injective (F := F) (Prod.ext hv0 hv1)⟩

end ConvexityCalculus

/-! ## Section 6: Strict Hierarchy Separation & Master Resolution Theorem -/

section HierarchySeparation

variable {F : Type u} [OrderedField F] {V : Type v} [VecSpace F V]

/-- Theorem 11a (Strict Separation: Weak Convexity vs Strong `P_cyc`-Convexity):
For EVERY `n ≥ 1` and any nontrivial `V` (`∃ v0, v0 ≠ 0`), there exists a subset `S ⊆ V_n(I)`
that is weakly convex but NOT `P_cyc`-convex. -/
theorem weak_strictly_weaker_than_cycCone {n : Nat} (hn : n ≥ 1)
    (v0 : V) (hv0 : v0 ≠ vZero (F := F)) :
    ∃ S : CyclicVec V n → Prop,
      IsWeakConvex (F := F) S ∧ ¬ IsPConvex (F := F) (cycCone F hn) S := by
  -- The diagonal `S = { Phi_V⁻¹(a · v0, a · v0 · δ_0) : a ∈ F }`
  let S : CyclicVec V n → Prop := fun u =>
    ∃ a : F, phiV (F := F) u = (vSmul a v0, fun m => if m.val = 0 then vSmul a v0 else vZero (F := F))
  refine ⟨S, ?_, ?_⟩
  · rintro u v ⟨a, ha⟩ ⟨b, hb⟩ t _ _
    refine ⟨fAdd (fMul t a) (fMul (fSub fOne t) b), ?_⟩
    rw [phiV_add, phiV_smul hn, phiV_smul hn, phiF_embedF hn, phiF_embedF hn, ha, hb]
    apply Prod.ext
    · rw [vAdd_smul, vMul_smul, vMul_smul]
    · rw [grEmbedF_smul hn, grEmbedF_smul hn]
      funext m
      simp only [gvAdd, gvFSmul]
      by_cases hm0 : m.val = 0
      · simp only [hm0, ite_true]
        rw [vAdd_smul, vMul_smul, vMul_smul]
      · simp only [hm0, ite_false, vSmul_zero, vZero_add]
  · intro hCyc
    let u0 := cvZero (F := F) (V := V) n
    let u1 : CyclicVec V n := phiVInv (F := F) (v0, fun m => if m.val = 0 then v0 else vZero (F := F))
    have hu0 : S u0 := ⟨fZero, by
      rw [phiV_zero, vZero_smul]
      apply Prod.ext
      · rfl
      · funext m; simp [gvZero]⟩
    have hu1 : S u1 := ⟨fOne, by
      rw [phiV_phiVInv, vOne_smul]⟩
    let t := phiFInv (fOne, grZero (F := F) n)
    have ht_mem : unitInterval (cycCone F hn) t := by
      rw [mem_unitInterval_cycCone hn]
      refine ⟨fOne, fZero, fZero_le_one, fLe_refl fOne, fLe_refl fZero, fZero_le_one, ?_⟩
      rw [phiF_phiFInv]
      apply Prod.ext
      · rfl
      · funext m; simp [grZero, grEmbedF]
    rcases hCyc u1 u0 hu1 hu0 t ht_mem with ⟨a, ha⟩
    rw [phiV_add, phiV_smul hn, phiV_smul hn, phiF_sub, phiF_one hn, phiF_phiFInv,
        phiV_phiVInv, phiV_zero] at ha
    have h1 := congrArg Prod.fst ha
    have h2 := congrFun (congrArg Prod.snd ha) ⟨0, hn⟩
    simp only [vOne_smul, vSmul_zero, vAdd_zero] at h1
    have hgv0 : gvSmul (grZero (F := F) n) (fun m => if m.val = 0 then v0 else vZero (F := F)) ⟨0, hn⟩ =
        vZero (F := F) := by
      simp only [gvSmul, grZero, vZero_smul]; exact finSum_zero (F := F) n
    have hgv1 : gvSmul (grSub (grOne (F := F) hn) (grZero n)) (gvZero (F := F) (V := V) n) ⟨0, hn⟩ =
        (vZero (F := F) : V) := by
      unfold gvSmul gvZero
      rw [finSum_congr (F := F) (V := V) (fun _ => vSmul_zero (F := F) (V := V) _)]
      exact finSum_zero (F := F) (V := V) n
    simp only [gvAdd, ite_true] at h2
    rw [hgv0, hgv1, vZero_add] at h2
    rw [← h2] at h1
    exact hv0 h1

/-- Theorem 11b (Strict Separation: `P_cyc`-Convexity vs Spectral `P_spec`-Convexity):
For EVERY `n ≥ 2` and any nontrivial `V` (`∃ v0, v0 ≠ 0`), there exists a subset `S ⊆ V_n(I)`
that is `P_cyc`-convex but NOT `P_spec`-convex. -/
theorem cycCone_strictly_weaker_than_specCone {n : Nat} (hn2 : n ≥ 2)
    (v0 : V) (hv0 : v0 ≠ vZero (F := F)) :
    ∃ S : CyclicVec V n → Prop,
      IsPConvex (F := F) (cycCone F (by omega : n ≥ 1)) S ∧
      ¬ IsPConvex (F := F) (specCone F (by omega : n ≥ 1)) S := by
  have hn : n ≥ 1 := by omega
  -- Take `S = Phi_V⁻¹(V × { a · (v0 · δ_0) : a ∈ F })`: clearly a product of F-convex sets!
  let S1 : GroupVec V n → Prop := fun w =>
    ∃ a : F, w = fun m => if m.val = 0 then vSmul a v0 else vZero (F := F)
  let S : CyclicVec V n → Prop := fun u => S1 (phiV (F := F) u).2
  refine ⟨S, ?_, ?_⟩
  · rw [isPConvex_cycCone_iff hn]
    refine ⟨fun _ => True, S1, fun _ _ _ _ _ _ _ => trivial, ?_, fun _ => by simp [S]⟩
    rintro w1 w2 ⟨a, rfl⟩ ⟨b, rfl⟩ t _ _
    refine ⟨fAdd (fMul t a) (fMul (fSub fOne t) b), ?_⟩
    funext m
    change vAdd (F := F) (vSmul t (if m.val = 0 then vSmul a v0 else vZero (F := F)))
                         (vSmul (fSub fOne t) (if m.val = 0 then vSmul b v0 else vZero (F := F))) = _
    by_cases hm0 : m.val = 0
    · simp only [hm0, ite_true]; rw [vAdd_smul, vMul_smul, vMul_smul]
    · simp only [hm0, ite_false, vSmul_zero, vZero_add]
  · intro hSpec
    let u0 := cvZero (F := F) (V := V) n
    let u1 : CyclicVec V n := phiVInv (F := F) (vZero (F := F), fun m => if m.val = 0 then v0 else vZero (F := F))
    have hu0 : S u0 := ⟨fZero, by rw [phiV_zero]; funext m; simp [gvZero, vZero_smul]⟩
    have hu1 : S u1 := ⟨fOne, by rw [phiV_phiVInv]; funext m; simp [vOne_smul]⟩
    let t := phiFInv (fZero, grTrivIdemp (F := F) hn)
    have ht_mem : unitInterval (specCone F hn) t := by
      constructor
      · refine ⟨fZero, fOne, fZero, fLe_refl _, fZero_le_one, fLe_refl _, ?_⟩
        rw [phiF_phiFInv]
        apply Prod.ext
        · rfl
        · funext m; simp [grAdd, gvFSmul, vOne_smul, vZero_smul]; exact (fAdd_zero _).symm
      · refine ⟨fOne, fZero, fOne, fZero_le_one, fLe_refl _, fZero_le_one, ?_⟩
        rw [phiF_sub, phiF_one hn, phiF_phiFInv]
        apply Prod.ext
        · change fSub fOne fZero = fOne; unfold fSub; rw [fNeg_zero, fAdd_zero]
        · funext m
          simp only [grAdd, gvFSmul, grPerpIdemp]
          change grSub (grOne hn) (grTrivIdemp hn) m =
            fAdd (fMul fZero (grTrivIdemp hn m)) (fMul fOne (grSub (grOne hn) (grTrivIdemp hn) m))
          rw [fZero_mul, fOne_mul, fZero_add]
    rcases hSpec u1 u0 hu1 hu0 t ht_mem with ⟨a, ha⟩
    rw [phiV_add, phiV_smul hn, phiV_smul hn, phiF_sub, phiF_one hn, phiF_phiFInv,
        phiV_phiVInv, phiV_zero] at ha
    have hm1 := congrFun ha ⟨1, by omega⟩
    simp only [gvAdd] at hm1
    have hgv0 : gvSmul (grSub (grOne (F := F) hn) (grTrivIdemp hn)) (gvZero (F := F) (V := V) n) ⟨1, by omega⟩ =
        (vZero (F := F) : V) := by
      unfold gvSmul gvZero
      rw [finSum_congr (F := F) (V := V) (fun _ => vSmul_zero (F := F) (V := V) _)]
      exact finSum_zero (F := F) (V := V) n
    have hgv1 : gvSmul (grTrivIdemp (F := F) hn)
        (fun m => if m.val = 0 then v0 else vZero (F := F)) ⟨1, by omega⟩ =
        vSmul (fInv (fOfNat n : F)) v0 := by
      unfold gvSmul grTrivIdemp
      rw [finSum_congr (g := fun j => if j = ⟨1, by omega⟩ then vSmul (fInv (fOfNat n : F)) v0 else vZero (F := F))]
      · exact finSum_single ⟨1, by omega⟩ _
      · intro j
        by_cases hj1 : j = ⟨1, by omega⟩
        · subst hj1; rw [finSub_self hn]; simp
        · have hne : (finSub ⟨1, by omega⟩ j).val ≠ 0 := by
            intro h0
            have hfin : finSub ⟨1, by omega⟩ j = ⟨0, hn⟩ := Fin.ext h0
            have h1 := finSub_add_cancel ⟨1, by omega⟩ j
            rw [hfin] at h1
            have hj : finAdd ⟨0, hn⟩ j = j := by
              apply Fin.ext; simp [finAdd, Nat.mod_eq_of_lt j.isLt]
            rw [hj] at h1
            exact hj1 h1
          simp [hj1, hne, vSmul_zero]
    rw [hgv0, hgv1, vAdd_zero] at hm1
    exact hv0 (vSmul_eq_zero (fun h => (fInv_pos (fOfNat_pos hn)).2 h.symm) hm1)

/-- Master Resolution Theorem for Open Problem 33 (Basheer-Ahmad-Ali, 2022):
Combines the order-theoretic obstructions, the sharp square-positive cone dichotomy,
the canonical `P_cyc` and `P_spec` convexity frameworks, the product-factorization
structure theorem, and the strict hierarchy separation for all `n ≥ 1`. -/
theorem open_problem_33_resolution {n : Nat} (hn : n ≥ 1) :
    (∀ P : RingCone F n, ¬ IsTotalCone P) ∧
    ((∃ P : RingCone F n, IsSquarePos P) ↔ (n = 1 ∨ n = 2)) ∧
    (∀ S : CyclicVec V n → Prop,
      IsPConvex (F := F) (cycCone F hn) S ↔
        ∃ (S0 : V → Prop) (S1 : GroupVec V n → Prop),
          IsFConvex (F := F) S0 ∧ IsFConvex (F := F) S1 ∧
          ∀ u : CyclicVec V n, S u ↔ S0 (phiV (F := F) u).1 ∧ S1 (phiV (F := F) u).2) ∧
    (∀ S : CyclicVec V n → Prop,
      IsPConvex (F := F) (specCone F hn) S → IsPConvex (F := F) (cycCone F hn) S) ∧
    (∀ S : CyclicVec V n → Prop,
      IsPConvex (F := F) (cycCone F hn) S → IsWeakConvex (F := F) S) :=
  ⟨fun P => no_total_ringCone hn P,
   sqPos_ringCone_dichotomy hn,
   fun S => isPConvex_cycCone_iff hn S,
   fun _ hS => isPConvex_specCone_imp_cycCone hn hS,
   fun _ hS => isPConvex_imp_isWeakConvex (cycCone F hn) hS⟩

end HierarchySeparation

end CyclicRefinedNeutrosophicConvexity


