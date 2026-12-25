/-
  Question 6 (arXiv:2610.22248, Kaygorodov--Martín González--Viruel):
  "Find generators and relations, the Krull dimension and the nilradical of
   the Grothendieck ring of non-degenerate evolution k-algebras, decide
   whether it is Noetherian, and describe all its zero-divisors and its
   dependence on k."

  Resolution of the Noetherianity subquestion:
  Over EVERY field K (arbitrary characteristic, finite or infinite),
  the Grothendieck ring K0(K) of finite-dimensional non-degenerate
  evolution K-algebras is NOT Noetherian.

  Method:
  1. Direct Summand Partition Theorem: every direct-sum decomposition of a
     finite-dimensional non-degenerate evolution algebra partitions any
     natural basis into unions of connected components of its digraph.
     Hence indecomposable summands are uniquely determined up to isomorphism.
  2. For each d >= 3, define the perfect connected d-dimensional evolution
     algebra P_d: u_0^2 = u_0 + u_1, u_k^2 = u_{k+1} (1 <= k < d-1),
     u_{d-1}^2 = u_0. By unique natural basis of P_d and a 4-case digraph
     obstruction at the self-loop vertex, P_d is never isomorphic to any
     direct summand of A ⊗ B when A, B are connected with dim >= 2.
  3. Lifting the multiplicity of the unit algebra I_1 yields a ring
     homomorphism eps : K0(K) -> Int, and lifting the multiplicity of P_d
     yields an additive point derivation phi_d : K0(K) -> Int at eps:
       phi_d(x * y) = eps(x) * phi_d(y) + phi_d(x) * eps(y),
     with eps([P_m]) = 0 and phi_d([P_m]) = delta_{d, m}.
  4. Consequently, the ideals I_k = ([P_3], ..., [P_{k+2}]) form a strictly
     ascending chain I_1 ⊊ I_2 ⊊ ... in K0(K), and ker(eps) is not finitely
     generated. Thus K0(K) is not Noetherian.
-/

set_option autoImplicit false

universe u

namespace GrothendieckNotNoetherian

private theorem itePos {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : c) :
    (if c then a else b) = a := by simp only [h, ite_true]

private theorem iteNeg {c : Prop} [Decidable c] {α : Sort _} {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp only [h, ite_false]

private theorem ditePos {c : Prop} [Decidable c] {α : Sort _} {t : c → α} {e : ¬ c → α} (h : c) :
    (if hc : c then t hc else e hc) = t h := by simp only [h, dite_true]

private theorem diteNeg {c : Prop} [Decidable c] {α : Sort _} {t : c → α} {e : ¬ c → α} (h : ¬ c) :
    (if hc : c then t hc else e hc) = e h := by simp only [h, dite_false]

/-! ## Section 1: Abstract Fields and Finite Sums -/

class EvoField (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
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

section FieldLemmas

variable {K : Type u} [EvoField K]

abbrev fZero : K := EvoField.zero
abbrev fOne : K := EvoField.one
abbrev fAdd : K → K → K := EvoField.add
abbrev fNeg : K → K := EvoField.neg
abbrev fMul : K → K → K := EvoField.mul
abbrev fInv : K → K := EvoField.inv
def fSub (a b : K) : K := fAdd a (fNeg b)

theorem fAdd_assoc (a b c : K) : fAdd (fAdd a b) c = fAdd a (fAdd b c) := EvoField.add_assoc a b c
theorem fAdd_comm (a b : K) : fAdd a b = fAdd b a := EvoField.add_comm a b
theorem fZero_add (a : K) : fAdd fZero a = a := EvoField.zero_add a
theorem fAdd_left_neg (a : K) : fAdd (fNeg a) a = fZero := EvoField.add_left_neg a
theorem fMul_assoc (a b c : K) : fMul (fMul a b) c = fMul a (fMul b c) := EvoField.mul_assoc a b c
theorem fMul_comm (a b : K) : fMul a b = fMul b a := EvoField.mul_comm a b
theorem fOne_mul (a : K) : fMul fOne a = a := EvoField.one_mul a
theorem fLeft_distrib (a b c : K) : fMul a (fAdd b c) = fAdd (fMul a b) (fMul a c) := EvoField.left_distrib a b c
theorem fZero_ne_one : (fZero : K) ≠ fOne := EvoField.zero_ne_one
theorem fMul_inv_cancel (a : K) (ha : a ≠ fZero) : fMul a (fInv a) = fOne := EvoField.mul_inv_cancel a ha

theorem fAdd_zero (a : K) : fAdd a fZero = a := by
  rw [fAdd_comm, fZero_add]

theorem fAdd_right_neg (a : K) : fAdd a (fNeg a) = fZero := by
  rw [fAdd_comm, fAdd_left_neg]

theorem fMul_one (a : K) : fMul a fOne = a := by
  rw [fMul_comm, fOne_mul]

theorem fRight_distrib (a b c : K) : fMul (fAdd a b) c = fAdd (fMul a c) (fMul b c) := by
  rw [fMul_comm, fLeft_distrib, fMul_comm c a, fMul_comm c b]

theorem fAdd_left_cancel {a b c : K} (h : fAdd a b = fAdd a c) : b = c := by
  have h1 : fAdd (fNeg a) (fAdd a b) = fAdd (fNeg a) (fAdd a c) := congrArg (fAdd (fNeg a)) h
  rw [← fAdd_assoc, ← fAdd_assoc, fAdd_left_neg,
      fZero_add, fZero_add] at h1
  exact h1

theorem fAdd_right_cancel {a b c : K} (h : fAdd a c = fAdd b c) : a = b := by
  rw [fAdd_comm a c, fAdd_comm b c] at h
  exact fAdd_left_cancel h

theorem fMul_zero (a : K) : fMul a fZero = fZero := by
  have h : fAdd (fMul a fZero) (fMul a fZero) = fAdd (fMul a fZero) fZero := by
    rw [← fLeft_distrib, fZero_add, fAdd_zero]
  exact fAdd_left_cancel h

theorem fZero_mul (a : K) : fMul fZero a = fZero := by
  rw [fMul_comm, fMul_zero]

theorem fNeg_eq_of_add_eq_zero {a b : K} (h : fAdd a b = fZero) : b = fNeg a := by
  have h1 : fAdd a b = fAdd a (fNeg a) := by rw [h, fAdd_right_neg]
  exact fAdd_left_cancel h1

theorem fNeg_zero : fNeg (fZero : K) = fZero :=
  (fNeg_eq_of_add_eq_zero (fZero_add fZero)).symm

theorem fNeg_neg (a : K) : fNeg (fNeg a) = a :=
  (fNeg_eq_of_add_eq_zero (fAdd_left_neg a)).symm

theorem fNeg_add (a b : K) : fNeg (fAdd a b) = fAdd (fNeg a) (fNeg b) := by
  apply Eq.symm
  apply fNeg_eq_of_add_eq_zero
  rw [fAdd_assoc, ← fAdd_assoc b (fNeg a), fAdd_comm b (fNeg a),
      fAdd_assoc (fNeg a) b (fNeg b), fAdd_right_neg, fAdd_zero, fAdd_right_neg]

theorem fMul_neg (a b : K) : fMul a (fNeg b) = fNeg (fMul a b) := by
  apply fNeg_eq_of_add_eq_zero
  rw [← fLeft_distrib, fAdd_right_neg, fMul_zero]

theorem fNeg_mul (a b : K) : fMul (fNeg a) b = fNeg (fMul a b) := by
  rw [fMul_comm, fMul_neg, fMul_comm]

theorem fInv_mul_cancel {a : K} (ha : a ≠ fZero) : fMul (fInv a) a = fOne := by
  rw [fMul_comm, fMul_inv_cancel a ha]

theorem fMul_eq_zero {a b : K} (h : fMul a b = fZero) : a = fZero ∨ b = fZero := by
  by_cases ha : a = fZero
  · exact Or.inl ha
  · right
    have h1 : fMul (fInv a) (fMul a b) = fMul (fInv a) fZero := congrArg (fMul (fInv a)) h
    rw [← fMul_assoc, fInv_mul_cancel ha, fOne_mul, fMul_zero] at h1
    exact h1

theorem fMul_ne_zero {a b : K} (ha : a ≠ fZero) (hb : b ≠ fZero) : fMul a b ≠ fZero := by
  intro h
  cases fMul_eq_zero h with
  | inl h1 => exact ha h1
  | inr h2 => exact hb h2

theorem fInv_ne_zero {a : K} (ha : a ≠ fZero) : fInv a ≠ fZero := by
  intro h
  have h1 := fMul_inv_cancel a ha
  rw [h, fMul_zero] at h1
  exact fZero_ne_one h1

theorem fSub_self (a : K) : fSub a a = fZero := fAdd_right_neg a

theorem fSub_eq_zero {a b : K} (h : fSub a b = fZero) : a = b := by
  have h1 : fAdd (fSub a b) b = fAdd fZero b := congrArg (fun x => fAdd x b) h
  unfold fSub at h1
  rw [fAdd_assoc, fAdd_left_neg, fAdd_zero, fZero_add] at h1
  exact h1

/-! ### Finite Sums over `Fin n` -/

def finSum : {n : Nat} → (Fin n → K) → K
  | 0, _ => fZero
  | n + 1, f => fAdd (finSum (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

theorem finSum_zero : {n : Nat} → finSum (fun _ : Fin n => (fZero : K)) = fZero
  | 0 => rfl
  | n + 1 => by
    simp only [finSum]
    rw [finSum_zero, fZero_add]

theorem finSum_congr : {n : Nat} → {f g : Fin n → K} →
    (∀ i, f i = g i) → finSum f = finSum g
  | 0, _, _, _ => rfl
  | n + 1, f, g, h => by
    simp only [finSum]
    rw [finSum_congr (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_add : {n : Nat} → (f g : Fin n → K) →
    finSum (fun i => fAdd (f i) (g i)) = fAdd (finSum f) (finSum g)
  | 0, _, _ => by simp only [finSum, fZero_add]
  | n + 1, f, g => by
    simp only [finSum]
    rw [finSum_add (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [fAdd_assoc, fAdd_assoc]
    congr 1
    rw [← fAdd_assoc, fAdd_comm (finSum fun i => g i.castSucc),
        fAdd_assoc]

theorem finSum_mul_left : {n : Nat} → (c : K) → (f : Fin n → K) →
    finSum (fun i => fMul c (f i)) = fMul c (finSum f)
  | 0, c, _ => by simp only [finSum, fMul_zero]
  | n + 1, c, f => by
    simp only [finSum]
    rw [finSum_mul_left c (fun i => f i.castSucc), fLeft_distrib]

theorem finSum_mul_right : {n : Nat} → (f : Fin n → K) → (c : K) →
    finSum (fun i => fMul (f i) c) = fMul (finSum f) c := by
  intro n f c
  have h1 : finSum (fun i => fMul (f i) c) = finSum (fun i => fMul c (f i)) :=
    finSum_congr (fun i => fMul_comm (f i) c)
  rw [h1, finSum_mul_left, fMul_comm]

theorem finSum_neg : {n : Nat} → (f : Fin n → K) →
    finSum (fun i => fNeg (f i)) = fNeg (finSum f)
  | 0, _ => by simp only [finSum, fNeg_zero]
  | n + 1, f => by
    simp only [finSum]
    rw [finSum_neg (fun i => f i.castSucc), fNeg_add]

theorem finSum_single : {n : Nat} → (i : Fin n) → (c : K) →
    finSum (fun j : Fin n => if j = i then c else fZero) = c
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, c => by
    simp only [finSum]
    by_cases h : i = Fin.last n
    · subst h
      have h0 : finSum (fun j : Fin n => if j.castSucc = Fin.last n then c else fZero) = fZero := by
        have hc : finSum (fun j : Fin n => if j.castSucc = Fin.last n then c else fZero) =
            finSum (fun _ : Fin n => (fZero : K)) := by
          apply finSum_congr; intro j
          have hne : j.castSucc ≠ Fin.last n := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_last] at hv
            omega
          simp [hne]
        rw [hc]; exact finSum_zero
      simp [h0, fZero_add]
    · have hi : i.val < n := by
        have hlt := i.isLt
        have hne : i.val ≠ n := fun hv => h (Fin.ext hv)
        omega
      let i' : Fin n := ⟨i.val, hi⟩
      have hi' : i'.castSucc = i := Fin.ext rfl
      have hne_last : Fin.last n ≠ i := fun heq => h heq.symm
      rw [ite_eq_right_iff.mpr (fun heq => absurd heq hne_last), fAdd_zero]
      have hcongr : finSum (fun j : Fin n => if j.castSucc = i then c else fZero) =
          finSum (fun j : Fin n => if j = i' then c else fZero) := by
        apply finSum_congr
        intro j
        have heqv : (j.castSucc = i) ↔ (j = i') := by
          constructor
          · intro heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro heq; subst heq; exact hi'
        by_cases hj : j = i'
        · subst hj; simp [hi']
        · have h1 : j.castSucc ≠ i := fun h' => hj (heqv.mp h'); simp [hj, h1]
      rw [hcongr, finSum_single i' c]

theorem finSum_comm : {m n : Nat} → (f : Fin m → Fin n → K) →
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j))
  | 0, n, _ => by
    simp only [finSum]
    rw [finSum_zero]
  | m + 1, n, f => by
    simp only [finSum]
    rw [finSum_comm (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_add_split : {m n : Nat} → (f : Fin (m + n) → K) →
    finSum f = fAdd (finSum (fun i : Fin m => f ⟨i.val, by omega⟩))
                    (finSum (fun j : Fin n => f ⟨m + j.val, by omega⟩))
  | m, 0, f => by
    simp only [finSum, fAdd_zero]
    exact finSum_congr (fun i => rfl)
  | m, n + 1, f => by
    have hrec := finSum_add_split (m := m) (n := n) (fun k : Fin (m + n) => f k.castSucc)
    change fAdd (finSum (fun k : Fin (m + n) => f k.castSucc)) (f (Fin.last (m + n))) = _
    rw [hrec, fAdd_assoc]
    simp only [finSum]
    rfl

/-- Removing a single index from a finite sum. -/
theorem finSum_eq_single_add_rest : {n : Nat} → (i : Fin n) → (f : Fin n → K) →
    finSum f = fAdd (f i) (finSum (fun j : Fin n => if j = i then fZero else f j)) := by
  intro n i f
  have h1 : finSum f = finSum (fun j : Fin n =>
      fAdd (if j = i then f i else fZero) (if j = i then fZero else f j)) := by
    apply finSum_congr
    intro j
    by_cases hj : j = i
    · subst hj; simp [fAdd_zero]
    · simp [hj, fZero_add]
  rw [h1, finSum_add, finSum_single]

/-- Reindexing a finite sum along a bijection `Fin m ≃ Fin n`. -/
theorem finSum_bij : {m n : Nat} → (e : Fin m → Fin n) → (eInv : Fin n → Fin m) →
    (∀ i, eInv (e i) = i) → (∀ j, e (eInv j) = j) →
    (f : Fin n → K) → finSum (fun i => f (e i)) = finSum f := by
  intro m n e eInv hL hR f
  have h1 : ∀ k : Nat, ∀ g : Fin k → Fin n,
      (∀ i₁ i₂, g i₁ = g i₂ → i₁ = i₂) →
      finSum (fun i : Fin k => f (g i)) =
        finSum (fun j : Fin n => if ∃ i : Fin k, g i = j then f j else fZero) := by
    intro k
    induction k with
    | zero =>
      intro g _
      simp only [finSum]
      symm
      have hc : finSum (fun j : Fin n => if ∃ i : Fin 0, g i = j then f j else fZero) =
          finSum (fun _ : Fin n => (fZero : K)) := by
        apply finSum_congr; intro j
        have : ¬ ∃ i : Fin 0, g i = j := fun ⟨i, _⟩ => Fin.elim0 i
        simp [this]
      rw [hc]; exact finSum_zero
    | succ k ih =>
      intro g hginj
      simp only [finSum]
      have hginj' : ∀ i₁ i₂ : Fin k, g i₁.castSucc = g i₂.castSucc → i₁ = i₂ := by
        intro i₁ i₂ heq
        have h := hginj i₁.castSucc i₂.castSucc heq
        exact Fin.ext (by simpa using congrArg Fin.val h)
      rw [ih (fun i => g i.castSucc) hginj']
      have hdisj : ∀ j : Fin n,
          (if ∃ i : Fin (k + 1), g i = j then f j else fZero) =
          fAdd (if ∃ i : Fin k, g i.castSucc = j then f j else fZero)
               (if j = g (Fin.last k) then f (g (Fin.last k)) else fZero) := by
        intro j
        by_cases hj : j = g (Fin.last k)
        · subst hj
          have hno : ¬ ∃ i : Fin k, g i.castSucc = g (Fin.last k) := by
            rintro ⟨i, hi⟩
            have := hginj i.castSucc (Fin.last k) hi
            have hv := congrArg Fin.val this
            simp only [Fin.val_castSucc, Fin.val_last] at hv
            omega
          have hyes : ∃ i : Fin (k + 1), g i = g (Fin.last k) := ⟨Fin.last k, rfl⟩
          simp [hyes, hno, fZero_add]
        · have heqv : (∃ i : Fin (k + 1), g i = j) ↔ (∃ i : Fin k, g i.castSucc = j) := by
            constructor
            · rintro ⟨i, hi⟩
              by_cases hlast : i = Fin.last k
              · subst hlast; exact absurd hi.symm hj
              · have hlt : i.val < k := by
                  have := i.isLt
                  have hne : i.val ≠ k := fun hv => hlast (Fin.ext hv)
                  omega
                exact ⟨⟨i.val, hlt⟩, hi⟩
            · rintro ⟨i, hi⟩; exact ⟨i.castSucc, hi⟩
          by_cases hex : ∃ i : Fin k, g i.castSucc = j
          · have h1 := heqv.mpr hex; simp [hj, hex, h1, fAdd_zero]
          · have h1 : ¬ ∃ i : Fin (k + 1), g i = j := fun h' => hex (heqv.mp h')
            simp [hj, hex, h1, fAdd_zero]
      rw [finSum_congr hdisj, finSum_add, finSum_single]
  have heinj : ∀ i₁ i₂, e i₁ = e i₂ → i₁ = i₂ := by
    intro i₁ i₂ heq
    have := congrArg eInv heq
    rw [hL, hL] at this
    exact this
  rw [h1 m e heinj]
  apply finSum_congr
  intro j
  have hex : ∃ i : Fin m, e i = j := ⟨eInv j, hR j⟩
  simp [hex]

/-! ## Section 2: Vector Spaces, Linear Independence, and Dimension Invariance -/

def vecZero (n : Nat) : Fin n → K := fun _ => fZero
def vecAdd {n : Nat} (u v : Fin n → K) : Fin n → K := fun j => fAdd (u j) (v j)
def vecSmul {n : Nat} (c : K) (u : Fin n → K) : Fin n → K := fun j => fMul c (u j)
def basisVec {n : Nat} (i : Fin n) : Fin n → K := fun j => if j = i then fOne else fZero

def linComb {m n : Nat} (c : Fin m → K) (v : Fin m → Fin n → K) : Fin n → K :=
  fun j => finSum (fun i => fMul (c i) (v i j))

def LinearIndependent {m n : Nat} (v : Fin m → Fin n → K) : Prop :=
  ∀ c : Fin m → K, (∀ j : Fin n, finSum (fun i : Fin m => fMul (c i) (v i j)) = fZero) →
    ∀ i : Fin m, c i = fZero

theorem vec_eq_linComb_basis {n : Nat} (u : Fin n → K) :
    ∀ j : Fin n, u j = finSum (fun i : Fin n => fMul (u i) (basisVec i j)) := by
  intro j
  have h1 : finSum (fun i : Fin n => fMul (u i) (basisVec i j)) =
      finSum (fun i : Fin n => if i = j then u j else fZero) := by
    apply finSum_congr
    intro i
    unfold basisVec
    by_cases h : i = j
    · subst h; rw [itePos rfl, itePos rfl, fMul_one]
    · have h' : j ≠ i := fun heq => h heq.symm
      rw [iteNeg h', iteNeg h, fMul_zero]
  rw [h1, finSum_single]

/-- Steinitz bound: `m` linearly independent vectors in `K^n` satisfy `m ≤ n`. -/
theorem linIndep_le_dim : {n m : Nat} → (v : Fin m → Fin n → K) →
    LinearIndependent v → m ≤ n
  | 0, 0, _, _ => Nat.le_refl 0
  | 0, m + 1, v, hli => by
    exfalso
    have hc : ∀ j : Fin 0, finSum (fun i : Fin (m + 1) => fMul fOne (v i j)) = fZero :=
      fun j => Fin.elim0 j
    have h0 := hli (fun _ => fOne) hc ⟨0, Nat.zero_lt_succ m⟩
    exact fZero_ne_one h0.symm
  | n + 1, 0, _, _ => Nat.zero_le (n + 1)
  | n + 1, m + 1, v, hli => by
    by_cases hall : ∀ i : Fin (m + 1), v i (Fin.last n) = fZero
    · -- All vectors have 0 in the last coordinate: project to Fin n
      let v' : Fin (m + 1) → Fin n → K := fun i j => v i j.castSucc
      have hli' : LinearIndependent v' := by
        intro c hc
        apply hli c
        intro j
        by_cases hlast : j = Fin.last n
        · subst hlast
          rw [finSum_congr (fun i => by rw [hall i, fMul_zero])]
          exact finSum_zero
        · have hj : j.val < n := by
            have := j.isLt
            have hne : j.val ≠ n := fun hv => hlast (Fin.ext hv)
            omega
          exact hc ⟨j.val, hj⟩
      have hle := linIndep_le_dim v' hli'
      omega
    · -- Some vector `p` has nonzero last coordinate; eliminate it from the other `m` vectors
      have hex : ∃ p : Fin (m + 1), v p (Fin.last n) ≠ fZero := by
        by_cases h : ∃ p : Fin (m + 1), v p (Fin.last n) ≠ fZero
        · exact h
        · exfalso
          apply hall
          intro i
          by_cases hi : v i (Fin.last n) = fZero
          · exact hi
          · exact absurd ⟨i, hi⟩ h
      rcases hex with ⟨p, hp⟩
      -- Map `Fin m` to `Fin (m + 1) \ {p}`
      let idx : Fin m → Fin (m + 1) := fun i =>
        if i.val < p.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
      have hidx_ne : ∀ i : Fin m, idx i ≠ p := by
        intro i heq
        dsimp [idx] at heq
        by_cases hlt : i.val < p.val
        · rw [itePos hlt] at heq
          have := congrArg Fin.val heq
          dsimp at this; omega
        · rw [iteNeg hlt] at heq
          have := congrArg Fin.val heq
          dsimp at this; omega
      have hidx_inj : ∀ i₁ i₂ : Fin m, idx i₁ = idx i₂ → i₁ = i₂ := by
        intro i₁ i₂ heq
        dsimp [idx] at heq
        by_cases h1 : i₁.val < p.val <;> by_cases h2 : i₂.val < p.val
        · rw [itePos h1, itePos h2] at heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · rw [itePos h1, iteNeg h2] at heq
          have := congrArg Fin.val heq; dsimp at this; omega
        · rw [iteNeg h1, itePos h2] at heq
          have := congrArg Fin.val heq; dsimp at this; omega
        · rw [iteNeg h1, iteNeg h2] at heq
          have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
      -- Eliminated vectors in `K^n`
      let scale : Fin m → K := fun i => fMul (v (idx i) (Fin.last n)) (fInv (v p (Fin.last n)))
      let w : Fin m → Fin n → K := fun i j =>
        fSub (v (idx i) j.castSucc) (fMul (scale i) (v p j.castSucc))
      have hli_w : LinearIndependent w := by
        intro c hc
        -- Lift `c : Fin m → K` to `c' : Fin (m + 1) → K`
        let c' : Fin (m + 1) → K := fun k =>
          if hk : k = p then
            fNeg (finSum (fun i : Fin m => fMul (c i) (scale i)))
          else
            if hlt : k.val < p.val then c ⟨k.val, by omega⟩
            else c ⟨k.val - 1, by
              have hne : k.val ≠ p.val := fun hv => hk (Fin.ext hv)
              have := k.isLt; omega⟩
        have hc'_idx : ∀ i : Fin m, c' (idx i) = c i := by
          intro i
          dsimp [c']
          rw [diteNeg (hidx_ne i)]
          by_cases hlt : i.val < p.val
          · have hlt' : (idx i).val < p.val := by dsimp [idx]; simp [hlt]
            rw [ditePos hlt']
            congr 1; apply Fin.ext; dsimp [idx]; simp [hlt]
          · have hnot : ¬ ((idx i).val < p.val) := by dsimp [idx]; simp [hlt]; omega
            rw [diteNeg hnot]
            congr 1; apply Fin.ext; dsimp [idx]; simp [hlt]
        -- Helper: sum over `Fin (m + 1) \ {p}` equals sum over `Fin m` via `idx`
        have hsum_split : ∀ g : Fin (m + 1) → K,
            finSum g = fAdd (g p) (finSum (fun i : Fin m => g (idx i))) := by
          intro g
          let e : Fin (m + 1) → Fin (m + 1) := fun k =>
            if hk : k.val < m then idx ⟨k.val, hk⟩ else p
          let eInv : Fin (m + 1) → Fin (m + 1) := fun k =>
            if hk : k = p then Fin.last m
            else if hlt : k.val < p.val then ⟨k.val, by omega⟩
            else ⟨k.val - 1, by
              have hne : k.val ≠ p.val := fun hv => hk (Fin.ext hv)
              have := k.isLt; omega⟩
          have hL : ∀ k, eInv (e k) = k := by
            intro k
            dsimp [e, eInv]
            by_cases hk : k.val < m
            · rw [ditePos hk, diteNeg (hidx_ne ⟨k.val, hk⟩)]
              by_cases hlt : k.val < p.val
              · have hlt' : (idx ⟨k.val, hk⟩).val < p.val := by dsimp [idx]; simp [hlt]
                rw [ditePos hlt']; apply Fin.ext; dsimp [idx]; simp [hlt]
              · have hnot : ¬ ((idx ⟨k.val, hk⟩).val < p.val) := by dsimp [idx]; simp [hlt]; omega
                rw [diteNeg hnot]; apply Fin.ext; dsimp [idx]; simp [hlt]
            · rw [diteNeg hk, ditePos rfl]
              apply Fin.ext; simp; have := k.isLt; omega
          have hR : ∀ k, e (eInv k) = k := by
            intro k
            dsimp [e, eInv]
            by_cases hk : k = p
            · rw [ditePos hk]
              have hnot : ¬ ((Fin.last m).val < m) := by simp
              rw [diteNeg hnot]; exact hk.symm
            · rw [diteNeg hk]
              by_cases hlt : k.val < p.val
              · rw [ditePos hlt]
                have hkm : k.val < m := by have := p.isLt; omega
                rw [ditePos hkm]
                dsimp [idx]; simp [hlt]
              · rw [diteNeg hlt]
                have hne : k.val ≠ p.val := fun hv => hk (Fin.ext hv)
                have hkm : k.val - 1 < m := by have := k.isLt; omega
                rw [ditePos hkm]
                dsimp [idx]
                have hnot : ¬ (k.val - 1 < p.val) := by omega
                simp [hnot]; apply Fin.ext; dsimp; omega
          have hbij := finSum_bij e eInv hL hR g
          rw [← hbij]
          simp only [finSum]
          have hlast : e (Fin.last m) = p := by
            dsimp [e]; simp
          have hcast : ∀ i : Fin m, e i.castSucc = idx i := by
            intro i; dsimp [e]; simp [i.isLt]
          rw [hlast, finSum_congr (fun i => by rw [hcast i]), fAdd_comm]
        have hc'_zero : ∀ j : Fin (n + 1), finSum (fun k => fMul (c' k) (v k j)) = fZero := by
          intro j
          rw [hsum_split]
          have hcp : c' p = fNeg (finSum (fun i : Fin m => fMul (c i) (scale i))) := by
            dsimp [c']; rw [ditePos rfl]
          have hrest_eq : finSum (fun i : Fin m => fMul (c' (idx i)) (v (idx i) j)) =
              finSum (fun i : Fin m => fMul (c i) (v (idx i) j)) :=
            finSum_congr (fun i => by rw [hc'_idx i])
          rw [hcp, hrest_eq]
          by_cases hlast : j = Fin.last n
          · subst hlast
            rw [fNeg_mul, ← finSum_mul_right]
            have heq : finSum (fun i : Fin m => fMul (fMul (c i) (scale i)) (v p (Fin.last n))) =
                finSum (fun i : Fin m => fMul (c i) (v (idx i) (Fin.last n))) := by
              apply finSum_congr
              intro i
              dsimp [scale]
              rw [fMul_assoc, fMul_assoc, fInv_mul_cancel hp, fMul_one]
            rw [heq, fAdd_left_neg]
          · have hj : j.val < n := by
              have := j.isLt
              have hne : j.val ≠ n := fun hv => hlast (Fin.ext hv)
              omega
            let j' : Fin n := ⟨j.val, hj⟩
            have hj' : j'.castSucc = j := Fin.ext rfl
            rw [← hj']
            have hcw := hc j'
            dsimp [w, fSub] at hcw
            have hcw2 : finSum (fun i : Fin m => fAdd (fMul (c i) (v (idx i) j'.castSucc))
                (fNeg (fMul (fMul (c i) (scale i)) (v p j'.castSucc)))) = fZero := by
              rw [← hcw]
              apply finSum_congr
              intro i
              rw [fLeft_distrib, fMul_neg, fMul_assoc]
            rw [finSum_add, finSum_neg, finSum_mul_right] at hcw2
            rw [fNeg_mul, fAdd_comm]
            exact hcw2
        have hall0 := hli c' hc'_zero
        intro i
        rw [← hc'_idx i]
        exact hall0 (idx i)
      have hle := linIndep_le_dim w hli_w
      omega

structure LinIso (m n : Nat) (K : Type u) [EvoField K] where
  toFun : (Fin m → K) → (Fin n → K)
  invFun : (Fin n → K) → (Fin m → K)
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ x y, toFun (vecAdd x y) = vecAdd (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (vecSmul c x) = vecSmul c (toFun x)

theorem linIso_map_zero {m n : Nat} (φ : LinIso m n K) :
    φ.toFun (vecZero m) = vecZero n := by
  have h : φ.toFun (vecSmul fZero (vecZero m)) = vecSmul fZero (φ.toFun (vecZero m)) :=
    φ.map_smul fZero (vecZero m)
  have h1 : vecSmul (fZero : K) (vecZero m) = vecZero m := by
    funext j; exact fZero_mul (fZero : K)
  have h2 : vecSmul (fZero : K) (φ.toFun (vecZero m)) = vecZero n := by
    funext j; exact fZero_mul _
  rw [h1, h2] at h
  exact h

theorem linIso_map_linComb {m n k : Nat} (φ : LinIso m n K)
    (c : Fin k → K) (v : Fin k → Fin m → K) :
    φ.toFun (linComb c v) = linComb c (fun i => φ.toFun (v i)) := by
  induction k with
  | zero =>
    have h1 : linComb c v = vecZero m := by funext j; rfl
    have h2 : linComb c (fun i => φ.toFun (v i)) = vecZero n := by funext j; rfl
    rw [h1, h2, linIso_map_zero]
  | succ k ih =>
    have h1 : linComb c v = vecAdd (linComb (fun i : Fin k => c i.castSucc) (fun i => v i.castSucc))
        (vecSmul (c (Fin.last k)) (v (Fin.last k))) := by
      funext j; rfl
    have h2 : linComb c (fun i => φ.toFun (v i)) =
        vecAdd (linComb (fun i : Fin k => c i.castSucc) (fun i => φ.toFun (v i.castSucc)))
        (vecSmul (c (Fin.last k)) (φ.toFun (v (Fin.last k)))) := by
      funext j; rfl
    rw [h1, φ.map_add, φ.map_smul, ih, h2]

theorem linIso_dim_le {m n : Nat} (φ : LinIso m n K) : m ≤ n := by
  apply linIndep_le_dim (fun i : Fin m => φ.toFun (basisVec i))
  intro c hc
  have h0 : φ.toFun (linComb c (fun i : Fin m => basisVec i)) = vecZero n := by
    rw [linIso_map_linComb]
    funext j
    exact hc j
  have h1 : linComb c (fun i : Fin m => basisVec i) = c := by
    funext j
    exact (vec_eq_linComb_basis c j).symm
  rw [h1] at h0
  have h2 : c = vecZero m := by
    have := congrArg φ.invFun h0
    rw [φ.left_inv] at this
    have hz : φ.invFun (vecZero n) = vecZero m := by
      rw [← linIso_map_zero φ, φ.left_inv]
    rw [hz] at this
    exact this
  intro i
  exact congrFun h2 i

def linIsoSymm {m n : Nat} (φ : LinIso m n K) : LinIso n m K where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_add := fun x y => by
    have h := congrArg φ.invFun (φ.map_add (φ.invFun x) (φ.invFun y))
    rw [φ.right_inv, φ.right_inv, φ.left_inv] at h
    exact h.symm
  map_smul := fun c x => by
    have h := congrArg φ.invFun (φ.map_smul c (φ.invFun x))
    rw [φ.right_inv, φ.left_inv] at h
    exact h.symm

theorem linIso_dim_eq {m n : Nat} (φ : LinIso m n K) : m = n :=
  Nat.le_antisymm (linIso_dim_le φ) (linIso_dim_le (linIsoSymm φ))

/-! ## Section 3: Non-Degenerate Evolution Algebras, `AlgIso`, Direct Sum, Tensor Product -/

structure NDEvoAlg (K : Type u) [EvoField K] where
  dim : Nat
  ω : Fin dim → Fin dim → K
  nondeg : ∀ i : Fin dim, ∃ j : Fin dim, ω i j ≠ fZero

def evoMul (A : NDEvoAlg K) (x y : Fin A.dim → K) : Fin A.dim → K :=
  fun j => finSum (fun i : Fin A.dim => fMul (fMul (x i) (y i)) (A.ω i j))

theorem evoMul_comm (A : NDEvoAlg K) (x y : Fin A.dim → K) :
    evoMul A x y = evoMul A y x := by
  funext j
  apply finSum_congr
  intro i
  rw [fMul_comm (x i) (y i)]

theorem evoMul_add_left (A : NDEvoAlg K) (x y z : Fin A.dim → K) :
    evoMul A (vecAdd x y) z = vecAdd (evoMul A x z) (evoMul A y z) := by
  funext j
  dsimp [evoMul, vecAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro i
  rw [fRight_distrib, fRight_distrib]

theorem evoMul_add_right (A : NDEvoAlg K) (x y z : Fin A.dim → K) :
    evoMul A x (vecAdd y z) = vecAdd (evoMul A x y) (evoMul A x z) := by
  rw [evoMul_comm, evoMul_add_left, evoMul_comm A y x, evoMul_comm A z x]

theorem evoMul_smul_left (A : NDEvoAlg K) (c : K) (x y : Fin A.dim → K) :
    evoMul A (vecSmul c x) y = vecSmul c (evoMul A x y) := by
  funext j
  dsimp [evoMul, vecSmul]
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i
  rw [fMul_assoc, fMul_assoc, ← fMul_assoc (x i) (y i)]

theorem evoMul_smul_right (A : NDEvoAlg K) (c : K) (x y : Fin A.dim → K) :
    evoMul A x (vecSmul c y) = vecSmul c (evoMul A x y) := by
  rw [evoMul_comm, evoMul_smul_left, evoMul_comm]

theorem evoMul_zero_left (A : NDEvoAlg K) (y : Fin A.dim → K) :
    evoMul A (vecZero A.dim) y = vecZero A.dim := by
  funext j
  dsimp [evoMul, vecZero]
  have hc : finSum (fun i : Fin A.dim => fMul (fMul fZero (y i)) (A.ω i j)) =
      finSum (fun _ : Fin A.dim => (fZero : K)) :=
    finSum_congr (fun i => by rw [fZero_mul, fZero_mul])
  rw [hc]; exact finSum_zero

theorem evoMul_zero_right (A : NDEvoAlg K) (x : Fin A.dim → K) :
    evoMul A x (vecZero A.dim) = vecZero A.dim := by
  rw [evoMul_comm, evoMul_zero_left]

theorem evoMul_basis_ne (A : NDEvoAlg K) {i k : Fin A.dim} (h : i ≠ k) :
    evoMul A (basisVec i) (basisVec k) = vecZero A.dim := by
  funext j
  dsimp [evoMul, basisVec, vecZero]
  have hc : finSum (fun t : Fin A.dim =>
      fMul (fMul (if t = i then fOne else fZero) (if t = k then fOne else fZero)) (A.ω t j)) =
      finSum (fun _ : Fin A.dim => (fZero : K)) := by
    apply finSum_congr; intro t
    by_cases ht : t = i
    · subst ht; simp [h, fMul_zero, fZero_mul]
    · simp [ht, fZero_mul]
  rw [hc]; exact finSum_zero

theorem evoMul_basis_self (A : NDEvoAlg K) (i : Fin A.dim) :
    evoMul A (basisVec i) (basisVec i) = fun j => A.ω i j := by
  funext j
  dsimp [evoMul, basisVec]
  have h1 : finSum (fun t : Fin A.dim =>
      fMul (fMul (if t = i then fOne else fZero) (if t = i then fOne else fZero)) (A.ω t j)) =
      finSum (fun t : Fin A.dim => if t = i then A.ω i j else fZero) := by
    apply finSum_congr
    intro t
    by_cases ht : t = i
    · subst ht; simp [fOne_mul]
    · simp [ht, fZero_mul]
  rw [h1, finSum_single]

theorem evoMul_linComb_right (A : NDEvoAlg K) {k : Nat}
    (x : Fin A.dim → K) (c : Fin k → K) (v : Fin k → Fin A.dim → K) :
    evoMul A x (linComb c v) = linComb c (fun i => evoMul A x (v i)) := by
  induction k with
  | zero =>
    have h1 : linComb c v = vecZero A.dim := by funext j; rfl
    have h2 : linComb c (fun i => evoMul A x (v i)) = vecZero A.dim := by funext j; rfl
    rw [h1, h2, evoMul_zero_right]
  | succ k ih =>
    have h1 : linComb c v = vecAdd (linComb (fun i : Fin k => c i.castSucc) (fun i => v i.castSucc))
        (vecSmul (c (Fin.last k)) (v (Fin.last k))) := by funext j; rfl
    have h2 : linComb c (fun i => evoMul A x (v i)) =
        vecAdd (linComb (fun i : Fin k => c i.castSucc) (fun i => evoMul A x (v i.castSucc)))
        (vecSmul (c (Fin.last k)) (evoMul A x (v (Fin.last k)))) := by funext j; rfl
    rw [h1, evoMul_add_right, evoMul_smul_right, ih, h2]

theorem evoMul_linComb_left (A : NDEvoAlg K) {k : Nat}
    (c : Fin k → K) (v : Fin k → Fin A.dim → K) (y : Fin A.dim → K) :
    evoMul A (linComb c v) y = linComb c (fun i => evoMul A (v i) y) := by
  rw [evoMul_comm, evoMul_linComb_right]
  funext j
  dsimp [linComb]
  apply finSum_congr
  intro i
  rw [evoMul_comm]

/-- Non-degenerate evolution algebras have trivial annihilator. -/
theorem evoAnn_zero (A : NDEvoAlg K) (x : Fin A.dim → K)
    (h : ∀ y, evoMul A x y = vecZero A.dim) : x = vecZero A.dim := by
  funext i
  rcases A.nondeg i with ⟨j, hij⟩
  have h1 := congrFun (h (basisVec i)) j
  dsimp [evoMul, basisVec, vecZero] at h1
  have h2 : finSum (fun t : Fin A.dim =>
      fMul (fMul (x t) (if t = i then fOne else fZero)) (A.ω t j)) = fMul (x i) (A.ω i j) := by
    have hc : finSum (fun t : Fin A.dim =>
        fMul (fMul (x t) (if t = i then fOne else fZero)) (A.ω t j)) =
        finSum (fun t : Fin A.dim => if t = i then fMul (x i) (A.ω i j) else fZero) := by
      apply finSum_congr
      intro t
      by_cases ht : t = i
      · subst ht; rw [itePos rfl, itePos rfl, fMul_one]
      · rw [iteNeg ht, iteNeg ht, fMul_zero, fZero_mul]
    rw [hc, finSum_single]
  rw [h2] at h1
  cases fMul_eq_zero h1 with
  | inl hx => exact hx
  | inr hω => exact absurd hω hij

/-- Algebra isomorphism between non-degenerate evolution K-algebras (unrestricted). -/
structure AlgIso (A B : NDEvoAlg K) where
  toFun : (Fin A.dim → K) → (Fin B.dim → K)
  invFun : (Fin B.dim → K) → (Fin A.dim → K)
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y
  map_add : ∀ x y, toFun (vecAdd x y) = vecAdd (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (vecSmul c x) = vecSmul c (toFun x)
  map_mul : ∀ x y, toFun (evoMul A x y) = evoMul B (toFun x) (toFun y)

def AlgIso.toLinIso {A B : NDEvoAlg K} (φ : AlgIso A B) : LinIso A.dim B.dim K where
  toFun := φ.toFun
  invFun := φ.invFun
  left_inv := φ.left_inv
  right_inv := φ.right_inv
  map_add := φ.map_add
  map_smul := φ.map_smul

theorem algIso_dim_eq {A B : NDEvoAlg K} (φ : AlgIso A B) : A.dim = B.dim :=
  linIso_dim_eq φ.toLinIso

def AlgIso.refl (A : NDEvoAlg K) : AlgIso A A where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mul := fun _ _ => rfl

def AlgIso.symm {A B : NDEvoAlg K} (φ : AlgIso A B) : AlgIso B A where
  toFun := φ.invFun
  invFun := φ.toFun
  left_inv := φ.right_inv
  right_inv := φ.left_inv
  map_add := (linIsoSymm φ.toLinIso).map_add
  map_smul := (linIsoSymm φ.toLinIso).map_smul
  map_mul := fun x y => by
    have h := congrArg φ.invFun (φ.map_mul (φ.invFun x) (φ.invFun y))
    rw [φ.right_inv, φ.right_inv, φ.left_inv] at h
    exact h.symm

def AlgIso.trans {A B C : NDEvoAlg K} (φ : AlgIso A B) (ψ : AlgIso B C) : AlgIso A C where
  toFun := fun x => ψ.toFun (φ.toFun x)
  invFun := fun z => φ.invFun (ψ.invFun z)
  left_inv := fun x => by rw [ψ.left_inv, φ.left_inv]
  right_inv := fun z => by rw [φ.right_inv, ψ.right_inv]
  map_add := fun x y => by rw [φ.map_add, ψ.map_add]
  map_smul := fun c x => by rw [φ.map_smul, ψ.map_smul]
  map_mul := fun x y => by rw [φ.map_mul, ψ.map_mul]

/-- Building an `AlgIso` from a bijection on basis indices preserving structure constants. -/
def algIsoOfIndexBij {A B : NDEvoAlg K}
    (e : Fin A.dim → Fin B.dim) (eInv : Fin B.dim → Fin A.dim)
    (hL : ∀ i, eInv (e i) = i) (hR : ∀ j, e (eInv j) = j)
    (hω : ∀ i j, A.ω i j = B.ω (e i) (e j)) : AlgIso A B where
  toFun := fun x j => x (eInv j)
  invFun := fun y i => y (e i)
  left_inv := fun x => by funext i; dsimp; rw [hL]
  right_inv := fun y => by funext j; dsimp; rw [hR]
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mul := fun x y => by
    funext j
    dsimp [evoMul]
    have h1 := finSum_bij e eInv hL hR (fun k => fMul (fMul (x (eInv k)) (y (eInv k))) (B.ω k j))
    rw [← h1]
    apply finSum_congr
    intro i
    rw [hL, hω i (eInv j), hR]

/-! ### Zero, Unit, Direct Sum, and Tensor Product -/

def zeroAlg (K : Type u) [EvoField K] : NDEvoAlg K where
  dim := 0
  ω := fun i _ => Fin.elim0 i
  nondeg := fun i => Fin.elim0 i

def unitAlg (K : Type u) [EvoField K] : NDEvoAlg K where
  dim := 1
  ω := fun _ _ => fOne
  nondeg := fun _ => ⟨⟨0, Nat.zero_lt_one⟩, fZero_ne_one.symm⟩

theorem dim_one_iso_unit (A : NDEvoAlg K) (hdim : A.dim = 1) :
    Nonempty (AlgIso A (unitAlg K)) := by
  let i0 : Fin A.dim := ⟨0, by omega⟩
  have huniq : ∀ i : Fin A.dim, i = i0 := fun i => Fin.ext (by omega)
  rcases A.nondeg i0 with ⟨j0, hj0⟩
  have hj0' : j0 = i0 := huniq j0
  subst hj0'
  let c : K := A.ω i0 i0
  have hc : c ≠ fZero := hj0
  exact ⟨{
    toFun := fun x _ => fMul c (x i0)
    invFun := fun y _ => fMul (fInv c) (y ⟨0, Nat.zero_lt_one⟩)
    left_inv := fun x => by
      funext i
      rw [huniq i]
      dsimp
      rw [← fMul_assoc, fInv_mul_cancel hc, fOne_mul]
    right_inv := fun y => by
      funext j
      have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hj
      dsimp
      rw [← fMul_assoc, fMul_inv_cancel c hc, fOne_mul]
    map_add := fun x y => by
      funext _; dsimp [vecAdd]; rw [fLeft_distrib]
    map_smul := fun s x => by
      funext _; dsimp [vecSmul]
      rw [← fMul_assoc, fMul_comm c s, fMul_assoc]
    map_mul := fun x y => by
      funext j
      dsimp [evoMul, unitAlg]
      have hL : finSum (fun i : Fin A.dim => fMul (fMul (x i) (y i)) (A.ω i i0)) =
          fMul (fMul (x i0) (y i0)) c := by
        rw [finSum_eq_single_add_rest i0]
        have hrest : finSum (fun i : Fin A.dim =>
            if i = i0 then fZero else fMul (fMul (x i) (y i)) (A.ω i i0)) = fZero := by
          have hc' : finSum (fun i : Fin A.dim =>
              if i = i0 then fZero else fMul (fMul (x i) (y i)) (A.ω i i0)) =
              finSum (fun _ : Fin A.dim => (fZero : K)) :=
            finSum_congr (fun i => by simp [huniq i])
          rw [hc']; exact finSum_zero
        rw [hrest, fAdd_zero]
      have hR : finSum (fun _ : Fin 1 =>
          fMul (fMul (fMul c (x i0)) (fMul c (y i0))) fOne) =
          fMul (fMul c (x i0)) (fMul c (y i0)) := by
        simp only [finSum, fZero_add, fMul_one]
      rw [hL, hR]
      rw [fMul_assoc c (x i0), fMul_comm (x i0) (fMul c (y i0)),
          fMul_comm c (y i0), fMul_assoc (y i0) c (x i0),
          fMul_comm c (x i0), ← fMul_assoc (y i0) (x i0) c,
          fMul_comm (y i0) (x i0)]
  }⟩

def directSum (A B : NDEvoAlg K) : NDEvoAlg K where
  dim := A.dim + B.dim
  ω := fun i j =>
    if hi : i.val < A.dim then
      if hj : j.val < A.dim then A.ω ⟨i.val, hi⟩ ⟨j.val, hj⟩ else fZero
    else
      if hj : j.val < A.dim then fZero
      else B.ω ⟨i.val - A.dim, by omega⟩ ⟨j.val - A.dim, by omega⟩
  nondeg := fun i => by
    by_cases hi : i.val < A.dim
    · rcases A.nondeg ⟨i.val, hi⟩ with ⟨j, hj⟩
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      simp [hi, j.isLt, hj]
    · rcases B.nondeg ⟨i.val - A.dim, by omega⟩ with ⟨j, hj⟩
      refine ⟨⟨A.dim + j.val, by omega⟩, ?_⟩
      have hnot : ¬ (A.dim + j.val < A.dim) := by omega
      simp [hi, hnot, hj]

def pairIdx {m n : Nat} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have h1 : i.val + 1 ≤ m := i.isLt
    have h2 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega⟩

def fstIdx {m n : Nat} (k : Fin (m * n)) : Fin m :=
  ⟨k.val / n, by
    have hk : k.val < n * m := Nat.mul_comm m n ▸ k.isLt
    exact Nat.div_lt_of_lt_mul hk⟩

def sndIdx {m n : Nat} (k : Fin (m * n)) : Fin n :=
  ⟨k.val % n, by
    have hn : 0 < n := by
      by_cases h : n = 0
      · subst h; simp at k; exact Fin.elim0 k
      · omega
    exact Nat.mod_lt k.val hn⟩

theorem fst_pairIdx {m n : Nat} (i : Fin m) (j : Fin n) :
    fstIdx (pairIdx i j) = i := by
  apply Fin.ext
  dsimp [fstIdx, pairIdx]
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [Nat.mul_comm i.val n, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]

theorem snd_pairIdx {m n : Nat} (i : Fin m) (j : Fin n) :
    sndIdx (pairIdx i j) = j := by
  apply Fin.ext
  dsimp [sndIdx, pairIdx]
  rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

theorem pairIdx_fst_snd {m n : Nat} (k : Fin (m * n)) :
    pairIdx (fstIdx k) (sndIdx k) = k := by
  apply Fin.ext
  dsimp [pairIdx, fstIdx, sndIdx]
  rw [Nat.mul_comm (k.val / n) n, Nat.div_add_mod]

def tensorProd (A B : NDEvoAlg K) : NDEvoAlg K where
  dim := A.dim * B.dim
  ω := fun k l => fMul (A.ω (fstIdx k) (fstIdx l)) (B.ω (sndIdx k) (sndIdx l))
  nondeg := fun k => by
    rcases A.nondeg (fstIdx k) with ⟨i', hi'⟩
    rcases B.nondeg (sndIdx k) with ⟨j', hj'⟩
    refine ⟨pairIdx i' j', ?_⟩
    rw [fst_pairIdx, snd_pairIdx]
    exact fMul_ne_zero hi' hj'

/-! ### Semiring Isomorphisms for `directSum` and `tensorProd` -/

def directSum_comm (A B : NDEvoAlg K) : AlgIso (directSum A B) (directSum B A) :=
  algIsoOfIndexBij
    (fun k => if h : k.val < A.dim then ⟨B.dim + k.val, by dsimp [directSum]; omega⟩ else ⟨k.val - A.dim, by have := k.isLt; dsimp [directSum] at *; omega⟩)
    (fun k => if h : k.val < B.dim then ⟨A.dim + k.val, by dsimp [directSum]; omega⟩ else ⟨k.val - B.dim, by have := k.isLt; dsimp [directSum] at *; omega⟩)
    (fun k => by
      by_cases h : k.val < A.dim
      · rw [ditePos h]; have hnot : ¬ (B.dim + k.val < B.dim) := by omega
        rw [diteNeg hnot]; apply Fin.ext; dsimp; omega
      · rw [diteNeg h]; have hlt : k.val - A.dim < B.dim := by have := k.isLt; dsimp [directSum] at this; omega
        rw [ditePos hlt]; apply Fin.ext; dsimp; omega)
    (fun k => by
      by_cases h : k.val < B.dim
      · rw [ditePos h]; have hnot : ¬ (A.dim + k.val < A.dim) := by omega
        rw [diteNeg hnot]; apply Fin.ext; dsimp; omega
      · rw [diteNeg h]; have hlt : k.val - B.dim < A.dim := by have := k.isLt; dsimp [directSum] at this; omega
        rw [ditePos hlt]; apply Fin.ext; dsimp; omega)
    (fun i j => by
      dsimp [directSum]
      by_cases hi : i.val < A.dim <;> by_cases hj : j.val < A.dim
      · rw [ditePos hi, ditePos hj, ditePos hi, ditePos hj]
        have h1 : ¬ (B.dim + i.val < B.dim) := by omega
        have h2 : ¬ (B.dim + j.val < B.dim) := by omega
        rw [diteNeg h1, diteNeg h2]
        congr 1 <;> (apply Fin.ext; dsimp; omega)
      · rw [ditePos hi, diteNeg hj, ditePos hi, diteNeg hj]
        have h1 : ¬ (B.dim + i.val < B.dim) := by omega
        have h2 : j.val - A.dim < B.dim := by have := j.isLt; dsimp [directSum] at this; omega
        rw [diteNeg h1, ditePos h2]
      · rw [diteNeg hi, ditePos hj, diteNeg hi, ditePos hj]
        have h1 : i.val - A.dim < B.dim := by have := i.isLt; dsimp [directSum] at this; omega
        have h2 : ¬ (B.dim + j.val < B.dim) := by omega
        rw [ditePos h1, diteNeg h2]
      · rw [diteNeg hi, diteNeg hj, diteNeg hi, diteNeg hj]
        have h1 : i.val - A.dim < B.dim := by have := i.isLt; dsimp [directSum] at this; omega
        have h2 : j.val - A.dim < B.dim := by have := j.isLt; dsimp [directSum] at this; omega
        rw [ditePos h1, ditePos h2])

def directSum_assoc (A B C : NDEvoAlg K) :
    AlgIso (directSum (directSum A B) C) (directSum A (directSum B C)) :=
  algIsoOfIndexBij
    (fun k => ⟨k.val, by have := k.isLt; dsimp [directSum] at *; omega⟩)
    (fun k => ⟨k.val, by have := k.isLt; dsimp [directSum] at *; omega⟩)
    (fun _ => Fin.ext rfl)
    (fun _ => Fin.ext rfl)
    (fun i j => by
      dsimp [directSum]
      by_cases hiA : i.val < A.dim <;> by_cases hjA : j.val < A.dim
      · have hiAB : i.val < A.dim + B.dim := by omega
        have hjAB : j.val < A.dim + B.dim := by omega
        simp [hiA, hjA, hiAB, hjAB]
      · have hiAB : i.val < A.dim + B.dim := by omega
        by_cases hjAB : j.val < A.dim + B.dim
        · simp [hiA, hjA, hiAB, hjAB]
        · simp [hiA, hjA, hiAB, hjAB]
      · have hjAB : j.val < A.dim + B.dim := by omega
        by_cases hiAB : i.val < A.dim + B.dim
        · simp [hiA, hjA, hiAB, hjAB]
        · simp [hiA, hjA, hiAB, hjAB]
      · by_cases hiAB : i.val < A.dim + B.dim <;> by_cases hjAB : j.val < A.dim + B.dim
        · have hiB : i.val - A.dim < B.dim := by omega
          have hjB : j.val - A.dim < B.dim := by omega
          simp [hiA, hjA, hiAB, hjAB, hiB, hjB]
        · have hiB : i.val - A.dim < B.dim := by omega
          have hjB : ¬ (j.val - A.dim < B.dim) := by omega
          simp [hiA, hjA, hiAB, hjAB, hiB, hjB]
        · have hiB : ¬ (i.val - A.dim < B.dim) := by omega
          have hjB : j.val - A.dim < B.dim := by omega
          simp [hiA, hjA, hiAB, hjAB, hiB, hjB]
        · have hiB : ¬ (i.val - A.dim < B.dim) := by omega
          have hjB : ¬ (j.val - A.dim < B.dim) := by omega
          simp [hiA, hjA, hiAB, hjAB, hiB, hjB]
          congr 1 <;> (apply Fin.ext; dsimp; omega))

def directSum_zero_left (A : NDEvoAlg K) : AlgIso (directSum (zeroAlg K) A) A :=
  algIsoOfIndexBij
    (fun k => ⟨k.val, by have := k.isLt; dsimp [directSum, zeroAlg] at *; omega⟩)
    (fun k => ⟨k.val, by have := k.isLt; dsimp [directSum, zeroAlg] at *; omega⟩)
    (fun _ => Fin.ext rfl)
    (fun _ => Fin.ext rfl)
    (fun i j => by
      dsimp [directSum, zeroAlg])

def directSum_zero_right (A : NDEvoAlg K) : AlgIso (directSum A (zeroAlg K)) A :=
  (directSum_comm A (zeroAlg K)).trans (directSum_zero_left A)

def tensorProd_comm (A B : NDEvoAlg K) : AlgIso (tensorProd A B) (tensorProd B A) :=
  algIsoOfIndexBij
    (fun k => pairIdx (sndIdx k) (fstIdx k))
    (fun k => pairIdx (sndIdx k) (fstIdx k))
    (fun k => by
      change pairIdx (sndIdx (pairIdx (sndIdx k) (fstIdx k))) (fstIdx (pairIdx (sndIdx k) (fstIdx k))) = k
      rw [snd_pairIdx, fst_pairIdx]; exact pairIdx_fst_snd k)
    (fun k => by
      change pairIdx (sndIdx (pairIdx (sndIdx k) (fstIdx k))) (fstIdx (pairIdx (sndIdx k) (fstIdx k))) = k
      rw [snd_pairIdx, fst_pairIdx]; exact pairIdx_fst_snd k)
    (fun i j => by
      dsimp [tensorProd]
      rw [fst_pairIdx, fst_pairIdx, snd_pairIdx, snd_pairIdx, fMul_comm])

private def assocFwd {m n p : Nat} (k : Fin ((m * n) * p)) : Fin (m * (n * p)) :=
  pairIdx (fstIdx (fstIdx k)) (pairIdx (sndIdx (fstIdx k)) (sndIdx k))

private def assocBwd {m n p : Nat} (k : Fin (m * (n * p))) : Fin ((m * n) * p) :=
  pairIdx (pairIdx (fstIdx k) (fstIdx (sndIdx k))) (sndIdx (sndIdx k))

private theorem assoc_left_inv {m n p : Nat} (k : Fin ((m * n) * p)) :
    assocBwd (assocFwd k) = k := by
  unfold assocFwd assocBwd
  rw [fst_pairIdx, snd_pairIdx, fst_pairIdx, snd_pairIdx, pairIdx_fst_snd, pairIdx_fst_snd]

private theorem assoc_right_inv {m n p : Nat} (k : Fin (m * (n * p))) :
    assocFwd (assocBwd k) = k := by
  unfold assocFwd assocBwd
  rw [fst_pairIdx, snd_pairIdx, fst_pairIdx, snd_pairIdx, pairIdx_fst_snd, pairIdx_fst_snd]

def tensorProd_assoc (A B C : NDEvoAlg K) :
    AlgIso (tensorProd (tensorProd A B) C) (tensorProd A (tensorProd B C)) :=
  algIsoOfIndexBij
    (assocFwd (m := A.dim) (n := B.dim) (p := C.dim))
    (assocBwd (m := A.dim) (n := B.dim) (p := C.dim))
    (assoc_left_inv (m := A.dim) (n := B.dim) (p := C.dim))
    (assoc_right_inv (m := A.dim) (n := B.dim) (p := C.dim))
    (fun i j => by
      dsimp [tensorProd, assocFwd]
      rw [fst_pairIdx, fst_pairIdx, snd_pairIdx, snd_pairIdx,
          fst_pairIdx, fst_pairIdx, snd_pairIdx, snd_pairIdx, fMul_assoc])

def tensorProd_unit_left (A : NDEvoAlg K) : AlgIso (tensorProd (unitAlg K) A) A :=
  algIsoOfIndexBij
    (fun k => sndIdx k)
    (fun j => pairIdx ⟨0, Nat.zero_lt_one⟩ j)
    (fun k => by
      have hfst : fstIdx (m := 1) (n := A.dim) k = ⟨0, Nat.zero_lt_one⟩ :=
        Fin.ext (Nat.lt_one_iff.mp (fstIdx (m := 1) (n := A.dim) k).isLt)
      change pairIdx ⟨0, Nat.zero_lt_one⟩ (sndIdx (m := 1) (n := A.dim) k) = k
      rw [← hfst]; exact pairIdx_fst_snd (m := 1) (n := A.dim) k)
    (fun j => snd_pairIdx _ _)
    (fun i j => by
      dsimp [tensorProd, unitAlg]
      rw [fOne_mul])

def tensorProd_unit_right (A : NDEvoAlg K) : AlgIso (tensorProd A (unitAlg K)) A :=
  (tensorProd_comm A (unitAlg K)).trans (tensorProd_unit_left A)

def tensorProd_zero_left (A : NDEvoAlg K) : AlgIso (tensorProd (zeroAlg K) A) (zeroAlg K) :=
  algIsoOfIndexBij
    (fun k => Fin.elim0 (by dsimp [tensorProd, zeroAlg] at k; rw [Nat.zero_mul] at k; exact k))
    (fun k => Fin.elim0 k)
    (fun k => Fin.elim0 (by dsimp [tensorProd, zeroAlg] at k; rw [Nat.zero_mul] at k; exact k))
    (fun k => Fin.elim0 k)
    (fun k _ => Fin.elim0 (by dsimp [tensorProd, zeroAlg] at k; rw [Nat.zero_mul] at k; exact k))

private def distribFwd {m n p : Nat} (k : Fin (m * (n + p))) : Fin (m * n + m * p) :=
  let i : Fin m := fstIdx k
  let j : Fin (n + p) := sndIdx k
  if hj : j.val < n then
    let q : Fin (m * n) := pairIdx i ⟨j.val, hj⟩
    ⟨q.val, by have hq : q.val < m * n := q.isLt; omega⟩
  else
    let q : Fin (m * p) := pairIdx i ⟨j.val - n, by have hjlt : j.val < n + p := j.isLt; omega⟩
    ⟨m * n + q.val, by have hq : q.val < m * p := q.isLt; omega⟩

private def distribBwd {m n p : Nat} (k : Fin (m * n + m * p)) : Fin (m * (n + p)) :=
  if hk : k.val < m * n then
    let k' : Fin (m * n) := ⟨k.val, hk⟩
    pairIdx (fstIdx k') ⟨(sndIdx k').val, by have h : (sndIdx k').val < n := (sndIdx k').isLt; omega⟩
  else
    let k' : Fin (m * p) := ⟨k.val - m * n, by have hklt : k.val < m * n + m * p := k.isLt; omega⟩
    pairIdx (fstIdx k') ⟨n + (sndIdx k').val, by have h : (sndIdx k').val < p := (sndIdx k').isLt; omega⟩

private theorem distrib_left_inv {m n p : Nat} (k : Fin (m * (n + p))) :
    distribBwd (distribFwd k) = k := by
  unfold distribFwd distribBwd
  dsimp only
  by_cases hj : (sndIdx k).val < n
  · have hlt : (pairIdx (fstIdx k) ⟨(sndIdx k).val, hj⟩).val < m * n := (pairIdx _ _).isLt
    simp only [hj, dite_true, hlt]
    apply Fin.ext
    dsimp [pairIdx]
    have hmk : (⟨(fstIdx k).val * n + (sndIdx k).val, hlt⟩ : Fin (m * n)) =
        pairIdx (fstIdx k) ⟨(sndIdx k).val, hj⟩ := Fin.ext rfl
    rw [hmk, fst_pairIdx, snd_pairIdx]
    exact congrArg Fin.val (pairIdx_fst_snd k)
  · have hjlt : (sndIdx k).val < n + p := (sndIdx k).isLt
    have hsub : (sndIdx k).val - n < p := by omega
    have hnot : ¬ (m * n + (pairIdx (fstIdx k) ⟨(sndIdx k).val - n, hsub⟩).val < m * n) :=
      Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp only [hj, dite_false, hnot]
    apply Fin.ext
    dsimp [pairIdx]
    have hqlt : (fstIdx k).val * p + ((sndIdx k).val - n) < m * p :=
      (pairIdx (fstIdx k) ⟨(sndIdx k).val - n, hsub⟩).isLt
    have heq : (⟨m * n + ((fstIdx k).val * p + ((sndIdx k).val - n)) - m * n, by omega⟩ : Fin (m * p)) =
        pairIdx (fstIdx k) ⟨(sndIdx k).val - n, hsub⟩ :=
      Fin.ext (by dsimp [pairIdx]; omega)
    rw [heq, fst_pairIdx, snd_pairIdx]
    dsimp
    have hadd : n + ((sndIdx k).val - n) = (sndIdx k).val := by omega
    rw [hadd]
    exact congrArg Fin.val (pairIdx_fst_snd k)

private theorem distrib_right_inv {m n p : Nat} (k : Fin (m * n + m * p)) :
    distribFwd (distribBwd k) = k := by
  unfold distribFwd distribBwd
  dsimp only
  by_cases hk : k.val < m * n
  · simp only [hk, dite_true, fst_pairIdx, snd_pairIdx]
    have hj : (sndIdx (⟨k.val, hk⟩ : Fin (m * n))).val < n := (sndIdx _).isLt
    simp only [hj, dite_true]
    apply Fin.ext; dsimp
    exact congrArg Fin.val (pairIdx_fst_snd (⟨k.val, hk⟩ : Fin (m * n)))
  · have hklt : k.val < m * n + m * p := k.isLt
    simp only [hk, dite_false, fst_pairIdx, snd_pairIdx]
    have hnot : ¬ (n + (sndIdx (⟨k.val - m * n, by omega⟩ : Fin (m * p))).val < n) :=
      Nat.not_lt.mpr (Nat.le_add_right _ _)
    simp only [hnot, dite_false]
    apply Fin.ext; dsimp
    have hslt : (sndIdx (⟨k.val - m * n, by omega⟩ : Fin (m * p))).val < p := (sndIdx _).isLt
    have heq : (⟨n + (sndIdx (⟨k.val - m * n, by omega⟩ : Fin (m * p))).val - n, by omega⟩ : Fin p) =
        sndIdx (⟨k.val - m * n, by omega⟩ : Fin (m * p)) :=
      Fin.ext (by dsimp; omega)
    rw [heq]
    have hp := congrArg Fin.val (pairIdx_fst_snd (⟨k.val - m * n, by omega⟩ : Fin (m * p)))
    dsimp at hp; omega

def tensorProd_distrib_left (A B C : NDEvoAlg K) :
    AlgIso (tensorProd A (directSum B C)) (directSum (tensorProd A B) (tensorProd A C)) :=
  algIsoOfIndexBij
    (distribFwd (m := A.dim) (n := B.dim) (p := C.dim))
    (distribBwd (m := A.dim) (n := B.dim) (p := C.dim))
    (distrib_left_inv (m := A.dim) (n := B.dim) (p := C.dim))
    (distrib_right_inv (m := A.dim) (n := B.dim) (p := C.dim))
    (fun i j => by
      dsimp [tensorProd, directSum, distribFwd]
      have hilt : (sndIdx (m := A.dim) (n := B.dim + C.dim) i).val < B.dim + C.dim := (sndIdx _).isLt
      have hjlt : (sndIdx (m := A.dim) (n := B.dim + C.dim) j).val < B.dim + C.dim := (sndIdx _).isLt
      by_cases hi : (sndIdx (m := A.dim) (n := B.dim + C.dim) i).val < B.dim <;>
        by_cases hj : (sndIdx (m := A.dim) (n := B.dim + C.dim) j).val < B.dim
      · have hpi : (pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) i) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) i).val, hi⟩).val < A.dim * B.dim := (pairIdx _ _).isLt
        have hpj : (pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) j) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) j).val, hj⟩).val < A.dim * B.dim := (pairIdx _ _).isLt
        simp only [hi, hj, dite_true, hpi, hpj]
        have hmki : (⟨(pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) i) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) i).val, hi⟩).val, hpi⟩ : Fin (A.dim * B.dim)) =
            pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) i) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) i).val, hi⟩ := Fin.ext rfl
        have hmkj : (⟨(pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) j) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) j).val, hj⟩).val, hpj⟩ : Fin (A.dim * B.dim)) =
            pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) j) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) j).val, hj⟩ := Fin.ext rfl
        rw [hmki, hmkj, fst_pairIdx, fst_pairIdx, snd_pairIdx, snd_pairIdx]
      · have hjSub : (sndIdx (m := A.dim) (n := B.dim + C.dim) j).val - B.dim < C.dim := by omega
        have hpi : (pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) i) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) i).val, hi⟩).val < A.dim * B.dim := (pairIdx _ _).isLt
        have hnot : ¬ (A.dim * B.dim + (pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) j) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) j).val - B.dim, hjSub⟩).val < A.dim * B.dim) :=
          Nat.not_lt.mpr (Nat.le_add_right _ _)
        simp only [hi, hj, dite_true, dite_false, hpi, hnot, fMul_zero]
      · have hiSub : (sndIdx (m := A.dim) (n := B.dim + C.dim) i).val - B.dim < C.dim := by omega
        have hpj : (pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) j) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) j).val, hj⟩).val < A.dim * B.dim := (pairIdx _ _).isLt
        have hnot : ¬ (A.dim * B.dim + (pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) i) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) i).val - B.dim, hiSub⟩).val < A.dim * B.dim) :=
          Nat.not_lt.mpr (Nat.le_add_right _ _)
        simp only [hi, hj, dite_true, dite_false, hpj, hnot, fMul_zero]
      · have hiSub : (sndIdx (m := A.dim) (n := B.dim + C.dim) i).val - B.dim < C.dim := by omega
        have hjSub : (sndIdx (m := A.dim) (n := B.dim + C.dim) j).val - B.dim < C.dim := by omega
        have hnot1 : ¬ (A.dim * B.dim + (pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) i) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) i).val - B.dim, hiSub⟩).val < A.dim * B.dim) :=
          Nat.not_lt.mpr (Nat.le_add_right _ _)
        have hnot2 : ¬ (A.dim * B.dim + (pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) j) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) j).val - B.dim, hjSub⟩).val < A.dim * B.dim) :=
          Nat.not_lt.mpr (Nat.le_add_right _ _)
        simp only [hi, hj, dite_false, hnot1, hnot2]
        have hqi : (pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) i) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) i).val - B.dim, hiSub⟩).val < A.dim * C.dim := (pairIdx _ _).isLt
        have hqj : (pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) j) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) j).val - B.dim, hjSub⟩).val < A.dim * C.dim := (pairIdx _ _).isLt
        have h1 : (⟨A.dim * B.dim + (pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) i) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) i).val - B.dim, hiSub⟩).val - A.dim * B.dim, by omega⟩ : Fin (A.dim * C.dim)) =
            pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) i) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) i).val - B.dim, hiSub⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨A.dim * B.dim + (pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) j) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) j).val - B.dim, hjSub⟩).val - A.dim * B.dim, by omega⟩ : Fin (A.dim * C.dim)) =
            pairIdx (fstIdx (m := A.dim) (n := B.dim + C.dim) j) ⟨(sndIdx (m := A.dim) (n := B.dim + C.dim) j).val - B.dim, hjSub⟩ := Fin.ext (by dsimp; omega)
        rw [h1, h2, fst_pairIdx, fst_pairIdx, snd_pairIdx, snd_pairIdx])

/-- Congruence of `directSum` under `AlgIso`. -/
def directSum_congr {A A' B B' : NDEvoAlg K}
    (φ : AlgIso A A') (ψ : AlgIso B B') : AlgIso (directSum A B) (directSum A' B') where
  toFun := fun x k =>
    if hk : k.val < A'.dim then
      φ.toFun (fun i => x ⟨i.val, by dsimp [directSum]; omega⟩) ⟨k.val, hk⟩
    else
      ψ.toFun (fun j => x ⟨A.dim + j.val, by dsimp [directSum]; omega⟩) ⟨k.val - A'.dim, by have := k.isLt; dsimp [directSum] at this; omega⟩
  invFun := fun y k =>
    if hk : k.val < A.dim then
      φ.invFun (fun i => y ⟨i.val, by dsimp [directSum]; omega⟩) ⟨k.val, hk⟩
    else
      ψ.invFun (fun j => y ⟨A'.dim + j.val, by dsimp [directSum]; omega⟩) ⟨k.val - A.dim, by have := k.isLt; dsimp [directSum] at this; omega⟩
  left_inv := fun x => by
    funext k
    dsimp
    by_cases hk : k.val < A.dim
    · rw [ditePos hk]
      have h1 : (fun i : Fin A'.dim =>
          if h : i.val < A'.dim then φ.toFun (fun i' => x ⟨i'.val, by dsimp [directSum]; omega⟩) ⟨i.val, h⟩
          else ψ.toFun (fun j => x ⟨A.dim + j.val, by dsimp [directSum]; omega⟩) ⟨i.val - A'.dim, by omega⟩) =
          φ.toFun (fun i' => x ⟨i'.val, by dsimp [directSum]; omega⟩) := by
        funext i; rw [ditePos i.isLt]
      rw [h1, φ.left_inv]
    · rw [diteNeg hk]
      have h1 : (fun j : Fin B'.dim =>
          if h : A'.dim + j.val < A'.dim then φ.toFun (fun i' => x ⟨i'.val, by dsimp [directSum]; omega⟩) ⟨A'.dim + j.val, h⟩
          else ψ.toFun (fun j' => x ⟨A.dim + j'.val, by dsimp [directSum]; omega⟩) ⟨A'.dim + j.val - A'.dim, by omega⟩) =
          ψ.toFun (fun j' => x ⟨A.dim + j'.val, by dsimp [directSum]; omega⟩) := by
        funext j
        have hnot : ¬ (A'.dim + j.val < A'.dim) := by omega
        rw [diteNeg hnot]
        congr 1; apply Fin.ext; dsimp; omega
      rw [h1, ψ.left_inv]
      congr 1; apply Fin.ext; dsimp; omega
  right_inv := fun y => by
    funext k
    dsimp
    by_cases hk : k.val < A'.dim
    · rw [ditePos hk]
      have h1 : (fun i : Fin A.dim =>
          if h : i.val < A.dim then φ.invFun (fun i' => y ⟨i'.val, by dsimp [directSum]; omega⟩) ⟨i.val, h⟩
          else ψ.invFun (fun j => y ⟨A'.dim + j.val, by dsimp [directSum]; omega⟩) ⟨i.val - A.dim, by omega⟩) =
          φ.invFun (fun i' => y ⟨i'.val, by dsimp [directSum]; omega⟩) := by
        funext i; rw [ditePos i.isLt]
      rw [h1, φ.right_inv]
    · rw [diteNeg hk]
      have h1 : (fun j : Fin B.dim =>
          if h : A.dim + j.val < A.dim then φ.invFun (fun i' => y ⟨i'.val, by dsimp [directSum]; omega⟩) ⟨A.dim + j.val, h⟩
          else ψ.invFun (fun j' => y ⟨A'.dim + j'.val, by dsimp [directSum]; omega⟩) ⟨A.dim + j.val - A.dim, by omega⟩) =
          ψ.invFun (fun j' => y ⟨A'.dim + j'.val, by dsimp [directSum]; omega⟩) := by
        funext j
        have hnot : ¬ (A.dim + j.val < A.dim) := by omega
        rw [diteNeg hnot]
        congr 1; apply Fin.ext; dsimp; omega
      rw [h1, ψ.right_inv]
      congr 1; apply Fin.ext; dsimp; omega
  map_add := fun x y => by
    funext k
    dsimp [vecAdd]
    by_cases hk : k.val < A'.dim
    · rw [ditePos hk, ditePos hk, ditePos hk]
      exact congrFun (φ.map_add _ _) ⟨k.val, hk⟩
    · rw [diteNeg hk, diteNeg hk, diteNeg hk]
      exact congrFun (ψ.map_add _ _) ⟨k.val - A'.dim, by have := k.isLt; dsimp [directSum] at this; omega⟩
  map_smul := fun c x => by
    funext k
    dsimp [vecSmul]
    by_cases hk : k.val < A'.dim
    · rw [ditePos hk, ditePos hk]
      exact congrFun (φ.map_smul c _) ⟨k.val, hk⟩
    · rw [diteNeg hk, diteNeg hk]
      exact congrFun (ψ.map_smul c _) ⟨k.val - A'.dim, by have := k.isLt; dsimp [directSum] at this; omega⟩
  map_mul := fun x y => by
    funext k
    dsimp [evoMul]
    have hsplitR := finSum_add_split (m := A'.dim) (n := B'.dim)
      (fun t : Fin (A'.dim + B'.dim) =>
        fMul (fMul
          (if hk : t.val < A'.dim then φ.toFun (fun i => x ⟨i.val, by dsimp [directSum]; omega⟩) ⟨t.val, hk⟩
           else ψ.toFun (fun j => x ⟨A.dim + j.val, by dsimp [directSum]; omega⟩) ⟨t.val - A'.dim, by omega⟩)
          (if hk : t.val < A'.dim then φ.toFun (fun i => y ⟨i.val, by dsimp [directSum]; omega⟩) ⟨t.val, hk⟩
           else ψ.toFun (fun j => y ⟨A.dim + j.val, by dsimp [directSum]; omega⟩) ⟨t.val - A'.dim, by omega⟩))
          ((directSum A' B').ω t k))
    change _ = finSum (n := A'.dim + B'.dim) _
    refine Eq.trans ?_ hsplitR.symm
    by_cases hk : k.val < A'.dim
    · rw [ditePos hk]
      have h1 : (fun i : Fin A.dim =>
          finSum (fun t : Fin (A.dim + B.dim) =>
            fMul (fMul (x t) (y t)) ((directSum A B).ω t ⟨i.val, by dsimp [directSum]; omega⟩))) =
          evoMul A (fun i => x ⟨i.val, by dsimp [directSum]; omega⟩) (fun i => y ⟨i.val, by dsimp [directSum]; omega⟩) := by
        funext i
        dsimp [evoMul]
        refine Eq.trans (finSum_add_split (m := A.dim) (n := B.dim) _) ?_
        have hzero : finSum (fun j : Fin B.dim =>
            fMul (fMul (x ⟨A.dim + j.val, by dsimp [directSum]; omega⟩) (y ⟨A.dim + j.val, by dsimp [directSum]; omega⟩))
                 ((directSum A B).ω ⟨A.dim + j.val, by dsimp [directSum]; omega⟩ ⟨i.val, by dsimp [directSum]; omega⟩)) = fZero := by
          have hc : finSum (fun j : Fin B.dim =>
              fMul (fMul (x ⟨A.dim + j.val, by dsimp [directSum]; omega⟩) (y ⟨A.dim + j.val, by dsimp [directSum]; omega⟩))
                   ((directSum A B).ω ⟨A.dim + j.val, by dsimp [directSum]; omega⟩ ⟨i.val, by dsimp [directSum]; omega⟩)) =
              finSum (fun _ : Fin B.dim => (fZero : K)) := by
            apply finSum_congr; intro j
            dsimp [directSum]
            have hnot : ¬ (A.dim + j.val < A.dim) := by omega
            rw [diteNeg hnot, ditePos i.isLt, fMul_zero]
          rw [hc]; exact finSum_zero
        refine Eq.trans (congrArg (fAdd _) hzero) ?_
        rw [fAdd_zero]
        apply finSum_congr
        intro t
        dsimp [directSum]
        simp [t.isLt, i.isLt]
      refine Eq.trans (congrFun (congrArg φ.toFun h1) ⟨k.val, hk⟩) ?_
      rw [φ.map_mul]
      have hzeroR : finSum (fun j : Fin B'.dim =>
          fMul (fMul
            (if ht : (⟨A'.dim + j.val, by omega⟩ : Fin (A'.dim + B'.dim)).val < A'.dim then φ.toFun (fun i => x ⟨i.val, by dsimp [directSum]; omega⟩) ⟨A'.dim + j.val, ht⟩
             else ψ.toFun (fun j' => x ⟨A.dim + j'.val, by dsimp [directSum]; omega⟩) ⟨A'.dim + j.val - A'.dim, by omega⟩)
            (if ht : (⟨A'.dim + j.val, by omega⟩ : Fin (A'.dim + B'.dim)).val < A'.dim then φ.toFun (fun i => y ⟨i.val, by dsimp [directSum]; omega⟩) ⟨A'.dim + j.val, ht⟩
             else ψ.toFun (fun j' => y ⟨A.dim + j'.val, by dsimp [directSum]; omega⟩) ⟨A'.dim + j.val - A'.dim, by omega⟩))
            ((directSum A' B').ω ⟨A'.dim + j.val, by dsimp [directSum]; omega⟩ k)) = fZero := by
        have hc : finSum (fun j : Fin B'.dim =>
            fMul (fMul
              (if ht : (⟨A'.dim + j.val, by omega⟩ : Fin (A'.dim + B'.dim)).val < A'.dim then φ.toFun (fun i => x ⟨i.val, by dsimp [directSum]; omega⟩) ⟨A'.dim + j.val, ht⟩
               else ψ.toFun (fun j' => x ⟨A.dim + j'.val, by dsimp [directSum]; omega⟩) ⟨A'.dim + j.val - A'.dim, by omega⟩)
              (if ht : (⟨A'.dim + j.val, by omega⟩ : Fin (A'.dim + B'.dim)).val < A'.dim then φ.toFun (fun i => y ⟨i.val, by dsimp [directSum]; omega⟩) ⟨A'.dim + j.val, ht⟩
               else ψ.toFun (fun j' => y ⟨A.dim + j'.val, by dsimp [directSum]; omega⟩) ⟨A'.dim + j.val - A'.dim, by omega⟩))
              ((directSum A' B').ω ⟨A'.dim + j.val, by dsimp [directSum]; omega⟩ k)) =
            finSum (fun _ : Fin B'.dim => (fZero : K)) := by
          apply finSum_congr; intro j
          dsimp [directSum]
          have hnot : ¬ (A'.dim + j.val < A'.dim) := by omega
          simp [hnot, hk, fMul_zero]
        rw [hc]; exact finSum_zero
      refine Eq.trans ?_ (congrArg (fAdd _) hzeroR.symm)
      rw [fAdd_zero]
      dsimp [evoMul]
      apply finSum_congr
      intro t
      dsimp [directSum]
      rw [ditePos t.isLt, ditePos t.isLt, ditePos t.isLt, ditePos hk]
    · rw [diteNeg hk]
      have h1 : (fun j : Fin B.dim =>
          finSum (fun t : Fin (A.dim + B.dim) =>
            fMul (fMul (x t) (y t)) ((directSum A B).ω t ⟨A.dim + j.val, by dsimp [directSum]; omega⟩))) =
          evoMul B (fun j => x ⟨A.dim + j.val, by dsimp [directSum]; omega⟩) (fun j => y ⟨A.dim + j.val, by dsimp [directSum]; omega⟩) := by
        funext j
        dsimp [evoMul]
        refine Eq.trans (finSum_add_split (m := A.dim) (n := B.dim) _) ?_
        have hzero : finSum (fun i : Fin A.dim =>
            fMul (fMul (x ⟨i.val, by dsimp [directSum]; omega⟩) (y ⟨i.val, by dsimp [directSum]; omega⟩))
                 ((directSum A B).ω ⟨i.val, by dsimp [directSum]; omega⟩ ⟨A.dim + j.val, by dsimp [directSum]; omega⟩)) = fZero := by
          have hc : finSum (fun i : Fin A.dim =>
              fMul (fMul (x ⟨i.val, by dsimp [directSum]; omega⟩) (y ⟨i.val, by dsimp [directSum]; omega⟩))
                   ((directSum A B).ω ⟨i.val, by dsimp [directSum]; omega⟩ ⟨A.dim + j.val, by dsimp [directSum]; omega⟩)) =
              finSum (fun _ : Fin A.dim => (fZero : K)) := by
            apply finSum_congr; intro i
            dsimp [directSum]
            have hnot : ¬ (A.dim + j.val < A.dim) := by omega
            rw [ditePos i.isLt, diteNeg hnot, fMul_zero]
          rw [hc]; exact finSum_zero
        refine Eq.trans (congrArg (fun z => fAdd z _) hzero) ?_
        rw [fZero_add]
        apply finSum_congr
        intro t
        dsimp [directSum]
        have hnot1 : ¬ (A.dim + t.val < A.dim) := by omega
        have hnot2 : ¬ (A.dim + j.val < A.dim) := by omega
        rw [diteNeg hnot1, diteNeg hnot2]
        congr 2 <;> (apply Fin.ext; dsimp; omega)
      refine Eq.trans (congrFun (congrArg ψ.toFun h1) ⟨k.val - A'.dim, by have := k.isLt; dsimp [directSum] at this; omega⟩) ?_
      rw [ψ.map_mul]
      have hzeroL : finSum (fun i : Fin A'.dim =>
          fMul (fMul
            (if ht : (⟨i.val, by omega⟩ : Fin (A'.dim + B'.dim)).val < A'.dim then φ.toFun (fun i' => x ⟨i'.val, by dsimp [directSum]; omega⟩) ⟨i.val, ht⟩
             else ψ.toFun (fun j' => x ⟨A.dim + j'.val, by dsimp [directSum]; omega⟩) ⟨i.val - A'.dim, by omega⟩)
            (if ht : (⟨i.val, by omega⟩ : Fin (A'.dim + B'.dim)).val < A'.dim then φ.toFun (fun i' => y ⟨i'.val, by dsimp [directSum]; omega⟩) ⟨i.val, ht⟩
             else ψ.toFun (fun j' => y ⟨A.dim + j'.val, by dsimp [directSum]; omega⟩) ⟨i.val - A'.dim, by omega⟩))
            ((directSum A' B').ω ⟨i.val, by dsimp [directSum]; omega⟩ k)) = fZero := by
        have hc : finSum (fun i : Fin A'.dim =>
            fMul (fMul
              (if ht : (⟨i.val, by omega⟩ : Fin (A'.dim + B'.dim)).val < A'.dim then φ.toFun (fun i' => x ⟨i'.val, by dsimp [directSum]; omega⟩) ⟨i.val, ht⟩
               else ψ.toFun (fun j' => x ⟨A.dim + j'.val, by dsimp [directSum]; omega⟩) ⟨i.val - A'.dim, by omega⟩)
              (if ht : (⟨i.val, by omega⟩ : Fin (A'.dim + B'.dim)).val < A'.dim then φ.toFun (fun i' => y ⟨i'.val, by dsimp [directSum]; omega⟩) ⟨i.val, ht⟩
               else ψ.toFun (fun j' => y ⟨A.dim + j'.val, by dsimp [directSum]; omega⟩) ⟨i.val - A'.dim, by omega⟩))
              ((directSum A' B').ω ⟨i.val, by dsimp [directSum]; omega⟩ k)) =
            finSum (fun _ : Fin A'.dim => (fZero : K)) := by
          apply finSum_congr; intro i
          dsimp [directSum]
          simp [i.isLt, hk, fMul_zero]
        rw [hc]; exact finSum_zero
      refine Eq.trans ?_ (congrArg (fun z => fAdd z _) hzeroL.symm)
      rw [fZero_add]
      dsimp [evoMul]
      apply finSum_congr
      intro t
      dsimp [directSum]
      have hnot : ¬ (A'.dim + t.val < A'.dim) := by omega
      rw [diteNeg hnot, diteNeg hnot, diteNeg hnot, diteNeg hk]
      have ht : (⟨A'.dim + t.val - A'.dim, by omega⟩ : Fin B'.dim) = t := Fin.ext (by dsimp; omega)
      rw [ht]

/-- Congruence of `tensorProd` on the left factor. -/
def tensorProd_congr_left {A A' B : NDEvoAlg K} (φ : AlgIso A A') :
    AlgIso (tensorProd A B) (tensorProd A' B) where
  toFun := fun x k => φ.toFun (fun i => x (pairIdx i (sndIdx k))) (fstIdx k)
  invFun := fun y k => φ.invFun (fun i => y (pairIdx i (sndIdx k))) (fstIdx k)
  left_inv := fun x => by
    funext k
    dsimp
    have h1 : (fun i : Fin A'.dim => φ.toFun (fun i' => x (pairIdx i' (sndIdx (pairIdx i (sndIdx k))))) (fstIdx (pairIdx i (sndIdx k)))) =
        φ.toFun (fun i' => x (pairIdx i' (sndIdx k))) := by
      funext i; rw [fst_pairIdx, snd_pairIdx]
    rw [h1, φ.left_inv]
    exact congrArg x (pairIdx_fst_snd k)
  right_inv := fun y => by
    funext k
    dsimp
    have h1 : (fun i : Fin A.dim => φ.invFun (fun i' => y (pairIdx i' (sndIdx (pairIdx i (sndIdx k))))) (fstIdx (pairIdx i (sndIdx k)))) =
        φ.invFun (fun i' => y (pairIdx i' (sndIdx k))) := by
      funext i; rw [fst_pairIdx, snd_pairIdx]
    rw [h1, φ.right_inv]
    exact congrArg y (pairIdx_fst_snd k)
  map_add := fun x y => by
    funext k
    exact congrFun (φ.map_add _ _) (fstIdx k)
  map_smul := fun c x => by
    funext k
    exact congrFun (φ.map_smul c _) (fstIdx k)
  map_mul := fun x y => by
    funext k
    dsimp [evoMul, tensorProd]
    have hprodSum : ∀ {m n : Nat} (f : Fin m → Fin n → K),
        finSum (fun t : Fin (m * n) => f (fstIdx t) (sndIdx t)) =
        finSum (fun j : Fin n => finSum (fun i : Fin m => f i j)) := by
      intro m n f
      induction m with
      | zero =>
        have hL : finSum (fun t : Fin (0 * n) => f (fstIdx t) (sndIdx t)) = fZero := by
          have hbij := finSum_bij
            (e := fun i : Fin 0 => Fin.elim0 i)
            (eInv := fun t : Fin (0 * n) => Fin.elim0 (Nat.zero_mul n ▸ t))
            (fun i => Fin.elim0 i)
            (fun t => Fin.elim0 (Nat.zero_mul n ▸ t))
            (fun t : Fin (0 * n) => f (fstIdx t) (sndIdx t))
          rw [← hbij]; rfl
        rw [hL]; symm; exact finSum_zero
      | succ m ih =>
        have hmul : (m + 1) * n = m * n + n := by rw [Nat.add_mul, Nat.one_mul]
        let castFin : Fin (m * n + n) → Fin ((m + 1) * n) := fun t => ⟨t.val, by omega⟩
        let uncastFin : Fin ((m + 1) * n) → Fin (m * n + n) := fun t => ⟨t.val, by omega⟩
        rw [← finSum_bij castFin uncastFin (fun _ => Fin.ext rfl) (fun _ => Fin.ext rfl)]
        rw [finSum_add_split (m := m * n) (n := n)]
        have hfirst : finSum (fun t : Fin (m * n) =>
            f (fstIdx (castFin ⟨t.val, by omega⟩)) (sndIdx (castFin ⟨t.val, by omega⟩))) =
            finSum (fun j : Fin n => finSum (fun i : Fin m => f i.castSucc j)) := by
          rw [← ih (fun i j => f i.castSucc j)]
          apply finSum_congr; intro t
          rfl
        have hsecond : finSum (fun j : Fin n =>
            f (fstIdx (castFin ⟨m * n + j.val, by omega⟩))
              (sndIdx (castFin ⟨m * n + j.val, by omega⟩))) =
            finSum (fun j : Fin n => f (Fin.last m) j) := by
          apply finSum_congr; intro j
          have h1 : fstIdx (castFin ⟨m * n + j.val, by omega⟩) = Fin.last m :=
            fst_pairIdx (Fin.last m) j
          have h2 : sndIdx (castFin ⟨m * n + j.val, by omega⟩) = j :=
            snd_pairIdx (Fin.last m) j
          rw [h1, h2]
        rw [hfirst, hsecond, ← finSum_add]
        apply finSum_congr; intro j
        rfl
    have hLHS : (fun i : Fin A.dim =>
        finSum (fun t : Fin (A.dim * B.dim) =>
          fMul (fMul (x t) (y t))
               (fMul (A.ω (fstIdx t) (fstIdx (pairIdx i (sndIdx k))))
                     (B.ω (sndIdx t) (sndIdx (pairIdx i (sndIdx k))))))) =
        linComb (fun j : Fin B.dim => B.ω j (sndIdx k))
          (fun j => evoMul A (fun i' => x (pairIdx i' j)) (fun i' => y (pairIdx i' j))) := by
      funext i
      rw [fst_pairIdx, snd_pairIdx]
      have h := hprodSum (m := A.dim) (n := B.dim) (fun i' j =>
        fMul (fMul (x (pairIdx i' j)) (y (pairIdx i' j)))
             (fMul (A.ω i' i) (B.ω j (sndIdx k))))
      have hcongr : finSum (fun t : Fin (A.dim * B.dim) =>
          fMul (fMul (x t) (y t)) (fMul (A.ω (fstIdx t) i) (B.ω (sndIdx t) (sndIdx k)))) =
          finSum (fun t : Fin (A.dim * B.dim) =>
          fMul (fMul (x (pairIdx (fstIdx t) (sndIdx t))) (y (pairIdx (fstIdx t) (sndIdx t))))
               (fMul (A.ω (fstIdx t) i) (B.ω (sndIdx t) (sndIdx k)))) := by
        apply finSum_congr; intro t; rw [pairIdx_fst_snd]
      rw [hcongr, h]
      dsimp [linComb, evoMul]
      apply finSum_congr; intro j
      rw [← finSum_mul_left]
      apply finSum_congr; intro i'
      rw [fMul_comm (B.ω j (sndIdx k)), ← fMul_assoc]
    rw [hLHS]
    have hlin := congrFun (linIso_map_linComb φ.toLinIso
      (fun j : Fin B.dim => B.ω j (sndIdx k))
      (fun j => evoMul A (fun i' => x (pairIdx i' j)) (fun i' => y (pairIdx i' j)))) (fstIdx k)
    change φ.toLinIso.toFun _ (fstIdx k) = _
    rw [hlin]
    dsimp [linComb, AlgIso.toLinIso]
    have hRHS := hprodSum (m := A'.dim) (n := B.dim) (fun i' j =>
      fMul (fMul (φ.toFun (fun i0 => x (pairIdx i0 j)) i')
                 (φ.toFun (fun i0 => y (pairIdx i0 j)) i'))
           (fMul (A'.ω i' (fstIdx k)) (B.ω j (sndIdx k))))
    rw [hRHS]
    apply finSum_congr; intro j
    rw [φ.map_mul]
    dsimp [evoMul]
    rw [← finSum_mul_left]
    apply finSum_congr; intro i'
    rw [fMul_comm (B.ω j (sndIdx k)), fMul_assoc]

def tensorProd_congr {A A' B B' : NDEvoAlg K}
    (φ : AlgIso A A') (ψ : AlgIso B B') : AlgIso (tensorProd A B) (tensorProd A' B') :=
  (tensorProd_congr_left φ).trans
    ((tensorProd_comm A' B).trans
      ((tensorProd_congr_left ψ).trans (tensorProd_comm B' A')))

/-! ## Section 4: Associated Digraph, Connected Components, and Direct Summand Theorem -/

theorem algIso_map_zero {A B : NDEvoAlg K} (φ : AlgIso A B) :
    φ.toFun (vecZero A.dim) = vecZero B.dim :=
  linIso_map_zero φ.toLinIso

theorem algIso_map_linComb {A B : NDEvoAlg K} {k : Nat} (φ : AlgIso A B)
    (c : Fin k → K) (v : Fin k → Fin A.dim → K) :
    φ.toFun (linComb c v) = linComb c (fun i => φ.toFun (v i)) :=
  linIso_map_linComb φ.toLinIso c v

/-- Restricting a finite sum to an injective image containing the support of `f`. -/
theorem finSum_sublist {m n : Nat} (g : Fin m → Fin n) (f : Fin n → K)
    (hginj : ∀ a b : Fin m, g a = g b → a = b)
    (hsupp : ∀ t : Fin n, f t ≠ fZero → ∃ a : Fin m, g a = t) :
    finSum (fun a : Fin m => f (g a)) = finSum f := by
  have h1 : ∀ r : Nat, ∀ g' : Fin r → Fin n,
      (∀ a b : Fin r, g' a = g' b → a = b) →
      finSum (fun a : Fin r => f (g' a)) =
        finSum (fun t : Fin n => if ∃ a : Fin r, g' a = t then f t else fZero) := by
    intro r
    induction r with
    | zero =>
      intro g' _
      simp only [finSum]; symm
      have hc' : finSum (fun t : Fin n => if ∃ a : Fin 0, g' a = t then f t else fZero) =
          finSum (fun _ : Fin n => (fZero : K)) := by
        apply finSum_congr; intro t
        have : ¬ ∃ a : Fin 0, g' a = t := fun ⟨a, _⟩ => Fin.elim0 a
        simp [this]
      rw [hc']; exact finSum_zero
    | succ r ih =>
      intro g' hginj'
      simp only [finSum]
      have hginj2 : ∀ a b : Fin r, g' a.castSucc = g' b.castSucc → a = b := by
        intro a b heq
        exact Fin.ext (by simpa using congrArg Fin.val (hginj' a.castSucc b.castSucc heq))
      rw [ih (fun a => g' a.castSucc) hginj2]
      have hdisj' : ∀ t : Fin n,
          (if ∃ a : Fin (r + 1), g' a = t then f t else fZero) =
          fAdd (if ∃ a : Fin r, g' a.castSucc = t then f t else fZero)
               (if t = g' (Fin.last r) then f (g' (Fin.last r)) else fZero) := by
        intro t
        by_cases ht : t = g' (Fin.last r)
        · subst ht
          have hno : ¬ ∃ a : Fin r, g' a.castSucc = g' (Fin.last r) := by
            rintro ⟨a, ha⟩
            have := congrArg Fin.val (hginj' a.castSucc (Fin.last r) ha)
            simp only [Fin.val_castSucc, Fin.val_last] at this; omega
          have hyes : ∃ a : Fin (r + 1), g' a = g' (Fin.last r) := ⟨Fin.last r, rfl⟩
          simp [hyes, hno, fZero_add]
        · have heqv : (∃ a : Fin (r + 1), g' a = t) ↔ (∃ a : Fin r, g' a.castSucc = t) := by
            constructor
            · rintro ⟨a, ha⟩
              by_cases hlast : a = Fin.last r
              · subst hlast; exact absurd ha.symm ht
              · have hlt : a.val < r := by
                  have := a.isLt; have hne : a.val ≠ r := fun hv => hlast (Fin.ext hv); omega
                exact ⟨⟨a.val, hlt⟩, ha⟩
            · rintro ⟨a, ha⟩; exact ⟨a.castSucc, ha⟩
          by_cases hex : ∃ a : Fin r, g' a.castSucc = t
          · have h1 := heqv.mpr hex; simp [ht, hex, h1, fAdd_zero]
          · have h1 : ¬ ∃ a : Fin (r + 1), g' a = t := fun h' => hex (heqv.mp h')
            simp [ht, hex, h1, fAdd_zero]
      rw [finSum_congr hdisj', finSum_add, finSum_single]
  rw [h1 m g hginj]
  apply finSum_congr; intro t
  by_cases hex : ∃ a : Fin m, g a = t
  · simp [hex]
  · simp only [hex, ite_false]
    by_cases hft : f t = fZero
    · exact hft.symm
    · exact absurd (hsupp t hft) hex

def Adj (A : NDEvoAlg K) (i j : Fin A.dim) : Prop :=
  A.ω i j ≠ fZero ∨ A.ω j i ≠ fZero

theorem adj_symm {A : NDEvoAlg K} {i j : Fin A.dim} (h : Adj A i j) : Adj A j i :=
  h.elim Or.inr Or.inl

inductive Reach (A : NDEvoAlg K) : Fin A.dim → Fin A.dim → Prop where
  | refl (i : Fin A.dim) : Reach A i i
  | step {i j k : Fin A.dim} : Reach A i j → Adj A j k → Reach A i k

theorem reach_trans {A : NDEvoAlg K} {i j k : Fin A.dim}
    (h1 : Reach A i j) (h2 : Reach A j k) : Reach A i k := by
  induction h2 with
  | refl => exact h1
  | step _ hadj ih => exact Reach.step ih hadj

theorem reach_symm {A : NDEvoAlg K} {i j : Fin A.dim} (h : Reach A i j) : Reach A j i := by
  induction h with
  | refl => exact Reach.refl _
  | step _ hadj ih => exact reach_trans (Reach.step (Reach.refl _) (adj_symm hadj)) ih

def IsConnected (A : NDEvoAlg K) : Prop :=
  A.dim > 0 ∧ ∀ i j : Fin A.dim, Reach A i j

def AdjClosed (A : NDEvoAlg K) (P : Fin A.dim → Prop) : Prop :=
  ∀ i j : Fin A.dim, P i → Adj A i j → P j

theorem adjClosed_not {A : NDEvoAlg K} {P : Fin A.dim → Prop} (hP : AdjClosed A P) :
    AdjClosed A (fun i => ¬ P i) := by
  intro i j hni hadj hpj
  exact hni (hP j i hpj (adj_symm hadj))

theorem adjClosed_reach {A : NDEvoAlg K} {P : Fin A.dim → Prop} (hP : AdjClosed A P)
    {i j : Fin A.dim} (hi : P i) (hr : Reach A i j) : P j := by
  induction hr with
  | refl => exact hi
  | step _ hadj ih => exact hP _ _ ih hadj

theorem reach_adjClosed (A : NDEvoAlg K) (r : Fin A.dim) : AdjClosed A (Reach A r) :=
  fun _ _ h hadj => Reach.step h hadj

/-! ### Classical Filtered Sublists of `Fin n` -/

noncomputable local instance instDecProp (p : Prop) : Decidable p :=
  Classical.propDecidable p

noncomputable def filtList {n : Nat} (P : Fin n → Prop) : List (Fin n) :=
  (List.finRange n).filter (fun i => decide (P i))

theorem mem_filtList {n : Nat} (P : Fin n → Prop) (i : Fin n) :
    i ∈ filtList P ↔ P i := by
  unfold filtList
  rw [List.mem_filter]
  constructor
  · intro ⟨_, hd⟩
    exact of_decide_eq_true hd
  · intro hp
    exact ⟨List.mem_finRange i, decide_eq_true hp⟩

theorem filtList_get_prop {n : Nat} (P : Fin n → Prop) (idx : Fin (filtList P).length) :
    P ((filtList P).get idx) :=
  (mem_filtList P _).mp (List.get_mem (filtList P) idx)

theorem pairwise_filter {α : Type} {R : α → α → Prop} {l : List α} (p : α → Bool)
    (h : l.Pairwise R) : (l.filter p).Pairwise R := by
  induction h with
  | nil => exact List.Pairwise.nil
  | cons ha _ ih =>
    simp only [List.filter_cons]
    cases p _
    · exact ih
    · exact List.Pairwise.cons (fun b hb => ha b (List.mem_filter.mp hb).1) ih

theorem pairwise_lt_get {n : Nat} {l : List (Fin n)}
    (h : l.Pairwise (fun a b : Fin n => a.val < b.val))
    {i j : Fin l.length} (hij : i.val < j.val) : (l.get i).val < (l.get j).val := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    cases h with
    | cons hx hxs =>
      match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => omega
      | ⟨0, _⟩, ⟨j' + 1, hj⟩ =>
        exact hx _ (List.get_mem xs ⟨j', by simp at hj; omega⟩)
      | ⟨i' + 1, hi⟩, ⟨0, _⟩ => dsimp at hij; omega
      | ⟨i' + 1, hi⟩, ⟨j' + 1, hj⟩ =>
        exact ih hxs (i := ⟨i', by simp at hi; omega⟩) (j := ⟨j', by simp at hj; omega⟩) (by dsimp at hij ⊢; omega)

theorem finRange_pairwise_lt (n : Nat) :
    (List.finRange n).Pairwise (fun a b : Fin n => a.val < b.val) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [List.finRange_succ]
    refine List.Pairwise.cons ?_ ?_
    · intro b hb
      rw [List.mem_map] at hb
      rcases hb with ⟨a, _, rfl⟩
      simp
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun {a b} hab => Nat.succ_lt_succ hab) ih

theorem filtList_get_inj {n : Nat} (P : Fin n → Prop) {a b : Fin (filtList P).length}
    (h : (filtList P).get a = (filtList P).get b) : a = b := by
  have hp : (filtList P).Pairwise (fun x y : Fin n => x.val < y.val) :=
    pairwise_filter _ (finRange_pairwise_lt n)
  by_cases hlt : a.val < b.val
  · have := pairwise_lt_get hp hlt; rw [h] at this; omega
  · by_cases hgt : b.val < a.val
    · have := pairwise_lt_get hp hgt; rw [h] at this; omega
    · exact Fin.ext (by omega)

theorem exists_filtList_get {n : Nat} (P : Fin n → Prop) {i : Fin n} (hi : P i) :
    ∃ a : Fin (filtList P).length, (filtList P).get a = i :=
  List.mem_iff_get.mp ((mem_filtList P i).mpr hi)

theorem filtList_length_add_not {n : Nat} (P : Fin n → Prop) :
    (filtList P).length + (filtList (fun i => ¬ P i)).length = n := by
  have h1 : ∀ (l : List (Fin n)),
      (l.filter (fun i => @decide (P i) (instDecProp (P i)))).length +
      (l.filter (fun i => @decide (¬ P i) (instDecProp (¬ P i)))).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.filter_cons]
      by_cases hx : P x
      · have hd1 : @decide (P x) (instDecProp (P x)) = true := @decide_eq_true (P x) (instDecProp (P x)) hx
        have hd2 : @decide (¬ P x) (instDecProp (¬ P x)) = false := @decide_eq_false (¬ P x) (instDecProp (¬ P x)) (fun h => h hx)
        rw [hd1, hd2]; simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · have hd1 : @decide (P x) (instDecProp (P x)) = false := @decide_eq_false (P x) (instDecProp (P x)) hx
        have hd2 : @decide (¬ P x) (instDecProp (¬ P x)) = true := @decide_eq_true (¬ P x) (instDecProp (¬ P x)) hx
        rw [hd1, hd2]; simp only [ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
  unfold filtList
  exact Eq.trans (h1 (List.finRange n)) (List.length_finRange)

private theorem filter_length_cov {n : Nat} (P Q : Fin n → Prop) (l : List (Fin n))
    (hcov : ∀ x ∈ l, P x ∨ Q x) :
    l.length ≤ (l.filter (fun i => decide (P i))).length + (l.filter (fun i => decide (Q i))).length := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons y ys ihy =>
    have hys := ihy (fun z hz => hcov z (List.mem_cons_of_mem y hz))
    cases hcov y (List.mem_cons_self ..) with
    | inl hp =>
      by_cases hq : Q y <;> (simp [hp, hq]; omega)
    | inr hq =>
      by_cases hp : P y <;> (simp [hp, hq]; omega)

theorem filtList_length_union_bound {n : Nat} (P Q : Fin n → Prop)
    (hcov : ∀ i : Fin n, P i ∨ Q i) (hboth : ∃ i : Fin n, P i ∧ Q i) :
    n + 1 ≤ (filtList P).length + (filtList Q).length := by
  have h1 : ∀ (l : List (Fin n)),
      (∀ x ∈ l, P x ∨ Q x) →
      (∃ x ∈ l, P x ∧ Q x) →
      l.length + 1 ≤
        (l.filter (fun i => decide (P i))).length +
        (l.filter (fun i => decide (Q i))).length := by
    intro l
    induction l with
    | nil => intro _ ⟨x, hx, _⟩; exact absurd hx List.not_mem_nil
    | cons x xs ih =>
      intro hcov' hex
      have hcov_xs : ∀ y ∈ xs, P y ∨ Q y := fun y hy => hcov' y (List.mem_cons_of_mem x hy)
      have hge_xs := filter_length_cov P Q xs hcov_xs
      by_cases hxb : P x ∧ Q x
      · simp [hxb.1, hxb.2]; omega
      · have hex_xs : ∃ y ∈ xs, P y ∧ Q y := by
          rcases hex with ⟨y, hy, hpy, hqy⟩
          cases List.mem_cons.mp hy with
          | inl heq => subst heq; exact absurd ⟨hpy, hqy⟩ hxb
          | inr hmem => exact ⟨y, hmem, hpy, hqy⟩
        have hih := ih hcov_xs hex_xs
        cases hcov' x (List.mem_cons_self ..) with
        | inl hp =>
          have hnq : ¬ Q x := fun hq => hxb ⟨hp, hq⟩
          simp [hp, hnq]; omega
        | inr hq =>
          have hnp : ¬ P x := fun hp => hxb ⟨hp, hq⟩
          simp [hnp, hq]; omega
  unfold filtList
  have hlen : n + 1 = (List.finRange n).length + 1 := by simp
  rw [hlen]
  apply h1 (List.finRange n)
  · intro x _; exact hcov x
  · rcases hboth with ⟨x, hpx, hqx⟩; exact ⟨x, List.mem_finRange x, hpx, hqx⟩

/-! ### Subalgebra on an `Adj`-Closed Subset and Direct-Sum Splitting -/

noncomputable def subAlg (A : NDEvoAlg K) (P : Fin A.dim → Prop) (hP : AdjClosed A P) : NDEvoAlg K where
  dim := (filtList P).length
  ω := fun a b => A.ω ((filtList P).get a) ((filtList P).get b)
  nondeg := fun a => by
    let i := (filtList P).get a
    rcases A.nondeg i with ⟨j, hj⟩
    have hpi : P i := filtList_get_prop P a
    have hpj : P j := hP i j hpi (Or.inl hj)
    rcases exists_filtList_get P hpj with ⟨b, hb⟩
    refine ⟨b, ?_⟩
    rw [hb]; exact hj

noncomputable def algIso_directSum_subAlg (A : NDEvoAlg K) (P : Fin A.dim → Prop) (hP : AdjClosed A P) :
    AlgIso (directSum (subAlg A P hP) (subAlg A (fun i => ¬ P i) (adjClosed_not hP))) A := by
  let S1 := subAlg A P hP
  let S2 := subAlg A (fun i => ¬ P i) (adjClosed_not hP)
  have hS2 : S2.dim = (filtList (fun i => ¬ P i)).length := rfl
  let e : Fin (S1.dim + S2.dim) → Fin A.dim := fun k =>
    if hk : k.val < S1.dim then
      (filtList P).get ⟨k.val, hk⟩
    else
      (filtList (fun i => ¬ P i)).get ⟨k.val - S1.dim, by have := k.isLt; omega⟩
  let eInv : Fin A.dim → Fin (S1.dim + S2.dim) := fun i =>
    if hi : P i then
      let a := Classical.choose (exists_filtList_get P hi)
      ⟨a.val, by have := a.isLt; dsimp [S1, subAlg]; omega⟩
    else
      let b := Classical.choose (exists_filtList_get (fun j => ¬ P j) hi)
      ⟨S1.dim + b.val, by have := b.isLt; dsimp [S2, subAlg]; omega⟩
  have hL : ∀ k, eInv (e k) = k := by
    intro k
    dsimp only [e, eInv]
    by_cases hk : k.val < S1.dim
    · simp only [hk, dite_true]
      have hp : P ((filtList P).get ⟨k.val, hk⟩) := filtList_get_prop P ⟨k.val, hk⟩
      simp only [hp, dite_true]
      have hget := Classical.choose_spec (exists_filtList_get P hp)
      have heq := filtList_get_inj P hget
      exact Fin.ext (by simpa using congrArg Fin.val heq)
    · simp only [hk, dite_false]
      have hnp : ¬ P ((filtList (fun i => ¬ P i)).get ⟨k.val - S1.dim, by have := k.isLt; omega⟩) :=
        filtList_get_prop (fun i => ¬ P i) ⟨k.val - S1.dim, by have := k.isLt; omega⟩
      simp only [hnp, dite_false]
      have hget := Classical.choose_spec (exists_filtList_get (fun j => ¬ P j) hnp)
      have heq := filtList_get_inj (fun j => ¬ P j) hget
      have hval := congrArg Fin.val heq
      apply Fin.ext; dsimp at *; omega
  have hR : ∀ i, e (eInv i) = i := by
    intro i
    dsimp only [e, eInv]
    by_cases hi : P i
    · simp only [hi, dite_true]
      have ha := (Classical.choose (exists_filtList_get P hi)).isLt
      have hlt : (Classical.choose (exists_filtList_get P hi)).val < S1.dim := ha
      simp only [hlt, dite_true]
      exact Classical.choose_spec (exists_filtList_get P hi)
    · simp only [hi, dite_false]
      have hnot : ¬ (S1.dim + (Classical.choose (exists_filtList_get (fun j => ¬ P j) hi)).val < S1.dim) :=
        Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp only [hnot, dite_false]
      have hspec := Classical.choose_spec (exists_filtList_get (fun j => ¬ P j) hi)
      have hidx : (⟨S1.dim + (Classical.choose (exists_filtList_get (fun j => ¬ P j) hi)).val - S1.dim, by
          have := (Classical.choose (exists_filtList_get (fun j => ¬ P j) hi)).isLt; dsimp [S2, subAlg]; omega⟩ : Fin (filtList (fun j => ¬ P j)).length) =
          Classical.choose (exists_filtList_get (fun j => ¬ P j) hi) :=
        Fin.ext (by dsimp; omega)
      exact Eq.trans (congrArg (filtList (fun j => ¬ P j)).get hidx) hspec
  refine algIsoOfIndexBij e eInv hL hR (fun i j => ?_)
  have hilt : i.val < (filtList P).length + (filtList (fun t => ¬ P t)).length := i.isLt
  have hjlt : j.val < (filtList P).length + (filtList (fun t => ¬ P t)).length := j.isLt
  dsimp only [directSum, e, S1, S2, subAlg]
  by_cases hi : i.val < (filtList P).length <;> by_cases hj : j.val < (filtList P).length
  · simp [hi, hj]
  · simp [hi, hj]
    have hpi : P ((filtList P).get ⟨i.val, hi⟩) := filtList_get_prop P ⟨i.val, hi⟩
    have hnj : ¬ P ((filtList (fun t => ¬ P t)).get ⟨j.val - (filtList P).length, by omega⟩) :=
      filtList_get_prop (fun t => ¬ P t) _
    symm
    by_cases h0 : A.ω ((filtList P).get ⟨i.val, hi⟩) ((filtList (fun t => ¬ P t)).get ⟨j.val - (filtList P).length, by omega⟩) = fZero
    · exact h0
    · exact absurd (hP _ _ hpi (Or.inl h0)) hnj
  · simp [hi, hj]
    have hni : ¬ P ((filtList (fun t => ¬ P t)).get ⟨i.val - (filtList P).length, by omega⟩) :=
      filtList_get_prop (fun t => ¬ P t) _
    have hpj : P ((filtList P).get ⟨j.val, hj⟩) := filtList_get_prop P ⟨j.val, hj⟩
    symm
    by_cases h0 : A.ω ((filtList (fun t => ¬ P t)).get ⟨i.val - (filtList P).length, by omega⟩) ((filtList P).get ⟨j.val, hj⟩) = fZero
    · exact h0
    · exact absurd (hP _ _ hpj (Or.inr h0)) hni
  · simp [hi, hj]

/-! ### Direct Summand Partition Theorem -/

def inlVec {A B : NDEvoAlg K} (a : Fin A.dim → K) : Fin (directSum A B).dim → K :=
  fun k => if hk : k.val < A.dim then a ⟨k.val, hk⟩ else fZero

def inrVec {A B : NDEvoAlg K} (b : Fin B.dim → K) : Fin (directSum A B).dim → K :=
  fun k => if hk : k.val < A.dim then fZero else b ⟨k.val - A.dim, by have := k.isLt; dsimp [directSum] at this; omega⟩

def projL {A B : NDEvoAlg K} (v : Fin (directSum A B).dim → K) : Fin A.dim → K :=
  fun i => v ⟨i.val, by dsimp [directSum]; omega⟩

def projR {A B : NDEvoAlg K} (v : Fin (directSum A B).dim → K) : Fin B.dim → K :=
  fun j => v ⟨A.dim + j.val, by dsimp [directSum]; omega⟩

theorem vec_eq_inl_add_inr {A B : NDEvoAlg K} (v : Fin (directSum A B).dim → K) :
    v = vecAdd (inlVec (A := A) (B := B) (projL v)) (inrVec (A := A) (B := B) (projR v)) := by
  funext k
  dsimp [vecAdd, inlVec, inrVec, projL, projR]
  by_cases hk : k.val < A.dim
  · simp [hk, fAdd_zero]
  · simp [hk, fZero_add]
    exact congrArg v (Fin.ext (by dsimp; omega))

theorem projL_evoMul {A B : NDEvoAlg K} (u v : Fin (directSum A B).dim → K) :
    projL (evoMul (directSum A B) u v) = evoMul A (projL u) (projL v) := by
  funext i
  dsimp [projL, evoMul]
  refine Eq.trans (finSum_add_split (m := A.dim) (n := B.dim) _) ?_
  have hz : finSum (fun j : Fin B.dim =>
      fMul (fMul (u ⟨A.dim + j.val, by dsimp [directSum]; omega⟩) (v ⟨A.dim + j.val, by dsimp [directSum]; omega⟩))
           ((directSum A B).ω ⟨A.dim + j.val, by dsimp [directSum]; omega⟩ ⟨i.val, by dsimp [directSum]; omega⟩)) = fZero := by
    have hc : finSum (fun j : Fin B.dim =>
        fMul (fMul (u ⟨A.dim + j.val, by dsimp [directSum]; omega⟩) (v ⟨A.dim + j.val, by dsimp [directSum]; omega⟩))
             ((directSum A B).ω ⟨A.dim + j.val, by dsimp [directSum]; omega⟩ ⟨i.val, by dsimp [directSum]; omega⟩)) =
        finSum (fun _ : Fin B.dim => (fZero : K)) := by
      apply finSum_congr; intro j
      dsimp [directSum]
      have hnot : ¬ (A.dim + j.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp [hnot, i.isLt, fMul_zero]
    rw [hc]; exact finSum_zero
  refine Eq.trans (congrArg (fAdd _) hz) ?_
  rw [fAdd_zero]
  apply finSum_congr; intro t
  dsimp [directSum]
  simp [t.isLt, i.isLt]

theorem projR_evoMul {A B : NDEvoAlg K} (u v : Fin (directSum A B).dim → K) :
    projR (evoMul (directSum A B) u v) = evoMul B (projR u) (projR v) := by
  funext j
  dsimp [projR, evoMul]
  refine Eq.trans (finSum_add_split (m := A.dim) (n := B.dim) _) ?_
  have hz : finSum (fun i : Fin A.dim =>
      fMul (fMul (u ⟨i.val, by dsimp [directSum]; omega⟩) (v ⟨i.val, by dsimp [directSum]; omega⟩))
           ((directSum A B).ω ⟨i.val, by dsimp [directSum]; omega⟩ ⟨A.dim + j.val, by dsimp [directSum]; omega⟩)) = fZero := by
    have hc : finSum (fun i : Fin A.dim =>
        fMul (fMul (u ⟨i.val, by dsimp [directSum]; omega⟩) (v ⟨i.val, by dsimp [directSum]; omega⟩))
             ((directSum A B).ω ⟨i.val, by dsimp [directSum]; omega⟩ ⟨A.dim + j.val, by dsimp [directSum]; omega⟩)) =
        finSum (fun _ : Fin A.dim => (fZero : K)) := by
      apply finSum_congr; intro i
      dsimp [directSum]
      have hnot : ¬ (A.dim + j.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp [i.isLt, hnot, fMul_zero]
    rw [hc]; exact finSum_zero
  refine Eq.trans (congrArg (fun z => fAdd z _) hz) ?_
  rw [fZero_add]
  apply finSum_congr; intro t
  dsimp [directSum]
  have hnot1 : ¬ (A.dim + t.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
  have hnot2 : ¬ (A.dim + j.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
  simp only [hnot1, hnot2, dite_false]
  congr 2 <;> (apply Fin.ext; dsimp; omega)

/-- Direct Summand Partition Theorem:
    Any algebra isomorphism `A ⊕ B ≃ E` with `E` non-degenerate partitions the
    natural basis of `E` into two `Adj E`-closed subsets isomorphic to `A` and `B`. -/
theorem direct_summand_partition (A B E : NDEvoAlg K) (φ : AlgIso (directSum A B) E) :
    ∃ (P : Fin E.dim → Prop) (hP : AdjClosed E P),
      Nonempty (AlgIso A (subAlg E P hP)) ∧
      Nonempty (AlgIso B (subAlg E (fun i => ¬ P i) (adjClosed_not hP))) := by
  let ψ := φ.symm
  let p : Fin E.dim → Fin A.dim → K := fun k => projL (ψ.toFun (basisVec k))
  let c : Fin E.dim → Fin B.dim → K := fun k => projR (ψ.toFun (basisVec k))
  let P : Fin E.dim → Prop := fun k => p k ≠ vecZero A.dim
  let Q : Fin E.dim → Prop := fun k => c k ≠ vecZero B.dim
  -- Orthogonal products
  have hp_orth : ∀ k l : Fin E.dim, k ≠ l → evoMul A (p k) (p l) = vecZero A.dim := by
    intro k l hne
    have h1 : evoMul (directSum A B) (ψ.toFun (basisVec k)) (ψ.toFun (basisVec l)) =
        vecZero (directSum A B).dim := by
      rw [← ψ.map_mul, evoMul_basis_ne E hne, algIso_map_zero ψ]
    have h2 := congrArg projL h1
    rw [projL_evoMul] at h2
    exact h2
  have hc_orth : ∀ k l : Fin E.dim, k ≠ l → evoMul B (c k) (c l) = vecZero B.dim := by
    intro k l hne
    have h1 : evoMul (directSum A B) (ψ.toFun (basisVec k)) (ψ.toFun (basisVec l)) =
        vecZero (directSum A B).dim := by
      rw [← ψ.map_mul, evoMul_basis_ne E hne, algIso_map_zero ψ]
    have h2 := congrArg projR h1
    rw [projR_evoMul] at h2
    exact h2
  -- Non-zero squares for non-zero components
  have hp_sq : ∀ k : Fin E.dim, P k → evoMul A (p k) (p k) ≠ vecZero A.dim := by
    intro k hpk hsq
    apply hpk
    apply evoAnn_zero A (p k)
    intro a
    let u := φ.toFun (inlVec (A := A) (B := B) a)
    have hu : u = linComb u (fun l => basisVec l) := by
      funext j; exact vec_eq_linComb_basis u j
    have ha_eq : inlVec (A := A) (B := B) a = linComb u (fun l => ψ.toFun (basisVec l)) := by
      have h1 : ψ.toFun u = inlVec (A := A) (B := B) a := φ.left_inv _
      have h2 := congrArg ψ.toFun hu
      rw [h1, algIso_map_linComb ψ] at h2
      exact h2
    have ha_proj : a = linComb u p := by
      funext i
      have h1 := congrFun ha_eq ⟨i.val, by dsimp [directSum]; omega⟩
      dsimp [inlVec] at h1
      simp only [i.isLt] at h1
      exact h1
    rw [ha_proj, evoMul_linComb_right]
    funext j
    dsimp [linComb, vecZero]
    have hc0 : finSum (fun l : Fin E.dim => fMul (u l) (evoMul A (p k) (p l) j)) =
        finSum (fun _ : Fin E.dim => (fZero : K)) := by
      apply finSum_congr; intro l
      by_cases hl : k = l
      · subst hl; rw [hsq]; exact fMul_zero _
      · rw [hp_orth k l hl]; exact fMul_zero _
    rw [hc0]; exact finSum_zero
  have hc_sq : ∀ k : Fin E.dim, Q k → evoMul B (c k) (c k) ≠ vecZero B.dim := by
    intro k hqk hsq
    apply hqk
    apply evoAnn_zero B (c k)
    intro b
    let u := φ.toFun (inrVec (A := A) (B := B) b)
    have hu : u = linComb u (fun l => basisVec l) := by
      funext j; exact vec_eq_linComb_basis u j
    have hb_eq : inrVec (A := A) (B := B) b = linComb u (fun l => ψ.toFun (basisVec l)) := by
      have h1 : ψ.toFun u = inrVec (A := A) (B := B) b := φ.left_inv _
      have h2 := congrArg ψ.toFun hu
      rw [h1, algIso_map_linComb ψ] at h2
      exact h2
    have hb_proj : b = linComb u c := by
      funext j
      have h1 := congrFun hb_eq ⟨A.dim + j.val, by dsimp [directSum]; omega⟩
      dsimp [inrVec] at h1
      have hnot : ¬ (A.dim + j.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp only [hnot, dite_false] at h1
      have hj : (⟨A.dim + j.val - A.dim, by omega⟩ : Fin B.dim) = j := Fin.ext (by dsimp; omega)
      rw [hj] at h1
      exact h1
    rw [hb_proj, evoMul_linComb_right]
    funext j
    dsimp [linComb, vecZero]
    have hc0 : finSum (fun l : Fin E.dim => fMul (u l) (evoMul B (c k) (c l) j)) =
        finSum (fun _ : Fin E.dim => (fZero : K)) := by
      apply finSum_congr; intro l
      by_cases hl : k = l
      · subst hl; rw [hsq]; exact fMul_zero _
      · rw [hc_orth k l hl]; exact fMul_zero _
    rw [hc0]; exact finSum_zero
  -- Linear independence of `{p k : P k}` and `{c k : Q k}`
  have hp_li : LinearIndependent (fun a : Fin (filtList P).length => p ((filtList P).get a)) := by
    intro coeffs hzero a
    have hcomb : linComb coeffs (fun idx => p ((filtList P).get idx)) = vecZero A.dim := by
      funext j; exact hzero j
    have hmul := congrArg (fun v => evoMul A v (p ((filtList P).get a))) hcomb
    rw [evoMul_zero_left, evoMul_linComb_left] at hmul
    have hka := filtList_get_prop P a
    have hsq := hp_sq ((filtList P).get a) hka
    have hexj : ∃ j : Fin A.dim, evoMul A (p ((filtList P).get a)) (p ((filtList P).get a)) j ≠ fZero := by
      by_cases h : ∃ j : Fin A.dim, evoMul A (p ((filtList P).get a)) (p ((filtList P).get a)) j ≠ fZero
      · exact h
      · exfalso; apply hsq; funext j
        by_cases hj : evoMul A (p ((filtList P).get a)) (p ((filtList P).get a)) j = fZero
        · exact hj
        · exact absurd ⟨j, hj⟩ h
    rcases hexj with ⟨j, hj⟩
    have hj0 : finSum (fun idx : Fin (filtList P).length =>
        fMul (coeffs idx) (evoMul A (p ((filtList P).get idx)) (p ((filtList P).get a)) j)) = fZero :=
      congrFun hmul j
    have hsingle : finSum (fun idx : Fin (filtList P).length =>
        fMul (coeffs idx) (evoMul A (p ((filtList P).get idx)) (p ((filtList P).get a)) j)) =
        fMul (coeffs a) (evoMul A (p ((filtList P).get a)) (p ((filtList P).get a)) j) := by
      have hc1 : finSum (fun idx : Fin (filtList P).length =>
          fMul (coeffs idx) (evoMul A (p ((filtList P).get idx)) (p ((filtList P).get a)) j)) =
          finSum (fun idx : Fin (filtList P).length =>
            if idx = a then fMul (coeffs a) (evoMul A (p ((filtList P).get a)) (p ((filtList P).get a)) j) else fZero) := by
        apply finSum_congr; intro idx
        by_cases hidx : idx = a
        · subst hidx; simp
        · have hne : (filtList P).get idx ≠ (filtList P).get a := fun heq => hidx (filtList_get_inj P heq)
          have horth : evoMul A (p ((filtList P).get idx)) (p ((filtList P).get a)) j = fZero :=
            congrFun (hp_orth _ _ hne) j
          simp only [hidx, ite_false]
          rw [horth, fMul_zero]
      rw [hc1, finSum_single]
    rw [hsingle] at hj0
    cases fMul_eq_zero hj0 with
    | inl hca => exact hca
    | inr hne => exact absurd hne hj
  have hc_li : LinearIndependent (fun b : Fin (filtList Q).length => c ((filtList Q).get b)) := by
    intro coeffs hzero b
    have hcomb : linComb coeffs (fun idx => c ((filtList Q).get idx)) = vecZero B.dim := by
      funext j; exact hzero j
    have hmul := congrArg (fun v => evoMul B v (c ((filtList Q).get b))) hcomb
    rw [evoMul_zero_left, evoMul_linComb_left] at hmul
    have hkb := filtList_get_prop Q b
    have hsq := hc_sq ((filtList Q).get b) hkb
    have hexj : ∃ j : Fin B.dim, evoMul B (c ((filtList Q).get b)) (c ((filtList Q).get b)) j ≠ fZero := by
      by_cases h : ∃ j : Fin B.dim, evoMul B (c ((filtList Q).get b)) (c ((filtList Q).get b)) j ≠ fZero
      · exact h
      · exfalso; apply hsq; funext j
        by_cases hj : evoMul B (c ((filtList Q).get b)) (c ((filtList Q).get b)) j = fZero
        · exact hj
        · exact absurd ⟨j, hj⟩ h
    rcases hexj with ⟨j, hj⟩
    have hj0 : finSum (fun idx : Fin (filtList Q).length =>
        fMul (coeffs idx) (evoMul B (c ((filtList Q).get idx)) (c ((filtList Q).get b)) j)) = fZero :=
      congrFun hmul j
    have hsingle : finSum (fun idx : Fin (filtList Q).length =>
        fMul (coeffs idx) (evoMul B (c ((filtList Q).get idx)) (c ((filtList Q).get b)) j)) =
        fMul (coeffs b) (evoMul B (c ((filtList Q).get b)) (c ((filtList Q).get b)) j) := by
      have hc1 : finSum (fun idx : Fin (filtList Q).length =>
          fMul (coeffs idx) (evoMul B (c ((filtList Q).get idx)) (c ((filtList Q).get b)) j)) =
          finSum (fun idx : Fin (filtList Q).length =>
            if idx = b then fMul (coeffs b) (evoMul B (c ((filtList Q).get b)) (c ((filtList Q).get b)) j) else fZero) := by
        apply finSum_congr; intro idx
        by_cases hidx : idx = b
        · subst hidx; simp
        · have hne : (filtList Q).get idx ≠ (filtList Q).get b := fun heq => hidx (filtList_get_inj Q heq)
          have horth : evoMul B (c ((filtList Q).get idx)) (c ((filtList Q).get b)) j = fZero :=
            congrFun (hc_orth _ _ hne) j
          simp only [hidx, ite_false]
          rw [horth, fMul_zero]
      rw [hc1, finSum_single]
    rw [hsingle] at hj0
    cases fMul_eq_zero hj0 with
    | inl hcb => exact hcb
    | inr hne => exact absurd hne hj
  -- Dimension counting forces `P` and `Q` to partition `Fin E.dim`
  have hleA : (filtList P).length ≤ A.dim := linIndep_le_dim _ hp_li
  have hleB : (filtList Q).length ≤ B.dim := linIndep_le_dim _ hc_li
  have hdim : A.dim + B.dim = E.dim := algIso_dim_eq φ
  have hcov : ∀ k : Fin E.dim, P k ∨ Q k := by
    intro k
    by_cases hpk : P k
    · exact Or.inl hpk
    · right
      intro hck0
      have hpk0 : p k = vecZero A.dim := by
        by_cases h : p k = vecZero A.dim
        · exact h
        · exact absurd h hpk
      have hpsi0 : ψ.toFun (basisVec k) = vecZero (directSum A B).dim := by
        have hsp := vec_eq_inl_add_inr (ψ.toFun (basisVec k))
        rw [hsp]
        funext t
        dsimp [vecAdd, inlVec, inrVec, vecZero]
        by_cases ht : t.val < A.dim
        · simp only [ht, dite_true, fAdd_zero]
          exact congrFun hpk0 ⟨t.val, ht⟩
        · simp only [ht, dite_false, fZero_add]
          exact congrFun hck0 ⟨t.val - A.dim, by have := t.isLt; dsimp [directSum] at this; omega⟩
      have hbk0 : (basisVec k : Fin E.dim → K) = vecZero E.dim := by
        have h := congrArg φ.toFun hpsi0
        change φ.toFun (φ.invFun (basisVec k)) = φ.toFun (vecZero (directSum A B).dim) at h
        rw [φ.right_inv, algIso_map_zero φ] at h
        exact h
      have h10 := congrFun hbk0 k
      dsimp [basisVec, vecZero] at h10
      simp only [ite_true] at h10
      exact @EvoField.zero_ne_one K _ h10.symm
  have hdisj : ∀ k : Fin E.dim, ¬ (P k ∧ Q k) := by
    intro k hboth
    have hge := filtList_length_union_bound P Q hcov ⟨k, hboth⟩
    omega
  have hQ_iff : ∀ k : Fin E.dim, Q k ↔ ¬ P k := by
    intro k
    constructor
    · intro hq hp; exact hdisj k ⟨hp, hq⟩
    · intro hnp; cases hcov k with | inl hp => exact absurd hp hnp | inr hq => exact hq
  -- `P` is `Adj E`-closed
  have hP_closed : AdjClosed E P := by
    have hfwd : ∀ k l : Fin E.dim, P k → E.ω k l ≠ fZero → P l := by
      intro k l hpk hω
      by_cases hpl : P l
      · exact hpl
      · exfalso
        have hql : Q l := (hQ_iff l).mpr hpl
        have hck0 : c k = vecZero B.dim := by
          by_cases h : c k = vecZero B.dim
          · exact h
          · exact absurd ⟨hpk, h⟩ (hdisj k)
        have hsq : projR (ψ.toFun (evoMul E (basisVec k) (basisVec k))) = vecZero B.dim := by
          rw [ψ.map_mul, projR_evoMul]
          change evoMul B (c k) (c k) = vecZero B.dim
          rw [hck0, evoMul_zero_left]
        have hsq2 : evoMul E (basisVec k) (basisVec k) = linComb (fun t => E.ω k t) (fun t => basisVec t) := by
          rw [evoMul_basis_self]; funext j; exact vec_eq_linComb_basis (fun t => E.ω k t) j
        rw [hsq2, algIso_map_linComb ψ] at hsq
        have hlin0 : ∀ j : Fin B.dim,
            finSum (fun idx : Fin (filtList Q).length =>
              fMul (E.ω k ((filtList Q).get idx)) (c ((filtList Q).get idx) j)) = fZero := by
          intro j
          have hj : finSum (fun t : Fin E.dim => fMul (E.ω k t) (c t j)) = fZero := congrFun hsq j
          rw [finSum_sublist (fun idx : Fin (filtList Q).length => (filtList Q).get idx)
              (fun t => fMul (E.ω k t) (c t j))
              (fun _ _ h => filtList_get_inj Q h)
              (fun t ht => by
                have hqt : Q t := by
                  intro hct0; apply ht; rw [hct0]; exact fMul_zero _
                exact exists_filtList_get Q hqt)]
          exact hj
        rcases exists_filtList_get Q hql with ⟨idx, hidx⟩
        have h0 := hc_li (fun i => E.ω k ((filtList Q).get i)) hlin0 idx
        rw [hidx] at h0
        exact hω h0
    have hbwd : ∀ k l : Fin E.dim, ¬ P k → E.ω k l ≠ fZero → ¬ P l := by
      intro k l hnpk hω hpl
      have hpk0 : p k = vecZero A.dim := by
        by_cases h : p k = vecZero A.dim
        · exact h
        · exact absurd h hnpk
      have hsq : projL (ψ.toFun (evoMul E (basisVec k) (basisVec k))) = vecZero A.dim := by
        rw [ψ.map_mul, projL_evoMul]
        change evoMul A (p k) (p k) = vecZero A.dim
        rw [hpk0, evoMul_zero_left]
      have hsq2 : evoMul E (basisVec k) (basisVec k) = linComb (fun t => E.ω k t) (fun t => basisVec t) := by
        rw [evoMul_basis_self]; funext j; exact vec_eq_linComb_basis (fun t => E.ω k t) j
      rw [hsq2, algIso_map_linComb ψ] at hsq
      have hlin0 : ∀ j : Fin A.dim,
          finSum (fun idx : Fin (filtList P).length =>
            fMul (E.ω k ((filtList P).get idx)) (p ((filtList P).get idx) j)) = fZero := by
        intro j
        have hj : finSum (fun t : Fin E.dim => fMul (E.ω k t) (p t j)) = fZero := congrFun hsq j
        rw [finSum_sublist (fun idx : Fin (filtList P).length => (filtList P).get idx)
            (fun t => fMul (E.ω k t) (p t j))
            (fun _ _ h => filtList_get_inj P h)
            (fun t ht => by
              have hpt : P t := by
                intro hpt0; apply ht; rw [hpt0]; exact fMul_zero _
              exact exists_filtList_get P hpt)]
        exact hj
      rcases exists_filtList_get P hpl with ⟨idx, hidx⟩
      have h0 := hp_li (fun i => E.ω k ((filtList P).get i)) hlin0 idx
      rw [hidx] at h0
      exact hω h0
    intro k l hpk hadj
    cases hadj with
    | inl h1 => exact hfwd k l hpk h1
    | inr h2 =>
      by_cases hpl : P l
      · exact hpl
      · exact absurd hpk (hbwd l k hpl h2)
  -- `φ(inlVec a)` vanishes outside `P`, and `φ(inrVec b)` vanishes on `P`
  have hphi_inl_zero : ∀ (a : Fin A.dim → K) (k : Fin E.dim), ¬ P k → φ.toFun (inlVec (A := A) (B := B) a) k = fZero := by
    intro a k hnpk
    let u := φ.toFun (inlVec (A := A) (B := B) a)
    have hu : u = linComb u (fun t => basisVec t) := by funext j; exact vec_eq_linComb_basis u j
    have ha_eq : inlVec (A := A) (B := B) a = linComb u (fun t => ψ.toFun (basisVec t)) := by
      have h1 : ψ.toFun u = inlVec (A := A) (B := B) a := φ.left_inv _
      have h2 := congrArg ψ.toFun hu
      rw [h1, algIso_map_linComb ψ] at h2
      exact h2
    have hR0 : ∀ j : Fin B.dim, finSum (fun t : Fin E.dim => fMul (u t) (c t j)) = fZero := by
      intro j
      have h1 := congrFun ha_eq ⟨A.dim + j.val, by dsimp [directSum]; omega⟩
      dsimp [inlVec, linComb] at h1
      have hnot : ¬ (A.dim + j.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp only [hnot, dite_false] at h1
      exact h1.symm
    have hlin0 : ∀ j : Fin B.dim,
        finSum (fun idx : Fin (filtList Q).length => fMul (u ((filtList Q).get idx)) (c ((filtList Q).get idx) j)) = fZero := by
      intro j
      rw [finSum_sublist (fun idx : Fin (filtList Q).length => (filtList Q).get idx)
          (fun t => fMul (u t) (c t j))
          (fun _ _ h => filtList_get_inj Q h)
          (fun t ht => by
            have hqt : Q t := by
              intro hct0; apply ht; rw [hct0]; exact fMul_zero _
            exact exists_filtList_get Q hqt)]
      exact hR0 j
    rcases exists_filtList_get Q ((hQ_iff k).mpr hnpk) with ⟨idx, hidx⟩
    have h0 := hc_li (fun i => u ((filtList Q).get i)) hlin0 idx
    rw [hidx] at h0
    exact h0
  have hphi_inr_zero : ∀ (b : Fin B.dim → K) (k : Fin E.dim), P k → φ.toFun (inrVec (A := A) (B := B) b) k = fZero := by
    intro b k hpk
    let u := φ.toFun (inrVec (A := A) (B := B) b)
    have hu : u = linComb u (fun t => basisVec t) := by funext j; exact vec_eq_linComb_basis u j
    have hb_eq : inrVec (A := A) (B := B) b = linComb u (fun t => ψ.toFun (basisVec t)) := by
      have h1 : ψ.toFun u = inrVec (A := A) (B := B) b := φ.left_inv _
      have h2 := congrArg ψ.toFun hu
      rw [h1, algIso_map_linComb ψ] at h2
      exact h2
    have hL0 : ∀ i : Fin A.dim, finSum (fun t : Fin E.dim => fMul (u t) (p t i)) = fZero := by
      intro i
      have h1 := congrFun hb_eq ⟨i.val, by dsimp [directSum]; omega⟩
      dsimp [inrVec, linComb] at h1
      simp only [i.isLt] at h1
      exact h1.symm
    have hlin0 : ∀ i : Fin A.dim,
        finSum (fun idx : Fin (filtList P).length => fMul (u ((filtList P).get idx)) (p ((filtList P).get idx) i)) = fZero := by
      intro i
      rw [finSum_sublist (fun idx : Fin (filtList P).length => (filtList P).get idx)
          (fun t => fMul (u t) (p t i))
          (fun _ _ h => filtList_get_inj P h)
          (fun t ht => by
            have hpt : P t := by
              intro hpt0; apply ht; rw [hpt0]; exact fMul_zero _
            exact exists_filtList_get P hpt)]
      exact hL0 i
    rcases exists_filtList_get P hpk with ⟨idx, hidx⟩
    have h0 := hp_li (fun i => u ((filtList P).get i)) hlin0 idx
    rw [hidx] at h0
    exact h0
  -- Lift vectors from `subAlg` to `E`
  let liftP : (Fin (subAlg E P hP_closed).dim → K) → (Fin E.dim → K) := fun y k =>
    if hk : P k then y (Classical.choose (exists_filtList_get P hk)) else fZero
  let liftNP : (Fin (subAlg E (fun i => ¬ P i) (adjClosed_not hP_closed)).dim → K) → (Fin E.dim → K) := fun y k =>
    if hk : ¬ P k then y (Classical.choose (exists_filtList_get (fun i => ¬ P i) hk)) else fZero
  have hliftP_get : ∀ y (idx : Fin (subAlg E P hP_closed).dim), liftP y ((filtList P).get idx) = y idx := by
    intro y idx
    dsimp only [liftP]
    split
    · next hp => congr 1; exact filtList_get_inj P (Classical.choose_spec (exists_filtList_get P hp))
    · next hnot => exact absurd (filtList_get_prop P idx) hnot
  have hliftNP_get : ∀ y (idx : Fin (subAlg E (fun i => ¬ P i) (adjClosed_not hP_closed)).dim),
      liftNP y ((filtList (fun i => ¬ P i)).get idx) = y idx := by
    intro y idx
    dsimp only [liftNP]
    split
    · next hnp => congr 1; exact filtList_get_inj (fun i => ¬ P i) (Classical.choose_spec (exists_filtList_get (fun i => ¬ P i) hnp))
    · next hnot => exact absurd (filtList_get_prop (fun i => ¬ P i) idx) hnot
  have hpsi_liftP_R : ∀ y, projR (ψ.toFun (liftP y)) = vecZero B.dim := by
    intro y
    have hy : liftP y = linComb (liftP y) (fun k => basisVec k) := by
      funext j; exact vec_eq_linComb_basis (liftP y) j
    rw [hy, algIso_map_linComb ψ]
    funext j
    change finSum (fun k : Fin E.dim => fMul (liftP y k) (c k j)) = fZero
    have hc0 : finSum (fun k : Fin E.dim => fMul (liftP y k) (c k j)) =
        finSum (fun _ : Fin E.dim => (fZero : K)) := by
      apply finSum_congr; intro k
      by_cases hk : P k
      · have hck0 : c k = vecZero B.dim := by
          by_cases h : c k = vecZero B.dim
          · exact h
          · exact absurd ⟨hk, h⟩ (hdisj k)
        rw [hck0]; exact fMul_zero _
      · dsimp only [liftP]; split
        · next h => exact absurd h hk
        · exact fZero_mul _
    rw [hc0]; exact finSum_zero
  have hpsi_liftNP_L : ∀ y, projL (ψ.toFun (liftNP y)) = vecZero A.dim := by
    intro y
    have hy : liftNP y = linComb (liftNP y) (fun k => basisVec k) := by
      funext j; exact vec_eq_linComb_basis (liftNP y) j
    rw [hy, algIso_map_linComb ψ]
    funext i
    change finSum (fun k : Fin E.dim => fMul (liftNP y k) (p k i)) = fZero
    have hc0 : finSum (fun k : Fin E.dim => fMul (liftNP y k) (p k i)) =
        finSum (fun _ : Fin E.dim => (fZero : K)) := by
      apply finSum_congr; intro k
      by_cases hk : P k
      · dsimp only [liftNP]; split
        · next h => exact absurd hk h
        · exact fZero_mul _
      · have hpk0 : p k = vecZero A.dim := by
          by_cases h : p k = vecZero A.dim
          · exact h
          · exact absurd h hk
        rw [hpk0]; exact fMul_zero _
    rw [hc0]; exact finSum_zero
  -- Construct `AlgIso A (subAlg E P hP_closed)` and `AlgIso B (subAlg E (¬ P) _)`
  refine ⟨P, hP_closed, ⟨{
    toFun := fun a idx => φ.toFun (inlVec (A := A) (B := B) a) ((filtList P).get idx)
    invFun := fun y => projL (ψ.toFun (liftP y))
    left_inv := fun a => by
      have hlift : liftP (fun idx => φ.toFun (inlVec (A := A) (B := B) a) ((filtList P).get idx)) =
          φ.toFun (inlVec (A := A) (B := B) a) := by
        funext k; dsimp only [liftP]
        split
        · next hk => exact congrArg (φ.toFun (inlVec (A := A) (B := B) a)) (Classical.choose_spec (exists_filtList_get P hk))
        · next hnk => exact (hphi_inl_zero a k hnk).symm
      rw [hlift]
      change projL (φ.invFun (φ.toFun (inlVec (A := A) (B := B) a))) = a
      rw [φ.left_inv]
      funext i; dsimp [projL, inlVec]; simp [i.isLt]
    right_inv := fun y => by
      have hinl : inlVec (A := A) (B := B) (projL (ψ.toFun (liftP y))) = ψ.toFun (liftP y) := by
        have hsp := vec_eq_inl_add_inr (ψ.toFun (liftP y))
        rw [hpsi_liftP_R y] at hsp
        funext k
        have hk' := congrFun hsp k
        dsimp [vecAdd, inrVec, vecZero] at hk'
        by_cases hk : k.val < A.dim
        · simp [hk, fAdd_zero] at hk'; exact hk'.symm
        · simp [hk, fAdd_zero] at hk'; exact hk'.symm
      funext idx
      rw [hinl]
      change φ.toFun (φ.invFun (liftP y)) ((filtList P).get idx) = y idx
      rw [φ.right_inv, hliftP_get]
    map_add := fun a1 a2 => by
      have hadd : inlVec (A := A) (B := B) (vecAdd a1 a2) =
          vecAdd (inlVec (A := A) (B := B) a1) (inlVec (A := A) (B := B) a2) := by
        funext k; dsimp [inlVec, vecAdd]
        by_cases hk : k.val < A.dim <;> simp [hk, fAdd_zero]
      funext idx; rw [hadd, φ.map_add]; rfl
    map_smul := fun s a => by
      have hsm : inlVec (A := A) (B := B) (vecSmul s a) =
          vecSmul s (inlVec (A := A) (B := B) a) := by
        funext k; dsimp [inlVec, vecSmul]
        by_cases hk : k.val < A.dim <;> simp [hk, fMul_zero]
      funext idx; rw [hsm, φ.map_smul]; rfl
    map_mul := fun a1 a2 => by
      have hmul : inlVec (A := A) (B := B) (evoMul A a1 a2) =
          evoMul (directSum A B) (inlVec (A := A) (B := B) a1) (inlVec (A := A) (B := B) a2) := by
        have hsp := vec_eq_inl_add_inr (evoMul (directSum A B) (inlVec (A := A) (B := B) a1) (inlVec (A := A) (B := B) a2))
        rw [projL_evoMul, projR_evoMul] at hsp
        have hL1 : projL (inlVec (A := A) (B := B) a1) = a1 := by
          funext i; dsimp [projL, inlVec]; simp [i.isLt]
        have hL2 : projL (inlVec (A := A) (B := B) a2) = a2 := by
          funext i; dsimp [projL, inlVec]; simp [i.isLt]
        have hR1 : projR (inlVec (A := A) (B := B) a1) = vecZero B.dim := by
          funext j; dsimp [projR, inlVec, vecZero]
          have hnot : ¬ (A.dim + j.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
          simp [hnot]
        rw [hL1, hL2, hR1, evoMul_zero_left] at hsp
        funext k
        have hk' := congrFun hsp k
        dsimp [vecAdd, inrVec, vecZero] at hk'
        by_cases hk : k.val < A.dim
        · simp [hk, fAdd_zero] at hk'; exact hk'.symm
        · simp [hk, fAdd_zero] at hk'; exact hk'.symm
      funext idx
      rw [hmul, φ.map_mul]
      dsimp [evoMul, subAlg]
      symm
      exact finSum_sublist (fun t : Fin (filtList P).length => (filtList P).get t)
        (fun k => fMul (fMul (φ.toFun (inlVec (A := A) (B := B) a1) k)
                             (φ.toFun (inlVec (A := A) (B := B) a2) k))
                       (E.ω k ((filtList P).get idx)))
        (fun _ _ h => filtList_get_inj P h)
        (fun k hk => by
          have hpk : P k := by
            by_cases h : P k
            · exact h
            · exfalso; apply hk; rw [hphi_inl_zero a1 k h, fZero_mul, fZero_mul]
          exact exists_filtList_get P hpk)
  }⟩, ⟨{
    toFun := fun b idx => φ.toFun (inrVec (A := A) (B := B) b) ((filtList (fun i => ¬ P i)).get idx)
    invFun := fun y => projR (ψ.toFun (liftNP y))
    left_inv := fun b => by
      have hlift : liftNP (fun idx => φ.toFun (inrVec (A := A) (B := B) b) ((filtList (fun i => ¬ P i)).get idx)) =
          φ.toFun (inrVec (A := A) (B := B) b) := by
        funext k; dsimp only [liftNP]
        split
        · next hnk => exact congrArg (φ.toFun (inrVec (A := A) (B := B) b)) (Classical.choose_spec (exists_filtList_get (fun i => ¬ P i) hnk))
        · next hnnk =>
          have hpk : P k := by
            by_cases h : P k
            · exact h
            · exact absurd h hnnk
          exact (hphi_inr_zero b k hpk).symm
      rw [hlift]
      change projR (φ.invFun (φ.toFun (inrVec (A := A) (B := B) b))) = b
      rw [φ.left_inv]
      funext j; dsimp [projR, inrVec]
      have hnot : ¬ (A.dim + j.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      simp only [hnot, dite_false]
      exact congrArg b (Fin.ext (by dsimp; omega))
    right_inv := fun y => by
      have hinr : inrVec (A := A) (B := B) (projR (ψ.toFun (liftNP y))) = ψ.toFun (liftNP y) := by
        have hsp := vec_eq_inl_add_inr (ψ.toFun (liftNP y))
        rw [hpsi_liftNP_L y] at hsp
        funext k
        have hk' := congrFun hsp k
        dsimp [vecAdd, inlVec, vecZero] at hk'
        by_cases hk : k.val < A.dim
        · simp [hk, fZero_add] at hk'; exact hk'.symm
        · simp [hk, fZero_add] at hk'; exact hk'.symm
      funext idx
      rw [hinr]
      change φ.toFun (φ.invFun (liftNP y)) ((filtList (fun i => ¬ P i)).get idx) = y idx
      rw [φ.right_inv, hliftNP_get]
    map_add := fun b1 b2 => by
      have hadd : inrVec (A := A) (B := B) (vecAdd b1 b2) =
          vecAdd (inrVec (A := A) (B := B) b1) (inrVec (A := A) (B := B) b2) := by
        funext k; dsimp [inrVec, vecAdd]
        by_cases hk : k.val < A.dim <;> simp [hk, fAdd_zero]
      funext idx; rw [hadd, φ.map_add]; rfl
    map_smul := fun s b => by
      have hsm : inrVec (A := A) (B := B) (vecSmul s b) =
          vecSmul s (inrVec (A := A) (B := B) b) := by
        funext k; dsimp [inrVec, vecSmul]
        by_cases hk : k.val < A.dim <;> simp [hk, fMul_zero]
      funext idx; rw [hsm, φ.map_smul]; rfl
    map_mul := fun b1 b2 => by
      have hmul : inrVec (A := A) (B := B) (evoMul B b1 b2) =
          evoMul (directSum A B) (inrVec (A := A) (B := B) b1) (inrVec (A := A) (B := B) b2) := by
        have hsp := vec_eq_inl_add_inr (evoMul (directSum A B) (inrVec (A := A) (B := B) b1) (inrVec (A := A) (B := B) b2))
        rw [projL_evoMul, projR_evoMul] at hsp
        have hL1 : projL (inrVec (A := A) (B := B) b1) = vecZero A.dim := by
          funext i; dsimp [projL, inrVec, vecZero]; simp [i.isLt]
        have hR1 : projR (inrVec (A := A) (B := B) b1) = b1 := by
          funext j; dsimp [projR, inrVec]
          have hnot : ¬ (A.dim + j.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
          simp only [hnot, dite_false]; exact congrArg b1 (Fin.ext (by dsimp; omega))
        have hR2 : projR (inrVec (A := A) (B := B) b2) = b2 := by
          funext j; dsimp [projR, inrVec]
          have hnot : ¬ (A.dim + j.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
          simp only [hnot, dite_false]; exact congrArg b2 (Fin.ext (by dsimp; omega))
        rw [hL1, hR1, hR2, evoMul_zero_left] at hsp
        funext k
        have hk' := congrFun hsp k
        dsimp [vecAdd, inlVec, vecZero] at hk'
        by_cases hk : k.val < A.dim
        · simp [hk, fZero_add] at hk'; exact hk'.symm
        · simp [hk, fZero_add] at hk'; exact hk'.symm
      funext idx
      rw [hmul, φ.map_mul]
      dsimp [evoMul, subAlg]
      symm
      exact finSum_sublist (fun t : Fin (filtList (fun i => ¬ P i)).length => (filtList (fun i => ¬ P i)).get t)
        (fun k => fMul (fMul (φ.toFun (inrVec (A := A) (B := B) b1) k)
                             (φ.toFun (inrVec (A := A) (B := B) b2) k))
                       (E.ω k ((filtList (fun i => ¬ P i)).get idx)))
        (fun _ _ h => filtList_get_inj _ h)
        (fun k hk => by
          have hnpk : ¬ P k := by
            intro hpk; apply hk; rw [hphi_inr_zero b1 k hpk, fZero_mul, fZero_mul]
          exact exists_filtList_get (fun i => ¬ P i) hnpk)
  }⟩⟩

/-! ### Connected Components and Multiplicity Invariance -/

def isRep (A : NDEvoAlg K) (r : Fin A.dim) : Prop :=
  ∀ j : Fin A.dim, Reach A r j → r.val ≤ j.val

noncomputable def compAlg (A : NDEvoAlg K) (r : Fin A.dim) : NDEvoAlg K :=
  subAlg A (Reach A r) (reach_adjClosed A r)

theorem subAlg_reach_of_reach (A : NDEvoAlg K) (P : Fin A.dim → Prop) (hP : AdjClosed A P)
    {a b : Fin (subAlg A P hP).dim}
    (hr : Reach A ((filtList P).get a) ((filtList P).get b)) :
    Reach (subAlg A P hP) a b := by
  have hgen : ∀ (x y : Fin A.dim), Reach A x y → P x →
      ∀ (a' b' : Fin (subAlg A P hP).dim), (filtList P).get a' = x → (filtList P).get b' = y →
      Reach (subAlg A P hP) a' b' := by
    intro x y hxy
    induction hxy with
    | refl =>
      intro _ a' b' ha' hb'
      have heq : a' = b' := filtList_get_inj P (ha'.trans hb'.symm)
      subst heq; exact Reach.refl a'
    | @step u v hxu hadj ih =>
      intro hpx a' b' ha' hb'
      have hpu : P u := adjClosed_reach hP hpx hxu
      rcases exists_filtList_get P hpu with ⟨c, hc⟩
      have h1 : Reach (subAlg A P hP) a' c := ih hpx a' c ha' hc
      have hadj' : Adj (subAlg A P hP) c b' := by
        change A.ω ((filtList P).get c) ((filtList P).get b') ≠ fZero ∨
               A.ω ((filtList P).get b') ((filtList P).get c) ≠ fZero
        rw [hc, hb']; exact hadj
      exact Reach.step h1 hadj'
  exact hgen _ _ hr (filtList_get_prop P a) a b rfl rfl

theorem compAlg_connected (A : NDEvoAlg K) (r : Fin A.dim) : IsConnected (compAlg A r) := by
  constructor
  · rcases exists_filtList_get (Reach A r) (Reach.refl r) with ⟨a, _⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
  · intro a b
    have hra : Reach A r ((filtList (Reach A r)).get a) := filtList_get_prop (Reach A r) a
    have hrb : Reach A r ((filtList (Reach A r)).get b) := filtList_get_prop (Reach A r) b
    exact subAlg_reach_of_reach A (Reach A r) (reach_adjClosed A r) (reach_trans (reach_symm hra) hrb)

theorem subAlg_all_iso (A : NDEvoAlg K) (P : Fin A.dim → Prop) (hP : AdjClosed A P)
    (hall : ∀ i : Fin A.dim, P i) : Nonempty (AlgIso (subAlg A P hP) A) := by
  have h0 : (subAlg A (fun i => ¬ P i) (adjClosed_not hP)).dim = 0 := by
    have hsum := filtList_length_add_not P
    have hlen : (filtList (fun i => ¬ P i)).length = 0 := by
      cases h : filtList (fun i => ¬ P i) with
      | nil => rfl
      | cons x xs =>
        have hmem : x ∈ filtList (fun i => ¬ P i) := by rw [h]; exact List.mem_cons_self ..
        exact absurd (hall x) ((mem_filtList (fun i => ¬ P i) x).mp hmem)
    exact hlen
  have hzero : Nonempty (AlgIso (subAlg A (fun i => ¬ P i) (adjClosed_not hP)) (zeroAlg K)) := by
    refine ⟨algIsoOfIndexBij
      (fun i => Fin.elim0 (h0 ▸ i))
      (fun j => Fin.elim0 j)
      (fun i => Fin.elim0 (h0 ▸ i))
      (fun j => Fin.elim0 j)
      (fun i _ => Fin.elim0 (h0 ▸ i))⟩
  rcases hzero with ⟨ψ⟩
  have h1 := algIso_directSum_subAlg A P hP
  have h2 := directSum_congr (AlgIso.refl (subAlg A P hP)) ψ
  exact ⟨((directSum_zero_right (subAlg A P hP)).symm.trans h2.symm).trans h1⟩

theorem connected_of_algIso {A B : NDEvoAlg K} (hA : IsConnected A) (φ : AlgIso A B) :
    IsConnected B := by
  have hdim : A.dim = B.dim := algIso_dim_eq φ
  refine ⟨hdim ▸ hA.1, ?_⟩
  intro i j
  by_cases hreach : Reach B i j
  · exact hreach
  · exfalso
    let S1 := compAlg B i
    let S2 := subAlg B (fun t => ¬ Reach B i t) (adjClosed_not (reach_adjClosed B i))
    have hsplit : AlgIso (directSum S1 S2) A := (algIso_directSum_subAlg B (Reach B i) (reach_adjClosed B i)).trans φ.symm
    rcases direct_summand_partition S1 S2 A hsplit with ⟨P, hP, ⟨φ1⟩, ⟨φ2⟩⟩
    have hpos1 : (subAlg A P hP).dim > 0 := by
      rw [← algIso_dim_eq φ1]; exact (compAlg_connected B i).1
    have hpos2 : (subAlg A (fun t => ¬ P t) (adjClosed_not hP)).dim > 0 := by
      rw [← algIso_dim_eq φ2]
      rcases exists_filtList_get (fun t => ¬ Reach B i t) hreach with ⟨b, _⟩
      exact Nat.lt_of_le_of_lt (Nat.zero_le b.val) b.isLt
    let a1 : Fin A.dim := (filtList P).get ⟨0, hpos1⟩
    let a2 : Fin A.dim := (filtList (fun t => ¬ P t)).get ⟨0, hpos2⟩
    have hp1 : P a1 := filtList_get_prop P ⟨0, hpos1⟩
    have hnp2 : ¬ P a2 := filtList_get_prop (fun t => ¬ P t) ⟨0, hpos2⟩
    exact hnp2 (adjClosed_reach hP hp1 (hA.2 a1 a2))

theorem filtList_length_bij {m n : Nat} (P : Fin m → Prop) (Q : Fin n → Prop)
    (f : ∀ i : Fin m, P i → Fin n) (g : ∀ j : Fin n, Q j → Fin m)
    (hf : ∀ i (hi : P i), Q (f i hi)) (hg : ∀ j (hj : Q j), P (g j hj))
    (hL : ∀ i (hi : P i), g (f i hi) (hf i hi) = i)
    (hR : ∀ j (hj : Q j), f (g j hj) (hg j hj) = j) :
    (filtList P).length = (filtList Q).length := by
  have hle : ∀ {a b : Nat} (l1 : List (Fin a)) (l2 : List (Fin b)) (P1 : Fin a → Prop)
      (h : ∀ x : Fin a, P1 x → Fin b),
      l1.Nodup → (∀ x ∈ l1, P1 x) →
      (∀ x (hx : x ∈ l1), ∀ (hp : P1 x), h x hp ∈ l2) →
      (∀ x (hx : x ∈ l1) (hpx : P1 x) y (hy : y ∈ l1) (hpy : P1 y), h x hpx = h y hpy → x = y) →
      l1.length ≤ l2.length := by
    intro a b l1
    induction l1 with
    | nil => intro _ _ _ _ _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro l2 P1 h hnd hP1 hmem hinj
      have hnd' : x ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hnd
      have hpx : P1 x := hP1 x (List.mem_cons_self ..)
      have hx2 : h x hpx ∈ l2 := hmem x (List.mem_cons_self ..) hpx
      have hlen' : (l2.erase (h x hpx)).length + 1 = l2.length := by
        rw [List.length_erase_of_mem hx2]
        have hpos : 0 < l2.length := List.length_pos_of_mem hx2
        omega
      have hsub : xs.length ≤ (l2.erase (h x hpx)).length := by
        apply ih (l2.erase (h x hpx)) P1 h hnd'.2 (fun y hy => hP1 y (List.mem_cons_of_mem x hy))
        · intro y hy hpy
          have hne : h y hpy ≠ h x hpx := fun heq => hnd'.1 (by
            have := hinj y (List.mem_cons_of_mem x hy) hpy x (List.mem_cons_self ..) hpx heq
            subst this; exact hy)
          exact (List.mem_erase_of_ne hne).mpr (hmem y (List.mem_cons_of_mem x hy) hpy)
        · intro y hy hpy z hz hpz heq
          exact hinj y (List.mem_cons_of_mem x hy) hpy z (List.mem_cons_of_mem x hz) hpz heq
      simp only [List.length_cons]; omega
  have hnodup : ∀ {k : Nat} (R : Fin k → Prop), (filtList R).Nodup := by
    intro k R
    exact List.Pairwise.imp (fun {a b} hab => by intro heq; subst heq; omega)
      (pairwise_filter _ (finRange_pairwise_lt k))
  have hg_congr : ∀ {z1 z2 : Fin n} (hz : z1 = z2) (q1 : Q z1) (q2 : Q z2), g z1 q1 = g z2 q2 := by
    rintro _ _ rfl _ _; rfl
  have hf_congr : ∀ {z1 z2 : Fin m} (hz : z1 = z2) (p1 : P z1) (p2 : P z2), f z1 p1 = f z2 p2 := by
    rintro _ _ rfl _ _; rfl
  apply Nat.le_antisymm
  · apply hle (filtList P) (filtList Q) P f (hnodup P) (fun x hx => (mem_filtList P x).mp hx)
    · intro x _ hpx; exact (mem_filtList Q _).mpr (hf x hpx)
    · intro x _ hpx y _ hpy heq
      have h1 : g (f x hpx) (hf x hpx) = g (f y hpy) (hf y hpy) := hg_congr heq (hf x hpx) (hf y hpy)
      rw [hL x hpx, hL y hpy] at h1; exact h1
  · apply hle (filtList Q) (filtList P) Q g (hnodup Q) (fun x hx => (mem_filtList Q x).mp hx)
    · intro x _ hqx; exact (mem_filtList P _).mpr (hg x hqx)
    · intro x _ hqx y _ hqy heq
      have h1 : f (g x hqx) (hg x hqx) = f (g y hqy) (hg y hqy) := hf_congr heq (hg x hqx) (hg y hqy)
      rw [hR x hqx, hR y hqy] at h1; exact h1

theorem filtList_length_split {n : Nat} (P Q : Fin n → Prop) :
    (filtList P).length =
    (filtList (fun i => P i ∧ Q i)).length + (filtList (fun i => P i ∧ ¬ Q i)).length := by
  unfold filtList
  have h : ∀ (l : List (Fin n)),
      (l.filter (fun i => @decide (P i) (instDecProp _))).length =
      (l.filter (fun i => @decide (P i ∧ Q i) (instDecProp _))).length +
      (l.filter (fun i => @decide (P i ∧ ¬ Q i) (instDecProp _))).length := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
      by_cases hp : P x <;> by_cases hq : Q x
      · have h1 : P x ∧ Q x := ⟨hp, hq⟩
        have h2 : ¬ (P x ∧ ¬ Q x) := fun h => h.2 hq
        simp only [List.filter_cons, @decide_eq_true _ (instDecProp _) hp,
                   @decide_eq_true _ (instDecProp _) h1, @decide_eq_false _ (instDecProp _) h2,
                   ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · have h1 : ¬ (P x ∧ Q x) := fun h => hq h.2
        have h2 : P x ∧ ¬ Q x := ⟨hp, hq⟩
        simp only [List.filter_cons, @decide_eq_true _ (instDecProp _) hp,
                   @decide_eq_false _ (instDecProp _) h1, @decide_eq_true _ (instDecProp _) h2,
                   ite_true, Bool.false_eq_true, ite_false, List.length_cons]; omega
      · have h1 : ¬ (P x ∧ Q x) := fun h => hp h.1
        have h2 : ¬ (P x ∧ ¬ Q x) := fun h => hp h.1
        simp only [List.filter_cons, @decide_eq_false _ (instDecProp _) hp,
                   @decide_eq_false _ (instDecProp _) h1, @decide_eq_false _ (instDecProp _) h2,
                   Bool.false_eq_true, ite_false]; exact ih
      · have h1 : ¬ (P x ∧ Q x) := fun h => hp h.1
        have h2 : ¬ (P x ∧ ¬ Q x) := fun h => hp h.1
        simp only [List.filter_cons, @decide_eq_false _ (instDecProp _) hp,
                   @decide_eq_false _ (instDecProp _) h1, @decide_eq_false _ (instDecProp _) h2,
                   Bool.false_eq_true, ite_false]; exact ih
  exact h (List.finRange n)

noncomputable def countComp (PropAlg : NDEvoAlg K → Prop) (A : NDEvoAlg K) : Nat :=
  (filtList (fun r : Fin A.dim => isRep A r ∧ PropAlg (compAlg A r))).length

theorem countComp_zero (PropAlg : NDEvoAlg K → Prop) :
    countComp PropAlg (zeroAlg K) = 0 := rfl

theorem countComp_connected (PropAlg : NDEvoAlg K → Prop)
    (hInv : ∀ X Y : NDEvoAlg K, Nonempty (AlgIso X Y) → (PropAlg X ↔ PropAlg Y))
    (A : NDEvoAlg K) (hA : IsConnected A) :
    countComp PropAlg A = if PropAlg A then 1 else 0 := by
  let r0 : Fin A.dim := ⟨0, hA.1⟩
  have hr0_rep : isRep A r0 := fun j _ => Nat.zero_le j.val
  have hr0_uniq : ∀ r : Fin A.dim, isRep A r → r = r0 := by
    intro r hr
    have hle := hr r0 (hA.2 r r0)
    exact Fin.ext (Nat.eq_zero_of_le_zero hle)
  have hcomp0 : Nonempty (AlgIso (compAlg A r0) A) :=
    subAlg_all_iso A (Reach A r0) (reach_adjClosed A r0) (fun j => hA.2 r0 j)
  unfold countComp
  by_cases hp : PropAlg A
  · simp only [hp, ite_true]
    have hp0 : PropAlg (compAlg A r0) := (hInv _ _ hcomp0).mpr hp
    have hbij : (filtList (fun r : Fin A.dim => isRep A r ∧ PropAlg (compAlg A r))).length =
        (filtList (fun _ : Fin 1 => True)).length := by
      apply filtList_length_bij _ _ (fun _ _ => ⟨0, Nat.zero_lt_one⟩) (fun _ _ => r0)
      · intro _ _; trivial
      · intro _ _; exact ⟨hr0_rep, hp0⟩
      · intro r ⟨hr, _⟩; exact (hr0_uniq r hr).symm
      · intro j _; exact Fin.ext (Nat.lt_one_iff.mp j.isLt).symm
    rw [hbij]; unfold filtList
    have h1 : List.finRange 1 = [⟨0, Nat.zero_lt_one⟩] := rfl
    have h2 : @decide True (instDecProp True) = true := @decide_eq_true True (instDecProp True) trivial
    rw [h1]; simp only [List.filter_cons, List.filter_nil, h2, ite_true, List.length_cons, List.length_nil]
  · simp only [hp, ite_false]
    cases h : filtList (fun r : Fin A.dim => isRep A r ∧ PropAlg (compAlg A r)) with
    | nil => rfl
    | cons r rs =>
      have hmem : r ∈ filtList (fun r : Fin A.dim => isRep A r ∧ PropAlg (compAlg A r)) := by
        rw [h]; exact List.mem_cons_self ..
      rcases (mem_filtList _ r).mp hmem with ⟨hr, hpr⟩
      have heq := hr0_uniq r hr
      subst heq
      exact absurd ((hInv _ _ hcomp0).mp hpr) hp

theorem reach_directSum_left (A B : NDEvoAlg K) {i j : Fin A.dim} :
    Reach (directSum A B) ⟨i.val, by dsimp [directSum]; omega⟩ ⟨j.val, by dsimp [directSum]; omega⟩ ↔
    Reach A i j := by
  constructor
  · intro h
    have hgen : ∀ (x y : Fin (directSum A B).dim), Reach (directSum A B) x y →
        ∀ (hx : x.val < A.dim), ∃ (hy : y.val < A.dim), Reach A ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
      intro x y hxy
      induction hxy with
      | refl => intro hx; exact ⟨hx, Reach.refl _⟩
      | @step u v hxu hadj ih =>
        intro hx
        rcases ih hx with ⟨hu, hreach⟩
        have hv : v.val < A.dim := by
          by_cases hlt : v.val < A.dim
          · exact hlt
          · exfalso; dsimp [Adj, directSum] at hadj
            cases hadj with
            | inl h1 => simp [hu, hlt] at h1
            | inr h2 => simp [hu, hlt] at h2
        have hadj' : Adj A ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
          dsimp [Adj, directSum] at hadj ⊢
          cases hadj with
          | inl h1 => simp only [hu, hv, dite_true] at h1; exact Or.inl h1
          | inr h2 => simp only [hu, hv, dite_true] at h2; exact Or.inr h2
        exact ⟨hv, Reach.step hreach hadj'⟩
    rcases hgen _ _ h i.isLt with ⟨_, hr⟩
    exact hr
  · intro h
    induction h with
    | refl => exact Reach.refl _
    | @step u v hiu hadj ih =>
      refine Reach.step ih ?_
      dsimp [Adj, directSum]
      cases hadj with
      | inl h1 => left; simp [u.isLt, v.isLt, h1]
      | inr h2 => right; simp [u.isLt, v.isLt, h2]

theorem reach_directSum_right (A B : NDEvoAlg K) {i j : Fin B.dim} :
    Reach (directSum A B) ⟨A.dim + i.val, by dsimp [directSum]; omega⟩ ⟨A.dim + j.val, by dsimp [directSum]; omega⟩ ↔
    Reach B i j := by
  constructor
  · intro h
    have hgen : ∀ (x y : Fin (directSum A B).dim), Reach (directSum A B) x y →
        ∀ (hx : ¬ x.val < A.dim), ∃ (hy : ¬ y.val < A.dim),
          Reach B ⟨x.val - A.dim, by have := x.isLt; dsimp [directSum] at this; omega⟩
                  ⟨y.val - A.dim, by have := y.isLt; dsimp [directSum] at this; omega⟩ := by
      intro x y hxy
      induction hxy with
      | refl => intro hx; exact ⟨hx, Reach.refl _⟩
      | @step u v hxu hadj ih =>
        intro hx
        rcases ih hx with ⟨hu, hreach⟩
        have hv : ¬ v.val < A.dim := by
          intro hlt
          dsimp [Adj, directSum] at hadj
          cases hadj with
          | inl h1 => simp [hu, hlt] at h1
          | inr h2 => simp [hu, hlt] at h2
        have hadj' : Adj B ⟨u.val - A.dim, by have := u.isLt; dsimp [directSum] at this; omega⟩
                           ⟨v.val - A.dim, by have := v.isLt; dsimp [directSum] at this; omega⟩ := by
          dsimp [Adj, directSum] at hadj ⊢
          cases hadj with
          | inl h1 => simp only [hu, hv, dite_false] at h1; exact Or.inl h1
          | inr h2 => simp only [hu, hv, dite_false] at h2; exact Or.inr h2
        exact ⟨hv, Reach.step hreach hadj'⟩
    have hnot : ¬ (A.dim + i.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
    rcases hgen _ _ h hnot with ⟨_, hr⟩
    have hi : (⟨A.dim + i.val - A.dim, by omega⟩ : Fin B.dim) = i := Fin.ext (by dsimp; omega)
    have hj : (⟨A.dim + j.val - A.dim, by omega⟩ : Fin B.dim) = j := Fin.ext (by dsimp; omega)
    rw [hi, hj] at hr; exact hr
  · intro h
    induction h with
    | refl => exact Reach.refl _
    | @step u v hiu hadj ih =>
      refine Reach.step ih ?_
      dsimp [Adj, directSum]
      have hnu : ¬ (A.dim + u.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      have hnv : ¬ (A.dim + v.val < A.dim) := Nat.not_lt.mpr (Nat.le_add_right _ _)
      have hu : (⟨A.dim + u.val - A.dim, by omega⟩ : Fin B.dim) = u := Fin.ext (by dsimp; omega)
      have hv : (⟨A.dim + v.val - A.dim, by omega⟩ : Fin B.dim) = v := Fin.ext (by dsimp; omega)
      cases hadj with
      | inl h1 => left; simp only [hnu, hnv, dite_false]; rw [hu, hv]; exact h1
      | inr h2 => right; simp only [hnu, hnv, dite_false]; rw [hu, hv]; exact h2

theorem reach_directSum_no_cross (A B : NDEvoAlg K) (i : Fin A.dim) (j : Fin B.dim) :
    ¬ Reach (directSum A B) ⟨i.val, by dsimp [directSum]; omega⟩ ⟨A.dim + j.val, by dsimp [directSum]; omega⟩ := by
  intro h
  have hcl : AdjClosed (directSum A B) (fun k : Fin (directSum A B).dim => k.val < A.dim) := by
    intro u v hu hadj
    by_cases hv : v.val < A.dim
    · exact hv
    · exfalso; dsimp [Adj, directSum] at hadj
      cases hadj with
      | inl h1 => simp [hu, hv] at h1
      | inr h2 => simp [hu, hv] at h2
  have hbad := adjClosed_reach hcl i.isLt h
  dsimp at hbad; omega

theorem countComp_directSum (PropAlg : NDEvoAlg K → Prop)
    (hInv : ∀ X Y : NDEvoAlg K, Nonempty (AlgIso X Y) → (PropAlg X ↔ PropAlg Y))
    (A B : NDEvoAlg K) :
    countComp PropAlg (directSum A B) = countComp PropAlg A + countComp PropAlg B := by
  let PA : Fin A.dim → Prop := fun r => isRep A r ∧ PropAlg (compAlg A r)
  let PB : Fin B.dim → Prop := fun r => isRep B r ∧ PropAlg (compAlg B r)
  let PAB : Fin (directSum A B).dim → Prop := fun r => isRep (directSum A B) r ∧ PropAlg (compAlg (directSum A B) r)
  -- Helper: `compAlg (directSum A B)` at left/right vertex is isomorphic to `compAlg A` / `compAlg B`
  have hcompL : ∀ r : Fin A.dim,
      Nonempty (AlgIso (compAlg (directSum A B) ⟨r.val, by dsimp [directSum]; omega⟩) (compAlg A r)) := by
    intro r
    let R1 := Reach (directSum A B) ⟨r.val, by dsimp [directSum]; omega⟩
    let R2 := Reach A r
    have hlt : ∀ x : Fin (directSum A B).dim, R1 x → x.val < A.dim := by
      intro x hx
      by_cases h : x.val < A.dim
      · exact h
      · exfalso
        have hltB : x.val - A.dim < B.dim := by have := x.isLt; dsimp [directSum] at this; omega
        have hx' : x = ⟨A.dim + (x.val - A.dim), by dsimp [directSum]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hx'] at hx
        exact reach_directSum_no_cross A B r ⟨x.val - A.dim, hltB⟩ hx
    have hxr_of : ∀ a : Fin (filtList R1).length,
        R2 ⟨((filtList R1).get a).val, hlt _ (filtList_get_prop R1 a)⟩ := by
      intro a
      have hx : R1 ((filtList R1).get a) := filtList_get_prop R1 a
      have hxlt : ((filtList R1).get a).val < A.dim := hlt _ hx
      have hxeq : (filtList R1).get a = ⟨((filtList R1).get a).val, by dsimp [directSum]; omega⟩ := Fin.ext rfl
      exact (reach_directSum_left A B).mp (hxeq ▸ hx)
    let e : Fin (filtList R1).length → Fin (filtList R2).length := fun a =>
      Classical.choose (exists_filtList_get R2 (hxr_of a))
    let eInv : Fin (filtList R2).length → Fin (filtList R1).length := fun b =>
      Classical.choose (exists_filtList_get R1 ((reach_directSum_left A B).mpr (filtList_get_prop R2 b)))
    have he_spec : ∀ a, (filtList R2).get (e a) = ⟨((filtList R1).get a).val, hlt _ (filtList_get_prop R1 a)⟩ :=
      fun a => Classical.choose_spec (exists_filtList_get R2 (hxr_of a))
    have heInv_spec : ∀ b, (filtList R1).get (eInv b) = ⟨((filtList R2).get b).val, by dsimp [directSum]; omega⟩ :=
      fun b => Classical.choose_spec (exists_filtList_get R1 ((reach_directSum_left A B).mpr (filtList_get_prop R2 b)))
    have hL : ∀ a, eInv (e a) = a := by
      intro a; apply filtList_get_inj R1
      apply Fin.ext
      have h1 := congrArg Fin.val (heInv_spec (e a))
      have h2 := congrArg Fin.val (he_spec a)
      dsimp at h1 h2; exact h1.trans h2
    have hR : ∀ b, e (eInv b) = b := by
      intro b; apply filtList_get_inj R2
      apply Fin.ext
      have h1 := congrArg Fin.val (he_spec (eInv b))
      have h2 := congrArg Fin.val (heInv_spec b)
      dsimp at h1 h2; exact h1.trans h2
    refine ⟨algIsoOfIndexBij e eInv hL hR (fun a1 a2 => ?_)⟩
    dsimp only [compAlg, subAlg]
    rw [he_spec a1, he_spec a2]
    dsimp only [directSum]
    have hlt1 := hlt _ (filtList_get_prop R1 a1)
    have hlt2 := hlt _ (filtList_get_prop R1 a2)
    split
    · split
      · rfl
      · contradiction
    · contradiction
  have hcompR : ∀ r : Fin B.dim,
      Nonempty (AlgIso (compAlg (directSum A B) ⟨A.dim + r.val, by dsimp [directSum]; omega⟩) (compAlg B r)) := by
    intro r
    let R1 := Reach (directSum A B) ⟨A.dim + r.val, by dsimp [directSum]; omega⟩
    let R2 := Reach B r
    have hge : ∀ x : Fin (directSum A B).dim, R1 x → ¬ x.val < A.dim := by
      intro x hx hlt
      exact reach_directSum_no_cross A B ⟨x.val, hlt⟩ r (reach_symm hx)
    have hsublt : ∀ a : Fin (filtList R1).length, ((filtList R1).get a).val - A.dim < B.dim := by
      intro a
      have hlt' : ((filtList R1).get a).val < A.dim + B.dim := ((filtList R1).get a).isLt
      have hge' : ¬ ((filtList R1).get a).val < A.dim := hge _ (filtList_get_prop R1 a)
      omega
    have hxr_of : ∀ a : Fin (filtList R1).length, R2 ⟨((filtList R1).get a).val - A.dim, hsublt a⟩ := by
      intro a
      have hx : R1 ((filtList R1).get a) := filtList_get_prop R1 a
      have hxge : ¬ ((filtList R1).get a).val < A.dim := hge _ hx
      have hlt' : ((filtList R1).get a).val < A.dim + B.dim := ((filtList R1).get a).isLt
      have hxeq : (filtList R1).get a = ⟨A.dim + (((filtList R1).get a).val - A.dim), by dsimp [directSum]; omega⟩ :=
        Fin.ext (by change ((filtList R1).get a).val = A.dim + (((filtList R1).get a).val - A.dim); omega)
      exact (reach_directSum_right A B).mp (hxeq ▸ hx)
    let e : Fin (filtList R1).length → Fin (filtList R2).length := fun a =>
      Classical.choose (exists_filtList_get R2 (hxr_of a))
    let eInv : Fin (filtList R2).length → Fin (filtList R1).length := fun b =>
      Classical.choose (exists_filtList_get R1 ((reach_directSum_right A B).mpr (filtList_get_prop R2 b)))
    have he_spec : ∀ a, (filtList R2).get (e a) = ⟨((filtList R1).get a).val - A.dim, hsublt a⟩ :=
      fun a => Classical.choose_spec (exists_filtList_get R2 (hxr_of a))
    have heInv_spec : ∀ b, (filtList R1).get (eInv b) = ⟨A.dim + ((filtList R2).get b).val, by dsimp [directSum]; omega⟩ :=
      fun b => Classical.choose_spec (exists_filtList_get R1 ((reach_directSum_right A B).mpr (filtList_get_prop R2 b)))
    have hL : ∀ a, eInv (e a) = a := by
      intro a; apply filtList_get_inj R1
      apply Fin.ext
      have h1 : ((filtList R1).get (eInv (e a))).val = A.dim + ((filtList R2).get (e a)).val := congrArg Fin.val (heInv_spec (e a))
      have h2 : ((filtList R2).get (e a)).val = ((filtList R1).get a).val - A.dim := congrArg Fin.val (he_spec a)
      have hxge : ¬ ((filtList R1).get a).val < A.dim := hge _ (filtList_get_prop R1 a)
      omega
    have hR : ∀ b, e (eInv b) = b := by
      intro b; apply filtList_get_inj R2
      apply Fin.ext
      have h1 : ((filtList R2).get (e (eInv b))).val = ((filtList R1).get (eInv b)).val - A.dim := congrArg Fin.val (he_spec (eInv b))
      have h2 : ((filtList R1).get (eInv b)).val = A.dim + ((filtList R2).get b).val := congrArg Fin.val (heInv_spec b)
      omega
    refine ⟨algIsoOfIndexBij e eInv hL hR (fun a1 a2 => ?_)⟩
    dsimp only [compAlg, subAlg]
    rw [he_spec a1, he_spec a2]
    dsimp only [directSum]
    have hge1 := hge _ (filtList_get_prop R1 a1)
    have hge2 := hge _ (filtList_get_prop R1 a2)
    split
    · contradiction
    · split
      · contradiction
      · rfl
  -- Split `filtList PAB` into `< A.dim` and `≥ A.dim`
  have hsplit : ∀ (Q : Fin (A.dim + B.dim) → Prop),
      (filtList Q).length =
      (filtList (fun i : Fin A.dim => Q ⟨i.val, by omega⟩)).length +
      (filtList (fun j : Fin B.dim => Q ⟨A.dim + j.val, by omega⟩)).length := by
    intro Q
    rw [filtList_length_split Q (fun k => k.val < A.dim)]
    congr 1
    · exact filtList_length_bij (fun k => Q k ∧ k.val < A.dim) (fun i : Fin A.dim => Q ⟨i.val, by omega⟩)
        (fun k hk => ⟨k.val, hk.2⟩)
        (fun i _ => ⟨i.val, by omega⟩)
        (fun k ⟨hq, _⟩ => hq)
        (fun i hq => ⟨hq, i.isLt⟩)
        (fun _ _ => Fin.ext rfl)
        (fun _ _ => Fin.ext rfl)
    · exact filtList_length_bij (fun k => Q k ∧ ¬ k.val < A.dim) (fun j : Fin B.dim => Q ⟨A.dim + j.val, by omega⟩)
        (fun k hk => ⟨k.val - A.dim, by have := k.isLt; have := hk.2; omega⟩)
        (fun j _ => ⟨A.dim + j.val, by omega⟩)
        (fun k ⟨hq, hk⟩ => by
          have heq : (⟨A.dim + (k.val - A.dim), by have := k.isLt; omega⟩ : Fin (A.dim + B.dim)) = k :=
            Fin.ext (by dsimp; omega)
          rw [heq]; exact hq)
        (fun j hq => ⟨hq, Nat.not_lt.mpr (Nat.le_add_right _ _)⟩)
        (fun k ⟨_, hk⟩ => Fin.ext (by dsimp; omega))
        (fun j _ => Fin.ext (by dsimp; omega))
  unfold countComp
  change (filtList (fun r : Fin (A.dim + B.dim) => isRep (directSum A B) r ∧ PropAlg (compAlg (directSum A B) r))).length = _
  rw [hsplit]
  congr 1
  · apply filtList_length_bij _ _ (fun i _ => i) (fun i _ => i)
    · intro i ⟨hrep, hprop⟩
      refine ⟨?_, (hInv _ _ (hcompL i)).mp hprop⟩
      intro j hr
      exact hrep ⟨j.val, by dsimp [directSum]; omega⟩ ((reach_directSum_left A B).mpr hr)
    · intro i ⟨hrep, hprop⟩
      refine ⟨?_, (hInv _ _ (hcompL i)).mpr hprop⟩
      intro x hr
      by_cases hx : x.val < A.dim
      · exact hrep ⟨x.val, hx⟩ ((reach_directSum_left A B).mp hr)
      · exfalso
        have hltB : x.val - A.dim < B.dim := by have := x.isLt; dsimp [directSum] at this; omega
        have hx' : x = ⟨A.dim + (x.val - A.dim), by dsimp [directSum]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hx'] at hr
        exact reach_directSum_no_cross A B i ⟨x.val - A.dim, hltB⟩ hr
    · intro _ _; rfl
    · intro _ _; rfl
  · apply filtList_length_bij _ _ (fun j _ => j) (fun j _ => j)
    · intro j ⟨hrep, hprop⟩
      refine ⟨?_, (hInv _ _ (hcompR j)).mp hprop⟩
      intro j' hr
      have hle := hrep ⟨A.dim + j'.val, by dsimp [directSum]; omega⟩ ((reach_directSum_right A B).mpr hr)
      dsimp at hle; omega
    · intro j ⟨hrep, hprop⟩
      refine ⟨?_, (hInv _ _ (hcompR j)).mpr hprop⟩
      intro x hr
      by_cases hx : x.val < A.dim
      · exfalso; exact reach_directSum_no_cross A B ⟨x.val, hx⟩ j (reach_symm hr)
      · have hltB : x.val - A.dim < B.dim := by have := x.isLt; dsimp [directSum] at this; omega
        have hx' : x = ⟨A.dim + (x.val - A.dim), by dsimp [directSum]; omega⟩ := Fin.ext (by dsimp; omega)
        rw [hx'] at hr
        have hle := hrep ⟨x.val - A.dim, hltB⟩ ((reach_directSum_right A B).mp hr)
        dsimp at hle ⊢; omega
    · intro _ _; rfl
    · intro _ _; rfl

/-- Strong-induction Krull–Schmidt invariance of component multiplicities under `AlgIso`. -/
theorem countComp_congr (PropAlg : NDEvoAlg K → Prop)
    (hInv : ∀ X Y : NDEvoAlg K, Nonempty (AlgIso X Y) → (PropAlg X ↔ PropAlg Y)) :
    ∀ (n : Nat) (A B : NDEvoAlg K), A.dim ≤ n → AlgIso A B →
      countComp PropAlg A = countComp PropAlg B := by
  intro n
  induction n with
  | zero =>
    intro A B hle φ
    have hA0 : A.dim = 0 := Nat.eq_zero_of_le_zero hle
    have hB0 : B.dim = 0 := (algIso_dim_eq φ).symm.trans hA0
    unfold countComp
    have h1 : (filtList (fun r : Fin A.dim => isRep A r ∧ PropAlg (compAlg A r))).length = 0 := by
      cases h : filtList (fun r : Fin A.dim => isRep A r ∧ PropAlg (compAlg A r)) with
      | nil => rfl
      | cons r _ => exact Fin.elim0 (hA0 ▸ r)
    have h2 : (filtList (fun r : Fin B.dim => isRep B r ∧ PropAlg (compAlg B r))).length = 0 := by
      cases h : filtList (fun r : Fin B.dim => isRep B r ∧ PropAlg (compAlg B r)) with
      | nil => rfl
      | cons r _ => exact Fin.elim0 (hB0 ▸ r)
    rw [h1, h2]
  | succ n ih =>
    intro A B hle φ
    by_cases hA0 : A.dim = 0
    · exact ih A B (by omega) φ
    · have hpos : 0 < A.dim := Nat.pos_of_ne_zero hA0
      let r0 : Fin A.dim := ⟨0, hpos⟩
      let A1 := compAlg A r0
      let A2 := subAlg A (fun i => ¬ Reach A r0 i) (adjClosed_not (reach_adjClosed A r0))
      have hsplitA := algIso_directSum_subAlg A (Reach A r0) (reach_adjClosed A r0)
      have hdimA : A1.dim + A2.dim = A.dim := algIso_dim_eq hsplitA
      have hpos1 : 0 < A1.dim := (compAlg_connected A r0).1
      have hle2 : A2.dim ≤ n := by omega
      rcases direct_summand_partition A1 A2 B (hsplitA.trans φ) with ⟨P, hP, ⟨φ1⟩, ⟨φ2⟩⟩
      let B1 := subAlg B P hP
      let B2 := subAlg B (fun i => ¬ P i) (adjClosed_not hP)
      have hsplitB := algIso_directSum_subAlg B P hP
      -- Relate `countComp A` to `countComp A1 + countComp A2`, and `countComp B` to `countComp B1 + countComp B2`
      -- Wait: `hsplitA : directSum A1 A2 ≃ A` is an index bijection!
      -- Actually, we need `countComp A = countComp (directSum A1 A2)` WITHOUT circularity!
      -- Prove directly: for any `AdjClosed` `Q`, `countComp PropAlg A = countComp PropAlg (subAlg A Q) + countComp PropAlg (subAlg A (¬ Q))`!
      have hsplit_count : ∀ (E : NDEvoAlg K) (Q : Fin E.dim → Prop) (hQ : AdjClosed E Q),
          countComp PropAlg E =
          countComp PropAlg (subAlg E Q hQ) + countComp PropAlg (subAlg E (fun i => ¬ Q i) (adjClosed_not hQ)) := by
        intro E Q hQ
        rw [← countComp_directSum PropAlg hInv]
        -- `E` and `directSum (subAlg E Q) (subAlg E (¬ Q))` are connected-component-wise identical via `algIso_directSum_subAlg`
        -- Even simpler: prove `countComp` is invariant under `algIsoOfIndexBij`!
        let S1 := subAlg E Q hQ
        let S2 := subAlg E (fun i => ¬ Q i) (adjClosed_not hQ)
        let D := directSum S1 S2
        -- Wait: `algIso_directSum_subAlg` already has the exact index bijection `e : Fin D.dim → Fin E.dim`,
        -- which preserves `Adj`, `Reach`, and `compAlg`!
        have hcomp_split : ∀ (r : Fin E.dim),
            (Q r → ∃ a : Fin S1.dim, (filtList Q).get a = r ∧
              (isRep E r ↔ isRep S1 a) ∧ Nonempty (AlgIso (compAlg E r) (compAlg S1 a))) ∧
            (¬ Q r → ∃ b : Fin S2.dim, (filtList (fun i => ¬ Q i)).get b = r ∧
              (isRep E r ↔ isRep S2 b) ∧ Nonempty (AlgIso (compAlg E r) (compAlg S2 b))) := by
          intro r
          constructor
          · intro hqr
            rcases exists_filtList_get Q hqr with ⟨a, ha⟩
            refine ⟨a, ha, ?_, ?_⟩
            · constructor
              · intro hrep a' hr'
                have hreach : Reach E ((filtList Q).get a) ((filtList Q).get a') := by
                  induction hr' with
                  | refl => exact Reach.refl _
                  | step _ hadj ih' => exact Reach.step ih' hadj
                rw [ha] at hreach
                have hle' := hrep ((filtList Q).get a') hreach
                -- `filtList Q` is strictly increasing!
                have hmono : ∀ x y : Fin (filtList Q).length,
                    ((filtList Q).get x).val ≤ ((filtList Q).get y).val → x.val ≤ y.val := by
                  intro x y hxy
                  by_cases hlt : y.val < x.val
                  · have hlt' : ((filtList Q).get y).val < ((filtList Q).get x).val :=
                      pairwise_lt_get (pairwise_filter _ (finRange_pairwise_lt E.dim)) hlt
                    omega
                  · omega
                rw [← ha] at hle'
                exact hmono a a' hle'
              · intro hrep j hr
                have hqj : Q j := adjClosed_reach hQ hqr hr
                rcases exists_filtList_get Q hqj with ⟨a', ha'⟩
                have hr' : Reach S1 a a' := subAlg_reach_of_reach E Q hQ (by rw [ha, ha']; exact hr)
                have hle' := hrep a' hr'
                rw [← ha, ← ha']
                by_cases hlt : a.val < a'.val
                · exact Nat.le_of_lt (pairwise_lt_get (pairwise_filter _ (finRange_pairwise_lt E.dim)) hlt)
                · have heq : a = a' := Fin.ext (by omega)
                  subst heq; exact Nat.le_refl _
            · -- `compAlg E r ≃ compAlg S1 a`
              let R1 := Reach E r
              let R2 := Reach S1 a
              have ha'_of : ∀ x : Fin (filtList R1).length, Q ((filtList R1).get x) :=
                fun x => adjClosed_reach hQ hqr (filtList_get_prop R1 x)
              have hr2_of : ∀ x : Fin (filtList R1).length,
                  R2 (Classical.choose (exists_filtList_get Q (ha'_of x))) := by
                intro x
                have h1 := Classical.choose_spec (exists_filtList_get Q (ha'_of x))
                have hx : Reach E r ((filtList R1).get x) := filtList_get_prop R1 x
                have hreach : Reach E ((filtList Q).get a) ((filtList Q).get (Classical.choose (exists_filtList_get Q (ha'_of x)))) := by
                  rw [ha, h1]; exact hx
                exact subAlg_reach_of_reach E Q hQ hreach
              have hr1_of : ∀ y : Fin (filtList R2).length, R1 ((filtList Q).get ((filtList R2).get y)) := by
                intro y
                have hgen : ∀ z : Fin S1.dim, Reach S1 a z → Reach E ((filtList Q).get a) ((filtList Q).get z) := by
                  intro z hz
                  induction hz with
                  | refl => exact Reach.refl _
                  | step _ hadj ih' => exact Reach.step ih' hadj
                have hreach := hgen ((filtList R2).get y) (filtList_get_prop R2 y)
                rw [ha] at hreach; exact hreach
              let f : Fin (filtList R1).length → Fin (filtList R2).length := fun x =>
                Classical.choose (exists_filtList_get R2 (hr2_of x))
              let fInv : Fin (filtList R2).length → Fin (filtList R1).length := fun y =>
                Classical.choose (exists_filtList_get R1 (hr1_of y))
              have hf_spec : ∀ x, (filtList Q).get ((filtList R2).get (f x)) = (filtList R1).get x := by
                intro x
                have h1 : (filtList R2).get (f x) = Classical.choose (exists_filtList_get Q (ha'_of x)) :=
                  Classical.choose_spec (exists_filtList_get R2 (hr2_of x))
                have h2 : (filtList Q).get (Classical.choose (exists_filtList_get Q (ha'_of x))) = (filtList R1).get x :=
                  Classical.choose_spec (exists_filtList_get Q (ha'_of x))
                rw [h1, h2]
              have hfInv_spec : ∀ y, (filtList R1).get (fInv y) = (filtList Q).get ((filtList R2).get y) :=
                fun y => Classical.choose_spec (exists_filtList_get R1 (hr1_of y))
              have hL : ∀ x, fInv (f x) = x := by
                intro x; apply filtList_get_inj R1
                rw [hfInv_spec (f x), hf_spec x]
              have hR : ∀ y, f (fInv y) = y := by
                intro y; apply filtList_get_inj R2; apply filtList_get_inj Q
                rw [hf_spec (fInv y), hfInv_spec y]
              refine ⟨algIsoOfIndexBij f fInv hL hR (fun x1 x2 => ?_)⟩
              change E.ω ((filtList R1).get x1) ((filtList R1).get x2) =
                     E.ω ((filtList Q).get ((filtList R2).get (f x1))) ((filtList Q).get ((filtList R2).get (f x2)))
              rw [hf_spec x1, hf_spec x2]
          · intro hnqr
            rcases exists_filtList_get (fun i => ¬ Q i) hnqr with ⟨b, hb⟩
            refine ⟨b, hb, ?_, ?_⟩
            · constructor
              · intro hrep b' hr'
                have hreach : Reach E ((filtList (fun i => ¬ Q i)).get b) ((filtList (fun i => ¬ Q i)).get b') := by
                  induction hr' with
                  | refl => exact Reach.refl _
                  | step _ hadj ih' => exact Reach.step ih' hadj
                rw [hb] at hreach
                have hle' := hrep ((filtList (fun i => ¬ Q i)).get b') hreach
                have hmono : ∀ x y : Fin (filtList (fun i => ¬ Q i)).length,
                    ((filtList (fun i => ¬ Q i)).get x).val ≤ ((filtList (fun i => ¬ Q i)).get y).val → x.val ≤ y.val := by
                  intro x y hxy
                  by_cases hlt : y.val < x.val
                  · have hlt' : ((filtList (fun i => ¬ Q i)).get y).val < ((filtList (fun i => ¬ Q i)).get x).val :=
                      pairwise_lt_get (pairwise_filter _ (finRange_pairwise_lt E.dim)) hlt
                    omega
                  · omega
                rw [← hb] at hle'
                exact hmono b b' hle'
              · intro hrep j hr
                have hnqj : ¬ Q j := adjClosed_reach (adjClosed_not hQ) hnqr hr
                rcases exists_filtList_get (fun i => ¬ Q i) hnqj with ⟨b', hb'⟩
                have hr' : Reach S2 b b' := subAlg_reach_of_reach E (fun i => ¬ Q i) (adjClosed_not hQ) (by rw [hb, hb']; exact hr)
                have hle' := hrep b' hr'
                rw [← hb, ← hb']
                by_cases hlt : b.val < b'.val
                · exact Nat.le_of_lt (pairwise_lt_get (pairwise_filter _ (finRange_pairwise_lt E.dim)) hlt)
                · have heq : b = b' := Fin.ext (by omega)
                  subst heq; exact Nat.le_refl _
            · let R1 := Reach E r
              let R2 := Reach S2 b
              have hb'_of : ∀ x : Fin (filtList R1).length, ¬ Q ((filtList R1).get x) :=
                fun x => adjClosed_reach (adjClosed_not hQ) hnqr (filtList_get_prop R1 x)
              have hr2_of : ∀ x : Fin (filtList R1).length,
                  R2 (Classical.choose (exists_filtList_get (fun i => ¬ Q i) (hb'_of x))) := by
                intro x
                have h1 := Classical.choose_spec (exists_filtList_get (fun i => ¬ Q i) (hb'_of x))
                have hx : Reach E r ((filtList R1).get x) := filtList_get_prop R1 x
                have hreach : Reach E ((filtList (fun i => ¬ Q i)).get b) ((filtList (fun i => ¬ Q i)).get (Classical.choose (exists_filtList_get (fun i => ¬ Q i) (hb'_of x)))) := by
                  rw [hb, h1]; exact hx
                exact subAlg_reach_of_reach E (fun i => ¬ Q i) (adjClosed_not hQ) hreach
              have hr1_of : ∀ y : Fin (filtList R2).length, R1 ((filtList (fun i => ¬ Q i)).get ((filtList R2).get y)) := by
                intro y
                have hgen : ∀ z : Fin S2.dim, Reach S2 b z →
                    Reach E ((filtList (fun i => ¬ Q i)).get b) ((filtList (fun i => ¬ Q i)).get z) := by
                  intro z hz
                  induction hz with
                  | refl => exact Reach.refl _
                  | step _ hadj ih' => exact Reach.step ih' hadj
                have hreach := hgen ((filtList R2).get y) (filtList_get_prop R2 y)
                rw [hb] at hreach; exact hreach
              let f : Fin (filtList R1).length → Fin (filtList R2).length := fun x =>
                Classical.choose (exists_filtList_get R2 (hr2_of x))
              let fInv : Fin (filtList R2).length → Fin (filtList R1).length := fun y =>
                Classical.choose (exists_filtList_get R1 (hr1_of y))
              have hf_spec : ∀ x, (filtList (fun i => ¬ Q i)).get ((filtList R2).get (f x)) = (filtList R1).get x := by
                intro x
                have h1 : (filtList R2).get (f x) = Classical.choose (exists_filtList_get (fun i => ¬ Q i) (hb'_of x)) :=
                  Classical.choose_spec (exists_filtList_get R2 (hr2_of x))
                have h2 : (filtList (fun i => ¬ Q i)).get (Classical.choose (exists_filtList_get (fun i => ¬ Q i) (hb'_of x))) = (filtList R1).get x :=
                  Classical.choose_spec (exists_filtList_get (fun i => ¬ Q i) (hb'_of x))
                rw [h1, h2]
              have hfInv_spec : ∀ y, (filtList R1).get (fInv y) = (filtList (fun i => ¬ Q i)).get ((filtList R2).get y) :=
                fun y => Classical.choose_spec (exists_filtList_get R1 (hr1_of y))
              have hL : ∀ x, fInv (f x) = x := by
                intro x; apply filtList_get_inj R1
                rw [hfInv_spec (f x), hf_spec x]
              have hR : ∀ y, f (fInv y) = y := by
                intro y; apply filtList_get_inj R2; apply filtList_get_inj (fun i => ¬ Q i)
                rw [hf_spec (fInv y), hfInv_spec y]
              refine ⟨algIsoOfIndexBij f fInv hL hR (fun x1 x2 => ?_)⟩
              change E.ω ((filtList R1).get x1) ((filtList R1).get x2) =
                     E.ω ((filtList (fun i => ¬ Q i)).get ((filtList R2).get (f x1))) ((filtList (fun i => ¬ Q i)).get ((filtList R2).get (f x2)))
              rw [hf_spec x1, hf_spec x2]
        -- Split `filtList` of `E` into `Q` and `¬ Q`, and biject each half with `S1` and `S2`
        rw [countComp_directSum PropAlg hInv]
        unfold countComp
        let PE : Fin E.dim → Prop := fun r => isRep E r ∧ PropAlg (compAlg E r)
        change (filtList PE).length = _
        rw [filtList_length_split PE Q]
        congr 1
        · exact filtList_length_bij (fun r => PE r ∧ Q r) (fun a : Fin S1.dim => isRep S1 a ∧ PropAlg (compAlg S1 a))
            (fun r hr => Classical.choose (exists_filtList_get Q hr.2))
            (fun a _ => (filtList Q).get a)
            (fun r ⟨⟨hrep, hpr⟩, hqr⟩ => by
              rcases (hcomp_split r).1 hqr with ⟨a, ha, hrep_iff, hiso⟩
              have heq : Classical.choose (exists_filtList_get Q hqr) = a :=
                filtList_get_inj Q ((Classical.choose_spec (exists_filtList_get Q hqr)).trans ha.symm)
              have hres : isRep S1 a ∧ PropAlg (compAlg S1 a) := ⟨hrep_iff.mp hrep, (hInv _ _ hiso).mp hpr⟩
              exact heq.symm ▸ hres)
            (fun a ⟨hrep, hpa⟩ => by
              have hq := filtList_get_prop Q a
              rcases (hcomp_split ((filtList Q).get a)).1 hq with ⟨a', ha', hrep_iff, hiso⟩
              have heq : a' = a := filtList_get_inj Q ha'
              subst heq
              exact ⟨⟨hrep_iff.mpr hrep, (hInv _ _ hiso).mpr hpa⟩, hq⟩)
            (fun r hr => Classical.choose_spec (exists_filtList_get Q hr.2))
            (fun a _ => filtList_get_inj Q (Classical.choose_spec (exists_filtList_get Q (filtList_get_prop Q a))))
        · exact filtList_length_bij (fun r => PE r ∧ ¬ Q r) (fun b : Fin S2.dim => isRep S2 b ∧ PropAlg (compAlg S2 b))
            (fun r hr => Classical.choose (exists_filtList_get (fun i => ¬ Q i) hr.2))
            (fun b _ => (filtList (fun i => ¬ Q i)).get b)
            (fun r ⟨⟨hrep, hpr⟩, hnqr⟩ => by
              rcases (hcomp_split r).2 hnqr with ⟨b, hb, hrep_iff, hiso⟩
              have heq : Classical.choose (exists_filtList_get (fun i => ¬ Q i) hnqr) = b :=
                filtList_get_inj (fun i => ¬ Q i) ((Classical.choose_spec (exists_filtList_get (fun i => ¬ Q i) hnqr)).trans hb.symm)
              have hres : isRep S2 b ∧ PropAlg (compAlg S2 b) := ⟨hrep_iff.mp hrep, (hInv _ _ hiso).mp hpr⟩
              exact heq.symm ▸ hres)
            (fun b ⟨hrep, hpb⟩ => by
              have hnq := filtList_get_prop (fun i => ¬ Q i) b
              rcases (hcomp_split ((filtList (fun i => ¬ Q i)).get b)).2 hnq with ⟨b', hb', hrep_iff, hiso⟩
              have heq : b' = b := filtList_get_inj (fun i => ¬ Q i) hb'
              subst heq
              exact ⟨⟨hrep_iff.mpr hrep, (hInv _ _ hiso).mpr hpb⟩, hnq⟩)
            (fun r hr => Classical.choose_spec (exists_filtList_get (fun i => ¬ Q i) hr.2))
            (fun b _ => filtList_get_inj (fun i => ¬ Q i) (Classical.choose_spec (exists_filtList_get (fun i => ¬ Q i) (filtList_get_prop (fun i => ¬ Q i) b))))
      rw [hsplit_count A (Reach A r0) (reach_adjClosed A r0), hsplit_count B P hP]
      have hB1_conn : IsConnected B1 := connected_of_algIso (compAlg_connected A r0) φ1
      have h1_eq : countComp PropAlg A1 = countComp PropAlg B1 := by
        rw [countComp_connected PropAlg hInv A1 (compAlg_connected A r0),
            countComp_connected PropAlg hInv B1 hB1_conn]
        by_cases hp : PropAlg A1
        · have hpB : PropAlg B1 := (hInv _ _ ⟨φ1⟩).mp hp
          simp only [hp, hpB, ite_true]
        · have hpB : ¬ PropAlg B1 := fun h => hp ((hInv _ _ ⟨φ1⟩).mpr h)
          simp only [hp, hpB, ite_false]
      have h2_eq : countComp PropAlg A2 = countComp PropAlg B2 := ih A2 B2 hle2 φ2
      exact congr (congrArg Nat.add h1_eq) h2_eq

/-! ## Section 5: The Family `algP K d` ($d \ge 3$) and the Four-Case Obstruction -/

def algP_ω (K : Type u) [EvoField K] (d : Nat) (i j : Fin d) : K :=
  if (i.val = 0 ∧ (j.val = 0 ∨ j.val = 1)) ∨
     (i.val + 1 = j.val) ∨
     (i.val + 1 = d ∧ j.val = 0) then fOne else fZero

def algP (K : Type u) [EvoField K] (d : Nat) (hd : 3 ≤ d) : NDEvoAlg K where
  dim := d
  ω := algP_ω K d
  nondeg := fun i => by
    by_cases hlast : i.val + 1 = d
    · refine ⟨⟨0, by omega⟩, ?_⟩
      dsimp [algP_ω]
      simp only [hlast, true_and, or_true, ite_true]
      exact EvoField.zero_ne_one.symm
    · refine ⟨⟨i.val + 1, by omega⟩, ?_⟩
      dsimp [algP_ω]
      simp only [or_true, true_or, ite_true]
      exact EvoField.zero_ne_one.symm

theorem algP_connected (d : Nat) (hd : 3 ≤ d) : IsConnected (algP K d hd) := by
  refine ⟨by dsimp [algP]; omega, ?_⟩
  have hfrom0 : ∀ (k : Nat) (hk : k < d), Reach (algP K d hd) ⟨0, by dsimp [algP]; omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact Reach.refl _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      refine Reach.step h1 ?_
      left; dsimp [algP, algP_ω]
      simp only [or_true, true_or, ite_true]
      exact EvoField.zero_ne_one.symm
  intro i j
  exact reach_trans (reach_symm (hfrom0 i.val i.isLt)) (hfrom0 j.val j.isLt)

/-- Unique natural basis / digraph isomorphism for `algP K d` ($d \ge 3$). -/
theorem algIso_algP_graph_iso (A : NDEvoAlg K) (d : Nat) (hd : 3 ≤ d)
    (φ : AlgIso A (algP K d hd)) :
    ∃ (σ : Fin A.dim → Fin d) (τ : Fin d → Fin A.dim),
      (∀ i, τ (σ i) = i) ∧ (∀ j, σ (τ j) = j) ∧
      (∀ i j, A.ω i j ≠ fZero ↔ algP_ω K d (σ i) (σ j) ≠ fZero) := by
  have hdim : A.dim = d := algIso_dim_eq φ
  -- In `algP K d`, `evoMul (algP K d hd) u v = 0` forces `u j * v j = 0` for every `j`!
  have hmul_zero_coord : ∀ (u v : Fin d → K),
      evoMul (algP K d hd) u v = vecZero d → ∀ j : Fin d, fMul (u j) (v j) = fZero := by
    intro u v huv
    have hlt : ∀ j : Fin d, j.val + 1 < d → fMul (u j) (v j) = fZero := by
      intro j hj
      have hc : finSum (fun t : Fin d => fMul (fMul (u t) (v t)) (algP_ω K d t ⟨j.val + 1, hj⟩)) = fZero :=
        congrFun huv ⟨j.val + 1, hj⟩
      have hsingle : finSum (fun t : Fin d =>
          fMul (fMul (u t) (v t)) (algP_ω K d t ⟨j.val + 1, hj⟩)) = fMul (u j) (v j) := by
        have h1 : finSum (fun t : Fin d =>
            fMul (fMul (u t) (v t)) (algP_ω K d t ⟨j.val + 1, hj⟩)) =
            finSum (fun t : Fin d => if t = j then fMul (u j) (v j) else fZero) := by
          apply finSum_congr; intro t
          by_cases ht : t = j
          · subst ht; dsimp [algP_ω]
            simp only [or_true, true_or, ite_true, fMul_one]
          · simp only [ht, ite_false]
            have hne : t.val ≠ j.val := fun hv => ht (Fin.ext hv)
            have h0 : algP_ω K d t ⟨j.val + 1, hj⟩ = fZero := by
              dsimp [algP_ω]
              split
              · rename_i h; omega
              · rfl
            rw [h0, fMul_zero]
        rw [h1, finSum_single]
      rw [hsingle] at hc; exact hc
    intro j
    by_cases hj : j.val + 1 < d
    · exact hlt j hj
    · have hjlast : j.val + 1 = d := by have := j.isLt; omega
      have h0 : fMul (u ⟨0, by omega⟩) (v ⟨0, by omega⟩) = fZero := hlt ⟨0, by omega⟩ (by dsimp; omega)
      have hc : finSum (fun t : Fin d => fMul (fMul (u t) (v t)) (algP_ω K d t ⟨0, by omega⟩)) = fZero :=
        congrFun huv ⟨0, by dsimp [algP]; omega⟩
      have hsingle : finSum (fun t : Fin d =>
          fMul (fMul (u t) (v t)) (algP_ω K d t ⟨0, by omega⟩)) = fMul (u j) (v j) := by
        have h1 : finSum (fun t : Fin d =>
            fMul (fMul (u t) (v t)) (algP_ω K d t ⟨0, by omega⟩)) =
            finSum (fun t : Fin d => if t = j then fMul (u j) (v j) else fZero) := by
          apply finSum_congr; intro t
          by_cases ht : t = j
          · subst ht; dsimp [algP_ω]
            simp only [hjlast, and_self, or_true, ite_true, fMul_one]
          · simp only [ht, ite_false]
            by_cases ht0 : t.val = 0
            · have heq : t = ⟨0, by omega⟩ := Fin.ext ht0
              rw [heq, h0, fZero_mul]
            · have hne : t.val ≠ j.val := fun hv => ht (Fin.ext hv)
              have hω0 : algP_ω K d t ⟨0, by omega⟩ = fZero := by
                dsimp [algP_ω]
                split
                · rename_i h; omega
                · rfl
              rw [hω0, fMul_zero]
        rw [h1, finSum_single]
      rw [hsingle] at hc; exact hc
  let M : Fin A.dim → Fin d → K := fun i j => φ.toFun (basisVec i) j
  -- Each column `j` has at most one nonzero entry
  have hcol_uniq : ∀ (i1 i2 : Fin A.dim) (j : Fin d), M i1 j ≠ fZero → M i2 j ≠ fZero → i1 = i2 := by
    intro i1 i2 j h1 h2
    by_cases heq : i1 = i2
    · exact heq
    · exfalso
      have hmul : evoMul (algP K d hd) (φ.toFun (basisVec i1)) (φ.toFun (basisVec i2)) = vecZero (algP K d hd).dim := by
        rw [← φ.map_mul, evoMul_basis_ne A heq, algIso_map_zero φ]
      have hz := hmul_zero_coord _ _ hmul j
      cases fMul_eq_zero hz with
      | inl ha => exact h1 ha
      | inr hb => exact h2 hb
  -- Each column `j` has at least one nonzero entry (by surjectivity of `φ`)
  have hcol_ex : ∀ j : Fin d, ∃ i : Fin A.dim, M i j ≠ fZero := by
    intro j
    by_cases h : ∃ i : Fin A.dim, M i j ≠ fZero
    · exact h
    · exfalso
      let x := φ.invFun (basisVec j)
      have hx : x = linComb x (fun i => basisVec i) := by funext t; exact vec_eq_linComb_basis x t
      have hbj : basisVec j = linComb x (fun i => φ.toFun (basisVec i)) := by
        have h1 := congrArg φ.toFun hx
        rw [φ.right_inv, algIso_map_linComb φ] at h1
        exact h1
      have h10 := congrFun hbj j
      dsimp [basisVec, linComb] at h10
      simp only [ite_true] at h10
      have hz : finSum (fun i : Fin A.dim => fMul (x i) (M i j)) = fZero := by
        have hc : finSum (fun i : Fin A.dim => fMul (x i) (M i j)) =
            finSum (fun _ : Fin A.dim => (fZero : K)) := by
          apply finSum_congr; intro i
          have hi : M i j = fZero := by
            by_cases h0 : M i j = fZero
            · exact h0
            · exact absurd ⟨i, h0⟩ h
          rw [hi, fMul_zero]
        rw [hc]; exact finSum_zero
      rw [hz] at h10
      exact EvoField.zero_ne_one h10.symm
  -- Each row `i` has at least one nonzero entry (by injectivity of `φ`)
  have hrow_ex : ∀ i : Fin A.dim, ∃ j : Fin d, M i j ≠ fZero := by
    intro i
    by_cases h : ∃ j : Fin d, M i j ≠ fZero
    · exact h
    · exfalso
      have h0 : φ.toFun (basisVec i) = vecZero (algP K d hd).dim := by
        funext j
        by_cases hj : M i j = fZero
        · exact hj
        · exact absurd ⟨j, hj⟩ h
      have hb0 : (basisVec i : Fin A.dim → K) = vecZero A.dim := by
        have h1 := congrArg φ.invFun h0
        rw [φ.left_inv] at h1
        have hz : φ.invFun (vecZero (algP K d hd).dim) = vecZero A.dim := by
          rw [← algIso_map_zero φ, φ.left_inv]
        rw [hz] at h1; exact h1
      have h10 := congrFun hb0 i
      dsimp [basisVec, vecZero] at h10
      simp only [ite_true] at h10
      exact @EvoField.zero_ne_one K _ h10.symm
  let τ : Fin d → Fin A.dim := fun j => Classical.choose (hcol_ex j)
  have hτ_nz : ∀ j : Fin d, M (τ j) j ≠ fZero := fun j => Classical.choose_spec (hcol_ex j)
  have hτ_surj : ∀ i : Fin A.dim, ∃ j : Fin d, τ j = i := by
    intro i
    rcases hrow_ex i with ⟨j, hj⟩
    exact ⟨j, hcol_uniq (τ j) i j (hτ_nz j) hj⟩
  -- Since `A.dim = d` and `τ : Fin d → Fin A.dim` is surjective, `τ` is also injective!
  have hτ_inj : ∀ j1 j2 : Fin d, τ j1 = τ j2 → j1 = j2 := by
    intro j1 j2 heq
    by_cases hne : j1 = j2
    · exact hne
    · exfalso
      -- If `τ j1 = τ j2` with `j1 ≠ j2`, then `τ` maps `Fin d \ {j2}` (size `d - 1`) surjectively onto `Fin A.dim` (size `d`), impossible!
      have hsurj' : ∀ i : Fin A.dim, ∃ j : Fin d, j ≠ j2 ∧ τ j = i := by
        intro i
        rcases hτ_surj i with ⟨j, hj⟩
        by_cases hj2 : j = j2
        · subst hj2; exact ⟨j1, hne, heq.trans hj⟩
        · exact ⟨j, hj2, hj⟩
      have hlt : (filtList (fun j : Fin d => j ≠ j2)).length < d := by
        have hsum := filtList_length_add_not (fun j : Fin d => j ≠ j2)
        have hpos : 0 < (filtList (fun j : Fin d => ¬ (j ≠ j2))).length := by
          rcases exists_filtList_get (fun j : Fin d => ¬ (j ≠ j2)) (fun h => h rfl) with ⟨a, _⟩
          exact Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt
        omega
      -- Inject `Fin A.dim` into `Fin (filtList (· ≠ j2)).length` via `hsurj'`
      have hge : A.dim ≤ (filtList (fun j : Fin d => j ≠ j2)).length := by
        have hbij := filtList_length_bij
          (fun _ : Fin A.dim => True)
          (fun j : Fin d => j ≠ j2 ∧ ∃ i : Fin A.dim, Classical.choose (hsurj' i) = j)
          (fun i _ => Classical.choose (hsurj' i))
          (fun j _ => τ j)
          (fun i _ => ⟨(Classical.choose_spec (hsurj' i)).1, ⟨i, rfl⟩⟩)
          (fun _ _ => trivial)
          (fun i _ => (Classical.choose_spec (hsurj' i)).2)
          (fun j ⟨_, ⟨i, hi⟩⟩ => by rw [← hi, (Classical.choose_spec (hsurj' i)).2])
        have hA_len : (filtList (fun _ : Fin A.dim => True)).length = A.dim := by
          have hsum := filtList_length_add_not (fun _ : Fin A.dim => True)
          have h0 : (filtList (fun _ : Fin A.dim => ¬ True)).length = 0 := by
            cases h : filtList (fun _ : Fin A.dim => ¬ True) with
            | nil => rfl
            | cons x _ =>
              have hm : x ∈ filtList (fun _ : Fin A.dim => ¬ True) := by rw [h]; exact List.mem_cons_self ..
              exact False.elim (((mem_filtList (fun _ : Fin A.dim => ¬ True) x).mp hm) trivial)
          omega
        have hsub : (filtList (fun j : Fin d => j ≠ j2 ∧ ∃ i : Fin A.dim, Classical.choose (hsurj' i) = j)).length ≤
            (filtList (fun j : Fin d => j ≠ j2)).length := by
          have hsp := filtList_length_split (fun j : Fin d => j ≠ j2) (fun j => ∃ i : Fin A.dim, Classical.choose (hsurj' i) = j)
          omega
        omega
      omega
  let σ : Fin A.dim → Fin d := fun i => Classical.choose (hτ_surj i)
  have hL : ∀ i, τ (σ i) = i := fun i => Classical.choose_spec (hτ_surj i)
  have hR : ∀ j, σ (τ j) = j := fun j => hτ_inj (σ (τ j)) j (hL (τ j))
  -- Now `φ (basisVec i) = M i (σ i) • basisVec (σ i)`!
  have hphi_basis : ∀ i : Fin A.dim, φ.toFun (basisVec i) = vecSmul (M i (σ i)) (basisVec (σ i)) := by
    intro i; funext (j : Fin d)
    change M i j = fMul (M i (σ i)) (if j = σ i then fOne else fZero)
    by_cases hj : j = σ i
    · subst hj; simp only [ite_true, fMul_one]
    · simp only [hj, ite_false, fMul_zero]
      by_cases hm : M i j = fZero
      · exact hm
      · exfalso
        have hti : τ j = i := hcol_uniq (τ j) i j (hτ_nz j) hm
        have := congrArg σ hti
        rw [hR j] at this
        exact hj this
  have hlam_nz : ∀ i : Fin A.dim, M i (σ i) ≠ fZero := by
    intro i
    have h := hτ_nz (σ i)
    rw [hL i] at h; exact h
  refine ⟨σ, τ, hL, hR, ?_⟩
  intro i j
  have hsq1 : φ.toFun (evoMul A (basisVec i) (basisVec i)) =
      evoMul (algP K d hd) (φ.toFun (basisVec i)) (φ.toFun (basisVec i)) := φ.map_mul _ _
  have hsqL : φ.toFun (evoMul A (basisVec i) (basisVec i)) (σ j) = fMul (A.ω i j) (M j (σ j)) := by
    have h1 : evoMul A (basisVec i) (basisVec i) = linComb (fun k => A.ω i k) (fun k => basisVec k) := by
      rw [evoMul_basis_self]; funext t; exact vec_eq_linComb_basis (fun k => A.ω i k) t
    rw [h1, algIso_map_linComb φ]
    dsimp [linComb]
    have h2 : finSum (fun k : Fin A.dim => fMul (A.ω i k) (φ.toFun (basisVec k) (σ j))) =
        finSum (fun k : Fin A.dim => if k = j then fMul (A.ω i j) (M j (σ j)) else fZero) := by
      apply finSum_congr; intro k
      rw [hphi_basis k]
      dsimp [vecSmul, basisVec]
      by_cases hk : k = j
      · subst hk; simp only [ite_true, fMul_one]
      · have hne : σ j ≠ σ k := fun heq => hk (by have := congrArg τ heq; rw [hL, hL] at this; exact this.symm)
        simp only [hk, hne, ite_false, fMul_zero]
    rw [h2, finSum_single]
  have hsqR : evoMul (algP K d hd) (φ.toFun (basisVec i)) (φ.toFun (basisVec i)) (σ j) =
      fMul (fMul (M i (σ i)) (M i (σ i))) (algP_ω K d (σ i) (σ j)) := by
    let P := algP K d hd
    let bi : Fin P.dim := σ i
    have hpb : φ.toFun (basisVec i) = vecSmul (M i (σ i)) (basisVec bi) := hphi_basis i
    change evoMul P (φ.toFun (basisVec i)) (φ.toFun (basisVec i)) (σ j) = _
    rw [hpb, evoMul_smul_left P, evoMul_smul_right P, evoMul_basis_self P]
    dsimp [vecSmul, P, algP, bi]; rw [fMul_assoc]
  have heq := congrFun hsq1 (σ j)
  rw [hsqL, hsqR] at heq
  constructor
  · intro hAω hPω
    rw [hPω, fMul_zero] at heq
    cases fMul_eq_zero heq with
    | inl h1 => exact hAω h1
    | inr h2 => exact hlam_nz j h2
  · intro hPω hAω
    rw [hAω, fZero_mul] at heq
    cases fMul_eq_zero heq.symm with
    | inl h1 => exact fMul_ne_zero (hlam_nz i) (hlam_nz i) h1
    | inr h2 => exact hPω h2

/-! ### Four-Case Digraph Obstruction for `tensorProd A B` -/

theorem tensorProd_no_algP (A B : NDEvoAlg K)
    (hA : IsConnected A) (hB : IsConnected B)
    (hAdim : 2 ≤ A.dim) (hBdim : 2 ≤ B.dim)
    (d : Nat) (hd : 3 ≤ d) (r : Fin (tensorProd A B).dim) :
    ¬ Nonempty (AlgIso (compAlg (tensorProd A B) r) (algP K d hd)) := by
  rintro ⟨φ⟩
  let C := compAlg (tensorProd A B) r
  let R := Reach (tensorProd A B) r
  rcases algIso_algP_graph_iso C d hd φ with ⟨σ, τ, hL, hR, hgraph⟩
  -- Vertex `v0` in `C` corresponding to `0` in `algP K d hd`
  let v0 : Fin C.dim := τ ⟨0, by omega⟩
  have hσv0 : σ v0 = ⟨0, by omega⟩ := hR ⟨0, by omega⟩
  let k0 : Fin (tensorProd A B).dim := (filtList R).get v0
  let i0 : Fin A.dim := fstIdx k0
  let j0 : Fin B.dim := sndIdx k0
  have hk0 : k0 = pairIdx i0 j0 := (pairIdx_fst_snd k0).symm
  -- Self-loop at `0` in `algP` gives self-loop at `k0` in `A ⊗ B`, hence at `i0` in `A` and `j0` in `B`
  have hloop0 : C.ω v0 v0 ≠ fZero := by
    rw [hgraph v0 v0, hσv0]
    dsimp [algP_ω]
    exact EvoField.zero_ne_one.symm
  have hloopAB : (tensorProd A B).ω k0 k0 ≠ fZero := hloop0
  dsimp [tensorProd] at hloopAB
  have hloopA : A.ω i0 i0 ≠ fZero := fun h => hloopAB (by rw [h, fZero_mul])
  have hloopB : B.ω j0 j0 ≠ fZero := fun h => hloopAB (by rw [h, fMul_zero])
  -- Since `A` is connected with `A.dim ≥ 2`, `i0` has a neighbor `i1 ≠ i0` in `A`
  have hexA : ∃ i1 : Fin A.dim, i1 ≠ i0 ∧ Adj A i0 i1 := by
    let iOther : Fin A.dim := if i0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : iOther ≠ i0 := by
      intro heq; dsimp [iOther] at heq
      by_cases h0 : i0.val = 0
      · simp [h0] at heq; have := congrArg Fin.val heq; dsimp at this; omega
      · simp [h0] at heq; have := congrArg Fin.val heq; dsimp at this; omega
    -- Walk from `i0` to `iOther`; first step away from `i0` gives `i1 ≠ i0` with `Adj A i0 i1`
    have hfirst : ∀ (x : Fin A.dim), Reach A i0 x → x ≠ i0 → ∃ i1 : Fin A.dim, i1 ≠ i0 ∧ Adj A i0 i1 := by
      intro x hr
      induction hr with
      | refl => intro h; exact absurd rfl h
      | @step u v hru hadj ih =>
        intro hv
        by_cases hu : u = i0
        · subst hu; exact ⟨v, hv, hadj⟩
        · exact ih hu
    exact hfirst iOther (hA.2 i0 iOther) hne
  have hexB : ∃ j1 : Fin B.dim, j1 ≠ j0 ∧ Adj B j0 j1 := by
    let jOther : Fin B.dim := if j0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : jOther ≠ j0 := by
      intro heq; dsimp [jOther] at heq
      by_cases h0 : j0.val = 0
      · simp [h0] at heq; have := congrArg Fin.val heq; dsimp at this; omega
      · simp [h0] at heq; have := congrArg Fin.val heq; dsimp at this; omega
    have hfirst : ∀ (y : Fin B.dim), Reach B j0 y → y ≠ j0 → ∃ j1 : Fin B.dim, j1 ≠ j0 ∧ Adj B j0 j1 := by
      intro y hr
      induction hr with
      | refl => intro h; exact absurd rfl h
      | @step u v hru hadj ih =>
        intro hv
        by_cases hu : u = j0
        · subst hu; exact ⟨v, hv, hadj⟩
        · exact ih hu
    exact hfirst jOther (hB.2 j0 jOther) hne
  rcases hexA with ⟨i1, hi1_ne, hi1_adj⟩
  rcases hexB with ⟨j1, hj1_ne, hj1_adj⟩
  -- Helper: any vertex adjacent to `k0` in `A ⊗ B` lies in the same component `R`
  have hmem_of_adj : ∀ k' : Fin (tensorProd A B).dim, Adj (tensorProd A B) k0 k' → R k' :=
    fun k' hadj => Reach.step (filtList_get_prop R v0) hadj
  have hgetC : ∀ k' : Fin (tensorProd A B).dim, R k' → ∃ v : Fin C.dim, (filtList R).get v = k' :=
    fun k' hk' => exists_filtList_get R hk'
  have hσ_inj : ∀ a b : Fin C.dim, σ a = σ b → a = b := by
    intro a b hab
    have h1 := congrArg τ hab
    rw [hL a, hL b] at h1; exact h1
  -- Helper: in `algP K d hd`, out-neighbors of `0` are ONLY `0` and `1`
  have hout0 : ∀ u : Fin d, algP_ω K d ⟨0, by omega⟩ u ≠ fZero → u.val = 0 ∨ u.val = 1 := by
    intro u hu
    dsimp [algP_ω] at hu
    split at hu
    · rename_i h; omega
    · exact absurd rfl hu
  -- Helper: in `algP K d hd`, in-neighbors of `0` are ONLY `0` and `d - 1`
  have hin0 : ∀ u : Fin d, algP_ω K d u ⟨0, by omega⟩ ≠ fZero → u.val = 0 ∨ u.val + 1 = d := by
    intro u hu
    dsimp [algP_ω] at hu
    split at hu
    · rename_i h; omega
    · exact absurd rfl hu
  -- Helper: in `algP K d hd` (`d ≥ 3`), there is NO edge from `d - 1` to `1`!
  have hno_edge : algP_ω K d ⟨d - 1, by omega⟩ ⟨1, by omega⟩ = fZero := by
    dsimp [algP_ω]
    split
    · rename_i h; omega
    · rfl
  have hCω : ∀ a b : Fin C.dim, C.ω a b = (tensorProd A B).ω ((filtList R).get a) ((filtList R).get b) :=
    fun _ _ => rfl
  -- Four-case analysis on the directions of `hi1_adj` and `hj1_adj`!
  cases hi1_adj with
  | inl hi_out =>
    cases hj1_adj with
    | inl hj_out =>
      -- Case 1: `i0 → i1` and `j0 → j1`: `v0` has 2 distinct non-self out-neighbors `(i1,j0), (i0,j1)`!
      have he1 : (tensorProd A B).ω k0 (pairIdx i1 j0) ≠ fZero := by
        dsimp [tensorProd]; rw [fst_pairIdx, snd_pairIdx]; exact fMul_ne_zero hi_out hloopB
      have he2 : (tensorProd A B).ω k0 (pairIdx i0 j1) ≠ fZero := by
        dsimp [tensorProd]; rw [fst_pairIdx, snd_pairIdx]; exact fMul_ne_zero hloopA hj_out
      rcases hgetC (pairIdx i1 j0) (hmem_of_adj (pairIdx i1 j0) (Or.inl he1)) with ⟨v1, hv1⟩
      rcases hgetC (pairIdx i0 j1) (hmem_of_adj (pairIdx i0 j1) (Or.inl he2)) with ⟨v2, hv2⟩
      have hv1_ne0 : v1 ≠ v0 := fun heq => hi1_ne (by
        have := congrArg (fun x => fstIdx ((filtList R).get x)) heq
        rw [hv1, fst_pairIdx] at this; exact this)
      have hv2_ne0 : v2 ≠ v0 := fun heq => hj1_ne (by
        have := congrArg (fun x => sndIdx ((filtList R).get x)) heq
        rw [hv2, snd_pairIdx] at this; exact this)
      have hv1_ne2 : v1 ≠ v2 := fun heq => hi1_ne (by
        have := congrArg (fun x => fstIdx ((filtList R).get x)) heq
        rw [hv1, hv2, fst_pairIdx, fst_pairIdx] at this; exact this)
      have h1_out : algP_ω K d ⟨0, by omega⟩ (σ v1) ≠ fZero := by
        rw [← hσv0, ← hgraph v0 v1, hCω, hv1]; exact he1
      have h2_out : algP_ω K d ⟨0, by omega⟩ (σ v2) ≠ fZero := by
        rw [← hσv0, ← hgraph v0 v2, hCω, hv2]; exact he2
      have hσ1_ne0 : (σ v1).val ≠ 0 := fun hz => hv1_ne0 (hσ_inj v1 v0 (Fin.ext (by rw [hσv0]; exact hz)))
      have hσ2_ne0 : (σ v2).val ≠ 0 := fun hz => hv2_ne0 (hσ_inj v2 v0 (Fin.ext (by rw [hσv0]; exact hz)))
      have hσ1_1 : (σ v1).val = 1 := (hout0 (σ v1) h1_out).resolve_left hσ1_ne0
      have hσ2_1 : (σ v2).val = 1 := (hout0 (σ v2) h2_out).resolve_left hσ2_ne0
      exact hv1_ne2 (hσ_inj v1 v2 (Fin.ext (hσ1_1.trans hσ2_1.symm)))
    | inr hj_in =>
      -- Case 3: `i0 → i1` and `j1 → j0`: gives edge `d-1 → 1`!
      have he_out : (tensorProd A B).ω k0 (pairIdx i1 j0) ≠ fZero := by
        dsimp [tensorProd]; rw [fst_pairIdx, snd_pairIdx]; exact fMul_ne_zero hi_out hloopB
      have he_in : (tensorProd A B).ω (pairIdx i0 j1) k0 ≠ fZero := by
        dsimp [tensorProd]; rw [fst_pairIdx, snd_pairIdx]; exact fMul_ne_zero hloopA hj_in
      have he_tri : (tensorProd A B).ω (pairIdx i0 j1) (pairIdx i1 j0) ≠ fZero := by
        dsimp [tensorProd]; rw [fst_pairIdx, fst_pairIdx, snd_pairIdx, snd_pairIdx]
        exact fMul_ne_zero hi_out hj_in
      rcases hgetC (pairIdx i1 j0) (hmem_of_adj (pairIdx i1 j0) (Or.inl he_out)) with ⟨v_out, hv_out⟩
      rcases hgetC (pairIdx i0 j1) (hmem_of_adj (pairIdx i0 j1) (Or.inr he_in)) with ⟨v_in, hv_in⟩
      have hv_out_ne0 : v_out ≠ v0 := fun heq => hi1_ne (by
        have := congrArg (fun x => fstIdx ((filtList R).get x)) heq
        rw [hv_out, fst_pairIdx] at this; exact this)
      have hv_in_ne0 : v_in ≠ v0 := fun heq => hj1_ne (by
        have := congrArg (fun x => sndIdx ((filtList R).get x)) heq
        rw [hv_in, snd_pairIdx] at this; exact this)
      have h1 : algP_ω K d ⟨0, by omega⟩ (σ v_out) ≠ fZero := by
        rw [← hσv0, ← hgraph v0 v_out, hCω, hv_out]; exact he_out
      have h2 : algP_ω K d (σ v_in) ⟨0, by omega⟩ ≠ fZero := by
        rw [← hσv0, ← hgraph v_in v0, hCω, hv_in]; exact he_in
      have hσ_out : σ v_out = ⟨1, by omega⟩ := by
        apply Fin.ext
        have hne0 : (σ v_out).val ≠ 0 := fun hz => hv_out_ne0 (hσ_inj v_out v0 (Fin.ext (by rw [hσv0]; exact hz)))
        exact (hout0 (σ v_out) h1).resolve_left hne0
      have hσ_in : σ v_in = ⟨d - 1, by omega⟩ := by
        apply Fin.ext
        have hne0 : (σ v_in).val ≠ 0 := fun hz => hv_in_ne0 (hσ_inj v_in v0 (Fin.ext (by rw [hσv0]; exact hz)))
        have hlast := (hin0 (σ v_in) h2).resolve_left hne0
        dsimp; omega
      have htri : algP_ω K d (σ v_in) (σ v_out) ≠ fZero := by
        rw [← hgraph v_in v_out, hCω, hv_in, hv_out]; exact he_tri
      rw [hσ_in, hσ_out] at htri
      exact htri hno_edge
  | inr hi_in =>
    cases hj1_adj with
    | inl hj_out =>
      -- Case 4: `i1 → i0` and `j0 → j1`: gives edge `d-1 → 1`!
      have he_out : (tensorProd A B).ω k0 (pairIdx i0 j1) ≠ fZero := by
        dsimp [tensorProd]; rw [fst_pairIdx, snd_pairIdx]; exact fMul_ne_zero hloopA hj_out
      have he_in : (tensorProd A B).ω (pairIdx i1 j0) k0 ≠ fZero := by
        dsimp [tensorProd]; rw [fst_pairIdx, snd_pairIdx]; exact fMul_ne_zero hi_in hloopB
      have he_tri : (tensorProd A B).ω (pairIdx i1 j0) (pairIdx i0 j1) ≠ fZero := by
        dsimp [tensorProd]; rw [fst_pairIdx, fst_pairIdx, snd_pairIdx, snd_pairIdx]
        exact fMul_ne_zero hi_in hj_out
      rcases hgetC (pairIdx i0 j1) (hmem_of_adj (pairIdx i0 j1) (Or.inl he_out)) with ⟨v_out, hv_out⟩
      rcases hgetC (pairIdx i1 j0) (hmem_of_adj (pairIdx i1 j0) (Or.inr he_in)) with ⟨v_in, hv_in⟩
      have hv_out_ne0 : v_out ≠ v0 := fun heq => hj1_ne (by
        have := congrArg (fun x => sndIdx ((filtList R).get x)) heq
        rw [hv_out, snd_pairIdx] at this; exact this)
      have hv_in_ne0 : v_in ≠ v0 := fun heq => hi1_ne (by
        have := congrArg (fun x => fstIdx ((filtList R).get x)) heq
        rw [hv_in, fst_pairIdx] at this; exact this)
      have h1 : algP_ω K d ⟨0, by omega⟩ (σ v_out) ≠ fZero := by
        rw [← hσv0, ← hgraph v0 v_out, hCω, hv_out]; exact he_out
      have h2 : algP_ω K d (σ v_in) ⟨0, by omega⟩ ≠ fZero := by
        rw [← hσv0, ← hgraph v_in v0, hCω, hv_in]; exact he_in
      have hσ_out : σ v_out = ⟨1, by omega⟩ := by
        apply Fin.ext
        have hne0 : (σ v_out).val ≠ 0 := fun hz => hv_out_ne0 (hσ_inj v_out v0 (Fin.ext (by rw [hσv0]; exact hz)))
        exact (hout0 (σ v_out) h1).resolve_left hne0
      have hσ_in : σ v_in = ⟨d - 1, by omega⟩ := by
        apply Fin.ext
        have hne0 : (σ v_in).val ≠ 0 := fun hz => hv_in_ne0 (hσ_inj v_in v0 (Fin.ext (by rw [hσv0]; exact hz)))
        have hlast := (hin0 (σ v_in) h2).resolve_left hne0
        dsimp; omega
      have htri : algP_ω K d (σ v_in) (σ v_out) ≠ fZero := by
        rw [← hgraph v_in v_out, hCω, hv_in, hv_out]; exact he_tri
      rw [hσ_in, hσ_out] at htri
      exact htri hno_edge
    | inr hj_in =>
      -- Case 2: `i1 → i0` and `j1 → j0`: `v0` has 2 distinct non-self in-neighbors `(i1,j0), (i0,j1)`!
      have he1 : (tensorProd A B).ω (pairIdx i1 j0) k0 ≠ fZero := by
        dsimp [tensorProd]; rw [fst_pairIdx, snd_pairIdx]; exact fMul_ne_zero hi_in hloopB
      have he2 : (tensorProd A B).ω (pairIdx i0 j1) k0 ≠ fZero := by
        dsimp [tensorProd]; rw [fst_pairIdx, snd_pairIdx]; exact fMul_ne_zero hloopA hj_in
      rcases hgetC (pairIdx i1 j0) (hmem_of_adj (pairIdx i1 j0) (Or.inr he1)) with ⟨v1, hv1⟩
      rcases hgetC (pairIdx i0 j1) (hmem_of_adj (pairIdx i0 j1) (Or.inr he2)) with ⟨v2, hv2⟩
      have hv1_ne0 : v1 ≠ v0 := fun heq => hi1_ne (by
        have := congrArg (fun x => fstIdx ((filtList R).get x)) heq
        rw [hv1, fst_pairIdx] at this; exact this)
      have hv2_ne0 : v2 ≠ v0 := fun heq => hj1_ne (by
        have := congrArg (fun x => sndIdx ((filtList R).get x)) heq
        rw [hv2, snd_pairIdx] at this; exact this)
      have hv1_ne2 : v1 ≠ v2 := fun heq => hi1_ne (by
        have := congrArg (fun x => fstIdx ((filtList R).get x)) heq
        rw [hv1, hv2, fst_pairIdx, fst_pairIdx] at this; exact this)
      have h1_in : algP_ω K d (σ v1) ⟨0, by omega⟩ ≠ fZero := by
        rw [← hσv0, ← hgraph v1 v0, hCω, hv1]; exact he1
      have h2_in : algP_ω K d (σ v2) ⟨0, by omega⟩ ≠ fZero := by
        rw [← hσv0, ← hgraph v2 v0, hCω, hv2]; exact he2
      have hσ1_ne0 : (σ v1).val ≠ 0 := fun hz => hv1_ne0 (hσ_inj v1 v0 (Fin.ext (by rw [hσv0]; exact hz)))
      have hσ2_ne0 : (σ v2).val ≠ 0 := fun hz => hv2_ne0 (hσ_inj v2 v0 (Fin.ext (by rw [hσv0]; exact hz)))
      have hσ1_last : (σ v1).val + 1 = d := (hin0 (σ v1) h1_in).resolve_left hσ1_ne0
      have hσ2_last : (σ v2).val + 1 = d := (hin0 (σ v2) h2_in).resolve_left hσ2_ne0
      exact hv1_ne2 (hσ_inj v1 v2 (Fin.ext (by omega)))

/-- No connected component of `A ⊗ B` has dimension `1` when `A` is connected with `dim A ≥ 2`. -/
theorem tensorProd_no_dim_one_left (A B : NDEvoAlg K)
    (hA : IsConnected A) (hAdim : 2 ≤ A.dim) (r : Fin (tensorProd A B).dim) :
    (compAlg (tensorProd A B) r).dim ≠ 1 := by
  intro hdim1
  let R := Reach (tensorProd A B) r
  have hlen1 : (filtList R).length = 1 := hdim1
  have huniq : ∀ x : Fin (tensorProd A B).dim, R x → x = r := by
    intro x hx
    rcases exists_filtList_get R hx with ⟨a, ha⟩
    rcases exists_filtList_get R (Reach.refl r) with ⟨b, hb⟩
    have hab : a = b := Fin.ext (by have := a.isLt; have := b.isLt; omega)
    rw [← ha, hab, hb]
  -- `r` must have a self-loop since `tensorProd A B` is non-degenerate
  rcases (tensorProd A B).nondeg r with ⟨r', hr'⟩
  have hr'_eq : r' = r := huniq r' (Reach.step (Reach.refl r) (Or.inl hr'))
  rw [hr'_eq] at hr'
  dsimp [tensorProd] at hr'
  have hloopB : B.ω (sndIdx r) (sndIdx r) ≠ fZero := fun h => hr' (by rw [h, fMul_zero])
  -- Since `A` is connected with `dim ≥ 2`, `fstIdx r` has a neighbor `i1 ≠ fstIdx r`
  let i0 := fstIdx r
  let iOther : Fin A.dim := if i0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : iOther ≠ i0 := by
    intro heq; dsimp [iOther] at heq
    by_cases h0 : i0.val = 0
    · simp [h0] at heq; have := congrArg Fin.val heq; dsimp at this; omega
    · simp [h0] at heq; have := congrArg Fin.val heq; dsimp at this; omega
  have hfirst : ∀ (x : Fin A.dim), Reach A i0 x → x ≠ i0 → ∃ i1 : Fin A.dim, i1 ≠ i0 ∧ Adj A i0 i1 := by
    intro x hr
    induction hr with
    | refl => intro h; exact absurd rfl h
    | @step u v hru hadj ih =>
      intro hv
      by_cases hu : u = i0
      · subst hu; exact ⟨v, hv, hadj⟩
      · exact ih hu
  rcases hfirst iOther (hA.2 i0 iOther) hne with ⟨i1, hi1_ne, hi1_adj⟩
  let r1 : Fin (tensorProd A B).dim := pairIdx i1 (sndIdx r)
  have hadj : Adj (tensorProd A B) r r1 := by
    dsimp [Adj, tensorProd, r1]
    rw [fst_pairIdx, snd_pairIdx]
    cases hi1_adj with
    | inl h1 => left; exact fMul_ne_zero h1 hloopB
    | inr h2 => right; exact fMul_ne_zero h2 hloopB
  have heq : r1 = r := huniq r1 (Reach.step (Reach.refl r) hadj)
  have hfst := congrArg fstIdx heq
  rw [fst_pairIdx] at hfst
  exact hi1_ne hfst

/-! ## Section 6: Component Multiplicities, the Grothendieck Ring $K_0(\mathsf{Evo}^{\mathrm{nd}}_K)$,
    Point Derivations, and Non-Noetherianity -/

/-! ### 6A. Component Multiplicities `mult1` and `multP` -/

noncomputable def mult1 (A : NDEvoAlg K) : Nat :=
  countComp (fun X => X.dim = 1) A

noncomputable def multP (d : Nat) (hd : 3 ≤ d) (A : NDEvoAlg K) : Nat :=
  countComp (fun X => Nonempty (AlgIso X (algP K d hd))) A

theorem hInv_dim1 : ∀ X Y : NDEvoAlg K, Nonempty (AlgIso X Y) → (X.dim = 1 ↔ Y.dim = 1) := by
  intro X Y ⟨φ⟩
  have h := algIso_dim_eq φ
  constructor <;> intro hd <;> omega

theorem hInv_algP (d : Nat) (hd : 3 ≤ d) :
    ∀ X Y : NDEvoAlg K, Nonempty (AlgIso X Y) →
      (Nonempty (AlgIso X (algP K d hd)) ↔ Nonempty (AlgIso Y (algP K d hd))) := by
  intro X Y ⟨φ⟩
  constructor
  · rintro ⟨ψ⟩; exact ⟨φ.symm.trans ψ⟩
  · rintro ⟨ψ⟩; exact ⟨φ.trans ψ⟩

theorem mult1_congr {A B : NDEvoAlg K} (φ : AlgIso A B) : mult1 A = mult1 B :=
  countComp_congr (fun X => X.dim = 1) hInv_dim1 A.dim A B (Nat.le_refl _) φ

theorem mult1_directSum (A B : NDEvoAlg K) : mult1 (directSum A B) = mult1 A + mult1 B :=
  countComp_directSum (fun X => X.dim = 1) hInv_dim1 A B

theorem mult1_zero : mult1 (zeroAlg K) = 0 :=
  countComp_zero (fun X => X.dim = 1)

theorem unitAlg_connected : IsConnected (unitAlg K) := by
  refine ⟨Nat.zero_lt_one, fun i j => ?_⟩
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
  have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
  rw [hi, hj]; exact Reach.refl _

theorem mult1_unit : mult1 (unitAlg K) = 1 := by
  unfold mult1
  rw [countComp_connected (fun X => X.dim = 1) hInv_dim1 (unitAlg K) unitAlg_connected]
  simp [unitAlg]

theorem mult1_algP (d : Nat) (hd : 3 ≤ d) : mult1 (algP K d hd) = 0 := by
  unfold mult1
  rw [countComp_connected (fun X => X.dim = 1) hInv_dim1 (algP K d hd) (algP_connected d hd)]
  have hne : (algP K d hd).dim ≠ 1 := by dsimp [algP]; omega
  simp [hne]

theorem multP_congr (d : Nat) (hd : 3 ≤ d) {A B : NDEvoAlg K} (φ : AlgIso A B) :
    multP d hd A = multP d hd B :=
  countComp_congr (fun X => Nonempty (AlgIso X (algP K d hd))) (hInv_algP d hd) A.dim A B (Nat.le_refl _) φ

theorem multP_directSum (d : Nat) (hd : 3 ≤ d) (A B : NDEvoAlg K) :
    multP d hd (directSum A B) = multP d hd A + multP d hd B :=
  countComp_directSum (fun X => Nonempty (AlgIso X (algP K d hd))) (hInv_algP d hd) A B

theorem multP_zero (d : Nat) (hd : 3 ≤ d) : multP d hd (zeroAlg K) = 0 :=
  countComp_zero (fun X => Nonempty (AlgIso X (algP K d hd)))

theorem multP_unit (d : Nat) (hd : 3 ≤ d) : multP d hd (unitAlg K) = 0 := by
  unfold multP
  rw [countComp_connected _ (hInv_algP d hd) (unitAlg K) unitAlg_connected]
  have hno : ¬ Nonempty (AlgIso (unitAlg K) (algP K d hd)) := by
    rintro ⟨φ⟩
    have hdim := algIso_dim_eq φ
    dsimp [unitAlg, algP] at hdim; omega
  simp [hno]

theorem multP_algP (d : Nat) (hd : 3 ≤ d) (m : Nat) (hm : 3 ≤ m) :
    multP d hd (algP K m hm) = if m = d then 1 else 0 := by
  unfold multP
  rw [countComp_connected _ (hInv_algP d hd) (algP K m hm) (algP_connected m hm)]
  by_cases hmd : m = d
  · subst hmd
    have hex : Nonempty (AlgIso (algP K m hm) (algP K m hd)) := ⟨AlgIso.refl _⟩
    simp [hex]
  · have hno : ¬ Nonempty (AlgIso (algP K m hm) (algP K d hd)) := by
      rintro ⟨φ⟩
      have hdim := algIso_dim_eq φ
      dsimp [algP] at hdim; exact hmd hdim
    simp [hmd, hno]

theorem multP_eq_zero_of_dim_lt (d : Nat) (hd : 3 ≤ d) (A : NDEvoAlg K) (hlt : A.dim < d) :
    multP d hd A = 0 := by
  unfold multP countComp
  cases h : filtList (fun r : Fin A.dim => isRep A r ∧ Nonempty (AlgIso (compAlg A r) (algP K d hd))) with
  | nil => rfl
  | cons r rs =>
    exfalso
    have hmem : r ∈ filtList (fun r : Fin A.dim => isRep A r ∧ Nonempty (AlgIso (compAlg A r) (algP K d hd))) := by
      rw [h]; exact List.mem_cons_self ..
    rcases (mem_filtList _ r).mp hmem with ⟨_, ⟨φ⟩⟩
    have hdim : (compAlg A r).dim = d := algIso_dim_eq φ
    have hle : (compAlg A r).dim ≤ A.dim := by
      have hsum := filtList_length_add_not (Reach A r)
      dsimp [compAlg, subAlg]; omega
    omega

def iso_zero_of_dim_zero (A : NDEvoAlg K) (h0 : A.dim = 0) :
    AlgIso A (zeroAlg K) :=
  algIsoOfIndexBij
    (fun i => Fin.elim0 (h0 ▸ i))
    (fun j => Fin.elim0 j)
    (fun i => Fin.elim0 (h0 ▸ i))
    (fun j => Fin.elim0 j)
    (fun i _ => Fin.elim0 (h0 ▸ i))

/-- Multiplicativity of `mult1` under tensor product: `mult1 (A ⊗ B) = mult1 A * mult1 B`. -/
theorem mult1_tensorProd_conn (A B : NDEvoAlg K) (hA : IsConnected A) :
    mult1 (tensorProd A B) = mult1 A * mult1 B := by
  by_cases h1 : A.dim = 1
  · have hA1 : mult1 A = 1 := by
      unfold mult1
      rw [countComp_connected (fun X => X.dim = 1) hInv_dim1 A hA]
      simp [h1]
    rw [hA1, Nat.one_mul]
    rcases dim_one_iso_unit A h1 with ⟨φ⟩
    exact mult1_congr ((tensorProd_congr_left (B := B) φ).trans (tensorProd_unit_left B))
  · have hge2 : 2 ≤ A.dim := by have := hA.1; omega
    have hA0 : mult1 A = 0 := by
      unfold mult1
      rw [countComp_connected (fun X => X.dim = 1) hInv_dim1 A hA]
      simp [h1]
    rw [hA0, Nat.zero_mul]
    unfold mult1 countComp
    cases h : filtList (fun r : Fin (tensorProd A B).dim => isRep (tensorProd A B) r ∧ (compAlg (tensorProd A B) r).dim = 1) with
    | nil => rfl
    | cons r rs =>
      exfalso
      have hmem : r ∈ filtList (fun r : Fin (tensorProd A B).dim => isRep (tensorProd A B) r ∧ (compAlg (tensorProd A B) r).dim = 1) := by
        rw [h]; exact List.mem_cons_self ..
      rcases (mem_filtList _ r).mp hmem with ⟨_, hdim1⟩
      exact tensorProd_no_dim_one_left A B hA hge2 r hdim1

theorem mult1_tensorProd : ∀ (n : Nat) (A B : NDEvoAlg K), A.dim ≤ n →
    mult1 (tensorProd A B) = mult1 A * mult1 B := by
  intro n
  induction n with
  | zero =>
    intro A B hle
    have h0 : A.dim = 0 := Nat.eq_zero_of_le_zero hle
    have hA0 : AlgIso A (zeroAlg K) := iso_zero_of_dim_zero A h0
    have hL : mult1 (tensorProd A B) = 0 :=
      (mult1_congr ((tensorProd_congr_left (B := B) hA0).trans (tensorProd_zero_left B))).trans mult1_zero
    have hR : mult1 A = 0 := (mult1_congr hA0).trans mult1_zero
    rw [hL, hR, Nat.zero_mul]
  | succ n ih =>
    intro A B hle
    by_cases h0 : A.dim = 0
    · exact ih A B (by omega)
    · have hpos : 0 < A.dim := Nat.pos_of_ne_zero h0
      let r0 : Fin A.dim := ⟨0, hpos⟩
      let A1 := compAlg A r0
      let A2 := subAlg A (fun i => ¬ Reach A r0 i) (adjClosed_not (reach_adjClosed A r0))
      have hsplitA := algIso_directSum_subAlg A (Reach A r0) (reach_adjClosed A r0)
      have hdimA : A1.dim + A2.dim = A.dim := algIso_dim_eq hsplitA
      have hpos1 : 0 < A1.dim := (compAlg_connected A r0).1
      have hle2 : A2.dim ≤ n := by omega
      have hten : AlgIso (tensorProd A B) (directSum (tensorProd A1 B) (tensorProd A2 B)) :=
        (((tensorProd_congr_left (B := B) hsplitA.symm).trans (tensorProd_comm (directSum A1 A2) B)).trans
          (tensorProd_distrib_left B A1 A2)).trans
          (directSum_congr (tensorProd_comm B A1) (tensorProd_comm B A2))
      rw [mult1_congr hten, mult1_directSum, mult1_congr hsplitA.symm, mult1_directSum]
      change mult1 (tensorProd A1 B) + mult1 (tensorProd A2 B) = (mult1 A1 + mult1 A2) * mult1 B
      rw [mult1_tensorProd_conn A1 B (compAlg_connected A r0), ih A2 B hle2, Nat.add_mul]

/-- Point-derivation law for `multP` under tensor product:
    `multP d (A ⊗ B) = mult1 A * multP d B + multP d A * mult1 B`. -/
theorem multP_tensorProd_conn_conn (d : Nat) (hd : 3 ≤ d) (A B : NDEvoAlg K)
    (hA : IsConnected A) (hB : IsConnected B) :
    multP d hd (tensorProd A B) = mult1 A * multP d hd B + multP d hd A * mult1 B := by
  by_cases hA1 : A.dim = 1
  · rcases dim_one_iso_unit A hA1 with ⟨φA⟩
    have hm1A : mult1 A = 1 := (mult1_congr φA).trans mult1_unit
    have hmPA : multP d hd A = 0 := (multP_congr d hd φA).trans (multP_unit d hd)
    rw [hm1A, hmPA, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    exact multP_congr d hd ((tensorProd_congr_left (B := B) φA).trans (tensorProd_unit_left B))
  · by_cases hB1 : B.dim = 1
    · rcases dim_one_iso_unit B hB1 with ⟨φB⟩
      have hm1B : mult1 B = 1 := (mult1_congr φB).trans mult1_unit
      have hmPB : multP d hd B = 0 := (multP_congr d hd φB).trans (multP_unit d hd)
      rw [hm1B, hmPB, Nat.mul_zero, Nat.mul_one, Nat.zero_add]
      exact multP_congr d hd ((tensorProd_congr (AlgIso.refl A) φB).trans (tensorProd_unit_right A))
    · have hA2 : 2 ≤ A.dim := by have := hA.1; omega
      have hB2 : 2 ≤ B.dim := by have := hB.1; omega
      have hm1A : mult1 A = 0 := by
        unfold mult1; rw [countComp_connected _ hInv_dim1 A hA]; simp [hA1]
      have hm1B : mult1 B = 0 := by
        unfold mult1; rw [countComp_connected _ hInv_dim1 B hB]; simp [hB1]
      rw [hm1A, hm1B, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
      unfold multP countComp
      cases h : filtList (fun r : Fin (tensorProd A B).dim => isRep (tensorProd A B) r ∧ Nonempty (AlgIso (compAlg (tensorProd A B) r) (algP K d hd))) with
      | nil => rfl
      | cons r rs =>
        exfalso
        have hmem : r ∈ filtList (fun r : Fin (tensorProd A B).dim => isRep (tensorProd A B) r ∧ Nonempty (AlgIso (compAlg (tensorProd A B) r) (algP K d hd))) := by
          rw [h]; exact List.mem_cons_self ..
        rcases (mem_filtList _ r).mp hmem with ⟨_, hiso⟩
        exact tensorProd_no_algP A B hA hB hA2 hB2 d hd r hiso

theorem multP_tensorProd_conn_left (d : Nat) (hd : 3 ≤ d) :
    ∀ (n : Nat) (A B : NDEvoAlg K), IsConnected A → B.dim ≤ n →
      multP d hd (tensorProd A B) = mult1 A * multP d hd B + multP d hd A * mult1 B := by
  intro n
  induction n with
  | zero =>
    intro A B _ hle
    have h0 : B.dim = 0 := Nat.eq_zero_of_le_zero hle
    have hB0 : AlgIso B (zeroAlg K) := iso_zero_of_dim_zero B h0
    have hL : multP d hd (tensorProd A B) = 0 :=
      (multP_congr d hd ((tensorProd_congr (AlgIso.refl A) hB0).trans ((tensorProd_comm A (zeroAlg K)).trans (tensorProd_zero_left A)))).trans (multP_zero d hd)
    have h1B : mult1 B = 0 := (mult1_congr hB0).trans mult1_zero
    have hPB : multP d hd B = 0 := (multP_congr d hd hB0).trans (multP_zero d hd)
    rw [hL, h1B, hPB, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
  | succ n ih =>
    intro A B hA hle
    by_cases h0 : B.dim = 0
    · exact ih A B hA (by omega)
    · have hpos : 0 < B.dim := Nat.pos_of_ne_zero h0
      let r0 : Fin B.dim := ⟨0, hpos⟩
      let B1 := compAlg B r0
      let B2 := subAlg B (fun i => ¬ Reach B r0 i) (adjClosed_not (reach_adjClosed B r0))
      have hsplitB := algIso_directSum_subAlg B (Reach B r0) (reach_adjClosed B r0)
      have hdimB : B1.dim + B2.dim = B.dim := algIso_dim_eq hsplitB
      have hpos1 : 0 < B1.dim := (compAlg_connected B r0).1
      have hle2 : B2.dim ≤ n := by omega
      have hten : AlgIso (tensorProd A B) (directSum (tensorProd A B1) (tensorProd A B2)) :=
        (tensorProd_congr (AlgIso.refl A) hsplitB.symm).trans (tensorProd_distrib_left A B1 B2)
      rw [multP_congr d hd hten, multP_directSum,
          multP_congr d hd hsplitB.symm, multP_directSum,
          mult1_congr hsplitB.symm, mult1_directSum]
      change multP d hd (tensorProd A B1) + multP d hd (tensorProd A B2) =
             mult1 A * (multP d hd B1 + multP d hd B2) + multP d hd A * (mult1 B1 + mult1 B2)
      rw [multP_tensorProd_conn_conn d hd A B1 hA (compAlg_connected B r0),
          ih A B2 hA hle2]
      rw [Nat.mul_add, Nat.mul_add]
      omega

theorem multP_tensorProd_aux (d : Nat) (hd : 3 ≤ d) :
    ∀ (n : Nat) (A B : NDEvoAlg K), A.dim ≤ n →
      multP d hd (tensorProd A B) = mult1 A * multP d hd B + multP d hd A * mult1 B := by
  intro n
  induction n with
  | zero =>
    intro A B hle
    have h0 : A.dim = 0 := Nat.eq_zero_of_le_zero hle
    have hA0 : AlgIso A (zeroAlg K) := iso_zero_of_dim_zero A h0
    have hL : multP d hd (tensorProd A B) = 0 :=
      (multP_congr d hd ((tensorProd_congr_left (B := B) hA0).trans (tensorProd_zero_left B))).trans (multP_zero d hd)
    have h1A : mult1 A = 0 := (mult1_congr hA0).trans mult1_zero
    have hPA : multP d hd A = 0 := (multP_congr d hd hA0).trans (multP_zero d hd)
    rw [hL, h1A, hPA, Nat.zero_mul, Nat.zero_mul, Nat.add_zero]
  | succ n ih =>
    intro A B hle
    by_cases h0 : A.dim = 0
    · exact ih A B (by omega)
    · have hpos : 0 < A.dim := Nat.pos_of_ne_zero h0
      let r0 : Fin A.dim := ⟨0, hpos⟩
      let A1 := compAlg A r0
      let A2 := subAlg A (fun i => ¬ Reach A r0 i) (adjClosed_not (reach_adjClosed A r0))
      have hsplitA := algIso_directSum_subAlg A (Reach A r0) (reach_adjClosed A r0)
      have hdimA : A1.dim + A2.dim = A.dim := algIso_dim_eq hsplitA
      have hpos1 : 0 < A1.dim := (compAlg_connected A r0).1
      have hle2 : A2.dim ≤ n := by omega
      have hten : AlgIso (tensorProd A B) (directSum (tensorProd A1 B) (tensorProd A2 B)) :=
        (((tensorProd_congr_left (B := B) hsplitA.symm).trans (tensorProd_comm (directSum A1 A2) B)).trans
          (tensorProd_distrib_left B A1 A2)).trans
          (directSum_congr (tensorProd_comm B A1) (tensorProd_comm B A2))
      rw [multP_congr d hd hten, multP_directSum,
          multP_congr d hd hsplitA.symm, multP_directSum,
          mult1_congr hsplitA.symm, mult1_directSum]
      change multP d hd (tensorProd A1 B) + multP d hd (tensorProd A2 B) =
             (mult1 A1 + mult1 A2) * multP d hd B + (multP d hd A1 + multP d hd A2) * mult1 B
      rw [multP_tensorProd_conn_left d hd B.dim A1 B (compAlg_connected A r0) (Nat.le_refl _),
          ih A2 B hle2]
      rw [Nat.add_mul, Nat.add_mul]
      omega

theorem multP_tensorProd (d : Nat) (hd : 3 ≤ d) (A B : NDEvoAlg K) :
    multP d hd (tensorProd A B) = mult1 A * multP d hd B + multP d hd A * mult1 B :=
  multP_tensorProd_aux d hd A.dim A B (Nat.le_refl _)

/-! ### 6B. Isomorphism-Class Semiring `IsoClass K` and Grothendieck Ring `K0 K` -/

def IsoRel (K : Type u) [EvoField K] (A B : NDEvoAlg K) : Prop :=
  Nonempty (AlgIso A B)

def IsoClass (K : Type u) [EvoField K] : Type u :=
  Quot (IsoRel K)

def icMk (A : NDEvoAlg K) : IsoClass K := Quot.mk (IsoRel K) A

def icZero (K : Type u) [EvoField K] : IsoClass K := icMk (zeroAlg K)

def icOne (K : Type u) [EvoField K] : IsoClass K := icMk (unitAlg K)

def icAdd : IsoClass K → IsoClass K → IsoClass K :=
  Quot.lift
    (fun A => Quot.lift (fun B => icMk (directSum A B))
      (fun _ _ ⟨φ⟩ => Quot.sound ⟨directSum_congr (AlgIso.refl A) φ⟩))
    (fun A1 A2 ⟨φ⟩ => by
      funext y
      induction y using Quot.ind with
      | _ B => exact Quot.sound ⟨directSum_congr φ (AlgIso.refl B)⟩)

def icMul : IsoClass K → IsoClass K → IsoClass K :=
  Quot.lift
    (fun A => Quot.lift (fun B => icMk (tensorProd A B))
      (fun _ _ ⟨φ⟩ => Quot.sound ⟨tensorProd_congr (AlgIso.refl A) φ⟩))
    (fun A1 A2 ⟨φ⟩ => by
      funext y
      induction y using Quot.ind with
      | _ B => exact Quot.sound ⟨tensorProd_congr φ (AlgIso.refl B)⟩)

theorem icAdd_comm (a b : IsoClass K) : icAdd a b = icAdd b a := by
  induction a using Quot.ind with
  | _ A =>
    induction b using Quot.ind with
    | _ B => exact Quot.sound ⟨directSum_comm A B⟩

theorem icAdd_assoc (a b c : IsoClass K) : icAdd (icAdd a b) c = icAdd a (icAdd b c) := by
  induction a using Quot.ind with
  | _ A =>
    induction b using Quot.ind with
    | _ B =>
      induction c using Quot.ind with
      | _ C => exact Quot.sound ⟨directSum_assoc A B C⟩

theorem icZero_add (a : IsoClass K) : icAdd (icZero K) a = a := by
  induction a using Quot.ind with
  | _ A => exact Quot.sound ⟨directSum_zero_left A⟩

theorem icAdd_zero (a : IsoClass K) : icAdd a (icZero K) = a := by
  induction a using Quot.ind with
  | _ A => exact Quot.sound ⟨directSum_zero_right A⟩

theorem icMul_comm (a b : IsoClass K) : icMul a b = icMul b a := by
  induction a using Quot.ind with
  | _ A =>
    induction b using Quot.ind with
    | _ B => exact Quot.sound ⟨tensorProd_comm A B⟩

theorem icMul_assoc (a b c : IsoClass K) : icMul (icMul a b) c = icMul a (icMul b c) := by
  induction a using Quot.ind with
  | _ A =>
    induction b using Quot.ind with
    | _ B =>
      induction c using Quot.ind with
      | _ C => exact Quot.sound ⟨tensorProd_assoc A B C⟩

theorem icOne_mul (a : IsoClass K) : icMul (icOne K) a = a := by
  induction a using Quot.ind with
  | _ A => exact Quot.sound ⟨tensorProd_unit_left A⟩

theorem icMul_one (a : IsoClass K) : icMul a (icOne K) = a := by
  induction a using Quot.ind with
  | _ A => exact Quot.sound ⟨tensorProd_unit_right A⟩

theorem icZero_mul (a : IsoClass K) : icMul (icZero K) a = icZero K := by
  induction a using Quot.ind with
  | _ A => exact Quot.sound ⟨tensorProd_zero_left A⟩

theorem icMul_zero (a : IsoClass K) : icMul a (icZero K) = icZero K := by
  rw [icMul_comm, icZero_mul]

theorem icLeft_distrib (a b c : IsoClass K) :
    icMul a (icAdd b c) = icAdd (icMul a b) (icMul a c) := by
  induction a using Quot.ind with
  | _ A =>
    induction b using Quot.ind with
    | _ B =>
      induction c using Quot.ind with
      | _ C => exact Quot.sound ⟨tensorProd_distrib_left A B C⟩

theorem icRight_distrib (a b c : IsoClass K) :
    icMul (icAdd a b) c = icAdd (icMul a c) (icMul b c) := by
  rw [icMul_comm, icLeft_distrib, icMul_comm c a, icMul_comm c b]

/-- Grothendieck equivalence relation on `IsoClass K × IsoClass K`:
    `(a, b) ~ (a', b')` iff `∃ c, a + b' + c = a' + b + c`. -/
def K0Rel (K : Type u) [EvoField K] (p q : IsoClass K × IsoClass K) : Prop :=
  ∃ c : IsoClass K, icAdd (icAdd p.1 q.2) c = icAdd (icAdd q.1 p.2) c

/-- The Grothendieck ring $K_0(\mathsf{Evo}^{\mathrm{nd}}_K)$ of finite-dimensional
    non-degenerate evolution $K$-algebras. -/
def K0 (K : Type u) [EvoField K] : Type u :=
  Quot (K0Rel K)

def k0Mk (a b : IsoClass K) : K0 K := Quot.mk (K0Rel K) (a, b)

def k0Class (A : NDEvoAlg K) : K0 K := k0Mk (icMk A) (icZero K)

def k0Zero (K : Type u) [EvoField K] : K0 K := k0Mk (icZero K) (icZero K)

def k0One (K : Type u) [EvoField K] : K0 K := k0Mk (icOne K) (icZero K)

private theorem icAdd_four (a b c d : IsoClass K) :
    icAdd (icAdd a b) (icAdd c d) = icAdd (icAdd a c) (icAdd b d) := by
  rw [icAdd_assoc, ← icAdd_assoc b c d, icAdd_comm b c, icAdd_assoc c b d, ← icAdd_assoc]

def k0Add : K0 K → K0 K → K0 K :=
  Quot.lift
    (fun p => Quot.lift
      (fun q => k0Mk (icAdd p.1 q.1) (icAdd p.2 q.2))
      (fun q1 q2 ⟨c, hc⟩ => Quot.sound ⟨c, by
        show icAdd (icAdd (icAdd p.1 q1.1) (icAdd p.2 q2.2)) c =
             icAdd (icAdd (icAdd p.1 q2.1) (icAdd p.2 q1.2)) c
        rw [icAdd_four p.1 q1.1 p.2 q2.2, icAdd_four p.1 q2.1 p.2 q1.2,
            icAdd_assoc (icAdd p.1 p.2), icAdd_assoc (icAdd p.1 p.2), hc]⟩))
    (fun p1 p2 ⟨c, hc⟩ => by
      funext y
      induction y using Quot.ind with
      | _ q =>
        exact Quot.sound ⟨c, by
          show icAdd (icAdd (icAdd p1.1 q.1) (icAdd p2.2 q.2)) c =
               icAdd (icAdd (icAdd p2.1 q.1) (icAdd p1.2 q.2)) c
          rw [icAdd_four p1.1 q.1 p2.2 q.2, icAdd_four p2.1 q.1 p1.2 q.2,
              icAdd_comm (icAdd p1.1 p2.2), icAdd_comm (icAdd p2.1 p1.2),
              icAdd_assoc (icAdd q.1 q.2), icAdd_assoc (icAdd q.1 q.2), hc]⟩)

def k0Neg : K0 K → K0 K :=
  Quot.lift
    (fun p => k0Mk p.2 p.1)
    (fun p1 p2 ⟨c, hc⟩ => Quot.sound ⟨c, by
      show icAdd (icAdd p1.2 p2.1) c = icAdd (icAdd p2.2 p1.1) c
      rw [icAdd_comm p1.2 p2.1, icAdd_comm p2.2 p1.1]; exact hc.symm⟩)

private theorem k0Mul_well_defined_right (p q1 q2 : IsoClass K × IsoClass K)
    (h : K0Rel K q1 q2) :
    K0Rel K
      (icAdd (icMul p.1 q1.1) (icMul p.2 q1.2), icAdd (icMul p.1 q1.2) (icMul p.2 q1.1))
      (icAdd (icMul p.1 q2.1) (icMul p.2 q2.2), icAdd (icMul p.1 q2.2) (icMul p.2 q2.1)) := by
  rcases h with ⟨c, hc⟩
  refine ⟨icAdd (icMul p.1 c) (icMul p.2 c), ?_⟩
  have h1 : icAdd (icAdd (icMul p.1 q1.1) (icMul p.1 q2.2)) (icMul p.1 c) =
            icAdd (icAdd (icMul p.1 q2.1) (icMul p.1 q1.2)) (icMul p.1 c) := by
    rw [← icLeft_distrib, ← icLeft_distrib, ← icLeft_distrib, ← icLeft_distrib, hc]
  have h2 : icAdd (icAdd (icMul p.2 q1.2) (icMul p.2 q2.1)) (icMul p.2 c) =
            icAdd (icAdd (icMul p.2 q2.2) (icMul p.2 q1.1)) (icMul p.2 c) := by
    rw [icAdd_comm (icMul p.2 q1.2), icAdd_comm (icMul p.2 q2.2),
        ← icLeft_distrib, ← icLeft_distrib, ← icLeft_distrib, ← icLeft_distrib, hc.symm]
  dsimp only
  calc
    icAdd (icAdd (icAdd (icMul p.1 q1.1) (icMul p.2 q1.2)) (icAdd (icMul p.1 q2.2) (icMul p.2 q2.1)))
          (icAdd (icMul p.1 c) (icMul p.2 c))
        = icAdd (icAdd (icAdd (icMul p.1 q1.1) (icMul p.1 q2.2)) (icAdd (icMul p.2 q1.2) (icMul p.2 q2.1)))
                (icAdd (icMul p.1 c) (icMul p.2 c)) := by
          rw [icAdd_four (icMul p.1 q1.1) (icMul p.2 q1.2) (icMul p.1 q2.2) (icMul p.2 q2.1)]
    _ = icAdd (icAdd (icAdd (icMul p.1 q1.1) (icMul p.1 q2.2)) (icMul p.1 c))
              (icAdd (icAdd (icMul p.2 q1.2) (icMul p.2 q2.1)) (icMul p.2 c)) := by
          rw [icAdd_four (icAdd (icMul p.1 q1.1) (icMul p.1 q2.2)) (icAdd (icMul p.2 q1.2) (icMul p.2 q2.1))
                         (icMul p.1 c) (icMul p.2 c)]
    _ = icAdd (icAdd (icAdd (icMul p.1 q2.1) (icMul p.1 q1.2)) (icMul p.1 c))
              (icAdd (icAdd (icMul p.2 q2.2) (icMul p.2 q1.1)) (icMul p.2 c)) := by rw [h1, h2]
    _ = icAdd (icAdd (icAdd (icMul p.1 q2.1) (icMul p.1 q1.2)) (icAdd (icMul p.2 q2.2) (icMul p.2 q1.1)))
              (icAdd (icMul p.1 c) (icMul p.2 c)) := by
          rw [← icAdd_four (icAdd (icMul p.1 q2.1) (icMul p.1 q1.2)) (icAdd (icMul p.2 q2.2) (icMul p.2 q1.1))
                           (icMul p.1 c) (icMul p.2 c)]
    _ = icAdd (icAdd (icAdd (icMul p.1 q2.1) (icMul p.2 q2.2)) (icAdd (icMul p.1 q1.2) (icMul p.2 q1.1)))
              (icAdd (icMul p.1 c) (icMul p.2 c)) := by
          rw [icAdd_four (icMul p.1 q2.1) (icMul p.1 q1.2) (icMul p.2 q2.2) (icMul p.2 q1.1)]

private theorem k0Mul_well_defined_left (p1 p2 q : IsoClass K × IsoClass K)
    (h : K0Rel K p1 p2) :
    K0Rel K
      (icAdd (icMul p1.1 q.1) (icMul p1.2 q.2), icAdd (icMul p1.1 q.2) (icMul p1.2 q.1))
      (icAdd (icMul p2.1 q.1) (icMul p2.2 q.2), icAdd (icMul p2.1 q.2) (icMul p2.2 q.1)) := by
  have hcomm := k0Mul_well_defined_right q p1 p2 h
  rcases hcomm with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  dsimp only at hc ⊢
  rw [icMul_comm p1.1 q.1, icMul_comm p1.2 q.2, icMul_comm p2.1 q.2, icMul_comm p2.2 q.1,
      icMul_comm p2.1 q.1, icMul_comm p2.2 q.2, icMul_comm p1.1 q.2, icMul_comm p1.2 q.1]
  rw [icAdd_comm (icMul q.2 p2.1) (icMul q.1 p2.2), icAdd_comm (icMul q.2 p1.1) (icMul q.1 p1.2)]
  exact hc

def k0Mul : K0 K → K0 K → K0 K :=
  Quot.lift
    (fun p => Quot.lift
      (fun q => k0Mk (icAdd (icMul p.1 q.1) (icMul p.2 q.2)) (icAdd (icMul p.1 q.2) (icMul p.2 q.1)))
      (fun q1 q2 hq => Quot.sound (k0Mul_well_defined_right p q1 q2 hq)))
    (fun p1 p2 hp => by
      funext y
      induction y using Quot.ind with
      | _ q => exact Quot.sound (k0Mul_well_defined_left p1 p2 q hp))

theorem k0Add_comm (x y : K0 K) : k0Add x y = k0Add y x := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      exact Quot.sound ⟨icZero K, by
        show icAdd (icAdd (icAdd p.1 q.1) (icAdd q.2 p.2)) (icZero K) =
             icAdd (icAdd (icAdd q.1 p.1) (icAdd p.2 q.2)) (icZero K)
        rw [icAdd_comm p.1 q.1, icAdd_comm q.2 p.2]⟩

theorem k0Add_assoc (x y z : K0 K) : k0Add (k0Add x y) z = k0Add x (k0Add y z) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r =>
        exact Quot.sound ⟨icZero K, by
          show icAdd (icAdd (icAdd (icAdd p.1 q.1) r.1) (icAdd p.2 (icAdd q.2 r.2))) (icZero K) =
               icAdd (icAdd (icAdd p.1 (icAdd q.1 r.1)) (icAdd (icAdd p.2 q.2) r.2)) (icZero K)
          rw [icAdd_assoc p.1 q.1 r.1, icAdd_assoc p.2 q.2 r.2]⟩

theorem k0Zero_add (x : K0 K) : k0Add (k0Zero K) x = x := by
  induction x using Quot.ind with
  | _ p =>
    exact Quot.sound ⟨icZero K, by
      show icAdd (icAdd (icAdd (icZero K) p.1) p.2) (icZero K) =
           icAdd (icAdd p.1 (icAdd (icZero K) p.2)) (icZero K)
      rw [icZero_add, icZero_add]⟩

theorem k0Add_zero (x : K0 K) : k0Add x (k0Zero K) = x := by
  rw [k0Add_comm, k0Zero_add]

theorem k0Add_left_neg (x : K0 K) : k0Add (k0Neg x) x = k0Zero K := by
  induction x using Quot.ind with
  | _ p =>
    exact Quot.sound ⟨icZero K, by
      show icAdd (icAdd (icAdd p.2 p.1) (icZero K)) (icZero K) =
           icAdd (icAdd (icZero K) (icAdd p.1 p.2)) (icZero K)
      rw [icAdd_zero, icAdd_zero, icAdd_zero, icZero_add, icAdd_comm]⟩

theorem k0Add_right_neg (x : K0 K) : k0Add x (k0Neg x) = k0Zero K := by
  rw [k0Add_comm, k0Add_left_neg]

theorem k0Mul_comm (x y : K0 K) : k0Mul x y = k0Mul y x := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      exact Quot.sound ⟨icZero K, by
        show icAdd (icAdd (icAdd (icMul p.1 q.1) (icMul p.2 q.2)) (icAdd (icMul q.1 p.2) (icMul q.2 p.1))) (icZero K) =
             icAdd (icAdd (icAdd (icMul q.1 p.1) (icMul q.2 p.2)) (icAdd (icMul p.1 q.2) (icMul p.2 q.1))) (icZero K)
        rw [icMul_comm p.1 q.1, icMul_comm p.2 q.2, icMul_comm q.1 p.2, icMul_comm q.2 p.1,
            icAdd_comm (icMul p.2 q.1) (icMul p.1 q.2)]⟩

theorem k0One_mul (x : K0 K) : k0Mul (k0One K) x = x := by
  induction x using Quot.ind with
  | _ p =>
    exact Quot.sound ⟨icZero K, by
      show icAdd (icAdd (icAdd (icMul (icOne K) p.1) (icMul (icZero K) p.2)) p.2) (icZero K) =
           icAdd (icAdd p.1 (icAdd (icMul (icOne K) p.2) (icMul (icZero K) p.1))) (icZero K)
      rw [icOne_mul, icOne_mul, icZero_mul, icZero_mul, icAdd_zero, icAdd_zero, icAdd_zero, icAdd_zero]⟩

theorem k0Mul_one (x : K0 K) : k0Mul x (k0One K) = x := by
  rw [k0Mul_comm, k0One_mul]

theorem k0Zero_mul (x : K0 K) : k0Mul (k0Zero K) x = k0Zero K := by
  induction x using Quot.ind with
  | _ p =>
    exact Quot.sound ⟨icZero K, by
      show icAdd (icAdd (icAdd (icMul (icZero K) p.1) (icMul (icZero K) p.2)) (icZero K)) (icZero K) =
           icAdd (icAdd (icZero K) (icAdd (icMul (icZero K) p.2) (icMul (icZero K) p.1))) (icZero K)
      rw [icZero_mul, icZero_mul, icZero_add, icZero_add, icAdd_zero]⟩

theorem k0Mul_zero (x : K0 K) : k0Mul x (k0Zero K) = k0Zero K := by
  rw [k0Mul_comm, k0Zero_mul]

theorem k0Left_distrib (x y z : K0 K) : k0Mul x (k0Add y z) = k0Add (k0Mul x y) (k0Mul x z) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r =>
        exact Quot.sound ⟨icZero K, by
          show icAdd (icAdd (icAdd (icMul p.1 (icAdd q.1 r.1)) (icMul p.2 (icAdd q.2 r.2)))
                            (icAdd (icAdd (icMul p.1 q.2) (icMul p.2 q.1)) (icAdd (icMul p.1 r.2) (icMul p.2 r.1)))) (icZero K) =
               icAdd (icAdd (icAdd (icAdd (icMul p.1 q.1) (icMul p.2 q.2)) (icAdd (icMul p.1 r.1) (icMul p.2 r.2)))
                            (icAdd (icMul p.1 (icAdd q.2 r.2)) (icMul p.2 (icAdd q.1 r.1)))) (icZero K)
          rw [icLeft_distrib p.1 q.1 r.1, icLeft_distrib p.2 q.2 r.2,
              icLeft_distrib p.1 q.2 r.2, icLeft_distrib p.2 q.1 r.1,
              icAdd_four (icMul p.1 q.1) (icMul p.1 r.1) (icMul p.2 q.2) (icMul p.2 r.2),
              icAdd_four (icMul p.1 q.2) (icMul p.2 q.1) (icMul p.1 r.2) (icMul p.2 r.1)]⟩

theorem k0Right_distrib (x y z : K0 K) : k0Mul (k0Add x y) z = k0Add (k0Mul x z) (k0Mul y z) := by
  rw [k0Mul_comm, k0Left_distrib, k0Mul_comm z x, k0Mul_comm z y]

theorem k0Mul_assoc (x y z : K0 K) : k0Mul (k0Mul x y) z = k0Mul x (k0Mul y z) := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      induction z using Quot.ind with
      | _ r =>
        exact Quot.sound ⟨icZero K, by
          dsimp only
          have hL : icAdd (icMul (icAdd (icMul p.1 q.1) (icMul p.2 q.2)) r.1)
                          (icMul (icAdd (icMul p.1 q.2) (icMul p.2 q.1)) r.2) =
                    icAdd (icMul p.1 (icAdd (icMul q.1 r.1) (icMul q.2 r.2)))
                          (icMul p.2 (icAdd (icMul q.1 r.2) (icMul q.2 r.1))) := by
            rw [icRight_distrib, icRight_distrib, icLeft_distrib, icLeft_distrib,
                icMul_assoc, icMul_assoc, icMul_assoc, icMul_assoc,
                icAdd_four (icMul p.1 (icMul q.1 r.1)) (icMul p.2 (icMul q.2 r.1))
                           (icMul p.1 (icMul q.2 r.2)) (icMul p.2 (icMul q.1 r.2)),
                icAdd_comm (icMul p.2 (icMul q.2 r.1)) (icMul p.2 (icMul q.1 r.2))]
          have hR : icAdd (icMul (icAdd (icMul p.1 q.1) (icMul p.2 q.2)) r.2)
                          (icMul (icAdd (icMul p.1 q.2) (icMul p.2 q.1)) r.1) =
                    icAdd (icMul p.1 (icAdd (icMul q.1 r.2) (icMul q.2 r.1)))
                          (icMul p.2 (icAdd (icMul q.1 r.1) (icMul q.2 r.2))) := by
            rw [icRight_distrib, icRight_distrib, icLeft_distrib, icLeft_distrib,
                icMul_assoc, icMul_assoc, icMul_assoc, icMul_assoc,
                icAdd_four (icMul p.1 (icMul q.1 r.2)) (icMul p.2 (icMul q.2 r.2))
                           (icMul p.1 (icMul q.2 r.1)) (icMul p.2 (icMul q.1 r.1)),
                icAdd_comm (icMul p.2 (icMul q.2 r.2)) (icMul p.2 (icMul q.1 r.1))]
          rw [hL, hR]⟩

/-! ### 6C. Augmentation `eps : K0 K → Int` and Point Derivations `phi d hd : K0 K → Int` -/

noncomputable def icMult1 : IsoClass K → Nat :=
  Quot.lift mult1 (fun _ _ ⟨φ⟩ => mult1_congr φ)

noncomputable def icMultP (d : Nat) (hd : 3 ≤ d) : IsoClass K → Nat :=
  Quot.lift (multP d hd) (fun _ _ ⟨φ⟩ => multP_congr d hd φ)

theorem icMult1_add (a b : IsoClass K) : icMult1 (icAdd a b) = icMult1 a + icMult1 b := by
  induction a using Quot.ind with
  | _ A =>
    induction b using Quot.ind with
    | _ B => exact mult1_directSum A B

theorem icMult1_mul (a b : IsoClass K) : icMult1 (icMul a b) = icMult1 a * icMult1 b := by
  induction a using Quot.ind with
  | _ A =>
    induction b using Quot.ind with
    | _ B => exact mult1_tensorProd A.dim A B (Nat.le_refl _)

theorem icMultP_add (d : Nat) (hd : 3 ≤ d) (a b : IsoClass K) :
    icMultP d hd (icAdd a b) = icMultP d hd a + icMultP d hd b := by
  induction a using Quot.ind with
  | _ A =>
    induction b using Quot.ind with
    | _ B => exact multP_directSum d hd A B

theorem icMultP_mul (d : Nat) (hd : 3 ≤ d) (a b : IsoClass K) :
    icMultP d hd (icMul a b) = icMult1 a * icMultP d hd b + icMultP d hd a * icMult1 b := by
  induction a using Quot.ind with
  | _ A =>
    induction b using Quot.ind with
    | _ B => exact multP_tensorProd d hd A B

noncomputable def eps : K0 K → Int :=
  Quot.lift
    (fun p => (icMult1 p.1 : Int) - (icMult1 p.2 : Int))
    (fun p q ⟨c, hc⟩ => by
      have h := congrArg icMult1 hc
      rw [icMult1_add, icMult1_add, icMult1_add, icMult1_add] at h
      omega)

noncomputable def phi (d : Nat) (hd : 3 ≤ d) : K0 K → Int :=
  Quot.lift
    (fun p => (icMultP d hd p.1 : Int) - (icMultP d hd p.2 : Int))
    (fun p q ⟨c, hc⟩ => by
      have h := congrArg (icMultP d hd) hc
      rw [icMultP_add, icMultP_add, icMultP_add, icMultP_add] at h
      omega)

theorem eps_zero : eps (k0Zero K) = 0 := by
  show (mult1 (zeroAlg K) : Int) - (mult1 (zeroAlg K) : Int) = 0
  rw [mult1_zero]; rfl

theorem eps_one : eps (k0One K) = 1 := by
  show (mult1 (unitAlg K) : Int) - (mult1 (zeroAlg K) : Int) = 1
  rw [mult1_unit, mult1_zero]; rfl

theorem eps_add (x y : K0 K) : eps (k0Add x y) = eps x + eps y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      show (icMult1 (icAdd p.1 q.1) : Int) - (icMult1 (icAdd p.2 q.2) : Int) =
           ((icMult1 p.1 : Int) - (icMult1 p.2 : Int)) + ((icMult1 q.1 : Int) - (icMult1 q.2 : Int))
      rw [icMult1_add, icMult1_add]; omega

theorem eps_neg (x : K0 K) : eps (k0Neg x) = - eps x := by
  induction x using Quot.ind with
  | _ p =>
    show (icMult1 p.2 : Int) - (icMult1 p.1 : Int) = -((icMult1 p.1 : Int) - (icMult1 p.2 : Int))
    omega

private theorem int_mul_sub_sub (a b c d : Int) :
    (a * c + b * d) - (a * d + b * c) = (a - b) * (c - d) := by
  have h1 : (a - b) * (c - d) = a * (c - d) - b * (c - d) := Int.sub_mul a b (c - d)
  have h2 : a * (c - d) = a * c - a * d := Int.mul_sub a c d
  have h3 : b * (c - d) = b * c - b * d := Int.mul_sub b c d
  omega

theorem eps_mul (x y : K0 K) : eps (k0Mul x y) = eps x * eps y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      show (icMult1 (icAdd (icMul p.1 q.1) (icMul p.2 q.2)) : Int) -
           (icMult1 (icAdd (icMul p.1 q.2) (icMul p.2 q.1)) : Int) =
           ((icMult1 p.1 : Int) - (icMult1 p.2 : Int)) * ((icMult1 q.1 : Int) - (icMult1 q.2 : Int))
      rw [icMult1_add, icMult1_add, icMult1_mul, icMult1_mul, icMult1_mul, icMult1_mul]
      simp only [Int.natCast_add, Int.natCast_mul]
      exact int_mul_sub_sub _ _ _ _

theorem phi_zero (d : Nat) (hd : 3 ≤ d) : phi d hd (k0Zero K) = 0 := by
  show (multP d hd (zeroAlg K) : Int) - (multP d hd (zeroAlg K) : Int) = 0
  rw [multP_zero]; rfl

theorem phi_add (d : Nat) (hd : 3 ≤ d) (x y : K0 K) :
    phi d hd (k0Add x y) = phi d hd x + phi d hd y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      show (icMultP d hd (icAdd p.1 q.1) : Int) - (icMultP d hd (icAdd p.2 q.2) : Int) =
           ((icMultP d hd p.1 : Int) - (icMultP d hd p.2 : Int)) +
           ((icMultP d hd q.1 : Int) - (icMultP d hd q.2 : Int))
      rw [icMultP_add, icMultP_add]; omega

theorem phi_neg (d : Nat) (hd : 3 ≤ d) (x : K0 K) : phi d hd (k0Neg x) = - phi d hd x := by
  induction x using Quot.ind with
  | _ p =>
    show (icMultP d hd p.2 : Int) - (icMultP d hd p.1 : Int) =
         -((icMultP d hd p.1 : Int) - (icMultP d hd p.2 : Int))
    omega

/-- Point-derivation identity on $K_0(\mathsf{Evo}^{\mathrm{nd}}_K)$:
    $\varphi_d(xy) = \varepsilon(x)\varphi_d(y) + \varphi_d(x)\varepsilon(y)$. -/
theorem phi_mul (d : Nat) (hd : 3 ≤ d) (x y : K0 K) :
    phi d hd (k0Mul x y) = eps x * phi d hd y + phi d hd x * eps y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      show (icMultP d hd (icAdd (icMul p.1 q.1) (icMul p.2 q.2)) : Int) -
           (icMultP d hd (icAdd (icMul p.1 q.2) (icMul p.2 q.1)) : Int) =
           ((icMult1 p.1 : Int) - (icMult1 p.2 : Int)) * ((icMultP d hd q.1 : Int) - (icMultP d hd q.2 : Int)) +
           ((icMultP d hd p.1 : Int) - (icMultP d hd p.2 : Int)) * ((icMult1 q.1 : Int) - (icMult1 q.2 : Int))
      rw [icMultP_add, icMultP_add, icMultP_mul, icMultP_mul, icMultP_mul, icMultP_mul]
      simp only [Int.natCast_add, Int.natCast_mul]
      have h1 := int_mul_sub_sub (icMult1 p.1 : Int) (icMult1 p.2 : Int) (icMultP d hd q.1 : Int) (icMultP d hd q.2 : Int)
      have h2 := int_mul_sub_sub (icMultP d hd p.1 : Int) (icMultP d hd p.2 : Int) (icMult1 q.1 : Int) (icMult1 q.2 : Int)
      omega

theorem eps_classP (m : Nat) (hm : 3 ≤ m) : eps (k0Class (algP K m hm)) = 0 := by
  show (mult1 (algP K m hm) : Int) - (mult1 (zeroAlg K) : Int) = 0
  rw [mult1_algP, mult1_zero]; rfl

theorem phi_classP (d : Nat) (hd : 3 ≤ d) (m : Nat) (hm : 3 ≤ m) :
    phi d hd (k0Class (algP K m hm)) = if m = d then 1 else 0 := by
  show (multP d hd (algP K m hm) : Int) - (multP d hd (zeroAlg K) : Int) = if m = d then 1 else 0
  rw [multP_algP, multP_zero]
  by_cases h : m = d
  · simp [h]
  · simp [h]

theorem phi_eventually_zero (x : K0 K) :
    ∃ N : Nat, ∀ (d : Nat) (hd : 3 ≤ d), N ≤ d → phi d hd x = 0 := by
  induction x using Quot.ind with
  | _ p =>
    rcases p with ⟨a, b⟩
    induction a using Quot.ind with
    | _ A =>
      induction b using Quot.ind with
      | _ B =>
        refine ⟨A.dim + B.dim + 1, fun d hd hle => ?_⟩
        show (multP d hd A : Int) - (multP d hd B : Int) = 0
        rw [multP_eq_zero_of_dim_lt d hd A (by omega), multP_eq_zero_of_dim_lt d hd B (by omega)]
        rfl

/-! ### 6D. Ideals, Failure of ACC, Non-Finitely-Generated $\ker(\varepsilon)$, and Non-Noetherianity -/

structure K0Ideal (K : Type u) [EvoField K] where
  mem : K0 K → Prop
  zero_mem : mem (k0Zero K)
  add_mem : ∀ {x y}, mem x → mem y → mem (k0Add x y)
  neg_mem : ∀ {x}, mem x → mem (k0Neg x)
  mul_mem_left : ∀ (r : K0 K) {x}, mem x → mem (k0Mul r x)

def IdealLe (I J : K0Ideal K) : Prop :=
  ∀ x : K0 K, I.mem x → J.mem x

def IdealLt (I J : K0Ideal K) : Prop :=
  IdealLe I J ∧ ∃ x : K0 K, J.mem x ∧ ¬ I.mem x

/-- Finite $K_0$-linear combination $\sum_{i=0}^{n-1} c_i g_i$. -/
def k0LinComb : (n : Nat) → (Fin n → K0 K) → (Fin n → K0 K) → K0 K
  | 0, _, _ => k0Zero K
  | n + 1, c, g =>
      k0Add (k0LinComb n (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                         (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
            (k0Mul (c ⟨n, Nat.lt_succ_self n⟩) (g ⟨n, Nat.lt_succ_self n⟩))

theorem k0LinComb_zero_coeffs (n : Nat) (g : Fin n → K0 K) :
    k0LinComb n (fun _ => k0Zero K) g = k0Zero K := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [k0LinComb]
    rw [ih, k0Zero_mul, k0Zero_add]

theorem k0LinComb_add (n : Nat) (c1 c2 g : Fin n → K0 K) :
    k0Add (k0LinComb n c1 g) (k0LinComb n c2 g) =
    k0LinComb n (fun i => k0Add (c1 i) (c2 i)) g := by
  induction n with
  | zero => exact k0Zero_add (k0Zero K)
  | succ n ih =>
    dsimp only [k0LinComb]
    rw [k0Right_distrib, ← ih]
    rw [k0Add_assoc, ← k0Add_assoc (k0Mul (c1 ⟨n, _⟩) (g ⟨n, _⟩)),
        k0Add_comm (k0Mul (c1 ⟨n, _⟩) (g ⟨n, _⟩)),
        k0Add_assoc, ← k0Add_assoc]

theorem k0LinComb_neg (n : Nat) (c g : Fin n → K0 K) :
    k0Neg (k0LinComb n c g) = k0LinComb n (fun i => k0Neg (c i)) g := by
  have hneg_add : ∀ a b : K0 K, k0Add a b = k0Zero K → k0Neg a = b := by
    intro a b hab
    have h1 : k0Add (k0Neg a) (k0Add a b) = k0Add (k0Neg a) (k0Zero K) := congrArg (k0Add (k0Neg a)) hab
    rw [← k0Add_assoc, k0Add_left_neg, k0Zero_add, k0Add_zero] at h1
    exact h1.symm
  apply hneg_add
  rw [k0LinComb_add]
  have heq : (fun i : Fin n => k0Add (c i) (k0Neg (c i))) = (fun _ => k0Zero K) := by
    funext i; exact k0Add_right_neg (c i)
  rw [heq]; exact k0LinComb_zero_coeffs n g

theorem k0LinComb_mul_left (r : K0 K) (n : Nat) (c g : Fin n → K0 K) :
    k0Mul r (k0LinComb n c g) = k0LinComb n (fun i => k0Mul r (c i)) g := by
  induction n with
  | zero => exact k0Mul_zero r
  | succ n ih =>
    dsimp only [k0LinComb]
    rw [k0Left_distrib, ih, k0Mul_assoc]

theorem phi_k0LinComb_zero (d : Nat) (hd : 3 ≤ d) (n : Nat) (c g : Fin n → K0 K)
    (heps : ∀ i, eps (g i) = 0) (hphi : ∀ i, phi d hd (g i) = 0) :
    phi d hd (k0LinComb n c g) = 0 := by
  induction n with
  | zero => exact phi_zero d hd
  | succ n ih =>
    dsimp only [k0LinComb]
    rw [phi_add, ih (fun i => c ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
                    (fun i => heps _) (fun i => hphi _),
        phi_mul, heps ⟨n, Nat.lt_succ_self n⟩, hphi ⟨n, Nat.lt_succ_self n⟩]
    omega

def IsFinitelyGeneratedIdeal (I : K0Ideal K) : Prop :=
  ∃ (n : Nat) (gens : Fin n → K0 K),
    (∀ i : Fin n, I.mem (gens i)) ∧
    (∀ x : K0 K, I.mem x → ∃ coeffs : Fin n → K0 K, x = k0LinComb n coeffs gens)

def IsNoetherianRing (K : Type u) [EvoField K] : Prop :=
  ∀ I : K0Ideal K, IsFinitelyGeneratedIdeal I

def SatisfiesACC (K : Type u) [EvoField K] : Prop :=
  ∀ chain : Nat → K0Ideal K,
    (∀ k : Nat, IdealLe (chain k) (chain (k + 1))) →
    ∃ N : Nat, ∀ k : Nat, N ≤ k → IdealLe (chain k) (chain N)

/-- The augmentation ideal $\ker(\varepsilon) \subseteq K_0(\mathsf{Evo}^{\mathrm{nd}}_K)$. -/
noncomputable def kerEpsIdeal (K : Type u) [EvoField K] : K0Ideal K where
  mem := fun x => eps x = 0
  zero_mem := eps_zero
  add_mem := fun hx hy => by rw [eps_add, hx, hy]; rfl
  neg_mem := fun hx => by rw [eps_neg, hx]; rfl
  mul_mem_left := fun r _ hx => by rw [eps_mul, hx]; exact Int.mul_zero (eps r)

/-- The $k$-th ideal in the strictly ascending chain:
    $I_k = ([P_3], [P_4], \dots, [P_{k+2}]) \subseteq K_0(\mathsf{Evo}^{\mathrm{nd}}_K)$. -/
def chainGens (K : Type u) [EvoField K] (k : Nat) : Fin k → K0 K :=
  fun i => k0Class (algP K (i.val + 3) (by omega))

def chainIdeal (K : Type u) [EvoField K] (k : Nat) : K0Ideal K where
  mem := fun x => ∃ coeffs : Fin k → K0 K, x = k0LinComb k coeffs (chainGens K k)
  zero_mem := ⟨fun _ => k0Zero K, (k0LinComb_zero_coeffs k (chainGens K k)).symm⟩
  add_mem := fun ⟨c1, h1⟩ ⟨c2, h2⟩ =>
    ⟨fun i => k0Add (c1 i) (c2 i), by rw [h1, h2, k0LinComb_add]⟩
  neg_mem := fun ⟨c, hc⟩ =>
    ⟨fun i => k0Neg (c i), by rw [hc, k0LinComb_neg]⟩
  mul_mem_left := fun r _ ⟨c, hc⟩ =>
    ⟨fun i => k0Mul r (c i), by rw [hc, k0LinComb_mul_left]⟩

theorem chainIdeal_strictly_ascending (k : Nat) :
    IdealLt (chainIdeal K k) (chainIdeal K (k + 1)) := by
  constructor
  · intro x ⟨c, hc⟩
    refine ⟨fun i => if h : i.val < k then c ⟨i.val, h⟩ else k0Zero K, ?_⟩
    dsimp only [k0LinComb]
    have hlast : ¬ (k < k) := Nat.lt_irrefl k
    simp only [hlast, dite_false, k0Zero_mul, k0Add_zero]
    have hpre : (fun i : Fin k => if h : i.val < k then c ⟨i.val, h⟩ else k0Zero K) = c := by
      funext i; simp [i.isLt]
    rw [hpre]; exact hc
  · refine ⟨k0Class (algP K (k + 3) (by omega)), ?_, ?_⟩
    · refine ⟨fun i => if i.val = k then k0One K else k0Zero K, ?_⟩
      dsimp only [k0LinComb]
      simp only [ite_true, k0One_mul]
      have hfun : (fun i : Fin k => if i.val = k then k0One K else k0Zero K) = (fun _ => k0Zero K) := by
        funext i
        have hne : i.val ≠ k := Nat.ne_of_lt i.isLt
        simp [hne]
      rw [hfun, k0LinComb_zero_coeffs, k0Zero_add]; rfl
    · rintro ⟨c, hc⟩
      have h1 : phi (k + 3) (by omega) (k0Class (algP K (k + 3) (by omega))) = 1 := by
        rw [phi_classP]; simp
      have h0 : phi (k + 3) (by omega) (k0LinComb k c (chainGens K k)) = 0 := by
        apply phi_k0LinComb_zero (k + 3) (by omega) k c (chainGens K k)
        · intro i; exact eps_classP (i.val + 3) (by omega)
        · intro i
          dsimp only [chainGens]
          rw [phi_classP]
          have hne : i.val ≠ k := Nat.ne_of_lt i.isLt
          simp [hne]
      rw [hc, h0] at h1
      omega

/-- Main Theorem 1: Over EVERY field $K$, the Grothendieck ring $K_0(\mathsf{Evo}^{\mathrm{nd}}_K)$
    fails the ascending chain condition on ideals. -/
theorem grothendieck_ring_not_acc : ¬ SatisfiesACC K := by
  intro hacc
  rcases hacc (chainIdeal K) (fun k => (@chainIdeal_strictly_ascending K _ k).1) with ⟨N, hN⟩
  rcases (@chainIdeal_strictly_ascending K _ N).2 with ⟨x, hxSucc, hxNot⟩
  exact hxNot (hN (N + 1) (Nat.le_succ N) x hxSucc)

/-- Main Theorem 2: Over EVERY field $K$, the augmentation ideal $\ker(\varepsilon)$
    of $K_0(\mathsf{Evo}^{\mathrm{nd}}_K)$ is NOT finitely generated. -/
theorem kerEps_not_finitely_generated : ¬ IsFinitelyGeneratedIdeal (kerEpsIdeal K) := by
  rintro ⟨n, gens, hmem, hgen⟩
  have hbound : ∀ (m : Nat) (g : Fin m → K0 K),
      ∃ B : Nat, 3 ≤ B ∧ ∀ (i : Fin m) (d : Nat) (hd : 3 ≤ d), B ≤ d → phi d hd (g i) = 0 := by
    intro m
    induction m with
    | zero => intro _; exact ⟨3, Nat.le_refl 3, fun i => Fin.elim0 i⟩
    | succ m ih =>
      intro g
      rcases ih (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨B1, hB1, h1⟩
      rcases phi_eventually_zero (g ⟨m, Nat.lt_succ_self m⟩) with ⟨B2, h2⟩
      refine ⟨B1 + B2, by omega, fun i d hd hle => ?_⟩
      by_cases hlt : i.val < m
      · exact h1 ⟨i.val, hlt⟩ d hd (by omega)
      · have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := i.isLt; omega)
        rw [heq]; exact h2 d hd (by omega)
  rcases hbound n gens with ⟨B, hB, hphi0⟩
  have hPB_mem : (kerEpsIdeal K).mem (k0Class (algP K B hB)) := eps_classP B hB
  rcases hgen (k0Class (algP K B hB)) hPB_mem with ⟨coeffs, hcomb⟩
  have h1 : phi B hB (k0Class (algP K B hB)) = 1 := by
    rw [phi_classP]; simp
  have h0 : phi B hB (k0LinComb n coeffs gens) = 0 :=
    phi_k0LinComb_zero B hB n coeffs gens (fun i => hmem i) (fun i => hphi0 i B hB (Nat.le_refl B))
  rw [hcomb, h0] at h1
  omega

/-- Main Theorem 3 (Resolution of Question 6 Noetherianity subquestion in `arXiv:2610.22248`):
    Over EVERY field $K$, the Grothendieck ring $K_0(\mathsf{Evo}^{\mathrm{nd}}_K)$
    is NOT Noetherian. -/
theorem grothendieck_ring_not_noetherian : ¬ IsNoetherianRing K := by
  intro hnoeth
  exact kerEps_not_finitely_generated (hnoeth (kerEpsIdeal K))

end FieldLemmas

#print axioms grothendieck_ring_not_noetherian
#print axioms grothendieck_ring_not_acc
#print axioms kerEps_not_finitely_generated

end GrothendieckNotNoetherian
