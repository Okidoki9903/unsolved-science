/-!
# Complete Algorithmic Resolution of Linear Diophantine Equations
# in the n-Cyclic Refined Neutrosophic Ring of Integers Z_n(I)

Resolves Open Problem 10 of A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
Journal of Neutrosophic and Fuzzy Systems (JNFS) 3(2), pp. 37–42 (2022),
DOI: 10.54216/jnfs.030204.

Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

set_option autoImplicit false

namespace NeutrosophicLinearDiophantine

/-! ## Section 1: Finite Sums over `Fin n` and Integer Matrices -/

def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last k)]

theorem finSum_zero (n : Nat) : finSum (fun (_ : Fin n) => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih, Int.add_zero]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih]
    omega

theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih]
    omega

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih]
    omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih, Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => simp [finSum]
  | succ k ih =>
    simp only [finSum, ih, Int.add_mul]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_ite_eq {n : Nat} (j : Fin n) (v : Int) :
    finSum (fun i : Fin n => if i = j then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [finSum]
    by_cases h : j = Fin.last k
    · subst h
      have h0 : finSum (fun i : Fin k => if i.castSucc = Fin.last k then v else 0) = 0 := by
        rw [finSum_congr (g := fun _ => 0)]
        · exact finSum_zero k
        · intro i
          have hne : i.castSucc ≠ Fin.last k := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_last] at hv
            omega
          simp [hne]
      rw [h0]
      simp
    · have hlt : j.val < k := by
        have := j.isLt
        have hne : j.val ≠ k := fun hv => h (Fin.ext hv)
        omega
      let j' : Fin k := ⟨j.val, hlt⟩
      have hj : j = j'.castSucc := Fin.ext rfl
      have hlast : (if Fin.last k = j then v else 0) = 0 := by
        have hne : Fin.last k ≠ j := fun heq => h heq.symm
        simp [hne]
      rw [hlast, Int.add_zero]
      rw [finSum_congr (g := fun i : Fin k => if i = j' then v else 0)]
      · exact ih j'
      · intro i
        have hiff : i.castSucc = j ↔ i = j' := by
          constructor
          · intro heq
            apply Fin.ext
            have hv := congrArg Fin.val heq
            simpa [j'] using hv
          · intro heq
            rw [heq, hj]
        by_cases hi : i = j'
        · have hi' : i.castSucc = j := hiff.mpr hi
          rw [ite_eq_left hi', ite_eq_left hi]
        · have hi' : i.castSucc ≠ j := fun h' => hi (hiff.mp h')
          rw [ite_eq_right hi', ite_eq_right hi]

theorem finSum_ite_eq' {n : Nat} (j : Fin n) (v : Int) :
    finSum (fun i : Fin n => if j = i then v else 0) = v := by
  rw [finSum_congr (g := fun i => if i = j then v else 0)]
  · exact finSum_ite_eq j v
  · intro i
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := fun heq => h heq.symm
      simp [h, h']

theorem finSum_eq_zero_of_all_zero {n : Nat} {f : Fin n → Int} (h : ∀ i, f i = 0) :
    finSum f = 0 := by
  rw [finSum_congr h]
  exact finSum_zero n

theorem finSum_bij {n : Nat} (f g : Fin n → Int) (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i)
    (hfg : ∀ i, f (σ i) = g i) :
    finSum f = finSum g := by
  have h1 : finSum f = finSum (fun i => finSum (fun j => if i = σ j then f i else 0)) := by
    apply finSum_congr
    intro i
    have : finSum (fun j => if i = σ j then f i else 0) =
           finSum (fun j => if τ i = j then f i else 0) := by
      apply finSum_congr
      intro j
      have hiff : i = σ j ↔ τ i = j := by
        constructor
        · intro heq; rw [heq, hτσ]
        · intro heq; rw [← heq, hστ]
      by_cases hj : τ i = j
      · have hj' : i = σ j := hiff.mpr hj
        rw [ite_eq_left hj', ite_eq_left hj]
      · have hj' : i ≠ σ j := fun h' => hj (hiff.mp h')
        rw [ite_eq_right hj', ite_eq_right hj]
    rw [this, finSum_ite_eq']
  rw [h1, finSum_comm]
  apply finSum_congr
  intro j
  rw [finSum_congr (g := fun i => if i = σ j then f (σ j) else 0)]
  · rw [finSum_ite_eq, hfg j]
  · intro i
    by_cases h : i = σ j
    · subst h; simp
    · simp [h]

/-! ### Matrices and Vectors over `Int` -/

abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (r c : Nat) := Fin r → Fin c → Int

def vecZero (n : Nat) : Vec n := fun _ => 0
def vecAdd {n : Nat} (x y : Vec n) : Vec n := fun i => x i + y i
def vecSub {n : Nat} (x y : Vec n) : Vec n := fun i => x i - y i
def vecNeg {n : Nat} (x : Vec n) : Vec n := fun i => -x i
def vecSmul {n : Nat} (c : Int) (x : Vec n) : Vec n := fun i => c * x i

def matId (n : Nat) : Mat n n := fun i j => if i = j then 1 else 0

def matMul {r m c : Nat} (A : Mat r m) (B : Mat m c) : Mat r c :=
  fun i j => finSum (fun k => A i k * B k j)

def matVec {r c : Nat} (A : Mat r c) (x : Vec c) : Vec r :=
  fun i => finSum (fun j => A i j * x j)

theorem matMul_assoc {a b c d : Nat} (A : Mat a b) (B : Mat b c) (C : Mat c d) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  calc finSum (fun k => finSum (fun l => A i l * B l k) * C k j)
      = finSum (fun k => finSum (fun l => A i l * B l k * C k j)) := by
          apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum (fun l => finSum (fun k => A i l * B l k * C k j)) := finSum_comm _
    _ = finSum (fun l => finSum (fun k => A i l * (B l k * C k j))) := by
          apply finSum_congr; intro l; apply finSum_congr; intro k; exact Int.mul_assoc _ _ _
    _ = finSum (fun l => A i l * finSum (fun k => B l k * C k j)) := by
          apply finSum_congr; intro l; exact finSum_mul_left _ _

theorem matMul_id_right {r c : Nat} (A : Mat r c) : matMul A (matId c) = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr (g := fun k => if k = j then A i j else 0)]
  · exact finSum_ite_eq j (A i j)
  · intro k
    by_cases h : k = j
    · subst h; simp
    · simp [h]

theorem matMul_id_left {r c : Nat} (A : Mat r c) : matMul (matId r) A = A := by
  funext i j
  simp only [matMul, matId]
  rw [finSum_congr (g := fun k => if i = k then A i j else 0)]
  · exact finSum_ite_eq' i (A i j)
  · intro k
    by_cases h : i = k
    · subst h; simp
    · simp [h]

theorem matVec_id {n : Nat} (x : Vec n) : matVec (matId n) x = x := by
  funext i
  simp only [matVec, matId]
  rw [finSum_congr (g := fun j => if i = j then x i else 0)]
  · exact finSum_ite_eq' i (x i)
  · intro j
    by_cases h : i = j
    · subst h; simp
    · simp [h]

theorem matVec_matMul {r m c : Nat} (A : Mat r m) (B : Mat m c) (x : Vec c) :
    matVec (matMul A B) x = matVec A (matVec B x) := by
  funext i
  simp only [matVec, matMul]
  calc finSum (fun j => finSum (fun k => A i k * B k j) * x j)
      = finSum (fun j => finSum (fun k => A i k * B k j * x j)) := by
          apply finSum_congr; intro j; rw [← finSum_mul_right]
    _ = finSum (fun k => finSum (fun j => A i k * B k j * x j)) := finSum_comm _
    _ = finSum (fun k => finSum (fun j => A i k * (B k j * x j))) := by
          apply finSum_congr; intro k; apply finSum_congr; intro j; exact Int.mul_assoc _ _ _
    _ = finSum (fun k => A i k * finSum (fun j => B k j * x j)) := by
          apply finSum_congr; intro k; exact finSum_mul_left _ _

theorem matVec_add {r c : Nat} (A : Mat r c) (x y : Vec c) :
    matVec A (vecAdd x y) = vecAdd (matVec A x) (matVec A y) := by
  funext i
  simp only [matVec, vecAdd]
  rw [finSum_congr (g := fun j => A i j * x j + A i j * y j)]
  · exact finSum_add _ _
  · intro j; exact Int.mul_add _ _ _

theorem matVec_smul {r c : Nat} (A : Mat r c) (s : Int) (x : Vec c) :
    matVec A (vecSmul s x) = vecSmul s (matVec A x) := by
  funext i
  simp only [matVec, vecSmul]
  rw [finSum_congr (g := fun j => s * (A i j * x j))]
  · exact finSum_mul_left _ _
  · intro j
    rw [← Int.mul_assoc, Int.mul_comm (A i j) s, Int.mul_assoc]

theorem matVec_zero {r c : Nat} (A : Mat r c) :
    matVec A (vecZero c) = vecZero r := by
  funext i
  simp only [matVec, vecZero]
  apply finSum_eq_zero_of_all_zero
  intro j; simp

/-! ## Section 2: Extended Euclidean Algorithm and 2-Column Unimodular Operations -/

def egcdNat (a b : Nat) : Nat × Int × Int :=
  if _h : b = 0 then
    (a, 1, 0)
  else
    let res := egcdNat b (a % b)
    (res.1, res.2.2, res.2.1 - ((a / b : Nat) : Int) * res.2.2)
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero ‹b ≠ 0›)

theorem egcdNat_bezout (a b : Nat) :
    let res := egcdNat a b
    res.2.1 * (a : Int) + res.2.2 * (b : Int) = (res.1 : Int) := by
  unfold egcdNat
  split
  · next h => subst h; simp
  · next h =>
    have ih := egcdNat_bezout b (a % b)
    dsimp only at ih ⊢
    have hdiv : (a : Int) = ((a / b : Nat) : Int) * (b : Int) + ((a % b : Nat) : Int) := by
      have hn : a = b * (a / b) + a % b := (Nat.div_add_mod a b).symm
      have h1 : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
        exact_mod_cast hn
      rw [Int.mul_comm] at h1
      exact h1
    calc (egcdNat b (a % b)).2.2 * (a : Int) +
          ((egcdNat b (a % b)).2.1 - ((a / b : Nat) : Int) * (egcdNat b (a % b)).2.2) * (b : Int)
        = (egcdNat b (a % b)).2.2 * (((a / b : Nat) : Int) * (b : Int) + ((a % b : Nat) : Int)) +
          ((egcdNat b (a % b)).2.1 - ((a / b : Nat) : Int) * (egcdNat b (a % b)).2.2) * (b : Int) := by
            rw [← hdiv]
      _ = (egcdNat b (a % b)).2.1 * (b : Int) + (egcdNat b (a % b)).2.2 * ((a % b : Nat) : Int) := by
            rw [Int.mul_add, Int.sub_mul]
            have hcomm : (egcdNat b (a % b)).2.2 * (((a / b : Nat) : Int) * (b : Int)) =
                         ((a / b : Nat) : Int) * (egcdNat b (a % b)).2.2 * (b : Int) := by
              rw [← Int.mul_assoc, Int.mul_comm (egcdNat b (a % b)).2.2]
            omega
      _ = ((egcdNat b (a % b)).1 : Int) := ih
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero ‹b ≠ 0›)

theorem egcdNat_dvd (a b : Nat) :
    (egcdNat a b).1 ∣ a ∧ (egcdNat a b).1 ∣ b := by
  unfold egcdNat
  split
  · next h => subst h; exact ⟨Nat.dvd_refl a, Nat.dvd_zero a⟩
  · next h =>
    have ⟨hd1, hd2⟩ := egcdNat_dvd b (a % b)
    dsimp only
    refine ⟨?_, hd1⟩
    have hdiv : b * (a / b) + a % b = a := Nat.div_add_mod a b
    have hsum : (egcdNat b (a % b)).1 ∣ b * (a / b) + a % b :=
      Nat.dvd_add (Nat.dvd_trans hd1 (Nat.dvd_mul_right b (a / b))) hd2
    rwa [hdiv] at hsum
termination_by b
decreasing_by exact Nat.mod_lt a (Nat.pos_of_ne_zero ‹b ≠ 0›)

theorem egcdNat_pos (a b : Nat) (h : a ≠ 0 ∨ b ≠ 0) : 0 < (egcdNat a b).1 := by
  have ⟨hd1, hd2⟩ := egcdNat_dvd a b
  cases h with
  | inl ha => exact Nat.pos_of_dvd_of_pos hd1 (Nat.pos_of_ne_zero ha)
  | inr hb => exact Nat.pos_of_dvd_of_pos hd2 (Nat.pos_of_ne_zero hb)

def egcdInt (a b : Int) : Int × Int × Int :=
  let res := egcdNat a.natAbs b.natAbs
  let sa : Int := if a < 0 then -1 else 1
  let sb : Int := if b < 0 then -1 else 1
  ((res.1 : Int), res.2.1 * sa, res.2.2 * sb)

private theorem sign_mul_self (x : Int) :
    (if x < 0 then (-1 : Int) else 1) * x = (x.natAbs : Int) := by
  split <;> omega

theorem egcdInt_bezout (a b : Int) :
    let res := egcdInt a b
    res.2.1 * a + res.2.2 * b = res.1 := by
  dsimp only [egcdInt]
  rw [Int.mul_assoc, sign_mul_self a, Int.mul_assoc, sign_mul_self b]
  exact egcdNat_bezout a.natAbs b.natAbs

theorem egcdInt_dvd (a b : Int) :
    (egcdInt a b).1 ∣ a ∧ (egcdInt a b).1 ∣ b := by
  dsimp only [egcdInt]
  have ⟨hd1, hd2⟩ := egcdNat_dvd a.natAbs b.natAbs
  have aux : ∀ (g : Nat) (x : Int), g ∣ x.natAbs → (g : Int) ∣ x := by
    intro g x ⟨k, hk⟩
    have h1 : (x.natAbs : Int) = (g : Int) * (k : Int) := by exact_mod_cast hk
    by_cases hx : x < 0
    · refine ⟨-(k : Int), ?_⟩
      have h2 : x = -(x.natAbs : Int) := by omega
      rw [h2, h1, Int.mul_neg]
    · refine ⟨(k : Int), ?_⟩
      have h2 : x = (x.natAbs : Int) := by omega
      rw [h2, h1]
  exact ⟨aux _ a hd1, aux _ b hd2⟩

theorem egcdInt_pos (a b : Int) (h : a ≠ 0 ∨ b ≠ 0) : 0 < (egcdInt a b).1 := by
  dsimp only [egcdInt]
  have hn : a.natAbs ≠ 0 ∨ b.natAbs ≠ 0 := by
    cases h with
    | inl ha => left; omega
    | inr hb => right; omega
  have hp := egcdNat_pos a.natAbs b.natAbs hn
  omega

/-- Elementary unimodular 2-column matrix `E` acting on distinct columns `p, j`:
    col `p` ← `s * col p + t * col j`, col `j` ← `-bp * col p + ap * col j`. -/
def elemMat (k : Nat) (p j : Fin k) (s t ap bp : Int) : Mat k k :=
  fun r c =>
    if r = p ∧ c = p then s
    else if r = j ∧ c = p then t
    else if r = p ∧ c = j then -bp
    else if r = j ∧ c = j then ap
    else if r = c then 1
    else 0

/-- Inverse of `elemMat`:
    row `p` ← `ap * row p + bp * row j`, row `j` ← `-t * row p + s * row j`. -/
def elemMatInv (k : Nat) (p j : Fin k) (s t ap bp : Int) : Mat k k :=
  fun r c =>
    if r = p ∧ c = p then ap
    else if r = p ∧ c = j then bp
    else if r = j ∧ c = p then -t
    else if r = j ∧ c = j then s
    else if r = c then 1
    else 0

theorem elemMat_mul_right {r k : Nat} (A : Mat r k) (p j : Fin k) (hpj : p ≠ j)
    (s t ap bp : Int) (row : Fin r) (col : Fin k) :
    matMul A (elemMat k p j s t ap bp) row col =
      if col = p then A row p * s + A row j * t
      else if col = j then A row p * (-bp) + A row j * ap
      else A row col := by
  simp only [matMul, elemMat]
  by_cases hcp : col = p
  · subst hcp
    simp only [↓reduceIte]
    rw [finSum_congr (g := fun m : Fin k => (if m = col then A row col * s else 0) +
                                           (if m = j then A row j * t else 0))]
    · rw [finSum_add, finSum_ite_eq, finSum_ite_eq]
    · intro m
      by_cases hm1 : m = col
      · subst hm1; simp [hpj]
      · by_cases hm2 : m = j
        · subst hm2; simp [hm1]
        · simp [hm1, hm2]
  · by_cases hcj : col = j
    · subst hcj
      have hjp : col ≠ p := fun h => hpj h.symm
      simp only [hjp, ↓reduceIte]
      rw [finSum_congr (g := fun m : Fin k => (if m = p then A row p * (-bp) else 0) +
                                             (if m = col then A row col * ap else 0))]
      · rw [finSum_add, finSum_ite_eq, finSum_ite_eq]
      · intro m
        by_cases hm1 : m = p
        · subst hm1; simp [hpj]
        · by_cases hm2 : m = col
          · subst hm2; simp [hm1]
          · simp [hm1, hm2]
    · simp only [hcp, hcj, ↓reduceIte]
      rw [finSum_congr (g := fun m : Fin k => if m = col then A row col else 0)]
      · exact finSum_ite_eq col (A row col)
      · intro m
        by_cases hmc : m = col
        · subst hmc; simp [hcp, hcj]
        · simp [hmc]

theorem elemMat_mul_inv {k : Nat} (p j : Fin k) (hpj : p ≠ j)
    (s t ap bp : Int) (hdet : s * ap + t * bp = 1) :
    matMul (elemMat k p j s t ap bp) (elemMatInv k p j s t ap bp) = matId k := by
  have hjp : j ≠ p := fun h => hpj h.symm
  have hinv_eq : elemMatInv k p j s t ap bp = elemMat k p j ap (-t) s (-bp) := by
    funext x y
    simp only [elemMatInv, elemMat]
    by_cases hxp : x = p <;> by_cases hxj : x = j <;>
      by_cases hyp : y = p <;> by_cases hyj : y = j <;>
      simp_all [Int.neg_neg]
  funext r c
  rw [hinv_eq, elemMat_mul_right _ p j hpj ap (-t) s (-bp)]
  simp only [elemMat, matId]
  by_cases hcp : c = p <;> by_cases hcj : c = j <;>
    by_cases hrp : r = p <;> by_cases hrj : r = j <;>
    simp_all
  · rw [Int.neg_mul_neg, Int.mul_comm bp t]; exact hdet
  · rw [Int.mul_neg, Int.mul_comm ap t]; omega
  · rw [Int.neg_mul, Int.mul_comm bp s]; omega
  · rw [Int.mul_comm ap s]; omega

theorem elemMatInv_mul {k : Nat} (p j : Fin k) (hpj : p ≠ j)
    (s t ap bp : Int) (hdet : s * ap + t * bp = 1) :
    matMul (elemMatInv k p j s t ap bp) (elemMat k p j s t ap bp) = matId k := by
  have hjp : j ≠ p := fun h => hpj h.symm
  funext r c
  rw [elemMat_mul_right _ p j hpj s t ap bp]
  simp only [elemMatInv, matId]
  by_cases hcp : c = p <;> by_cases hcj : c = j <;>
    by_cases hrp : r = p <;> by_cases hrj : r = j <;>
    simp_all
  · rw [Int.mul_comm ap s, Int.mul_comm bp t]; exact hdet
  · rw [Int.neg_mul, Int.mul_comm t s]; omega
  · rw [Int.mul_neg, Int.mul_comm ap bp]; omega
  · rw [Int.neg_mul_neg]; omega

/-! ## Section 3: Column-Echelon Reduction and Complete Integer Linear System Solver -/

structure ColState {r k : Nat} (M : Mat r k) where
  H : Mat r k
  U : Mat k k
  Uinv : Mat k k
  hMU : H = matMul M U
  hUUinv : matMul U Uinv = matId k
  hUinvU : matMul Uinv U = matId k

def ColState.init {r k : Nat} (M : Mat r k) : ColState M where
  H := M
  U := matId k
  Uinv := matId k
  hMU := (matMul_id_right M).symm
  hUUinv := matMul_id_right (matId k)
  hUinvU := matMul_id_right (matId k)

def applyElem2 {r k : Nat} {M : Mat r k} (st : ColState M) (p j : Fin k) (hpj : p ≠ j)
    (s t ap bp : Int) (hdet : s * ap + t * bp = 1) : ColState M where
  H := matMul st.H (elemMat k p j s t ap bp)
  U := matMul st.U (elemMat k p j s t ap bp)
  Uinv := matMul (elemMatInv k p j s t ap bp) st.Uinv
  hMU := by rw [st.hMU, matMul_assoc]
  hUUinv := by
    rw [matMul_assoc, ← matMul_assoc (elemMat k p j s t ap bp),
        elemMat_mul_inv p j hpj s t ap bp hdet, matMul_id_left, st.hUUinv]
  hUinvU := by
    rw [matMul_assoc, ← matMul_assoc st.Uinv, st.hUinvU, matMul_id_left,
        elemMatInv_mul p j hpj s t ap bp hdet]

private theorem int_mul_ediv_of_dvd {g x : Int} (hg : g ≠ 0) (hd : g ∣ x) :
    g * (x / g) = x := by
  rcases hd with ⟨q, rfl⟩
  rw [Int.mul_ediv_cancel_left q hg]

private theorem bezout_coprime_one {a b g s t : Int} (hg : 0 < g)
    (hbez : s * a + t * b = g) (ha : g ∣ a) (hb : g ∣ b) :
    s * (a / g) + t * (b / g) = 1 := by
  have hgne : g ≠ 0 := by omega
  have h1 : g * (a / g) = a := int_mul_ediv_of_dvd hgne ha
  have h2 : g * (b / g) = b := int_mul_ediv_of_dvd hgne hb
  have hmul : g * (s * (a / g) + t * (b / g)) = g * 1 := by
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm g s, Int.mul_assoc, h1,
        ← Int.mul_assoc, Int.mul_comm g t, Int.mul_assoc, h2, hbez, Int.mul_one]
  exact Int.eq_of_mul_eq_mul_left hgne hmul

def eliminateEntry {r k : Nat} {M : Mat r k} (st : ColState M)
    (i : Fin r) (p j : Fin k) (hpj : p ≠ j) : ColState M :=
  if hb : st.H i j = 0 then
    st
  else
    let a := st.H i p
    let b := st.H i j
    let res := egcdInt a b
    let g := res.1
    let s := res.2.1
    let t := res.2.2
    let ap := a / g
    let bp := b / g
    have hg : 0 < g := egcdInt_pos a b (Or.inr hb)
    have hbez : s * a + t * b = g := egcdInt_bezout a b
    have hd : g ∣ a ∧ g ∣ b := egcdInt_dvd a b
    have hdet : s * ap + t * bp = 1 := bezout_coprime_one hg hbez hd.1 hd.2
    applyElem2 st p j hpj s t ap bp hdet

theorem eliminateEntry_zero {r k : Nat} {M : Mat r k} (st : ColState M)
    (i : Fin r) (p j : Fin k) (hpj : p ≠ j) :
    (eliminateEntry st i p j hpj).H i j = 0 := by
  unfold eliminateEntry
  split
  · next hb => exact hb
  · next hb =>
    dsimp only [applyElem2]
    rw [elemMat_mul_right _ p j hpj]
    have hjp : j ≠ p := fun h => hpj h.symm
    simp only [hjp, ↓reduceIte]
    have hg : 0 < (egcdInt (st.H i p) (st.H i j)).1 := egcdInt_pos _ _ (Or.inr hb)
    have hgne : (egcdInt (st.H i p) (st.H i j)).1 ≠ 0 := by omega
    have ⟨hda, hdb⟩ := egcdInt_dvd (st.H i p) (st.H i j)
    have h1 := int_mul_ediv_of_dvd hgne hda
    have h2 := int_mul_ediv_of_dvd hgne hdb
    have haux : ∀ (g a b ap bp : Int), g * ap = a → g * bp = b → a * -bp + b * ap = 0 := by
      intro g a b ap bp ha hb'
      rw [← ha, ← hb', Int.mul_neg, Int.mul_assoc, Int.mul_assoc, Int.mul_comm bp ap]
      omega
    exact haux _ _ _ _ _ h1 h2

theorem eliminateEntry_other_col {r k : Nat} {M : Mat r k} (st : ColState M)
    (i : Fin r) (p j : Fin k) (hpj : p ≠ j) (row : Fin r) (c : Fin k)
    (hcp : c ≠ p) (hcj : c ≠ j) :
    (eliminateEntry st i p j hpj).H row c = st.H row c := by
  unfold eliminateEntry
  split
  · rfl
  · dsimp only [applyElem2]
    rw [elemMat_mul_right _ p j hpj]
    simp [hcp, hcj]

theorem eliminateEntry_preserve_zero_row {r k : Nat} {M : Mat r k} (st : ColState M)
    (i : Fin r) (p j : Fin k) (hpj : p ≠ j) (row : Fin r)
    (h0p : st.H row p = 0) (h0j : st.H row j = 0) (c : Fin k) :
    (eliminateEntry st i p j hpj).H row c = st.H row c := by
  by_cases hcp : c = p
  · subst hcp
    unfold eliminateEntry
    split
    · rfl
    · dsimp only [applyElem2]
      rw [elemMat_mul_right _ c j hpj]
      simp [h0p, h0j]
  · by_cases hcj : c = j
    · subst hcj
      unfold eliminateEntry
      split
      · rfl
      · dsimp only [applyElem2]
        rw [elemMat_mul_right _ p c hpj]
        simp [hcp, h0p, h0j]
    · exact eliminateEntry_other_col st i p j hpj row c hcp hcj

def reduceRowFrom {r k : Nat} {M : Mat r k} (i : Fin r) (p : Fin k) (st : ColState M) :
    Nat → ColState M
  | 0 => st
  | m + 1 =>
    let st1 := reduceRowFrom i p st m
    if h : p.val < m ∧ m < k then
      have hpj : p ≠ ⟨m, h.2⟩ := fun heq => by
        have hv := congrArg Fin.val heq; simp at hv; omega
      eliminateEntry st1 i p ⟨m, h.2⟩ hpj
    else
      st1

theorem reduceRowFrom_zero {r k : Nat} {M : Mat r k} (i : Fin r) (p : Fin k)
    (st : ColState M) (m : Nat) :
    ∀ c : Fin k, p.val < c.val → c.val < m → (reduceRowFrom i p st m).H i c = 0 := by
  induction m with
  | zero => intro c _ hlt; omega
  | succ m ih =>
    intro c hpc hcm
    unfold reduceRowFrom
    dsimp only
    split
    · next h =>
      by_cases hcm' : c.val = m
      · have hceq : c = ⟨m, h.2⟩ := Fin.ext hcm'
        rw [hceq]
        exact eliminateEntry_zero _ i p ⟨m, h.2⟩ _
      · have hcp : c ≠ p := fun heq => by rw [heq] at hpc; omega
        have hcj : c ≠ ⟨m, h.2⟩ := fun heq => hcm' (congrArg Fin.val heq)
        rw [eliminateEntry_other_col _ i p ⟨m, h.2⟩ _ i c hcp hcj]
        exact ih c hpc (by omega)
    · next h =>
      have hlt : c.val < m := by
        have hlt_k : c.val < k := c.isLt
        by_cases hcm' : c.val = m
        · exfalso; exact h ⟨by omega, by omega⟩
        · omega
      exact ih c hpc hlt

theorem reduceRowFrom_preserve_row {r k : Nat} {M : Mat r k} (i : Fin r) (p : Fin k)
    (st : ColState M) (m : Nat) (row : Fin r)
    (hrow : ∀ c : Fin k, p.val ≤ c.val → st.H row c = 0) :
    ∀ c : Fin k, (reduceRowFrom i p st m).H row c = st.H row c := by
  induction m with
  | zero => intro c; rfl
  | succ m ih =>
    intro c
    unfold reduceRowFrom
    dsimp only
    split
    · next h =>
      have h0p : (reduceRowFrom i p st m).H row p = 0 := by
        rw [ih p]; exact hrow p (Nat.le_refl _)
      have h0j : (reduceRowFrom i p st m).H row ⟨m, h.2⟩ = 0 := by
        rw [ih ⟨m, h.2⟩]; exact hrow ⟨m, h.2⟩ (by simp; omega)
      rw [eliminateEntry_preserve_zero_row _ i p ⟨m, h.2⟩ _ row h0p h0j c]
      exact ih c
    · exact ih c

structure ColEchelonState {r k : Nat} (M : Mat r k) (m : Nat) (hm : m ≤ r) where
  st : ColState M
  pivCount : Fin (m + 1) → Nat
  pivots : Fin m → Option (Fin k)
  hpiv0 : pivCount ⟨0, Nat.zero_lt_succ m⟩ = 0
  hpivBound : ∀ idx : Fin (m + 1), pivCount idx ≤ k
  hpivMono : ∀ (i : Fin m),
    match pivots i with
    | none =>
        pivCount ⟨i.val + 1, by omega⟩ = pivCount ⟨i.val, by omega⟩ ∧
        ∀ c : Fin k, pivCount ⟨i.val, by omega⟩ ≤ c.val → st.H ⟨i.val, by omega⟩ c = 0
    | some col =>
        col.val = pivCount ⟨i.val, by omega⟩ ∧
        pivCount ⟨i.val + 1, by omega⟩ = pivCount ⟨i.val, by omega⟩ + 1 ∧
        st.H ⟨i.val, by omega⟩ col ≠ 0 ∧
        ∀ c : Fin k, pivCount ⟨i.val, by omega⟩ < c.val → st.H ⟨i.val, by omega⟩ c = 0

private theorem pivCount_mono_le {r k m : Nat} {M : Mat r k} {hm : m ≤ r}
    (es : ColEchelonState M m hm) :
    ∀ (a b : Nat) (ha : a ≤ m) (hb : b ≤ m), a ≤ b →
      es.pivCount ⟨a, by omega⟩ ≤ es.pivCount ⟨b, by omega⟩ := by
  intro a b ha hb hab
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; exact Nat.le_refl _
  | succ b ih =>
    by_cases hle : a ≤ b
    · have h1 := ih (by omega) hle
      have hstep := es.hpivMono ⟨b, by omega⟩
      cases hp : es.pivots ⟨b, by omega⟩ with
      | none =>
        rw [hp] at hstep
        have heq := hstep.1
        dsimp only at heq
        omega
      | some col =>
        rw [hp] at hstep
        have heq := hstep.2.1
        dsimp only at heq
        omega
    · have haeq : a = b + 1 := by omega
      subst haeq; exact Nat.le_refl _

def colEchelonStep {r k m : Nat} {M : Mat r k} (hm : m + 1 ≤ r)
    (prev : ColEchelonState M m (by omega)) : ColEchelonState M (m + 1) hm :=
  let p := prev.pivCount ⟨m, by omega⟩
  let row : Fin r := ⟨m, by omega⟩
  if hp : p < k then
    let pFin : Fin k := ⟨p, hp⟩
    let st' := reduceRowFrom row pFin prev.st k
    have hpres : ∀ (i : Fin m) (c : Fin k), st'.H ⟨i.val, by omega⟩ c = prev.st.H ⟨i.val, by omega⟩ c := by
      intro i c
      apply reduceRowFrom_preserve_row row pFin prev.st k ⟨i.val, by omega⟩
      intro c' hc'
      have hc'p : p ≤ c'.val := hc'
      have hstep := prev.hpivMono i
      have hle : prev.pivCount ⟨i.val + 1, by omega⟩ ≤ p :=
        pivCount_mono_le prev (i.val + 1) m (by omega) (Nat.le_refl m) (by omega)
      cases hpi : prev.pivots i with
      | none =>
        rw [hpi] at hstep
        have heq := hstep.1
        exact hstep.2 c' (by omega)
      | some col =>
        rw [hpi] at hstep
        have heq := hstep.2.1
        exact hstep.2.2.2 c' (by omega)
    if hz : st'.H row pFin = 0 then
      { st := st'
        pivCount := fun idx =>
          if hidx : idx.val ≤ m then prev.pivCount ⟨idx.val, by omega⟩ else p
        pivots := fun i =>
          if hi : i.val < m then prev.pivots ⟨i.val, hi⟩ else none
        hpiv0 := by
          have h0 : (0 : Nat) ≤ m := Nat.zero_le m
          simp only [h0, ↓reduceDIte]
          exact prev.hpiv0
        hpivBound := fun idx => by
          by_cases hidx : idx.val ≤ m
          · simp only [hidx, ↓reduceDIte]; exact prev.hpivBound _
          · simp only [hidx, ↓reduceDIte]; omega
        hpivMono := fun i => by
          by_cases hi : i.val < m
          · have hi1 : i.val + 1 ≤ m := by omega
            have hi0 : i.val ≤ m := by omega
            simp only [hi, hi1, hi0, ↓reduceDIte]
            have hstep := prev.hpivMono ⟨i.val, hi⟩
            cases hpi : prev.pivots ⟨i.val, hi⟩ with
            | none =>
              rw [hpi] at hstep
              refine ⟨hstep.1, fun c hc => ?_⟩
              rw [hpres ⟨i.val, hi⟩ c]
              exact hstep.2 c hc
            | some col =>
              rw [hpi] at hstep
              refine ⟨hstep.1, hstep.2.1, ?_, fun c hc => ?_⟩
              · rw [hpres ⟨i.val, hi⟩ col]; exact hstep.2.2.1
              · rw [hpres ⟨i.val, hi⟩ c]; exact hstep.2.2.2 c hc
          · have him : i.val = m := by omega
            have hnotle : ¬ (i.val + 1 ≤ m) := by omega
            have hle : i.val ≤ m := by omega
            simp only [hi, hnotle, hle, ↓reduceDIte]
            refine ⟨by simp [p, him], fun c hc => ?_⟩
            have hceq : prev.pivCount ⟨i.val, by omega⟩ = p := by simp [p, him]
            rw [hceq] at hc
            by_cases hcp : c.val = p
            · have : c = pFin := Fin.ext hcp
              rw [this]
              have hroweq : (⟨i.val, by omega⟩ : Fin r) = row := Fin.ext him
              rw [hroweq]; exact hz
            · have hroweq : (⟨i.val, by omega⟩ : Fin r) = row := Fin.ext him
              rw [hroweq]
              exact reduceRowFrom_zero row pFin prev.st k c (by simp [pFin]; omega) c.isLt }
    else
      { st := st'
        pivCount := fun idx =>
          if hidx : idx.val ≤ m then prev.pivCount ⟨idx.val, by omega⟩ else p + 1
        pivots := fun i =>
          if hi : i.val < m then prev.pivots ⟨i.val, hi⟩ else some pFin
        hpiv0 := by
          have h0 : (0 : Nat) ≤ m := Nat.zero_le m
          simp only [h0, ↓reduceDIte]
          exact prev.hpiv0
        hpivBound := fun idx => by
          by_cases hidx : idx.val ≤ m
          · simp only [hidx, ↓reduceDIte]; exact prev.hpivBound _
          · simp only [hidx, ↓reduceDIte]; omega
        hpivMono := fun i => by
          by_cases hi : i.val < m
          · have hi1 : i.val + 1 ≤ m := by omega
            have hi0 : i.val ≤ m := by omega
            simp only [hi, hi1, hi0, ↓reduceDIte]
            have hstep := prev.hpivMono ⟨i.val, hi⟩
            cases hpi : prev.pivots ⟨i.val, hi⟩ with
            | none =>
              rw [hpi] at hstep
              refine ⟨hstep.1, fun c hc => ?_⟩
              rw [hpres ⟨i.val, hi⟩ c]
              exact hstep.2 c hc
            | some col =>
              rw [hpi] at hstep
              refine ⟨hstep.1, hstep.2.1, ?_, fun c hc => ?_⟩
              · rw [hpres ⟨i.val, hi⟩ col]; exact hstep.2.2.1
              · rw [hpres ⟨i.val, hi⟩ c]; exact hstep.2.2.2 c hc
          · have him : i.val = m := by omega
            have hnotle : ¬ (i.val + 1 ≤ m) := by omega
            have hle : i.val ≤ m := by omega
            simp only [hi, hnotle, hle, ↓reduceDIte]
            have hceq : prev.pivCount ⟨i.val, by omega⟩ = p := by simp [p, him]
            have hroweq : (⟨i.val, by omega⟩ : Fin r) = row := Fin.ext him
            refine ⟨by simp [pFin, hceq], by omega, ?_, fun c hc => ?_⟩
            · rw [hroweq]; exact hz
            · rw [hroweq]
              exact reduceRowFrom_zero row pFin prev.st k c (by simp [pFin]; omega) c.isLt }
  else
    have hpk : p = k := by
      have := prev.hpivBound ⟨m, by omega⟩; omega
    { st := prev.st
      pivCount := fun idx =>
        if hidx : idx.val ≤ m then prev.pivCount ⟨idx.val, by omega⟩ else p
      pivots := fun i =>
        if hi : i.val < m then prev.pivots ⟨i.val, hi⟩ else none
      hpiv0 := by
        have h0 : (0 : Nat) ≤ m := Nat.zero_le m
        simp only [h0, ↓reduceDIte]
        exact prev.hpiv0
      hpivBound := fun idx => by
        by_cases hidx : idx.val ≤ m
        · simp only [hidx, ↓reduceDIte]; exact prev.hpivBound _
        · simp only [hidx, ↓reduceDIte]; omega
      hpivMono := fun i => by
        by_cases hi : i.val < m
        · have hi1 : i.val + 1 ≤ m := by omega
          have hi0 : i.val ≤ m := by omega
          simp only [hi, hi1, hi0, ↓reduceDIte]
          exact prev.hpivMono ⟨i.val, hi⟩
        · have him : i.val = m := by omega
          have hnotle : ¬ (i.val + 1 ≤ m) := by omega
          have hle : i.val ≤ m := by omega
          simp only [hi, hnotle, hle, ↓reduceDIte]
          refine ⟨by simp [p, him], fun c hc => ?_⟩
          have hceq : prev.pivCount ⟨i.val, by omega⟩ = p := by simp [p, him]
          omega }

def colEchelonAux {r k : Nat} (M : Mat r k) : (m : Nat) → (hm : m ≤ r) → ColEchelonState M m hm
  | 0, _ =>
    { st := ColState.init M
      pivCount := fun _ => 0
      pivots := fun i => Fin.elim0 i
      hpiv0 := rfl
      hpivBound := fun _ => Nat.zero_le k
      hpivMono := fun i => Fin.elim0 i }
  | m + 1, hm => colEchelonStep hm (colEchelonAux M m (by omega))

def colEchelon {r k : Nat} (M : Mat r k) : ColEchelonState M r (Nat.le_refl r) :=
  colEchelonAux M r (Nat.le_refl r)

/-! ### Forward-Substitution Solver and Complete Soundness/Completeness -/

def solveEchelonAux {r k : Nat} {M : Mat r k} (es : ColEchelonState M r (Nat.le_refl r))
    (b : Vec r) : (m : Nat) → m ≤ r → Option (Vec k)
  | 0, _ => some (vecZero k)
  | m + 1, hm =>
    match solveEchelonAux es b m (by omega) with
    | none => none
    | some y =>
      let row : Fin r := ⟨m, by omega⟩
      let pi := es.pivCount ⟨m, by omega⟩
      let s := finSum (fun c : Fin k => if c.val < pi then es.st.H row c * y c else 0)
      match es.pivots row with
      | none =>
        if s = b row then some y else none
      | some col =>
        let rem := b row - s
        let d := es.st.H row col
        if rem % d = 0 then
          some (fun c => if c = col then rem / d else y c)
        else
          none

private theorem matVec_row_split_none {r k : Nat} (H : Mat r k) (y : Vec k)
    (row : Fin r) (pi : Nat) (hzero : ∀ c : Fin k, pi ≤ c.val → H row c = 0) :
    matVec H y row = finSum (fun c : Fin k => if c.val < pi then H row c * y c else 0) := by
  simp only [matVec]
  apply finSum_congr
  intro c
  by_cases hc : c.val < pi
  · rw [ite_eq_left hc]
  · rw [ite_eq_right hc, hzero c (by omega), Int.zero_mul]

private theorem matVec_row_split_some {r k : Nat} (H : Mat r k) (y : Vec k)
    (row : Fin r) (col : Fin k) (pi : Nat) (hcol : col.val = pi)
    (hzero : ∀ c : Fin k, pi < c.val → H row c = 0) :
    matVec H y row =
      finSum (fun c : Fin k => if c.val < pi then H row c * y c else 0) +
      H row col * y col := by
  simp only [matVec]
  have hsplit : finSum (fun c : Fin k => H row c * y c) =
      finSum (fun c : Fin k =>
        (if c.val < pi then H row c * y c else 0) +
        (if c = col then H row col * y col else 0)) := by
    apply finSum_congr
    intro c
    by_cases hlt : c.val < pi
    · have hne : c ≠ col := fun heq => by rw [heq, hcol] at hlt; omega
      simp [hlt, hne]
    · by_cases heq : c = col
      · subst heq
        have hnotlt : ¬ (c.val < pi) := by omega
        simp [hnotlt]
      · have hgt : pi < c.val := by
          have : c.val ≠ pi := fun hv => heq (Fin.ext (hv.trans hcol.symm))
          omega
        simp [hlt, heq, hzero c hgt]
  rw [hsplit, finSum_add, finSum_ite_eq]

private theorem solveEchelonAux_spec {r k : Nat} {M : Mat r k}
    (es : ColEchelonState M r (Nat.le_refl r)) (b : Vec r) (m : Nat) (hm : m ≤ r) :
    match solveEchelonAux es b m hm with
    | none => ¬ ∃ y : Vec k, ∀ i : Fin r, i.val < m → matVec es.st.H y i = b i
    | some y₀ =>
        (∀ c : Fin k, es.pivCount ⟨m, by omega⟩ ≤ c.val → y₀ c = 0) ∧
        (∀ y : Vec k,
          (∀ i : Fin r, i.val < m → matVec es.st.H y i = b i) ↔
          (∀ c : Fin k, c.val < es.pivCount ⟨m, by omega⟩ → y c = y₀ c)) := by
  induction m with
  | zero =>
    simp only [solveEchelonAux]
    refine ⟨fun _ _ => rfl, fun y => ?_⟩
    constructor
    · intro _ c hc; rw [es.hpiv0] at hc; omega
    · intro _ i hi; omega
  | succ m ih =>
    have ih' := ih (by omega)
    unfold solveEchelonAux
    cases hprev : solveEchelonAux es b m (by omega) with
    | none =>
      rw [hprev] at ih'
      dsimp only
      intro ⟨y, hy⟩
      exact ih' ⟨y, fun i hi => hy i (by omega)⟩
    | some yPrev =>
      rw [hprev] at ih'
      rcases ih' with ⟨hy0, hiff⟩
      dsimp only
      let row : Fin r := ⟨m, by omega⟩
      let pi := es.pivCount ⟨m, by omega⟩
      have hmono := es.hpivMono row
      cases hpiv : es.pivots row with
      | none =>
        rw [hpiv] at hmono
        rcases hmono with ⟨hpivEq, hzero⟩
        dsimp only [row] at hpivEq
        dsimp only
        by_cases hs : finSum (fun c : Fin k => if c.val < pi then es.st.H row c * yPrev c else 0) = b row
        · rw [ite_eq_left hs]
          dsimp only
          refine ⟨fun c hc => hy0 c (by omega), fun y => ?_⟩
          constructor
          · intro hy c hc
            have hlt : c.val < pi := by omega
            exact (hiff y).mp (fun i hi => hy i (by omega)) c hlt
          · intro hy i hi
            by_cases him : i.val < m
            · exact (hiff y).mpr (fun c hc => hy c (by omega)) i him
            · have hieq : i = row := Fin.ext (by simp [row]; omega)
              rw [hieq, matVec_row_split_none es.st.H y row pi hzero]
              rw [finSum_congr (g := fun c : Fin k => if c.val < pi then es.st.H row c * yPrev c else 0)]
              · exact hs
              · intro c
                by_cases hc : c.val < pi
                · rw [ite_eq_left hc, ite_eq_left hc, hy c (by omega)]
                · rw [ite_eq_right hc, ite_eq_right hc]
        · rw [ite_eq_right hs]
          dsimp only
          intro ⟨y, hy⟩
          have hagree := (hiff y).mp (fun i hi => hy i (by omega))
          have hrow := hy row (by simp [row])
          rw [matVec_row_split_none es.st.H y row pi hzero] at hrow
          have hsumEq : finSum (fun c : Fin k => if c.val < pi then es.st.H row c * y c else 0) =
              finSum (fun c : Fin k => if c.val < pi then es.st.H row c * yPrev c else 0) := by
            apply finSum_congr
            intro c
            by_cases hc : c.val < pi
            · rw [ite_eq_left hc, ite_eq_left hc, hagree c hc]
            · rw [ite_eq_right hc, ite_eq_right hc]
          rw [hsumEq] at hrow
          exact hs hrow
      | some col =>
        rw [hpiv] at hmono
        rcases hmono with ⟨hcolVal, hpivEq, hdne, hzero⟩
        dsimp only [row] at hcolVal hpivEq
        dsimp only
        let s := finSum (fun c : Fin k => if c.val < pi then es.st.H row c * yPrev c else 0)
        let rem := b row - s
        let d := es.st.H row col
        by_cases hmod : rem % d = 0
        · rw [ite_eq_left hmod]
          dsimp only
          have hdvd : d * (rem / d) = rem := by
            have h1 := Int.emod_add_mul_ediv rem d
            rw [hmod, Int.zero_add] at h1
            exact h1
          refine ⟨fun c hc => ?_, fun y => ?_⟩
          · have hne : c ≠ col := fun heq => by rw [heq, hcolVal] at hc; omega
            simp only [hne, ↓reduceIte]
            exact hy0 c (by omega)
          · constructor
            · intro hy c hc
              have hagree := (hiff y).mp (fun i hi => hy i (by omega))
              by_cases hlt : c.val < pi
              · have hne : c ≠ col := fun heq => by rw [heq, hcolVal] at hlt; omega
                simp only [hne, ↓reduceIte]
                exact hagree c hlt
              · have hceq : c = col := Fin.ext (by omega)
                rw [hceq]
                simp only [↓reduceIte]
                have hrow := hy row (by simp [row])
                rw [matVec_row_split_some es.st.H y row col pi hcolVal hzero] at hrow
                have hsumEq : finSum (fun c : Fin k => if c.val < pi then es.st.H row c * y c else 0) = s := by
                  apply finSum_congr
                  intro c'
                  by_cases hc' : c'.val < pi
                  · rw [ite_eq_left hc', ite_eq_left hc', hagree c' hc']
                  · rw [ite_eq_right hc', ite_eq_right hc']
                rw [hsumEq] at hrow
                have hmul : d * y col = d * (rem / d) := by
                  rw [hdvd]; dsimp only [rem, d]; omega
                exact Int.eq_of_mul_eq_mul_left hdne hmul
            · intro hy i hi
              by_cases him : i.val < m
              · apply (hiff y).mpr _ i him
                intro c hc
                have h1 := hy c (by omega)
                have hne : c ≠ col := fun heq => by rw [heq, hcolVal] at hc; omega
                simp only [hne, ↓reduceIte] at h1
                exact h1
              · have hieq : i = row := Fin.ext (by simp [row]; omega)
                rw [hieq, matVec_row_split_some es.st.H y row col pi hcolVal hzero]
                have hsumEq : finSum (fun c : Fin k => if c.val < pi then es.st.H row c * y c else 0) = s := by
                  apply finSum_congr
                  intro c'
                  by_cases hc' : c'.val < pi
                  · have h1 := hy c' (by omega)
                    have hne : c' ≠ col := fun heq => by rw [heq, hcolVal] at hc'; omega
                    simp only [hne, ↓reduceIte] at h1
                    rw [ite_eq_left hc', ite_eq_left hc', h1]
                  · rw [ite_eq_right hc', ite_eq_right hc']
                have hycol : y col = rem / d := by
                  have h1 := hy col (by omega)
                  simp only [↓reduceIte] at h1
                  exact h1
                rw [hsumEq, hycol]
                change s + d * (rem / d) = b row
                rw [hdvd]
                dsimp only [rem]
                omega
        · rw [ite_eq_right hmod]
          dsimp only
          intro ⟨y, hy⟩
          have hagree := (hiff y).mp (fun i hi => hy i (by omega))
          have hrow := hy row (by simp [row])
          rw [matVec_row_split_some es.st.H y row col pi hcolVal hzero] at hrow
          have hsumEq : finSum (fun c : Fin k => if c.val < pi then es.st.H row c * y c else 0) = s := by
            apply finSum_congr
            intro c'
            by_cases hc' : c'.val < pi
            · rw [ite_eq_left hc', ite_eq_left hc', hagree c' hc']
            · rw [ite_eq_right hc', ite_eq_right hc']
          rw [hsumEq] at hrow
          have hmul : d * y col = rem := by dsimp only [rem, d]; omega
          have hmod0 : rem % d = 0 := by
            rw [← hmul, Int.mul_emod_right]
          exact hmod hmod0

/-! ### Complete Integer Linear System Solution Structure and Theorem -/

structure IntLinearSolution (k : Nat) where
  nullity : Nat
  particular : Vec k
  basis : Fin nullity → Vec k

def evalIntSolution {k : Nat} (sol : IntLinearSolution k) (t : Fin sol.nullity → Int) : Vec k :=
  fun row => sol.particular row + finSum (fun j => t j * sol.basis j row)

def solveIntSystemFrom {r k : Nat} {M : Mat r k} (es : ColEchelonState M r (Nat.le_refl r))
    (b : Vec r) : Option (IntLinearSolution k) :=
  match solveEchelonAux es b r (Nat.le_refl r) with
  | none => none
  | some y₀ =>
    let p := es.pivCount ⟨r, Nat.lt_succ_self r⟩
    have hp : p ≤ k := es.hpivBound ⟨r, Nat.lt_succ_self r⟩
    let d := k - p
    let x₀ := matVec es.st.U y₀
    let basis : Fin d → Vec k := fun j row => es.st.U row ⟨p + j.val, by omega⟩
    some { nullity := d, particular := x₀, basis := basis }

def solveIntSystem {r k : Nat} (M : Mat r k) (b : Vec r) : Option (IntLinearSolution k) :=
  solveIntSystemFrom (colEchelon M) b

theorem solveIntSystem_none_iff {r k : Nat} (M : Mat r k) (b : Vec r) :
    solveIntSystem M b = none ↔ ¬ ∃ x : Vec k, matVec M x = b := by
  unfold solveIntSystem solveIntSystemFrom
  let es := colEchelon M
  have hspec := solveEchelonAux_spec es b r (Nat.le_refl r)
  dsimp only
  cases hsol : solveEchelonAux es b r (Nat.le_refl r) with
  | none =>
    rw [hsol] at hspec
    simp only [true_iff]
    intro ⟨x, hx⟩
    apply hspec
    refine ⟨matVec es.st.Uinv x, fun i _ => ?_⟩
    have h1 : matVec es.st.H (matVec es.st.Uinv x) = b := by
      rw [es.st.hMU, matVec_matMul, ← matVec_matMul es.st.U, es.st.hUUinv, matVec_id, hx]
    exact congrFun h1 i
  | some y₀ =>
    rw [hsol] at hspec
    simp only [reduceCtorEq, false_iff, Classical.not_not]
    refine ⟨matVec es.st.U y₀, ?_⟩
    funext i
    have h1 : matVec M (matVec es.st.U y₀) = matVec es.st.H y₀ := by
      rw [es.st.hMU, matVec_matMul]
    rw [h1]
    exact (hspec.2 y₀).mpr (fun _ _ => rfl) i i.isLt

private theorem solveIntSystemFrom_some_spec {r k : Nat} {M : Mat r k}
    (es : ColEchelonState M r (Nat.le_refl r)) (b : Vec r)
    (sol : IntLinearSolution k) (hsol : solveIntSystemFrom es b = some sol) :
    (matVec M sol.particular = b) ∧
    (∀ j : Fin sol.nullity, matVec M (sol.basis j) = vecZero r) ∧
    (∀ x : Vec k, matVec M x = b ↔ ∃ t : Fin sol.nullity → Int, x = evalIntSolution sol t) ∧
    (∀ t₁ t₂ : Fin sol.nullity → Int, evalIntSolution sol t₁ = evalIntSolution sol t₂ → t₁ = t₂) := by
  unfold solveIntSystemFrom at hsol
  have hspec := solveEchelonAux_spec es b r (Nat.le_refl r)
  cases haux : solveEchelonAux es b r (Nat.le_refl r) with
  | none => rw [haux] at hsol; simp at hsol
  | some y₀ =>
    rw [haux] at hsol hspec
    dsimp only at hsol
    injection hsol with hsoleq
    subst hsoleq
    dsimp only
    rcases hspec with ⟨hy0zero, hiff⟩
    let p := es.pivCount ⟨r, Nat.lt_succ_self r⟩
    have hp : p ≤ k := es.hpivBound ⟨r, Nat.lt_succ_self r⟩
    have hpart : matVec M (matVec es.st.U y₀) = b := by
      funext i
      rw [← matVec_matMul, ← es.st.hMU]
      exact (hiff y₀).mpr (fun _ _ => rfl) i i.isLt
    have hLift : ∀ (t : Fin (k - p) → Int),
        evalIntSolution
          { nullity := k - p
            particular := matVec es.st.U y₀
            basis := fun j row => es.st.U row ⟨p + j.val, by omega⟩ } t =
        matVec es.st.U (fun c => if h : c.val < p then y₀ c else t ⟨c.val - p, by omega⟩) := by
      intro t
      funext row
      simp only [evalIntSolution, matVec]
      have hsplit : finSum (fun c : Fin k => es.st.U row c * (if h : c.val < p then y₀ c else t ⟨c.val - p, by omega⟩)) =
          finSum (fun c : Fin k => if c.val < p then es.st.U row c * y₀ c else 0) +
          finSum (fun c : Fin k => if h : p ≤ c.val then es.st.U row c * t ⟨c.val - p, by omega⟩ else 0) := by
        rw [← finSum_add]
        apply finSum_congr
        intro c
        by_cases hc : c.val < p
        · have hge : ¬ (p ≤ c.val) := by omega
          simp [hc, hge]
        · have hge : p ≤ c.val := by omega
          simp [hc, hge]
      rw [hsplit]
      have h1 : finSum (fun c : Fin k => es.st.U row c * y₀ c) =
          finSum (fun c : Fin k => if c.val < p then es.st.U row c * y₀ c else 0) := by
        apply finSum_congr
        intro c
        by_cases hc : c.val < p
        · rw [ite_eq_left hc]
        · rw [ite_eq_right hc, hy0zero c (by omega), Int.mul_zero]
      have h2 : finSum (fun j : Fin (k - p) => t j * es.st.U row ⟨p + j.val, by omega⟩) =
          finSum (fun c : Fin k => if h : p ≤ c.val then es.st.U row c * t ⟨c.val - p, by omega⟩ else 0) := by
        -- Prove via double sum over j and c with Kronecker delta
        have hstep1 : finSum (fun c : Fin k => if h : p ≤ c.val then es.st.U row c * t ⟨c.val - p, by omega⟩ else 0) =
            finSum (fun c : Fin k => finSum (fun j : Fin (k - p) =>
              if c = ⟨p + j.val, by omega⟩ then t j * es.st.U row ⟨p + j.val, by omega⟩ else 0)) := by
          apply finSum_congr
          intro c
          by_cases hge : p ≤ c.val
          · simp only [hge, ↓reduceDIte]
            let j₀ : Fin (k - p) := ⟨c.val - p, by omega⟩
            rw [finSum_congr (g := fun j : Fin (k - p) => if j = j₀ then es.st.U row c * t j₀ else 0)]
            · exact (finSum_ite_eq j₀ (es.st.U row c * t j₀)).symm
            · intro j
              have hiffj : c = ⟨p + j.val, by omega⟩ ↔ j = j₀ := by
                constructor
                · intro heq; apply Fin.ext; have hv := congrArg Fin.val heq; simp [j₀] at hv ⊢; omega
                · intro heq; apply Fin.ext; have hv := congrArg Fin.val heq; simp [j₀] at hv ⊢; omega
              by_cases hj : j = j₀
              · have hc' : c = ⟨p + j.val, by omega⟩ := hiffj.mpr hj
                rw [ite_eq_left hc', ite_eq_left hj, ← hc', hj, Int.mul_comm]
              · have hc' : c ≠ ⟨p + j.val, by omega⟩ := fun h' => hj (hiffj.mp h')
                rw [ite_eq_right hc', ite_eq_right hj]
          · simp only [hge, ↓reduceDIte]
            symm
            apply finSum_eq_zero_of_all_zero
            intro j
            have hne : c ≠ ⟨p + j.val, by omega⟩ := fun heq => by
              have hv := congrArg Fin.val heq; simp at hv; omega
            simp [hne]
        rw [hstep1, finSum_comm]
        symm
        apply finSum_congr
        intro j
        exact finSum_ite_eq ⟨p + j.val, by omega⟩ (t j * es.st.U row ⟨p + j.val, by omega⟩)
      rw [h1, h2]
    refine ⟨hpart, ?_, ?_, ?_⟩
    · -- Basis vectors are in ker(M)
      intro j
      funext i
      let e : Vec k := fun c => if c = ⟨p + j.val, by omega⟩ then 1 else 0
      have hbasis_eq : (fun row => es.st.U row ⟨p + j.val, by omega⟩) = matVec es.st.U e := by
        funext row
        simp only [matVec, e]
        rw [finSum_congr (g := fun c : Fin k => if c = ⟨p + j.val, by omega⟩ then es.st.U row ⟨p + j.val, by omega⟩ else 0)]
        · exact (finSum_ite_eq ⟨p + j.val, by omega⟩ _).symm
        · intro c
          by_cases hc : c = ⟨p + j.val, by omega⟩
          · subst hc; simp
          · simp [hc]
      rw [hbasis_eq, ← matVec_matMul, ← es.st.hMU]
      have hy1 := (hiff y₀).mpr (fun _ _ => rfl) i i.isLt
      have hy2 := (hiff (vecAdd y₀ e)).mpr (fun c hc => by
        simp only [vecAdd, e]
        have hne : c ≠ ⟨p + j.val, by omega⟩ := fun heq => by
          have hv := congrArg Fin.val heq; simp at hv; omega
        simp [hne]) i i.isLt
      rw [matVec_add] at hy2
      simp only [vecAdd, vecZero] at hy2 ⊢
      omega
    · -- Bijective characterization of all solutions
      intro x
      constructor
      · intro hx
        let y := matVec es.st.Uinv x
        have hHy : matVec es.st.H y = b := by
          rw [es.st.hMU, matVec_matMul, ← matVec_matMul es.st.U, es.st.hUUinv, matVec_id, hx]
        have hagree := (hiff y).mp (fun i _ => congrFun hHy i)
        refine ⟨fun j => y ⟨p + j.val, by omega⟩, ?_⟩
        rw [hLift]
        have hyEq : (fun c : Fin k => if h : c.val < p then y₀ c else y ⟨p + (c.val - p), by omega⟩) = y := by
          funext c
          by_cases hc : c.val < p
          · simp only [hc, ↓reduceDIte]
            exact (hagree c hc).symm
          · simp only [hc, ↓reduceDIte]
            congr 1
            apply Fin.ext; simp; omega
        rw [hyEq]
        change x = matVec es.st.U (matVec es.st.Uinv x)
        rw [← matVec_matMul, es.st.hUUinv, matVec_id]
      · rintro ⟨t, rfl⟩
        rw [hLift, ← matVec_matMul, ← es.st.hMU]
        funext i
        exact (hiff _).mpr (fun c hc => by
          have hcp : c.val < p := hc
          simp only [hcp, ↓reduceDIte]) i i.isLt
    · -- Injectivity of parameterization
      intro t₁ t₂ heq
      rw [hLift, hLift] at heq
      have hinv := congrArg (matVec es.st.Uinv) heq
      rw [← matVec_matMul, ← matVec_matMul, es.st.hUinvU, matVec_id, matVec_id] at hinv
      funext j
      have hj := congrFun hinv ⟨p + j.val, by omega⟩
      have hnotlt : ¬ (p + j.val < p) := by omega
      simp only [hnotlt, ↓reduceDIte] at hj
      have hidx : (⟨p + j.val - p, by omega⟩ : Fin (k - p)) = j := Fin.ext (by simp)
      rwa [hidx] at hj

theorem solveIntSystem_some_spec {r k : Nat} (M : Mat r k) (b : Vec r)
    (sol : IntLinearSolution k) (hsol : solveIntSystem M b = some sol) :
    (matVec M sol.particular = b) ∧
    (∀ j : Fin sol.nullity, matVec M (sol.basis j) = vecZero r) ∧
    (∀ x : Vec k, matVec M x = b ↔ ∃ t : Fin sol.nullity → Int, x = evalIntSolution sol t) ∧
    (∀ t₁ t₂ : Fin sol.nullity → Int, evalIntSolution sol t₁ = evalIntSolution sol t₂ → t₁ = t₂) :=
  solveIntSystemFrom_some_spec (colEchelon M) b sol hsol

/-! ## Section 4: The Cyclic Group Ring `Z[C_n]` and the n-Cyclic Refined Neutrosophic Ring `Z_n(I)` -/

/-- The integral group ring `Z[C_n]` represented by coefficient vectors on `Fin n`,
    where index `k` corresponds to the group generator power `g^k`. -/
abbrev CyclicGroupRing (n : Nat) := Fin n → Int

def cgrZero (n : Nat) : CyclicGroupRing n := fun _ => 0

def cgrOne (n : Nat) : CyclicGroupRing n := fun k => if k.val = 0 then 1 else 0

def cgrAdd {n : Nat} (u v : CyclicGroupRing n) : CyclicGroupRing n :=
  fun k => u k + v k

def cgrNeg {n : Nat} (u : CyclicGroupRing n) : CyclicGroupRing n :=
  fun k => -u k

def cgrSub {n : Nat} (u v : CyclicGroupRing n) : CyclicGroupRing n :=
  fun k => u k - v k

def cgrSmul {n : Nat} (s : Int) (u : CyclicGroupRing n) : CyclicGroupRing n :=
  fun k => s * u k

/-- Cyclic convolution multiplication on `Z[C_n]`:
    `(u * v)_r = ∑_{j=0}^{n-1} u_j * v_{(r - j) mod n}`. -/
def cgrMul {n : Nat} (hn : 0 < n) (u v : CyclicGroupRing n) : CyclicGroupRing n :=
  fun r => finSum (fun j : Fin n => u j * v ⟨(r.val + n - j.val) % n, Nat.mod_lt _ hn⟩)

/-- Augmentation homomorphism `ε : Z[C_n] → Z`, sending `∑ c_k g^k ↦ ∑ c_k`. -/
def cgrAug {n : Nat} (u : CyclicGroupRing n) : Int := finSum u

private theorem mod_shift_bij (n : Nat) (hn : 0 < n) (r : Fin n) :
    let σ : Fin n → Fin n := fun j => ⟨(r.val + n - j.val) % n, Nat.mod_lt _ hn⟩
    (∀ j, σ (σ j) = j) := by
  intro σ j
  apply Fin.ext
  dsimp only [σ]
  have hr : r.val < n := r.isLt
  have hj : j.val < n := j.isLt
  by_cases h : j.val ≤ r.val
  · have h1 : (r.val + n - j.val) % n = r.val - j.val := by
      have : r.val + n - j.val = (r.val - j.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have h2 : r.val + n - (r.val - j.val) = j.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have h1 : (r.val + n - j.val) % n = r.val + n - j.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : r.val + n - (r.val + n - j.val) = j.val := by omega
    rw [h2, Nat.mod_eq_of_lt hj]

theorem cgrMul_comm {n : Nat} (hn : 0 < n) (u v : CyclicGroupRing n) :
    cgrMul hn u v = cgrMul hn v u := by
  funext r
  simp only [cgrMul]
  let σ : Fin n → Fin n := fun j => ⟨(r.val + n - j.val) % n, Nat.mod_lt _ hn⟩
  have hinv := mod_shift_bij n hn r
  exact finSum_bij _ _ σ σ hinv hinv (fun j => by
    have hj : (⟨(r.val + n - (σ j).val) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := hinv j
    rw [hj, Int.mul_comm])

theorem cgrMul_one_right {n : Nat} (hn : 0 < n) (u : CyclicGroupRing n) :
    cgrMul hn u (cgrOne n) = u := by
  funext r
  simp only [cgrMul, cgrOne]
  rw [finSum_congr (g := fun j : Fin n => if j = r then u r else 0)]
  · exact finSum_ite_eq r (u r)
  · intro j
    have hr := r.isLt
    have hj := j.isLt
    have hiff : (r.val + n - j.val) % n = 0 ↔ j = r := by
      constructor
      · intro hmod
        apply Fin.ext
        by_cases hle : j.val ≤ r.val
        · have : (r.val + n - j.val) % n = r.val - j.val := by
            have heq : r.val + n - j.val = (r.val - j.val) + n := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
        · have : (r.val + n - j.val) % n = r.val + n - j.val :=
            Nat.mod_eq_of_lt (by omega)
          omega
      · intro heq; subst heq
        have : j.val + n - j.val = n := by omega
        rw [this, Nat.mod_self]
    by_cases hjr : j = r
    · subst hjr
      have h0 : (j.val + n - j.val) % n = 0 := hiff.mpr rfl
      rw [ite_eq_left h0]; simp
    · have hne : (r.val + n - j.val) % n ≠ 0 := fun h0 => hjr (hiff.mp h0)
      simp [hjr, hne]

theorem cgrMul_one_left {n : Nat} (hn : 0 < n) (u : CyclicGroupRing n) :
    cgrMul hn (cgrOne n) u = u := by
  rw [cgrMul_comm, cgrMul_one_right]

theorem cgrMul_add_right {n : Nat} (hn : 0 < n) (u v w : CyclicGroupRing n) :
    cgrMul hn u (cgrAdd v w) = cgrAdd (cgrMul hn u v) (cgrMul hn u w) := by
  funext r
  simp only [cgrMul, cgrAdd]
  rw [finSum_congr (g := fun j : Fin n =>
    u j * v ⟨(r.val + n - j.val) % n, Nat.mod_lt _ hn⟩ +
    u j * w ⟨(r.val + n - j.val) % n, Nat.mod_lt _ hn⟩)]
  · exact finSum_add _ _
  · intro j; exact Int.mul_add _ _ _

theorem cgrMul_assoc {n : Nat} (hn : 0 < n) (u v w : CyclicGroupRing n) :
    cgrMul hn (cgrMul hn u v) w = cgrMul hn u (cgrMul hn v w) := by
  funext r
  simp only [cgrMul]
  calc finSum (fun k : Fin n =>
          finSum (fun j : Fin n => u j * v ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hn⟩) *
            w ⟨(r.val + n - k.val) % n, Nat.mod_lt _ hn⟩)
      = finSum (fun k : Fin n => finSum (fun j : Fin n =>
          u j * v ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hn⟩ *
            w ⟨(r.val + n - k.val) % n, Nat.mod_lt _ hn⟩)) := by
          apply finSum_congr; intro k; rw [← finSum_mul_right]
    _ = finSum (fun j : Fin n => finSum (fun k : Fin n =>
          u j * v ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hn⟩ *
            w ⟨(r.val + n - k.val) % n, Nat.mod_lt _ hn⟩)) := finSum_comm _
    _ = finSum (fun j : Fin n => u j * finSum (fun m : Fin n =>
          v m * w ⟨((r.val + n - j.val) % n + n - m.val) % n, Nat.mod_lt _ hn⟩)) := by
          apply finSum_congr; intro j
          rw [← finSum_mul_left]
          let σ : Fin n → Fin n := fun m => ⟨(j.val + m.val) % n, Nat.mod_lt _ hn⟩
          let τ : Fin n → Fin n := fun k => ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hn⟩
          have hστ : ∀ k, σ (τ k) = k := by
            intro k; apply Fin.ext; dsimp only [σ, τ]
            have hk := k.isLt; have hj := j.isLt
            by_cases hle : j.val ≤ k.val
            · have h1 : (k.val + n - j.val) % n = k.val - j.val := by
                have : k.val + n - j.val = (k.val - j.val) + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1]
              have : j.val + (k.val - j.val) = k.val := by omega
              rw [this, Nat.mod_eq_of_lt hk]
            · have h1 : (k.val + n - j.val) % n = k.val + n - j.val :=
                Nat.mod_eq_of_lt (by omega)
              rw [h1]
              have : j.val + (k.val + n - j.val) = k.val + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
          have hτσ : ∀ m, τ (σ m) = m := by
            intro m; apply Fin.ext; dsimp only [σ, τ]
            have hm := m.isLt; have hj := j.isLt
            by_cases hlt : j.val + m.val < n
            · rw [Nat.mod_eq_of_lt hlt]
              have : j.val + m.val + n - j.val = m.val + n := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
            · have h1 : (j.val + m.val) % n = j.val + m.val - n := by
                have hadd : j.val + m.val = (j.val + m.val - n) + n := by omega
                conv => lhs; rw [hadd]
                rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [h1]
              have : j.val + m.val - n + n - j.val = m.val := by omega
              rw [this, Nat.mod_eq_of_lt hm]
          exact finSum_bij _ _ σ τ hστ hτσ (fun m => by
            rw [Int.mul_assoc]
            congr 1
            have hidx1 : (⟨((σ m).val + n - j.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = m := hτσ m
            have hidx2 : (⟨(r.val + n - (σ m).val) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                         (⟨((r.val + n - j.val) % n + n - m.val) % n, Nat.mod_lt _ hn⟩ : Fin n) := by
              apply Fin.ext
              dsimp only [σ]
              have hr := r.isLt; have hj := j.isLt; have hm := m.isLt
              -- Both equal (r + 2n - j - m) % n
              have ha : (r.val + n - (j.val + m.val) % n) % n = (r.val + 2 * n - j.val - m.val) % n := by
                by_cases hlt : j.val + m.val < n
                · rw [Nat.mod_eq_of_lt hlt]
                  have : r.val + 2 * n - j.val - m.val = (r.val + n - (j.val + m.val)) + n := by omega
                  rw [this, Nat.add_mod_right]
                · have h1 : (j.val + m.val) % n = j.val + m.val - n := by
                    have hadd : j.val + m.val = (j.val + m.val - n) + n := by omega
                    conv => lhs; rw [hadd]
                    rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [h1]
                  have : r.val + n - (j.val + m.val - n) = r.val + 2 * n - j.val - m.val := by omega
                  rw [this]
              have hb : ((r.val + n - j.val) % n + n - m.val) % n = (r.val + 2 * n - j.val - m.val) % n := by
                by_cases hle : j.val ≤ r.val
                · have h1 : (r.val + n - j.val) % n = r.val - j.val := by
                    have : r.val + n - j.val = (r.val - j.val) + n := by omega
                    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                  rw [h1]
                  have : r.val + 2 * n - j.val - m.val = (r.val - j.val + n - m.val) + n := by omega
                  rw [this, Nat.add_mod_right]
                · have h1 : (r.val + n - j.val) % n = r.val + n - j.val :=
                    Nat.mod_eq_of_lt (by omega)
                  rw [h1]
                  have : r.val + n - j.val + n - m.val = r.val + 2 * n - j.val - m.val := by omega
                  rw [this]
              rw [ha, hb]
            rw [hidx1, hidx2])

theorem cgrAug_add {n : Nat} (u v : CyclicGroupRing n) :
    cgrAug (cgrAdd u v) = cgrAug u + cgrAug v :=
  finSum_add u v

theorem cgrAug_one {n : Nat} (hn : 0 < n) :
    cgrAug (cgrOne n) = 1 := by
  simp only [cgrAug]
  rw [finSum_congr (g := fun k : Fin n => if k = ⟨0, hn⟩ then 1 else 0)]
  · exact finSum_ite_eq ⟨0, hn⟩ 1
  · intro k
    simp only [cgrOne]
    by_cases hk : k.val = 0
    · have hkeq : k = ⟨0, hn⟩ := Fin.ext hk
      rw [ite_eq_left hk, ite_eq_left hkeq]
    · have hkne : k ≠ ⟨0, hn⟩ := fun heq => hk (congrArg Fin.val heq)
      rw [ite_eq_right hk, ite_eq_right hkne]

theorem cgrAug_mul {n : Nat} (hn : 0 < n) (u v : CyclicGroupRing n) :
    cgrAug (cgrMul hn u v) = cgrAug u * cgrAug v := by
  unfold cgrAug cgrMul
  rw [finSum_comm]
  rw [finSum_congr (g := fun j : Fin n => u j * finSum v)]
  · exact finSum_mul_right u (finSum v)
  · intro j
    rw [finSum_mul_left]
    congr 1
    let σ : Fin n → Fin n := fun m => ⟨(m.val + j.val) % n, Nat.mod_lt _ hn⟩
    let τ : Fin n → Fin n := fun r => ⟨(r.val + n - j.val) % n, Nat.mod_lt _ hn⟩
    have hστ : ∀ r, σ (τ r) = r := by
      intro r; apply Fin.ext; dsimp only [σ, τ]
      have hr := r.isLt; have hj := j.isLt
      by_cases hle : j.val ≤ r.val
      · have h1 : (r.val + n - j.val) % n = r.val - j.val := by
          have hadd : r.val + n - j.val = (r.val - j.val) + n := by omega
          conv => lhs; rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : r.val - j.val + j.val = r.val := by omega
        rw [this, Nat.mod_eq_of_lt hr]
      · have h1 : (r.val + n - j.val) % n = r.val + n - j.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have : r.val + n - j.val + j.val = r.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
    have hτσ : ∀ m, τ (σ m) = m := by
      intro m; apply Fin.ext; dsimp only [σ, τ]
      have hm := m.isLt; have hj := j.isLt
      by_cases hlt : m.val + j.val < n
      · rw [Nat.mod_eq_of_lt hlt]
        have : m.val + j.val + n - j.val = m.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hm]
      · have h1 : (m.val + j.val) % n = m.val + j.val - n := by
          have hadd : m.val + j.val = (m.val + j.val - n) + n := by omega
          conv => lhs; rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have : m.val + j.val - n + n - j.val = m.val := by omega
        rw [this, Nat.mod_eq_of_lt hm]
    exact finSum_bij (fun r => v (τ r)) v σ τ hστ hτσ (fun m => congrArg v (hτσ m))

/-- The n-cyclic refined neutrosophic ring of integers `Z_n(I)`:
    elements are `a_0 + a_1 I_1 + ... + a_n I_n`, where `scalar = a_0`
    and `indet ⟨k, _⟩ = a_{k+1}` for `0 ≤ k < n`. -/
structure NeutrosophicRing (n : Nat) where
  scalar : Int
  indet : Fin n → Int

@[ext]
theorem NeutrosophicRing.ext {n : Nat} {A B : NeutrosophicRing n}
    (hs : A.scalar = B.scalar) (hi : A.indet = B.indet) : A = B := by
  cases A; cases B; simp_all

def nrZero (n : Nat) : NeutrosophicRing n :=
  { scalar := 0, indet := fun _ => 0 }

def nrOne (n : Nat) : NeutrosophicRing n :=
  { scalar := 1, indet := fun _ => 0 }

def nrAdd {n : Nat} (A B : NeutrosophicRing n) : NeutrosophicRing n :=
  { scalar := A.scalar + B.scalar
    indet := fun k => A.indet k + B.indet k }

def nrNeg {n : Nat} (A : NeutrosophicRing n) : NeutrosophicRing n :=
  { scalar := -A.scalar
    indet := fun k => -A.indet k }

def nrSub {n : Nat} (A B : NeutrosophicRing n) : NeutrosophicRing n :=
  { scalar := A.scalar - B.scalar
    indet := fun k => A.indet k - B.indet k }

def nrSmul {n : Nat} (s : Int) (A : NeutrosophicRing n) : NeutrosophicRing n :=
  { scalar := s * A.scalar
    indet := fun k => s * A.indet k }

/-- Exact multiplication in `Z_n(I)` from Basheer–Ahmad–Ali (2022) & Abobala (2020):
    `I_i I_j = I_{cyc_n(i + j)}` where `cyc_n(m) ∈ {1, ..., n}` with `cyc_n(m) ≡ m (mod n)`.
    In 0-based `Fin n` indexing (`idx` represents `I_{idx+1}`), `I_{i+1} I_{j+1} = I_{r+1}`
    iff `j ≡ r - i - 1 (mod n)`. -/
def nrMul {n : Nat} (hn : 0 < n) (A B : NeutrosophicRing n) : NeutrosophicRing n :=
  { scalar := A.scalar * B.scalar
    indet := fun r =>
      A.scalar * B.indet r + A.indet r * B.scalar +
      finSum (fun i : Fin n =>
        A.indet i * B.indet ⟨(r.val + 2 * n - i.val - 1) % n, Nat.mod_lt _ hn⟩) }

def nrSum {n : Nat} : {m : Nat} → (Fin m → NeutrosophicRing n) → NeutrosophicRing n
  | 0, _ => nrZero n
  | _ + 1, f => nrAdd (nrSum (fun i => f i.castSucc)) (f (Fin.last _))

/-! ## Section 5: Canonical Ring Isomorphism `Φ : Z_n(I) ≃ Z × Z[C_n]` -/

def phiScalar {n : Nat} (A : NeutrosophicRing n) : Int := A.scalar

def phiCGR {n : Nat} (hn : 0 < n) (A : NeutrosophicRing n) : CyclicGroupRing n :=
  fun k =>
    if hk : k.val = 0 then
      A.scalar + A.indet ⟨n - 1, by omega⟩
    else
      A.indet ⟨k.val - 1, by omega⟩

def psi {n : Nat} (hn : 0 < n) (a0 : Int) (alpha : CyclicGroupRing n) : NeutrosophicRing n :=
  { scalar := a0
    indet := fun r =>
      if hr : r.val + 1 = n then
        alpha ⟨0, hn⟩ - a0
      else
        alpha ⟨r.val + 1, by omega⟩ }

theorem psi_phi {n : Nat} (hn : 0 < n) (A : NeutrosophicRing n) :
    psi hn (phiScalar A) (phiCGR hn A) = A := by
  apply NeutrosophicRing.ext
  · rfl
  · funext r
    have hrl : r.val < n := r.isLt
    simp only [psi, phiScalar, phiCGR]
    by_cases hr : r.val + 1 = n
    · simp only [hr, ↓reduceDIte]
      have hidx : (⟨n - 1, by omega⟩ : Fin n) = r := Fin.ext (by simp; omega)
      rw [hidx]; omega
    · simp only [hr, ↓reduceDIte]
      have hne : r.val + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      congr 1

theorem phi_psi {n : Nat} (hn : 0 < n) (a0 : Int) (alpha : CyclicGroupRing n) :
    phiScalar (psi hn a0 alpha) = a0 ∧ phiCGR hn (psi hn a0 alpha) = alpha := by
  constructor
  · rfl
  · funext k
    simp only [phiCGR, psi]
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceDIte]
      have h1 : n - 1 + 1 = n := by omega
      simp only [h1, ↓reduceDIte]
      have hkeq : (⟨0, hn⟩ : Fin n) = k := Fin.ext hk.symm
      rw [hkeq]; omega
    · simp only [hk, ↓reduceDIte]
      have hlt : k.val < n := k.isLt
      have hne : ¬ (k.val - 1 + 1 = n) := by omega
      simp only [hne, ↓reduceDIte]
      congr 1
      apply Fin.ext; simp; omega

theorem phi_zero {n : Nat} (hn : 0 < n) :
    phiScalar (nrZero n) = 0 ∧ phiCGR hn (nrZero n) = cgrZero n := by
  refine ⟨rfl, ?_⟩
  funext k; simp only [phiCGR, nrZero, cgrZero]
  split <;> simp

theorem phi_one {n : Nat} (hn : 0 < n) :
    phiScalar (nrOne n) = 1 ∧ phiCGR hn (nrOne n) = cgrOne n := by
  refine ⟨rfl, ?_⟩
  funext k; simp only [phiCGR, nrOne, cgrOne]
  split <;> simp_all

theorem phi_add {n : Nat} (hn : 0 < n) (A B : NeutrosophicRing n) :
    phiScalar (nrAdd A B) = phiScalar A + phiScalar B ∧
    phiCGR hn (nrAdd A B) = cgrAdd (phiCGR hn A) (phiCGR hn B) := by
  refine ⟨rfl, ?_⟩
  funext k; simp only [phiCGR, nrAdd, cgrAdd]
  split <;> omega

theorem phi_neg {n : Nat} (hn : 0 < n) (A : NeutrosophicRing n) :
    phiScalar (nrNeg A) = -phiScalar A ∧
    phiCGR hn (nrNeg A) = cgrNeg (phiCGR hn A) := by
  refine ⟨rfl, ?_⟩
  funext k; simp only [phiCGR, nrNeg, cgrNeg]
  split <;> omega

theorem phi_smul {n : Nat} (hn : 0 < n) (s : Int) (A : NeutrosophicRing n) :
    phiScalar (nrSmul s A) = s * phiScalar A ∧
    phiCGR hn (nrSmul s A) = cgrSmul s (phiCGR hn A) := by
  refine ⟨rfl, ?_⟩
  funext k; simp only [phiCGR, nrSmul, cgrSmul]
  split
  · exact (Int.mul_add s _ _).symm
  · rfl

theorem phi_nrSum {n m : Nat} (hn : 0 < n) (f : Fin m → NeutrosophicRing n) :
    phiScalar (nrSum f) = finSum (fun i => phiScalar (f i)) ∧
    ∀ k : Fin n, phiCGR hn (nrSum f) k = finSum (fun i => phiCGR hn (f i) k) := by
  induction m with
  | zero =>
    simp only [nrSum, finSum]
    exact ⟨rfl, fun k => congrFun (phi_zero hn).2 k⟩
  | succ m ih =>
    simp only [nrSum, finSum]
    have ⟨hs, hc⟩ := ih (fun i => f i.castSucc)
    have ⟨haddS, haddC⟩ := phi_add hn (nrSum (fun i => f i.castSucc)) (f (Fin.last m))
    refine ⟨by rw [haddS, hs], fun k => ?_⟩
    rw [haddC]; simp only [cgrAdd, hc k]

theorem phi_mul {n : Nat} (hn : 0 < n) (A B : NeutrosophicRing n) :
    phiScalar (nrMul hn A B) = phiScalar A * phiScalar B ∧
    phiCGR hn (nrMul hn A B) = cgrMul hn (phiCGR hn A) (phiCGR hn B) := by
  refine ⟨rfl, ?_⟩
  funext k
  -- Shift bijection between 0-based `Fin n` (for `C_n`) and 0-based `Fin n` (for `I_1..I_n`):
  -- `j = 0` corresponds to `i = n - 1` (`I_n`), and `j > 0` corresponds to `i = j - 1` (`I_j`).
  let σ : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩
  let τ : Fin n → Fin n := fun j => ⟨(j.val + n - 1) % n, Nat.mod_lt _ hn⟩
  have hστ : ∀ j, σ (τ j) = j := by
    intro j; apply Fin.ext; simp only [σ, τ]
    have hj := j.isLt
    by_cases hj0 : j.val = 0
    · rw [hj0, Nat.zero_add]
      have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]
      have h2 : n - 1 + 1 = n := by omega
      rw [h2, Nat.mod_self]
    · have h1 : (j.val + n - 1) % n = j.val - 1 := by
        have hadd : j.val + n - 1 = (j.val - 1) + n := by omega
        conv => lhs; rw [hadd]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : j.val - 1 + 1 = j.val := by omega
      rw [h2, Nat.mod_eq_of_lt hj]
  have hτσ : ∀ i, τ (σ i) = i := by
    intro i; apply Fin.ext; simp only [σ, τ]
    have hi := i.isLt
    by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self, Nat.zero_add]
      have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1]; omega
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      have hadd : i.val + 1 + n - 1 = i.val + n := by omega
      rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hphi_at : ∀ i : Fin n,
      phiCGR hn A (σ i) = (if i.val + 1 = n then A.scalar else 0) + A.indet i := by
    intro i
    have hi := i.isLt
    simp only [phiCGR, σ]
    by_cases hlast : i.val + 1 = n
    · have h0 : (i.val + 1) % n = 0 := by rw [hlast, Nat.mod_self]
      rw [dite_eq_left h0, ite_eq_left hlast]
      have hidx : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      rw [hidx]
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hne : (i.val + 1) % n ≠ 0 := by rw [hmod]; omega
      rw [dite_eq_right hne, ite_eq_right hlast, Int.zero_add]
      congr 1
      apply Fin.ext; simp [hmod]
  have hphiB_at : ∀ i : Fin n,
      phiCGR hn B (σ i) = (if i.val + 1 = n then B.scalar else 0) + B.indet i := by
    intro i
    have hi := i.isLt
    simp only [phiCGR, σ]
    by_cases hlast : i.val + 1 = n
    · have h0 : (i.val + 1) % n = 0 := by rw [hlast, Nat.mod_self]
      rw [dite_eq_left h0, ite_eq_left hlast]
      have hidx : (⟨n - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
      rw [hidx]
    · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hne : (i.val + 1) % n ≠ 0 := by rw [hmod]; omega
      rw [dite_eq_right hne, ite_eq_right hlast, Int.zero_add]
      congr 1
      apply Fin.ext; simp [hmod]
  let r : Fin n := τ k
  -- Rewrite RHS `cgrMul hn (phiCGR hn A) (phiCGR hn B) k` by reindexing `j = σ i`
  simp only [cgrMul]
  have hrhs : finSum (fun j : Fin n =>
      phiCGR hn A j * phiCGR hn B ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hn⟩) =
      finSum (fun i : Fin n =>
        phiCGR hn A (σ i) *
        phiCGR hn B (σ ⟨(r.val + 2 * n - i.val - 1) % n, Nat.mod_lt _ hn⟩)) := by
    apply finSum_bij _ _ σ τ hστ hτσ
    intro i
    congr 2
    apply Fin.ext
    simp only [σ, τ, r]
    have hk := k.isLt; have hi := i.isLt
    -- Both sides equal (k + 2n - (i + 1)) % n
    have hL : (k.val + n - (i.val + 1) % n) % n = (k.val + 2 * n - i.val - 1) % n := by
      by_cases hlast : i.val + 1 = n
      · rw [hlast, Nat.mod_self]
        have : k.val + 2 * n - i.val - 1 = k.val + n - 0 := by omega
        rw [this]
      · have hmod : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hadd : k.val + 2 * n - i.val - 1 = (k.val + n - (i.val + 1)) + n := by omega
        rw [hadd, Nat.add_mod_right]
    have hR : (((k.val + n - 1) % n + 2 * n - i.val - 1) % n + 1) % n =
              (k.val + 2 * n - i.val - 1) % n := by
      rw [Nat.mod_add_mod]
      by_cases hk0 : k.val = 0
      · rw [hk0, Nat.zero_add]
        have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : n - 1 + 2 * n - i.val - 1 + 1 = (2 * n - i.val - 1) + n := by omega
        rw [h2, Nat.add_mod_right, Nat.zero_add]
      · have h1 : (k.val + n - 1) % n = k.val - 1 := by
          have hadd : k.val + n - 1 = (k.val - 1) + n := by omega
          conv => lhs; rw [hadd]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        have h2 : k.val - 1 + 2 * n - i.val - 1 + 1 = k.val + 2 * n - i.val - 1 := by omega
        rw [h2]
    rw [hL, hR]
  rw [hrhs]
  -- Expand `(if i+1=n then A.scalar else 0) + A.indet i` times the B factor
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hpartner_last : ∀ i : Fin n,
      (⟨(r.val + 2 * n - i.val - 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = lastIdx ↔ i = r := by
    intro i
    have hr := r.isLt; have hi := i.isLt
    constructor
    · intro heq
      have hv := congrArg Fin.val heq
      dsimp only [lastIdx] at hv
      apply Fin.ext
      by_cases hle : i.val + 1 ≤ r.val
      · have h1 : (r.val + 2 * n - i.val - 1) % n = r.val - i.val - 1 := by
          have hadd : r.val + 2 * n - i.val - 1 = (r.val - i.val - 1) + 2 * n := by omega
          conv => lhs; rw [hadd]
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
      · by_cases heqr : i.val = r.val
        · exact heqr
        · have h1 : (r.val + 2 * n - i.val - 1) % n = r.val + n - i.val - 1 := by
            have hadd : r.val + 2 * n - i.val - 1 = (r.val + n - i.val - 1) + n := by omega
            conv => lhs; rw [hadd]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          omega
    · intro heq; subst heq; apply Fin.ext; simp only [lastIdx]
      have h1 : r.val + 2 * n - r.val - 1 = (n - 1) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hexpand : finSum (fun i : Fin n =>
      phiCGR hn A (σ i) * phiCGR hn B (σ ⟨(r.val + 2 * n - i.val - 1) % n, Nat.mod_lt _ hn⟩)) =
      (if r = lastIdx then A.scalar * B.scalar else 0) +
      A.scalar * B.indet r + A.indet r * B.scalar +
      finSum (fun i : Fin n =>
        A.indet i * B.indet ⟨(r.val + 2 * n - i.val - 1) % n, Nat.mod_lt _ hn⟩) := by
    have hterm : ∀ i : Fin n,
        phiCGR hn A (σ i) * phiCGR hn B (σ ⟨(r.val + 2 * n - i.val - 1) % n, Nat.mod_lt _ hn⟩) =
        (if i = lastIdx ∧ i = r then A.scalar * B.scalar else 0) +
        (if i = lastIdx then A.scalar * B.indet r else 0) +
        (if i = r then A.indet r * B.scalar else 0) +
        A.indet i * B.indet ⟨(r.val + 2 * n - i.val - 1) % n, Nat.mod_lt _ hn⟩ := by
      intro i
      rw [hphi_at i, hphiB_at]
      have hilast : i.val + 1 = n ↔ i = lastIdx := by
        constructor
        · intro h; apply Fin.ext; dsimp only [lastIdx]; omega
        · intro h; rw [h]; dsimp only [lastIdx]; omega
      have hplast : (r.val + 2 * n - i.val - 1) % n + 1 = n ↔ i = r := by
        rw [← hpartner_last i]
        constructor
        · intro h; apply Fin.ext; simp only [lastIdx]; omega
        · intro h; have hv := congrArg Fin.val h; simp only [lastIdx] at hv; omega
      by_cases h1 : i = lastIdx
      · have h1' : i.val + 1 = n := hilast.mpr h1
        have hpartner_r : (⟨(r.val + 2 * n - i.val - 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = r := by
          apply Fin.ext; simp only [h1, lastIdx]
          have : r.val + 2 * n - (n - 1) - 1 = r.val + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        by_cases h2 : i = r
        · have h2' : (r.val + 2 * n - i.val - 1) % n + 1 = n := hplast.mpr h2
          rw [ite_eq_left h1', ite_eq_left h2', ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, hpartner_r, h2]
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          omega
        · have h2' : ¬ ((r.val + 2 * n - i.val - 1) % n + 1 = n) := fun h => h2 (hplast.mp h)
          have h12 : ¬ (i = lastIdx ∧ i = r) := fun ⟨_, hh⟩ => h2 hh
          rw [ite_eq_left h1', ite_eq_right h2', ite_eq_right h12, ite_eq_left h1, ite_eq_right h2, hpartner_r]
          rw [Int.zero_add, Int.add_zero, Int.zero_add, Int.add_mul]
      · have h1' : ¬ (i.val + 1 = n) := fun h => h1 (hilast.mp h)
        have h12 : ¬ (i = lastIdx ∧ i = r) := fun ⟨hh, _⟩ => h1 hh
        by_cases h2 : i = r
        · have h2' : (r.val + 2 * n - i.val - 1) % n + 1 = n := hplast.mpr h2
          rw [ite_eq_right h1', ite_eq_left h2', ite_eq_right h12, ite_eq_right h1, ite_eq_left h2, h2]
          rw [Int.zero_add, Int.zero_add, Int.zero_add, Int.mul_add]
        · have h2' : ¬ ((r.val + 2 * n - i.val - 1) % n + 1 = n) := fun h => h2 (hplast.mp h)
          rw [ite_eq_right h1', ite_eq_right h2', ite_eq_right h12, ite_eq_right h1, ite_eq_right h2]
          simp
    rw [finSum_congr hterm, finSum_add, finSum_add, finSum_add]
    have hsum1 : finSum (fun i : Fin n => if i = lastIdx ∧ i = r then A.scalar * B.scalar else 0) =
        if r = lastIdx then A.scalar * B.scalar else 0 := by
      by_cases hrl : r = lastIdx
      · rw [ite_eq_left hrl, hrl]
        rw [finSum_congr (g := fun i : Fin n => if i = lastIdx then A.scalar * B.scalar else 0)]
        · exact finSum_ite_eq lastIdx (A.scalar * B.scalar)
        · intro i; simp
      · rw [ite_eq_right hrl]
        apply finSum_eq_zero_of_all_zero
        intro i
        have : ¬ (i = lastIdx ∧ i = r) := fun ⟨h1, h2⟩ => hrl (h2.symm.trans h1)
        simp [this]
    rw [hsum1, finSum_ite_eq lastIdx, finSum_ite_eq r]
  rw [hexpand]
  -- Match LHS `phiCGR hn (nrMul hn A B) k`
  simp only [phiCGR, nrMul]
  by_cases hk0 : k.val = 0
  · simp only [hk0, ↓reduceDIte]
    have hrl : r = lastIdx := by
      apply Fin.ext; simp only [r, τ, lastIdx, hk0, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hrl]
    simp only [↓reduceIte]
    dsimp only [lastIdx]
    omega
  · simp only [hk0, ↓reduceDIte]
    have hrl : r ≠ lastIdx := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp only [r, τ, lastIdx] at hv
      have hk := k.isLt
      have h1 : (k.val + n - 1) % n = k.val - 1 := by
        have hadd : k.val + n - 1 = (k.val - 1) + n := by omega
        conv => lhs; rw [hadd]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hreq : (⟨k.val - 1, by omega⟩ : Fin n) = r := by
      apply Fin.ext; simp only [r, τ]
      have hk := k.isLt
      have h1 : (k.val + n - 1) % n = k.val - 1 := by
        have hadd : k.val + n - 1 = (k.val - 1) + n := by omega
        conv => lhs; rw [hadd]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      exact h1.symm
    rw [ite_eq_right hrl, Int.zero_add]
    have hrval : k.val - 1 = r.val := congrArg Fin.val hreq
    congr 1
    · congr 1
      · rw [hreq]
      · rw [hreq]
    · apply finSum_congr; intro i
      congr 2; apply Fin.ext; simp only [hrval]

/-! ## Section 6: Circulant Linearization & Complete Verified Algorithm for Open Problem 10 -/

/-- The `n × n` integer circulant matrix `M(α)` representing multiplication by `α ∈ Z[C_n]`. -/
def circulantMat {n : Nat} (hn : 0 < n) (alpha : CyclicGroupRing n) : Mat n n :=
  fun r c => alpha ⟨(r.val + n - c.val) % n, Nat.mod_lt _ hn⟩

theorem matVec_circulantMat {n : Nat} (hn : 0 < n) (alpha xi : CyclicGroupRing n) :
    matVec (circulantMat hn alpha) xi = cgrMul hn alpha xi := by
  rw [cgrMul_comm]
  funext r
  simp only [matVec, circulantMat, cgrMul]
  apply finSum_congr
  intro c
  exact Int.mul_comm _ _

private theorem div_lt_of_lt_mul_comm {x m n : Nat} (h : x < m * n) : x / n < m := by
  have h1 : x < n * m := by rw [Nat.mul_comm]; exact h
  exact Nat.div_lt_of_lt_mul h1

/-- Flattening `Fin m → Fin n → Int` into `Vec (m * n)` and unflattening back. -/
def flattenVec {m n : Nat} (hn : 0 < n) (v : Fin m → Vec n) : Vec (m * n) :=
  fun idx => v ⟨idx.val / n, div_lt_of_lt_mul_comm idx.isLt⟩
               ⟨idx.val % n, Nat.mod_lt _ hn⟩

def unflattenVec {m n : Nat} (w : Vec (m * n)) : Fin m → Vec n :=
  fun j c => w ⟨j.val * n + c.val, by
    have hj := j.isLt; have hc := c.isLt
    calc j.val * n + c.val < j.val * n + n := Nat.add_lt_add_left hc _
      _ = (j.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * n := Nat.mul_le_mul_right n hj⟩

theorem unflatten_flatten {m n : Nat} (hn : 0 < n) (v : Fin m → Vec n) :
    unflattenVec (flattenVec hn v) = v := by
  funext j c
  simp only [unflattenVec, flattenVec]
  have hc := c.isLt
  have hdiv : (j.val * n + c.val) / n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (j.val * n + c.val) % n = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have hbound : j.val * n + c.val < m * n := by
    have hj := j.isLt
    calc j.val * n + c.val < j.val * n + n := Nat.add_lt_add_left hc _
      _ = (j.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * n := Nat.mul_le_mul_right n hj
  have hj_eq : (⟨(j.val * n + c.val) / n, div_lt_of_lt_mul_comm hbound⟩ : Fin m) = j := Fin.ext hdiv
  have hc_eq : (⟨(j.val * n + c.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = c := Fin.ext hmod
  rw [hj_eq, hc_eq]

theorem flatten_unflatten {m n : Nat} (hn : 0 < n) (w : Vec (m * n)) :
    flattenVec hn (unflattenVec w) = w := by
  funext idx
  simp only [flattenVec, unflattenVec]
  congr 1
  apply Fin.ext
  have := Nat.div_add_mod idx.val n
  rw [Nat.mul_comm] at this
  exact this

theorem finSum_mul_flatten {m n : Nat} (f : Fin (m * n) → Int) :
    finSum f = finSum (fun j : Fin m => finSum (fun c : Fin n =>
      f ⟨j.val * n + c.val, by
        have hj := j.isLt; have hc := c.isLt
        calc j.val * n + c.val < j.val * n + n := Nat.add_lt_add_left hc _
          _ = (j.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ m * n := Nat.mul_le_mul_right n hj⟩)) := by
  induction m with
  | zero =>
    have h0 : 0 * n = 0 := Nat.zero_mul n
    have hcast : ∀ (p : Nat) (hp : p = 0) (g : Fin p → Int), finSum g = 0 := by
      intro p hp; subst hp; intro _; rfl
    rw [hcast (0 * n) h0 f]; rfl
  | succ m ih =>
    -- Split `Fin ((m + 1) * n)` into `Fin (m * n)` and `Fin n`
    have hsplit : ∀ (a b : Nat) (g : Fin (a + b) → Int),
        finSum g = finSum (fun i : Fin a => g ⟨i.val, by omega⟩) +
                   finSum (fun i : Fin b => g ⟨a + i.val, by omega⟩) := by
      intro a b
      induction b with
      | zero =>
        intro g; simp only [finSum, Int.add_zero]
        apply finSum_congr; intro i; rfl
      | succ b ihb =>
        intro g
        have hstep : finSum g = finSum (fun i : Fin (a + b) => g ⟨i.val, by have hi := i.isLt; omega⟩) +
                                g ⟨a + b, by omega⟩ := rfl
        rw [hstep, ihb (fun i : Fin (a + b) => g ⟨i.val, by have hi := i.isLt; omega⟩)]
        simp only [finSum, Fin.val_castSucc, Fin.val_last]
        omega
    have hmul : (m + 1) * n = m * n + n := by rw [Nat.add_mul, Nat.one_mul]
    let g : Fin (m * n + n) → Int := fun i => f ⟨i.val, by have hi := i.isLt; omega⟩
    have hfg : finSum f = finSum g := by
      have hcast : ∀ (p q : Nat) (hpq : p = q) (h : Fin p → Int),
          finSum h = finSum (fun i : Fin q => h ⟨i.val, by have hi := i.isLt; omega⟩) := by
        intro p q hpq; subst hpq; intro h; apply finSum_congr; intro i; rfl
      exact hcast ((m + 1) * n) (m * n + n) hmul f
    rw [hfg, hsplit (m * n) n g]
    simp only [finSum]
    rw [ih (fun i : Fin (m * n) => g ⟨i.val, by omega⟩)]
    rfl

/-- The `n × (m * n)` block-circulant matrix `[M(α_0) | ... | M(α_{m-1})]` for `∑_j α_j * ξ_j = γ`. -/
def blockCirculantMat {m n : Nat} (hn : 0 < n) (alphas : Fin m → CyclicGroupRing n) :
    Mat n (m * n) :=
  fun r col =>
    let j : Fin m := ⟨col.val / n, div_lt_of_lt_mul_comm col.isLt⟩
    let c : Fin n := ⟨col.val % n, Nat.mod_lt _ hn⟩
    circulantMat hn (alphas j) r c

theorem matVec_blockCirculant {m n : Nat} (hn : 0 < n)
    (alphas : Fin m → CyclicGroupRing n) (xis : Fin m → CyclicGroupRing n) (r : Fin n) :
    matVec (blockCirculantMat hn alphas) (flattenVec hn xis) r =
    finSum (fun j : Fin m => cgrMul hn (alphas j) (xis j) r) := by
  simp only [matVec]
  rw [finSum_mul_flatten]
  apply finSum_congr
  intro j
  rw [← matVec_circulantMat hn (alphas j) (xis j)]
  simp only [matVec]
  apply finSum_congr
  intro c
  simp only [blockCirculantMat, flattenVec]
  have hc := c.isLt
  have hdiv : (j.val * n + c.val) / n = j.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hmod : (j.val * n + c.val) % n = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have hbound : j.val * n + c.val < m * n := by
    have hj := j.isLt
    calc j.val * n + c.val < j.val * n + n := Nat.add_lt_add_left hc _
      _ = (j.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ m * n := Nat.mul_le_mul_right n hj
  have hj_eq : (⟨(j.val * n + c.val) / n, div_lt_of_lt_mul_comm hbound⟩ : Fin m) = j := Fin.ext hdiv
  have hc_eq : (⟨(j.val * n + c.val) % n, Nat.mod_lt _ hn⟩ : Fin n) = c := Fin.ext hmod
  rw [hj_eq, hc_eq]

/-- Complete solution structure for an `m`-variable linear Diophantine equation
    `∑_{j=0}^{m-1} A_j X_j = C` in `Z_n(I)`. -/
structure NeutrosophicLinearSolution (n m : Nat) where
  nullity : Nat
  particular : Fin m → NeutrosophicRing n
  basis : Fin nullity → (Fin m → NeutrosophicRing n)

def evalNeutrosophicSolution {n m : Nat} (sol : NeutrosophicLinearSolution n m)
    (t : Fin sol.nullity → Int) : Fin m → NeutrosophicRing n :=
  fun j => nrAdd (sol.particular j) (nrSum (fun k => nrSmul (t k) (sol.basis k j)))

/-- Scalar `1 × m` matrix for `∑_j a_0^{(j)} x_0^{(j)} = c_0`. -/
def scalarRowMat {n m : Nat} (A : Fin m → NeutrosophicRing n) : Mat 1 m :=
  fun _ j => phiScalar (A j)

def scalarTargetVec {n : Nat} (C : NeutrosophicRing n) : Vec 1 :=
  fun _ => phiScalar C

/-- Complete verified algorithm solving `∑_{j=0}^{m-1} A_j X_j = C` in `Z_n(I)`
    for arbitrary `n ≥ 1` and arbitrary `m ≥ 1`. -/
def solveNeutrosophicLinearDiophantine {n m : Nat} (hn : 0 < n)
    (A : Fin m → NeutrosophicRing n) (C : NeutrosophicRing n) :
    Option (NeutrosophicLinearSolution n m) :=
  let solS := solveIntSystem (scalarRowMat A) (scalarTargetVec C)
  let solC := solveIntSystem (blockCirculantMat hn (fun j => phiCGR hn (A j))) (phiCGR hn C)
  match solS, solC with
  | some s0, some s1 =>
    let d0 := s0.nullity
    let d1 := s1.nullity
    let part : Fin m → NeutrosophicRing n :=
      fun j => psi hn (s0.particular j) (unflattenVec s1.particular j)
    let bas : Fin (d0 + d1) → (Fin m → NeutrosophicRing n) :=
      fun k j =>
        if hk : k.val < d0 then
          psi hn (s0.basis ⟨k.val, hk⟩ j) (cgrZero n)
        else
          psi hn 0 (unflattenVec (s1.basis ⟨k.val - d0, by omega⟩) j)
    some { nullity := d0 + d1, particular := part, basis := bas }
  | _, _ => none

/-- Decoupling equivalence: `∑_j A_j X_j = C` in `Z_n(I)` iff both decoupled
    integer linear systems hold. -/
theorem linearDiophantine_decouple {n m : Nat} (hn : 0 < n)
    (A : Fin m → NeutrosophicRing n) (C : NeutrosophicRing n)
    (X : Fin m → NeutrosophicRing n) :
    nrSum (fun j => nrMul hn (A j) (X j)) = C ↔
    (matVec (scalarRowMat A) (fun j => phiScalar (X j)) = scalarTargetVec C ∧
     matVec (blockCirculantMat hn (fun j => phiCGR hn (A j)))
            (flattenVec hn (fun j => phiCGR hn (X j))) = phiCGR hn C) := by
  constructor
  · intro heq
    have hphi := congrArg phiScalar heq
    have hphiC := congrArg (phiCGR hn) heq
    have ⟨hs, hc⟩ := phi_nrSum hn (fun j => nrMul hn (A j) (X j))
    constructor
    · funext i
      simp only [matVec, scalarRowMat, scalarTargetVec]
      rw [← hphi, hs]
      apply finSum_congr; intro j; exact (phi_mul hn (A j) (X j)).1
    · funext r
      rw [matVec_blockCirculant hn, ← hphiC, hc r]
      apply finSum_congr; intro j
      exact (congrFun (phi_mul hn (A j) (X j)).2 r).symm
  · rintro ⟨hsSys, hcSys⟩
    have ⟨hs, hc⟩ := phi_nrSum hn (fun j => nrMul hn (A j) (X j))
    have hS : phiScalar (nrSum (fun j => nrMul hn (A j) (X j))) = phiScalar C := by
      rw [hs]
      have h0 := congrFun hsSys ⟨0, Nat.zero_lt_one⟩
      simp only [matVec, scalarRowMat, scalarTargetVec] at h0
      rw [← h0]
      apply finSum_congr; intro j; exact (phi_mul hn (A j) (X j)).1
    have hC : phiCGR hn (nrSum (fun j => nrMul hn (A j) (X j))) = phiCGR hn C := by
      funext r
      rw [hc r]
      have hr := congrFun hcSys r
      rw [matVec_blockCirculant hn] at hr
      rw [← hr]
      apply finSum_congr; intro j
      exact congrFun (phi_mul hn (A j) (X j)).2 r
    rw [← psi_phi hn (nrSum (fun j => nrMul hn (A j) (X j))), ← psi_phi hn C, hS, hC]

/-- **Main Theorem 1 (Decision Soundness & Completeness for Open Problem 10):**
    `solveNeutrosophicLinearDiophantine` returns `none` if and only if
    `∑_j A_j X_j = C` has no solution in `Z_n(I)^m`. -/
theorem solveNeutrosophicLinearDiophantine_none_iff {n m : Nat} (hn : 0 < n)
    (A : Fin m → NeutrosophicRing n) (C : NeutrosophicRing n) :
    solveNeutrosophicLinearDiophantine hn A C = none ↔
    ¬ ∃ X : Fin m → NeutrosophicRing n, nrSum (fun j => nrMul hn (A j) (X j)) = C := by
  unfold solveNeutrosophicLinearDiophantine
  have hS := solveIntSystem_none_iff (scalarRowMat A) (scalarTargetVec C)
  have hC := solveIntSystem_none_iff (blockCirculantMat hn (fun j => phiCGR hn (A j))) (phiCGR hn C)
  cases hs : solveIntSystem (scalarRowMat A) (scalarTargetVec C) with
  | none =>
    rw [hs] at hS
    simp only [true_iff]
    intro ⟨X, hX⟩
    have ⟨hxS, _⟩ := (linearDiophantine_decouple hn A C X).mp hX
    exact (hS.mp rfl) ⟨fun j => phiScalar (X j), hxS⟩
  | some s0 =>
    cases hc : solveIntSystem (blockCirculantMat hn (fun j => phiCGR hn (A j))) (phiCGR hn C) with
    | none =>
      rw [hc] at hC
      simp only [true_iff]
      intro ⟨X, hX⟩
      have ⟨_, hxC⟩ := (linearDiophantine_decouple hn A C X).mp hX
      exact (hC.mp rfl) ⟨flattenVec hn (fun j => phiCGR hn (X j)), hxC⟩
    | some s1 =>
      simp only [reduceCtorEq, false_iff, Classical.not_not]
      have ⟨hpartS, _, _, _⟩ := solveIntSystem_some_spec _ _ s0 hs
      have ⟨hpartC, _, _, _⟩ := solveIntSystem_some_spec _ _ s1 hc
      refine ⟨fun j => psi hn (s0.particular j) (unflattenVec s1.particular j), ?_⟩
      rw [linearDiophantine_decouple hn]
      constructor
      · have h1 : (fun j => phiScalar (psi hn (s0.particular j) (unflattenVec s1.particular j))) = s0.particular := by
          funext j; exact (phi_psi hn _ _).1
        rw [h1]; exact hpartS
      · have h2 : flattenVec hn (fun j => phiCGR hn (psi hn (s0.particular j) (unflattenVec s1.particular j))) = s1.particular := by
          have : (fun j => phiCGR hn (psi hn (s0.particular j) (unflattenVec s1.particular j))) = unflattenVec s1.particular := by
            funext j; exact (phi_psi hn _ _).2
          rw [this, flatten_unflatten hn]
        rw [h2]; exact hpartC

private theorem finSum_split_add {a b : Nat} (f : Fin (a + b) → Int) :
    finSum f = finSum (fun i : Fin a => f ⟨i.val, by have hi := i.isLt; omega⟩) +
               finSum (fun i : Fin b => f ⟨a + i.val, by have hi := i.isLt; omega⟩) := by
  induction b with
  | zero =>
    simp only [finSum, Int.add_zero]
    apply finSum_congr; intro i; rfl
  | succ b ih =>
    have hstep : finSum f = finSum (fun i : Fin (a + b) => f ⟨i.val, by have hi := i.isLt; omega⟩) +
                            f ⟨a + b, by omega⟩ := rfl
    rw [hstep, ih (fun i : Fin (a + b) => f ⟨i.val, by have hi := i.isLt; omega⟩)]
    simp only [finSum, Fin.val_castSucc, Fin.val_last]
    omega

/-- **Main Theorem 2 (Complete Soundness, Homogeneous Basis & Bijective Parameterization for Open Problem 10):**
    When `solveNeutrosophicLinearDiophantine hn A C = some sol`:
    1. `sol.particular` is a valid solution to `∑_j A_j X_j = C`,
    2. every `sol.basis k` is a homogeneous solution to `∑_j A_j B_j = 0`,
    3. every solution `X ∈ Z_n(I)^m` equals `evalNeutrosophicSolution sol t` for some `t : Fin sol.nullity → Int`,
    4. the parameterization `t ↦ evalNeutrosophicSolution sol t` is injective (hence a bijection!). -/
theorem solveNeutrosophicLinearDiophantine_some_spec {n m : Nat} (hn : 0 < n)
    (A : Fin m → NeutrosophicRing n) (C : NeutrosophicRing n)
    (sol : NeutrosophicLinearSolution n m)
    (hsol : solveNeutrosophicLinearDiophantine hn A C = some sol) :
    (nrSum (fun j => nrMul hn (A j) (sol.particular j)) = C) ∧
    (∀ k : Fin sol.nullity, nrSum (fun j => nrMul hn (A j) (sol.basis k j)) = nrZero n) ∧
    (∀ X : Fin m → NeutrosophicRing n,
      nrSum (fun j => nrMul hn (A j) (X j)) = C ↔
      ∃ t : Fin sol.nullity → Int, X = evalNeutrosophicSolution sol t) ∧
    (∀ t₁ t₂ : Fin sol.nullity → Int,
      evalNeutrosophicSolution sol t₁ = evalNeutrosophicSolution sol t₂ → t₁ = t₂) := by
  unfold solveNeutrosophicLinearDiophantine at hsol
  dsimp only at hsol
  cases hs : solveIntSystem (scalarRowMat A) (scalarTargetVec C) with
  | none => rw [hs] at hsol; simp at hsol
  | some s0 =>
    cases hc : solveIntSystem (blockCirculantMat hn (fun j => phiCGR hn (A j))) (phiCGR hn C) with
    | none => rw [hs, hc] at hsol; simp at hsol
    | some s1 =>
      rw [hs, hc] at hsol
      injection hsol with hsoleq
      subst hsoleq
      dsimp only
      have ⟨hpartS, hbasS, hiffS, hinjS⟩ := solveIntSystem_some_spec _ _ s0 hs
      have ⟨hpartC, hbasC, hiffC, hinjC⟩ := solveIntSystem_some_spec _ _ s1 hc
      let solRec : NeutrosophicLinearSolution n m :=
        { nullity := s0.nullity + s1.nullity
          particular := fun j => psi hn (s0.particular j) (unflattenVec s1.particular j)
          basis := fun k j =>
            if hk : k.val < s0.nullity then
              psi hn (s0.basis ⟨k.val, hk⟩ j) (cgrZero n)
            else
              psi hn 0 (unflattenVec (s1.basis ⟨k.val - s0.nullity, by omega⟩) j) }
      -- Compute `phiScalar` and `phiCGR` of `evalNeutrosophicSolution solRec t`
      have heval_phi : ∀ (t : Fin (s0.nullity + s1.nullity) → Int),
          (fun j => phiScalar (evalNeutrosophicSolution solRec t j)) =
            evalIntSolution s0 (fun i => t ⟨i.val, by omega⟩) ∧
          flattenVec hn (fun j => phiCGR hn (evalNeutrosophicSolution solRec t j)) =
            evalIntSolution s1 (fun i => t ⟨s0.nullity + i.val, by omega⟩) := by
        intro t
        constructor
        · funext j
          simp only [evalNeutrosophicSolution, evalIntSolution, solRec]
          rw [(phi_add hn _ _).1, (phi_psi hn _ _).1, (phi_nrSum hn _).1]
          congr 1
          rw [finSum_split_add]
          have h2 : finSum (fun i : Fin s1.nullity =>
              phiScalar (nrSmul (t ⟨s0.nullity + i.val, by omega⟩)
                (if hk : s0.nullity + i.val < s0.nullity then
                  psi hn (s0.basis ⟨s0.nullity + i.val, hk⟩ j) (cgrZero n)
                else
                  psi hn 0 (unflattenVec (s1.basis ⟨s0.nullity + i.val - s0.nullity, by omega⟩) j)))) = 0 := by
            apply finSum_eq_zero_of_all_zero
            intro i
            have hnotlt : ¬ (s0.nullity + i.val < s0.nullity) := by omega
            simp only [hnotlt, ↓reduceDIte]
            rw [(phi_smul hn _ _).1, (phi_psi hn _ _).1, Int.mul_zero]
          rw [h2, Int.add_zero]
          apply finSum_congr
          intro i
          have hlt : i.val < s0.nullity := i.isLt
          simp only [hlt, ↓reduceDIte]
          rw [(phi_smul hn _ _).1, (phi_psi hn _ _).1]
        · funext idx
          simp only [flattenVec, evalNeutrosophicSolution, evalIntSolution, solRec]
          let j : Fin m := ⟨idx.val / n, div_lt_of_lt_mul_comm idx.isLt⟩
          let r : Fin n := ⟨idx.val % n, Nat.mod_lt _ hn⟩
          have hidx : j.val * n + r.val = idx.val := by
            dsimp only [j, r]; have := Nat.div_add_mod idx.val n; rw [Nat.mul_comm] at this; exact this
          rw [(phi_add hn _ _).2]
          simp only [cgrAdd]
          rw [(phi_psi hn _ _).2, (phi_nrSum hn _).2 r]
          have hpart_eq : unflattenVec s1.particular j r = s1.particular idx := by
            simp only [unflattenVec]; congr 1; exact Fin.ext hidx
          rw [hpart_eq]
          congr 1
          rw [finSum_split_add]
          have h1 : finSum (fun i : Fin s0.nullity =>
              phiCGR hn (nrSmul (t ⟨i.val, by omega⟩)
                (if hk : i.val < s0.nullity then
                  psi hn (s0.basis ⟨i.val, hk⟩ j) (cgrZero n)
                else
                  psi hn 0 (unflattenVec (s1.basis ⟨i.val - s0.nullity, by omega⟩) j))) r) = 0 := by
            apply finSum_eq_zero_of_all_zero
            intro i
            have hlt : i.val < s0.nullity := i.isLt
            simp only [hlt, ↓reduceDIte]
            rw [(phi_smul hn _ _).2]
            simp only [cgrSmul]
            rw [(phi_psi hn _ _).2]
            simp [cgrZero]
          rw [h1, Int.zero_add]
          apply finSum_congr
          intro i
          have hnotlt : ¬ (s0.nullity + i.val < s0.nullity) := by omega
          simp only [hnotlt, ↓reduceDIte]
          rw [(phi_smul hn _ _).2]
          simp only [cgrSmul]
          rw [(phi_psi hn _ _).2]
          simp only [unflattenVec]
          congr 1
          have hi_eq : (⟨s0.nullity + i.val - s0.nullity, by omega⟩ : Fin s1.nullity) = i :=
            Fin.ext (by simp)
          rw [hi_eq]
          congr 1
          exact Fin.ext hidx
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- 1. Particular solution validity
        rw [linearDiophantine_decouple hn]
        constructor
        · have h1 : (fun j => phiScalar (solRec.particular j)) = s0.particular := by
            funext j; exact (phi_psi hn _ _).1
          rw [h1]; exact hpartS
        · have h2 : flattenVec hn (fun j => phiCGR hn (solRec.particular j)) = s1.particular := by
            have : (fun j => phiCGR hn (solRec.particular j)) = unflattenVec s1.particular := by
              funext j; exact (phi_psi hn _ _).2
            rw [this, flatten_unflatten hn]
          rw [h2]; exact hpartC
      · -- 2. Homogeneous basis validity
        intro k
        rw [linearDiophantine_decouple hn]
        by_cases hk : k.val < s0.nullity
        · constructor
          · have h1 : (fun j => phiScalar (solRec.basis k j)) = s0.basis ⟨k.val, hk⟩ := by
              funext j; simp only [solRec, hk, ↓reduceDIte]; exact (phi_psi hn _ _).1
            rw [h1, hbasS ⟨k.val, hk⟩]; funext i; rfl
          · have h2 : flattenVec hn (fun j => phiCGR hn (solRec.basis k j)) = vecZero (m * n) := by
              funext idx; simp only [flattenVec, solRec, hk, ↓reduceDIte]
              rw [(phi_psi hn _ _).2]; rfl
            rw [h2, matVec_zero]; funext r; exact (congrFun (phi_zero hn).2 r).symm
        · constructor
          · have h1 : (fun j => phiScalar (solRec.basis k j)) = vecZero m := by
              funext j; simp only [solRec, hk, ↓reduceDIte]; exact (phi_psi hn _ _).1
            rw [h1, matVec_zero]; funext i; rfl
          · have h2 : flattenVec hn (fun j => phiCGR hn (solRec.basis k j)) =
                      s1.basis ⟨k.val - s0.nullity, by omega⟩ := by
              have : (fun j => phiCGR hn (solRec.basis k j)) =
                     unflattenVec (s1.basis ⟨k.val - s0.nullity, by omega⟩) := by
                funext j; simp only [solRec, hk, ↓reduceDIte]; exact (phi_psi hn _ _).2
              rw [this, flatten_unflatten hn]
            rw [h2, hbasC ⟨k.val - s0.nullity, by omega⟩]
            funext r; exact (congrFun (phi_zero hn).2 r).symm
      · -- 3. Completeness of parameterization
        intro X
        rw [linearDiophantine_decouple hn]
        constructor
        · rintro ⟨hXS, hXC⟩
          rcases (hiffS _).mp hXS with ⟨t0, ht0⟩
          rcases (hiffC _).mp hXC with ⟨t1, ht1⟩
          let t : Fin (s0.nullity + s1.nullity) → Int :=
            fun k => if hk : k.val < s0.nullity then t0 ⟨k.val, hk⟩ else t1 ⟨k.val - s0.nullity, by omega⟩
          refine ⟨t, ?_⟩
          have ⟨hES, hEC⟩ := heval_phi t
          have ht0_eq : (fun i : Fin s0.nullity => t ⟨i.val, by omega⟩) = t0 := by
            funext i; simp only [t, i.isLt, ↓reduceDIte]
          have ht1_eq : (fun i : Fin s1.nullity => t ⟨s0.nullity + i.val, by omega⟩) = t1 := by
            funext i
            have hnotlt : ¬ (s0.nullity + i.val < s0.nullity) := by omega
            simp only [t, hnotlt, ↓reduceDIte]
            congr 1; apply Fin.ext; simp
          rw [ht0_eq] at hES
          rw [ht1_eq] at hEC
          funext j
          rw [← psi_phi hn (X j), ← psi_phi hn (evalNeutrosophicSolution solRec t j)]
          have hSc : phiScalar (X j) = phiScalar (evalNeutrosophicSolution solRec t j) := by
            rw [congrFun ht0 j, ← congrFun hES j]
          have hCg : phiCGR hn (X j) = phiCGR hn (evalNeutrosophicSolution solRec t j) := by
            have hflat : flattenVec hn (fun j => phiCGR hn (X j)) =
                         flattenVec hn (fun j => phiCGR hn (evalNeutrosophicSolution solRec t j)) := by
              rw [ht1, ← hEC]
            have hunf := congrArg unflattenVec hflat
            rw [unflatten_flatten hn, unflatten_flatten hn] at hunf
            exact congrFun hunf j
          rw [hSc, hCg]
        · rintro ⟨t, rfl⟩
          have ⟨hES, hEC⟩ := heval_phi t
          exact ⟨(hiffS _).mpr ⟨_, hES⟩, (hiffC _).mpr ⟨_, hEC⟩⟩
      · -- 4. Injectivity of parameterization
        intro t₁ t₂ heq
        have ⟨hS1, hC1⟩ := heval_phi t₁
        have ⟨hS2, hC2⟩ := heval_phi t₂
        have heqS : evalIntSolution s0 (fun i => t₁ ⟨i.val, by omega⟩) =
                    evalIntSolution s0 (fun i => t₂ ⟨i.val, by omega⟩) := by
          rw [← hS1, ← hS2, heq]
        have heqC : evalIntSolution s1 (fun i => t₁ ⟨s0.nullity + i.val, by omega⟩) =
                    evalIntSolution s1 (fun i => t₂ ⟨s0.nullity + i.val, by omega⟩) := by
          rw [← hC1, ← hC2, heq]
        have ht0 := hinjS _ _ heqS
        have ht1 := hinjC _ _ heqC
        funext k
        by_cases hk : k.val < s0.nullity
        · exact congrFun ht0 ⟨k.val, hk⟩
        · have h := congrFun ht1 ⟨k.val - s0.nullity, by omega⟩
          have hidx : (⟨s0.nullity + (k.val - s0.nullity), by omega⟩ : Fin (s0.nullity + s1.nullity)) = k :=
            Fin.ext (by simp; omega)
          rwa [hidx] at h

/-- **Corollary (Linear Congruences in `Z_n(I)`):**
    `A X ≡ B (mod M)` (i.e., `∃ Y, A X - M Y = B`) is equivalent to the 2-variable linear
    Diophantine equation `A X + (-M) Y = B`, hence completely decided by
    `solveNeutrosophicLinearDiophantine`. -/
def nrCongruent {n : Nat} (hn : 0 < n) (X Y M : NeutrosophicRing n) : Prop :=
  ∃ Q : NeutrosophicRing n, nrSub X Y = nrMul hn M Q

theorem linearCongruence_iff_linearDiophantine {n : Nat} (hn : 0 < n)
    (A B M : NeutrosophicRing n) :
    (∃ X : NeutrosophicRing n, nrCongruent hn (nrMul hn A X) B M) ↔
    (∃ V : Fin 2 → NeutrosophicRing n,
      nrSum (fun j : Fin 2 => nrMul hn (if j.val = 0 then A else nrNeg M) (V j)) = B) := by
  have hsum2 : ∀ (f : Fin 2 → NeutrosophicRing n),
      nrSum f = nrAdd (nrAdd (nrZero n) (f ⟨0, by omega⟩)) (f ⟨1, by omega⟩) := fun _ => rfl
  have h10 : ¬ ((1 : Nat) = 0) := by decide
  constructor
  · rintro ⟨X, Q, hQ⟩
    refine ⟨fun j => if j.val = 0 then X else Q, ?_⟩
    rw [hsum2]
    dsimp only
    simp only [↓reduceIte, h10]
    apply NeutrosophicRing.ext
    · have hs := congrArg NeutrosophicRing.scalar hQ
      simp only [nrAdd, nrZero, nrSub, nrMul, nrNeg, Int.zero_add, Int.neg_mul] at hs ⊢
      omega
    · funext r
      have hi := congrFun (congrArg NeutrosophicRing.indet hQ) r
      simp only [nrAdd, nrZero, nrSub, nrMul, nrNeg, Int.zero_add, Int.neg_mul] at hi ⊢
      have hnegSum : finSum (fun i : Fin n =>
          -(M.indet i * Q.indet ⟨(r.val + 2 * n - i.val - 1) % n, Nat.mod_lt _ hn⟩)) =
          -finSum (fun i : Fin n =>
            M.indet i * Q.indet ⟨(r.val + 2 * n - i.val - 1) % n, Nat.mod_lt _ hn⟩) :=
        finSum_neg _
      rw [hnegSum]
      omega
  · rintro ⟨V, hV⟩
    refine ⟨V ⟨0, by omega⟩, V ⟨1, by omega⟩, ?_⟩
    rw [hsum2] at hV
    dsimp only at hV
    simp only [↓reduceIte, h10] at hV
    apply NeutrosophicRing.ext
    · have hs := congrArg NeutrosophicRing.scalar hV
      simp only [nrAdd, nrZero, nrSub, nrMul, nrNeg, Int.zero_add, Int.neg_mul] at hs ⊢
      omega
    · funext r
      have hi := congrFun (congrArg NeutrosophicRing.indet hV) r
      simp only [nrAdd, nrZero, nrSub, nrMul, nrNeg, Int.zero_add, Int.neg_mul] at hi ⊢
      have hnegSum : finSum (fun i : Fin n =>
          -(M.indet i * (V ⟨1, by omega⟩).indet ⟨(r.val + 2 * n - i.val - 1) % n, Nat.mod_lt _ hn⟩)) =
          -finSum (fun i : Fin n =>
            M.indet i * (V ⟨1, by omega⟩).indet ⟨(r.val + 2 * n - i.val - 1) % n, Nat.mod_lt _ hn⟩) :=
        finSum_neg _
      rw [hnegSum] at hi
      omega

/-! ## Section 7: Exact Bézout / GCD Obstruction Dichotomy (`n = 1` vs `n ≥ 2`) -/

def nrDivides {n : Nat} (hn : 0 < n) (D A : NeutrosophicRing n) : Prop :=
  ∃ Q : NeutrosophicRing n, nrMul hn D Q = A

def nrIsUnit {n : Nat} (hn : 0 < n) (U : NeutrosophicRing n) : Prop :=
  ∃ V : NeutrosophicRing n, nrMul hn U V = nrOne n

/-- The classical Bézout / common-divisor solvability criterion for 2-variable linear
    Diophantine equations in `Z_n(I)`: whenever every common divisor of `A, B` divides `C`,
    the equation `A X + B Y = C` is solvable in `Z_n(I)`. -/
def BezoutCriterionHolds (n : Nat) (hn : 0 < n) : Prop :=
  ∀ A B C : NeutrosophicRing n,
    (∀ D : NeutrosophicRing n, nrDivides hn D A → nrDivides hn D B → nrDivides hn D C) →
    ∃ X Y : NeutrosophicRing n, nrAdd (nrMul hn A X) (nrMul hn B Y) = C

/-- Helper: smallest divisor `≥ 2` of any `n ≥ 2` is prime. -/
private def minDivAux (n d fuel : Nat) : Nat :=
  match fuel with
  | 0 => n
  | fuel' + 1 => if n % d = 0 then d else minDivAux n (d + 1) fuel'

private theorem minDivAux_spec (n d fuel : Nat) (hn2 : 2 ≤ n) (hd : 2 ≤ d) (hnd : d + fuel ≥ n)
    (hmin : ∀ k, 2 ≤ k → k < d → n % k ≠ 0) :
    let p := minDivAux n d fuel
    2 ≤ p ∧ p ∣ n ∧ (∀ k, 2 ≤ k → k < p → n % k ≠ 0) := by
  induction fuel generalizing d with
  | zero =>
    simp only [minDivAux]
    refine ⟨hn2, Nat.dvd_refl n, fun k hk1 hk2 => hmin k hk1 (by omega)⟩
  | succ fuel' ih =>
    simp only [minDivAux]
    by_cases hmod : n % d = 0
    · simp only [hmod, ↓reduceIte]
      exact ⟨hd, Nat.dvd_of_mod_eq_zero hmod, hmin⟩
    · simp only [hmod, ↓reduceIte]
      apply ih (d + 1) (by omega) (by omega)
      intro k hk1 hk2
      by_cases hkd : k = d
      · subst hkd; exact hmod
      · exact hmin k hk1 (by omega)

private theorem exists_prime_factor (n : Nat) (hn : 2 ≤ n) :
    ∃ p : Nat, 2 ≤ p ∧ p ∣ n ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p := by
  let p := minDivAux n 2 n
  have ⟨hp2, hpdvd, hpmin⟩ := minDivAux_spec n 2 n hn (Nat.le_refl 2) (by omega) (fun k hk1 hk2 => by omega)
  refine ⟨p, hp2, hpdvd, fun d hdvd => ?_⟩
  by_cases hd0 : d = 0
  · subst hd0; rcases hdvd with ⟨q, hq⟩; simp at hq; omega
  · by_cases hd1 : d = 1
    · exact Or.inl hd1
    · by_cases hdp : d = p
      · exact Or.inr hdp
      · exfalso
        have hdlt : d < p := by
          have hle := Nat.le_of_dvd (by omega) hdvd
          omega
        have hdn : d ∣ n := Nat.dvd_trans hdvd hpdvd
        exact hpmin d (by omega) hdlt (Nat.mod_eq_zero_of_dvd hdn)

/-- Element `1 - g` in `Z[C_n]` for `n ≥ 2`. -/
private def cgrOneMinusG (n : Nat) : CyclicGroupRing n :=
  fun k => if k.val = 0 then 1 else if k.val = 1 then -1 else 0

/-- Norm element `N = 1 + g + ... + g^{n-1}` in `Z[C_n]`. -/
private def cgrNorm (n : Nat) : CyclicGroupRing n := fun _ => 1

/-- Partial sum `s_j = ∑_{i=0}^j r_i` used to factor `r ∈ ker(ε)` as `(1 - g) * s`. -/
private def prefixSum {n : Nat} (r : CyclicGroupRing n) (j : Fin n) : Int :=
  finSum (fun i : Fin n => if i.val ≤ j.val then r i else 0)

private theorem cgrMul_oneMinusG_coeff {n : Nat} (hn : 2 ≤ n) (u : CyclicGroupRing n) (r : Fin n) :
    cgrMul (by omega) (cgrOneMinusG n) u r =
    u r - u ⟨(r.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩ := by
  have hn0 : 0 < n := by omega
  simp only [cgrMul, cgrOneMinusG]
  have hsplit : finSum (fun j : Fin n =>
      (if j.val = 0 then (1 : Int) else if j.val = 1 then -1 else 0) *
      u ⟨(r.val + n - j.val) % n, Nat.mod_lt _ hn0⟩) =
      finSum (fun j : Fin n =>
        (if j = ⟨0, hn0⟩ then u r else 0) +
        (if j = ⟨1, by omega⟩ then -u ⟨(r.val + n - 1) % n, Nat.mod_lt _ hn0⟩ else 0)) := by
    apply finSum_congr
    intro j
    by_cases hj0 : j.val = 0
    · have hjeq0 : j = ⟨0, hn0⟩ := Fin.ext hj0
      have hjne1 : j ≠ ⟨1, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
      have hidx : (⟨(r.val + n - j.val) % n, Nat.mod_lt _ hn0⟩ : Fin n) = r := by
        apply Fin.ext; simp only [hj0]
        have : r.val + n - 0 = r.val + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      rw [ite_eq_left hj0, ite_eq_left hjeq0, ite_eq_right hjne1, Int.one_mul, Int.add_zero, hidx]
    · have hjne0 : j ≠ ⟨0, hn0⟩ := fun heq => hj0 (congrArg Fin.val heq)
      by_cases hj1 : j.val = 1
      · have hjeq1 : j = ⟨1, by omega⟩ := Fin.ext hj1
        rw [ite_eq_right hj0, ite_eq_left hj1, ite_eq_right hjne0, ite_eq_left hjeq1,
            Int.zero_add, Int.neg_mul, Int.one_mul]
        congr 2; apply Fin.ext; simp only [hj1]
      · have hjne1 : j ≠ ⟨1, by omega⟩ := fun heq => hj1 (congrArg Fin.val heq)
        rw [ite_eq_right hj0, ite_eq_right hj1, ite_eq_right hjne0, ite_eq_right hjne1]
        simp
  rw [hsplit, finSum_add, finSum_ite_eq, finSum_ite_eq]
  omega

private theorem cgrAug_oneMinusG {n : Nat} (hn : 2 ≤ n) :
    cgrAug (cgrOneMinusG n) = 0 := by
  have hn0 : 0 < n := by omega
  unfold cgrAug cgrOneMinusG
  have hsplit : finSum (fun k : Fin n => if k.val = 0 then (1 : Int) else if k.val = 1 then -1 else 0) =
      finSum (fun k : Fin n => (if k = ⟨0, hn0⟩ then (1 : Int) else 0) +
                               (if k = ⟨1, by omega⟩ then (-1 : Int) else 0)) := by
    apply finSum_congr; intro k
    by_cases hk0 : k.val = 0
    · have h0 : k = ⟨0, hn0⟩ := Fin.ext hk0
      have h1 : k ≠ ⟨1, by omega⟩ := fun heq => by have := congrArg Fin.val heq; simp at this; omega
      rw [ite_eq_left hk0, ite_eq_left h0, ite_eq_right h1, Int.add_zero]
    · by_cases hk1 : k.val = 1
      · have h1 : k = ⟨1, by omega⟩ := Fin.ext hk1
        have h0 : k ≠ ⟨0, hn0⟩ := fun heq => hk0 (congrArg Fin.val heq)
        rw [ite_eq_right hk0, ite_eq_left hk1, ite_eq_right h0, ite_eq_left h1, Int.zero_add]
      · have h0 : k ≠ ⟨0, hn0⟩ := fun heq => hk0 (congrArg Fin.val heq)
        have h1 : k ≠ ⟨1, by omega⟩ := fun heq => hk1 (congrArg Fin.val heq)
        rw [ite_eq_right hk0, ite_eq_right hk1, ite_eq_right h0, ite_eq_right h1, Int.add_zero]
  rw [hsplit, finSum_add, finSum_ite_eq, finSum_ite_eq]
  omega

private theorem ker_aug_eq_oneMinusG {n : Nat} (hn : 2 ≤ n) (r : CyclicGroupRing n)
    (haug : cgrAug r = 0) :
    cgrMul (by omega) (cgrOneMinusG n) (prefixSum r) = r := by
  have hn0 : 0 < n := by omega
  funext j
  have hjlt := j.isLt
  rw [cgrMul_oneMinusG_coeff hn]
  simp only [prefixSum]
  by_cases hj0 : j.val = 0
  · have hprevVal : (j.val + n - 1) % n = n - 1 := by
      rw [hj0, Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    have hfull : finSum (fun i : Fin n => if i.val ≤ (j.val + n - 1) % n then r i else 0) = cgrAug r := by
      simp only [cgrAug]
      apply finSum_congr; intro i
      have hle : i.val ≤ (j.val + n - 1) % n := by rw [hprevVal]; have hi := i.isLt; omega
      rw [ite_eq_left hle]
    rw [hfull, haug, Int.sub_zero]
    rw [finSum_congr (g := fun i : Fin n => if i = j then r j else 0)]
    · exact finSum_ite_eq j (r j)
    · intro i
      by_cases hij : i = j
      · subst hij; simp
      · have hne : ¬ (i.val ≤ j.val) := by
          have : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
          omega
        simp [hij, hne]
  · have hprevVal : (j.val + n - 1) % n = j.val - 1 := by
      have hadd : j.val + n - 1 = (j.val - 1) + n := by omega
      conv => lhs; rw [hadd]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [← finSum_sub]
    rw [finSum_congr (g := fun i : Fin n => if i = j then r j else 0)]
    · exact finSum_ite_eq j (r j)
    · intro i
      by_cases hij : i = j
      · subst hij
        have hnot : ¬ (i.val ≤ (i.val + n - 1) % n) := by rw [hprevVal]; omega
        rw [ite_eq_left (Nat.le_refl i.val), ite_eq_right hnot, ite_eq_left rfl, Int.sub_zero]
      · by_cases hle : i.val ≤ j.val
        · have hle' : i.val ≤ (j.val + n - 1) % n := by
            rw [hprevVal]
            have : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
            omega
          rw [ite_eq_left hle, ite_eq_left hle', ite_eq_right hij, Int.sub_self]
        · have hnot : ¬ (i.val ≤ (j.val + n - 1) % n) := by rw [hprevVal]; omega
          rw [ite_eq_right hle, ite_eq_right hnot, ite_eq_right hij, Int.sub_self]

private theorem ann_oneMinusG_const {n : Nat} (hn : 2 ≤ n) (z : CyclicGroupRing n)
    (hz : cgrMul (by omega) (cgrOneMinusG n) z = cgrZero n) :
    z = cgrSmul (z ⟨0, by omega⟩) (cgrNorm n) := by
  have hn0 : 0 < n := by omega
  have hstep : ∀ k : Nat, (hk : k < n) → z ⟨k, hk⟩ = z ⟨0, hn0⟩ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have h0 := congrFun hz ⟨k + 1, hk⟩
      rw [cgrMul_oneMinusG_coeff hn] at h0
      simp only [cgrZero] at h0
      have hprev : (⟨(k + 1 + n - 1) % n, Nat.mod_lt _ hn0⟩ : Fin n) = ⟨k, by omega⟩ := by
        apply Fin.ext; simp only
        have hadd : k + 1 + n - 1 = k + n := by omega
        conv => lhs; rw [hadd]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hprev] at h0
      have hzk : z ⟨k + 1, hk⟩ = z ⟨k, by omega⟩ := by omega
      rw [hzk, ih (by omega)]
  funext j
  simp only [cgrSmul, cgrNorm, Int.mul_one]
  exact hstep j.val j.isLt

private theorem cgrMul_norm {n : Nat} (hn : 0 < n) (d : CyclicGroupRing n) :
    cgrMul hn d (cgrNorm n) = cgrSmul (cgrAug d) (cgrNorm n) := by
  funext r
  simp only [cgrMul, cgrNorm, cgrSmul, cgrAug, Int.mul_one]

private theorem cgrAug_norm (n : Nat) : cgrAug (cgrNorm n) = (n : Int) := by
  unfold cgrAug cgrNorm
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum, ih]
    omega

/-- **Main Theorem 3 (Exact Bézout / GCD Obstruction Dichotomy for Open Problem 10):**
    The classical common-divisor / Bézout solvability criterion for linear Diophantine
    equations `A X + B Y = C` holds in `Z_n(I)` if and only if `n = 1`. -/
theorem bezoutCriterion_iff_n_eq_one (n : Nat) (hn : 0 < n) :
    BezoutCriterionHolds n hn ↔ n = 1 := by
  constructor
  · -- Direction 1: `BezoutCriterionHolds n hn → n = 1`
    intro hBez
    by_cases hn1 : n = 1
    · exact hn1
    · exfalso
      have hn2 : 2 ≤ n := by omega
      obtain ⟨p, hp2, hpdvd, hpprime⟩ := exists_prime_factor n hn2
      let pElem : CyclicGroupRing n := cgrSmul (p : Int) (cgrOne n)
      let A : NeutrosophicRing n := psi hn 1 pElem
      let B : NeutrosophicRing n := psi hn 0 (cgrOneMinusG n)
      let C : NeutrosophicRing n := nrOne n
      -- Step 1: Every common divisor `D` of `A` and `B` is a unit (hence divides `C`)
      have hAllUnit : ∀ D : NeutrosophicRing n,
          nrDivides hn D A → nrDivides hn D B → nrDivides hn D C := by
        intro D ⟨Q, hQ⟩ ⟨R, hR⟩
        let d0 := phiScalar D
        let d := phiCGR hn D
        let q := phiCGR hn Q
        let r := phiCGR hn R
        have hd0 : d0 * phiScalar Q = 1 := by
          have := congrArg phiScalar hQ
          rw [(phi_mul hn D Q).1, (phi_psi hn 1 pElem).1] at this
          exact this
        have hdq : cgrMul hn d q = pElem := by
          have := congrArg (phiCGR hn) hQ
          rw [(phi_mul hn D Q).2, (phi_psi hn 1 pElem).2] at this
          exact this
        have hdr : cgrMul hn d r = cgrOneMinusG n := by
          have := congrArg (phiCGR hn) hR
          rw [(phi_mul hn D R).2, (phi_psi hn 0 (cgrOneMinusG n)).2] at this
          exact this
        -- Apply augmentation `ε`
        have haugP : cgrAug pElem = (p : Int) := by
          unfold cgrAug; dsimp only [pElem]; unfold cgrSmul
          rw [finSum_mul_left, ← cgrAug, cgrAug_one hn, Int.mul_one]
        have haug_dq : cgrAug d * cgrAug q = (p : Int) := by
          rw [← cgrAug_mul hn, hdq, haugP]
        have haug_dr : cgrAug d * cgrAug r = 0 := by
          rw [← cgrAug_mul hn, hdr, cgrAug_oneMinusG hn2]
        have haug_d_ne : cgrAug d ≠ 0 := by
          intro h0; rw [h0, Int.zero_mul] at haug_dq; omega
        have haug_r : cgrAug r = 0 := by
          rcases Int.mul_eq_zero.mp haug_dr with h1 | h2
          · exact absurd h1 haug_d_ne
          · exact h2
        -- Factor `r = (1 - g) * s`
        let s : CyclicGroupRing n := prefixSum r
        have hrs : cgrMul hn (cgrOneMinusG n) s = r := ker_aug_eq_oneMinusG hn2 r haug_r
        -- `(1 - g) * (1 - d * s) = 0`
        let z : CyclicGroupRing n := cgrSub (cgrOne n) (cgrMul hn d s)
        have h1gz : cgrMul hn (cgrOneMinusG n) z = cgrZero n := by
          have hmul_sub : ∀ u v w : CyclicGroupRing n,
              cgrMul hn u (cgrSub v w) = cgrSub (cgrMul hn u v) (cgrMul hn u w) := by
            intro u v w; funext k; simp only [cgrMul, cgrSub]
            rw [finSum_congr (g := fun j : Fin n =>
              u j * v ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hn⟩ -
              u j * w ⟨(k.val + n - j.val) % n, Nat.mod_lt _ hn⟩)]
            · exact finSum_sub _ _
            · intro j; exact Int.mul_sub _ _ _
          rw [hmul_sub, cgrMul_one_right hn]
          have hassoc : cgrMul hn (cgrOneMinusG n) (cgrMul hn d s) = cgrOneMinusG n := by
            rw [← cgrMul_assoc hn, cgrMul_comm hn (cgrOneMinusG n) d, cgrMul_assoc hn, hrs, hdr]
          rw [hassoc]
          funext k; simp [cgrSub, cgrZero]
        have hzNorm := ann_oneMinusG_const hn2 z h1gz
        let kInt : Int := z ⟨0, hn⟩
        -- Apply augmentation to `1 - d * s = kInt • N`
        have haugZ : 1 - cgrAug d * cgrAug s = kInt * (n : Int) := by
          have hL : cgrAug z = 1 - cgrAug d * cgrAug s := by
            unfold cgrAug; dsimp only [z]; unfold cgrSub
            rw [finSum_sub, ← cgrAug, ← cgrAug, cgrAug_one hn, cgrAug_mul hn]
            rfl
          have hR : cgrAug (cgrSmul kInt (cgrNorm n)) = kInt * (n : Int) := by
            unfold cgrAug cgrSmul
            rw [finSum_mul_left, ← cgrAug, cgrAug_norm n]
          rw [← hL, ← hR, hzNorm]
        -- Since `p ∣ n` and `cgrAug d ∣ p` with `p` prime, `cgrAug d = ±1`
        have hnatDvd : (cgrAug d).natAbs ∣ p := by
          refine ⟨(cgrAug q).natAbs, ?_⟩
          have hmulAbs : (cgrAug d * cgrAug q).natAbs = (cgrAug d).natAbs * (cgrAug q).natAbs :=
            Int.natAbs_mul _ _
          rw [haug_dq] at hmulAbs
          simpa using hmulAbs
        have haug_d_pm1 : cgrAug d = 1 ∨ cgrAug d = -1 := by
          rcases hpprime (cgrAug d).natAbs hnatDvd with h1 | hp_eq
          · omega
          · exfalso
            -- `p ∣ cgrAug d` and `p ∣ n` contradict `1 - cgrAug d * cgrAug s = kInt * n`
            rcases hpdvd with ⟨m, hm⟩
            have hpn : (n : Int) = (p : Int) * (m : Int) := by exact_mod_cast hm
            have hpd : (p : Int) ∣ cgrAug d := by
              by_cases hneg : cgrAug d < 0
              · refine ⟨-1, ?_⟩; omega
              · refine ⟨1, ?_⟩; omega
            rcases hpd with ⟨t, ht⟩
            rw [ht, hpn] at haugZ
            have h1dvd : (p : Int) ∣ 1 := by
              refine ⟨t * cgrAug s + kInt * (m : Int), ?_⟩
              have h1 : (p : Int) * (t * cgrAug s + kInt * (m : Int)) =
                        (p : Int) * t * cgrAug s + kInt * ((p : Int) * (m : Int)) := by
                rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (p : Int) kInt,
                    Int.mul_assoc kInt (p : Int) (m : Int)]
              omega
            rcases h1dvd with ⟨u, hu⟩
            have h1abs : (1 : Nat) = p * u.natAbs := by
              have := congrArg Int.natAbs hu
              rw [Int.natAbs_mul] at this
              simpa using this
            have hu_pos : 0 < u.natAbs := by
              by_cases hu0 : u.natAbs = 0
              · rw [hu0, Nat.mul_zero] at h1abs; omega
              · omega
            have : 2 ≤ p * u.natAbs := Nat.le_trans hp2 (Nat.le_mul_of_pos_right p hu_pos)
            omega
        -- Explicit inverse of `d` in `Z[C_n]`: `v = s + (kInt * cgrAug d) • N`
        let v : CyclicGroupRing n := cgrAdd s (cgrSmul (kInt * cgrAug d) (cgrNorm n))
        have hdv : cgrMul hn d v = cgrOne n := by
          rw [cgrMul_add_right hn]
          have hsmulMul : cgrMul hn d (cgrSmul (kInt * cgrAug d) (cgrNorm n)) =
                          cgrSmul (kInt * cgrAug d) (cgrMul hn d (cgrNorm n)) := by
            funext idx; simp only [cgrMul, cgrSmul]
            rw [← finSum_mul_left]
            apply finSum_congr; intro j
            rw [← Int.mul_assoc, Int.mul_comm (d j) (kInt * cgrAug d), Int.mul_assoc]
          rw [hsmulMul, cgrMul_norm hn]
          have hsq : cgrAug d * cgrAug d = 1 := by
            rcases haug_d_pm1 with h1 | h1 <;> rw [h1] <;> decide
          have hnormTerm : cgrSmul (kInt * cgrAug d) (cgrSmul (cgrAug d) (cgrNorm n)) =
                           cgrSmul kInt (cgrNorm n) := by
            funext idx; simp only [cgrSmul, cgrNorm, Int.mul_one]
            rw [Int.mul_assoc, hsq, Int.mul_one]
          rw [hnormTerm, ← hzNorm]
          funext idx; simp only [cgrAdd, z, cgrSub]; omega
        -- Lift inverse `(phiScalar Q, v)` back to `Z_n(I)`
        refine ⟨psi hn (phiScalar Q) v, ?_⟩
        rw [← psi_phi hn (nrMul hn D (psi hn (phiScalar Q) v)), ← psi_phi hn C]
        have hS1 : phiScalar (nrMul hn D (psi hn (phiScalar Q) v)) = phiScalar C := by
          rw [(phi_mul hn _ _).1, (phi_psi hn _ _).1, hd0, (phi_one hn).1]
        have hC1 : phiCGR hn (nrMul hn D (psi hn (phiScalar Q) v)) = phiCGR hn C := by
          rw [(phi_mul hn _ _).2, (phi_psi hn _ _).2, hdv, (phi_one hn).2]
        rw [hS1, hC1]
      -- Step 2: Apply `BezoutCriterionHolds` to get `A X + B Y = 1`, then contradict via `ε`
      obtain ⟨X, Y, hXY⟩ := hBez A B C hAllUnit
      have hphi := congrArg (phiCGR hn) hXY
      rw [(phi_add hn _ _).2, (phi_mul hn A X).2, (phi_mul hn B Y).2,
          (phi_psi hn 1 pElem).2, (phi_psi hn 0 (cgrOneMinusG n)).2, (phi_one hn).2] at hphi
      have haugEq := congrArg cgrAug hphi
      rw [cgrAug_add, cgrAug_mul hn, cgrAug_mul hn, cgrAug_oneMinusG hn2, cgrAug_one hn,
          Int.zero_mul, Int.add_zero] at haugEq
      have haugP : cgrAug pElem = (p : Int) := by
        unfold cgrAug; dsimp only [pElem]; unfold cgrSmul
        rw [finSum_mul_left, ← cgrAug, cgrAug_one hn, Int.mul_one]
      rw [haugP] at haugEq
      have h1abs : (1 : Nat) = p * (cgrAug (phiCGR hn X)).natAbs := by
        have := congrArg Int.natAbs haugEq
        rw [Int.natAbs_mul] at this
        simpa using this.symm
      have hx_pos : 0 < (cgrAug (phiCGR hn X)).natAbs := by
        by_cases hx0 : (cgrAug (phiCGR hn X)).natAbs = 0
        · rw [hx0, Nat.mul_zero] at h1abs; omega
        · omega
      have : 2 ≤ p * (cgrAug (phiCGR hn X)).natAbs :=
        Nat.le_trans hp2 (Nat.le_mul_of_pos_right p hx_pos)
      omega
  · -- Direction 2: `n = 1 → BezoutCriterionHolds 1`
    intro hn1
    subst hn1
    intro A B C hCommon
    let a0 := phiScalar A
    let b0 := phiScalar B
    let c0 := phiScalar C
    let a1 := phiCGR (Nat.zero_lt_one) A ⟨0, Nat.zero_lt_one⟩
    let b1 := phiCGR (Nat.zero_lt_one) B ⟨0, Nat.zero_lt_one⟩
    let c1 := phiCGR (Nat.zero_lt_one) C ⟨0, Nat.zero_lt_one⟩
    let res0 := egcdInt a0 b0
    let res1 := egcdInt a1 b1
    let g0 := res0.1; let s0 := res0.2.1; let t0 := res0.2.2
    let g1 := res1.1; let s1 := res1.2.1; let t1 := res1.2.2
    have hbez0 : s0 * a0 + t0 * b0 = g0 := egcdInt_bezout a0 b0
    have hbez1 : s1 * a1 + t1 * b1 = g1 := egcdInt_bezout a1 b1
    have ⟨hdA0, hdB0⟩ := egcdInt_dvd a0 b0
    have ⟨hdA1, hdB1⟩ := egcdInt_dvd a1 b1
    let D : NeutrosophicRing 1 := psi Nat.zero_lt_one g0 (fun _ => g1)
    have cgr1_mul : ∀ (u v : CyclicGroupRing 1),
        cgrMul Nat.zero_lt_one u v ⟨0, Nat.zero_lt_one⟩ =
        u ⟨0, Nat.zero_lt_one⟩ * v ⟨0, Nat.zero_lt_one⟩ := by
      intro u v
      simp only [cgrMul, finSum, Int.zero_add]
      rfl
    have hDA : nrDivides Nat.zero_lt_one D A := by
      rcases hdA0 with ⟨q0, hq0⟩
      rcases hdA1 with ⟨q1, hq1⟩
      refine ⟨psi Nat.zero_lt_one q0 (fun _ => q1), ?_⟩
      rw [← psi_phi Nat.zero_lt_one (nrMul Nat.zero_lt_one D _), ← psi_phi Nat.zero_lt_one A]
      have hS : phiScalar (nrMul Nat.zero_lt_one D (psi Nat.zero_lt_one q0 (fun _ => q1))) = phiScalar A := by
        rw [(phi_mul Nat.zero_lt_one _ _).1, (phi_psi Nat.zero_lt_one _ _).1, (phi_psi Nat.zero_lt_one _ _).1]
        exact hq0.symm
      have hC : phiCGR Nat.zero_lt_one (nrMul Nat.zero_lt_one D (psi Nat.zero_lt_one q0 (fun _ => q1))) =
                phiCGR Nat.zero_lt_one A := by
        funext k
        have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        rw [hk, (phi_mul Nat.zero_lt_one _ _).2, cgr1_mul,
            (phi_psi Nat.zero_lt_one _ _).2, (phi_psi Nat.zero_lt_one _ _).2]
        exact hq1.symm
      rw [hS, hC]
    have hDB : nrDivides Nat.zero_lt_one D B := by
      rcases hdB0 with ⟨q0, hq0⟩
      rcases hdB1 with ⟨q1, hq1⟩
      refine ⟨psi Nat.zero_lt_one q0 (fun _ => q1), ?_⟩
      rw [← psi_phi Nat.zero_lt_one (nrMul Nat.zero_lt_one D _), ← psi_phi Nat.zero_lt_one B]
      have hS : phiScalar (nrMul Nat.zero_lt_one D (psi Nat.zero_lt_one q0 (fun _ => q1))) = phiScalar B := by
        rw [(phi_mul Nat.zero_lt_one _ _).1, (phi_psi Nat.zero_lt_one _ _).1, (phi_psi Nat.zero_lt_one _ _).1]
        exact hq0.symm
      have hC : phiCGR Nat.zero_lt_one (nrMul Nat.zero_lt_one D (psi Nat.zero_lt_one q0 (fun _ => q1))) =
                phiCGR Nat.zero_lt_one B := by
        funext k
        have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
        rw [hk, (phi_mul Nat.zero_lt_one _ _).2, cgr1_mul,
            (phi_psi Nat.zero_lt_one _ _).2, (phi_psi Nat.zero_lt_one _ _).2]
        exact hq1.symm
      rw [hS, hC]
    obtain ⟨Q, hQ⟩ := hCommon D hDA hDB
    let k0 := phiScalar Q
    let k1 := phiCGR Nat.zero_lt_one Q ⟨0, Nat.zero_lt_one⟩
    have hQk0 : g0 * k0 = c0 := by
      have := congrArg phiScalar hQ
      rw [(phi_mul Nat.zero_lt_one _ _).1, (phi_psi Nat.zero_lt_one _ _).1] at this
      exact this
    have hQk1 : g1 * k1 = c1 := by
      have := congrFun (congrArg (phiCGR Nat.zero_lt_one) hQ) ⟨0, Nat.zero_lt_one⟩
      rw [(phi_mul Nat.zero_lt_one _ _).2, cgr1_mul, (phi_psi Nat.zero_lt_one _ _).2] at this
      exact this
    refine ⟨psi Nat.zero_lt_one (s0 * k0) (fun _ => s1 * k1),
            psi Nat.zero_lt_one (t0 * k0) (fun _ => t1 * k1), ?_⟩
    rw [← psi_phi Nat.zero_lt_one (nrAdd _ _), ← psi_phi Nat.zero_lt_one C]
    have hS : phiScalar (nrAdd (nrMul Nat.zero_lt_one A (psi Nat.zero_lt_one (s0 * k0) (fun _ => s1 * k1)))
                               (nrMul Nat.zero_lt_one B (psi Nat.zero_lt_one (t0 * k0) (fun _ => t1 * k1)))) =
              phiScalar C := by
      rw [(phi_add Nat.zero_lt_one _ _).1, (phi_mul Nat.zero_lt_one _ _).1, (phi_mul Nat.zero_lt_one _ _).1,
          (phi_psi Nat.zero_lt_one _ _).1, (phi_psi Nat.zero_lt_one _ _).1]
      calc a0 * (s0 * k0) + b0 * (t0 * k0)
          = (s0 * a0 + t0 * b0) * k0 := by
              rw [Int.add_mul, Int.mul_comm s0 a0, Int.mul_comm t0 b0, Int.mul_assoc, Int.mul_assoc]
        _ = g0 * k0 := by rw [hbez0]
        _ = c0 := hQk0
    have hC : phiCGR Nat.zero_lt_one (nrAdd (nrMul Nat.zero_lt_one A (psi Nat.zero_lt_one (s0 * k0) (fun _ => s1 * k1)))
                                            (nrMul Nat.zero_lt_one B (psi Nat.zero_lt_one (t0 * k0) (fun _ => t1 * k1)))) =
              phiCGR Nat.zero_lt_one C := by
      funext k
      have hk : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      rw [hk, (phi_add Nat.zero_lt_one _ _).2]
      simp only [cgrAdd]
      rw [(phi_mul Nat.zero_lt_one _ _).2, (phi_mul Nat.zero_lt_one _ _).2,
          cgr1_mul, cgr1_mul, (phi_psi Nat.zero_lt_one _ _).2, (phi_psi Nat.zero_lt_one _ _).2]
      calc a1 * (s1 * k1) + b1 * (t1 * k1)
          = (s1 * a1 + t1 * b1) * k1 := by
              rw [Int.add_mul, Int.mul_comm s1 a1, Int.mul_comm t1 b1, Int.mul_assoc, Int.mul_assoc]
        _ = g1 * k1 := by rw [hbez1]
        _ = c1 := hQk1
    rw [hS, hC]

/-! ## Section 8: Standard Axiom Verification -/

#print axioms solveNeutrosophicLinearDiophantine_none_iff
#print axioms solveNeutrosophicLinearDiophantine_some_spec
#print axioms linearCongruence_iff_linearDiophantine
#print axioms bezoutCriterion_iff_n_eq_one

end NeutrosophicLinearDiophantine
