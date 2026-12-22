/-!
# Resolution of Open Problems 12 and 35 from Basheer–Ahmad–Ali (2022) (FORM-20223)

This standalone Lean 4 (`Init`-only) formalization completely resolves two open problems
from A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
*"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory"*,
Journal of Neutrosophic and Fuzzy Systems, Vol. 3, No. 2, pp. 37–42 (2022),
DOI `10.54216/jnfs.030204`:

- **Open Problem 35:** *Find an algorithm for division in the $n$-cyclic refined
  neutrosophic ring of integers.*
- **Open Problem 12:** *Find an algorithm to solve congruencies / linear congruencies
  in the $n$-cyclic refined neutrosophic ring of integers.*

For every positive integer `n ≥ 1`, we formalize the $n$-cyclic refined neutrosophic
ring of integers `ZNI n`, prove the ring isomorphism `ZNI n ≃ Int × Z[C_n]`, represent
multiplication in `Z[C_n]` by `n × n` integer circulant matrices, build a constructive
unimodular integral matrix diagonalization algorithm (`U * A * V = D`) with explicit
unimodular inverses, and deduce sound, complete, and fully parametrized decision and
computation algorithms for:
1. Exact divisibility and quotient computation in `ZNI n` (for all elements, including
   zero-divisors),
2. Non-zero-divisor characterization and canonical division with remainder in `ZNI n`,
3. Single linear congruences `a * x ≡ b (mod m)` in `ZNI n` (for all `a, b, m`),
4. Simultaneous finite systems of linear congruences in `ZNI n`.
-/

namespace Form20223

-- ============================================================================
-- Section 1: Finite Sums over `Fin n`
-- ============================================================================

def finSum : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum (fun i : Fin n => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, ih, Int.add_zero]

theorem finSum_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_add {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_neg {n : Nat} (f : Fin n → Int) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc)]
    omega

theorem finSum_sub {n : Nat} (f g : Fin n → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero =>
    simp only [finSum, Int.mul_zero]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem finSum_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero =>
    simp only [finSum, Int.zero_mul]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Int.add_mul]

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add]

theorem finSum_single {n : Nat} (k : Fin n) (f : Fin n → Int)
    (h : ∀ i : Fin n, i ≠ k → f i = 0) : finSum f = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [finSum]
    by_cases hk : k.val = n
    · have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      subst hk'
      have hzero : finSum (fun i : Fin n => f i.castSucc) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : Int))]
        · exact finSum_zero n
        · intro i
          apply h
          intro heq
          have : i.val = n := congrArg Fin.val heq
          omega
      rw [hzero, Int.zero_add]
    · have hlt : k.val < n := by omega
      let k' : Fin n := ⟨k.val, hlt⟩
      have hcast : k'.castSucc = k := Fin.ext rfl
      have hlast : f ⟨n, Nat.lt_succ_self n⟩ = 0 := by
        apply h
        intro heq
        have : n = k.val := congrArg Fin.val heq
        omega
      rw [hlast, Int.add_zero]
      rw [ih k' (fun i => f i.castSucc)]
      · rw [hcast]
      · intro i hi
        apply h
        intro heq
        apply hi
        have hval : i.castSucc.val = k.val := congrArg Fin.val heq
        exact Fin.ext hval

theorem finSum_ite_eq {n : Nat} (k : Fin n) (v : Int) :
    finSum (fun i : Fin n => if i = k then v else 0) = v := by
  rw [finSum_single k]
  · simp
  · intro i hi
    simp [hi]

theorem finSum_ite_eq' {n : Nat} (k : Fin n) (v : Int) :
    finSum (fun i : Fin n => if k = i then v else 0) = v := by
  rw [finSum_single k]
  · simp
  · intro i hi
    have : k ≠ i := fun h => hi h.symm
    simp [this]

-- Index transposition on `Fin n`
def swapIdx {n : Nat} (a b i : Fin n) : Fin n :=
  if i = a then b else if i = b then a else i

theorem swapIdx_self {n : Nat} (a i : Fin n) : swapIdx a a i = i := by
  unfold swapIdx
  by_cases h : i = a <;> simp [h]

theorem swapIdx_left {n : Nat} (a b : Fin n) : swapIdx a b a = b := by
  simp [swapIdx]

theorem swapIdx_right {n : Nat} (a b : Fin n) : swapIdx a b b = a := by
  unfold swapIdx
  by_cases h : b = a <;> simp [h]

theorem swapIdx_other {n : Nat} (a b i : Fin n) (ha : i ≠ a) (hb : i ≠ b) :
    swapIdx a b i = i := by
  simp [swapIdx, ha, hb]

theorem swapIdx_invol {n : Nat} (a b i : Fin n) :
    swapIdx a b (swapIdx a b i) = i := by
  unfold swapIdx
  by_cases ha : i = a
  · subst ha
    by_cases hab : b = i <;> simp [hab]
  · by_cases hb : i = b
    · subst hb
      simp [ha]
    · simp [ha, hb]

theorem swapIdx_symm {n : Nat} (a b i : Fin n) :
    swapIdx a b i = swapIdx b a i := by
  unfold swapIdx
  by_cases ha : i = a
  · subst ha
    by_cases hb : i = b <;> simp [hb]
  · by_cases hb : i = b
    · subst hb; simp [ha]
    · simp [ha, hb]

theorem finSum_swap {n : Nat} (a b : Fin n) (f : Fin n → Int) :
    finSum (fun i => f (swapIdx a b i)) = finSum f := by
  by_cases hab : a = b
  · subst hab
    exact finSum_congr (fun i => by rw [swapIdx_self])
  · have hdiff : ∀ i : Fin n,
        f (swapIdx a b i) - f i =
          (if i = a then f b - f a else 0) + (if i = b then f a - f b else 0) := by
      intro i
      by_cases ha : i = a
      · subst ha; simp [swapIdx_left, hab]
      · by_cases hb : i = b
        · subst hb
          simp [swapIdx_right, ha]
        · simp [swapIdx_other a b i ha hb, ha, hb]
    have hsum : finSum (fun i => f (swapIdx a b i) - f i) = 0 := by
      rw [finSum_congr hdiff, finSum_add, finSum_ite_eq, finSum_ite_eq]
      omega
    rw [finSum_sub] at hsum
    omega

theorem finSum_bij {n : Nat} (σ τ : Fin n → Fin n)
    (hστ : ∀ i, σ (τ i) = i) (hτσ : ∀ i, τ (σ i) = i) (f : Fin n → Int) :
    finSum (fun i => f (σ i)) = finSum f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    let p : Fin (n + 1) := τ last
    let σ' : Fin (n + 1) → Fin (n + 1) := fun i => σ (swapIdx p last i)
    let τ' : Fin (n + 1) → Fin (n + 1) := fun i => swapIdx p last (τ i)
    have hσ'last : σ' last = last := by
      show σ (swapIdx p last last) = last
      rw [swapIdx_right]
      exact hστ last
    have hτ'last : τ' last = last := by
      show swapIdx p last (τ last) = last
      exact swapIdx_left p last
    have hσ'τ' : ∀ i, σ' (τ' i) = i := by
      intro i
      show σ (swapIdx p last (swapIdx p last (τ i))) = i
      rw [swapIdx_invol, hστ]
    have hτ'σ' : ∀ i, τ' (σ' i) = i := by
      intro i
      show swapIdx p last (τ (σ (swapIdx p last i))) = i
      rw [hτσ, swapIdx_invol]
    have hσ'lt : ∀ i : Fin n, (σ' i.castSucc).val < n := by
      intro i
      have hne : σ' i.castSucc ≠ last := by
        intro heq
        have h1 : τ' (σ' i.castSucc) = τ' last := congrArg τ' heq
        rw [hτ'σ', hτ'last] at h1
        have : i.val = n := congrArg Fin.val h1
        omega
      have hlt := (σ' i.castSucc).isLt
      have hne' : (σ' i.castSucc).val ≠ n := fun h => hne (Fin.ext h)
      omega
    have hτ'lt : ∀ i : Fin n, (τ' i.castSucc).val < n := by
      intro i
      have hne : τ' i.castSucc ≠ last := by
        intro heq
        have h1 : σ' (τ' i.castSucc) = σ' last := congrArg σ' heq
        rw [hσ'τ', hσ'last] at h1
        have : i.val = n := congrArg Fin.val h1
        omega
      have hlt := (τ' i.castSucc).isLt
      have hne' : (τ' i.castSucc).val ≠ n := fun h => hne (Fin.ext h)
      omega
    let σ0 : Fin n → Fin n := fun i => ⟨(σ' i.castSucc).val, hσ'lt i⟩
    let τ0 : Fin n → Fin n := fun i => ⟨(τ' i.castSucc).val, hτ'lt i⟩
    have hσ0τ0 : ∀ i : Fin n, σ0 (τ0 i) = i := by
      intro i
      apply Fin.ext
      have hcast : (τ0 i).castSucc = τ' i.castSucc := Fin.ext rfl
      show (σ' (τ0 i).castSucc).val = i.val
      rw [hcast, hσ'τ']
      rfl
    have hτ0σ0 : ∀ i : Fin n, τ0 (σ0 i) = i := by
      intro i
      apply Fin.ext
      have hcast : (σ0 i).castSucc = σ' i.castSucc := Fin.ext rfl
      show (τ' (σ0 i).castSucc).val = i.val
      rw [hcast, hτ'σ']
      rfl
    have hstep1 : finSum (fun i => f (σ i)) = finSum (fun i => f (σ' i)) := by
      symm
      exact finSum_swap p last (fun i => f (σ i))
    rw [hstep1]
    simp only [finSum]
    have hlast_eq : f (σ' ⟨n, Nat.lt_succ_self n⟩) = f ⟨n, Nat.lt_succ_self n⟩ := by
      exact congrArg f hσ'last
    rw [hlast_eq]
    have hpref : finSum (fun i : Fin n => f (σ' i.castSucc)) =
        finSum (fun i : Fin n => f i.castSucc) := by
      have h1 : (fun i : Fin n => f (σ' i.castSucc)) =
          (fun i : Fin n => (fun j : Fin n => f j.castSucc) (σ0 i)) := by
        funext i
        exact congrArg f (Fin.ext rfl)
      rw [h1]
      exact ih σ0 τ0 hσ0τ0 hτ0σ0 (fun j : Fin n => f j.castSucc)
    rw [hpref]

theorem finSum_split {c1 c2 : Nat} (f : Fin (c1 + c2) → Int) :
    finSum f =
      finSum (fun i : Fin c1 => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right c1 c2)⟩) +
      finSum (fun j : Fin c2 => f ⟨c1 + j.val, Nat.add_lt_add_left j.isLt c1⟩) := by
  induction c2 with
  | zero =>
    simp only [finSum, Int.add_zero]
    exact finSum_congr (fun i => congrArg f (Fin.ext rfl))
  | succ c2 ih =>
    simp only [finSum]
    have h := ih (fun k => f k.castSucc)
    change (finSum fun k : Fin (c1 + c2) => f k.castSucc) + _ = _
    rw [h]
    have h1 : (fun i : Fin c1 => f (Fin.castSucc ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right c1 c2)⟩)) =
        (fun i : Fin c1 => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right c1 (c2 + 1))⟩) := by
      funext i; exact congrArg f (Fin.ext rfl)
    have h2 : (fun j : Fin c2 => f (Fin.castSucc ⟨c1 + j.val, Nat.add_lt_add_left j.isLt c1⟩)) =
        (fun j : Fin c2 => f ⟨c1 + j.castSucc.val, Nat.add_lt_add_left j.castSucc.isLt c1⟩) := by
      funext j; exact congrArg f (Fin.ext rfl)
    have h3 : f ⟨c1.add c2, Nat.lt_succ_self (c1 + c2)⟩ = f ⟨c1 + c2, Nat.add_lt_add_left (Nat.lt_succ_self c2) c1⟩ :=
      congrArg f (Fin.ext rfl)
    rw [h1, h2, h3]
    omega

-- ============================================================================
-- Section 2: Integer Vectors, Matrices, and Block Operations
-- ============================================================================

abbrev Vec (n : Nat) := Fin n → Int
abbrev Mat (r c : Nat) := Fin r → Fin c → Int

def vecZero (n : Nat) : Vec n := fun _ => 0
def vecAdd {n : Nat} (u v : Vec n) : Vec n := fun i => u i + v i
def vecSub {n : Nat} (u v : Vec n) : Vec n := fun i => u i - v i
def vecNeg {n : Nat} (u : Vec n) : Vec n := fun i => -u i

def matId (n : Nat) : Mat n n := fun i j => if i = j then 1 else 0
def matNeg {r c : Nat} (A : Mat r c) : Mat r c := fun i j => -A i j
def matMul {r k c : Nat} (A : Mat r k) (B : Mat k c) : Mat r c :=
  fun i j => finSum (fun t => A i t * B t j)
def matVec {r c : Nat} (A : Mat r c) (v : Vec c) : Vec r :=
  fun i => finSum (fun j => A i j * v j)

theorem matMul_assoc {r k l c : Nat} (A : Mat r k) (B : Mat k l) (C : Mat l c) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  simp only [matMul]
  have h1 : ∀ t : Fin l, finSum (fun s => A i s * B s t) * C t j =
      finSum (fun s => A i s * B s t * C t j) := fun t => (finSum_mul_right _ _).symm
  rw [finSum_congr h1, finSum_comm]
  apply finSum_congr
  intro s
  have h2 : ∀ t : Fin l, A i s * B s t * C t j = A i s * (B s t * C t j) :=
    fun t => Int.mul_assoc _ _ _
  rw [finSum_congr h2, finSum_mul_left]

theorem matMul_id_left {r c : Nat} (A : Mat r c) : matMul (matId r) A = A := by
  funext i j
  simp only [matMul, matId]
  have h : ∀ t : Fin r, (if i = t then (1 : Int) else 0) * A t j =
      if i = t then A i j else 0 := by
    intro t
    by_cases ht : i = t
    · subst ht; simp
    · simp [ht]
  rw [finSum_congr h, finSum_ite_eq']

theorem matMul_id_right {r c : Nat} (A : Mat r c) : matMul A (matId c) = A := by
  funext i j
  simp only [matMul, matId]
  have h : ∀ t : Fin c, A i t * (if t = j then (1 : Int) else 0) =
      if t = j then A i j else 0 := by
    intro t
    by_cases ht : t = j
    · subst ht; simp
    · simp [ht]
  rw [finSum_congr h, finSum_ite_eq]

theorem matVec_matMul {r k c : Nat} (A : Mat r k) (B : Mat k c) (v : Vec c) :
    matVec (matMul A B) v = matVec A (matVec B v) := by
  funext i
  simp only [matVec, matMul]
  have h1 : ∀ j : Fin c, finSum (fun t => A i t * B t j) * v j =
      finSum (fun t => A i t * B t j * v j) := fun j => (finSum_mul_right _ _).symm
  rw [finSum_congr h1, finSum_comm]
  apply finSum_congr
  intro t
  have h2 : ∀ j : Fin c, A i t * B t j * v j = A i t * (B t j * v j) :=
    fun j => Int.mul_assoc _ _ _
  rw [finSum_congr h2, finSum_mul_left]

theorem matVec_id {n : Nat} (v : Vec n) : matVec (matId n) v = v := by
  funext i
  simp only [matVec, matId]
  have h : ∀ j : Fin n, (if i = j then (1 : Int) else 0) * v j =
      if i = j then v i else 0 := by
    intro j
    by_cases hj : i = j
    · subst hj; simp
    · simp [hj]
  rw [finSum_congr h, finSum_ite_eq']

theorem matVec_zero {r c : Nat} (A : Mat r c) : matVec A (vecZero c) = vecZero r := by
  funext i
  simp only [matVec, vecZero]
  rw [finSum_congr (g := fun _ => (0 : Int)) (fun j => Int.mul_zero _)]
  exact finSum_zero c

theorem matVec_add {r c : Nat} (A : Mat r c) (u v : Vec c) :
    matVec A (vecAdd u v) = vecAdd (matVec A u) (matVec A v) := by
  funext i
  simp only [matVec, vecAdd]
  rw [finSum_congr (fun j => Int.mul_add (A i j) (u j) (v j)), finSum_add]

theorem matVec_sub {r c : Nat} (A : Mat r c) (u v : Vec c) :
    matVec A (vecSub u v) = vecSub (matVec A u) (matVec A v) := by
  funext i
  simp only [matVec, vecSub]
  rw [finSum_congr (fun j => Int.mul_sub (A i j) (u j) (v j)), finSum_sub]

theorem matVec_negMat {r c : Nat} (A : Mat r c) (v : Vec c) :
    matVec (matNeg A) v = vecNeg (matVec A v) := by
  funext i
  simp only [matVec, matNeg, vecNeg]
  rw [finSum_congr (fun j => Int.neg_mul (A i j) (v j)), finSum_neg]

-- Horizontal block matrix concatenation and vector concatenation
def hconcat {r c1 c2 : Nat} (A : Mat r c1) (B : Mat r c2) : Mat r (c1 + c2) :=
  fun i j =>
    if h : j.val < c1 then A i ⟨j.val, h⟩
    else B i ⟨j.val - c1, by omega⟩

def vconcat {c1 c2 : Nat} (u : Vec c1) (v : Vec c2) : Vec (c1 + c2) :=
  fun j =>
    if h : j.val < c1 then u ⟨j.val, h⟩
    else v ⟨j.val - c1, by omega⟩

def vleft {c1 c2 : Nat} (w : Vec (c1 + c2)) : Vec c1 :=
  fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right c1 c2)⟩

def vright {c1 c2 : Nat} (w : Vec (c1 + c2)) : Vec c2 :=
  fun j => w ⟨c1 + j.val, Nat.add_lt_add_left j.isLt c1⟩

theorem vconcat_vleft_vright {c1 c2 : Nat} (w : Vec (c1 + c2)) :
    vconcat (vleft w) (vright w) = w := by
  funext j
  unfold vconcat vleft vright
  by_cases h : j.val < c1
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]
    exact congrArg w (Fin.ext (by dsimp; omega))

theorem vleft_vconcat {c1 c2 : Nat} (u : Vec c1) (v : Vec c2) :
    vleft (vconcat u v) = u := by
  funext i
  unfold vleft vconcat
  simp only [i.isLt, ↓reduceDIte]

theorem vright_vconcat {c1 c2 : Nat} (u : Vec c1) (v : Vec c2) :
    vright (vconcat u v) = v := by
  funext j
  unfold vright vconcat
  have h : ¬ (c1 + j.val < c1) := by omega
  simp only [h, ↓reduceDIte]
  exact congrArg v (Fin.ext (by dsimp; omega))

theorem matVec_hconcat {r c1 c2 : Nat} (A : Mat r c1) (B : Mat r c2)
    (u : Vec c1) (v : Vec c2) :
    matVec (hconcat A B) (vconcat u v) = vecAdd (matVec A u) (matVec B v) := by
  funext i
  simp only [matVec, vecAdd]
  rw [finSum_split]
  congr 1
  · apply finSum_congr
    intro k
    simp only [hconcat, vconcat, k.isLt, ↓reduceDIte]
  · apply finSum_congr
    intro k
    have h : ¬ (c1 + k.val < c1) := by omega
    simp only [hconcat, vconcat, h, ↓reduceDIte]
    have hk : (⟨c1 + k.val - c1, by omega⟩ : Fin c2) = k := Fin.ext (by dsimp; omega)
    rw [hk]

-- ============================================================================
-- Section 3: Elementary Unimodular Matrices
-- ============================================================================

def elemSwap (n : Nat) (a b : Fin n) : Mat n n :=
  fun i j => if swapIdx a b i = j then 1 else 0

theorem elemSwap_mul_left {r c : Nat} (a b : Fin r) (M : Mat r c) :
    matMul (elemSwap r a b) M = fun i j => M (swapIdx a b i) j := by
  funext i j
  simp only [matMul, elemSwap]
  have h : ∀ t : Fin r, (if swapIdx a b i = t then (1 : Int) else 0) * M t j =
      if swapIdx a b i = t then M (swapIdx a b i) j else 0 := by
    intro t
    by_cases ht : swapIdx a b i = t
    · subst ht; simp
    · simp [ht]
  rw [finSum_congr h, finSum_ite_eq']

theorem elemSwap_mul_right {r c : Nat} (a b : Fin c) (M : Mat r c) :
    matMul M (elemSwap c a b) = fun i j => M i (swapIdx a b j) := by
  funext i j
  simp only [matMul, elemSwap]
  have h : ∀ t : Fin c, M i t * (if swapIdx a b t = j then (1 : Int) else 0) =
      if t = swapIdx a b j then M i (swapIdx a b j) else 0 := by
    intro t
    by_cases ht : t = swapIdx a b j
    · subst ht
      simp [swapIdx_invol]
    · have hne : swapIdx a b t ≠ j := by
        intro heq
        apply ht
        rw [← heq, swapIdx_invol]
      simp [ht, hne]
  rw [finSum_congr h, finSum_ite_eq]

theorem elemSwap_mul_self (n : Nat) (a b : Fin n) :
    matMul (elemSwap n a b) (elemSwap n a b) = matId n := by
  rw [elemSwap_mul_left]
  funext i j
  simp only [elemSwap, matId, swapIdx_invol]

-- Elementary addition matrix: `elemAdd n a b q` has `1` on diagonal and `q` at `(a, b)`
def elemAdd (n : Nat) (a b : Fin n) (q : Int) : Mat n n :=
  fun i j => (if i = j then 1 else 0) + (if i = a ∧ j = b then q else 0)

theorem elemAdd_mul_left {r c : Nat} (a b : Fin r) (q : Int) (M : Mat r c) :
    matMul (elemAdd r a b q) M =
      fun i j => if i = a then M a j + q * M b j else M i j := by
  funext i j
  simp only [matMul, elemAdd]
  have h1 : ∀ t : Fin r,
      ((if i = t then (1 : Int) else 0) + (if i = a ∧ t = b then q else 0)) * M t j =
      (if i = t then M i j else 0) + (if t = b then (if i = a then q * M b j else 0) else 0) := by
    intro t
    rw [Int.add_mul]
    congr 1
    · by_cases hi : i = t
      · subst hi; simp
      · simp [hi]
    · by_cases ht : t = b
      · subst ht
        by_cases ha : i = a <;> simp [ha]
      · simp [ht]
  rw [finSum_congr h1, finSum_add, finSum_ite_eq', finSum_ite_eq]
  by_cases ha : i = a
  · subst ha; simp
  · simp [ha]

theorem elemAdd_mul_right {r c : Nat} (a b : Fin c) (q : Int) (M : Mat r c) :
    matMul M (elemAdd c a b q) =
      fun i j => if j = b then M i b + M i a * q else M i j := by
  funext i j
  simp only [matMul, elemAdd]
  have h1 : ∀ t : Fin c,
      M i t * ((if t = j then (1 : Int) else 0) + (if t = a ∧ j = b then q else 0)) =
      (if t = j then M i j else 0) + (if t = a then (if j = b then M i a * q else 0) else 0) := by
    intro t
    rw [Int.mul_add]
    congr 1
    · by_cases hj : t = j
      · subst hj; simp
      · simp [hj]
    · by_cases ha : t = a
      · subst ha
        by_cases hb : j = b <;> simp [hb]
      · simp [ha]
  rw [finSum_congr h1, finSum_add, finSum_ite_eq, finSum_ite_eq]
  by_cases hb : j = b
  · subst hb; simp
  · simp [hb]

theorem elemAdd_mul_neg {n : Nat} (a b : Fin n) (hab : a ≠ b) (q : Int) :
    matMul (elemAdd n a b q) (elemAdd n a b (-q)) = matId n := by
  rw [elemAdd_mul_left]
  funext i j
  simp only [elemAdd, matId]
  by_cases ha : i = a
  · subst ha
    by_cases hj : i = j
    · subst hj
      have hbi : b ≠ i := fun h => hab h.symm
      simp [hab, hbi]
    · by_cases hb : j = b
      · subst hb
        have hji : j ≠ i := fun h => hj h.symm
        simp [hj, hji]
        omega
      · have hbj : b ≠ j := fun h => hb h.symm
        simp [hj, hb, hbj]
  · simp [ha]

-- ============================================================================
-- Section 4: Constructive Integral Matrix Diagonalization (`U * A * V = D`)
-- ============================================================================

structure UnimodState {r c : Nat} (A : Mat r c) where
  U    : Mat r r
  Uinv : Mat r r
  V    : Mat c c
  Vinv : Mat c c
  M    : Mat r c
  hUU  : matMul U Uinv = matId r
  hUU' : matMul Uinv U = matId r
  hVV  : matMul V Vinv = matId c
  hVV' : matMul Vinv V = matId c
  hEq  : matMul (matMul U A) V = M

def UnimodState.init {r c : Nat} (A : Mat r c) : UnimodState A where
  U    := matId r
  Uinv := matId r
  V    := matId c
  Vinv := matId c
  M    := A
  hUU  := matMul_id_left (matId r)
  hUU' := matMul_id_left (matId r)
  hVV  := matMul_id_left (matId c)
  hVV' := matMul_id_left (matId c)
  hEq  := by rw [matMul_id_left, matMul_id_right]

def UnimodState.rowSwap {r c : Nat} {A : Mat r c} (st : UnimodState A) (a b : Fin r) :
    UnimodState A where
  U    := matMul (elemSwap r a b) st.U
  Uinv := matMul st.Uinv (elemSwap r a b)
  V    := st.V
  Vinv := st.Vinv
  M    := fun i j => st.M (swapIdx a b i) j
  hUU  := by
    rw [matMul_assoc, ← matMul_assoc st.U, st.hUU, matMul_id_left, elemSwap_mul_self]
  hUU' := by
    rw [matMul_assoc, ← matMul_assoc (elemSwap r a b), elemSwap_mul_self, matMul_id_left, st.hUU']
  hVV  := st.hVV
  hVV' := st.hVV'
  hEq  := by
    rw [matMul_assoc (elemSwap r a b), matMul_assoc (elemSwap r a b), st.hEq, elemSwap_mul_left]

def UnimodState.colSwap {r c : Nat} {A : Mat r c} (st : UnimodState A) (a b : Fin c) :
    UnimodState A where
  U    := st.U
  Uinv := st.Uinv
  V    := matMul st.V (elemSwap c a b)
  Vinv := matMul (elemSwap c a b) st.Vinv
  M    := fun i j => st.M i (swapIdx a b j)
  hUU  := st.hUU
  hUU' := st.hUU'
  hVV  := by
    rw [matMul_assoc, ← matMul_assoc (elemSwap c a b), elemSwap_mul_self, matMul_id_left, st.hVV]
  hVV' := by
    rw [matMul_assoc, ← matMul_assoc st.Vinv, st.hVV', matMul_id_left, elemSwap_mul_self]
  hEq  := by
    rw [← matMul_assoc, st.hEq, elemSwap_mul_right]

def UnimodState.rowAdd {r c : Nat} {A : Mat r c} (st : UnimodState A)
    (a b : Fin r) (hab : a ≠ b) (q : Int) : UnimodState A where
  U    := matMul (elemAdd r a b q) st.U
  Uinv := matMul st.Uinv (elemAdd r a b (-q))
  V    := st.V
  Vinv := st.Vinv
  M    := fun i j => if i = a then st.M a j + q * st.M b j else st.M i j
  hUU  := by
    rw [matMul_assoc, ← matMul_assoc st.U, st.hUU, matMul_id_left, elemAdd_mul_neg a b hab q]
  hUU' := by
    have hneg := elemAdd_mul_neg a b hab (-q)
    rw [Int.neg_neg] at hneg
    rw [matMul_assoc, ← matMul_assoc (elemAdd r a b (-q)), hneg, matMul_id_left, st.hUU']
  hVV  := st.hVV
  hVV' := st.hVV'
  hEq  := by
    rw [matMul_assoc (elemAdd r a b q), matMul_assoc (elemAdd r a b q), st.hEq, elemAdd_mul_left]

def UnimodState.colAdd {r c : Nat} {A : Mat r c} (st : UnimodState A)
    (a b : Fin c) (hab : a ≠ b) (q : Int) : UnimodState A where
  U    := st.U
  Uinv := st.Uinv
  V    := matMul st.V (elemAdd c a b q)
  Vinv := matMul (elemAdd c a b (-q)) st.Vinv
  M    := fun i j => if j = b then st.M i b + st.M i a * q else st.M i j
  hUU  := st.hUU
  hUU' := st.hUU'
  hVV  := by
    rw [matMul_assoc, ← matMul_assoc (elemAdd c a b q), elemAdd_mul_neg a b hab q,
        matMul_id_left, st.hVV]
  hVV' := by
    have hneg := elemAdd_mul_neg a b hab (-q)
    rw [Int.neg_neg] at hneg
    rw [matMul_assoc, ← matMul_assoc st.Vinv, st.hVV', matMul_id_left, hneg]
  hEq  := by
    rw [← matMul_assoc, st.hEq, elemAdd_mul_right]

def IsDiagonal {r c : Nat} (M : Mat r c) : Prop :=
  ∀ (i : Fin r) (j : Fin c), i.val ≠ j.val → M i j = 0

def DiagUpTo {r c : Nat} (k : Nat) (M : Mat r c) : Prop :=
  ∀ (i : Fin r) (j : Fin c), (i.val < k ∨ j.val < k) → i.val ≠ j.val → M i j = 0

theorem diagUpTo_zero {r c : Nat} (M : Mat r c) : DiagUpTo 0 M := by
  intro i j h _
  omega

theorem diagUpTo_min {r c : Nat} {M : Mat r c} (h : DiagUpTo (min r c) M) : IsDiagonal M := by
  intro i j hne
  apply h i j _ hne
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem diagUpTo_rowSwap {r c : Nat} {A : Mat r c} {k : Nat}
    (st : UnimodState A) (hdiag : DiagUpTo k st.M)
    (a b : Fin r) (ha : k ≤ a.val) (hb : k ≤ b.val) :
    DiagUpTo k (st.rowSwap a b).M := by
  intro i j hlt hne
  show st.M (swapIdx a b i) j = 0
  by_cases hia : i = a
  · subst hia
    rw [swapIdx_left]
    have hjlt : j.val < k := by omega
    exact hdiag b j (Or.inr hjlt) (by omega)
  · by_cases hib : i = b
    · subst hib
      rw [swapIdx_right]
      have hjlt : j.val < k := by omega
      exact hdiag a j (Or.inr hjlt) (by omega)
    · rw [swapIdx_other a b i hia hib]
      exact hdiag i j hlt hne

theorem diagUpTo_colSwap {r c : Nat} {A : Mat r c} {k : Nat}
    (st : UnimodState A) (hdiag : DiagUpTo k st.M)
    (a b : Fin c) (ha : k ≤ a.val) (hb : k ≤ b.val) :
    DiagUpTo k (st.colSwap a b).M := by
  intro i j hlt hne
  show st.M i (swapIdx a b j) = 0
  by_cases hja : j = a
  · subst hja
    rw [swapIdx_left]
    have hilt : i.val < k := by omega
    exact hdiag i b (Or.inl hilt) (by omega)
  · by_cases hjb : j = b
    · subst hjb
      rw [swapIdx_right]
      have hilt : i.val < k := by omega
      exact hdiag i a (Or.inl hilt) (by omega)
    · rw [swapIdx_other a b j hja hjb]
      exact hdiag i j hlt hne

theorem diagUpTo_rowAdd {r c : Nat} {A : Mat r c} {k : Nat}
    (st : UnimodState A) (hdiag : DiagUpTo k st.M)
    (a b : Fin r) (hab : a ≠ b) (ha : k ≤ a.val) (hb : k ≤ b.val) (q : Int) :
    DiagUpTo k (st.rowAdd a b hab q).M := by
  intro i j hlt hne
  show (if i = a then st.M a j + q * st.M b j else st.M i j) = 0
  by_cases hia : i = a
  · subst hia
    simp only [↓reduceIte]
    have hjlt : j.val < k := by omega
    rw [hdiag i j (Or.inr hjlt) (by omega), hdiag b j (Or.inr hjlt) (by omega)]
    simp
  · simp only [hia, ↓reduceIte]
    exact hdiag i j hlt hne

theorem diagUpTo_colAdd {r c : Nat} {A : Mat r c} {k : Nat}
    (st : UnimodState A) (hdiag : DiagUpTo k st.M)
    (a b : Fin c) (hab : a ≠ b) (ha : k ≤ a.val) (hb : k ≤ b.val) (q : Int) :
    DiagUpTo k (st.colAdd a b hab q).M := by
  intro i j hlt hne
  show (if j = b then st.M i b + st.M i a * q else st.M i j) = 0
  by_cases hjb : j = b
  · subst hjb
    simp only [↓reduceIte]
    have hilt : i.val < k := by omega
    rw [hdiag i j (Or.inl hilt) (by omega), hdiag i a (Or.inl hilt) (by omega)]
    simp
  · simp only [hjb, ↓reduceIte]
    exact hdiag i j hlt hne

-- Helper search functions on `Fin`
def findFinFrom (n : Nat) (P : Fin n → Bool) : (m : Nat) → m ≤ n → Option (Fin n)
  | 0, _ => none
  | m + 1, hm =>
    let idx : Fin n := ⟨m, hm⟩
    if P idx then some idx else findFinFrom n P m (Nat.le_of_lt hm)

theorem findFinFrom_some {n : Nat} {P : Fin n → Bool} {m : Nat} {hm : m ≤ n} {i : Fin n}
    (h : findFinFrom n P m hm = some i) : P i = true := by
  induction m with
  | zero => simp [findFinFrom] at h
  | succ m ih =>
    unfold findFinFrom at h
    by_cases hp : P ⟨m, hm⟩ = true
    · simp only [hp, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact hp
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      exact ih h

theorem findFinFrom_none {n : Nat} {P : Fin n → Bool} {m : Nat} {hm : m ≤ n}
    (h : findFinFrom n P m hm = none) : ∀ i : Fin n, i.val < m → P i = false := by
  induction m with
  | zero =>
    intro i hi; omega
  | succ m ih =>
    unfold findFinFrom at h
    by_cases hp : P ⟨m, hm⟩ = true
    · simp [hp] at h
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      intro i hi
      by_cases him : i.val = m
      · have : i = ⟨m, hm⟩ := Fin.ext him
        subst this
        cases hval : P ⟨m, hm⟩
        · rfl
        · exact absurd hval hp
      · exact ih h i (by omega)

def findFin (n : Nat) (P : Fin n → Bool) : Option (Fin n) :=
  findFinFrom n P n (Nat.le_refl n)

theorem findFin_some {n : Nat} {P : Fin n → Bool} {i : Fin n}
    (h : findFin n P = some i) : P i = true :=
  findFinFrom_some h

theorem findFin_none {n : Nat} {P : Fin n → Bool}
    (h : findFin n P = none) : ∀ i : Fin n, P i = false :=
  fun i => findFinFrom_none h i i.isLt

-- Search for a nonzero entry `(i, j)` with `k ≤ i` and `k ≤ j`
def findActiveNonzero {r c : Nat} (k : Nat) (M : Mat r c) : Option (Fin r × Fin c) :=
  match findFin r (fun i => decide (k ≤ i.val) && (findFin c (fun j => decide (k ≤ j.val) && decide (M i j ≠ 0))).isSome) with
  | none => none
  | some i =>
    match findFin c (fun j => decide (k ≤ j.val) && decide (M i j ≠ 0)) with
    | none => none
    | some j => some (i, j)

theorem findActiveNonzero_some {r c : Nat} {k : Nat} {M : Mat r c} {i : Fin r} {j : Fin c}
    (h : findActiveNonzero k M = some (i, j)) :
    k ≤ i.val ∧ k ≤ j.val ∧ M i j ≠ 0 := by
  unfold findActiveNonzero at h
  split at h
  · contradiction
  · rename_i i' hf1
    split at h
    · contradiction
    · rename_i j' hf2
      injection h with hpair
      injection hpair with hi_eq hj_eq
      subst hi_eq; subst hj_eq
      have hi' := findFin_some hf1
      have hj' := findFin_some hf2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi' hj'
      exact ⟨hi'.1, hj'.1, hj'.2⟩

theorem findActiveNonzero_none {r c : Nat} {k : Nat} {M : Mat r c}
    (h : findActiveNonzero k M = none) :
    ∀ (i : Fin r) (j : Fin c), k ≤ i.val → k ≤ j.val → M i j = 0 := by
  unfold findActiveNonzero at h
  split at h
  · rename_i hf1
    intro i j hi hj
    have hnone := findFin_none hf1 i
    cases hf2 : findFin c (fun j => decide (k ≤ j.val) && decide (M i j ≠ 0)) with
    | none =>
      have hnone2 := findFin_none hf2 j
      simp only [hj, decide_true, Bool.true_and, decide_eq_false_iff_not, Classical.not_not] at hnone2
      exact hnone2
    | some j' =>
      simp only [hi, decide_true, Bool.true_and] at hnone
      rw [hf2] at hnone
      contradiction
  · rename_i i' hf1
    split at h
    · rename_i hf2
      have hi' := findFin_some hf1
      simp only [Bool.and_eq_true] at hi'
      rw [hf2] at hi'
      simp at hi'
    · contradiction

-- Eliminate column `k` below row `k` (assuming `p = M k k` divides every `M i k` for `i > k`)
def elimColBelow {r c : Nat} {A : Mat r c} (k : Nat) (hkr : k < r) (hkc : k < c)
    (st : UnimodState A) : (m : Nat) → m ≤ r → UnimodState A
  | 0, _ => st
  | m + 1, hm =>
    let st' := elimColBelow k hkr hkc st m (Nat.le_of_lt hm)
    if hlt : k < m then
      let idx : Fin r := ⟨m, hm⟩
      let piv : Fin r := ⟨k, hkr⟩
      let q := -(st'.M idx ⟨k, hkc⟩ / st'.M piv ⟨k, hkc⟩)
      st'.rowAdd idx piv (fun heq => by have : m = k := congrArg Fin.val heq; omega) q
    else
      st'

theorem elimColBelow_spec {r c : Nat} {A : Mat r c} (k : Nat) (hkr : k < r) (hkc : k < c)
    (st : UnimodState A) (hdiag : DiagUpTo k st.M)
    (hdiv : ∀ i : Fin r, k < i.val → st.M i ⟨k, hkc⟩ % st.M ⟨k, hkr⟩ ⟨k, hkc⟩ = 0)
    (m : Nat) (hm : m ≤ r) :
    let st' := elimColBelow k hkr hkc st m hm
    DiagUpTo k st'.M ∧
    st'.M ⟨k, hkr⟩ ⟨k, hkc⟩ = st.M ⟨k, hkr⟩ ⟨k, hkc⟩ ∧
    (∀ i : Fin r, k < i.val → i.val < m → st'.M i ⟨k, hkc⟩ = 0) ∧
    (∀ i : Fin r, m ≤ i.val → st'.M i ⟨k, hkc⟩ = st.M i ⟨k, hkc⟩) := by
  induction m with
  | zero =>
    refine ⟨hdiag, rfl, ?_, ?_⟩
    · intro i _ hi; omega
    · intro i _; rfl
  | succ m ih =>
    obtain ⟨hd, hpiv, hzero, hpres⟩ := ih (Nat.le_of_lt hm)
    by_cases hlt : k < m
    · simp only [elimColBelow, hlt, ↓reduceDIte]
      let st1 := elimColBelow k hkr hkc st m (Nat.le_of_lt hm)
      let idx : Fin r := ⟨m, hm⟩
      let piv : Fin r := ⟨k, hkr⟩
      let p := st.M piv ⟨k, hkc⟩
      have hne : idx ≠ piv := fun heq => by have : m = k := congrArg Fin.val heq; omega
      have hq_calc : st1.M idx ⟨k, hkc⟩ + (-(st1.M idx ⟨k, hkc⟩ / st1.M piv ⟨k, hkc⟩)) * st1.M piv ⟨k, hkc⟩ = 0 := by
        rw [hpiv, hpres idx (Nat.le_refl m)]
        have hrem := hdiv idx hlt
        have heq := Int.emod_add_mul_ediv (st.M idx ⟨k, hkc⟩) p
        rw [hrem, Int.zero_add] at heq
        have hmul : (-(st.M idx ⟨k, hkc⟩ / p)) * p = -(p * (st.M idx ⟨k, hkc⟩ / p)) := by
          rw [Int.neg_mul, Int.mul_comm]
        rw [hmul, heq]
        omega
      refine ⟨diagUpTo_rowAdd st1 hd idx piv hne (Nat.le_of_lt hlt) (Nat.le_refl k) _, ?_, ?_, ?_⟩
      · show (if piv = idx then _ else st1.M piv ⟨k, hkc⟩) = p
        have hne' : piv ≠ idx := fun h => hne h.symm
        simp only [hne', ↓reduceIte]
        exact hpiv
      · intro i hki him
        show (if i = idx then st1.M idx ⟨k, hkc⟩ + (-(st1.M idx ⟨k, hkc⟩ / st1.M piv ⟨k, hkc⟩)) * st1.M piv ⟨k, hkc⟩ else st1.M i ⟨k, hkc⟩) = 0
        by_cases hi : i = idx
        · simp only [hi, ↓reduceIte]
          exact hq_calc
        · simp only [hi, ↓reduceIte]
          have : i.val < m := by
            have : i.val ≠ m := fun h => hi (Fin.ext h)
            omega
          exact hzero i hki this
      · intro i him
        show (if i = idx then _ else st1.M i ⟨k, hkc⟩) = st.M i ⟨k, hkc⟩
        have hi : i ≠ idx := fun heq => by have : i.val = m := congrArg Fin.val heq; omega
        simp only [hi, ↓reduceIte]
        exact hpres i (by omega)
    · simp only [elimColBelow, hlt, ↓reduceDIte]
      refine ⟨hd, hpiv, ?_, ?_⟩
      · intro i hki him
        have : i.val < m := by omega
        exact hzero i hki this
      · intro i him
        exact hpres i (by omega)

-- Eliminate row `k` to the right of column `k` (assuming `p = M k k` divides every `M k j` for `j > k`
-- and column `k` below row `k` is already zero)
def elimRowRight {r c : Nat} {A : Mat r c} (k : Nat) (hkr : k < r) (hkc : k < c)
    (st : UnimodState A) : (m : Nat) → m ≤ c → UnimodState A
  | 0, _ => st
  | m + 1, hm =>
    let st' := elimRowRight k hkr hkc st m (Nat.le_of_lt hm)
    if hlt : k < m then
      let piv : Fin c := ⟨k, hkc⟩
      let idx : Fin c := ⟨m, hm⟩
      let q := -(st'.M ⟨k, hkr⟩ idx / st'.M ⟨k, hkr⟩ piv)
      st'.colAdd piv idx (fun heq => by have : k = m := congrArg Fin.val heq; omega) q
    else
      st'

theorem elimRowRight_spec {r c : Nat} {A : Mat r c} (k : Nat) (hkr : k < r) (hkc : k < c)
    (st : UnimodState A) (hdiag : DiagUpTo k st.M)
    (hcol0 : ∀ i : Fin r, k < i.val → st.M i ⟨k, hkc⟩ = 0)
    (hdiv : ∀ j : Fin c, k < j.val → st.M ⟨k, hkr⟩ j % st.M ⟨k, hkr⟩ ⟨k, hkc⟩ = 0)
    (m : Nat) (hm : m ≤ c) :
    let st' := elimRowRight k hkr hkc st m hm
    DiagUpTo k st'.M ∧
    st'.M ⟨k, hkr⟩ ⟨k, hkc⟩ = st.M ⟨k, hkr⟩ ⟨k, hkc⟩ ∧
    (∀ i : Fin r, k < i.val → st'.M i ⟨k, hkc⟩ = 0) ∧
    (∀ j : Fin c, k < j.val → j.val < m → st'.M ⟨k, hkr⟩ j = 0) ∧
    (∀ j : Fin c, m ≤ j.val → st'.M ⟨k, hkr⟩ j = st.M ⟨k, hkr⟩ j) := by
  induction m with
  | zero =>
    refine ⟨hdiag, rfl, hcol0, ?_, ?_⟩
    · intro j _ hj; omega
    · intro j _; rfl
  | succ m ih =>
    obtain ⟨hd, hpiv, hc0, hzero, hpres⟩ := ih (Nat.le_of_lt hm)
    by_cases hlt : k < m
    · simp only [elimRowRight, hlt, ↓reduceDIte]
      let st1 := elimRowRight k hkr hkc st m (Nat.le_of_lt hm)
      let piv : Fin c := ⟨k, hkc⟩
      let idx : Fin c := ⟨m, hm⟩
      let p := st.M ⟨k, hkr⟩ piv
      have hne : piv ≠ idx := fun heq => by have : k = m := congrArg Fin.val heq; omega
      have hq_calc : st1.M ⟨k, hkr⟩ idx + st1.M ⟨k, hkr⟩ piv * (-(st1.M ⟨k, hkr⟩ idx / st1.M ⟨k, hkr⟩ piv)) = 0 := by
        rw [hpiv, hpres idx (Nat.le_refl m)]
        have hrem := hdiv idx hlt
        have heq := Int.emod_add_mul_ediv (st.M ⟨k, hkr⟩ idx) p
        rw [hrem, Int.zero_add] at heq
        rw [Int.mul_neg, heq]
        omega
      refine ⟨diagUpTo_colAdd st1 hd piv idx hne (Nat.le_refl k) (Nat.le_of_lt hlt) _, ?_, ?_, ?_, ?_⟩
      · show (if piv = idx then _ else st1.M ⟨k, hkr⟩ piv) = p
        simp only [hne, ↓reduceIte]
        exact hpiv
      · intro i hki
        show (if piv = idx then _ else st1.M i piv) = 0
        simp only [hne, ↓reduceIte]
        exact hc0 i hki
      · intro j hkj hjm
        show (if j = idx then st1.M ⟨k, hkr⟩ idx + st1.M ⟨k, hkr⟩ piv * (-(st1.M ⟨k, hkr⟩ idx / st1.M ⟨k, hkr⟩ piv)) else st1.M ⟨k, hkr⟩ j) = 0
        by_cases hj : j = idx
        · simp only [hj, ↓reduceIte]
          exact hq_calc
        · simp only [hj, ↓reduceIte]
          have : j.val < m := by
            have : j.val ≠ m := fun h => hj (Fin.ext h)
            omega
          exact hzero j hkj this
      · intro j hjm
        show (if j = idx then _ else st1.M ⟨k, hkr⟩ j) = st.M ⟨k, hkr⟩ j
        have hj : j ≠ idx := fun heq => by have : j.val = m := congrArg Fin.val heq; omega
        simp only [hj, ↓reduceIte]
        exact hpres j (by omega)
    · simp only [elimRowRight, hlt, ↓reduceDIte]
      refine ⟨hd, hpiv, hc0, ?_, ?_⟩
      · intro j hkj hjm
        have : j.val < m := by omega
        exact hzero j hkj this
      · intro j hjm
        exact hpres j (by omega)

-- Inner loop: reduce pivot `(k, k)` by well-founded recursion on `(st.M k k).natAbs`
theorem emod_natAbs_lt {a b : Int} (hb : b ≠ 0) : (a % b).natAbs < b.natAbs := by
  have h1 : 0 ≤ a % b := Int.emod_nonneg a hb
  have h2 : a % b < b.natAbs := Int.emod_lt a hb
  omega

def reducePivot {r c : Nat} {A : Mat r c} (k : Nat) (hkr : k < r) (hkc : k < c)
    (st : UnimodState A) (hdiag : DiagUpTo k st.M) (hnz : st.M ⟨k, hkr⟩ ⟨k, hkc⟩ ≠ 0) :
    { st' : UnimodState A // DiagUpTo (k + 1) st'.M } :=
  let p := st.M ⟨k, hkr⟩ ⟨k, hkc⟩
  match hf1 : findFin r (fun i => decide (k < i.val) && decide (st.M i ⟨k, hkc⟩ % p ≠ 0)) with
  | some i =>
    have hi := findFin_some hf1
    have hki : k < i.val := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.1
    have hrem_nz : st.M i ⟨k, hkc⟩ % p ≠ 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi; exact hi.2
    let piv : Fin r := ⟨k, hkr⟩
    have hne : i ≠ piv := fun heq => by have : i.val = k := congrArg Fin.val heq; omega
    let q := -(st.M i ⟨k, hkc⟩ / p)
    let st1 := st.rowAdd i piv hne q
    let st2 := st1.rowSwap i piv
    have hd1 : DiagUpTo k st1.M := diagUpTo_rowAdd st hdiag i piv hne (by omega) (Nat.le_refl k) q
    have hd2 : DiagUpTo k st2.M := diagUpTo_rowSwap st1 hd1 i piv (by omega) (Nat.le_refl k)
    have hnew : st2.M piv ⟨k, hkc⟩ = st.M i ⟨k, hkc⟩ % p := by
      show st1.M (swapIdx i piv piv) ⟨k, hkc⟩ = st.M i ⟨k, hkc⟩ % p
      rw [swapIdx_right]
      show (if i = i then st.M i ⟨k, hkc⟩ + q * p else st.M i ⟨k, hkc⟩) = st.M i ⟨k, hkc⟩ % p
      simp only [↓reduceIte]
      have heq := Int.emod_add_mul_ediv (st.M i ⟨k, hkc⟩) p
      have hmul : q * p = -(p * (st.M i ⟨k, hkc⟩ / p)) := by
        show (-(st.M i ⟨k, hkc⟩ / p)) * p = -(p * (st.M i ⟨k, hkc⟩ / p))
        rw [Int.neg_mul, Int.mul_comm]
      rw [hmul]
      omega
    have hnz2 : st2.M piv ⟨k, hkc⟩ ≠ 0 := by rw [hnew]; exact hrem_nz
    have hdec : (st2.M piv ⟨k, hkc⟩).natAbs < p.natAbs := by
      rw [hnew]; exact emod_natAbs_lt hnz
    reducePivot k hkr hkc st2 hd2 hnz2
  | none =>
    have hdiv1 : ∀ i : Fin r, k < i.val → st.M i ⟨k, hkc⟩ % p = 0 := by
      intro i hki
      have hfn := findFin_none hf1 i
      simp only [hki, decide_true, Bool.true_and, decide_eq_false_iff_not, Classical.not_not] at hfn
      exact hfn
    let st1 := elimColBelow k hkr hkc st r (Nat.le_refl r)
    have hspec1 := elimColBelow_spec k hkr hkc st hdiag hdiv1 r (Nat.le_refl r)
    have hd1 : DiagUpTo k st1.M := hspec1.1
    have hpiv1 : st1.M ⟨k, hkr⟩ ⟨k, hkc⟩ = p := hspec1.2.1
    have hcol0 : ∀ i : Fin r, k < i.val → st1.M i ⟨k, hkc⟩ = 0 :=
      fun i hki => hspec1.2.2.1 i hki i.isLt
    match hf2 : findFin c (fun j => decide (k < j.val) && decide (st1.M ⟨k, hkr⟩ j % p ≠ 0)) with
    | some j =>
      have hj := findFin_some hf2
      have hkj : k < j.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.1
      have hrem_nz : st1.M ⟨k, hkr⟩ j % p ≠ 0 := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj; exact hj.2
      let piv : Fin c := ⟨k, hkc⟩
      have hne : piv ≠ j := fun heq => by have : k = j.val := congrArg Fin.val heq; omega
      let q := -(st1.M ⟨k, hkr⟩ j / p)
      let st2 := st1.colAdd piv j hne q
      let st3 := st2.colSwap j piv
      have hd2 : DiagUpTo k st2.M := diagUpTo_colAdd st1 hd1 piv j hne (Nat.le_refl k) (by omega) q
      have hd3 : DiagUpTo k st3.M := diagUpTo_colSwap st2 hd2 j piv (by omega) (Nat.le_refl k)
      have hnew : st3.M ⟨k, hkr⟩ piv = st1.M ⟨k, hkr⟩ j % p := by
        show st2.M ⟨k, hkr⟩ (swapIdx j piv piv) = st1.M ⟨k, hkr⟩ j % p
        rw [swapIdx_right]
        show (if j = j then st1.M ⟨k, hkr⟩ j + st1.M ⟨k, hkr⟩ piv * q else st1.M ⟨k, hkr⟩ j) =
          st1.M ⟨k, hkr⟩ j % p
        simp only [↓reduceIte]
        rw [hpiv1]
        have heq := Int.emod_add_mul_ediv (st1.M ⟨k, hkr⟩ j) p
        have hmul : p * q = -(p * (st1.M ⟨k, hkr⟩ j / p)) := by
          show p * (-(st1.M ⟨k, hkr⟩ j / p)) = -(p * (st1.M ⟨k, hkr⟩ j / p))
          exact Int.mul_neg p _
        rw [hmul]
        omega
      have hnz3 : st3.M ⟨k, hkr⟩ piv ≠ 0 := by rw [hnew]; exact hrem_nz
      have hdec : (st3.M ⟨k, hkr⟩ piv).natAbs < p.natAbs := by
        rw [hnew]; exact emod_natAbs_lt hnz
      reducePivot k hkr hkc st3 hd3 hnz3
    | none =>
      have hdiv2 : ∀ j : Fin c, k < j.val → st1.M ⟨k, hkr⟩ j % st1.M ⟨k, hkr⟩ ⟨k, hkc⟩ = 0 := by
        intro j hkj
        rw [hpiv1]
        have hfn := findFin_none hf2 j
        simp only [hkj, decide_true, Bool.true_and, decide_eq_false_iff_not, Classical.not_not] at hfn
        exact hfn
      let st2 := elimRowRight k hkr hkc st1 c (Nat.le_refl c)
      have hspec2 := elimRowRight_spec k hkr hkc st1 hd1 hcol0 hdiv2 c (Nat.le_refl c)
      ⟨st2, by
        intro i j hlt hne
        by_cases hlt0 : i.val < k ∨ j.val < k
        · exact hspec2.1 i j hlt0 hne
        · by_cases hik : i.val = k
          · have hi' : i = ⟨k, hkr⟩ := Fin.ext hik
            subst hi'
            have hkj : k < j.val := by omega
            exact hspec2.2.2.2.1 j hkj j.isLt
          · have hjk : j.val = k := by omega
            have hj' : j = ⟨k, hkc⟩ := Fin.ext hjk
            subst hj'
            have hki : k < i.val := by omega
            exact hspec2.2.2.1 i hki⟩
termination_by (st.M ⟨k, hkr⟩ ⟨k, hkc⟩).natAbs

-- Outer loop: diagonalize from step `k` up to `min r c`
def diagLoop {r c : Nat} {A : Mat r c} (k : Nat) (st : UnimodState A)
    (hdiag : DiagUpTo k st.M) : { st' : UnimodState A // IsDiagonal st'.M } :=
  if hk : k < min r c then
    have hkr : k < r := by omega
    have hkc : k < c := by omega
    match hf : findActiveNonzero k st.M with
    | none =>
      ⟨st, by
        intro i j hne
        by_cases hlt : i.val < k ∨ j.val < k
        · exact hdiag i j hlt hne
        · exact findActiveNonzero_none hf i j (by omega) (by omega)⟩
    | some (i, j) =>
      have ⟨hi, hj, hnz⟩ := findActiveNonzero_some hf
      let st1 := st.rowSwap ⟨k, hkr⟩ i
      let st2 := st1.colSwap ⟨k, hkc⟩ j
      have hd1 : DiagUpTo k st1.M := diagUpTo_rowSwap st hdiag ⟨k, hkr⟩ i (Nat.le_refl k) hi
      have hd2 : DiagUpTo k st2.M := diagUpTo_colSwap st1 hd1 ⟨k, hkc⟩ j (Nat.le_refl k) hj
      have hnz2 : st2.M ⟨k, hkr⟩ ⟨k, hkc⟩ ≠ 0 := by
        show st.M (swapIdx ⟨k, hkr⟩ i ⟨k, hkr⟩) (swapIdx ⟨k, hkc⟩ j ⟨k, hkc⟩) ≠ 0
        rw [swapIdx_left, swapIdx_left]
        exact hnz
      let ⟨st3, hd3⟩ := reducePivot k hkr hkc st2 hd2 hnz2
      diagLoop (k + 1) st3 hd3
  else
    ⟨st, diagUpTo_min (by
      intro i j hlt hne
      apply hdiag i j _ hne
      omega)⟩
termination_by min r c - k

structure DiagDecomp {r c : Nat} (A : Mat r c) where
  st    : UnimodState A
  hDiag : IsDiagonal st.M

def diagDecomp {r c : Nat} (A : Mat r c) : DiagDecomp A :=
  let res := diagLoop 0 (UnimodState.init A) (diagUpTo_zero A)
  ⟨res.val, res.property⟩

-- ============================================================================
-- Section 5: Complete Integral Linear System Solver (`A * x = b` over `Int`)
-- ============================================================================

theorem matVec_diag {r c : Nat} {D : Mat r c} (hD : IsDiagonal D) (w : Vec c) (i : Fin r) :
    matVec D w i = if h : i.val < c then D i ⟨i.val, h⟩ * w ⟨i.val, h⟩ else 0 := by
  simp only [matVec]
  by_cases h : i.val < c
  · simp only [h, ↓reduceDIte]
    rw [finSum_single ⟨i.val, h⟩]
    intro j hj
    have hne : i.val ≠ j.val := fun heq => hj (Fin.ext heq.symm)
    rw [hD i j hne, Int.zero_mul]
  · simp only [h, ↓reduceDIte]
    rw [finSum_congr (g := fun _ => (0 : Int))]
    · exact finSum_zero c
    · intro j
      have hne : i.val ≠ j.val := by omega
      rw [hD i j hne, Int.zero_mul]

def checkDiagSolvable {r c : Nat} (D : Mat r c) (b' : Vec r) : Bool :=
  (findFin r (fun i =>
    if h : i.val < c then
      let d := D i ⟨i.val, h⟩
      if d = 0 then decide (b' i ≠ 0) else decide (b' i % d ≠ 0)
    else
      decide (b' i ≠ 0))).isNone

theorem checkDiagSolvable_true_iff {r c : Nat} (D : Mat r c) (b' : Vec r) :
    checkDiagSolvable D b' = true ↔
      ∀ i : Fin r,
        (if h : i.val < c then
          (D i ⟨i.val, h⟩ = 0 → b' i = 0) ∧ (D i ⟨i.val, h⟩ ≠ 0 → b' i % D i ⟨i.val, h⟩ = 0)
        else
          b' i = 0) := by
  unfold checkDiagSolvable
  constructor
  · intro h i
    cases hf : findFin r (fun i =>
      if h : i.val < c then
        let d := D i ⟨i.val, h⟩
        if d = 0 then decide (b' i ≠ 0) else decide (b' i % d ≠ 0)
      else
        decide (b' i ≠ 0)) with
    | some idx =>
      rw [hf] at h; simp at h
    | none =>
      have hfn := findFin_none hf i
      by_cases hc : i.val < c
      · simp only [hc, ↓reduceDIte] at hfn ⊢
        constructor
        · intro hd0
          simp only [hd0, ↓reduceIte, decide_eq_false_iff_not, Classical.not_not] at hfn
          exact hfn
        · intro hdnz
          simp only [hdnz, ↓reduceIte, decide_eq_false_iff_not, Classical.not_not] at hfn
          exact hfn
      · simp only [hc, ↓reduceDIte, decide_eq_false_iff_not, Classical.not_not] at hfn ⊢
        exact hfn
  · intro hall
    cases hf : findFin r (fun i =>
      if h : i.val < c then
        let d := D i ⟨i.val, h⟩
        if d = 0 then decide (b' i ≠ 0) else decide (b' i % d ≠ 0)
      else
        decide (b' i ≠ 0)) with
    | none => rfl
    | some idx =>
      have hfs := findFin_some hf
      have hi := hall idx
      by_cases hc : idx.val < c
      · simp only [hc, ↓reduceDIte] at hfs hi
        by_cases hd0 : D idx ⟨idx.val, hc⟩ = 0
        · simp only [hd0, ↓reduceIte, decide_eq_true_eq] at hfs
          exact absurd (hi.1 hd0) hfs
        · simp only [hd0, ↓reduceIte, decide_eq_true_eq] at hfs
          exact absurd (hi.2 hd0) hfs
      · simp only [hc, ↓reduceDIte, decide_eq_true_eq] at hfs hi
        exact absurd hi hfs

def solveIntLinear {r c : Nat} (A : Mat r c) (b : Vec r) : Option (Vec c) :=
  let dc := diagDecomp A
  let D := dc.st.M
  let b' := matVec dc.st.U b
  if checkDiagSolvable D b' then
    let w : Vec c := fun j =>
      if h : j.val < r then
        let d := D ⟨j.val, h⟩ j
        if d = 0 then 0 else b' ⟨j.val, h⟩ / d
      else 0
    some (matVec dc.st.V w)
  else
    none

theorem solveIntLinear_sound {r c : Nat} (A : Mat r c) (b : Vec r) {x : Vec c}
    (h : solveIntLinear A b = some x) : matVec A x = b := by
  unfold solveIntLinear at h
  dsimp only at h
  let dc := diagDecomp A
  have hcheck : checkDiagSolvable dc.st.M (matVec dc.st.U b) = true := by
    by_cases hc : checkDiagSolvable dc.st.M (matVec dc.st.U b) = true
    · exact hc
    · simp [dc, hc] at h
  simp only [dc] at hcheck
  simp only [hcheck, ↓reduceIte, Option.some.injEq] at h
  have hall := (checkDiagSolvable_true_iff dc.st.M (matVec dc.st.U b)).mp hcheck
  let w : Vec c := fun j =>
    if hj : j.val < r then
      let d := dc.st.M ⟨j.val, hj⟩ j
      if d = 0 then 0 else matVec dc.st.U b ⟨j.val, hj⟩ / d
    else 0
  have hx : x = matVec dc.st.V w := h.symm
  have hDw : matVec dc.st.M w = matVec dc.st.U b := by
    funext i
    rw [matVec_diag dc.hDiag w i]
    have hi := hall i
    by_cases hc : i.val < c
    · simp only [hc, ↓reduceDIte] at hi ⊢
      have hw : w ⟨i.val, hc⟩ = if dc.st.M i ⟨i.val, hc⟩ = 0 then 0
          else matVec dc.st.U b i / dc.st.M i ⟨i.val, hc⟩ := by
        simp only [w, i.isLt, ↓reduceDIte]
      rw [hw]
      by_cases hd0 : dc.st.M i ⟨i.val, hc⟩ = 0
      · simp only [hd0, ↓reduceIte, Int.zero_mul]
        exact (hi.1 hd0).symm
      · simp only [hd0, ↓reduceIte]
        have hrem := hi.2 hd0
        have heq := Int.emod_add_mul_ediv (matVec dc.st.U b i) (dc.st.M i ⟨i.val, hc⟩)
        rw [hrem, Int.zero_add] at heq
        exact heq
    · simp only [hc, ↓reduceDIte] at hi ⊢
      exact hi.symm
  have h1 : matVec dc.st.U (matVec A x) = matVec dc.st.U b := by
    rw [hx, ← matVec_matMul, ← matVec_matMul, dc.st.hEq, hDw]
  have h2 := congrArg (matVec dc.st.Uinv) h1
  rw [← matVec_matMul dc.st.Uinv dc.st.U (matVec A x), dc.st.hUU', matVec_id,
      ← matVec_matMul dc.st.Uinv dc.st.U b, dc.st.hUU', matVec_id] at h2
  exact h2

theorem solveIntLinear_complete {r c : Nat} (A : Mat r c) (b : Vec r)
    (h : solveIntLinear A b = none) : ∀ x : Vec c, matVec A x ≠ b := by
  intro x hAx
  unfold solveIntLinear at h
  dsimp only at h
  let dc := diagDecomp A
  have hcheck : checkDiagSolvable dc.st.M (matVec dc.st.U b) = true := by
    rw [checkDiagSolvable_true_iff]
    let w := matVec dc.st.Vinv x
    have hDw : matVec dc.st.M w = matVec dc.st.U b := by
      rw [← hAx, ← dc.st.hEq]
      rw [matVec_matMul, matVec_matMul, ← matVec_matMul dc.st.V, dc.st.hVV, matVec_id]
    intro i
    have hi := congrFun hDw i
    rw [matVec_diag dc.hDiag w i] at hi
    by_cases hc : i.val < c
    · simp only [hc, ↓reduceDIte] at hi ⊢
      constructor
      · intro hd0
        rw [hd0, Int.zero_mul] at hi
        exact hi.symm
      · intro _
        rw [← hi]
        exact Int.mul_emod_right _ _
    · simp only [hc, ↓reduceDIte] at hi ⊢
      exact hi.symm
  simp only [dc] at hcheck
  simp [hcheck] at h

theorem solveIntLinear_iff {r c : Nat} (A : Mat r c) (b : Vec r) :
    (∃ x : Vec c, matVec A x = b) ↔ (solveIntLinear A b).isSome = true := by
  constructor
  · rintro ⟨x, hx⟩
    cases hs : solveIntLinear A b with
    | none => exact absurd hx (solveIntLinear_complete A b hs x)
    | some _ => rfl
  · intro h
    cases hs : solveIntLinear A b with
    | none => rw [hs] at h; simp at h
    | some x => exact ⟨x, solveIntLinear_sound A b hs⟩

-- Kernel of diagonal matrix `D`
def InDiagKernel {r c : Nat} (D : Mat r c) (u : Vec c) : Prop :=
  ∀ j : Fin c, ∀ (hj : j.val < r), D ⟨j.val, hj⟩ j ≠ 0 → u j = 0

theorem matVec_diag_zero_iff {r c : Nat} {D : Mat r c} (hD : IsDiagonal D) (u : Vec c) :
    matVec D u = vecZero r ↔ InDiagKernel D u := by
  constructor
  · intro h j hj hdnz
    have hi := congrFun h ⟨j.val, hj⟩
    rw [matVec_diag hD u ⟨j.val, hj⟩] at hi
    simp only [j.isLt, ↓reduceDIte, vecZero] at hi
    rcases Int.mul_eq_zero.mp hi with hd0 | hu0
    · exact absurd hd0 hdnz
    · exact hu0
  · intro hker
    funext i
    rw [matVec_diag hD u i]
    simp only [vecZero]
    by_cases hc : i.val < c
    · simp only [hc, ↓reduceDIte]
      by_cases hd0 : D i ⟨i.val, hc⟩ = 0
      · rw [hd0, Int.zero_mul]
      · have hu0 := hker ⟨i.val, hc⟩ i.isLt hd0
        rw [hu0, Int.mul_zero]
    · simp only [hc, ↓reduceDIte]

theorem solveIntLinear_all_solutions {r c : Nat} (A : Mat r c) (b : Vec r)
    (x0 : Vec c) (hx0 : matVec A x0 = b) (x : Vec c) :
    matVec A x = b ↔
      ∃ u : Vec c, InDiagKernel (diagDecomp A).st.M u ∧
        x = vecAdd x0 (matVec (diagDecomp A).st.V u) := by
  let dc := diagDecomp A
  constructor
  · intro hx
    let u := matVec dc.st.Vinv (vecSub x x0)
    refine ⟨u, ?_, ?_⟩
    · rw [← matVec_diag_zero_iff dc.hDiag]
      rw [← dc.st.hEq, matVec_matMul, matVec_matMul, ← matVec_matMul dc.st.V,
          dc.st.hVV, matVec_id, matVec_sub, hx, hx0]
      have hsub : vecSub b b = vecZero r := by
        funext i; simp only [vecSub, vecZero]; omega
      rw [hsub, matVec_zero]
    · funext j
      have hVu : matVec dc.st.V u = vecSub x x0 := by
        rw [← matVec_matMul, dc.st.hVV, matVec_id]
      rw [hVu]
      simp only [vecAdd, vecSub]
      omega
  · rintro ⟨u, hker, rfl⟩
    rw [matVec_add, hx0]
    have hAu : matVec A (matVec dc.st.V u) = vecZero r := by
      have hDu : matVec dc.st.M u = vecZero r := (matVec_diag_zero_iff dc.hDiag u).mpr hker
      have h1 : matVec dc.st.U (matVec A (matVec dc.st.V u)) = vecZero r := by
        rw [← matVec_matMul, ← matVec_matMul, dc.st.hEq, hDu]
      have h2 := congrArg (matVec dc.st.Uinv) h1
      rw [← matVec_matMul, dc.st.hUU', matVec_id, matVec_zero] at h2
      exact h2
    rw [hAu]
    funext i
    simp only [vecAdd, vecZero]
    omega

-- ============================================================================
-- Section 6: The n-Cyclic Refined Neutrosophic Ring of Integers `ZNI n`
--            and Universal Ring Isomorphism `ZNI n ≃ Int × Z[C_n]`
-- ============================================================================

-- Cyclic arithmetic on `Fin n` (for `n > 0`, guaranteed automatically by having an element `i : Fin n`)
def finAdd {n : Nat} (i j : Fin n) : Fin n :=
  ⟨(i.val + j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

def finSub {n : Nat} (i j : Fin n) : Fin n :=
  ⟨(i.val + n - j.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

theorem finSub_sub_cancel {n : Nat} (k j : Fin n) : finSub k (finSub k j) = j := by
  apply Fin.ext
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le k.val) k.isLt
  have hk := k.isLt
  have hj := j.isLt
  show (k.val + n - (k.val + n - j.val) % n) % n = j.val
  by_cases hle : j.val ≤ k.val
  · have h1 : (k.val + n - j.val) % n = k.val - j.val := by
      have : k.val + n - j.val = (k.val - j.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    have : k.val + n - (k.val - j.val) = j.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  · have h1 : (k.val + n - j.val) % n = k.val + n - j.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have : k.val + n - (k.val + n - j.val) = j.val := by omega
    rw [this, Nat.mod_eq_of_lt hj]

theorem finSub_zero {n : Nat} (hn : 0 < n) (k : Fin n) : finSub k ⟨0, hn⟩ = k := by
  apply Fin.ext
  show (k.val + n - 0) % n = k.val
  rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

theorem finSub_eq_zero_iff {n : Nat} (hn : 0 < n) (i j : Fin n) :
    finSub i j = ⟨0, hn⟩ ↔ i = j := by
  have hi := i.isLt
  have hj := j.isLt
  constructor
  · intro h
    have hv : (i.val + n - j.val) % n = 0 := congrArg Fin.val h
    apply Fin.ext
    by_cases hle : j.val ≤ i.val
    · have h1 : (i.val + n - j.val) % n = i.val - j.val := by
        have : i.val + n - j.val = (i.val - j.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · have h1 : (i.val + n - j.val) % n = i.val + n - j.val := Nat.mod_eq_of_lt (by omega)
      omega
  · intro h
    subst h
    apply Fin.ext
    show (i.val + n - i.val) % n = 0
    have : i.val + n - i.val = n := by omega
    rw [this, Nat.mod_self]

theorem nat_mod_sub_of_ge {a n : Nat} (hle : n ≤ a) (hlt : a < n + n) : a % n = a - n := by
  have h : a = (a - n) + n := by omega
  conv => lhs; rw [h]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem finSub_add_assoc {n : Nat} (k s j : Fin n) :
    finSub (finSub k j) s = finSub k (finAdd s j) := by
  apply Fin.ext
  have hk := k.isLt
  have hs := s.isLt
  have hj := j.isLt
  show ((k.val + n - j.val) % n + n - s.val) % n = (k.val + n - (s.val + j.val) % n) % n
  by_cases h1 : j.val ≤ k.val
  · have hm1 : (k.val + n - j.val) % n = k.val - j.val := by
      have : k.val + n - j.val = (k.val - j.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm1]
    by_cases h2 : s.val + j.val < n
    · rw [Nat.mod_eq_of_lt h2]
      have : k.val - j.val + n - s.val = k.val + n - (s.val + j.val) := by omega
      rw [this]
    · have hm2 : (s.val + j.val) % n = s.val + j.val - n :=
        nat_mod_sub_of_ge (by omega) (by omega)
      rw [hm2]
      have : k.val + n - (s.val + j.val - n) = (k.val - j.val + n - s.val) + n := by omega
      rw [this, Nat.add_mod_right]
  · have hm1 : (k.val + n - j.val) % n = k.val + n - j.val := Nat.mod_eq_of_lt (by omega)
    rw [hm1]
    by_cases h2 : s.val + j.val < n
    · rw [Nat.mod_eq_of_lt h2]
      have : k.val + n - j.val + n - s.val = (k.val + n - (s.val + j.val)) + n := by omega
      rw [this, Nat.add_mod_right]
    · have hm2 : (s.val + j.val) % n = s.val + j.val - n :=
        nat_mod_sub_of_ge (by omega) (by omega)
      rw [hm2]
      have : k.val + n - j.val + n - s.val = k.val + n - (s.val + j.val - n) := by omega
      rw [this]

theorem finAdd_sub_cancel {n : Nat} (s j : Fin n) : finSub (finAdd s j) j = s := by
  apply Fin.ext
  have hs := s.isLt
  have hj := j.isLt
  show ((s.val + j.val) % n + n - j.val) % n = s.val
  by_cases h : s.val + j.val < n
  · rw [Nat.mod_eq_of_lt h]
    have : s.val + j.val + n - j.val = s.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  · have hm : (s.val + j.val) % n = s.val + j.val - n :=
      nat_mod_sub_of_ge (by omega) (by omega)
    rw [hm]
    have : s.val + j.val - n + n - j.val = s.val := by omega
    rw [this, Nat.mod_eq_of_lt hs]

theorem finSub_add_cancel {n : Nat} (t j : Fin n) : finAdd (finSub t j) j = t := by
  apply Fin.ext
  have ht := t.isLt
  have hj := j.isLt
  show ((t.val + n - j.val) % n + j.val) % n = t.val
  by_cases h : j.val ≤ t.val
  · have hm : (t.val + n - j.val) % n = t.val - j.val := by
      have : t.val + n - j.val = (t.val - j.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have : t.val - j.val + j.val = t.val := by omega
    rw [this, Nat.mod_eq_of_lt ht]
  · have hm : (t.val + n - j.val) % n = t.val + n - j.val := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have : t.val + n - j.val + j.val = t.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

-- Cyclic convolution on `Z[C_n]` (= `Vec n`) and circulant matrix
def conv {n : Nat} (u v : Vec n) : Vec n :=
  fun k => finSum (fun j => u (finSub k j) * v j)

def circMat {n : Nat} (u : Vec n) : Mat n n :=
  fun i j => u (finSub i j)

theorem matVec_circMat {n : Nat} (u v : Vec n) : matVec (circMat u) v = conv u v := rfl

def convOne {n : Nat} (hn : 0 < n) : Vec n :=
  fun k => if k = ⟨0, hn⟩ then 1 else 0

theorem conv_zero_left {n : Nat} (v : Vec n) : conv (vecZero n) v = vecZero n := by
  funext k; simp only [conv, vecZero]
  rw [finSum_congr (g := fun _ => (0 : Int)) (fun j => Int.zero_mul _)]
  exact finSum_zero n

theorem conv_zero_right {n : Nat} (u : Vec n) : conv u (vecZero n) = vecZero n := by
  funext k; simp only [conv, vecZero]
  rw [finSum_congr (g := fun _ => (0 : Int)) (fun j => Int.mul_zero _)]
  exact finSum_zero n

theorem conv_add_left {n : Nat} (u v w : Vec n) :
    conv (vecAdd u v) w = vecAdd (conv u w) (conv v w) := by
  funext k; simp only [conv, vecAdd]
  rw [finSum_congr (fun j => Int.add_mul (u (finSub k j)) (v (finSub k j)) (w j)), finSum_add]

theorem conv_add_right {n : Nat} (u v w : Vec n) :
    conv u (vecAdd v w) = vecAdd (conv u v) (conv u w) := by
  funext k; simp only [conv, vecAdd]
  rw [finSum_congr (fun j => Int.mul_add (u (finSub k j)) (v j) (w j)), finSum_add]

theorem conv_comm {n : Nat} (u v : Vec n) : conv u v = conv v u := by
  funext k
  simp only [conv]
  have hbij := finSum_bij (finSub k) (finSub k)
    (finSub_sub_cancel k) (finSub_sub_cancel k) (fun j => v (finSub k j) * u j)
  rw [← hbij]
  apply finSum_congr
  intro j
  rw [finSub_sub_cancel, Int.mul_comm]

theorem conv_assoc {n : Nat} (u v w : Vec n) : conv (conv u v) w = conv u (conv v w) := by
  funext k
  simp only [conv]
  have h1 : ∀ j : Fin n, finSum (fun s => u (finSub (finSub k j) s) * v s) * w j =
      finSum (fun s => u (finSub (finSub k j) s) * v s * w j) :=
    fun j => (finSum_mul_right _ _).symm
  rw [finSum_congr h1]
  have hshift : ∀ j : Fin n,
      finSum (fun s => u (finSub (finSub k j) s) * v s * w j) =
      finSum (fun t => u (finSub k t) * (v (finSub t j) * w j)) := by
    intro j
    have hbij := finSum_bij (fun s => finAdd s j) (fun t => finSub t j)
      (fun t => finSub_add_cancel t j) (fun s => finAdd_sub_cancel s j)
      (fun t => u (finSub k t) * (v (finSub t j) * w j))
    rw [← hbij]
    apply finSum_congr
    intro s
    rw [finAdd_sub_cancel, finSub_add_assoc, Int.mul_assoc]
  rw [finSum_congr hshift, finSum_comm]
  apply finSum_congr
  intro t
  rw [finSum_mul_left]

theorem conv_one_left {n : Nat} (hn : 0 < n) (v : Vec n) : conv (convOne hn) v = v := by
  funext k
  simp only [conv, convOne]
  have h : ∀ j : Fin n, (if finSub k j = ⟨0, hn⟩ then (1 : Int) else 0) * v j =
      if k = j then v k else 0 := by
    intro j
    by_cases hkj : k = j
    · subst hkj
      have hz := (finSub_eq_zero_iff hn k k).mpr rfl
      simp [hz]
    · have hnz : finSub k j ≠ ⟨0, hn⟩ := fun h0 => hkj ((finSub_eq_zero_iff hn k j).mp h0)
      simp [hkj, hnz]
  rw [finSum_congr h, finSum_ite_eq']

theorem conv_one_right {n : Nat} (hn : 0 < n) (u : Vec n) : conv u (convOne hn) = u := by
  rw [conv_comm, conv_one_left]

-- The n-cyclic refined neutrosophic ring of integers `ZNI n`
-- Element `⟨a₀, a⟩` represents `a₀ + a(0) I_n + a(1) I_1 + ... + a(n-1) I_{n-1}`
-- where `I_i * I_j = I_{(i + j) mod n}` (with residue 0 identified with `I_n`).
structure ZNI (n : Nat) where
  scalar : Int
  indet  : Vec n

theorem ZNI.ext {n : Nat} {a b : ZNI n} (hs : a.scalar = b.scalar) (hi : a.indet = b.indet) :
    a = b := by
  cases a; cases b; simp only at hs hi; subst hs; subst hi; rfl

def ZNI.zero (n : Nat) : ZNI n := ⟨0, vecZero n⟩
def ZNI.one (n : Nat) : ZNI n := ⟨1, vecZero n⟩
def ZNI.add {n : Nat} (a b : ZNI n) : ZNI n := ⟨a.scalar + b.scalar, vecAdd a.indet b.indet⟩
def ZNI.neg {n : Nat} (a : ZNI n) : ZNI n := ⟨-a.scalar, vecNeg a.indet⟩
def ZNI.sub {n : Nat} (a b : ZNI n) : ZNI n := ⟨a.scalar - b.scalar, vecSub a.indet b.indet⟩
def ZNI.mul {n : Nat} (a b : ZNI n) : ZNI n :=
  ⟨a.scalar * b.scalar,
   fun k => a.scalar * b.indet k + b.scalar * a.indet k + conv a.indet b.indet k⟩

instance {n : Nat} : Zero (ZNI n) := ⟨ZNI.zero n⟩
instance {n : Nat} : One (ZNI n) := ⟨ZNI.one n⟩
instance {n : Nat} : Add (ZNI n) := ⟨ZNI.add⟩
instance {n : Nat} : Neg (ZNI n) := ⟨ZNI.neg⟩
instance {n : Nat} : Sub (ZNI n) := ⟨ZNI.sub⟩
instance {n : Nat} : Mul (ZNI n) := ⟨ZNI.mul⟩

-- Universal Ring Isomorphism `phi : ZNI n ≃ Int × Z[C_n]`
def phi {n : Nat} (hn : 0 < n) (a : ZNI n) : Int × Vec n :=
  (a.scalar, fun k => if k = ⟨0, hn⟩ then a.scalar + a.indet k else a.indet k)

def psi {n : Nat} (hn : 0 < n) (p : Int × Vec n) : ZNI n :=
  ⟨p.1, fun k => if k = ⟨0, hn⟩ then p.2 k - p.1 else p.2 k⟩

theorem psi_phi {n : Nat} (hn : 0 < n) (a : ZNI n) : psi hn (phi hn a) = a := by
  apply ZNI.ext
  · rfl
  · funext k
    simp only [psi, phi]
    by_cases hk : k = ⟨0, hn⟩
    · simp only [hk, ↓reduceIte]; omega
    · simp only [hk, ↓reduceIte]

theorem phi_psi {n : Nat} (hn : 0 < n) (p : Int × Vec n) : phi hn (psi hn p) = p := by
  cases p with
  | mk c u =>
    apply Prod.ext
    · rfl
    · funext k
      simp only [phi, psi]
      by_cases hk : k = ⟨0, hn⟩
      · simp only [hk, ↓reduceIte]; omega
      · simp only [hk, ↓reduceIte]

theorem phi_inj {n : Nat} (hn : 0 < n) {a b : ZNI n} (h : phi hn a = phi hn b) : a = b := by
  have := congrArg (psi hn) h
  rw [psi_phi, psi_phi] at this
  exact this

theorem phi_zero {n : Nat} (hn : 0 < n) : phi hn (0 : ZNI n) = (0, vecZero n) := by
  apply Prod.ext
  · rfl
  · funext k
    change (if k = ⟨0, hn⟩ then (0 : Int) + 0 else 0) = 0
    by_cases hk : k = ⟨0, hn⟩ <;> simp [hk]

theorem phi_one {n : Nat} (hn : 0 < n) : phi hn (1 : ZNI n) = (1, convOne hn) := by
  apply Prod.ext
  · rfl
  · funext k
    change (if k = ⟨0, hn⟩ then (1 : Int) + 0 else 0) = if k = ⟨0, hn⟩ then 1 else 0
    by_cases hk : k = ⟨0, hn⟩ <;> simp [hk]

theorem phi_add {n : Nat} (hn : 0 < n) (a b : ZNI n) :
    phi hn (a + b) = ((phi hn a).1 + (phi hn b).1, vecAdd (phi hn a).2 (phi hn b).2) := by
  apply Prod.ext
  · rfl
  · funext k
    change (if k = ⟨0, hn⟩ then (a.scalar + b.scalar) + (a.indet k + b.indet k)
            else a.indet k + b.indet k) =
           (if k = ⟨0, hn⟩ then a.scalar + a.indet k else a.indet k) +
           (if k = ⟨0, hn⟩ then b.scalar + b.indet k else b.indet k)
    by_cases hk : k = ⟨0, hn⟩
    · simp only [hk, ↓reduceIte]; omega
    · simp only [hk, ↓reduceIte]

theorem phi_sub {n : Nat} (hn : 0 < n) (a b : ZNI n) :
    phi hn (a - b) = ((phi hn a).1 - (phi hn b).1, vecSub (phi hn a).2 (phi hn b).2) := by
  apply Prod.ext
  · rfl
  · funext k
    change (if k = ⟨0, hn⟩ then (a.scalar - b.scalar) + (a.indet k - b.indet k)
            else a.indet k - b.indet k) =
           (if k = ⟨0, hn⟩ then a.scalar + a.indet k else a.indet k) -
           (if k = ⟨0, hn⟩ then b.scalar + b.indet k else b.indet k)
    by_cases hk : k = ⟨0, hn⟩
    · simp only [hk, ↓reduceIte]; omega
    · simp only [hk, ↓reduceIte]

theorem phi_neg {n : Nat} (hn : 0 < n) (a : ZNI n) :
    phi hn (-a) = (-(phi hn a).1, vecNeg (phi hn a).2) := by
  apply Prod.ext
  · rfl
  · funext k
    change (if k = ⟨0, hn⟩ then -a.scalar + -a.indet k else -a.indet k) =
           -(if k = ⟨0, hn⟩ then a.scalar + a.indet k else a.indet k)
    by_cases hk : k = ⟨0, hn⟩
    · simp only [hk, ↓reduceIte]; omega
    · simp only [hk, ↓reduceIte]

theorem conv_smul_left {n : Nat} (c : Int) (u v : Vec n) :
    conv (fun k => c * u k) v = fun k => c * conv u v k := by
  funext k
  simp only [conv]
  have h : ∀ j : Fin n, c * u (finSub k j) * v j = c * (u (finSub k j) * v j) :=
    fun j => Int.mul_assoc _ _ _
  rw [finSum_congr h, finSum_mul_left]

theorem conv_smul_right {n : Nat} (c : Int) (u v : Vec n) :
    conv u (fun k => c * v k) = fun k => c * conv u v k := by
  rw [conv_comm, conv_smul_left, conv_comm]

theorem phi_mul {n : Nat} (hn : 0 < n) (a b : ZNI n) :
    phi hn (a * b) = ((phi hn a).1 * (phi hn b).1, conv (phi hn a).2 (phi hn b).2) := by
  apply Prod.ext
  · rfl
  · have ha : (phi hn a).2 = vecAdd (fun k => a.scalar * convOne hn k) a.indet := by
      funext k
      simp only [phi, vecAdd, convOne]
      by_cases hk : k = ⟨0, hn⟩ <;> simp [hk]
    have hb : (phi hn b).2 = vecAdd (fun k => b.scalar * convOne hn k) b.indet := by
      funext k
      simp only [phi, vecAdd, convOne]
      by_cases hk : k = ⟨0, hn⟩ <;> simp [hk]
    rw [ha, hb, conv_add_left, conv_add_right, conv_add_right]
    rw [conv_smul_left, conv_smul_right, conv_one_left hn, conv_smul_left, conv_one_left hn]
    rw [conv_smul_right, conv_one_right hn]
    funext k
    simp only [phi, vecAdd, convOne]
    change (if k = ⟨0, hn⟩ then a.scalar * b.scalar + (a.scalar * b.indet k + b.scalar * a.indet k + conv a.indet b.indet k)
            else a.scalar * b.indet k + b.scalar * a.indet k + conv a.indet b.indet k) =
           (a.scalar * (b.scalar * (if k = ⟨0, hn⟩ then 1 else 0)) + a.scalar * b.indet k) +
           (b.scalar * a.indet k + conv a.indet b.indet k)
    by_cases hk : k = ⟨0, hn⟩
    · simp only [hk, ↓reduceIte, Int.mul_one]; omega
    · simp only [hk, ↓reduceIte, Int.mul_zero]; omega

-- Commutative unital ring laws for `ZNI n` (`n > 0`), deduced directly via `phi`
theorem ZNI.add_comm {n : Nat} (hn : 0 < n) (a b : ZNI n) : a + b = b + a := by
  apply phi_inj hn
  rw [phi_add, phi_add]
  apply Prod.ext (Int.add_comm _ _)
  funext k; simp only [vecAdd]; exact Int.add_comm _ _

theorem ZNI.add_assoc {n : Nat} (hn : 0 < n) (a b c : ZNI n) : (a + b) + c = a + (b + c) := by
  apply phi_inj hn
  rw [phi_add, phi_add, phi_add, phi_add]
  apply Prod.ext (Int.add_assoc _ _ _)
  funext k; simp only [vecAdd]; exact Int.add_assoc _ _ _

theorem ZNI.add_zero {n : Nat} (hn : 0 < n) (a : ZNI n) : a + 0 = a := by
  apply phi_inj hn
  rw [phi_add, phi_zero]
  apply Prod.ext (Int.add_zero _)
  funext k; simp only [vecAdd, vecZero]; exact Int.add_zero _

theorem ZNI.add_neg_cancel {n : Nat} (hn : 0 < n) (a : ZNI n) : a + (-a) = 0 := by
  apply phi_inj hn
  rw [phi_add, phi_neg, phi_zero]
  apply Prod.ext (Int.add_right_neg _)
  funext k; simp only [vecAdd, vecNeg, vecZero]; exact Int.add_right_neg _

theorem ZNI.mul_comm {n : Nat} (hn : 0 < n) (a b : ZNI n) : a * b = b * a := by
  apply phi_inj hn
  rw [phi_mul, phi_mul]
  exact Prod.ext (Int.mul_comm _ _) (conv_comm _ _)

theorem ZNI.mul_assoc {n : Nat} (hn : 0 < n) (a b c : ZNI n) : (a * b) * c = a * (b * c) := by
  apply phi_inj hn
  rw [phi_mul, phi_mul, phi_mul, phi_mul]
  exact Prod.ext (Int.mul_assoc _ _ _) (conv_assoc _ _ _)

theorem ZNI.one_mul {n : Nat} (hn : 0 < n) (a : ZNI n) : 1 * a = a := by
  apply phi_inj hn
  rw [phi_mul, phi_one]
  exact Prod.ext (Int.one_mul _) (conv_one_left hn _)

theorem ZNI.mul_one {n : Nat} (hn : 0 < n) (a : ZNI n) : a * 1 = a := by
  rw [ZNI.mul_comm hn, ZNI.one_mul hn]

theorem ZNI.left_distrib {n : Nat} (hn : 0 < n) (a b c : ZNI n) :
    a * (b + c) = a * b + a * c := by
  apply phi_inj hn
  rw [phi_mul, phi_add, phi_add, phi_mul, phi_mul]
  exact Prod.ext (Int.mul_add _ _ _) (conv_add_right _ _ _)

theorem ZNI.right_distrib {n : Nat} (hn : 0 < n) (a b c : ZNI n) :
    (a + b) * c = a * c + b * c := by
  rw [ZNI.mul_comm hn, ZNI.left_distrib hn, ZNI.mul_comm hn c a, ZNI.mul_comm hn c b]

theorem ZNI.sub_eq_add_neg {n : Nat} (hn : 0 < n) (a b : ZNI n) : a - b = a + (-b) := by
  apply phi_inj hn
  rw [phi_sub, phi_add, phi_neg]
  apply Prod.ext (by omega)
  funext k; simp only [vecSub, vecAdd, vecNeg]; omega

-- ============================================================================
-- Section 7: Resolution of Open Problem 35 (Division in `ZNI n`)
-- ============================================================================

def DivZNI {n : Nat} (a b : ZNI n) : Prop :=
  ∃ q : ZNI n, a * q = b

-- Exact divisibility and quotient computation algorithm for ALL `a, b ∈ ZNI n`
def divideInt (a b : Int) : Option Int :=
  if a = 0 then
    if b = 0 then some 0 else none
  else if b % a = 0 then
    some (b / a)
  else
    none

theorem divideInt_sound {a b q : Int} (h : divideInt a b = some q) : a * q = b := by
  unfold divideInt at h
  by_cases ha : a = 0
  · simp only [ha, ↓reduceIte] at h
    by_cases hb : b = 0
    · simp only [hb, ↓reduceIte, Option.some.injEq] at h
      subst h; simp [ha, hb]
    · simp [hb] at h
  · simp only [ha, ↓reduceIte] at h
    by_cases hr : b % a = 0
    · simp only [hr, ↓reduceIte, Option.some.injEq] at h
      subst h
      have heq := Int.emod_add_mul_ediv b a
      rw [hr, Int.zero_add] at heq
      exact heq
    · simp [hr] at h

theorem divideInt_complete {a b : Int} (h : divideInt a b = none) : ∀ q : Int, a * q ≠ b := by
  intro q hq
  unfold divideInt at h
  by_cases ha : a = 0
  · rw [ha, Int.zero_mul] at hq
    simp [ha, hq.symm] at h
  · have hrem : b % a = 0 := by
      rw [← hq]; exact Int.mul_emod_right a q
    simp [ha, hrem] at h

def divideZNI {n : Nat} (hn : 0 < n) (a b : ZNI n) : Option (ZNI n) :=
  let pa := phi hn a
  let pb := phi hn b
  match divideInt pa.1 pb.1, solveIntLinear (circMat pa.2) pb.2 with
  | some q0, some qv => some (psi hn (q0, qv))
  | _, _ => none

theorem divideZNI_sound {n : Nat} (hn : 0 < n) (a b q : ZNI n)
    (h : divideZNI hn a b = some q) : a * q = b := by
  unfold divideZNI at h
  dsimp only at h
  cases h1 : divideInt (phi hn a).1 (phi hn b).1 with
  | none => simp [h1] at h
  | some q0 =>
    cases h2 : solveIntLinear (circMat (phi hn a).2) (phi hn b).2 with
    | none => simp [h1, h2] at h
    | some qv =>
      simp only [h1, h2, Option.some.injEq] at h
      subst h
      apply phi_inj hn
      rw [phi_mul, phi_psi]
      exact Prod.ext (divideInt_sound h1) (solveIntLinear_sound _ _ h2)

theorem divideZNI_complete {n : Nat} (hn : 0 < n) (a b : ZNI n)
    (h : divideZNI hn a b = none) : ¬ DivZNI a b := by
  rintro ⟨q, hq⟩
  have hphi := congrArg (phi hn) hq
  rw [phi_mul] at hphi
  have h1 : (phi hn a).1 * (phi hn q).1 = (phi hn b).1 := congrArg Prod.fst hphi
  have h2 : matVec (circMat (phi hn a).2) (phi hn q).2 = (phi hn b).2 := congrArg Prod.snd hphi
  unfold divideZNI at h
  dsimp only at h
  cases hd1 : divideInt (phi hn a).1 (phi hn b).1 with
  | none => exact divideInt_complete hd1 (phi hn q).1 h1
  | some q0 =>
    cases hd2 : solveIntLinear (circMat (phi hn a).2) (phi hn b).2 with
    | none => exact solveIntLinear_complete _ _ hd2 (phi hn q).2 h2
    | some qv => simp [hd1, hd2] at h

theorem divideZNI_iff {n : Nat} (hn : 0 < n) (a b : ZNI n) :
    DivZNI a b ↔ (divideZNI hn a b).isSome = true := by
  constructor
  · intro hdiv
    cases h : divideZNI hn a b with
    | none => exact absurd hdiv (divideZNI_complete hn a b h)
    | some _ => rfl
  · intro h
    cases hd : divideZNI hn a b with
    | none => rw [hd] at h; simp at h
    | some q => exact ⟨q, divideZNI_sound hn a b q hd⟩

-- Complete affine parametrization of ALL quotients `q` with `a * q = b`
theorem divideZNI_all_quotients {n : Nat} (hn : 0 < n) (a b q0 : ZNI n) (hq0 : a * q0 = b)
    (q : ZNI n) :
    a * q = b ↔
      ((a.scalar = 0 ∨ q.scalar = q0.scalar) ∧
       ∃ u : Vec n, InDiagKernel (diagDecomp (circMat (phi hn a).2)).st.M u ∧
         (phi hn q).2 = vecAdd (phi hn q0).2
           (matVec (diagDecomp (circMat (phi hn a).2)).st.V u)) := by
  have hphi0 := congrArg (phi hn) hq0
  rw [phi_mul] at hphi0
  have hs0 : a.scalar * q0.scalar = b.scalar := congrArg Prod.fst hphi0
  have hv0 : matVec (circMat (phi hn a).2) (phi hn q0).2 = (phi hn b).2 := congrArg Prod.snd hphi0
  constructor
  · intro hq
    have hphi := congrArg (phi hn) hq
    rw [phi_mul] at hphi
    have hs : a.scalar * q.scalar = b.scalar := congrArg Prod.fst hphi
    have hv : matVec (circMat (phi hn a).2) (phi hn q).2 = (phi hn b).2 := congrArg Prod.snd hphi
    constructor
    · by_cases ha0 : a.scalar = 0
      · exact Or.inl ha0
      · right
        have hdiff : a.scalar * (q.scalar - q0.scalar) = 0 := by
          rw [Int.mul_sub, hs, hs0]; omega
        rcases Int.mul_eq_zero.mp hdiff with h1 | h2
        · exact absurd h1 ha0
        · omega
    · exact (solveIntLinear_all_solutions _ _ _ hv0 (phi hn q).2).mp hv
  · rintro ⟨hs, hv⟩
    apply phi_inj hn
    rw [phi_mul]
    apply Prod.ext
    · rcases hs with ha0 | hqq0
      · show a.scalar * q.scalar = b.scalar
        rw [ha0, Int.zero_mul] at hs0 ⊢; exact hs0
      · show a.scalar * q.scalar = b.scalar
        rw [hqq0]; exact hs0
    · exact (solveIntLinear_all_solutions _ _ _ hv0 (phi hn q).2).mpr hv

-- Non-Zero-Divisor Characterization Theorem in `ZNI n`
def IsNonZeroDivisor {n : Nat} (a : ZNI n) : Prop :=
  ∀ x : ZNI n, a * x = 0 → x = 0

theorem nonZeroDivisor_iff {n : Nat} (hn : 0 < n) (a : ZNI n) :
    IsNonZeroDivisor a ↔
      a.scalar ≠ 0 ∧ ∀ i : Fin n, (diagDecomp (circMat (phi hn a).2)).st.M i i ≠ 0 := by
  let dc := diagDecomp (circMat (phi hn a).2)
  constructor
  · intro hnzd
    constructor
    · intro ha0
      let x := psi hn (1, vecZero n)
      have hax : a * x = 0 := by
        apply phi_inj hn
        rw [phi_mul, phi_psi, phi_zero]
        apply Prod.ext
        · show a.scalar * 1 = 0; rw [ha0, Int.zero_mul]
        · exact conv_zero_right _
      have hx0 := hnzd x hax
      have h1 : (phi hn x).1 = (phi hn (0 : ZNI n)).1 := congrArg (fun z => (phi hn z).1) hx0
      rw [phi_psi, phi_zero] at h1
      omega
    · intro i hd0
      let ei : Vec n := fun j => if j = i then 1 else 0
      let v := matVec dc.st.V ei
      let x := psi hn (0, v)
      have hax : a * x = 0 := by
        apply phi_inj hn
        rw [phi_mul, phi_psi, phi_zero]
        apply Prod.ext
        · show a.scalar * 0 = 0; exact Int.mul_zero _
        · change matVec (circMat (phi hn a).2) (matVec dc.st.V ei) = vecZero n
          have hDe : matVec dc.st.M ei = vecZero n := by
            rw [matVec_diag_zero_iff dc.hDiag]
            intro j _ hdnz
            show (if j = i then (1 : Int) else 0) = 0
            by_cases hji : j = i
            · subst hji; exact absurd hd0 hdnz
            · simp [hji]
          have h1 : matVec dc.st.U (matVec (circMat (phi hn a).2) (matVec dc.st.V ei)) = vecZero n := by
            rw [← matVec_matMul, ← matVec_matMul, dc.st.hEq, hDe]
          have h2 := congrArg (matVec dc.st.Uinv) h1
          rw [← matVec_matMul, dc.st.hUU', matVec_id, matVec_zero] at h2
          exact h2
      have hx0 := hnzd x hax
      have hv0 : v = vecZero n := by
        have h := congrArg (fun z => (phi hn z).2) hx0
        rw [phi_psi, phi_zero] at h
        exact h
      have hei0 : ei = vecZero n := by
        have h := congrArg (matVec dc.st.Vinv) hv0
        rw [← matVec_matMul, dc.st.hVV', matVec_id, matVec_zero] at h
        exact h
      have hcontra := congrFun hei0 i
      simp only [ei, vecZero, ↓reduceIte] at hcontra
      omega
  · rintro ⟨ha0, hdiag⟩ x hax
    have hphi := congrArg (phi hn) hax
    rw [phi_mul, phi_zero] at hphi
    have hs : a.scalar * x.scalar = 0 := congrArg Prod.fst hphi
    have hv : matVec (circMat (phi hn a).2) (phi hn x).2 = vecZero n := congrArg Prod.snd hphi
    have hxs : x.scalar = 0 := by
      rcases Int.mul_eq_zero.mp hs with h1 | h2
      · exact absurd h1 ha0
      · exact h2
    have hxv : (phi hn x).2 = vecZero n := by
      let u := matVec dc.st.Vinv (phi hn x).2
      have hDu : matVec dc.st.M u = vecZero n := by
        rw [← dc.st.hEq, matVec_matMul, matVec_matMul, ← matVec_matMul dc.st.V,
            dc.st.hVV, matVec_id, hv, matVec_zero]
      have hker := (matVec_diag_zero_iff dc.hDiag u).mp hDu
      have hu0 : u = vecZero n := by
        funext j
        exact hker j j.isLt (hdiag j)
      have h := congrArg (matVec dc.st.V) hu0
      rw [← matVec_matMul, dc.st.hVV, matVec_id, matVec_zero] at h
      exact h
    apply phi_inj hn
    rw [phi_zero]
    exact Prod.ext hxs hxv

-- Canonical Division with Remainder for every non-zero-divisor `a ∈ ZNI n`
def IsCanonicalRem {n : Nat} (hn : 0 < n) (a r : ZNI n) : Prop :=
  let dc := diagDecomp (circMat (phi hn a).2)
  (0 ≤ r.scalar ∧ r.scalar < (a.scalar.natAbs : Int)) ∧
  ∀ i : Fin n,
    0 ≤ matVec dc.st.U (phi hn r).2 i ∧
    matVec dc.st.U (phi hn r).2 i < ((dc.st.M i i).natAbs : Int)

def divRemZNI {n : Nat} (hn : 0 < n) (a b : ZNI n) : ZNI n × ZNI n :=
  let dc := diagDecomp (circMat (phi hn a).2)
  let q0 := b.scalar / a.scalar
  let r0 := b.scalar % a.scalar
  let b' := matVec dc.st.U (phi hn b).2
  let w : Vec n := fun i => b' i / dc.st.M i i
  let s : Vec n := fun i => b' i % dc.st.M i i
  (psi hn (q0, matVec dc.st.V w), psi hn (r0, matVec dc.st.Uinv s))

theorem divRemZNI_eq {n : Nat} (hn : 0 < n) (a b : ZNI n) :
    let qr := divRemZNI hn a b
    b = a * qr.1 + qr.2 := by
  dsimp only [divRemZNI]
  let dc := diagDecomp (circMat (phi hn a).2)
  apply phi_inj hn
  rw [phi_add, phi_mul, phi_psi, phi_psi]
  apply Prod.ext
  · show b.scalar = a.scalar * (b.scalar / a.scalar) + b.scalar % a.scalar
    have heq := Int.emod_add_mul_ediv b.scalar a.scalar
    omega
  · let b' := matVec dc.st.U (phi hn b).2
    let w : Vec n := fun i => b' i / dc.st.M i i
    let s : Vec n := fun i => b' i % dc.st.M i i
    change (phi hn b).2 = vecAdd (matVec (circMat (phi hn a).2) (matVec dc.st.V w)) (matVec dc.st.Uinv s)
    have hU : matVec dc.st.U (phi hn b).2 =
        matVec dc.st.U (vecAdd (matVec (circMat (phi hn a).2) (matVec dc.st.V w)) (matVec dc.st.Uinv s)) := by
      rw [matVec_add, ← matVec_matMul, ← matVec_matMul, dc.st.hEq, ← matVec_matMul, dc.st.hUU, matVec_id]
      funext i
      simp only [vecAdd]
      rw [matVec_diag dc.hDiag w i]
      simp only [i.isLt, ↓reduceDIte]
      have heq := Int.emod_add_mul_ediv (b' i) (dc.st.M i i)
      show b' i = dc.st.M i i * (b' i / dc.st.M i i) + b' i % dc.st.M i i
      omega
    have h2 := congrArg (matVec dc.st.Uinv) hU
    rw [← matVec_matMul, ← matVec_matMul, dc.st.hUU', matVec_id, matVec_id] at h2
    exact h2

theorem divRemZNI_bounds {n : Nat} (hn : 0 < n) (a b : ZNI n) (hnzd : IsNonZeroDivisor a) :
    IsCanonicalRem hn a (divRemZNI hn a b).2 := by
  obtain ⟨ha0, hdiag⟩ := (nonZeroDivisor_iff hn a).mp hnzd
  dsimp only [IsCanonicalRem, divRemZNI]
  let dc := diagDecomp (circMat (phi hn a).2)
  constructor
  · exact ⟨Int.emod_nonneg b.scalar ha0, Int.emod_lt b.scalar ha0⟩
  · intro i
    rw [phi_psi, ← matVec_matMul, dc.st.hUU, matVec_id]
    exact ⟨Int.emod_nonneg _ (hdiag i), Int.emod_lt _ (hdiag i)⟩

theorem divRemZNI_rem_zero_iff {n : Nat} (hn : 0 < n) (a b : ZNI n) (hnzd : IsNonZeroDivisor a) :
    (divRemZNI hn a b).2 = 0 ↔ DivZNI a b := by
  obtain ⟨ha0, hdiag⟩ := (nonZeroDivisor_iff hn a).mp hnzd
  let dc := diagDecomp (circMat (phi hn a).2)
  constructor
  · intro hr0
    refine ⟨(divRemZNI hn a b).1, ?_⟩
    have heq := divRemZNI_eq hn a b
    dsimp only at heq
    rw [hr0, ZNI.add_zero hn] at heq
    exact heq.symm
  · rintro ⟨q, hq⟩
    have hphi := congrArg (phi hn) hq
    rw [phi_mul] at hphi
    have hs : a.scalar * q.scalar = b.scalar := congrArg Prod.fst hphi
    have hv : matVec (circMat (phi hn a).2) (phi hn q).2 = (phi hn b).2 := congrArg Prod.snd hphi
    apply phi_inj hn
    dsimp only [divRemZNI]
    rw [phi_psi, phi_zero]
    apply Prod.ext
    · rw [← hs]; exact Int.mul_emod_right _ _
    · have hs0 : (fun i => matVec dc.st.U (phi hn b).2 i % dc.st.M i i) = vecZero n := by
        funext i
        have hDw : matVec dc.st.U (phi hn b).2 = matVec dc.st.M (matVec dc.st.Vinv (phi hn q).2) := by
          rw [← hv, ← dc.st.hEq, matVec_matMul, matVec_matMul, ← matVec_matMul dc.st.V,
              dc.st.hVV, matVec_id, ← matVec_matMul]
        rw [hDw, matVec_diag dc.hDiag _ i]
        simp only [i.isLt, ↓reduceDIte, vecZero]
        exact Int.mul_emod_right _ _
      rw [hs0, matVec_zero]

theorem divRemZNI_unique {n : Nat} (hn : 0 < n) (a b q1 r1 q2 r2 : ZNI n)
    (hnzd : IsNonZeroDivisor a)
    (heq1 : b = a * q1 + r1) (hrem1 : IsCanonicalRem hn a r1)
    (heq2 : b = a * q2 + r2) (hrem2 : IsCanonicalRem hn a r2) :
    q1 = q2 ∧ r1 = r2 := by
  obtain ⟨ha0, hdiag⟩ := (nonZeroDivisor_iff hn a).mp hnzd
  let dc := diagDecomp (circMat (phi hn a).2)
  have hdiff : a * (q1 - q2) = r2 - r1 := by
    apply phi_inj hn
    have h1 := congrArg (phi hn) heq1
    have h2 := congrArg (phi hn) heq2
    rw [phi_add, phi_mul] at h1 h2
    rw [phi_mul, phi_sub, phi_sub]
    apply Prod.ext
    · have hs1 := congrArg Prod.fst h1
      have hs2 := congrArg Prod.fst h2
      dsimp only at hs1 hs2 ⊢
      rw [Int.mul_sub]; omega
    · have hv1 := congrArg Prod.snd h1
      have hv2 := congrArg Prod.snd h2
      dsimp only at hv1 hv2 ⊢
      change matVec (circMat (phi hn a).2) (vecSub (phi hn q1).2 (phi hn q2).2) =
        vecSub (phi hn r2).2 (phi hn r1).2
      rw [matVec_sub]
      funext k
      have hk1 := congrFun hv1 k
      have hk2 := congrFun hv2 k
      simp only [vecAdd, vecSub, matVec_circMat] at hk1 hk2 ⊢
      omega
  have hr_eq : r1 = r2 := by
    apply phi_inj hn
    have hphi := congrArg (phi hn) hdiff
    rw [phi_mul, phi_sub, phi_sub] at hphi
    apply Prod.ext
    · have hs : a.scalar * (q1.scalar - q2.scalar) = r2.scalar - r1.scalar := congrArg Prod.fst hphi
      have hlt1 := hrem1.1
      have hlt2 := hrem2.1
      have hdiv : (r2.scalar - r1.scalar) % a.scalar = 0 := by
        rw [← hs]; exact Int.mul_emod_right _ _
      have hz : r2.scalar - r1.scalar = 0 := by
        have hq := Int.emod_add_mul_ediv (r2.scalar - r1.scalar) a.scalar
        rw [hdiv, Int.zero_add] at hq
        by_cases hqz : (r2.scalar - r1.scalar) / a.scalar = 0
        · rw [hqz, Int.mul_zero] at hq; exact hq.symm
        · have habs : (a.scalar.natAbs : Int) ≤ (a.scalar * ((r2.scalar - r1.scalar) / a.scalar)).natAbs := by
            rw [Int.natAbs_mul]
            have h1 : 1 ≤ ((r2.scalar - r1.scalar) / a.scalar).natAbs := by omega
            have h2 := Nat.mul_le_mul_left a.scalar.natAbs h1
            omega
          rw [hq] at habs
          omega
      show r1.scalar = r2.scalar
      omega
    · have hv := congrArg Prod.snd hphi
      dsimp only at hv
      have hU : matVec dc.st.U (phi hn r1).2 = matVec dc.st.U (phi hn r2).2 := by
        funext i
        have hUi := congrFun (congrArg (matVec dc.st.U) hv) i
        rw [matVec_sub] at hUi
        have hL : matVec dc.st.U (conv (phi hn a).2 (vecSub (phi hn q1).2 (phi hn q2).2)) i =
            dc.st.M i i * matVec dc.st.Vinv (vecSub (phi hn q1).2 (phi hn q2).2) i := by
          have hstep : matVec dc.st.U (matVec (circMat (phi hn a).2) (vecSub (phi hn q1).2 (phi hn q2).2)) =
              matVec dc.st.M (matVec dc.st.Vinv (vecSub (phi hn q1).2 (phi hn q2).2)) := by
            rw [← dc.st.hEq, matVec_matMul, matVec_matMul, ← matVec_matMul dc.st.V,
                dc.st.hVV, matVec_id]
          rw [← matVec_circMat, hstep, matVec_diag dc.hDiag _ i]
          simp only [i.isLt, ↓reduceDIte]
        rw [hL] at hUi
        simp only [vecSub] at hUi
        have hlt1 : 0 ≤ matVec dc.st.U (phi hn r1).2 i ∧
            matVec dc.st.U (phi hn r1).2 i < ((dc.st.M i i).natAbs : Int) := hrem1.2 i
        have hlt2 : 0 ≤ matVec dc.st.U (phi hn r2).2 i ∧
            matVec dc.st.U (phi hn r2).2 i < ((dc.st.M i i).natAbs : Int) := hrem2.2 i
        have hdiv : (matVec dc.st.U (phi hn r2).2 i - matVec dc.st.U (phi hn r1).2 i) % dc.st.M i i = 0 := by
          rw [← hUi]; exact Int.mul_emod_right _ _
        have hz : matVec dc.st.U (phi hn r2).2 i - matVec dc.st.U (phi hn r1).2 i = 0 := by
          have hq := Int.emod_add_mul_ediv (matVec dc.st.U (phi hn r2).2 i - matVec dc.st.U (phi hn r1).2 i) (dc.st.M i i)
          rw [hdiv, Int.zero_add] at hq
          by_cases hqz : (matVec dc.st.U (phi hn r2).2 i - matVec dc.st.U (phi hn r1).2 i) / dc.st.M i i = 0
          · rw [hqz, Int.mul_zero] at hq; exact hq.symm
          · have habs : ((dc.st.M i i).natAbs : Int) ≤
                (dc.st.M i i * ((matVec dc.st.U (phi hn r2).2 i - matVec dc.st.U (phi hn r1).2 i) / dc.st.M i i)).natAbs := by
              rw [Int.natAbs_mul]
              have h1 : 1 ≤ ((matVec dc.st.U (phi hn r2).2 i - matVec dc.st.U (phi hn r1).2 i) / dc.st.M i i).natAbs := by omega
              have h2 := Nat.mul_le_mul_left (dc.st.M i i).natAbs h1
              omega
            rw [hq] at habs
            omega
        omega
      have h2 := congrArg (matVec dc.st.Uinv) hU
      rw [← matVec_matMul, ← matVec_matMul, dc.st.hUU', matVec_id, matVec_id] at h2
      exact h2
  have hq_eq : q1 = q2 := by
    rw [hr_eq] at hdiff
    have hsub0 : r2 - r2 = 0 := by
      rw [ZNI.sub_eq_add_neg hn, ZNI.add_neg_cancel hn]
    rw [hsub0] at hdiff
    have hqd0 := hnzd (q1 - q2) hdiff
    apply phi_inj hn
    have h := congrArg (phi hn) hqd0
    rw [phi_sub, phi_zero] at h
    apply Prod.ext
    · have hs := congrArg Prod.fst h; dsimp only at hs; omega
    · funext k
      have hk := congrFun (congrArg Prod.snd h) k
      simp only [vecSub, vecZero] at hk
      omega
  exact ⟨hq_eq, hr_eq⟩

-- ============================================================================
-- Section 8: Resolution of Open Problem 12 (Linear Congruences in `ZNI n`)
-- ============================================================================

def CongZNI {n : Nat} (m x y : ZNI n) : Prop :=
  DivZNI m (x - y)

theorem congZNI_iff_exists_linear {n : Nat} (hn : 0 < n) (a b m x : ZNI n) :
    CongZNI m (a * x) b ↔ ∃ y : ZNI n, a * x - m * y = b := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    apply phi_inj hn
    have h := congrArg (phi hn) hy
    rw [phi_mul, phi_sub, phi_mul] at h
    rw [phi_sub, phi_mul, phi_mul]
    apply Prod.ext
    · have hs := congrArg Prod.fst h; dsimp only at hs ⊢; omega
    · funext k
      have hk := congrFun (congrArg Prod.snd h) k
      simp only [vecSub] at hk ⊢; omega
  · rintro ⟨y, hy⟩
    refine ⟨y, ?_⟩
    apply phi_inj hn
    have h := congrArg (phi hn) hy
    rw [phi_sub, phi_mul, phi_mul] at h
    rw [phi_mul, phi_sub, phi_mul]
    apply Prod.ext
    · have hs := congrArg Prod.fst h; dsimp only at hs ⊢; omega
    · funext k
      have hk := congrFun (congrArg Prod.snd h) k
      simp only [vecSub] at hk ⊢; omega

-- 1 × 2 scalar linear Diophantine matrix `[a0, -m0]`
def scalarCongMat (a0 m0 : Int) : Mat 1 2 :=
  fun _ j => if j.val = 0 then a0 else -m0

def scalarVec (b0 : Int) : Vec 1 := fun _ => b0

theorem matVec_scalarCongMat (a0 m0 : Int) (z : Vec 2) :
    matVec (scalarCongMat a0 m0) z = scalarVec (a0 * z ⟨0, by omega⟩ - m0 * z ⟨1, by omega⟩) := by
  funext i
  have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst hi
  simp only [matVec, finSum, scalarCongMat, scalarVec]
  have hcast : (⟨0, by omega⟩ : Fin 1).castSucc = (⟨0, by omega⟩ : Fin 2) := Fin.ext rfl
  rw [hcast]
  have h1 : (⟨1, by omega⟩ : Fin 2).val ≠ 0 := by decide
  simp only [h1, ↓reduceIte, Int.neg_mul]
  omega

-- Augmented n × 2n integer circulant matrix `[C(ã) | -C(m̃)]`
def linCongMat {n : Nat} (hn : 0 < n) (a m : ZNI n) : Mat n (n + n) :=
  hconcat (circMat (phi hn a).2) (matNeg (circMat (phi hn m).2))

theorem matVec_linCongMat {n : Nat} (hn : 0 < n) (a m : ZNI n) (x y : Vec n) :
    matVec (linCongMat hn a m) (vconcat x y) =
      vecSub (conv (phi hn a).2 x) (conv (phi hn m).2 y) := by
  unfold linCongMat
  rw [matVec_hconcat, matVec_negMat, matVec_circMat, matVec_circMat]
  funext k
  simp only [vecAdd, vecNeg, vecSub]
  omega

-- Complete decision and solver algorithm for `a * x ≡ b (mod m)` in `ZNI n`
def solveLinCongZNI {n : Nat} (hn : 0 < n) (a b m : ZNI n) : Option (ZNI n × ZNI n) :=
  match solveIntLinear (scalarCongMat a.scalar m.scalar) (scalarVec b.scalar),
        solveIntLinear (linCongMat hn a m) (phi hn b).2 with
  | some s, some z =>
    some (psi hn (s ⟨0, by omega⟩, vleft z), psi hn (s ⟨1, by omega⟩, vright z))
  | _, _ => none

theorem solveLinCongZNI_sound {n : Nat} (hn : 0 < n) (a b m x y : ZNI n)
    (h : solveLinCongZNI hn a b m = some (x, y)) :
    a * x - m * y = b ∧ CongZNI m (a * x) b := by
  unfold solveLinCongZNI at h
  cases h1 : solveIntLinear (scalarCongMat a.scalar m.scalar) (scalarVec b.scalar) with
  | none => simp [h1] at h
  | some s =>
    cases h2 : solveIntLinear (linCongMat hn a m) (phi hn b).2 with
    | none => simp [h1, h2] at h
    | some z =>
      simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hs := solveIntLinear_sound _ _ h1
      rw [matVec_scalarCongMat] at hs
      have hs0 : a.scalar * s ⟨0, by omega⟩ - m.scalar * s ⟨1, by omega⟩ = b.scalar :=
        congrFun hs ⟨0, by omega⟩
      have hv := solveIntLinear_sound _ _ h2
      rw [← vconcat_vleft_vright z, matVec_linCongMat] at hv
      have hlin : a * psi hn (s ⟨0, by omega⟩, vleft z) -
          m * psi hn (s ⟨1, by omega⟩, vright z) = b := by
        apply phi_inj hn
        rw [phi_sub, phi_mul, phi_mul, phi_psi, phi_psi]
        exact Prod.ext hs0 hv
      exact ⟨hlin, (congZNI_iff_exists_linear hn a b m _).mpr ⟨_, hlin⟩⟩

theorem solveLinCongZNI_complete {n : Nat} (hn : 0 < n) (a b m : ZNI n)
    (h : solveLinCongZNI hn a b m = none) : ∀ x : ZNI n, ¬ CongZNI m (a * x) b := by
  intro x hcong
  obtain ⟨y, hy⟩ := (congZNI_iff_exists_linear hn a b m x).mp hcong
  have hphi := congrArg (phi hn) hy
  rw [phi_sub, phi_mul, phi_mul] at hphi
  have hs0 : a.scalar * x.scalar - m.scalar * y.scalar = b.scalar := congrArg Prod.fst hphi
  have hv0 : vecSub (conv (phi hn a).2 (phi hn x).2) (conv (phi hn m).2 (phi hn y).2) =
      (phi hn b).2 := congrArg Prod.snd hphi
  let s : Vec 2 := fun j => if j.val = 0 then x.scalar else y.scalar
  have hsm : matVec (scalarCongMat a.scalar m.scalar) s = scalarVec b.scalar := by
    rw [matVec_scalarCongMat]
    funext i
    simp only [scalarVec, s]
    exact hs0
  have hvm : matVec (linCongMat hn a m) (vconcat (phi hn x).2 (phi hn y).2) = (phi hn b).2 := by
    rw [matVec_linCongMat]
    exact hv0
  unfold solveLinCongZNI at h
  cases h1 : solveIntLinear (scalarCongMat a.scalar m.scalar) (scalarVec b.scalar) with
  | none => exact solveIntLinear_complete _ _ h1 s hsm
  | some _ =>
    cases h2 : solveIntLinear (linCongMat hn a m) (phi hn b).2 with
    | none => exact solveIntLinear_complete _ _ h2 (vconcat (phi hn x).2 (phi hn y).2) hvm
    | some _ => simp [h1, h2] at h

theorem solveLinCongZNI_iff {n : Nat} (hn : 0 < n) (a b m : ZNI n) :
    (∃ x : ZNI n, CongZNI m (a * x) b) ↔ (solveLinCongZNI hn a b m).isSome = true := by
  constructor
  · rintro ⟨x, hx⟩
    cases hs : solveLinCongZNI hn a b m with
    | none => exact absurd hx (solveLinCongZNI_complete hn a b m hs x)
    | some _ => rfl
  · intro h
    cases hs : solveLinCongZNI hn a b m with
    | none => rw [hs] at h; simp at h
    | some xy => exact ⟨xy.1, (solveLinCongZNI_sound hn a b m xy.1 xy.2 hs).2⟩

-- Complete affine lattice parametrization of ALL solutions `(x, y)` to `a * x - m * y = b`
theorem solveLinCongZNI_all_solutions {n : Nat} (hn : 0 < n) (a b m x0 y0 : ZNI n)
    (h0 : a * x0 - m * y0 = b) (x : ZNI n) :
    CongZNI m (a * x) b ↔
      (∃ u0 : Vec 2,
        InDiagKernel (diagDecomp (scalarCongMat a.scalar m.scalar)).st.M u0 ∧
        x.scalar = x0.scalar + matVec (diagDecomp (scalarCongMat a.scalar m.scalar)).st.V u0 ⟨0, by omega⟩) ∧
      (∃ u : Vec (n + n),
        InDiagKernel (diagDecomp (linCongMat hn a m)).st.M u ∧
        (phi hn x).2 = vecAdd (phi hn x0).2
          (vleft (matVec (diagDecomp (linCongMat hn a m)).st.V u))) := by
  have hphi0 := congrArg (phi hn) h0
  rw [phi_sub, phi_mul, phi_mul] at hphi0
  let s0 : Vec 2 := fun j => if j.val = 0 then x0.scalar else y0.scalar
  have hs0 : matVec (scalarCongMat a.scalar m.scalar) s0 = scalarVec b.scalar := by
    rw [matVec_scalarCongMat]
    funext i
    simp only [scalarVec, s0]
    exact congrArg Prod.fst hphi0
  let z0 : Vec (n + n) := vconcat (phi hn x0).2 (phi hn y0).2
  have hz0 : matVec (linCongMat hn a m) z0 = (phi hn b).2 := by
    rw [matVec_linCongMat]
    exact congrArg Prod.snd hphi0
  constructor
  · intro hcong
    obtain ⟨y, hy⟩ := (congZNI_iff_exists_linear hn a b m x).mp hcong
    have hphi := congrArg (phi hn) hy
    rw [phi_sub, phi_mul, phi_mul] at hphi
    let s : Vec 2 := fun j => if j.val = 0 then x.scalar else y.scalar
    have hs : matVec (scalarCongMat a.scalar m.scalar) s = scalarVec b.scalar := by
      rw [matVec_scalarCongMat]
      funext i
      simp only [scalarVec, s]
      exact congrArg Prod.fst hphi
    let z : Vec (n + n) := vconcat (phi hn x).2 (phi hn y).2
    have hz : matVec (linCongMat hn a m) z = (phi hn b).2 := by
      rw [matVec_linCongMat]
      exact congrArg Prod.snd hphi
    obtain ⟨u0, hker0, hseq⟩ := (solveIntLinear_all_solutions _ _ s0 hs0 s).mp hs
    obtain ⟨u, hker, hzeq⟩ := (solveIntLinear_all_solutions _ _ z0 hz0 z).mp hz
    constructor
    · refine ⟨u0, hker0, ?_⟩
      have h0' := congrFun hseq ⟨0, by omega⟩
      simp only [s, s0, vecAdd] at h0'
      exact h0'
    · refine ⟨u, hker, ?_⟩
      have hv' := congrArg vleft hzeq
      rw [vleft_vconcat] at hv'
      rw [hv']
      funext k
      simp only [vleft, vecAdd, z0, vconcat, k.isLt, ↓reduceDIte]
  · rintro ⟨⟨u0, hker0, hxs⟩, ⟨u, hker, hxv⟩⟩
    let s := vecAdd s0 (matVec (diagDecomp (scalarCongMat a.scalar m.scalar)).st.V u0)
    have hs : matVec (scalarCongMat a.scalar m.scalar) s = scalarVec b.scalar :=
      (solveIntLinear_all_solutions _ _ s0 hs0 s).mpr ⟨u0, hker0, rfl⟩
    let z := vecAdd z0 (matVec (diagDecomp (linCongMat hn a m)).st.V u)
    have hz : matVec (linCongMat hn a m) z = (phi hn b).2 :=
      (solveIntLinear_all_solutions _ _ z0 hz0 z).mpr ⟨u, hker, rfl⟩
    let y : ZNI n := psi hn (s ⟨1, by omega⟩, vright z)
    rw [congZNI_iff_exists_linear hn a b m x]
    refine ⟨y, ?_⟩
    apply phi_inj hn
    rw [phi_sub, phi_mul, phi_mul, phi_psi]
    apply Prod.ext
    · rw [matVec_scalarCongMat] at hs
      have hs' := congrFun hs ⟨0, by omega⟩
      have hx0' : s ⟨0, by omega⟩ = x.scalar := by
        rw [hxs]; rfl
      rw [hx0'] at hs'
      exact hs'
    · rw [← vconcat_vleft_vright z, matVec_linCongMat] at hz
      have hvl : vleft z = (phi hn x).2 := by
        rw [hxv]
        funext k
        simp only [z, z0, vleft, vecAdd, vconcat, k.isLt, ↓reduceDIte]
      rw [hvl] at hz
      exact hz

-- ============================================================================
-- Bonus Generalization of Open Problem 12:
-- Simultaneous Systems of Linear Congruences in `ZNI n`
-- `a_r * x ≡ b_r (mod m_r)` for `r ∈ Fin k`
-- ============================================================================

-- Scalar block system: `k` rows, `1 + k` columns (col 0 is `x₀`, col `1 + r` is `y_r₀`)
def sysScalarMat {n k : Nat} (a m : Fin k → ZNI n) : Mat k (1 + k) :=
  fun r j =>
    if j.val = 0 then (a r).scalar
    else if j.val = 1 + r.val then -(m r).scalar
    else 0

def sysScalarRhs {n k : Nat} (b : Fin k → ZNI n) : Vec k :=
  fun r => (b r).scalar

theorem matVec_sysScalarMat {n k : Nat} (a m : Fin k → ZNI n) (s : Vec (1 + k)) (r : Fin k) :
    matVec (sysScalarMat a m) s r =
      (a r).scalar * s ⟨0, by omega⟩ - (m r).scalar * s ⟨1 + r.val, by omega⟩ := by
  simp only [matVec, sysScalarMat]
  let idx0 : Fin (1 + k) := ⟨0, by omega⟩
  let idxr : Fin (1 + k) := ⟨1 + r.val, by omega⟩
  have hne : idx0 ≠ idxr := fun heq => by have : 0 = 1 + r.val := congrArg Fin.val heq; omega
  have hsplit : ∀ j : Fin (1 + k),
      (if j.val = 0 then (a r).scalar else if j.val = 1 + r.val then -(m r).scalar else 0) * s j =
      (if j = idx0 then (a r).scalar * s idx0 else 0) +
      (if j = idxr then -(m r).scalar * s idxr else 0) := by
    intro j
    by_cases h0 : j = idx0
    · subst h0
      have hv0 : idx0.val = 0 := rfl
      simp only [hv0, hne, ↓reduceIte, Int.add_zero]
    · by_cases hr : j = idxr
      · subst hr
        have hne' : idxr ≠ idx0 := fun h => hne h.symm
        have hv0 : 1 + r.val ≠ 0 := by omega
        have hvr : idxr.val = 1 + r.val := rfl
        simp only [hne', hvr, hv0, ↓reduceIte, Int.zero_add]
      · have hv0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hvr : j.val ≠ 1 + r.val := fun h => hr (Fin.ext h)
        simp only [h0, hr, hv0, hvr, ↓reduceIte, Int.zero_mul, Int.add_zero]
  rw [finSum_congr hsplit, finSum_add, finSum_ite_eq, finSum_ite_eq, Int.neg_mul]
  show (a r).scalar * s ⟨0, by omega⟩ + -((m r).scalar * s ⟨1 + r.val, by omega⟩) =
    (a r).scalar * s ⟨0, by omega⟩ - (m r).scalar * s ⟨1 + r.val, by omega⟩
  omega

theorem div_lt_of_fin_mul {k n : Nat} (row : Fin (k * n)) : row.val / n < k :=
  Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq row.isLt (Nat.mul_comm k n))

-- `Z[C_n]` block system: `k * n` rows, `(1 + k) * n` columns
-- Row `(r, i)` corresponds to `r * n + i`; col `(0, j)` is `x̃_j`; col `(1 + r, j)` is `ỹ_{r, j}`
def sysCircMat {n k : Nat} (hn : 0 < n) (a m : Fin k → ZNI n) : Mat (k * n) ((1 + k) * n) :=
  fun row col =>
    let r : Fin k := ⟨row.val / n, div_lt_of_fin_mul row⟩
    let i : Fin n := ⟨row.val % n, Nat.mod_lt row.val hn⟩
    let blk := col.val / n
    let j : Fin n := ⟨col.val % n, Nat.mod_lt col.val hn⟩
    if blk = 0 then circMat (phi hn (a r)).2 i j
    else if blk = 1 + r.val then -(circMat (phi hn (m r)).2 i j)
    else 0

def sysCircRhs {n k : Nat} (hn : 0 < n) (b : Fin k → ZNI n) : Vec (k * n) :=
  fun row =>
    let r : Fin k := ⟨row.val / n, div_lt_of_fin_mul row⟩
    let i : Fin n := ⟨row.val % n, Nat.mod_lt row.val hn⟩
    (phi hn (b r)).2 i

def packSysVec {n k : Nat} (hn : 0 < n) (x : Vec n) (y : Fin k → Vec n) : Vec ((1 + k) * n) :=
  fun col =>
    let blk := col.val / n
    let j : Fin n := ⟨col.val % n, Nat.mod_lt col.val hn⟩
    if h : blk = 0 then x j
    else y ⟨blk - 1, by
      exact Nat.sub_lt_left_of_lt_add (Nat.pos_of_ne_zero h) (div_lt_of_fin_mul col)⟩ j

def unpackSysX {n k : Nat} (z : Vec ((1 + k) * n)) : Vec n :=
  fun j => z ⟨j.val, by
    have : 1 * n ≤ (1 + k) * n := Nat.mul_le_mul_right n (by omega)
    omega⟩

def unpackSysY {n k : Nat} (z : Vec ((1 + k) * n)) : Fin k → Vec n :=
  fun r j => z ⟨(1 + r.val) * n + j.val, by
    have hr := r.isLt
    have hj := j.isLt
    have h1 : (1 + r.val) * n + n ≤ (1 + k) * n := by
      have : (1 + r.val) + 1 ≤ 1 + k := by omega
      have hmul := Nat.mul_le_mul_right n this
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact hmul
    omega⟩

theorem finSum_cast {a b : Nat} (h : a = b) (f : Fin b → Int) :
    finSum f = finSum (fun i : Fin a => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem finSum_mul_blocks {m n : Nat} (f : Fin (m * n) → Int) :
    finSum f = finSum (fun b : Fin m => finSum (fun j : Fin n =>
      f ⟨b.val * n + j.val, by
        have hb := b.isLt; have hj := j.isLt
        have h1 : b.val * n + n ≤ m * n := by
          have : b.val + 1 ≤ m := by omega
          have hmul := Nat.mul_le_mul_right n this
          rw [Nat.add_mul, Nat.one_mul] at hmul
          exact hmul
        omega⟩)) := by
  induction m with
  | zero =>
    rw [finSum_cast (Nat.zero_mul n).symm f]
    rfl
  | succ m ih =>
    have heq : m * n + n = (m + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
    rw [finSum_cast heq f, finSum_split]
    simp only [finSum]
    rw [ih (fun idx => f ⟨idx.val, heq ▸ Nat.lt_of_lt_of_le idx.isLt (Nat.le_add_right _ _)⟩)]
    rfl

theorem matVec_sysCircMat {n k : Nat} (hn : 0 < n) (a m : Fin k → ZNI n)
    (z : Vec ((1 + k) * n)) (r : Fin k) (i : Fin n) :
    let row : Fin (k * n) := ⟨r.val * n + i.val, by
      have hr := r.isLt; have hi := i.isLt
      have h1 : r.val * n + n ≤ k * n := by
        have : r.val + 1 ≤ k := by omega
        have hmul := Nat.mul_le_mul_right n this
        rw [Nat.add_mul, Nat.one_mul] at hmul
        exact hmul
      omega⟩
    matVec (sysCircMat hn a m) z row =
      conv (phi hn (a r)).2 (unpackSysX z) i - conv (phi hn (m r)).2 (unpackSysY z r) i := by
  intro row
  simp only [matVec]
  rw [finSum_mul_blocks]
  have hrow_div : row.val / n = r.val := by
    show (r.val * n + i.val) / n = r.val
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  have hrow_mod : row.val % n = i.val := by
    show (r.val * n + i.val) % n = i.val
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
  let b0 : Fin (1 + k) := ⟨0, by omega⟩
  let br : Fin (1 + k) := ⟨1 + r.val, by omega⟩
  have hne : b0 ≠ br := fun heq => by have : 0 = 1 + r.val := congrArg Fin.val heq; omega
  have hblk : ∀ b : Fin (1 + k),
      finSum (fun j : Fin n =>
        sysCircMat hn a m row ⟨b.val * n + j.val, by
          have hb := b.isLt; have hj := j.isLt
          have h1 : b.val * n + n ≤ (1 + k) * n := by
            have : b.val + 1 ≤ 1 + k := by omega
            have hmul := Nat.mul_le_mul_right n this
            rw [Nat.add_mul, Nat.one_mul] at hmul
            exact hmul
          omega⟩ * z ⟨b.val * n + j.val, by
          have hb := b.isLt; have hj := j.isLt
          have h1 : b.val * n + n ≤ (1 + k) * n := by
            have : b.val + 1 ≤ 1 + k := by omega
            have hmul := Nat.mul_le_mul_right n this
            rw [Nat.add_mul, Nat.one_mul] at hmul
            exact hmul
          omega⟩) =
      (if b = b0 then conv (phi hn (a r)).2 (unpackSysX z) i else 0) +
      (if b = br then -(conv (phi hn (m r)).2 (unpackSysY z r) i) else 0) := by
    intro b
    have hdiv_b : ∀ j : Fin n, (b.val * n + j.val) / n = b.val := by
      intro j
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod_b : ∀ j : Fin n, (b.val * n + j.val) % n = j.val := by
      intro j
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    by_cases hb0 : b = b0
    · subst hb0
      simp only [↓reduceIte, hne, Int.add_zero]
      simp only [conv, unpackSysX]
      apply finSum_congr
      intro j
      simp only [sysCircMat, hrow_div, hrow_mod, hdiv_b j, hmod_b j, b0, ↓reduceIte]
      have hj_eq : (⟨0 * n + j.val, by
          have := j.isLt
          have h1 : 1 * n ≤ (1 + k) * n := Nat.mul_le_mul_right n (by omega)
          omega⟩ : Fin ((1 + k) * n)) =
          ⟨j.val, by
            have := j.isLt
            have h1 : 1 * n ≤ (1 + k) * n := Nat.mul_le_mul_right n (by omega)
            omega⟩ := Fin.ext (by simp)
      exact congrArg (fun t => (phi hn (a r)).2 (finSub i j) * z t) hj_eq
    · by_cases hbr : b = br
      · subst hbr
        have hne' : br ≠ b0 := fun h => hne h.symm
        simp only [hne', ↓reduceIte, Int.zero_add]
        simp only [conv, unpackSysY, ← finSum_neg]
        apply finSum_congr
        intro j
        have hbnz : br.val ≠ 0 := by show 1 + r.val ≠ 0; omega
        have hbr_eq : br.val = 1 + r.val := rfl
        simp only [sysCircMat, hrow_div, hrow_mod, hdiv_b j, hmod_b j, hbnz, ↓reduceIte]
        simp only [hbr_eq, ↓reduceIte, Int.neg_mul]
        rfl
      · simp only [hb0, hbr, ↓reduceIte, Int.add_zero]
        have hbnz : b.val ≠ 0 := fun h => hb0 (Fin.ext h)
        have hbnr : b.val ≠ 1 + r.val := fun h => hbr (Fin.ext h)
        rw [finSum_congr (g := fun _ => (0 : Int))]
        · exact finSum_zero n
        · intro j
          simp only [sysCircMat, hrow_div, hdiv_b j, hbnz, hbnr, ↓reduceIte, Int.zero_mul]
  rw [finSum_congr hblk, finSum_add, finSum_ite_eq, finSum_ite_eq]
  omega

def solveSystemLinCongZNI {n k : Nat} (hn : 0 < n) (a b m : Fin k → ZNI n) :
    Option (ZNI n × (Fin k → ZNI n)) :=
  match solveIntLinear (sysScalarMat a m) (sysScalarRhs b),
        solveIntLinear (sysCircMat hn a m) (sysCircRhs hn b) with
  | some s, some z =>
    some (psi hn (s ⟨0, by omega⟩, unpackSysX z),
          fun r => psi hn (s ⟨1 + r.val, by omega⟩, unpackSysY z r))
  | _, _ => none

theorem solveSystemLinCongZNI_sound {n k : Nat} (hn : 0 < n) (a b m : Fin k → ZNI n)
    (x : ZNI n) (y : Fin k → ZNI n)
    (h : solveSystemLinCongZNI hn a b m = some (x, y)) :
    ∀ r : Fin k, a r * x - m r * y r = b r ∧ CongZNI (m r) (a r * x) (b r) := by
  unfold solveSystemLinCongZNI at h
  cases h1 : solveIntLinear (sysScalarMat a m) (sysScalarRhs b) with
  | none => simp [h1] at h
  | some s =>
    cases h2 : solveIntLinear (sysCircMat hn a m) (sysCircRhs hn b) with
    | none => simp [h1, h2] at h
    | some z =>
      simp only [h1, h2, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hs := solveIntLinear_sound _ _ h1
      have hz := solveIntLinear_sound _ _ h2
      intro r
      have hsr := congrFun hs r
      rw [matVec_sysScalarMat] at hsr
      have hvr : vecSub (conv (phi hn (a r)).2 (unpackSysX z))
          (conv (phi hn (m r)).2 (unpackSysY z r)) = (phi hn (b r)).2 := by
        funext i
        let row : Fin (k * n) := ⟨r.val * n + i.val, by
          have hr := r.isLt; have hi := i.isLt
          have h1' : r.val * n + n ≤ k * n := by
            have : r.val + 1 ≤ k := by omega
            have hmul := Nat.mul_le_mul_right n this
            rw [Nat.add_mul, Nat.one_mul] at hmul
            exact hmul
          omega⟩
        have hzi := congrFun hz row
        rw [matVec_sysCircMat hn a m z r i] at hzi
        have hrow_div : row.val / n = r.val := by
          show (r.val * n + i.val) / n = r.val
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
        have hrow_mod : row.val % n = i.val := by
          show (r.val * n + i.val) % n = i.val
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        simp only [sysCircRhs, hrow_div, hrow_mod] at hzi
        exact hzi
      have hlin : a r * psi hn (s ⟨0, by omega⟩, unpackSysX z) -
          m r * psi hn (s ⟨1 + r.val, by omega⟩, unpackSysY z r) = b r := by
        apply phi_inj hn
        rw [phi_sub, phi_mul, phi_mul, phi_psi, phi_psi]
        exact Prod.ext hsr hvr
      exact ⟨hlin, (congZNI_iff_exists_linear hn (a r) (b r) (m r) _).mpr ⟨_, hlin⟩⟩

theorem solveSystemLinCongZNI_complete {n k : Nat} (hn : 0 < n) (a b m : Fin k → ZNI n)
    (h : solveSystemLinCongZNI hn a b m = none) :
    ∀ x : ZNI n, ¬ (∀ r : Fin k, CongZNI (m r) (a r * x) (b r)) := by
  intro x hall
  have hy_exists : ∀ r : Fin k, ∃ y : ZNI n, a r * x - m r * y = b r :=
    fun r => (congZNI_iff_exists_linear hn (a r) (b r) (m r) x).mp (hall r)
  let y : Fin k → ZNI n := fun r => Classical.choose (hy_exists r)
  have hy_spec : ∀ r : Fin k, a r * x - m r * y r = b r :=
    fun r => Classical.choose_spec (hy_exists r)
  let s : Vec (1 + k) := fun j =>
    if h0 : j.val = 0 then x.scalar else (y ⟨j.val - 1, by omega⟩).scalar
  have hsm : matVec (sysScalarMat a m) s = sysScalarRhs b := by
    funext r
    rw [matVec_sysScalarMat]
    have hphi := congrArg (phi hn) (hy_spec r)
    rw [phi_sub, phi_mul, phi_mul] at hphi
    have hs := congrArg Prod.fst hphi
    dsimp only [s, sysScalarRhs]
    have h1 : ¬ (1 + r.val = 0) := by omega
    simp only [↓reduceDIte, h1]
    have hr_eq : (⟨1 + r.val - 1, by omega⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
    rw [hr_eq]
    exact hs
  let z : Vec ((1 + k) * n) := packSysVec hn (phi hn x).2 (fun r => (phi hn (y r)).2)
  have hux : unpackSysX z = (phi hn x).2 := by
    funext j
    simp only [unpackSysX, z, packSysVec, Nat.div_eq_of_lt j.isLt, Nat.mod_eq_of_lt j.isLt, ↓reduceDIte]
  have huy : unpackSysY z = fun r => (phi hn (y r)).2 := by
    funext r j
    simp only [unpackSysY, z, packSysVec]
    have hdiv : ((1 + r.val) * n + j.val) / n = 1 + r.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
    have hmod : ((1 + r.val) * n + j.val) % n = j.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
    have hnz : ¬ (1 + r.val = 0) := by omega
    simp only [hdiv, hmod, hnz, ↓reduceDIte]
    have hr_eq : (⟨1 + r.val - 1, by omega⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
    rw [hr_eq]
  have hzm : matVec (sysCircMat hn a m) z = sysCircRhs hn b := by
    funext row
    let r : Fin k := ⟨row.val / n, div_lt_of_fin_mul row⟩
    let i : Fin n := ⟨row.val % n, Nat.mod_lt row.val hn⟩
    have hrow_eq : row = ⟨r.val * n + i.val, by
        have hr := r.isLt; have hi := i.isLt
        have h1' : r.val * n + n ≤ k * n := by
          have : r.val + 1 ≤ k := by omega
          have hmul := Nat.mul_le_mul_right n this
          rw [Nat.add_mul, Nat.one_mul] at hmul
          exact hmul
        omega⟩ := by
      apply Fin.ext
      show row.val = (row.val / n) * n + row.val % n
      have hdm := Nat.div_add_mod row.val n
      rw [Nat.mul_comm] at hdm
      exact hdm.symm
    rw [hrow_eq, matVec_sysCircMat hn a m z r i, hux, huy]
    have hphi := congrArg (phi hn) (hy_spec r)
    rw [phi_sub, phi_mul, phi_mul] at hphi
    have hv := congrFun (congrArg Prod.snd hphi) i
    simp only [sysCircRhs]
    have hrow_div : (r.val * n + i.val) / n = r.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
    have hrow_mod : (r.val * n + i.val) % n = i.val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
    simp only [hrow_div, hrow_mod]
    exact hv
  unfold solveSystemLinCongZNI at h
  cases h1 : solveIntLinear (sysScalarMat a m) (sysScalarRhs b) with
  | none => exact solveIntLinear_complete _ _ h1 s hsm
  | some _ =>
    cases h2 : solveIntLinear (sysCircMat hn a m) (sysCircRhs hn b) with
    | none => exact solveIntLinear_complete _ _ h2 z hzm
    | some _ => simp [h1, h2] at h

theorem solveSystemLinCongZNI_iff {n k : Nat} (hn : 0 < n) (a b m : Fin k → ZNI n) :
    (∃ x : ZNI n, ∀ r : Fin k, CongZNI (m r) (a r * x) (b r)) ↔
      (solveSystemLinCongZNI hn a b m).isSome = true := by
  constructor
  · rintro ⟨x, hx⟩
    cases hs : solveSystemLinCongZNI hn a b m with
    | none => exact absurd hx (solveSystemLinCongZNI_complete hn a b m hs x)
    | some _ => rfl
  · intro h
    cases hs : solveSystemLinCongZNI hn a b m with
    | none => rw [hs] at h; simp at h
    | some xy =>
      exact ⟨xy.1, fun r => (solveSystemLinCongZNI_sound hn a b m xy.1 xy.2 hs r).2⟩

-- ============================================================================
-- Section 9: Axiom Audit of All Main Theorems
-- ============================================================================

#print axioms divideZNI_sound
#print axioms divideZNI_complete
#print axioms divideZNI_iff
#print axioms divideZNI_all_quotients
#print axioms nonZeroDivisor_iff
#print axioms divRemZNI_eq
#print axioms divRemZNI_bounds
#print axioms divRemZNI_rem_zero_iff
#print axioms divRemZNI_unique
#print axioms solveLinCongZNI_sound
#print axioms solveLinCongZNI_complete
#print axioms solveLinCongZNI_iff
#print axioms solveLinCongZNI_all_solutions
#print axioms solveSystemLinCongZNI_sound
#print axioms solveSystemLinCongZNI_complete
#print axioms solveSystemLinCongZNI_iff

end Form20223
