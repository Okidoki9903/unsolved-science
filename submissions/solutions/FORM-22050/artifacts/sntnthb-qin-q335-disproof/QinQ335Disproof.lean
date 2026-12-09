/-
  Complete Negative Resolution of Question 3.3.5 in Fan Qin's
  "Triangular bases in quantum cluster algebras and monoidal categorification conjectures"
  (arXiv:1501.04085, Duke Mathematical Journal 166(12), 2017, pp. 2337-2442).

  Pure standalone Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace QinQ335

/-! ## Section 1: Core Linear Algebra, Quantum Seeds, Mutation, and Dominance Order -/

abbrev Mat (r c : Nat) := Fin r → Fin c → Int
abbrev Vec (m : Nat) := Fin m → Int
abbrev NatVec (n : Nat) := Fin n → Nat

def posPart (x : Int) : Int :=
  if x ≥ 0 then x else 0

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def matVecMul {m n : Nat} (B : Mat m n) (v : Vec n) : Vec m :=
  fun i => sumFin n (fun j => B i j * v j)

def dotProd {m : Nat} (w u : Vec m) : Int :=
  sumFin m (fun i => w i * u i)

def stdBasis {m : Nat} (i : Fin m) : Vec m :=
  fun j => if j = i then 1 else 0

def vecZero {m : Nat} : Vec m := fun _ => 0

def vecAdd {m : Nat} (u v : Vec m) : Vec m := fun i => u i + v i

def vecScale {m : Nat} (c : Int) (u : Vec m) : Vec m := fun i => c * u i

/-! ### Basic summation lemmas -/

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [sumFin, ih]

theorem sumFin_add (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih]
    omega

theorem sumFin_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih, Int.mul_add]

theorem sumFin_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i => h i.castSucc), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFin_single (n : Nat) (k : Fin n) (val : Int) :
    sumFin n (fun i => if i = k then val else 0) = val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [sumFin]
    by_cases hk : k.val = m
    · have hkeq : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hk
      subst hkeq
      have h0 : sumFin m (fun i : Fin m => if i.castSucc = ⟨m, Nat.lt_succ_self m⟩ then val else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero m
        · intro i
          have hne : i.castSucc ≠ ⟨m, Nat.lt_succ_self m⟩ := by
            intro heq
            have : i.val = m := congrArg Fin.val heq
            omega
          simp [hne]
      rw [h0]
      simp
    · have hlt : k.val < m := by omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have hkeq : k = k'.castSucc := Fin.ext rfl
      have hne_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ k := by
        intro heq
        have : m = k.val := congrArg Fin.val heq
        omega
      simp only [hne_last, ↓reduceIte, Int.add_zero]
      have hcast : ∀ i : Fin m, (if i.castSucc = k then val else 0) = (if i = k' then val else 0) := by
        intro i
        by_cases hi : i = k'
        · subst hi; simp [hkeq]
        · have : i.castSucc ≠ k := by
            intro heq
            apply hi
            exact Fin.ext (by have := congrArg Fin.val heq; exact this)
          simp [hi, this]
      rw [sumFin_congr hcast]
      exact ih k'

theorem sumFin_swap (m n : Nat) (f : Fin m → Fin n → Int) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    rw [sumFin_congr (g := fun _ => 0) (fun _ => rfl), sumFin_zero]
  | succ k ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

theorem sumFin_le_sumFin {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h ⟨k, Nat.lt_succ_self k⟩
    omega

theorem sumFin_natCast (n : Nat) (f : Fin n → Nat) :
    sumFin n (fun i => (f i : Int)) = (sumFinNat n f : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, sumFinNat, ih]
    omega

theorem sumFin_neg (n : Nat) (f : Fin n → Int) :
    sumFin n (fun i => - f i) = - sumFin n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, ih]
    omega

/-! ### Quantum Seed Definitions (Qin arXiv:1501.04085, Section 2.1) -/

def IsSkewSymm {m : Nat} (Λ : Mat m m) : Prop :=
  ∀ i j : Fin m, Λ i j = - Λ j i

def IsFullRank {m n : Nat} (B : Mat m n) : Prop :=
  ∀ v : Vec n, (∀ i : Fin m, matVecMul B v i = 0) → ∀ j : Fin n, v j = 0

def IsSkewSymmetrizable {m n : Nat} (B : Mat m n) (h : n ≤ m) : Prop :=
  ∃ d : Fin n → Int, (∀ j, d j > 0) ∧
    ∀ i j : Fin n, d i * B ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩ j =
                 - (d j * B ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩ i)

/-- Compatible pair (Λ, B̃) as in Qin Definition 2.1.1: Λ · (-B̃) = (D ; 0). -/
def IsCompatiblePair {m n : Nat} (Λ : Mat m m) (B : Mat m n) (_h : n ≤ m) : Prop :=
  IsSkewSymm Λ ∧
  ∃ d : Fin n → Int, (∀ j, d j > 0) ∧
    ∀ i : Fin m, ∀ j : Fin n,
      sumFin m (fun r => Λ i r * (- B r j)) =
        if i.val = j.val then d j else 0

/-- Matrix mutation μ_k(B̃) (Fomin-Zelevinsky / Qin Definition 2.1.4). -/
def mutateB {m n : Nat} (B : Mat m n) (h : n ≤ m) (k : Fin n) : Mat m n :=
  let km : Fin m := ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩
  fun i j =>
    if i = km ∨ j = k then
      - B i j
    else
      let bik := B i k
      let bkj := B km j
      B i j + (if bik > 0 ∧ bkj > 0 then bik * bkj
               else if bik < 0 ∧ bkj < 0 then -(bik * bkj)
               else 0)

/-- Tropical transformation φ_{μ_k t, t} (Qin Eq. (3.8), Definition 3.2.1). -/
def phiStep {m n : Nat} (B : Mat m n) (h : n ≤ m) (k : Fin n) (g : Vec m) : Vec m :=
  let km : Fin m := ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩
  let gk := g km
  fun i =>
    if i = km then
      - gk
    else
      let bik := B i k
      if bik ≥ 0 then
        g i + bik * posPart gk
      else
        g i + bik * posPart (-gk)

/-- Finite mutation sequences of arbitrary length. -/
abbrev MutSeq (n : Nat) := List (Fin n)

/-- Apply a mutation sequence (left to right) to an exchange matrix B0. -/
def applyMutB {m n : Nat} (B0 : Mat m n) (h : n ≤ m) : MutSeq n → Mat m n
  | [] => B0
  | k :: ks => applyMutB (mutateB B0 h k) h ks

/-- Apply the tropical transformation φ_{t, t0} forward along a mutation sequence. -/
def applyPhiForward {m n : Nat} (B0 : Mat m n) (h : n ≤ m) : MutSeq n → Vec m → Vec m
  | [], g => g
  | k :: ks, g => applyPhiForward (mutateB B0 h k) h ks (phiStep B0 h k g)

/-- Apply the tropical transformation φ_{t0, t} backward along a mutation sequence. -/
def applyPhiBackward {m n : Nat} (B0 : Mat m n) (h : n ≤ m) : MutSeq n → Vec m → Vec m
  | [], g => g
  | k :: ks, g =>
    let B1 := mutateB B0 h k
    let g1 := applyPhiBackward B1 h ks g
    phiStep B1 h k g1

/-- Dominance order g' ≺_t g (Qin Definition 3.1.1): g' = g + B(t) v for 0 ≠ v ∈ N^n. -/
def dominates {m n : Nat} (B : Mat m n) (g' g : Vec m) : Prop :=
  ∃ v : NatVec n, (∃ j : Fin n, v j > 0) ∧
    ∀ i : Fin m, g' i = g i + matVecMul B (fun j => (v j : Int)) i

/-- The N-cone (additive submonoid of Z^m) generated by a subset S ⊆ Z^m. -/
inductive InNatCone {m : Nat} (S : Vec m → Prop) : Vec m → Prop
  | zero : InNatCone S vecZero
  | gen {u : Vec m} : S u → InNatCone S u
  | add {u v : Vec m} : InNatCone S u → InNatCone S v → InNatCone S (vecAdd u v)

/-- Leading degree deg^{t0}(X_i(t')) = φ_{t0, t'}(e_i). -/
def clusterVarDegInInit {m n : Nat} (B0 : Mat m n) (h : n ≤ m) (seq' : MutSeq n) (i : Fin m) : Vec m :=
  applyPhiBackward B0 h seq' (stdBasis i)

/-- Leading degree deg^t(X_i(t')) = φ_{t, t0}(deg^{t0}(X_i(t'))) (Qin Theorem 3.2.4(ii)). -/
def clusterVarDegInSeed {m n : Nat} (B0 : Mat m n) (h : n ≤ m)
    (seq : MutSeq n) (seq' : MutSeq n) (i : Fin m) : Vec m :=
  applyPhiForward B0 h seq (clusterVarDegInInit B0 h seq' i)

/-- Dominant degree cone D†(t) generated by all deg^t(X_i(t')) (Qin Definition 3.3.1). -/
def DomDegCone {m n : Nat} (B0 : Mat m n) (h : n ≤ m) (seq : MutSeq n) : Vec m → Prop :=
  InNatCone (fun u => ∃ seq' : MutSeq n, ∃ i : Fin m, u = clusterVarDegInSeed B0 h seq seq' i)

/-- Dominant degree cone via tropical image φ_{t, t0}(D†(t0)) (Qin line 2278). -/
def DomDegConePhi {m n : Nat} (B0 : Mat m n) (h : n ≤ m) (seq : MutSeq n) : Vec m → Prop :=
  fun u => ∃ g0 : Vec m, DomDegCone B0 h [] g0 ∧ u = applyPhiForward B0 h seq g0

/-- Bounded from below (Qin Definition 3.3.3): for every g ∈ C, finitely many g' ∈ C satisfy g' ≺_t g. -/
def IsBoundedFromBelow {m n : Nat} (B : Mat m n) (C : Vec m → Prop) : Prop :=
  ∀ g : Vec m, C g → ∃ L : List (Vec m), ∀ g' : Vec m, C g' → dominates B g' g → g' ∈ L

/-! ## Section 2: General Structural Theorems -/

/-- Helper: if an injective function f : Nat → α maps every natural number into a finite list L, contradiction. -/
theorem not_injective_into_list {α : Type} (f : Nat → α) (L : List α)
    (hinj : ∀ a b, f a = f b → a = b) (hmem : ∀ a, f a ∈ L) : False := by
  -- Pigeonhole via induction on L.length: we prove for any L and any n > L.length,
  -- no injection Fin n → α lands in L.
  have hgen : ∀ (M : List α) (g : Nat → α),
      (∀ a b, a < M.length + 1 → b < M.length + 1 → g a = g b → a = b) →
      (∀ a, a < M.length + 1 → g a ∈ M) → False := by
    intro M
    induction M with
    | nil =>
      intro g _ hm
      have := hm 0 (Nat.zero_lt_succ 0)
      cases this
    | cons x xs ih =>
      intro g hi hm
      -- Either some a < xs.length + 2 maps to x, or none does.
      -- Use Classical.em on whether there exists a < xs.length + 1 with g a = x.
      by_cases hex : ∃ a, a < xs.length + 1 ∧ g a = x
      · rcases hex with ⟨a0, ha0lt, hga0⟩
        -- Define g' on {0 .. xs.length} skipping a0, taking xs.length + 1 instead
        let g' : Nat → α := fun b => if b = a0 then g (xs.length + 1) else g b
        apply ih g'
        · intro a b ha hb heq
          dsimp [g'] at heq
          by_cases h1 : a = a0 <;> by_cases h2 : b = a0
          · rw [h1, h2]
          · simp only [h1, h2, ↓reduceIte] at heq
            have := hi (xs.length + 1) b (Nat.lt_succ_self _) (Nat.lt_trans hb (Nat.lt_succ_self _)) heq
            omega
          · simp only [h1, h2, ↓reduceIte] at heq
            have := hi a (xs.length + 1) (Nat.lt_trans ha (Nat.lt_succ_self _)) (Nat.lt_succ_self _) heq
            omega
          · simp only [h1, h2, ↓reduceIte] at heq
            exact hi a b (Nat.lt_trans ha (Nat.lt_succ_self _)) (Nat.lt_trans hb (Nat.lt_succ_self _)) heq
        · intro b hb
          dsimp [g']
          by_cases h1 : b = a0
          · simp only [h1, ↓reduceIte]
            have hmem' := hm (xs.length + 1) (Nat.lt_succ_self _)
            cases hmem' with
            | head =>
              have : xs.length + 1 = a0 :=
                hi (xs.length + 1) a0 (Nat.lt_succ_self _) (Nat.lt_trans ha0lt (Nat.lt_succ_self _)) hga0.symm
              omega
            | tail _ htail => exact htail
          · simp only [h1, ↓reduceIte]
            have hmem' := hm b (Nat.lt_trans hb (Nat.lt_succ_self _))
            cases hmem' with
            | head =>
              have : b = a0 :=
                hi b a0 (Nat.lt_trans hb (Nat.lt_succ_self _)) (Nat.lt_trans ha0lt (Nat.lt_succ_self _)) hga0.symm
              exact False.elim (h1 this)
            | tail _ htail => exact htail
      · apply ih g
        · intro a b ha hb heq
          exact hi a b (Nat.lt_trans ha (Nat.lt_succ_self _)) (Nat.lt_trans hb (Nat.lt_succ_self _)) heq
        · intro a ha
          have hmem' := hm a (Nat.lt_trans ha (Nat.lt_succ_self _))
          cases hmem' with
          | head => exact False.elim (hex ⟨a, ha, rfl⟩)
          | tail _ htail => exact htail
  exact hgen L f (fun a b _ _ heq => hinj a b heq) (fun a _ => hmem a)

/-- Adding r copies of a vector in an N-cone stays in the N-cone. -/
theorem inNatCone_natScale {m : Nat} {S : Vec m → Prop} {u : Vec m}
    (hu : InNatCone S u) (r : Nat) : InNatCone S (vecScale (r : Int) u) := by
  induction r with
  | zero =>
    have h0 : vecScale ((0 : Nat) : Int) u = vecZero := by
      funext i; simp [vecScale, vecZero]
    rw [h0]
    exact InNatCone.zero
  | succ k ih =>
    have h1 : vecScale ((k + 1 : Nat) : Int) u = vecAdd (vecScale (k : Int) u) u := by
      funext i
      simp only [vecScale, vecAdd]
      have : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
      rw [this, Int.add_mul, Int.one_mul]
    rw [h1]
    exact InNatCone.add ih hu

/-- Any nonnegative integer vector lies in any N-cone containing all standard basis vectors. -/
theorem natVec_in_cone {m : Nat} {S : Vec m → Prop}
    (hbasis : ∀ i : Fin m, S (stdBasis i)) (u : Vec m) (hnn : ∀ i, u i ≥ 0) :
    InNatCone S u := by
  -- Build u as sum of u(i) * e_i by induction on index prefix
  have hprefix : ∀ (k : Nat) (hk : k ≤ m),
      InNatCone S (fun i : Fin m => if i.val < k then u i else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      have : (fun i : Fin m => if i.val < 0 then u i else 0) = vecZero := by
        funext i; simp [vecZero]
      rw [this]; exact InNatCone.zero
    | succ r ih =>
      intro hr
      let idx : Fin m := ⟨r, hr⟩
      have hprev := ih (Nat.le_of_lt hr)
      have hterm : InNatCone S (vecScale (u idx) (stdBasis idx)) := by
        have hnat : ∃ c : Nat, (c : Int) = u idx := ⟨(u idx).toNat, Int.toNat_of_nonneg (hnn idx)⟩
        rcases hnat with ⟨c, hc⟩
        rw [← hc]
        exact inNatCone_natScale (InNatCone.gen (hbasis idx)) c
      have hcomb : (fun i : Fin m => if i.val < r + 1 then u i else 0) =
          vecAdd (fun i : Fin m => if i.val < r then u i else 0) (vecScale (u idx) (stdBasis idx)) := by
        funext i
        simp only [vecAdd, vecScale, stdBasis]
        by_cases hlt : i.val < r
        · have hne : i ≠ idx := by intro heq; have : i.val = r := congrArg Fin.val heq; omega
          have hlt2 : i.val < r + 1 := Nat.lt_succ_of_lt hlt
          simp [hlt, hlt2, hne]
        · by_cases heq : i.val = r
          · have hieq : i = idx := Fin.ext heq
            simp [hieq, idx]
          · have hne : i ≠ idx := by intro h0; exact heq (congrArg Fin.val h0)
            have hlt2 : ¬ (i.val < r + 1) := by omega
            simp [hlt, hlt2, hne]
      rw [hcomb]
      exact InNatCone.add hprev hterm
  have hfull := hprefix m (Nat.le_refl m)
  have heq : (fun i : Fin m => if i.val < m then u i else 0) = u := by
    funext i; simp [i.isLt]
  rw [heq] at hfull
  exact hfull

/-- Theorem 1 (Universal Sink-Column Obstruction):
    For ANY full-rank m x n matrix B and ANY N-cone C containing all standard basis vectors e_1..e_m,
    if column k of B is entrywise non-negative (B i k >= 0 for all i), then (≺_B, C) is NOT bounded from below. -/
theorem sink_column_unbounded {m n : Nat} (B : Mat m n) (hfull : IsFullRank B)
    (S : Vec m → Prop) (hbasis : ∀ i : Fin m, S (stdBasis i))
    (k : Fin n) (hcol_nn : ∀ i : Fin m, B i k ≥ 0) :
    ¬ IsBoundedFromBelow B (InNatCone S) := by
  intro hbounded
  -- Column k of B is nonzero because B has full rank
  have hcol_ne : ∃ i0 : Fin m, B i0 k ≠ 0 := by
    by_cases hex : ∃ i0 : Fin m, B i0 k ≠ 0
    · exact hex
    · exfalso
      have hall0 : ∀ i : Fin m, B i k = 0 := by
        intro i
        by_cases h0 : B i k = 0
        · exact h0
        · exact False.elim (hex ⟨i, h0⟩)
      have hmv0 : ∀ i : Fin m, matVecMul B (stdBasis k) i = 0 := by
        intro i
        simp only [matVecMul, stdBasis]
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro j
          by_cases hj : j = k
          · subst hj; simp [hall0 i]
          · simp [hj]
      have hk0 := hfull (stdBasis k) hmv0 k
      simp [stdBasis] at hk0
  rcases hcol_ne with ⟨i0, hi0_ne⟩
  have hi0_pos : B i0 k > 0 := by
    have := hcol_nn i0; omega
  -- Apply boundedness to g = 0 ∈ InNatCone S
  rcases hbounded vecZero InNatCone.zero with ⟨L, hL⟩
  -- Define f(r) = (r + 1) * col_k(B)
  let colk : Vec m := fun i => B i k
  have hcolk_in : InNatCone S colk := natVec_in_cone hbasis colk hcol_nn
  let f : Nat → Vec m := fun r => vecScale ((r + 1 : Nat) : Int) colk
  apply not_injective_into_list f L
  · intro a b heq
    have hi0 := congrFun heq i0
    simp only [f, vecScale, colk] at hi0
    have hmul : ((a + 1 : Nat) : Int) = ((b + 1 : Nat) : Int) :=
      Int.eq_of_mul_eq_mul_right hi0_ne hi0
    omega
  · intro r
    apply hL (f r)
    · exact inNatCone_natScale hcolk_in (r + 1)
    · refine ⟨fun j => if j = k then r + 1 else 0, ⟨k, by simp⟩, ?_⟩
      intro i
      simp only [f, vecScale, vecZero, colk, matVecMul]
      have hterm : ∀ j : Fin n, B i j * ((if j = k then r + 1 else 0 : Nat) : Int) =
          if j = k then B i k * ((r + 1 : Nat) : Int) else 0 := by
        intro j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      rw [sumFin_congr hterm, sumFin_single n k (B i k * ((r + 1 : Nat) : Int))]
      rw [Int.zero_add, Int.mul_comm]

/-- Helper: phiStep B (phiStep (mutateB B k) k g) = g. -/
theorem phiStep_invol_rev {m n : Nat} (B : Mat m n) (h : n ≤ m) (k : Fin n) (g : Vec m) :
    phiStep B h k (phiStep (mutateB B h k) h k g) = g := by
  funext i
  simp only [phiStep, mutateB]
  by_cases hi : i = ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩
  · subst hi; simp
  · simp only [hi, ↓reduceIte, Or.inr trivial]
    by_cases hpos : B i k > 0
    · have h1 : B i k ≥ 0 := by omega
      have h2 : ¬ (- B i k ≥ 0) := by omega
      simp only [h1, h2, ↓reduceIte]
      rw [Int.neg_mul]; omega
    · by_cases hzero : B i k = 0
      · simp [hzero]
      · have h1 : ¬ (B i k ≥ 0) := by omega
        have h2 : - B i k ≥ 0 := by omega
        simp only [h1, h2, ↓reduceIte, Int.neg_neg]
        rw [Int.neg_mul]; omega

/-- applyPhiForward and applyPhiBackward are mutual inverses for any mutation sequence. -/
theorem applyPhiForward_backward {m n : Nat} (B0 : Mat m n) (h : n ≤ m)
    (seq : MutSeq n) (g : Vec m) :
    applyPhiForward B0 h seq (applyPhiBackward B0 h seq g) = g := by
  induction seq generalizing B0 g with
  | nil => rfl
  | cons k ks ih =>
    simp only [applyPhiForward, applyPhiBackward]
    rw [phiStep_invol_rev]
    exact ih (mutateB B0 h k) g

/-- Standard basis vector e_i is always a generator of DomDegCone B0 h seq. -/
theorem stdBasis_in_DomDegCone {m n : Nat} (B0 : Mat m n) (h : n ≤ m)
    (seq : MutSeq n) (i : Fin m) :
    ∃ seq' : MutSeq n, ∃ j : Fin m, stdBasis i = clusterVarDegInSeed B0 h seq seq' j := by
  refine ⟨seq, i, ?_⟩
  simp only [clusterVarDegInSeed, clusterVarDegInInit]
  exact (applyPhiForward_backward B0 h seq (stdBasis i)).symm

/-- Theorem 2a (Universal Source-Column Mutation Obstruction for DomDegCone):
    If B0 is full rank and column k of B0 is non-positive (B0 i k ≤ 0 for all i),
    then at t1 = μ_k(t0), (≺_{t1}, DomDegCone(t1)) is NOT bounded from below. -/
theorem source_mutation_unbounded_cone {m n : Nat} (B0 : Mat m n) (h : n ≤ m)
    (k : Fin n) (hfull1 : IsFullRank (mutateB B0 h k))
    (hcol_np : ∀ i : Fin m, B0 i k ≤ 0) :
    ¬ IsBoundedFromBelow (mutateB B0 h k) (DomDegCone B0 h [k]) := by
  apply sink_column_unbounded (mutateB B0 h k) hfull1 _ (fun i => stdBasis_in_DomDegCone B0 h [k] i) k
  intro i
  simp only [mutateB, Or.inr trivial, ↓reduceIte]
  have := hcol_np i
  omega

/-- Theorem 2b (Universal Source-Column Mutation Obstruction for DomDegConePhi = φ_{t1,t0}(D†(t0))):
    If B0 has B0(k,k) = 0, full-rank μ_k(B0), and column k of B0 is non-positive,
    then at t1 = μ_k(t0), (≺_{t1}, DomDegConePhi(t1)) is ALSO NOT bounded from below! -/
theorem source_mutation_unbounded_phi {m n : Nat} (B0 : Mat m n) (h : n ≤ m)
    (k : Fin n) (hfull1 : IsFullRank (mutateB B0 h k))
    (hdiag : B0 ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩ k = 0)
    (hcol_np : ∀ i : Fin m, B0 i k ≤ 0) :
    ¬ IsBoundedFromBelow (mutateB B0 h k) (DomDegConePhi B0 h [k]) := by
  intro hbounded
  let B1 := mutateB B0 h k
  let km : Fin m := ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩
  have hcol1_nn : ∀ i : Fin m, B1 i k ≥ 0 := by
    intro i
    simp only [B1, mutateB, Or.inr trivial, ↓reduceIte]
    have := hcol_np i; omega
  have hcol1_ne : ∃ i0 : Fin m, B1 i0 k ≠ 0 := by
    by_cases hex : ∃ i0 : Fin m, B1 i0 k ≠ 0
    · exact hex
    · exfalso
      have hall0 : ∀ i : Fin m, B1 i k = 0 := by
        intro i; by_cases h0 : B1 i k = 0
        · exact h0
        · exact False.elim (hex ⟨i, h0⟩)
      have hmv0 : ∀ i : Fin m, matVecMul B1 (stdBasis k) i = 0 := by
        intro i
        simp only [matVecMul, stdBasis]
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro j; by_cases hj : j = k
          · subst hj; simp [hall0 i]
          · simp [hj]
      have hk0 := hfull1 (stdBasis k) hmv0 k
      simp [stdBasis] at hk0
  rcases hcol1_ne with ⟨i0, hi0_ne⟩
  -- 0 ∈ DomDegConePhi B0 h [k] because φ_{t1,t0}(0) = 0
  have hphi_zero : applyPhiForward B0 h [k] vecZero = vecZero := by
    funext i
    simp only [applyPhiForward, phiStep, vecZero, posPart]
    split <;> simp
  have h0_in : DomDegConePhi B0 h [k] vecZero :=
    ⟨vecZero, InNatCone.zero, hphi_zero.symm⟩
  rcases hbounded vecZero h0_in with ⟨L, hL⟩
  let colk : Vec m := fun i => B1 i k
  have hcolk_km : colk km = 0 := by
    simp only [colk, B1, mutateB, Or.inr trivial, ↓reduceIte, km, hdiag]
    rfl
  -- colk ∈ DomDegCone B0 h [] because colk ≥ 0 and all e_i ∈ DomDegCone B0 h []
  have hcolk_in0 : DomDegCone B0 h [] colk :=
    natVec_in_cone (fun i => stdBasis_in_DomDegCone B0 h [] i) colk hcol1_nn
  let f : Nat → Vec m := fun r => vecScale ((r + 1 : Nat) : Int) colk
  -- Key: because (f r) km = 0, φ_{t1,t0}(f r) = f r!
  have hphi_fr : ∀ r : Nat, applyPhiForward B0 h [k] (f r) = f r := by
    intro r
    funext i
    simp only [applyPhiForward, phiStep, f, vecScale]
    have hkm0 : ((r : Int) + 1) * colk ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩ = 0 := by
      rw [hcolk_km, Int.mul_zero]
    by_cases hi : i = ⟨k.val, Nat.lt_of_lt_of_le k.isLt h⟩
    · subst hi; simp [hkm0]
    · simp only [hi, ↓reduceIte, posPart]
      split <;> simp [hkm0]
  apply not_injective_into_list f L
  · intro a b heq
    have hi0 := congrFun heq i0
    simp only [f, vecScale, colk] at hi0
    have hmul : ((a + 1 : Nat) : Int) = ((b + 1 : Nat) : Int) :=
      Int.eq_of_mul_eq_mul_right hi0_ne hi0
    omega
  · intro r
    apply hL (f r)
    · exact ⟨f r, inNatCone_natScale hcolk_in0 (r + 1), (hphi_fr r).symm⟩
    · refine ⟨fun j => if j = k then r + 1 else 0, ⟨k, by simp⟩, ?_⟩
      intro i
      simp only [f, vecScale, vecZero, colk, matVecMul]
      have hterm : ∀ j : Fin n, B1 i j * ((if j = k then r + 1 else 0 : Nat) : Int) =
          if j = k then B1 i k * ((r + 1 : Nat) : Int) else 0 := by
        intro j
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj]
      rw [sumFin_congr hterm, sumFin_single n k (B1 i k * ((r + 1 : Nat) : Int))]
      rw [Int.zero_add, Int.mul_comm]

/-! ### Theorem 3: Dual-Cone Linear Functional Criterion for Boundedness from Below -/

/-- Enumerate all NatVec n with sum of coordinates ≤ bound. -/
def enumBoundedNatVecs : (n : Nat) → (bound : Nat) → List (NatVec n)
  | 0, _ => [fun i => Fin.elim0 i]
  | n + 1, bound =>
    (List.range (bound + 1)).flatMap fun a =>
      (enumBoundedNatVecs n (bound - a)).map fun v =>
        fun i : Fin (n + 1) =>
          if h : i.val < n then v ⟨i.val, h⟩ else a

theorem mem_enumBoundedNatVecs (n bound : Nat) (v : NatVec n)
    (hsum : sumFinNat n v ≤ bound) : v ∈ enumBoundedNatVecs n bound := by
  induction n generalizing bound with
  | zero =>
    simp only [enumBoundedNatVecs, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [enumBoundedNatVecs, List.mem_flatMap, List.mem_range, List.mem_map]
    let a := v ⟨k, Nat.lt_succ_self k⟩
    let v' : NatVec k := fun i => v i.castSucc
    have hsum' : sumFinNat k v' + a ≤ bound := hsum
    refine ⟨a, by omega, v', ih (bound - a) v' (by omega), ?_⟩
    funext i
    by_cases hi : i.val < k
    · simp [hi, v', Fin.castSucc]
    · have hval : i.val = k := by have := i.isLt; omega
      have hieq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hval
      simp [hieq, a]

/-- Theorem 3 (Dual-Cone Linear Functional Criterion):
    If w ∈ Z^m satisfies w · u ≥ 0 for all u ∈ C and (w^T B)_j ≤ -1 for all j,
    then (≺_B, C) IS bounded from below! -/
theorem linear_functional_bounded_from_below {m n : Nat} (B : Mat m n) (C : Vec m → Prop)
    (w : Vec m) (hC : ∀ u : Vec m, C u → dotProd w u ≥ 0)
    (hB : ∀ j : Fin n, sumFin m (fun i => w i * B i j) ≤ -1) :
    IsBoundedFromBelow B C := by
  intro g hg
  have hwg_nn : dotProd w g ≥ 0 := hC g hg
  let bound : Nat := (dotProd w g).toNat
  let L : List (Vec m) :=
    (enumBoundedNatVecs n bound).map fun v =>
      fun i => g i + matVecMul B (fun j => (v j : Int)) i
  refine ⟨L, ?_⟩
  intro g' hg' hdom
  rcases hdom with ⟨v, _, hg'eq⟩
  -- Compute dotProd w g' = dotProd w g + sum_j (w^T B)_j * v_j
  have hdot : dotProd w g' = dotProd w g +
      sumFin n (fun j => sumFin m (fun i => w i * B i j) * (v j : Int)) := by
    simp only [dotProd]
    have h1 : ∀ i : Fin m, w i * g' i = w i * g i + w i * matVecMul B (fun j => (v j : Int)) i := by
      intro i; rw [hg'eq i, Int.mul_add]
    rw [sumFin_congr h1, sumFin_add]
    congr 1
    have h2 : ∀ i : Fin m, w i * matVecMul B (fun j => (v j : Int)) i =
        sumFin n (fun j => (w i * B i j) * (v j : Int)) := by
      intro i
      simp only [matVecMul]
      rw [← sumFin_mul_left]
      exact sumFin_congr (fun j => (Int.mul_assoc (w i) (B i j) (v j : Int)).symm)
    rw [sumFin_congr h2, sumFin_swap]
    refine sumFin_congr (fun j => ?_)
    have h3 : ∀ i : Fin m, (w i * B i j) * (v j : Int) = (v j : Int) * (w i * B i j) :=
      fun i => Int.mul_comm _ _
    rw [sumFin_congr h3, sumFin_mul_left, Int.mul_comm]
  have hstep_le : sumFin n (fun j => sumFin m (fun i => w i * B i j) * (v j : Int)) ≤
      - (sumFinNat n v : Int) := by
    rw [← sumFin_natCast, ← sumFin_neg]
    apply sumFin_le_sumFin
    intro j
    have hbj := hB j
    have hvj : (0 : Int) ≤ (v j : Int) := Int.natCast_nonneg (v j)
    have := Int.mul_le_mul_of_nonneg_right hbj hvj
    omega
  have hwg'_nn : dotProd w g' ≥ 0 := hC g' hg'
  have hsum_le : sumFinNat n v ≤ bound := by
    have hbd : (bound : Int) = dotProd w g := Int.toNat_of_nonneg hwg_nn
    omega
  have hv_mem : v ∈ enumBoundedNatVecs n bound := mem_enumBoundedNatVecs n bound v hsum_le
  simp only [L, List.mem_map]
  refine ⟨v, hv_mem, ?_⟩
  funext i
  exact (hg'eq i).symm

/-- Linear functional is nonnegative on InNatCone S if it is nonnegative on S. -/
theorem dotProd_nonneg_of_inNatCone {m : Nat} (w : Vec m) (S : Vec m → Prop)
    (hS : ∀ u, S u → dotProd w u ≥ 0) :
    ∀ u, InNatCone S u → dotProd w u ≥ 0 := by
  intro u hu
  induction hu with
  | zero =>
    simp only [dotProd, vecZero]
    rw [sumFin_congr (g := fun _ => 0) (fun i => Int.mul_zero (w i)), sumFin_zero]
    exact Int.le_refl 0
  | gen hsu => exact hS _ hsu
  | add _ _ ih1 ih2 =>
    simp only [dotProd, vecAdd] at ih1 ih2 ⊢
    rw [sumFin_congr (g := fun i => w i * _ + w i * _) (fun i => Int.mul_add (w i) _ _)]
    rw [sumFin_add]
    omega

/-! ## Section 3: General Quantization Compatibility Theorems (Arbitrary Rank) -/

/-- Split a sum over Fin (a + b) into a sum over Fin a plus a sum over Fin b. -/
theorem sumFin_add_split (a b : Nat) (f : Fin (a + b) → Int) :
    sumFin (a + b) f =
      sumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
      sumFin b (fun j => f ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, sumFin, Int.add_zero]
    exact sumFin_congr (fun _ => rfl)
  | succ k ih =>
    change sumFin ((a + k) + 1) f = _
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc)]
    have h1 : sumFin a (fun i => f ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a (k + 1))⟩) =
        sumFin a (fun i => f (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a k)⟩ : Fin (a + k)).castSucc) :=
      sumFin_congr (fun _ => rfl)
    have h2 : sumFin k (fun j => f ⟨a + j.castSucc.val, Nat.add_lt_add_left (Nat.lt_succ_of_lt j.isLt) a⟩) =
        sumFin k (fun j => f (⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + k)).castSucc) :=
      sumFin_congr (fun _ => rfl)
    rw [← h1, ← h2]
    omega

/-- Negative principal coefficients extended exchange matrix B̃_0 = (B ; -I_n). -/
def negPrinB {n : Nat} (B : Mat n n) : Mat (n + n) n :=
  fun i j =>
    if h : i.val < n then
      B ⟨i.val, h⟩ j
    else
      if i.val - n = j.val then -1 else 0

/-- Explicit compatible quantization matrix Λ_0 = (0, D ; -D, -D B). -/
def negPrinLambda {n : Nat} (B : Mat n n) (d : Fin n → Int) : Mat (n + n) (n + n) :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then
        0
      else
        if i.val = j.val - n then d ⟨i.val, hi⟩ else 0
    else
      if hj : j.val < n then
        if i.val - n = j.val then - d ⟨j.val, hj⟩ else 0
      else
        - (d ⟨i.val - n, by omega⟩ * B ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩)

/-- Full rank of B̃_0 = (B ; -I_n) for ANY n x n matrix B. -/
theorem negPrinB_fullRank {n : Nat} (B : Mat n n) : IsFullRank (negPrinB B) := by
  intro v hv j
  have hrow := hv ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩
  simp only [matVecMul, negPrinB] at hrow
  have hnotlt : ¬ (n + j.val < n) := by omega
  simp only [hnotlt, ↓reduceDIte] at hrow
  have hterm : ∀ r : Fin n, (if n + j.val - n = r.val then (-1 : Int) else 0) * v r =
      if r = j then - v j else 0 := by
    intro r
    by_cases hr : r = j
    · subst hr
      have : n + r.val - n = r.val := by omega
      simp [this]
    · have hne : j.val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
      simp [hr, hne]
  rw [sumFin_congr hterm, sumFin_single n j (- v j)] at hrow
  omega

/-- Theorem 4 (General Negative-Principal-Coefficients Quantization Compatibility):
    For EVERY n ≥ 1, EVERY n x n skew-symmetrizable matrix B with symmetrizer D = diag(d),
    (negPrinLambda B d, negPrinB B) is a compatible pair! -/
theorem negPrin_compatible {n : Nat} (B : Mat n n) (d : Fin n → Int)
    (hd : ∀ j, d j > 0)
    (hskew : ∀ i j : Fin n, d i * B i j = - (d j * B j i)) :
    IsCompatiblePair (negPrinLambda B d) (negPrinB B) (Nat.le_add_right n n) := by
  constructor
  · -- Skew-symmetry of Λ_0
    intro i j
    simp only [negPrinLambda]
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte]
      by_cases heq : i.val = j.val - n
      · have hsym : j.val - n = i.val := heq.symm
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h heq)),
            ite_eq_left_iff.mpr (fun h => False.elim (h hsym)), Int.neg_neg]
      · have hsym : ¬ (j.val - n = i.val) := fun h => heq h.symm
        rw [ite_eq_right_iff.mpr (fun h => False.elim (heq h)),
            ite_eq_right_iff.mpr (fun h => False.elim (hsym h)), Int.neg_zero]
    · simp only [hi, hj, ↓reduceDIte]
      by_cases heq : i.val - n = j.val
      · have hsym : j.val = i.val - n := heq.symm
        rw [ite_eq_left_iff.mpr (fun h => False.elim (h heq)),
            ite_eq_left_iff.mpr (fun h => False.elim (h hsym))]
      · have hsym : ¬ (j.val = i.val - n) := fun h => heq h.symm
        rw [ite_eq_right_iff.mpr (fun h => False.elim (heq h)),
            ite_eq_right_iff.mpr (fun h => False.elim (hsym h)), Int.neg_zero]
    · simp only [hi, hj, ↓reduceDIte]
      have h1 := hskew ⟨i.val - n, by omega⟩ ⟨j.val - n, by omega⟩
      omega
  · -- Compatibility Λ_0 · (-B̃_0) = (D ; 0)
    refine ⟨d, hd, ?_⟩
    intro i j
    rw [sumFin_add_split n n]
    by_cases hi : i.val < n
    · -- Top half: i < n
      have htop1 : sumFin n (fun r : Fin n =>
          negPrinLambda B d i ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n n)⟩ *
          (- negPrinB B ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n n)⟩ j)) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro r; simp [negPrinLambda, hi, r.isLt]
      have htop2 : sumFin n (fun r : Fin n =>
          negPrinLambda B d i ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ *
          (- negPrinB B ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ j)) =
          if i.val = j.val then d j else 0 := by
        have hterm : ∀ r : Fin n,
            negPrinLambda B d i ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ *
            (- negPrinB B ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ j) =
            if r = j then (if i.val = j.val then d j else 0) else 0 := by
          intro r
          simp only [negPrinLambda, negPrinB, hi, ↓reduceDIte]
          have hnotlt : ¬ (n + r.val < n) := by omega
          simp only [hnotlt, ↓reduceDIte]
          have hsub : n + r.val - n = r.val := by omega
          simp only [hsub]
          by_cases hrj : r = j
          · subst hrj
            by_cases hij : i.val = r.val
            · simp [hij]
            · simp [hij]
          · have hne : r.val ≠ j.val := fun heq => hrj (Fin.ext heq)
            simp [hrj, hne]
        rw [sumFin_congr hterm, sumFin_single n j]
      rw [htop1, htop2, Int.zero_add]
    · -- Bottom half: i ≥ n, result must be 0
      have hne_ij : i.val ≠ j.val := by have := j.isLt; omega
      simp only [hne_ij, ↓reduceIte]
      let i' : Fin n := ⟨i.val - n, by omega⟩
      have hbot1 : sumFin n (fun r : Fin n =>
          negPrinLambda B d i ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n n)⟩ *
          (- negPrinB B ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n n)⟩ j)) =
          d i' * B i' j := by
        have hterm : ∀ r : Fin n,
            negPrinLambda B d i ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n n)⟩ *
            (- negPrinB B ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n n)⟩ j) =
            if r = i' then d i' * B i' j else 0 := by
          intro r
          simp only [negPrinLambda, negPrinB, hi, r.isLt, ↓reduceDIte]
          by_cases hri : r = i'
          · subst hri
            have heq : i.val - n = i'.val := rfl
            simp only [heq, ↓reduceIte]
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          · have hne : i.val - n ≠ r.val := fun heq => hri (Fin.ext heq.symm)
            simp [hri, hne]
        rw [sumFin_congr hterm, sumFin_single n i']
      have hbot2 : sumFin n (fun r : Fin n =>
          negPrinLambda B d i ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ *
          (- negPrinB B ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ j)) =
          - (d i' * B i' j) := by
        have hterm : ∀ r : Fin n,
            negPrinLambda B d i ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ *
            (- negPrinB B ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ j) =
            if r = j then - (d i' * B i' j) else 0 := by
          intro r
          simp only [negPrinLambda, negPrinB, hi, ↓reduceDIte]
          have hnotlt : ¬ (n + r.val < n) := by omega
          simp only [hnotlt, ↓reduceDIte]
          by_cases hrj : r = j
          · subst hrj
            have hsub : n + r.val - n = r.val := by omega
            simp [hsub, i']
          · have hne : r.val ≠ j.val := fun heq => hrj (Fin.ext heq)
            simp [hrj, hne]
        rw [sumFin_congr hterm, sumFin_single n j]
      rw [hbot1, hbot2]
      omega

/-- Canonical (N+1) x N extended exchange matrix for Qin's type (ii) A_1 level N category C_N. -/
def typeII_A1_B (N : Nat) : Mat (N + 1) N :=
  fun i j =>
    if i.val + 1 = j.val then 1
    else if i.val = j.val + 1 then -1
    else 0

/-- Explicit compatible (N+1) x (N+1) quantization matrix for type (ii) A_1 level N. -/
def typeII_A1_Lambda (N : Nat) : Mat (N + 1) (N + 1) :=
  fun i j =>
    if i.val < j.val ∧ i.val % 2 = 0 ∧ j.val % 2 = 1 then 1
    else if j.val < i.val ∧ i.val % 2 = 1 ∧ j.val % 2 = 0 then -1
    else 0

/-- Full rank of typeII_A1_B N for ALL N ≥ 1 (rows 1..N form a lower-triangular matrix with -1 on diagonal). -/
theorem typeII_A1_B_fullRank (N : Nat) : IsFullRank (typeII_A1_B N) := by
  intro v hv
  have hstrong : ∀ k : Nat, ∀ j : Fin N, N - 1 - j.val ≤ k → v j = 0 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hjlast : j.val = N - 1 := by have := j.isLt; omega
      have hrow := hv ⟨j.val + 1, by omega⟩
      simp only [matVecMul, typeII_A1_B] at hrow
      have hterm : ∀ r : Fin N,
          (if j.val + 1 + 1 = r.val then (1 : Int) else if j.val + 1 = r.val + 1 then -1 else 0) * v r =
          if r = j then - v j else 0 := by
        intro r
        have hlt1 : j.val + 1 + 1 ≠ r.val := by have := r.isLt; omega
        simp only [hlt1, ↓reduceIte]
        by_cases hr : r = j
        · subst hr; simp
        · have hne : j.val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
          simp [hr, hne]
      rw [sumFin_congr hterm, sumFin_single N j (- v j)] at hrow
      omega
    | succ d ih =>
      intro j hj
      have hrow := hv ⟨j.val + 1, by omega⟩
      simp only [matVecMul, typeII_A1_B] at hrow
      have hterm : ∀ r : Fin N,
          (if j.val + 1 + 1 = r.val then (1 : Int) else if j.val + 1 = r.val + 1 then -1 else 0) * v r =
          if r = j then - v j else 0 := by
        intro r
        by_cases hr : r = j
        · subst hr
          have hne : r.val + 1 + 1 ≠ r.val := by omega
          simp [hne]
        · by_cases hr2 : j.val + 1 + 1 = r.val
          · have hvr0 : v r = 0 := ih r (by have := r.isLt; omega)
            simp [hr, hr2, hvr0]
          · have hne2 : j.val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
            simp [hr, hr2, hne2]
      rw [sumFin_congr hterm, sumFin_single N j (- v j)] at hrow
      omega
  intro j
  exact hstrong (N - 1 - j.val) j (Nat.le_refl _)

/-- Theorem 5 (Type (ii) A_1 Level N Compatibility for ALL N ≥ 1):
    (typeII_A1_Lambda N, typeII_A1_B N) is a compatible pair for EVERY N ≥ 1! -/
theorem typeII_A1_compatible (N : Nat) :
    IsCompatiblePair (typeII_A1_Lambda N) (typeII_A1_B N) (Nat.le_succ N) := by
  constructor
  · -- Skew-symmetry
    intro i j
    simp only [typeII_A1_Lambda]
    by_cases h1 : i.val < j.val ∧ i.val % 2 = 0 ∧ j.val % 2 = 1
    · have h2 : ¬ (j.val < i.val ∧ j.val % 2 = 0 ∧ i.val % 2 = 1) := by omega
      have h3 : i.val < j.val ∧ j.val % 2 = 1 ∧ i.val % 2 = 0 := ⟨h1.1, h1.2.2, h1.2.1⟩
      simp [h1]
    · by_cases h2 : j.val < i.val ∧ i.val % 2 = 1 ∧ j.val % 2 = 0
      · simp [h2]
      · have h3 : ¬ (j.val < i.val ∧ j.val % 2 = 0 ∧ i.val % 2 = 1) := fun h => h2 ⟨h.1, h.2.2, h.2.1⟩
        have h4 : ¬ (i.val < j.val ∧ j.val % 2 = 1 ∧ i.val % 2 = 0) := fun h => h1 ⟨h.1, h.2.2, h.2.1⟩
        simp [h1, h2, h3, h4]
  · -- Compatibility Λ · (-B) = (I_N ; 0)
    refine ⟨fun _ => 1, fun _ => by dsimp; omega, ?_⟩
    intro i j
    -- In column j of -B: entry at r = j+1 is +1, entry at r = j-1 (if j > 0) is -1, all else 0.
    let jp1 : Fin (N + 1) := ⟨j.val + 1, Nat.add_lt_add_right j.isLt 1⟩
    by_cases hj0 : j.val = 0
    · have hterm : ∀ r : Fin (N + 1),
          typeII_A1_Lambda N i r * (- typeII_A1_B N r j) =
          if r = jp1 then typeII_A1_Lambda N i jp1 else 0 := by
        intro r
        by_cases hr : r = jp1
        · subst hr
          simp only [typeII_A1_B, jp1, hj0]
          simp
        · have hne1 : r.val + 1 ≠ j.val := by omega
          have hne2 : r.val ≠ j.val + 1 := fun heq => hr (Fin.ext heq)
          simp [typeII_A1_B, hr, hne1, hne2]
      rw [sumFin_congr hterm, sumFin_single (N + 1) jp1]
      simp only [typeII_A1_Lambda, jp1, hj0]
      by_cases hi0 : i.val = 0
      · simp [hi0]
      · simp [hi0]
    · let jm1 : Fin (N + 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
      have hterm : ∀ r : Fin (N + 1),
          typeII_A1_Lambda N i r * (- typeII_A1_B N r j) =
          (if r = jp1 then typeII_A1_Lambda N i jp1 else 0) +
          (if r = jm1 then - typeII_A1_Lambda N i jm1 else 0) := by
        intro r
        by_cases hr1 : r = jp1
        · subst hr1
          have hne : jp1 ≠ jm1 := by intro heq; have : j.val + 1 = j.val - 1 := congrArg Fin.val heq; omega
          have h1 : j.val + 1 + 1 ≠ j.val := by omega
          simp [typeII_A1_B, jp1, hne, h1]
        · by_cases hr2 : r = jm1
          · subst hr2
            have h1 : jm1.val + 1 = j.val := by simp [jm1]; omega
            simp [typeII_A1_B, hr1, h1]
          · have h1 : r.val + 1 ≠ j.val := fun heq => hr2 (Fin.ext (by simp [jm1]; omega))
            have h2 : r.val ≠ j.val + 1 := fun heq => hr1 (Fin.ext heq)
            simp [typeII_A1_B, hr1, hr2, h1, h2]
      rw [sumFin_congr hterm, sumFin_add, sumFin_single (N + 1) jp1, sumFin_single (N + 1) jm1]
      -- Now evaluate typeII_A1_Lambda N i jp1 - typeII_A1_Lambda N i jm1 = if i.val = j.val then 1 else 0
      simp only [typeII_A1_Lambda, jp1, jm1]
      -- Case split on parities of i.val and j.val, and comparisons
      have hjmod : (j.val + 1) % 2 = (j.val - 1) % 2 := by omega
      by_cases hij : i.val = j.val
      · simp only [hij, ↓reduceIte]
        by_cases hpar : j.val % 2 = 0
        · have h1 : j.val < j.val + 1 ∧ j.val % 2 = 0 ∧ (j.val + 1) % 2 = 1 := by omega
          have hlt_no : ¬ (j.val < j.val - 1) := by omega
          simp [h1, hlt_no]
        · have hpar1 : j.val % 2 = 1 := by omega
          have hgt_no : ¬ (j.val + 1 < j.val) := by omega
          have hlt_no : ¬ (j.val < j.val - 1) := by omega
          have h4 : j.val - 1 < j.val ∧ j.val % 2 = 1 ∧ (j.val - 1) % 2 = 0 := by omega
          simp [hpar1, hgt_no, hlt_no, h4]
      · simp only [hij, ↓reduceIte]
        by_cases hlt : i.val < j.val
        · -- i.val ≤ j.val - 1 < j.val + 1
          by_cases heq : i.val = j.val - 1
          · -- i and j-1 have same parity, so i and j+1 have same parity too!
            have h1 : ¬ (i.val < j.val + 1 ∧ i.val % 2 = 0 ∧ (j.val + 1) % 2 = 1) := by omega
            have h2 : ¬ (j.val + 1 < i.val ∧ i.val % 2 = 1 ∧ (j.val + 1) % 2 = 0) := by omega
            have h3 : ¬ (i.val < j.val - 1 ∧ i.val % 2 = 0 ∧ (j.val - 1) % 2 = 1) := by omega
            have h4 : ¬ (j.val - 1 < i.val ∧ i.val % 2 = 1 ∧ (j.val - 1) % 2 = 0) := by omega
            simp [h1, h2, h3, h4]
          · -- i.val < j.val - 1 < j.val + 1
            have hlt1 : i.val < j.val + 1 := by omega
            have hlt2 : i.val < j.val - 1 := by omega
            have hgt1 : ¬ (j.val + 1 < i.val) := by omega
            have hgt2 : ¬ (j.val - 1 < i.val) := by omega
            by_cases hpar : i.val % 2 = 0 ∧ (j.val + 1) % 2 = 1
            · have hpar2 : i.val % 2 = 0 ∧ (j.val - 1) % 2 = 1 := by omega
              simp [hlt1, hlt2, hpar.1, hpar.2, hpar2.2]
            · have hpar2 : ¬ (i.val % 2 = 0 ∧ (j.val - 1) % 2 = 1) := by omega
              simp [hlt1, hlt2, hgt1, hgt2, hpar, hpar2]
        · -- i.val > j.val, so i.val ≥ j.val + 1 > j.val - 1
          by_cases heq : i.val = j.val + 1
          · have h1 : ¬ (i.val < j.val + 1 ∧ i.val % 2 = 0 ∧ (j.val + 1) % 2 = 1) := by omega
            have h2 : ¬ (j.val + 1 < i.val ∧ i.val % 2 = 1 ∧ (j.val + 1) % 2 = 0) := by omega
            have h3 : ¬ (i.val < j.val - 1 ∧ i.val % 2 = 0 ∧ (j.val - 1) % 2 = 1) := by omega
            have h4 : ¬ (j.val - 1 < i.val ∧ i.val % 2 = 1 ∧ (j.val - 1) % 2 = 0) := by omega
            simp [h1, h2, h3, h4]
          · -- i.val > j.val + 1 > j.val - 1
            have hgt1 : j.val + 1 < i.val := by omega
            have hgt2 : j.val - 1 < i.val := by omega
            have hlt1 : ¬ (i.val < j.val + 1) := by omega
            have hlt2 : ¬ (i.val < j.val - 1) := by omega
            by_cases hpar : i.val % 2 = 1 ∧ (j.val + 1) % 2 = 0
            · have hpar2 : i.val % 2 = 1 ∧ (j.val - 1) % 2 = 0 := by omega
              simp [hgt1, hgt2, hlt1, hlt2, hpar.1, hpar.2, hpar2.2]
            · have hpar2 : ¬ (i.val % 2 = 1 ∧ (j.val - 1) % 2 = 0) := by omega
              simp [hgt1, hgt2, hlt1, hlt2, hpar, hpar2]

/-! ## Section 4: Complete First-Principles Disproofs of Fan Qin's Question 3.3.5 -/

/-! ### Theorem 6: Infinite Multiplicity Family (c ≥ 1), including Type (ii) A_1 Level N = 1 (c = 1) -/

def B0_A1 (c : Nat) : Mat 2 1 :=
  fun i _ => if i.val = 0 then 0 else -(c : Int)

def Λ0_A1 : Mat 2 2 :=
  fun i j => if i.val = 0 ∧ j.val = 1 then 1 else if i.val = 1 ∧ j.val = 0 then -1 else 0

theorem B0_A1_fullRank (c : Nat) (hc : c ≥ 1) : IsFullRank (B0_A1 c) := by
  intro v hv j
  have h1 := hv ⟨1, by omega⟩
  simp only [matVecMul, sumFin, B0_A1, Int.zero_add] at h1
  have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
  subst hj0
  have hne : (-(c : Int)) ≠ 0 := by omega
  rcases Int.mul_eq_zero.mp h1 with h0 | hv0
  · exact False.elim (hne h0)
  · exact hv0

theorem B0_A1_compatible (c : Nat) (hc : c ≥ 1) :
    IsCompatiblePair Λ0_A1 (B0_A1 c) (by omega) := by
  constructor
  · intro i j
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 => simp [Λ0_A1]
  · refine ⟨fun _ => (c : Int), fun _ => by dsimp; omega, ?_⟩
    intro i j
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 | 1, 0 => simp [Λ0_A1, B0_A1, sumFin]

/-- Invariant for A_1(c): at even parity, g_1 ≥ 0 ∧ c * g_0 + g_1 ≥ 0; at odd parity, g_1 ≥ 0. -/
def ValidA1 (c : Nat) (even : Bool) (g : Vec 2) : Prop :=
  g ⟨1, by omega⟩ ≥ 0 ∧ (even = true → (c : Int) * g ⟨0, by omega⟩ + g ⟨1, by omega⟩ ≥ 0)

theorem mutateB_A1_invol (c : Nat) :
    mutateB (mutateB (B0_A1 c) (by omega) ⟨0, by omega⟩) (by omega) ⟨0, by omega⟩ = B0_A1 c := by
  funext i j
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 1, 0 => simp [mutateB, B0_A1]

theorem A1_invariant_all_seqs (c : Nat) (hc : c ≥ 1) (seq : MutSeq 1) :
    ∀ (even : Bool) (i : Fin 2),
      ValidA1 c even
        (applyPhiBackward (if even then B0_A1 c else mutateB (B0_A1 c) (by omega) ⟨0, by omega⟩)
          (by omega) seq (stdBasis i)) := by
  induction seq with
  | nil =>
    intro even i
    simp only [applyPhiBackward, ValidA1, stdBasis]
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => simp
    | 1 => simp
  | cons k ks ih =>
    intro even i
    have hk0 : k = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hk0
    simp only [applyPhiBackward]
    cases even with
    | true =>
      simp only [↓reduceIte]
      have hprev := ih false i
      simp only [Bool.false_eq_true, ↓reduceIte] at hprev
      rcases hprev with ⟨h1, _⟩
      generalize hg : applyPhiBackward (mutateB (B0_A1 c) (by omega) ⟨0, by omega⟩) (by omega) ks (stdBasis i) = g at h1 ⊢
      have hne10 : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by intro h; cases h
      simp only [ValidA1, phiStep, mutateB, B0_A1, posPart, hne10, ↓reduceIte, Or.inr trivial]
      have h10 : (1 : Nat) ≠ 0 := by omega
      simp only [h10, ↓reduceIte, Int.neg_neg]
      have hc_nn : (c : Int) ≥ 0 := by omega
      simp only [hc_nn, ↓reduceIte]
      constructor
      · by_cases hg0 : g ⟨0, by omega⟩ ≥ 0
        · simp only [hg0, ↓reduceIte]
          have : (c : Int) * g ⟨0, by omega⟩ ≥ 0 := Int.mul_nonneg hc_nn hg0
          omega
        · simp only [hg0, ↓reduceIte, Int.mul_zero, Int.add_zero]
          exact h1
      · intro _
        by_cases hg0 : g ⟨0, by omega⟩ ≥ 0
        · simp only [hg0, ↓reduceIte]
          have : (c : Int) * (- g ⟨0, by omega⟩) + (c : Int) * g ⟨0, by omega⟩ = 0 := by
            rw [Int.mul_neg]; omega
          omega
        · simp only [hg0, ↓reduceIte, Int.mul_zero, Int.add_zero]
          have hneg : - g ⟨0, by omega⟩ ≥ 0 := by omega
          have : (c : Int) * (- g ⟨0, by omega⟩) ≥ 0 := Int.mul_nonneg hc_nn hneg
          omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mutateB_A1_invol c]
      have hprev := ih true i
      simp only [↓reduceIte] at hprev
      rcases hprev with ⟨h1, h2⟩
      have h2' := h2 rfl
      generalize hg : applyPhiBackward (B0_A1 c) (by omega) ks (stdBasis i) = g at h1 h2' ⊢
      have hne10 : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by intro h; cases h
      have h10 : (1 : Nat) ≠ 0 := by omega
      simp only [ValidA1, phiStep, B0_A1, posPart, hne10, h10, ↓reduceIte]
      have hnot : ¬ (-(c : Int) ≥ 0) := by omega
      simp only [hnot, ↓reduceIte]
      constructor
      · by_cases hg0 : - g ⟨0, by omega⟩ ≥ 0
        · simp only [hg0, ↓reduceIte]
          have : -(c : Int) * (- g ⟨0, by omega⟩) = (c : Int) * g ⟨0, by omega⟩ := by
            rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          omega
        · simp only [hg0, ↓reduceIte, Int.mul_zero, Int.add_zero]
          exact h1
      · intro hfalse; cases hfalse

/-- Theorem 6 (Complete Negative Resolution of Fan Qin's Question 3.3.5 for ALL c ≥ 1,
    including Qin's Type (ii) A_1 Level N = 1 category C_1 at c = 1):
    1. (Λ0_A1, B0_A1 c) is a compatible quantum seed pair with full-rank B0_A1 c.
    2. At t0, (≺_{t0}, D†(t0)) IS bounded from below.
    3. At t1 = μ_0(t0), BOTH (≺_{t1}, D†(t1)) AND (≺_{t1}, φ_{t1,t0}(D†(t0))) are NOT bounded from below. -/
theorem disproof_q335_A1_multiplicity (c : Nat) (hc : c ≥ 1) :
    IsFullRank (B0_A1 c) ∧
    IsCompatiblePair Λ0_A1 (B0_A1 c) (by omega) ∧
    IsBoundedFromBelow (B0_A1 c) (DomDegCone (B0_A1 c) (by omega) []) ∧
    ¬ IsBoundedFromBelow (mutateB (B0_A1 c) (by omega) ⟨0, by omega⟩)
        (DomDegCone (B0_A1 c) (by omega) [⟨0, by omega⟩]) ∧
    ¬ IsBoundedFromBelow (mutateB (B0_A1 c) (by omega) ⟨0, by omega⟩)
        (DomDegConePhi (B0_A1 c) (by omega) [⟨0, by omega⟩]) := by
  refine ⟨B0_A1_fullRank c hc, B0_A1_compatible c hc, ?_, ?_, ?_⟩
  · -- Bounded from below at t0 via linear functional w = (0, 1)
    let w : Vec 2 := fun i => if i.val = 0 then 0 else 1
    apply linear_functional_bounded_from_below (B0_A1 c) (DomDegCone (B0_A1 c) (by omega) []) w
    · apply dotProd_nonneg_of_inNatCone
      intro u hu
      rcases hu with ⟨seq', i, rfl⟩
      simp only [clusterVarDegInSeed, applyPhiForward, clusterVarDegInInit, dotProd, sumFin, w]
      have hinv := (A1_invariant_all_seqs c hc seq' true i).1
      simp only [↓reduceIte] at hinv
      simp
      exact hinv
    · intro j
      rcases j with ⟨j, hj⟩
      match j with
      | 0 =>
        simp [w, B0_A1, sumFin]
        omega
  · -- Unbounded at t1 for DomDegCone
    have hfull1 : IsFullRank (mutateB (B0_A1 c) (by omega) ⟨0, by omega⟩) := by
      intro v hv j
      have h1 := hv ⟨1, by omega⟩
      simp [matVecMul, sumFin, mutateB, B0_A1] at h1
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hj0
      rcases Int.mul_eq_zero.mp h1 with h0 | hv0
      · omega
      · exact hv0
    exact source_mutation_unbounded_cone (B0_A1 c) (by omega) ⟨0, by omega⟩ hfull1 (by
      intro i; rcases i with ⟨i, hi⟩; match i with | 0 => simp [B0_A1] | 1 => simp [B0_A1])
  · -- Unbounded at t1 for DomDegConePhi
    have hfull1 : IsFullRank (mutateB (B0_A1 c) (by omega) ⟨0, by omega⟩) := by
      intro v hv j
      have h1 := hv ⟨1, by omega⟩
      simp [matVecMul, sumFin, mutateB, B0_A1] at h1
      have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      subst hj0
      rcases Int.mul_eq_zero.mp h1 with h0 | hv0
      · omega
      · exact hv0
    exact source_mutation_unbounded_phi (B0_A1 c) (by omega) ⟨0, by omega⟩ hfull1
      (by simp [B0_A1])
      (by intro i; rcases i with ⟨i, hi⟩; match i with | 0 => simp [B0_A1] | 1 => simp [B0_A1])

/-! ### Theorem 7: Connected Non-Trivial Principal Part (Dynkin Type A_2, Type (ii) A_1 Level N = 2) -/

/-- The 10 reachable ordered seeds of type (ii) A_1 level N = 2 (Dynkin type A_2 principal part). -/
inductive A2Seed
  | s0 | s1 | s2 | s3 | s4 | s5 | s6 | s7 | s8 | s9
  deriving DecidableEq

def mkMat32 (a00 a01 a10 a11 a20 a21 : Int) : Mat 3 2 :=
  fun i j =>
    match i.val, j.val with
    | 0, 0 => a00 | 0, 1 => a01
    | 1, 0 => a10 | 1, 1 => a11
    | 2, 0 => a20 | _, _ => a21

def mkVec3 (a0 a1 a2 : Int) : Vec 3 :=
  fun i => match i.val with | 0 => a0 | 1 => a1 | _ => a2

def a2SeedB : A2Seed → Mat 3 2
  | .s0 => mkMat32 0 1 (-1) 0 0 (-1)
  | .s1 => mkMat32 0 (-1) 1 0 0 (-1)
  | .s2 => mkMat32 0 (-1) 1 0 (-1) 1
  | .s3 => mkMat32 0 1 (-1) 0 0 1
  | .s4 => mkMat32 0 1 (-1) 0 1 0
  | .s5 => mkMat32 0 (-1) 1 0 0 1
  | .s6 => mkMat32 0 (-1) 1 0 1 0
  | .s7 => mkMat32 0 1 (-1) 0 1 (-1)
  | .s8 => mkMat32 0 1 (-1) 0 (-1) 0
  | .s9 => mkMat32 0 (-1) 1 0 (-1) 0

def a2Step : A2Seed → Fin 2 → A2Seed
  | .s0, ⟨0, _⟩ => .s1 | .s0, ⟨1, _⟩ => .s2
  | .s1, ⟨0, _⟩ => .s0 | .s1, ⟨1, _⟩ => .s3
  | .s2, ⟨0, _⟩ => .s4 | .s2, ⟨1, _⟩ => .s0
  | .s3, ⟨0, _⟩ => .s5 | .s3, ⟨1, _⟩ => .s1
  | .s4, ⟨0, _⟩ => .s2 | .s4, ⟨1, _⟩ => .s6
  | .s5, ⟨0, _⟩ => .s3 | .s5, ⟨1, _⟩ => .s7
  | .s6, ⟨0, _⟩ => .s8 | .s6, ⟨1, _⟩ => .s4
  | .s7, ⟨0, _⟩ => .s9 | .s7, ⟨1, _⟩ => .s5
  | .s8, ⟨0, _⟩ => .s6 | .s8, ⟨1, _⟩ => .s9
  | .s9, ⟨0, _⟩ => .s7 | .s9, ⟨1, _⟩ => .s8

def a2ValidTriples : A2Seed → List (Int × Int × Int)
  | .s0 => [(-1, 0, 1), (-1, 1, 0), (0, -1, 1), (0, 0, 1), (0, 1, 0), (1, 0, 0)]
  | .s1 => [(-1, 0, 0), (0, -1, 1), (0, 0, 1), (0, 1, 0), (1, -1, 1), (1, 0, 0)]
  | .s2 => [(-1, 0, 1), (0, -1, 0), (0, 0, 1), (0, 1, 0), (1, -1, 0), (1, 0, 0)]
  | .s3 => [(-1, 0, 0), (-1, 1, 0), (0, -1, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)]
  | .s4 => [(-1, 0, 0), (-1, 1, 0), (0, -1, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)]
  | .s5 => [(-1, 0, 0), (0, -1, 0), (0, 0, 1), (0, 1, 0), (1, -1, 0), (1, 0, 0)]
  | .s6 => [(-1, 0, 0), (0, -1, 0), (0, 0, 1), (0, 1, 0), (1, -1, 0), (1, 0, 0)]
  | .s7 => [(-1, 0, 0), (-1, 1, 0), (0, -1, 1), (0, 0, 1), (0, 1, 0), (1, 0, 0)]
  | .s8 => [(-1, 0, 1), (-1, 1, 1), (0, -1, 0), (0, 0, 1), (0, 1, 0), (1, 0, 0)]
  | .s9 => [(-1, 0, 1), (0, -1, 1), (0, 0, 1), (0, 1, 0), (1, -1, 0), (1, 0, 0)]

def vec3ToTriple (v : Vec 3) : Int × Int × Int :=
  (v ⟨0, by omega⟩, v ⟨1, by omega⟩, v ⟨2, by omega⟩)

theorem a2SeedB_s0_eq : a2SeedB .s0 = typeII_A1_B 2 := by
  funext i j
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  match i, j with
  | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 0 | 2, 1 => rfl

theorem a2SeedB_mutate (s : A2Seed) (k : Fin 2) :
    mutateB (a2SeedB s) (by omega) k = a2SeedB (a2Step s k) := by
  funext i j
  rcases k with ⟨k, hk⟩; rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  cases s <;> match k, i, j with
  | 0, 0, 0 | 0, 0, 1 | 0, 1, 0 | 0, 1, 1 | 0, 2, 0 | 0, 2, 1
  | 1, 0, 0 | 1, 0, 1 | 1, 1, 0 | 1, 1, 1 | 1, 2, 0 | 1, 2, 1 => rfl

def phiTriple (s : A2Seed) (k : Fin 2) (t : Int × Int × Int) : Int × Int × Int :=
  vec3ToTriple (phiStep (a2SeedB s) (by omega) k (mkVec3 t.1 t.2.1 t.2.2))

theorem phiStep_triple_eq (s : A2Seed) (k : Fin 2) (v : Vec 3) :
    vec3ToTriple (phiStep (a2SeedB s) (by omega) k v) = phiTriple s k (vec3ToTriple v) := by
  have hmk : mkVec3 (vec3ToTriple v).1 (vec3ToTriple v).2.1 (vec3ToTriple v).2.2 = v := by
    funext i; rcases i with ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl
  simp only [phiTriple, hmk]

def allA2Seeds : List A2Seed := [.s0, .s1, .s2, .s3, .s4, .s5, .s6, .s7, .s8, .s9]

/-- Decidable check that for every seed s, mutation k, and valid triple t in a2Step s k,
    phiTriple (a2Step s k) k t is in a2ValidTriples s. -/
def checkA2Closure : Bool :=
  allA2Seeds.all fun s =>
    ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin 2)).all fun k =>
      (a2ValidTriples (a2Step s k)).all fun t =>
        (a2ValidTriples s).contains (phiTriple (a2Step s k) k t)

theorem checkA2Closure_true : checkA2Closure = true := by decide

theorem a2_phi_closed (s : A2Seed) (k : Fin 2) (v : Vec 3)
    (hv : vec3ToTriple v ∈ a2ValidTriples (a2Step s k)) :
    vec3ToTriple (phiStep (a2SeedB (a2Step s k)) (by omega) k v) ∈ a2ValidTriples s := by
  rw [phiStep_triple_eq]
  have hall := List.all_eq_true.mp checkA2Closure_true s (by cases s <;> decide)
  have hkmem : k ∈ ([⟨0, by omega⟩, ⟨1, by omega⟩] : List (Fin 2)) := by
    rcases k with ⟨k, hk⟩; match k with | 0 => simp | 1 => simp
  have hallk := List.all_eq_true.mp hall k hkmem
  have hmem := List.all_eq_true.mp hallk (vec3ToTriple v) hv
  exact List.contains_iff_mem.mp hmem

theorem a2_stdBasis_valid (s : A2Seed) (i : Fin 3) :
    vec3ToTriple (stdBasis i) ∈ a2ValidTriples s := by
  have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
    rcases i with ⟨i, hi⟩
    match i with
    | 0 => left; rfl
    | 1 => right; left; rfl
    | 2 => right; right; rfl
  rcases hi with rfl | rfl | rfl <;> cases s <;> decide

/-- Induction over ALL finite mutation sequences of arbitrary length in A_1 type (ii) level N = 2! -/
theorem a2_all_seqs_valid (seq : MutSeq 2) :
    ∀ (s : A2Seed) (i : Fin 3),
      vec3ToTriple (applyPhiBackward (a2SeedB s) (by omega) seq (stdBasis i)) ∈ a2ValidTriples s := by
  induction seq with
  | nil =>
    intro s i
    exact a2_stdBasis_valid s i
  | cons k ks ih =>
    intro s i
    simp only [applyPhiBackward]
    rw [a2SeedB_mutate s k]
    exact a2_phi_closed s k _ (ih (a2Step s k) i)

/-- Theorem 7 (Complete Negative Resolution of Fan Qin's Question 3.3.5 for Connected Dynkin Type A_2,
    Qin's Type (ii) A_1 Level N = 2 category C_2 for U_q(sl_2-hat)):
    1. (typeII_A1_Lambda 2, typeII_A1_B 2) is a compatible quantum seed pair with full-rank B0
       and connected non-zero skew-symmetric principal part of Dynkin type A_2.
    2. At t0, (≺_{t0}, D†(t0)) IS bounded from below.
    3. At t1 = μ_0(t0), BOTH (≺_{t1}, D†(t1)) AND (≺_{t1}, φ_{t1,t0}(D†(t0))) are NOT bounded from below. -/
theorem disproof_q335_A1_type_ii_N2 :
    IsFullRank (typeII_A1_B 2) ∧
    IsCompatiblePair (typeII_A1_Lambda 2) (typeII_A1_B 2) (by omega) ∧
    IsBoundedFromBelow (typeII_A1_B 2) (DomDegCone (typeII_A1_B 2) (by omega) []) ∧
    ¬ IsBoundedFromBelow (mutateB (typeII_A1_B 2) (by omega) ⟨0, by omega⟩)
        (DomDegCone (typeII_A1_B 2) (by omega) [⟨0, by omega⟩]) ∧
    ¬ IsBoundedFromBelow (mutateB (typeII_A1_B 2) (by omega) ⟨0, by omega⟩)
        (DomDegConePhi (typeII_A1_B 2) (by omega) [⟨0, by omega⟩]) := by
  refine ⟨typeII_A1_B_fullRank 2, typeII_A1_compatible 2, ?_, ?_, ?_⟩
  · -- Bounded from below at t0 via linear functional w = (1, 2, 3)
    let w : Vec 3 := mkVec3 1 2 3
    apply linear_functional_bounded_from_below (typeII_A1_B 2) (DomDegCone (typeII_A1_B 2) (by omega) []) w
    · apply dotProd_nonneg_of_inNatCone
      intro u hu
      rcases hu with ⟨seq', i, rfl⟩
      simp only [clusterVarDegInSeed, applyPhiForward, clusterVarDegInInit]
      rw [← a2SeedB_s0_eq]
      have hmem := a2_all_seqs_valid seq' .s0 i
      generalize hv : applyPhiBackward (a2SeedB .s0) (by omega) seq' (stdBasis i) = v at hmem ⊢
      have hdot : dotProd w v = 1 * (vec3ToTriple v).1 + 2 * (vec3ToTriple v).2.1 + 3 * (vec3ToTriple v).2.2 := by
        simp [dotProd, sumFin, w, mkVec3, vec3ToTriple]
      rw [hdot]
      simp only [a2ValidTriples, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h <;> rw [h] <;> decide
    · intro j
      have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
        rcases j with ⟨j, hj⟩; match j with | 0 => left; rfl | 1 => right; rfl
      rcases hj with rfl | rfl <;> decide
  · -- Unbounded at t1 = μ_0(t0) for DomDegCone
    have hfull1 : IsFullRank (mutateB (typeII_A1_B 2) (by omega) ⟨0, by omega⟩) := by
      intro v hv j
      have h0 := hv ⟨0, by omega⟩
      have h1 := hv ⟨1, by omega⟩
      simp [matVecMul, sumFin, mutateB, typeII_A1_B] at h0 h1
      have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
        rcases j with ⟨j, hj⟩; match j with | 0 => left; rfl | 1 => right; rfl
      rcases hj with rfl | rfl
      · exact h1
      · exact h0
    exact source_mutation_unbounded_cone (typeII_A1_B 2) (by omega) ⟨0, by omega⟩ hfull1 (by
      intro i
      have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
        rcases i with ⟨i, hi⟩; match i with | 0 => left; rfl | 1 => right; left; rfl | 2 => right; right; rfl
      rcases hi with rfl | rfl | rfl <;> decide)
  · -- Unbounded at t1 = μ_0(t0) for DomDegConePhi
    have hfull1 : IsFullRank (mutateB (typeII_A1_B 2) (by omega) ⟨0, by omega⟩) := by
      intro v hv j
      have h0 := hv ⟨0, by omega⟩
      have h1 := hv ⟨1, by omega⟩
      simp [matVecMul, sumFin, mutateB, typeII_A1_B] at h0 h1
      have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
        rcases j with ⟨j, hj⟩; match j with | 0 => left; rfl | 1 => right; rfl
      rcases hj with rfl | rfl
      · exact h1
      · exact h0
    exact source_mutation_unbounded_phi (typeII_A1_B 2) (by omega) ⟨0, by omega⟩ hfull1
      (by decide)
      (by intro i
          have hi : i = ⟨0, by omega⟩ ∨ i = ⟨1, by omega⟩ ∨ i = ⟨2, by omega⟩ := by
            rcases i with ⟨i, hi⟩; match i with | 0 => left; rfl | 1 => right; left; rfl | 2 => right; right; rfl
          rcases hi with rfl | rfl | rfl <;> decide)

/-! ### Theorem 8: Infinite Arbitrary-Rank Family (ALL n ≥ 1, m = 2n, B̃_0 = (0 ; -I_n)) -/

def zeroMat (n : Nat) : Mat n n := fun _ _ => 0

def flipProdB {n : Nat} (flip : Fin n → Bool) : Mat (n + n) n :=
  fun i j =>
    if i.val < n then 0
    else if i.val - n = j.val then (if flip j then 1 else -1)
    else 0

def toggleFlip {n : Nat} (flip : Fin n → Bool) (k : Fin n) : Fin n → Bool :=
  fun j => if j = k then !(flip j) else flip j

theorem flipProdB_false_eq (n : Nat) :
    flipProdB (fun _ : Fin n => false) = negPrinB (zeroMat n) := by
  funext i j
  simp only [flipProdB, negPrinB, zeroMat]
  split <;> simp

theorem flipProdB_mutate {n : Nat} (flip : Fin n → Bool) (k : Fin n) :
    mutateB (flipProdB flip) (Nat.le_add_right n n) k = flipProdB (toggleFlip flip k) := by
  funext i j
  simp only [mutateB, flipProdB, toggleFlip]
  by_cases hjk : j = k
  · subst hjk
    simp only [Or.inr trivial, ↓reduceIte]
    by_cases hi : i.val < n
    · simp [hi]
    · simp only [hi, ↓reduceIte]
      by_cases heq : i.val - n = j.val
      · simp only [heq, ↓reduceIte]
        cases flip j <;> rfl
      · simp [heq]
  · by_cases hik : i = ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right n n)⟩
    · subst hik
      simp [k.isLt, hjk]
    · simp only [hik, hjk, or_self, ↓reduceIte]
      have hkm_lt : k.val < n := k.isLt
      simp only [hkm_lt, ↓reduceIte]
      simp

/-- Invariant for rank-n product A_1^n: every frozen coordinate is ≥ 0,
    and at unflipped coordinates j, g_j + g_{n+j} ≥ 0. -/
def ValidProd {n : Nat} (flip : Fin n → Bool) (g : Vec (n + n)) : Prop :=
  ∀ j : Fin n,
    g ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ ≥ 0 ∧
    (flip j = false →
      g ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n n)⟩ +
      g ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ ≥ 0)

theorem prod_all_seqs_valid (n : Nat) (seq : MutSeq n) :
    ∀ (flip : Fin n → Bool) (i : Fin (n + n)),
      ValidProd flip (applyPhiBackward (flipProdB flip) (Nat.le_add_right n n) seq (stdBasis i)) := by
  induction seq with
  | nil =>
    intro flip i j
    simp only [applyPhiBackward, stdBasis]
    constructor
    · split <;> omega
    · intro _; split <;> split <;> omega
  | cons k ks ih =>
    intro flip i
    simp only [applyPhiBackward]
    rw [flipProdB_mutate flip k]
    have hprev := ih (toggleFlip flip k) i
    generalize hg : applyPhiBackward (flipProdB (toggleFlip flip k)) (Nat.le_add_right n n) ks (stdBasis i) = g at hprev ⊢
    intro j
    by_cases hjk : j = k
    · subst hjk
      have ⟨h1, h2⟩ := hprev j
      simp only [toggleFlip, ↓reduceIte] at h1 h2
      have hne_nj : (⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ : Fin (n + n)) ≠
                    ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n n)⟩ := by
        intro heq; have : n + j.val = j.val := congrArg Fin.val heq; omega
      have hnotlt : ¬ (n + j.val < n) := by omega
      have hsub : n + j.val - n = j.val := by omega
      cases hfl : flip j with
      | false =>
        simp only [hfl, Bool.not_false] at h2
        simp only [phiStep, flipProdB, toggleFlip, hfl, Bool.not_false, hne_nj, hnotlt, hsub, ↓reduceIte, posPart]
        constructor
        · by_cases hgk : g ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n n)⟩ ≥ 0
          · simp only [hgk, ↓reduceIte]; omega
          · simp only [hgk, ↓reduceIte, Int.mul_zero, Int.add_zero]; exact h1
        · intro _
          by_cases hgk : g ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n n)⟩ ≥ 0
          · simp only [hgk, ↓reduceIte]; omega
          · simp only [hgk, ↓reduceIte, Int.mul_zero, Int.add_zero]; omega
      | true =>
        simp only [hfl, Bool.not_true] at h2
        have h2' := h2 trivial
        simp only [phiStep, flipProdB, toggleFlip, hfl, Bool.not_true, Bool.false_eq_true, hne_nj, hnotlt, hsub, ↓reduceIte, posPart]
        have hneg_not : ¬ ((-1 : Int) ≥ 0) := by omega
        simp only [hneg_not, ↓reduceIte]
        constructor
        · by_cases hgk : - g ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n n)⟩ ≥ 0
          · simp only [hgk, ↓reduceIte]; omega
          · simp only [hgk, ↓reduceIte, Int.mul_zero, Int.add_zero]; exact h1
        · intro hfalse; cases hfalse
    · have ⟨h1, h2⟩ := hprev j
      simp only [toggleFlip, hjk, ↓reduceIte] at h1 h2
      have hne1 : (⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ : Fin (n + n)) ≠
                  ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right n n)⟩ := by
        intro heq; have : n + j.val = k.val := congrArg Fin.val heq; have := k.isLt; omega
      have hne2 : (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right n n)⟩ : Fin (n + n)) ≠
                  ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right n n)⟩ := by
        intro heq; apply hjk; exact Fin.ext (by have := congrArg Fin.val heq; exact this)
      have hnotlt : ¬ (n + j.val < n) := by omega
      have hne_sub : n + j.val - n ≠ k.val := by
        intro heq; apply hjk; exact Fin.ext (by omega)
      have hlt_j : j.val < n := j.isLt
      simp only [phiStep, flipProdB, hne1, hne2, hnotlt, hne_sub, hlt_j, ↓reduceIte, Int.zero_mul, Int.add_zero]
      exact ⟨h1, h2⟩

/-- Theorem 8 (Complete Negative Resolution of Fan Qin's Question 3.3.5 for ALL Ranks n ≥ 1):
    For EVERY n ≥ 1, take m = 2n, B̃_0 = (0 ; -I_n), Λ_0 = (0, I_n ; -I_n, 0):
    1. (Λ_0, B̃_0) is a compatible quantum seed pair with full-rank B̃_0.
    2. At t0, (≺_{t0}, D†(t0)) IS bounded from below.
    3. For EVERY mutable direction k ∈ Fin n, at t1 = μ_k(t0),
       BOTH (≺_{t1}, D†(t1)) AND (≺_{t1}, φ_{t1,t0}(D†(t0))) are NOT bounded from below. -/
theorem disproof_q335_rank_n_product (n : Nat) :
    let B0 := negPrinB (zeroMat n)
    let Λ0 := negPrinLambda (zeroMat n) (fun _ => 1)
    IsFullRank B0 ∧
    IsCompatiblePair Λ0 B0 (Nat.le_add_right n n) ∧
    IsBoundedFromBelow B0 (DomDegCone B0 (Nat.le_add_right n n) []) ∧
    ∀ k : Fin n,
      ¬ IsBoundedFromBelow (mutateB B0 (Nat.le_add_right n n) k)
          (DomDegCone B0 (Nat.le_add_right n n) [k]) ∧
      ¬ IsBoundedFromBelow (mutateB B0 (Nat.le_add_right n n) k)
          (DomDegConePhi B0 (Nat.le_add_right n n) [k]) := by
  intro B0 Λ0
  refine ⟨negPrinB_fullRank (zeroMat n), ?_, ?_, ?_⟩
  · exact negPrin_compatible (zeroMat n) (fun _ => 1) (fun _ => by omega) (fun _ _ => by simp [zeroMat])
  · -- Bounded from below at t0 via w = (0, ..., 0, 1, ..., 1)
    let w : Vec (n + n) := fun i => if i.val < n then 0 else 1
    apply linear_functional_bounded_from_below B0 (DomDegCone B0 (Nat.le_add_right n n) []) w
    · apply dotProd_nonneg_of_inNatCone
      intro u hu
      rcases hu with ⟨seq', i, rfl⟩
      simp only [clusterVarDegInSeed, applyPhiForward, clusterVarDegInInit, B0]
      rw [← flipProdB_false_eq n]
      have hinv := prod_all_seqs_valid n seq' (fun _ => false) i
      simp only [dotProd]
      rw [sumFin_add_split n n]
      have htop : sumFin n (fun r : Fin n =>
          w ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n n)⟩ *
          applyPhiBackward (flipProdB (fun _ => false)) (Nat.le_add_right n n) seq' (stdBasis i)
            ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n n)⟩) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro r; simp [w, r.isLt]
      rw [htop, Int.zero_add]
      have hbot : sumFin n (fun r : Fin n => (0 : Int)) ≤
          sumFin n (fun r : Fin n =>
            w ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ *
            applyPhiBackward (flipProdB (fun _ => false)) (Nat.le_add_right n n) seq' (stdBasis i)
              ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩) := by
        apply sumFin_le_sumFin
        intro r
        have hnotlt : ¬ (n + r.val < n) := by omega
        simp only [w, hnotlt, ↓reduceIte, Int.one_mul]
        exact (hinv r).1
      rw [sumFin_zero] at hbot
      exact hbot
    · intro j
      rw [sumFin_add_split n n]
      have htop : sumFin n (fun r : Fin n =>
          w ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n n)⟩ *
          B0 ⟨r.val, Nat.lt_of_lt_of_le r.isLt (Nat.le_add_right n n)⟩ j) = 0 := by
        rw [sumFin_congr (g := fun _ => 0)]
        · exact sumFin_zero n
        · intro r; simp [w, r.isLt]
      have hbot : sumFin n (fun r : Fin n =>
          w ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ *
          B0 ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ j) = -1 := by
        have hterm : ∀ r : Fin n,
            w ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ *
            B0 ⟨n + r.val, Nat.add_lt_add_left r.isLt n⟩ j =
            if r = j then -1 else 0 := by
          intro r
          have hnotlt : ¬ (n + r.val < n) := by omega
          simp only [w, B0, negPrinB, hnotlt, ↓reduceIte, ↓reduceDIte, Int.one_mul]
          by_cases hrj : r = j
          · subst hrj
            have hsub : n + r.val - n = r.val := by omega
            simp [hsub]
          · have : r.val ≠ j.val := fun heq => hrj (Fin.ext heq)
            simp [hrj, this]
        rw [sumFin_congr hterm, sumFin_single n j (-1)]
      rw [htop, hbot]; omega
  · intro k
    have hfull1 : IsFullRank (mutateB B0 (Nat.le_add_right n n) k) := by
      intro v hv j
      have hrow := hv ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩
      simp only [matVecMul, B0] at hrow
      rw [← flipProdB_false_eq n, flipProdB_mutate] at hrow
      have hterm : ∀ r : Fin n,
          flipProdB (toggleFlip (fun _ => false) k) ⟨n + j.val, Nat.add_lt_add_left j.isLt n⟩ r * v r =
          if r = j then (if toggleFlip (fun _ => false) k j then 1 else -1) * v j else 0 := by
        intro r
        have hnotlt : ¬ (n + j.val < n) := by omega
        simp only [flipProdB, hnotlt, ↓reduceIte]
        by_cases hrj : r = j
        · subst hrj
          have hsub : n + r.val - n = r.val := by omega
          simp [hsub]
        · have : j.val ≠ r.val := fun heq => hrj (Fin.ext heq.symm)
          simp [hrj, this]
      rw [sumFin_congr hterm, sumFin_single n j] at hrow
      cases htf : toggleFlip (fun _ => false) k j <;> rw [htf] at hrow <;> simp at hrow <;> omega
    have hcol_np : ∀ i : Fin (n + n), B0 i k ≤ 0 := by
      intro i
      simp only [B0, negPrinB, zeroMat]
      split
      · omega
      · split <;> omega
    have hdiag : B0 ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right n n)⟩ k = 0 := by
      simp [B0, negPrinB, zeroMat, k.isLt]
    exact ⟨source_mutation_unbounded_cone B0 (Nat.le_add_right n n) k hfull1 hcol_np,
           source_mutation_unbounded_phi B0 (Nat.le_add_right n n) k hfull1 hdiag hcol_np⟩

end QinQ335

#print axioms QinQ335.sink_column_unbounded
#print axioms QinQ335.source_mutation_unbounded_cone
#print axioms QinQ335.source_mutation_unbounded_phi
#print axioms QinQ335.linear_functional_bounded_from_below
#print axioms QinQ335.negPrin_compatible
#print axioms QinQ335.typeII_A1_compatible
#print axioms QinQ335.disproof_q335_A1_multiplicity
#print axioms QinQ335.disproof_q335_A1_type_ii_N2
#print axioms QinQ335.disproof_q335_rank_n_product



