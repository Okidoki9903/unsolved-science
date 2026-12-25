/-
  Resolution of Section 8, Question 8.5 (t = 4) of
  J. Freixas, M. Freixas, and S. Kurz,
  "Characterization of threshold functions: state of the art, some new contributions and open problems"
  (arXiv:1603.00329v2).

  Main Result:
  For every integer k >= 2, there exists an explicit complete simple game G_k
  with exactly t = 4 equivalence classes of voters (N_0 > N_1 > N_2 > N_3)
  that is k-trade robust and not (k + 1)-trade robust (hence not weighted).

  Standalone pure Lean 4 (Init-only, zero external imports, zero custom axioms).
-/

namespace ThresholdFunctionsQ85T4

/-! ## Section 1: Finite Sums, Counts, and Double-Counting Helpers -/

def finSum : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def countTrue (n : Nat) (f : Fin n → Bool) : Nat :=
  finSum n (fun i => if f i then 1 else 0)

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSum, ih]

theorem finSum_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_add (n : Nat) (f g : Fin n → Nat) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem finSum_mul_left (n : Nat) (c : Nat) (f : Fin n → Nat) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc), Nat.mul_add]

theorem finSum_const (n : Nat) (c : Nat) :
    finSum n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum, ih, Nat.succ_mul]

theorem finSum_le_finSum {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact Nat.add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_eq_imp_all_eq {n : Nat} {f g : Fin n → Nat}
    (hle : ∀ i, f i ≤ g i) (heq : finSum n f = finSum n g) :
    ∀ i, f i = g i := by
  induction n with
  | zero =>
    intro i
    exact Fin.elim0 i
  | succ n ih =>
    simp only [finSum] at heq
    have h1 : finSum n (fun i => f i.castSucc) ≤ finSum n (fun i => g i.castSucc) :=
      finSum_le_finSum (fun i => hle i.castSucc)
    have h2 : f ⟨n, Nat.lt_succ_self n⟩ ≤ g ⟨n, Nat.lt_succ_self n⟩ :=
      hle ⟨n, Nat.lt_succ_self n⟩
    have h1eq : finSum n (fun i => f i.castSucc) = finSum n (fun i => g i.castSucc) := by omega
    have h2eq : f ⟨n, Nat.lt_succ_self n⟩ = g ⟨n, Nat.lt_succ_self n⟩ := by omega
    intro i
    by_cases hi : i.val < n
    · exact ih (fun k => hle k.castSucc) h1eq ⟨i.val, hi⟩
    · have hval : i.val = n := by omega
      have : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hval
      rw [this]
      exact h2eq

theorem finSum_swap (m n : Nat) (f : Fin m → Fin n → Nat) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    symm
    exact finSum_zero n
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← finSum_add n]

theorem finSum_indicator_eq {n : Nat} (p : Fin n) (c : Nat) :
    finSum n (fun i => if i = p then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ n ih =>
    simp only [finSum]
    by_cases hp : p.val < n
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ p := by
        intro h
        have := congrArg Fin.val h
        simp at this
        omega
      simp only [hne, ↓reduceIte, Nat.add_zero]
      have hcongr : ∀ i : Fin n,
          (if i.castSucc = p then c else 0) = (if i = ⟨p.val, hp⟩ then c else 0) := by
        intro i
        by_cases h : i.val = p.val
        · have h1 : i.castSucc = p := Fin.ext h
          have h2 : i = ⟨p.val, hp⟩ := Fin.ext h
          simp [h2]
        · have h1 : i.castSucc ≠ p := fun he => h (congrArg Fin.val he)
          have h2 : i ≠ ⟨p.val, hp⟩ := fun he => h (congrArg Fin.val he)
          simp [h1, h2]
      rw [finSum_congr hcongr]
      exact ih ⟨p.val, hp⟩
    · have hval : p.val = n := by omega
      have hp_eq : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = p := Fin.ext hval.symm
      simp only [hp_eq, ↓reduceIte]
      have hzero : ∀ i : Fin n, (if i.castSucc = p then c else 0) = 0 := by
        intro i
        have hne : i.castSucc ≠ p := by
          intro h
          have := congrArg Fin.val h
          simp [Fin.castSucc] at this
          omega
        simp [hne]
      rw [finSum_congr hzero, finSum_zero, Nat.zero_add]

theorem finSum_update_add {n : Nat} (f : Fin n → Nat) (p : Fin n) (d : Nat) :
    finSum n (fun i => if i = p then f i + d else f i) = finSum n f + d := by
  have h : ∀ i : Fin n,
      (if i = p then f i + d else f i) = f i + (if i = p then d else 0) := by
    intro i
    by_cases hi : i = p <;> simp [hi]
  rw [finSum_congr h, finSum_add, finSum_indicator_eq]

theorem countTrue_le (n : Nat) (f : Fin n → Bool) : countTrue n f ≤ n := by
  unfold countTrue
  have h : finSum n (fun i => if f i then 1 else 0) ≤ finSum n (fun _ => 1) :=
    finSum_le_finSum (fun i => by cases f i <;> decide)
  rw [finSum_const, Nat.mul_one] at h
  exact h

theorem countTrue_all_true (n : Nat) : countTrue n (fun _ => true) = n := by
  unfold countTrue
  simp only [ite_true]
  rw [finSum_const, Nat.mul_one]

theorem countTrue_all_false (n : Nat) : countTrue n (fun _ => false) = 0 := by
  unfold countTrue
  exact finSum_zero n

theorem countTrue_lt (n k : Nat) (hk : k ≤ n) :
    countTrue n (fun i => decide (i.val < k)) = k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this
    rfl
  | succ n ih =>
    unfold countTrue
    simp only [finSum]
    by_cases hkn : k ≤ n
    · have hnot : ¬ (n < k) := by omega
      simp only [decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ih k hkn
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      have hlt : n < n + 1 := Nat.lt_succ_self n
      simp only [decide_eq_true hlt, ↓reduceIte]
      have hcongr : ∀ i : Fin n,
          (if decide (i.castSucc.val < n + 1) = true then 1 else 0) =
          (if decide (i.val < n) = true then 1 else 0) := by
        intro i
        have h1 : i.val < n := i.isLt
        have h2 : i.val < n + 1 := by omega
        simp [Fin.castSucc, h1, h2]
      rw [finSum_congr hcongr]
      have := ih n (Nat.le_refl n)
      unfold countTrue at this
      rw [this]

theorem countTrue_single {n : Nat} (p : Fin n) :
    countTrue n (fun i => decide (i = p)) = 1 := by
  unfold countTrue
  have h : ∀ i : Fin n, (if decide (i = p) = true then 1 else 0) = (if i = p then 1 else 0) := by
    intro i
    by_cases hi : i = p <;> simp [hi]
  rw [finSum_congr h]
  exact finSum_indicator_eq p 1

theorem countTrue_val_eq (n k : Nat) (hk : k < n) :
    countTrue n (fun i => decide (i.val = k)) = 1 := by
  have h : ∀ i : Fin n,
      (if decide (i.val = k) = true then 1 else 0) =
      (if decide (i = ⟨k, hk⟩) = true then 1 else 0) := by
    intro i
    by_cases hi : i.val = k
    · have heq : i = ⟨k, hk⟩ := Fin.ext hi
      simp [heq]
    · have hne : i ≠ ⟨k, hk⟩ := fun h => hi (congrArg Fin.val h)
      simp [hi, hne]
  unfold countTrue
  rw [finSum_congr h]
  exact countTrue_single ⟨k, hk⟩

theorem countTrue_val_ne (n k : Nat) (hk : k < n) :
    countTrue n (fun i => decide (i.val ≠ k)) = n - 1 := by
  have hsum : countTrue n (fun i => decide (i.val ≠ k)) +
              countTrue n (fun i => decide (i.val = k)) = n := by
    unfold countTrue
    rw [← finSum_add]
    have h1 : ∀ i : Fin n,
        (if decide (i.val ≠ k) = true then 1 else 0) +
        (if decide (i.val = k) = true then 1 else 0) = 1 := by
      intro i
      by_cases hi : i.val = k <;> simp [hi]
    rw [finSum_congr h1, finSum_const, Nat.mul_one]
  rw [countTrue_val_eq n k hk] at hsum
  omega

/-! ## Section 2: Simple Games, Desirability, Completeness, Voter Types, and k-Trade Robustness -/

abbrev Coalition (N : Nat) := Fin N → Bool

def insertPlayer {N : Nat} (S : Coalition N) (p : Fin N) : Coalition N :=
  fun x => if x = p then true else S x

def erasePlayer {N : Nat} (S : Coalition N) (p : Fin N) : Coalition N :=
  fun x => if x = p then false else S x

structure SimpleGame (N : Nat) where
  W : Coalition N → Prop
  empty_losing : ¬ W (fun _ => false)
  grand_winning : W (fun _ => true)
  monotone : ∀ S T : Coalition N, (∀ p, S p = true → T p = true) → W S → W T

def desirable {N : Nat} (G : SimpleGame N) (a b : Fin N) : Prop :=
  ∀ S : Coalition N, S a = false → S b = false → G.W (insertPlayer S b) → G.W (insertPlayer S a)

def strictDesirable {N : Nat} (G : SimpleGame N) (a b : Fin N) : Prop :=
  desirable G a b ∧ ¬ desirable G b a

def equivDesirable {N : Nat} (G : SimpleGame N) (a b : Fin N) : Prop :=
  desirable G a b ∧ desirable G b a

def isComplete {N : Nat} (G : SimpleGame N) : Prop :=
  ∀ a b : Fin N, desirable G a b ∨ desirable G b a

/-- Desirability is transitive in every simple game. -/
theorem desirable_trans {N : Nat} (G : SimpleGame N) {a b c : Fin N}
    (hab : desirable G a b) (hbc : desirable G b c) : desirable G a c := by
  intro S ha hc hWc
  by_cases hac : a = c
  · subst hac; exact hWc
  · by_cases hba : b = a
    · subst hba; exact hbc S ha hc hWc
    · by_cases hbc_eq : b = c
      · subst hbc_eq; exact hab S ha hc hWc
      · by_cases hSb : S b = false
        · exact hab S ha hSb (hbc S hSb hc hWc)
        · have hSb_t : S b = true := by cases h : S b <;> simp_all
          let S' := erasePlayer S b
          have hS'a : S' a = false := by unfold S' erasePlayer; simp [Ne.symm hba, ha]
          have hS'b : S' b = false := by unfold S' erasePlayer; simp
          have hS'c : S' c = false := by unfold S' erasePlayer; simp [Ne.symm hbc_eq, hc]
          let T1 := insertPlayer S' c
          have hT1a : T1 a = false := by unfold T1 insertPlayer; simp [hac, hS'a]
          have hT1b : T1 b = false := by unfold T1 insertPlayer; simp [hbc_eq, hS'b]
          have hEq1 : insertPlayer T1 b = insertPlayer S c := by
            funext x
            unfold T1 insertPlayer S' erasePlayer
            by_cases hxb : x = b
            · subst hxb; simp [hbc_eq, hSb_t]
            · by_cases hxc : x = c <;> simp [hxb, hxc]
          have hWT1a : G.W (insertPlayer T1 a) := by
            apply hab T1 hT1a hT1b
            rw [hEq1]
            exact hWc
          let T2 := insertPlayer S' a
          have hT2b : T2 b = false := by unfold T2 insertPlayer; simp [hba, hS'b]
          have hT2c : T2 c = false := by unfold T2 insertPlayer; simp [Ne.symm hac, hS'c]
          have hEq2 : insertPlayer T2 c = insertPlayer T1 a := by
            funext x
            unfold T2 T1 insertPlayer
            by_cases hxc : x = c <;> by_cases hxa : x = a <;> simp [hxc, hxa]
          have hEq3 : insertPlayer T2 b = insertPlayer S a := by
            funext x
            unfold T2 insertPlayer S' erasePlayer
            by_cases hxb : x = b
            · subst hxb; simp [hba, hSb_t]
            · by_cases hxa : x = a <;> simp [hxb, hxa]
          rw [← hEq3]
          apply hbc T2 hT2b hT2c
          rw [hEq2]
          exact hWT1a

/-- Exact t equivalence classes of voters ordered strictly by desirability: N_0 > N_1 > ... > N_{t-1}. -/
def hasExactVoterTypes {N : Nat} (G : SimpleGame N) (t : Nat) : Prop :=
  ∃ cls : Fin N → Fin t,
    (∀ c : Fin t, ∃ p : Fin N, cls p = c) ∧
    (∀ a b : Fin N, cls a = cls b ↔ equivDesirable G a b) ∧
    (∀ a b : Fin N, cls a < cls b ↔ strictDesirable G a b)

/-- A coalition-level trading transform of length j: every player appears the same number of times
    in X_0, ..., X_{j-1} as in Y_0, ..., Y_{j-1}. -/
def isTradingTransform {N : Nat} (j : Nat) (X Y : Fin j → Coalition N) : Prop :=
  ∀ p : Fin N, countTrue j (fun i => X i p) = countTrue j (fun i => Y i p)

/-- Existence of a coalition-level j-trade turning j winning coalitions into j losing coalitions. -/
def hasTradeOfLength {N : Nat} (G : SimpleGame N) (j : Nat) : Prop :=
  ∃ X Y : Fin j → Coalition N,
    isTradingTransform j X Y ∧ (∀ i, G.W (X i)) ∧ (∀ i, ¬ G.W (Y i))

/-- A simple game is k-trade robust if no trading transform of length 1 <= j <= k converts
    j winning coalitions into j losing coalitions. -/
def isKTradeRobust {N : Nat} (G : SimpleGame N) (k : Nat) : Prop :=
  ∀ j : Nat, 1 ≤ j → j ≤ k → ¬ hasTradeOfLength G j

/-- Integer-weighted (equivalently, rational-weighted) simple game. -/
def isIntWeighted {N : Nat} (G : SimpleGame N) : Prop :=
  ∃ (w : Fin N → Nat) (q : Nat),
    ∀ S : Coalition N, G.W S ↔ finSum N (fun p => if S p then w p else 0) ≥ q

/-- Any j-trade (j >= 1) refutes weightedness. -/
theorem not_weighted_of_trade {N : Nat} (G : SimpleGame N) (j : Nat) (hj : 1 ≤ j)
    (ht : hasTradeOfLength G j) : ¬ isIntWeighted G := by
  intro ⟨w, q, hrep⟩
  rcases ht with ⟨X, Y, htr, hW, hL⟩
  have hsumX : finSum j (fun i => finSum N (fun p => if X i p then w p else 0)) ≥ j * q := by
    have hle : ∀ i : Fin j, q ≤ finSum N (fun p => if X i p then w p else 0) :=
      fun i => (hrep (X i)).mp (hW i)
    have := finSum_le_finSum hle
    rw [finSum_const] at this
    exact this
  have hsumY : finSum j (fun i => finSum N (fun p => if Y i p then w p else 0)) + j ≤ j * q := by
    have hlt : ∀ i : Fin j, finSum N (fun p => if Y i p then w p else 0) + 1 ≤ q := by
      intro i
      have hnot : ¬ (finSum N (fun p => if Y i p then w p else 0) ≥ q) :=
        fun h => hL i ((hrep (Y i)).mpr h)
      omega
    have := finSum_le_finSum hlt
    rw [finSum_add, finSum_const, finSum_const, Nat.mul_one] at this
    exact this
  have heq : finSum j (fun i => finSum N (fun p => if X i p then w p else 0)) =
             finSum j (fun i => finSum N (fun p => if Y i p then w p else 0)) := by
    rw [finSum_swap j N (fun i p => if X i p then w p else 0),
        finSum_swap j N (fun i p => if Y i p then w p else 0)]
    apply finSum_congr
    intro p
    have hx : finSum j (fun i => if X i p then w p else 0) =
              w p * countTrue j (fun i => X i p) := by
      unfold countTrue
      rw [← finSum_mul_left]
      apply finSum_congr
      intro i
      cases h : X i p <;> simp [h]
    have hy : finSum j (fun i => if Y i p then w p else 0) =
              w p * countTrue j (fun i => Y i p) := by
      unfold countTrue
      rw [← finSum_mul_left]
      apply finSum_congr
      intro i
      cases h : Y i p <;> simp [h]
    rw [hx, hy, htr p]
  omega

/-! ## Section 3: Generic 4-Class Hyperplane Game Framework -/

structure FourClassParams where
  n1 : Nat
  n2 : Nat
  n3 : Nat
  n4 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  w4 : Nat
  q : Nat
  onB : Nat × Nat × Nat × Nat → Prop
  hn1 : 0 < n1
  hn2 : 0 < n2
  hn3 : 0 < n3
  hn4 : 0 < n4
  hw4 : 0 < w4
  hw34 : w4 < w3
  hw23 : w3 < w2
  hw12 : w2 < w1
  hq : 0 < q
  honB_eq : ∀ x, onB x → w1 * x.1 + w2 * x.2.1 + w3 * x.2.2.1 + w4 * x.2.2.2 = q
  hgrand : q < w1 * n1 + w2 * n2 + w3 * n3 + w4 * n4

def FourClassParams.N (P : FourClassParams) : Nat := P.n1 + P.n2 + P.n3 + P.n4

def FourClassParams.classOf (P : FourClassParams) (p : Fin P.N) : Fin 4 :=
  if p.val < P.n1 then ⟨0, by decide⟩
  else if p.val < P.n1 + P.n2 then ⟨1, by decide⟩
  else if p.val < P.n1 + P.n2 + P.n3 then ⟨2, by decide⟩
  else ⟨3, by decide⟩

def FourClassParams.c1 (P : FourClassParams) (S : Coalition P.N) : Nat :=
  countTrue P.n1 (fun i => S ⟨i.val, by unfold FourClassParams.N; omega⟩)

def FourClassParams.c2 (P : FourClassParams) (S : Coalition P.N) : Nat :=
  countTrue P.n2 (fun i => S ⟨P.n1 + i.val, by unfold FourClassParams.N; omega⟩)

def FourClassParams.c3 (P : FourClassParams) (S : Coalition P.N) : Nat :=
  countTrue P.n3 (fun i => S ⟨P.n1 + P.n2 + i.val, by unfold FourClassParams.N; omega⟩)

def FourClassParams.c4 (P : FourClassParams) (S : Coalition P.N) : Nat :=
  countTrue P.n4 (fun i => S ⟨P.n1 + P.n2 + P.n3 + i.val, by unfold FourClassParams.N; omega⟩)

def FourClassParams.typeVec (P : FourClassParams) (S : Coalition P.N) : Nat × Nat × Nat × Nat :=
  (P.c1 S, P.c2 S, P.c3 S, P.c4 S)

def FourClassParams.weightOf (P : FourClassParams) (x : Nat × Nat × Nat × Nat) : Nat :=
  P.w1 * x.1 + P.w2 * x.2.1 + P.w3 * x.2.2.1 + P.w4 * x.2.2.2

def FourClassParams.W (P : FourClassParams) (S : Coalition P.N) : Prop :=
  P.weightOf (P.typeVec S) > P.q ∨ P.onB (P.typeVec S)

theorem FourClassParams.typeVec_bounds (P : FourClassParams) (S : Coalition P.N) :
    P.c1 S ≤ P.n1 ∧ P.c2 S ≤ P.n2 ∧ P.c3 S ≤ P.n3 ∧ P.c4 S ≤ P.n4 :=
  ⟨countTrue_le _ _, countTrue_le _ _, countTrue_le _ _, countTrue_le _ _⟩

theorem FourClassParams.c1_le (P : FourClassParams) {S T : Coalition P.N}
    (h : ∀ p, S p = true → T p = true) : P.c1 S ≤ P.c1 T := by
  unfold FourClassParams.c1 countTrue
  apply finSum_le_finSum; intro i
  cases hS : S ⟨i.val, by unfold FourClassParams.N; omega⟩
  · simp [hS]
  · have hT := h _ hS; simp [hS, hT]

theorem FourClassParams.c2_le (P : FourClassParams) {S T : Coalition P.N}
    (h : ∀ p, S p = true → T p = true) : P.c2 S ≤ P.c2 T := by
  unfold FourClassParams.c2 countTrue
  apply finSum_le_finSum; intro i
  cases hS : S ⟨P.n1 + i.val, by unfold FourClassParams.N; omega⟩
  · simp [hS]
  · have hT := h _ hS; simp [hS, hT]

theorem FourClassParams.c3_le (P : FourClassParams) {S T : Coalition P.N}
    (h : ∀ p, S p = true → T p = true) : P.c3 S ≤ P.c3 T := by
  unfold FourClassParams.c3 countTrue
  apply finSum_le_finSum; intro i
  cases hS : S ⟨P.n1 + P.n2 + i.val, by unfold FourClassParams.N; omega⟩
  · simp [hS]
  · have hT := h _ hS; simp [hS, hT]

theorem FourClassParams.c4_le (P : FourClassParams) {S T : Coalition P.N}
    (h : ∀ p, S p = true → T p = true) : P.c4 S ≤ P.c4 T := by
  unfold FourClassParams.c4 countTrue
  apply finSum_le_finSum; intro i
  cases hS : S ⟨P.n1 + P.n2 + P.n3 + i.val, by unfold FourClassParams.N; omega⟩
  · simp [hS]
  · have hT := h _ hS; simp [hS, hT]

theorem FourClassParams.weight_ge_q_of_W (P : FourClassParams) {S : Coalition P.N}
    (hW : P.W S) : P.weightOf (P.typeVec S) ≥ P.q := by
  rcases hW with hgt | hb
  · omega
  · have := P.honB_eq _ hb
    unfold FourClassParams.weightOf
    omega

theorem FourClassParams.weight_le_q_of_not_W (P : FourClassParams) {S : Coalition P.N}
    (hL : ¬ P.W S) : P.weightOf (P.typeVec S) ≤ P.q := by
  by_cases h : P.weightOf (P.typeVec S) > P.q
  · exact False.elim (hL (Or.inl h))
  · omega

theorem FourClassParams.monotone (P : FourClassParams) (S T : Coalition P.N)
    (hsub : ∀ p, S p = true → T p = true) (hW : P.W S) : P.W T := by
  have h1 := P.c1_le hsub
  have h2 := P.c2_le hsub
  have h3 := P.c3_le hsub
  have h4 := P.c4_le hsub
  by_cases heq : P.c1 S = P.c1 T ∧ P.c2 S = P.c2 T ∧ P.c3 S = P.c3 T ∧ P.c4 S = P.c4 T
  · have htv : P.typeVec T = P.typeVec S := by
      unfold FourClassParams.typeVec
      rcases heq with ⟨e1, e2, e3, e4⟩
      rw [e1, e2, e3, e4]
    unfold FourClassParams.W
    rw [htv]
    exact hW
  · left
    have hws : P.weightOf (P.typeVec S) ≥ P.q := P.weight_ge_q_of_W hW
    unfold FourClassParams.weightOf FourClassParams.typeVec at hws ⊢
    dsimp only at hws ⊢
    have hw1 : 0 < P.w1 := by have := P.hw4; have := P.hw34; have := P.hw23; have := P.hw12; omega
    have hw2 : 0 < P.w2 := by have := P.hw4; have := P.hw34; have := P.hw23; omega
    have hw3 : 0 < P.w3 := by have := P.hw4; have := P.hw34; omega
    have hw4 : 0 < P.w4 := P.hw4
    have hm1 : P.w1 * P.c1 S ≤ P.w1 * P.c1 T := Nat.mul_le_mul_left _ h1
    have hm2 : P.w2 * P.c2 S ≤ P.w2 * P.c2 T := Nat.mul_le_mul_left _ h2
    have hm3 : P.w3 * P.c3 S ≤ P.w3 * P.c3 T := Nat.mul_le_mul_left _ h3
    have hm4 : P.w4 * P.c4 S ≤ P.w4 * P.c4 T := Nat.mul_le_mul_left _ h4
    by_cases d1 : P.c1 S < P.c1 T
    · have hlt1 : P.w1 * P.c1 S < P.w1 * P.c1 T := Nat.mul_lt_mul_of_pos_left d1 hw1
      omega
    · by_cases d2 : P.c2 S < P.c2 T
      · have hlt2 : P.w2 * P.c2 S < P.w2 * P.c2 T := Nat.mul_lt_mul_of_pos_left d2 hw2
        omega
      · by_cases d3 : P.c3 S < P.c3 T
        · have hlt3 : P.w3 * P.c3 S < P.w3 * P.c3 T := Nat.mul_lt_mul_of_pos_left d3 hw3
          omega
        · have d4 : P.c4 S < P.c4 T := by omega
          have hlt4 : P.w4 * P.c4 S < P.w4 * P.c4 T := Nat.mul_lt_mul_of_pos_left d4 hw4
          omega

def FourClassParams.toSimpleGame (P : FourClassParams) : SimpleGame P.N where
  W := P.W
  empty_losing := by
    intro h
    have hge := P.weight_ge_q_of_W h
    unfold FourClassParams.weightOf FourClassParams.typeVec
      FourClassParams.c1 FourClassParams.c2 FourClassParams.c3 FourClassParams.c4 at hge
    simp only [countTrue_all_false, Nat.mul_zero, Nat.add_zero] at hge
    have := P.hq
    omega
  grand_winning := by
    left
    unfold FourClassParams.weightOf FourClassParams.typeVec
      FourClassParams.c1 FourClassParams.c2 FourClassParams.c3 FourClassParams.c4
    simp only [countTrue_all_true]
    exact P.hgrand
  monotone := P.monotone

theorem FourClassParams.typeVec_insert_c0 (P : FourClassParams) (S : Coalition P.N)
    (p : Fin P.N) (hS : S p = false) (hp : p.val < P.n1) :
    P.typeVec (insertPlayer S p) = (P.c1 S + 1, P.c2 S, P.c3 S, P.c4 S) := by
  unfold FourClassParams.typeVec
  have h1 : P.c1 (insertPlayer S p) = P.c1 S + 1 := by
    unfold FourClassParams.c1 countTrue insertPlayer
    let p0 : Fin P.n1 := ⟨p.val, hp⟩
    have hc : ∀ i : Fin P.n1,
        (if (if (⟨i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) = p then true
             else S ⟨i.val, by unfold FourClassParams.N; omega⟩) = true then 1 else 0) =
        (if i = p0 then (if S ⟨i.val, by unfold FourClassParams.N; omega⟩ = true then 1 else 0) + 1
         else (if S ⟨i.val, by unfold FourClassParams.N; omega⟩ = true then 1 else 0)) := by
      intro i
      by_cases hi : i = p0
      · subst hi
        have hpeq : (⟨p0.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) = p := Fin.ext rfl
        simp [hpeq, hS]
      · have hpne : (⟨i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
          intro h; apply hi; have hv := congrArg Fin.val h; exact Fin.ext hv
        simp [hi, hpne]
    rw [finSum_congr hc, finSum_update_add]
  have h2 : P.c2 (insertPlayer S p) = P.c2 S := by
    unfold FourClassParams.c2 countTrue insertPlayer
    apply finSum_congr; intro i
    have hne : (⟨P.n1 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  have h3 : P.c3 (insertPlayer S p) = P.c3 S := by
    unfold FourClassParams.c3 countTrue insertPlayer
    apply finSum_congr; intro i
    have hne : (⟨P.n1 + P.n2 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  have h4 : P.c4 (insertPlayer S p) = P.c4 S := by
    unfold FourClassParams.c4 countTrue insertPlayer
    apply finSum_congr; intro i
    have hne : (⟨P.n1 + P.n2 + P.n3 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  rw [h1, h2, h3, h4]

theorem FourClassParams.typeVec_insert_c1 (P : FourClassParams) (S : Coalition P.N)
    (p : Fin P.N) (hS : S p = false) (hp1 : ¬ p.val < P.n1) (hp2 : p.val < P.n1 + P.n2) :
    P.typeVec (insertPlayer S p) = (P.c1 S, P.c2 S + 1, P.c3 S, P.c4 S) := by
  unfold FourClassParams.typeVec
  have h1 : P.c1 (insertPlayer S p) = P.c1 S := by
    unfold FourClassParams.c1 countTrue insertPlayer
    apply finSum_congr; intro i
    have hi := i.isLt
    have hne : (⟨i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  have h2 : P.c2 (insertPlayer S p) = P.c2 S + 1 := by
    unfold FourClassParams.c2 countTrue insertPlayer
    let p0 : Fin P.n2 := ⟨p.val - P.n1, by omega⟩
    have hc : ∀ i : Fin P.n2,
        (if (if (⟨P.n1 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) = p then true
             else S ⟨P.n1 + i.val, by unfold FourClassParams.N; omega⟩) = true then 1 else 0) =
        (if i = p0 then (if S ⟨P.n1 + i.val, by unfold FourClassParams.N; omega⟩ = true then 1 else 0) + 1
         else (if S ⟨P.n1 + i.val, by unfold FourClassParams.N; omega⟩ = true then 1 else 0)) := by
      intro i
      by_cases hi : i = p0
      · subst hi
        have hpeq : (⟨P.n1 + p0.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) = p :=
          Fin.ext (by simp [p0]; omega)
        simp [hpeq, hS]
      · have hpne : (⟨P.n1 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
          intro h; apply hi; have := congrArg Fin.val h; simp at this; exact Fin.ext (by simp [p0]; omega)
        simp [hi, hpne]
    rw [finSum_congr hc, finSum_update_add]
  have h3 : P.c3 (insertPlayer S p) = P.c3 S := by
    unfold FourClassParams.c3 countTrue insertPlayer
    apply finSum_congr; intro i
    have hne : (⟨P.n1 + P.n2 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  have h4 : P.c4 (insertPlayer S p) = P.c4 S := by
    unfold FourClassParams.c4 countTrue insertPlayer
    apply finSum_congr; intro i
    have hne : (⟨P.n1 + P.n2 + P.n3 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  rw [h1, h2, h3, h4]

theorem FourClassParams.typeVec_insert_c2 (P : FourClassParams) (S : Coalition P.N)
    (p : Fin P.N) (hS : S p = false) (hp2 : ¬ p.val < P.n1 + P.n2) (hp3 : p.val < P.n1 + P.n2 + P.n3) :
    P.typeVec (insertPlayer S p) = (P.c1 S, P.c2 S, P.c3 S + 1, P.c4 S) := by
  unfold FourClassParams.typeVec
  have h1 : P.c1 (insertPlayer S p) = P.c1 S := by
    unfold FourClassParams.c1 countTrue insertPlayer
    apply finSum_congr; intro i
    have hi := i.isLt
    have hne : (⟨i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  have h2 : P.c2 (insertPlayer S p) = P.c2 S := by
    unfold FourClassParams.c2 countTrue insertPlayer
    apply finSum_congr; intro i
    have hi := i.isLt
    have hne : (⟨P.n1 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  have h3 : P.c3 (insertPlayer S p) = P.c3 S + 1 := by
    unfold FourClassParams.c3 countTrue insertPlayer
    let p0 : Fin P.n3 := ⟨p.val - (P.n1 + P.n2), by omega⟩
    have hc : ∀ i : Fin P.n3,
        (if (if (⟨P.n1 + P.n2 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) = p then true
             else S ⟨P.n1 + P.n2 + i.val, by unfold FourClassParams.N; omega⟩) = true then 1 else 0) =
        (if i = p0 then (if S ⟨P.n1 + P.n2 + i.val, by unfold FourClassParams.N; omega⟩ = true then 1 else 0) + 1
         else (if S ⟨P.n1 + P.n2 + i.val, by unfold FourClassParams.N; omega⟩ = true then 1 else 0)) := by
      intro i
      by_cases hi : i = p0
      · subst hi
        have hpeq : (⟨P.n1 + P.n2 + p0.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) = p :=
          Fin.ext (by simp [p0]; omega)
        simp [hpeq, hS]
      · have hpne : (⟨P.n1 + P.n2 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
          intro h; apply hi; have := congrArg Fin.val h; simp at this; exact Fin.ext (by simp [p0]; omega)
        simp [hi, hpne]
    rw [finSum_congr hc, finSum_update_add]
  have h4 : P.c4 (insertPlayer S p) = P.c4 S := by
    unfold FourClassParams.c4 countTrue insertPlayer
    apply finSum_congr; intro i
    have hne : (⟨P.n1 + P.n2 + P.n3 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  rw [h1, h2, h3, h4]

theorem FourClassParams.typeVec_insert_c3 (P : FourClassParams) (S : Coalition P.N)
    (p : Fin P.N) (hS : S p = false) (hp3 : ¬ p.val < P.n1 + P.n2 + P.n3) :
    P.typeVec (insertPlayer S p) = (P.c1 S, P.c2 S, P.c3 S, P.c4 S + 1) := by
  unfold FourClassParams.typeVec
  have h1 : P.c1 (insertPlayer S p) = P.c1 S := by
    unfold FourClassParams.c1 countTrue insertPlayer
    apply finSum_congr; intro i
    have hi := i.isLt
    have hne : (⟨i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  have h2 : P.c2 (insertPlayer S p) = P.c2 S := by
    unfold FourClassParams.c2 countTrue insertPlayer
    apply finSum_congr; intro i
    have hi := i.isLt
    have hne : (⟨P.n1 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  have h3 : P.c3 (insertPlayer S p) = P.c3 S := by
    unfold FourClassParams.c3 countTrue insertPlayer
    apply finSum_congr; intro i
    have hi := i.isLt
    have hne : (⟨P.n1 + P.n2 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [hne]
  have h4 : P.c4 (insertPlayer S p) = P.c4 S + 1 := by
    unfold FourClassParams.c4 countTrue insertPlayer
    let p0 : Fin P.n4 := ⟨p.val - (P.n1 + P.n2 + P.n3), by have := p.isLt; unfold FourClassParams.N at this; omega⟩
    have hc : ∀ i : Fin P.n4,
        (if (if (⟨P.n1 + P.n2 + P.n3 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) = p then true
             else S ⟨P.n1 + P.n2 + P.n3 + i.val, by unfold FourClassParams.N; omega⟩) = true then 1 else 0) =
        (if i = p0 then (if S ⟨P.n1 + P.n2 + P.n3 + i.val, by unfold FourClassParams.N; omega⟩ = true then 1 else 0) + 1
         else (if S ⟨P.n1 + P.n2 + P.n3 + i.val, by unfold FourClassParams.N; omega⟩ = true then 1 else 0)) := by
      intro i
      by_cases hi : i = p0
      · subst hi
        have hpeq : (⟨P.n1 + P.n2 + P.n3 + p0.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) = p :=
          Fin.ext (by simp [p0]; omega)
        simp [hpeq, hS]
      · have hpne : (⟨P.n1 + P.n2 + P.n3 + i.val, by unfold FourClassParams.N; omega⟩ : Fin P.N) ≠ p := by
          intro h; apply hi; have := congrArg Fin.val h; simp at this; exact Fin.ext (by simp [p0]; omega)
        simp [hi, hpne]
    rw [finSum_congr hc, finSum_update_add]
  rw [h1, h2, h3, h4]

def FourClassParams.classWeight (P : FourClassParams) (c : Fin 4) : Nat :=
  match c.val with
  | 0 => P.w1
  | 1 => P.w2
  | 2 => P.w3
  | _ => P.w4

theorem FourClassParams.weight_insert (P : FourClassParams) (S : Coalition P.N)
    (p : Fin P.N) (hS : S p = false) :
    P.weightOf (P.typeVec (insertPlayer S p)) = P.weightOf (P.typeVec S) + P.classWeight (P.classOf p) := by
  unfold FourClassParams.classOf FourClassParams.classWeight
  by_cases h1 : p.val < P.n1
  · simp only [h1, ↓reduceIte]
    rw [P.typeVec_insert_c0 S p hS h1]
    unfold FourClassParams.weightOf FourClassParams.typeVec; dsimp only
    rw [Nat.mul_add, Nat.mul_one]; omega
  · by_cases h2 : p.val < P.n1 + P.n2
    · simp only [h1, h2, ↓reduceIte]
      rw [P.typeVec_insert_c1 S p hS h1 h2]
      unfold FourClassParams.weightOf FourClassParams.typeVec; dsimp only
      rw [Nat.mul_add, Nat.mul_one]; omega
    · by_cases h3 : p.val < P.n1 + P.n2 + P.n3
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [P.typeVec_insert_c2 S p hS h2 h3]
        unfold FourClassParams.weightOf FourClassParams.typeVec; dsimp only
        rw [Nat.mul_add, Nat.mul_one]; omega
      · simp only [h1, h2, h3, ↓reduceIte]
        rw [P.typeVec_insert_c3 S p hS h3]
        unfold FourClassParams.weightOf FourClassParams.typeVec; dsimp only
        rw [Nat.mul_add, Nat.mul_one]; omega

theorem FourClassParams.desirable_of_class_eq (P : FourClassParams) {a b : Fin P.N}
    (heq : P.classOf a = P.classOf b) : desirable P.toSimpleGame a b := by
  intro S ha hb hWb
  have htv : P.typeVec (insertPlayer S a) = P.typeVec (insertPlayer S b) := by
    unfold FourClassParams.classOf at heq
    by_cases ha1 : a.val < P.n1 <;> by_cases hb1 : b.val < P.n1
    · rw [P.typeVec_insert_c0 S a ha ha1, P.typeVec_insert_c0 S b hb hb1]
    · by_cases hb2 : b.val < P.n1 + P.n2
      · simp [ha1, hb1, hb2] at heq
      · by_cases hb3 : b.val < P.n1 + P.n2 + P.n3 <;> simp [ha1, hb1, hb2, hb3] at heq
    · by_cases ha2 : a.val < P.n1 + P.n2
      · simp [ha1, ha2, hb1] at heq
      · by_cases ha3 : a.val < P.n1 + P.n2 + P.n3 <;> simp [ha1, ha2, ha3, hb1] at heq
    · by_cases ha2 : a.val < P.n1 + P.n2 <;> by_cases hb2 : b.val < P.n1 + P.n2
      · rw [P.typeVec_insert_c1 S a ha ha1 ha2, P.typeVec_insert_c1 S b hb hb1 hb2]
      · by_cases hb3 : b.val < P.n1 + P.n2 + P.n3 <;> simp [ha1, ha2, hb1, hb2, hb3] at heq
      · by_cases ha3 : a.val < P.n1 + P.n2 + P.n3 <;> simp [ha1, ha2, ha3, hb1, hb2] at heq
      · by_cases ha3 : a.val < P.n1 + P.n2 + P.n3 <;> by_cases hb3 : b.val < P.n1 + P.n2 + P.n3
        · rw [P.typeVec_insert_c2 S a ha ha2 ha3, P.typeVec_insert_c2 S b hb hb2 hb3]
        · simp [ha1, ha2, ha3, hb1, hb2, hb3] at heq
        · simp [ha1, ha2, ha3, hb1, hb2, hb3] at heq
        · rw [P.typeVec_insert_c3 S a ha ha3, P.typeVec_insert_c3 S b hb hb3]
  change P.W (insertPlayer S a)
  unfold FourClassParams.W
  rw [htv]
  exact hWb

theorem FourClassParams.desirable_of_class_lt (P : FourClassParams) {a b : Fin P.N}
    (hlt : P.classOf a < P.classOf b) : desirable P.toSimpleGame a b := by
  intro S ha hb hWb
  have hge : P.weightOf (P.typeVec (insertPlayer S b)) ≥ P.q := P.weight_ge_q_of_W hWb
  have hwa := P.weight_insert S a ha
  have hwb := P.weight_insert S b hb
  have hwlt : P.classWeight (P.classOf b) < P.classWeight (P.classOf a) := by
    have hltv : (P.classOf a).val < (P.classOf b).val := hlt
    have := P.hw12; have := P.hw23; have := P.hw34
    have ha := (P.classOf a).isLt
    have hb := (P.classOf b).isLt
    have hwa' : (P.classOf a).val = 0 ∨ (P.classOf a).val = 1 ∨ (P.classOf a).val = 2 := by omega
    have hwb' : (P.classOf b).val = 1 ∨ (P.classOf b).val = 2 ∨ (P.classOf b).val = 3 := by omega
    unfold FourClassParams.classWeight
    rcases hwa' with h1 | h1 | h1 <;> rcases hwb' with h2 | h2 | h2 <;> simp [h1, h2] at hltv ⊢ <;> omega
  left
  omega

theorem FourClassParams.desirable_of_class_le (P : FourClassParams) {a b : Fin P.N}
    (hle : P.classOf a ≤ P.classOf b) : desirable P.toSimpleGame a b := by
  by_cases heq : P.classOf a = P.classOf b
  · exact P.desirable_of_class_eq heq
  · have hlt : P.classOf a < P.classOf b := by
      show (P.classOf a).val < (P.classOf b).val
      have hne : (P.classOf a).val ≠ (P.classOf b).val := fun h => heq (Fin.ext h)
      have hlev : (P.classOf a).val ≤ (P.classOf b).val := hle
      omega
    exact P.desirable_of_class_lt hlt

theorem FourClassParams.complete (P : FourClassParams) : isComplete P.toSimpleGame := by
  intro a b
  by_cases hle : P.classOf a ≤ P.classOf b
  · exact Or.inl (P.desirable_of_class_le hle)
  · have hge : P.classOf b ≤ P.classOf a := by
      show (P.classOf b).val ≤ (P.classOf a).val
      have : ¬ (P.classOf a).val ≤ (P.classOf b).val := hle
      omega
    exact Or.inr (P.desirable_of_class_le hge)

/-- Construct a concrete coalition with exact type vector (a1, a2, a3, a4). -/
def FourClassParams.mkCoalition (P : FourClassParams) (a1 a2 a3 a4 : Nat) : Coalition P.N :=
  fun p =>
    if p.val < P.n1 then decide (p.val < a1)
    else if p.val < P.n1 + P.n2 then decide (p.val - P.n1 < a2)
    else if p.val < P.n1 + P.n2 + P.n3 then decide (p.val - (P.n1 + P.n2) < a3)
    else decide (p.val - (P.n1 + P.n2 + P.n3) < a4)

theorem FourClassParams.typeVec_mkCoalition (P : FourClassParams) (a1 a2 a3 a4 : Nat)
    (h1 : a1 ≤ P.n1) (h2 : a2 ≤ P.n2) (h3 : a3 ≤ P.n3) (h4 : a4 ≤ P.n4) :
    P.typeVec (P.mkCoalition a1 a2 a3 a4) = (a1, a2, a3, a4) := by
  unfold FourClassParams.typeVec
  have hc1 : P.c1 (P.mkCoalition a1 a2 a3 a4) = a1 := by
    unfold FourClassParams.c1 FourClassParams.mkCoalition countTrue
    have h : ∀ i : Fin P.n1,
        (if (if i.val < P.n1 then decide (i.val < a1)
             else if i.val < P.n1 + P.n2 then decide (i.val - P.n1 < a2)
             else if i.val < P.n1 + P.n2 + P.n3 then decide (i.val - (P.n1 + P.n2) < a3)
             else decide (i.val - (P.n1 + P.n2 + P.n3) < a4)) = true then 1 else 0) =
        (if decide (i.val < a1) = true then 1 else 0) := by
      intro i; simp [i.isLt]
    rw [finSum_congr h]
    exact countTrue_lt P.n1 a1 h1
  have hc2 : P.c2 (P.mkCoalition a1 a2 a3 a4) = a2 := by
    calc P.c2 (P.mkCoalition a1 a2 a3 a4)
        = countTrue P.n2 (fun i => decide (i.val < a2)) := by
          unfold FourClassParams.c2 FourClassParams.mkCoalition countTrue
          apply finSum_congr; intro i
          have ha : ¬ (P.n1 + i.val < P.n1) := by omega
          have hb : P.n1 + i.val < P.n1 + P.n2 := by have := i.isLt; omega
          have hsub : P.n1 + i.val - P.n1 = i.val := by omega
          simp [ha, hb, hsub]
      _ = a2 := countTrue_lt P.n2 a2 h2
  have hc3 : P.c3 (P.mkCoalition a1 a2 a3 a4) = a3 := by
    calc P.c3 (P.mkCoalition a1 a2 a3 a4)
        = countTrue P.n3 (fun i => decide (i.val < a3)) := by
          unfold FourClassParams.c3 FourClassParams.mkCoalition countTrue
          apply finSum_congr; intro i
          have ha : ¬ (P.n1 + P.n2 + i.val < P.n1) := by omega
          have hb : ¬ (P.n1 + P.n2 + i.val < P.n1 + P.n2) := by omega
          have hc : P.n1 + P.n2 + i.val < P.n1 + P.n2 + P.n3 := by have := i.isLt; omega
          have hsub : P.n1 + P.n2 + i.val - (P.n1 + P.n2) = i.val := by omega
          simp [ha, hb, hc, hsub]
      _ = a3 := countTrue_lt P.n3 a3 h3
  have hc4 : P.c4 (P.mkCoalition a1 a2 a3 a4) = a4 := by
    calc P.c4 (P.mkCoalition a1 a2 a3 a4)
        = countTrue P.n4 (fun i => decide (i.val < a4)) := by
          unfold FourClassParams.c4 FourClassParams.mkCoalition countTrue
          apply finSum_congr; intro i
          have ha : ¬ (P.n1 + P.n2 + P.n3 + i.val < P.n1) := by omega
          have hb : ¬ (P.n1 + P.n2 + P.n3 + i.val < P.n1 + P.n2) := by omega
          have hc : ¬ (P.n1 + P.n2 + P.n3 + i.val < P.n1 + P.n2 + P.n3) := by omega
          have hsub : P.n1 + P.n2 + P.n3 + i.val - (P.n1 + P.n2 + P.n3) = i.val := by omega
          simp [ha, hb, hc, hsub]
      _ = a4 := countTrue_lt P.n4 a4 h4
  rw [hc1, hc2, hc3, hc4]

/-- Build exact 4 voter types from three adjacent boundary-winning shift witnesses. -/
theorem FourClassParams.exactVoterTypes (P : FourClassParams)
    (hw01 : ∃ a1 a2 a3 a4, a1 + 1 ≤ P.n1 ∧ a2 + 1 ≤ P.n2 ∧ a3 ≤ P.n3 ∧ a4 ≤ P.n4 ∧
      P.onB (a1 + 1, a2, a3, a4))
    (hw12 : ∃ a1 a2 a3 a4, a1 ≤ P.n1 ∧ a2 + 1 ≤ P.n2 ∧ a3 + 1 ≤ P.n3 ∧ a4 ≤ P.n4 ∧
      P.onB (a1, a2 + 1, a3, a4))
    (hw23 : ∃ a1 a2 a3 a4, a1 ≤ P.n1 ∧ a2 ≤ P.n2 ∧ a3 + 1 ≤ P.n3 ∧ a4 + 1 ≤ P.n4 ∧
      P.onB (a1, a2, a3 + 1, a4)) :
    hasExactVoterTypes P.toSimpleGame 4 := by
  have hnot_adj01 : ∃ a0 b0 : Fin P.N,
      P.classOf a0 = ⟨0, by decide⟩ ∧ P.classOf b0 = ⟨1, by decide⟩ ∧
      ¬ desirable P.toSimpleGame b0 a0 := by
    rcases hw01 with ⟨a1, a2, a3, a4, h1, h2, h3, h4, honB⟩
    let a0 : Fin P.N := ⟨a1, by unfold FourClassParams.N; omega⟩
    let b0 : Fin P.N := ⟨P.n1 + a2, by unfold FourClassParams.N; omega⟩
    refine ⟨a0, b0, ?_, ?_, ?_⟩
    · unfold FourClassParams.classOf; simp [a0, show a1 < P.n1 by omega]
    · unfold FourClassParams.classOf
      simp [b0, show ¬ (P.n1 + a2 < P.n1) by omega, show P.n1 + a2 < P.n1 + P.n2 by omega]
    · intro hdes
      let S := P.mkCoalition a1 a2 a3 a4
      have hSa0 : S a0 = false := by
        unfold S FourClassParams.mkCoalition; simp [a0, show a1 < P.n1 by omega]
      have hSb0 : S b0 = false := by
        unfold S FourClassParams.mkCoalition
        simp [b0, show ¬ (P.n1 + a2 < P.n1) by omega, show P.n1 + a2 < P.n1 + P.n2 by omega,
              show P.n1 + a2 - P.n1 = a2 by omega]
      have htvS := P.typeVec_mkCoalition a1 a2 a3 a4 (by omega) (by omega) h3 h4
      have hc1 : P.c1 S = a1 := congrArg Prod.fst htvS
      have hc2 : P.c2 S = a2 := congrArg (fun t => t.2.1) htvS
      have hc3 : P.c3 S = a3 := congrArg (fun t => t.2.2.1) htvS
      have hc4 : P.c4 S = a4 := congrArg (fun t => t.2.2.2) htvS
      have hWa0 : P.W (insertPlayer S a0) := by
        right
        rw [P.typeVec_insert_c0 S a0 hSa0 (by simp [a0]; omega), hc1, hc2, hc3, hc4]
        exact honB
      have hWb0 : P.W (insertPlayer S b0) := hdes S hSb0 hSa0 hWa0
      have hge := P.weight_ge_q_of_W hWb0
      rw [P.typeVec_insert_c1 S b0 hSb0 (by simp [b0]) (by simp [b0]; omega), hc1, hc2, hc3, hc4] at hge
      have hqeq := P.honB_eq _ honB
      unfold FourClassParams.weightOf at hge
      dsimp only at hge hqeq
      have := P.hw12
      rw [Nat.mul_add, Nat.mul_one] at hqeq hge
      omega
  have hnot_adj12 : ∃ a0 b0 : Fin P.N,
      P.classOf a0 = ⟨1, by decide⟩ ∧ P.classOf b0 = ⟨2, by decide⟩ ∧
      ¬ desirable P.toSimpleGame b0 a0 := by
    rcases hw12 with ⟨a1, a2, a3, a4, h1, h2, h3, h4, honB⟩
    let a0 : Fin P.N := ⟨P.n1 + a2, by unfold FourClassParams.N; omega⟩
    let b0 : Fin P.N := ⟨P.n1 + P.n2 + a3, by unfold FourClassParams.N; omega⟩
    refine ⟨a0, b0, ?_, ?_, ?_⟩
    · unfold FourClassParams.classOf
      simp [a0, show ¬ (P.n1 + a2 < P.n1) by omega, show P.n1 + a2 < P.n1 + P.n2 by omega]
    · unfold FourClassParams.classOf
      simp [b0, show ¬ (P.n1 + P.n2 + a3 < P.n1) by omega,
            show ¬ (P.n1 + P.n2 + a3 < P.n1 + P.n2) by omega,
            show P.n1 + P.n2 + a3 < P.n1 + P.n2 + P.n3 by omega]
    · intro hdes
      let S := P.mkCoalition a1 a2 a3 a4
      have hSa0 : S a0 = false := by
        unfold S FourClassParams.mkCoalition
        simp [a0, show ¬ (P.n1 + a2 < P.n1) by omega, show P.n1 + a2 < P.n1 + P.n2 by omega,
              show P.n1 + a2 - P.n1 = a2 by omega]
      have hSb0 : S b0 = false := by
        unfold S FourClassParams.mkCoalition
        simp [b0, show ¬ (P.n1 + P.n2 + a3 < P.n1) by omega,
              show ¬ (P.n1 + P.n2 + a3 < P.n1 + P.n2) by omega,
              show P.n1 + P.n2 + a3 < P.n1 + P.n2 + P.n3 by omega,
              show P.n1 + P.n2 + a3 - (P.n1 + P.n2) = a3 by omega]
      have htvS := P.typeVec_mkCoalition a1 a2 a3 a4 h1 (by omega) (by omega) h4
      have hc1 : P.c1 S = a1 := congrArg Prod.fst htvS
      have hc2 : P.c2 S = a2 := congrArg (fun t => t.2.1) htvS
      have hc3 : P.c3 S = a3 := congrArg (fun t => t.2.2.1) htvS
      have hc4 : P.c4 S = a4 := congrArg (fun t => t.2.2.2) htvS
      have hWa0 : P.W (insertPlayer S a0) := by
        right
        rw [P.typeVec_insert_c1 S a0 hSa0 (by simp [a0]) (by simp [a0]; omega), hc1, hc2, hc3, hc4]
        exact honB
      have hWb0 : P.W (insertPlayer S b0) := hdes S hSb0 hSa0 hWa0
      have hge := P.weight_ge_q_of_W hWb0
      rw [P.typeVec_insert_c2 S b0 hSb0 (by simp [b0]) (by simp [b0]; omega), hc1, hc2, hc3, hc4] at hge
      have hqeq := P.honB_eq _ honB
      unfold FourClassParams.weightOf at hge
      dsimp only at hge hqeq
      have := P.hw23
      rw [Nat.mul_add, Nat.mul_one] at hqeq hge
      omega
  have hnot_adj23 : ∃ a0 b0 : Fin P.N,
      P.classOf a0 = ⟨2, by decide⟩ ∧ P.classOf b0 = ⟨3, by decide⟩ ∧
      ¬ desirable P.toSimpleGame b0 a0 := by
    rcases hw23 with ⟨a1, a2, a3, a4, h1, h2, h3, h4, honB⟩
    let a0 : Fin P.N := ⟨P.n1 + P.n2 + a3, by unfold FourClassParams.N; omega⟩
    let b0 : Fin P.N := ⟨P.n1 + P.n2 + P.n3 + a4, by unfold FourClassParams.N; omega⟩
    refine ⟨a0, b0, ?_, ?_, ?_⟩
    · unfold FourClassParams.classOf
      simp [a0, show ¬ (P.n1 + P.n2 + a3 < P.n1) by omega,
            show ¬ (P.n1 + P.n2 + a3 < P.n1 + P.n2) by omega,
            show P.n1 + P.n2 + a3 < P.n1 + P.n2 + P.n3 by omega]
    · unfold FourClassParams.classOf
      simp [b0, show ¬ (P.n1 + P.n2 + P.n3 + a4 < P.n1) by omega,
            show ¬ (P.n1 + P.n2 + P.n3 + a4 < P.n1 + P.n2) by omega,
            show ¬ (P.n1 + P.n2 + P.n3 + a4 < P.n1 + P.n2 + P.n3) by omega]
    · intro hdes
      let S := P.mkCoalition a1 a2 a3 a4
      have hSa0 : S a0 = false := by
        unfold S FourClassParams.mkCoalition
        simp [a0, show ¬ (P.n1 + P.n2 + a3 < P.n1) by omega,
              show ¬ (P.n1 + P.n2 + a3 < P.n1 + P.n2) by omega,
              show P.n1 + P.n2 + a3 < P.n1 + P.n2 + P.n3 by omega,
              show P.n1 + P.n2 + a3 - (P.n1 + P.n2) = a3 by omega]
      have hSb0 : S b0 = false := by
        unfold S FourClassParams.mkCoalition
        simp [b0, show ¬ (P.n1 + P.n2 + P.n3 + a4 < P.n1) by omega,
              show ¬ (P.n1 + P.n2 + P.n3 + a4 < P.n1 + P.n2) by omega,
              show ¬ (P.n1 + P.n2 + P.n3 + a4 < P.n1 + P.n2 + P.n3) by omega,
              show P.n1 + P.n2 + P.n3 + a4 - (P.n1 + P.n2 + P.n3) = a4 by omega]
      have htvS := P.typeVec_mkCoalition a1 a2 a3 a4 h1 h2 (by omega) (by omega)
      have hc1 : P.c1 S = a1 := congrArg Prod.fst htvS
      have hc2 : P.c2 S = a2 := congrArg (fun t => t.2.1) htvS
      have hc3 : P.c3 S = a3 := congrArg (fun t => t.2.2.1) htvS
      have hc4 : P.c4 S = a4 := congrArg (fun t => t.2.2.2) htvS
      have hWa0 : P.W (insertPlayer S a0) := by
        right
        rw [P.typeVec_insert_c2 S a0 hSa0 (by simp [a0]) (by simp [a0]; omega), hc1, hc2, hc3, hc4]
        exact honB
      have hWb0 : P.W (insertPlayer S b0) := hdes S hSb0 hSa0 hWa0
      have hge := P.weight_ge_q_of_W hWb0
      rw [P.typeVec_insert_c3 S b0 hSb0 (by simp [b0]), hc1, hc2, hc3, hc4] at hge
      have hqeq := P.honB_eq _ honB
      unfold FourClassParams.weightOf at hge
      dsimp only at hge hqeq
      have := P.hw34
      rw [Nat.mul_add, Nat.mul_one] at hqeq hge
      omega
  have hnot_lt : ∀ a b : Fin P.N, P.classOf a < P.classOf b → ¬ desirable P.toSimpleGame b a := by
    intro a b hlt hba
    have hca := (P.classOf a).isLt
    have hcb := (P.classOf b).isLt
    have hltv : (P.classOf a).val < (P.classOf b).val := hlt
    by_cases ha0 : (P.classOf a).val = 0
    · rcases hnot_adj01 with ⟨a0, b0, ha0c, hb0c, hnot⟩
      have h1 : desirable P.toSimpleGame b0 b := P.desirable_of_class_le (by show (P.classOf b0).val ≤ (P.classOf b).val; rw [hb0c]; simp; omega)
      have h2 : desirable P.toSimpleGame a a0 := P.desirable_of_class_le (by show (P.classOf a).val ≤ (P.classOf a0).val; rw [ha0c]; simp; omega)
      exact hnot (desirable_trans P.toSimpleGame (desirable_trans P.toSimpleGame h1 hba) h2)
    · by_cases ha1 : (P.classOf a).val = 1
      · rcases hnot_adj12 with ⟨a0, b0, ha0c, hb0c, hnot⟩
        have h1 : desirable P.toSimpleGame b0 b := P.desirable_of_class_le (by show (P.classOf b0).val ≤ (P.classOf b).val; rw [hb0c]; simp; omega)
        have h2 : desirable P.toSimpleGame a a0 := P.desirable_of_class_le (by show (P.classOf a).val ≤ (P.classOf a0).val; rw [ha0c]; simp; omega)
        exact hnot (desirable_trans P.toSimpleGame (desirable_trans P.toSimpleGame h1 hba) h2)
      · rcases hnot_adj23 with ⟨a0, b0, ha0c, hb0c, hnot⟩
        have h1 : desirable P.toSimpleGame b0 b := P.desirable_of_class_le (by show (P.classOf b0).val ≤ (P.classOf b).val; rw [hb0c]; simp; omega)
        have h2 : desirable P.toSimpleGame a a0 := P.desirable_of_class_le (by show (P.classOf a).val ≤ (P.classOf a0).val; rw [ha0c]; simp; omega)
        exact hnot (desirable_trans P.toSimpleGame (desirable_trans P.toSimpleGame h1 hba) h2)
  refine ⟨P.classOf, ?_, ?_, ?_⟩
  · intro c
    match c with
    | ⟨0, _⟩ =>
      refine ⟨⟨0, by unfold FourClassParams.N; have := P.hn1; omega⟩, ?_⟩
      unfold FourClassParams.classOf; simp [P.hn1]
    | ⟨1, _⟩ =>
      refine ⟨⟨P.n1, by unfold FourClassParams.N; have := P.hn2; omega⟩, ?_⟩
      unfold FourClassParams.classOf
      simp [show ¬ (P.n1 < P.n1) by omega, show P.n1 < P.n1 + P.n2 by have := P.hn2; omega]
    | ⟨2, _⟩ =>
      refine ⟨⟨P.n1 + P.n2, by unfold FourClassParams.N; have := P.hn3; omega⟩, ?_⟩
      unfold FourClassParams.classOf
      simp [show ¬ (P.n1 + P.n2 < P.n1) by omega,
            show ¬ (P.n1 + P.n2 < P.n1 + P.n2) by omega,
            show P.n1 + P.n2 < P.n1 + P.n2 + P.n3 by have := P.hn3; omega]
    | ⟨3, _⟩ =>
      refine ⟨⟨P.n1 + P.n2 + P.n3, by unfold FourClassParams.N; have := P.hn4; omega⟩, ?_⟩
      unfold FourClassParams.classOf
      simp [show ¬ (P.n1 + P.n2 + P.n3 < P.n1) by omega,
            show ¬ (P.n1 + P.n2 + P.n3 < P.n1 + P.n2) by omega,
            show ¬ (P.n1 + P.n2 + P.n3 < P.n1 + P.n2 + P.n3) by omega]
  · intro a b
    constructor
    · intro heq
      exact ⟨P.desirable_of_class_eq heq, P.desirable_of_class_eq heq.symm⟩
    · intro ⟨hab, hba⟩
      by_cases hlt : P.classOf a < P.classOf b
      · exact False.elim (hnot_lt a b hlt hba)
      · by_cases hgt : P.classOf b < P.classOf a
        · exact False.elim (hnot_lt b a hgt hab)
        · exact Fin.ext (by
            have h1 : ¬ (P.classOf a).val < (P.classOf b).val := hlt
            have h2 : ¬ (P.classOf b).val < (P.classOf a).val := hgt
            omega)
  · intro a b
    constructor
    · intro hlt
      exact ⟨P.desirable_of_class_lt hlt, hnot_lt a b hlt⟩
    · intro ⟨_, hnba⟩
      by_cases hlt : P.classOf a < P.classOf b
      · exact hlt
      · have hle : P.classOf b ≤ P.classOf a := by
          show (P.classOf b).val ≤ (P.classOf a).val
          have : ¬ (P.classOf a).val < (P.classOf b).val := hlt
          omega
        exact False.elim (hnba (P.desirable_of_class_le hle))

/-- Any coalition-level trading transform preserves the class-wise coordinate sums. -/
theorem FourClassParams.trade_class_sums (P : FourClassParams) {j : Nat}
    {X Y : Fin j → Coalition P.N} (htr : isTradingTransform j X Y) :
    finSum j (fun i => P.c1 (X i)) = finSum j (fun i => P.c1 (Y i)) ∧
    finSum j (fun i => P.c2 (X i)) = finSum j (fun i => P.c2 (Y i)) ∧
    finSum j (fun i => P.c3 (X i)) = finSum j (fun i => P.c3 (Y i)) ∧
    finSum j (fun i => P.c4 (X i)) = finSum j (fun i => P.c4 (Y i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold FourClassParams.c1 countTrue
    rw [finSum_swap j P.n1 (fun i k => if X i ⟨k.val, by unfold FourClassParams.N; omega⟩ then 1 else 0),
        finSum_swap j P.n1 (fun i k => if Y i ⟨k.val, by unfold FourClassParams.N; omega⟩ then 1 else 0)]
    exact finSum_congr (fun k => htr ⟨k.val, by unfold FourClassParams.N; omega⟩)
  · unfold FourClassParams.c2 countTrue
    rw [finSum_swap j P.n2 (fun i k => if X i ⟨P.n1 + k.val, by unfold FourClassParams.N; omega⟩ then 1 else 0),
        finSum_swap j P.n2 (fun i k => if Y i ⟨P.n1 + k.val, by unfold FourClassParams.N; omega⟩ then 1 else 0)]
    exact finSum_congr (fun k => htr ⟨P.n1 + k.val, by unfold FourClassParams.N; omega⟩)
  · unfold FourClassParams.c3 countTrue
    rw [finSum_swap j P.n3 (fun i k => if X i ⟨P.n1 + P.n2 + k.val, by unfold FourClassParams.N; omega⟩ then 1 else 0),
        finSum_swap j P.n3 (fun i k => if Y i ⟨P.n1 + P.n2 + k.val, by unfold FourClassParams.N; omega⟩ then 1 else 0)]
    exact finSum_congr (fun k => htr ⟨P.n1 + P.n2 + k.val, by unfold FourClassParams.N; omega⟩)
  · unfold FourClassParams.c4 countTrue
    rw [finSum_swap j P.n4 (fun i k => if X i ⟨P.n1 + P.n2 + P.n3 + k.val, by unfold FourClassParams.N; omega⟩ then 1 else 0),
        finSum_swap j P.n4 (fun i k => if Y i ⟨P.n1 + P.n2 + P.n3 + k.val, by unfold FourClassParams.N; omega⟩ then 1 else 0)]
    exact finSum_congr (fun k => htr ⟨P.n1 + P.n2 + P.n3 + k.val, by unfold FourClassParams.N; omega⟩)

/-- Every coalition in a trade of a hyperplane game must lie strictly on the hyperplane w . x = q. -/
theorem FourClassParams.trade_on_hyperplane (P : FourClassParams) {j : Nat}
    {X Y : Fin j → Coalition P.N}
    (htr : isTradingTransform j X Y)
    (hW : ∀ i, P.W (X i)) (hL : ∀ i, ¬ P.W (Y i)) :
    (∀ i, P.weightOf (P.typeVec (X i)) = P.q ∧ P.onB (P.typeVec (X i))) ∧
    (∀ i, P.weightOf (P.typeVec (Y i)) = P.q ∧ ¬ P.onB (P.typeVec (Y i))) := by
  rcases P.trade_class_sums htr with ⟨hs1, hs2, hs3, hs4⟩
  have hsum_eq :
      finSum j (fun i => P.weightOf (P.typeVec (X i))) =
      finSum j (fun i => P.weightOf (P.typeVec (Y i))) := by
    unfold FourClassParams.weightOf FourClassParams.typeVec
    simp only [finSum_add, finSum_mul_left]
    rw [hs1, hs2, hs3, hs4]
  have hgeX : ∀ i : Fin j, P.q ≤ P.weightOf (P.typeVec (X i)) :=
    fun i => P.weight_ge_q_of_W (hW i)
  have hleY : ∀ i : Fin j, P.weightOf (P.typeVec (Y i)) ≤ P.q :=
    fun i => P.weight_le_q_of_not_W (hL i)
  have hsumX_ge : finSum j (fun _ => P.q) ≤ finSum j (fun i => P.weightOf (P.typeVec (X i))) :=
    finSum_le_finSum hgeX
  have hsumY_le : finSum j (fun i => P.weightOf (P.typeVec (Y i))) ≤ finSum j (fun _ => P.q) :=
    finSum_le_finSum hleY
  have hsumX_eq : finSum j (fun _ => P.q) = finSum j (fun i => P.weightOf (P.typeVec (X i))) := by omega
  have hsumY_eq : finSum j (fun i => P.weightOf (P.typeVec (Y i))) = finSum j (fun _ => P.q) := by omega
  have hallX := finSum_eq_imp_all_eq hgeX hsumX_eq
  have hallY := finSum_eq_imp_all_eq hleY hsumY_eq
  constructor
  · intro i
    have hwi : P.weightOf (P.typeVec (X i)) = P.q := (hallX i).symm
    refine ⟨hwi, ?_⟩
    rcases hW i with hgt | hb
    · omega
    · exact hb
  · intro i
    have hwi : P.weightOf (P.typeVec (Y i)) = P.q := hallY i
    refine ⟨hwi, ?_⟩
    intro hb
    exact hL i (Or.inr hb)

/-! ## Section 4: The Infinite Closed-Form Family G_k for All k >= 3 (m = k + 1 >= 4) -/

def sParam (m : Nat) : Nat := if m % 3 = 0 then m - 4 else 1
def MParam (m : Nat) : Nat := m + sParam m - 1

theorem sParam_pos (m : Nat) (hm : m ≥ 4) : 1 ≤ sParam m := by
  unfold sParam
  by_cases h : m % 3 = 0
  · simp [h]; omega
  · simp [h]

theorem sParam_lt_MParam (m : Nat) (hm : m ≥ 4) : sParam m + 1 ≤ MParam m := by
  unfold MParam sParam
  by_cases h : m % 3 = 0 <;> simp [h] <;> omega

theorem MParam_pos (m : Nat) (hm : m ≥ 4) : 4 ≤ MParam m := by
  unfold MParam sParam
  by_cases h : m % 3 = 0 <;> simp [h] <;> omega

theorem dvd_sub_of_dvd {g a b : Nat} (ha : g ∣ a) (hb : g ∣ b) (hle : b ≤ a) : g ∣ (a - b) := by
  rcases ha with ⟨ka, rfl⟩
  rcases hb with ⟨kb, rfl⟩
  refine ⟨ka - kb, ?_⟩
  rw [Nat.mul_sub_left_distrib]

theorem gcd_coprime_s_M (m : Nat) (hm : m ≥ 4) : Nat.gcd (sParam m) (MParam m) = 1 := by
  unfold MParam sParam
  by_cases h : m % 3 = 0
  · simp only [h, ↓reduceIte]
    have h1 : Nat.gcd (m - 4) (m + (m - 4) - 1) ∣ (m - 4) := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (m - 4) (m + (m - 4) - 1) ∣ (m + (m - 4) - 1) := Nat.gcd_dvd_right _ _
    have h2m : Nat.gcd (m - 4) (m + (m - 4) - 1) ∣ (2 * (m - 4)) := Nat.dvd_trans h1 (Nat.dvd_mul_left _ 2)
    have hdiff : Nat.gcd (m - 4) (m + (m - 4) - 1) ∣ 3 := by
      have hsub := dvd_sub_of_dvd h2 h2m (by omega)
      have heq : (m + (m - 4) - 1) - 2 * (m - 4) = 3 := by omega
      rwa [heq] at hsub
    rcases hdiff with ⟨k, hk⟩
    have hkpos : 1 ≤ k := by
      cases k with
      | zero => simp at hk
      | succ _ => omega
    have hle3 : Nat.gcd (m - 4) (m + (m - 4) - 1) ≤ 3 := by
      have := Nat.mul_le_mul_left (Nat.gcd (m - 4) (m + (m - 4) - 1)) hkpos
      omega
    have hne3 : Nat.gcd (m - 4) (m + (m - 4) - 1) ≠ 3 := by
      intro hg3; rw [hg3] at h1; rcases h1 with ⟨q, hq⟩; omega
    have hne2 : Nat.gcd (m - 4) (m + (m - 4) - 1) ≠ 2 := by
      intro hg2; rw [hg2] at hk; omega
    have hpos := Nat.gcd_pos_of_pos_left (m + (m - 4) - 1) (show 0 < m - 4 by omega)
    omega
  · simp only [h, ↓reduceIte]
    exact Nat.gcd_one_left _

theorem gcd_coprime_m3_M (m : Nat) (hm : m ≥ 4) : Nat.gcd (m - 3) (MParam m) = 1 := by
  unfold MParam sParam
  by_cases h : m % 3 = 0
  · simp only [h, ↓reduceIte]
    have h1 : Nat.gcd (m - 3) (m + (m - 4) - 1) ∣ (m - 3) := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (m - 3) (m + (m - 4) - 1) ∣ (m + (m - 4) - 1) := Nat.gcd_dvd_right _ _
    have h2m : Nat.gcd (m - 3) (m + (m - 4) - 1) ∣ (2 * (m - 3)) := Nat.dvd_trans h1 (Nat.dvd_mul_left _ 2)
    have h1dvd : Nat.gcd (m - 3) (m + (m - 4) - 1) ∣ 1 := by
      have hsub := dvd_sub_of_dvd h2 h2m (by omega)
      have heq : (m + (m - 4) - 1) - 2 * (m - 3) = 1 := by omega
      rwa [heq] at hsub
    exact Nat.dvd_one.mp h1dvd
  · simp only [h, ↓reduceIte]
    have h1 : Nat.gcd (m - 3) (m + 1 - 1) ∣ (m - 3) := Nat.gcd_dvd_left _ _
    have h2 : Nat.gcd (m - 3) (m + 1 - 1) ∣ (m + 1 - 1) := Nat.gcd_dvd_right _ _
    have h3dvd : Nat.gcd (m - 3) (m + 1 - 1) ∣ 3 := by
      have hsub := dvd_sub_of_dvd h2 h1 (by omega)
      have heq : (m + 1 - 1) - (m - 3) = 3 := by omega
      rwa [heq] at hsub
    rcases h3dvd with ⟨k, hk⟩
    have hkpos : 1 ≤ k := by
      cases k with
      | zero => simp at hk
      | succ _ => omega
    have hle3 : Nat.gcd (m - 3) (m + 1 - 1) ≤ 3 := by
      have := Nat.mul_le_mul_left (Nat.gcd (m - 3) (m + 1 - 1)) hkpos
      omega
    have hne3 : Nat.gcd (m - 3) (m + 1 - 1) ≠ 3 := by
      intro hg3; rw [hg3] at h2; rcases h2 with ⟨q, hq⟩; omega
    have hne2 : Nat.gcd (m - 3) (m + 1 - 1) ≠ 2 := by
      intro hg2; rw [hg2] at hk; omega
    have hpos := Nat.gcd_pos_of_pos_left (m + 1 - 1) (show 0 < m - 3 by omega)
    omega

theorem dvd_of_gcd_one_mul {a b M : Nat} (hg : Nat.gcd a M = 1) (hdvd : M ∣ a * b) : M ∣ b := by
  have h1 : Nat.gcd (a * b) (M * b) = b := by
    rw [Nat.gcd_mul_right, hg, Nat.one_mul]
  have h2 : M ∣ Nat.gcd (a * b) (M * b) := Nat.dvd_gcd hdvd (Nat.dvd_mul_right M b)
  rw [h1] at h2
  exact h2

/-- Exact 5-point hyperplane characterization for all m >= 4. -/
theorem hyperplane_eq_five (m : Nat) (hm : m ≥ 4) (x1 x2 x3 x4 : Nat)
    (hx1 : x1 ≤ m - 2) (_hx2 : x2 ≤ m - 1) (hx3 : x3 ≤ m - 1) (hx4 : x4 ≤ MParam m)
    (heq : ((m - 1) * MParam m) * x1 + ((m - 2) * MParam m) * x2 +
           ((m - 2) * MParam m - sParam m * (m - 3)) * x3 +
           ((m - 1) * (m - 3)) * x4 = (m - 2) * (m - 1) * MParam m) :
    (x1, x2, x3, x4) = (1, 0, 0, MParam m) ∨
    (x1, x2, x3, x4) = (0, m - 1, 0, 0) ∨
    (x1, x2, x3, x4) = (0, 0, m - 1, sParam m) ∨
    (x1, x2, x3, x4) = (0, 1, 1, MParam m - 1) ∨
    (x1, x2, x3, x4) = (m - 2, 0, 0, 0) := by
  have hs_pos : 1 ≤ sParam m := sParam_pos m hm
  have hM_def : MParam m = m + sParam m - 1 := rfl
  have hM_pos : 4 ≤ MParam m := MParam_pos m hm
  have hw3_ge : sParam m * (m - 3) ≤ (m - 2) * MParam m := by
    have h1 : m - 3 ≤ m - 2 := by omega
    have h2 : sParam m ≤ MParam m := by omega
    have h := Nat.mul_le_mul h2 h1
    rw [Nat.mul_comm (MParam m) (m - 2)] at h
    exact h
  have heq_nosub :
      (m - 1) * MParam m * x1 + (m - 2) * MParam m * x2 + (m - 2) * MParam m * x3 + (m - 1) * (m - 3) * x4 =
      (m - 2) * (m - 1) * MParam m + sParam m * (m - 3) * x3 := by
    have hsub : ((m - 2) * MParam m - sParam m * (m - 3)) * x3 + sParam m * (m - 3) * x3 = (m - 2) * MParam m * x3 := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hw3_ge]
    omega
  have hM_x4 : (m - 1) * (m - 3) * x4 + sParam m * (m - 3) * x4 = MParam m * (m - 3) * x4 := by
    have hms : (m - 1) + sParam m = MParam m := by omega
    calc (m - 1) * (m - 3) * x4 + sParam m * (m - 3) * x4
        = ((m - 1) + sParam m) * (m - 3) * x4 := by rw [Nat.add_mul, Nat.add_mul]
      _ = MParam m * (m - 3) * x4 := by rw [hms]
  have hdvd_eq :
      MParam m * ((m - 1) * x1 + (m - 2) * x2 + (m - 2) * x3 + (m - 3) * x4) =
      MParam m * ((m - 2) * (m - 1)) + sParam m * (m - 3) * (x3 + x4) := by
    have h1 : MParam m * ((m - 1) * x1 + (m - 2) * x2 + (m - 2) * x3 + (m - 3) * x4) =
              (m - 1) * MParam m * x1 + (m - 2) * MParam m * x2 + (m - 2) * MParam m * x3 + MParam m * (m - 3) * x4 := by
      simp only [Nat.mul_add]
      have a1 : MParam m * ((m - 1) * x1) = (m - 1) * MParam m * x1 := by rw [← Nat.mul_assoc, Nat.mul_comm (MParam m) (m - 1)]
      have a2 : MParam m * ((m - 2) * x2) = (m - 2) * MParam m * x2 := by rw [← Nat.mul_assoc, Nat.mul_comm (MParam m) (m - 2)]
      have a3 : MParam m * ((m - 2) * x3) = (m - 2) * MParam m * x3 := by rw [← Nat.mul_assoc, Nat.mul_comm (MParam m) (m - 2)]
      have a4 : MParam m * ((m - 3) * x4) = MParam m * (m - 3) * x4 := by rw [Nat.mul_assoc]
      omega
    have h2 : MParam m * ((m - 2) * (m - 1)) = (m - 2) * (m - 1) * MParam m := Nat.mul_comm _ _
    have h3 : sParam m * (m - 3) * (x3 + x4) = sParam m * (m - 3) * x3 + sParam m * (m - 3) * x4 := Nat.mul_add _ _ _
    omega
  have hMdvd : MParam m ∣ sParam m * ((m - 3) * (x3 + x4)) := by
    have hsub : sParam m * ((m - 3) * (x3 + x4)) =
        MParam m * ((m - 1) * x1 + (m - 2) * x2 + (m - 2) * x3 + (m - 3) * x4) - MParam m * ((m - 2) * (m - 1)) := by
      rw [← Nat.mul_assoc]; omega
    rw [hsub, ← Nat.mul_sub_left_distrib]
    exact Nat.dvd_mul_right (MParam m) _
  have hMdvd1 : MParam m ∣ (m - 3) * (x3 + x4) := dvd_of_gcd_one_mul (gcd_coprime_s_M m hm) hMdvd
  have hMdvd2 : MParam m ∣ (x3 + x4) := dvd_of_gcd_one_mul (gcd_coprime_m3_M m hm) hMdvd1
  rcases hMdvd2 with ⟨t, ht⟩
  have ht_lt : t < 2 := by
    match Nat.lt_or_ge t 2 with
    | Or.inl h => exact h
    | Or.inr hge =>
      have : MParam m * 2 ≤ MParam m * t := Nat.mul_le_mul_left (MParam m) hge
      omega
  have ht_cases : t = 0 ∨ t = 1 := by omega
  rcases ht_cases with rfl | rfl
  · -- Case 1: x3 + x4 = 0
    have hx30 : x3 = 0 := by omega
    have hx40 : x4 = 0 := by omega
    subst hx30; subst hx40
    simp only [Nat.mul_zero, Nat.add_zero] at heq_nosub
    have hlin : (m - 1) * x1 + (m - 2) * x2 = (m - 2) * (m - 1) := by
      have hfac : MParam m * ((m - 1) * x1 + (m - 2) * x2) = MParam m * ((m - 2) * (m - 1)) := by
        rw [Nat.mul_add]
        have a1 : MParam m * ((m - 1) * x1) = (m - 1) * MParam m * x1 := by rw [← Nat.mul_assoc, Nat.mul_comm (MParam m) (m - 1)]
        have a2 : MParam m * ((m - 2) * x2) = (m - 2) * MParam m * x2 := by rw [← Nat.mul_assoc, Nat.mul_comm (MParam m) (m - 2)]
        have a3 : MParam m * ((m - 2) * (m - 1)) = (m - 2) * (m - 1) * MParam m := Nat.mul_comm _ _
        omega
      exact Nat.eq_of_mul_eq_mul_left (show 0 < MParam m by omega) hfac
    have hdvd_x1 : (m - 2) ∣ (m - 1) * x1 := by
      have heq1 : (m - 1) * x1 = (m - 2) * ((m - 1) - x2) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      rw [heq1]
      exact Nat.dvd_mul_right _ _
    have hgcd12 : Nat.gcd (m - 1) (m - 2) = 1 := by
      have h1 := Nat.gcd_dvd_left (m - 1) (m - 2)
      have h2 := Nat.gcd_dvd_right (m - 1) (m - 2)
      have h1d : Nat.gcd (m - 1) (m - 2) ∣ 1 := by
        have hsub := dvd_sub_of_dvd h1 h2 (by omega)
        have heq : (m - 1) - (m - 2) = 1 := by omega
        rwa [heq] at hsub
      exact Nat.dvd_one.mp h1d
    have hx1_dvd : (m - 2) ∣ x1 := dvd_of_gcd_one_mul hgcd12 hdvd_x1
    rcases hx1_dvd with ⟨r, hr⟩
    have hr_cases : r = 0 ∨ r = 1 := by
      match Nat.lt_or_ge r 2 with
      | Or.inl h => omega
      | Or.inr hge =>
        have : (m - 2) * 2 ≤ (m - 2) * r := Nat.mul_le_mul_left _ hge
        omega
    rcases hr_cases with rfl | rfl
    · have hx1_0 : x1 = 0 := by omega
      have hx2_v : x2 = m - 1 := by
        rw [hx1_0, Nat.mul_zero, Nat.zero_add] at hlin
        exact Nat.eq_of_mul_eq_mul_left (show 0 < m - 2 by omega) hlin
      right; left; rw [hx1_0, hx2_v]
    · have hx1_v : x1 = m - 2 := by omega
      have hx2_0 : x2 = 0 := by
        rw [hx1_v, Nat.mul_comm (m - 1) (m - 2)] at hlin
        have : (m - 2) * x2 = 0 := by omega
        rcases Nat.mul_eq_zero.mp this with h | h
        · omega
        · exact h
      right; right; right; right; rw [hx1_v, hx2_0]
  · -- Case 2: x3 + x4 = MParam m
    have hx34 : x3 + x4 = MParam m := by omega
    have hfac : MParam m * ((m - 1) * x1 + (m - 2) * x2 + (m - 2) * x3 + (m - 3) * x4) =
                MParam m * ((m - 2) * (m - 1) + sParam m * (m - 3)) := by
      rw [hdvd_eq, hx34, Nat.mul_add]
      have : MParam m * (sParam m * (m - 3)) = sParam m * (m - 3) * MParam m := Nat.mul_comm _ _
      omega
    have hlin : (m - 1) * x1 + (m - 2) * x2 + (m - 2) * x3 + (m - 3) * x4 =
                (m - 2) * (m - 1) + sParam m * (m - 3) :=
      Nat.eq_of_mul_eq_mul_left (show 0 < MParam m by omega) hfac
    have hcomb : (m - 2) * x3 + (m - 3) * x4 = x3 + (m - 3) * (m - 1) + sParam m * (m - 3) := by
      have h1 : (m - 2) * x3 = x3 + (m - 3) * x3 := by
        have : m - 2 = 1 + (m - 3) := by omega
        calc (m - 2) * x3 = (1 + (m - 3)) * x3 := by rw [this]
          _ = x3 + (m - 3) * x3 := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (m - 3) * x3 + (m - 3) * x4 = (m - 3) * MParam m := by
        rw [← Nat.mul_add, hx34]
      have h3 : (m - 3) * MParam m = (m - 3) * (m - 1) + sParam m * (m - 3) := by
        have hms : MParam m = (m - 1) + sParam m := by omega
        rw [hms, Nat.mul_add, Nat.mul_comm (m - 3) (sParam m)]
      omega
    have hsmall : (m - 1) * x1 + (m - 2) * x2 + x3 = m - 1 := by
      have hdiff : (m - 2) * (m - 1) = (m - 3) * (m - 1) + (m - 1) := by
        have : m - 2 = (m - 3) + 1 := by omega
        calc (m - 2) * (m - 1) = ((m - 3) + 1) * (m - 1) := by rw [this]
          _ = (m - 3) * (m - 1) + (m - 1) := by rw [Nat.add_mul, Nat.one_mul]
      omega
    by_cases h1 : x1 ≥ 1
    · have hx1_1 : x1 = 1 := by
        match Nat.lt_or_ge x1 2 with
        | Or.inl h => omega
        | Or.inr hge =>
          have : (m - 1) * 2 ≤ (m - 1) * x1 := Nat.mul_le_mul_left _ hge
          omega
      rw [hx1_1, Nat.mul_one] at hsmall
      have hx2_0 : x2 = 0 := by
        have : (m - 2) * x2 = 0 := by omega
        rcases Nat.mul_eq_zero.mp this with h | h <;> omega
      have hx3_0 : x3 = 0 := by omega
      have hx4_M : x4 = MParam m := by omega
      left; rw [hx1_1, hx2_0, hx3_0, hx4_M]
    · have hx1_0 : x1 = 0 := by omega
      rw [hx1_0, Nat.mul_zero, Nat.zero_add] at hsmall
      by_cases h2 : x2 ≥ 1
      · have hx2_1 : x2 = 1 := by
          match Nat.lt_or_ge x2 2 with
          | Or.inl h => omega
          | Or.inr hge =>
            have : (m - 2) * 2 ≤ (m - 2) * x2 := Nat.mul_le_mul_left _ hge
            omega
        rw [hx2_1, Nat.mul_one] at hsmall
        have hx3_1 : x3 = 1 := by omega
        have hx4_v : x4 = MParam m - 1 := by omega
        right; right; right; left; rw [hx1_0, hx2_1, hx3_1, hx4_v]
      · have hx2_0 : x2 = 0 := by omega
        rw [hx2_0, Nat.mul_zero, Nat.zero_add] at hsmall
        have hx3_v : x3 = m - 1 := by omega
        have hx4_s : x4 = sParam m := by omega
        right; right; left; rw [hx1_0, hx2_0, hx3_v, hx4_s]

/-- Construct the FourClassParams for any m >= 4. -/
def paramsGe4 (m : Nat) (hm : m ≥ 4) : FourClassParams where
  n1 := m - 2
  n2 := m - 1
  n3 := m - 1
  n4 := MParam m
  w1 := (m - 1) * MParam m
  w2 := (m - 2) * MParam m
  w3 := (m - 2) * MParam m - sParam m * (m - 3)
  w4 := (m - 1) * (m - 3)
  q := (m - 2) * (m - 1) * MParam m
  onB := fun x =>
    x = (1, 0, 0, MParam m) ∨
    x = (0, m - 1, 0, 0) ∨
    x = (0, 0, m - 1, sParam m)
  hn1 := by omega
  hn2 := by omega
  hn3 := by omega
  hn4 := by have := MParam_pos m hm; omega
  hw4 := Nat.mul_pos (by omega) (by omega)
  hw34 := by
    have hM : MParam m = (m - 1) + sParam m := by unfold MParam; omega
    have hsub : sParam m * (m - 3) + (m - 1) * (m - 3) = MParam m * (m - 3) := by
      rw [← Nat.add_mul, Nat.add_comm (sParam m), ← hM]
    have hgt : MParam m * (m - 3) < (m - 2) * MParam m := by
      rw [Nat.mul_comm (m - 2) (MParam m)]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by have := MParam_pos m hm; omega)
    omega
  hw23 := by
    have hs := sParam_pos m hm
    have hpos : 0 < sParam m * (m - 3) := Nat.mul_pos (by omega) (by omega)
    have hle : sParam m * (m - 3) ≤ (m - 2) * MParam m := by
      have h1 : m - 3 ≤ m - 2 := by omega
      have h2 : sParam m ≤ MParam m := by have := sParam_lt_MParam m hm; omega
      have h := Nat.mul_le_mul h2 h1
      rw [Nat.mul_comm (MParam m) (m - 2)] at h
      exact h
    omega
  hw12 := by
    have hM := MParam_pos m hm
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  hq := by
    have hM := MParam_pos m hm
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  honB_eq := by
    intro x hx
    rcases hx with rfl | rfl | rfl
    · simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      have h1 : (m - 1) * MParam m + (m - 1) * (m - 3) * MParam m =
                (m - 1) * (1 + (m - 3)) * MParam m := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_mul]
      have h2 : 1 + (m - 3) = m - 2 := by omega
      rw [h1, h2, Nat.mul_comm (m - 1) (m - 2)]
    · simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero]
      rw [Nat.mul_assoc, Nat.mul_comm (MParam m) (m - 1), ← Nat.mul_assoc]
    · simp only [Nat.mul_zero, Nat.zero_add]
      have hle : sParam m * (m - 3) ≤ (m - 2) * MParam m := by
        have h1 : m - 3 ≤ m - 2 := by omega
        have h2 : sParam m ≤ MParam m := by have := sParam_lt_MParam m hm; omega
        have h := Nat.mul_le_mul h2 h1; rw [Nat.mul_comm (MParam m) (m - 2)] at h; exact h
      rw [Nat.mul_sub_right_distrib]
      have hcomm : sParam m * (m - 3) * (m - 1) = (m - 1) * (m - 3) * sParam m := by
        rw [Nat.mul_comm (sParam m) (m - 3), Nat.mul_assoc, Nat.mul_comm (sParam m) (m - 1),
            ← Nat.mul_assoc, Nat.mul_comm (m - 3) (m - 1)]
      rw [hcomm, Nat.sub_add_cancel (by
        have := Nat.mul_le_mul_right (m - 1) hle
        rw [hcomm] at this; exact this)]
      rw [Nat.mul_assoc, Nat.mul_comm (MParam m) (m - 1), ← Nat.mul_assoc]
  hgrand := by
    have h1 : (m - 1) * MParam m * (m - 2) = (m - 2) * (m - 1) * MParam m := by
      rw [Nat.mul_comm ((m - 1) * MParam m) (m - 2), ← Nat.mul_assoc]
    have h2 : 0 < (m - 2) * MParam m * (m - 1) := by
      have hM := MParam_pos m hm
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    omega

/-- Exact 4 voter types for paramsGe4 m. -/
theorem paramsGe4_exactVoterTypes (m : Nat) (hm : m ≥ 4) :
    hasExactVoterTypes (paramsGe4 m hm).toSimpleGame 4 := by
  apply (paramsGe4 m hm).exactVoterTypes
  · refine ⟨0, 0, 0, MParam m, by simp [paramsGe4]; omega, by simp [paramsGe4]; omega,
            by simp [paramsGe4], by simp [paramsGe4], Or.inl rfl⟩
  · refine ⟨0, m - 2, 0, 0, by simp [paramsGe4], by simp [paramsGe4]; omega,
            by simp [paramsGe4]; omega, by simp [paramsGe4], ?_⟩
    right; left
    have : m - 2 + 1 = m - 1 := by omega
    rw [this]
  · refine ⟨0, 0, m - 2, sParam m, by simp [paramsGe4], by simp [paramsGe4],
            by simp [paramsGe4]; omega, by simp [paramsGe4]; exact sParam_lt_MParam m hm, ?_⟩
    right; right
    have : m - 2 + 1 = m - 1 := by omega
    rw [this]

/-- Proof of (m - 1)-trade robustness for paramsGe4 m (m >= 4). -/
theorem paramsGe4_kTradeRobust (m : Nat) (hm : m ≥ 4) :
    isKTradeRobust (paramsGe4 m hm).toSimpleGame (m - 1) := by
  intro j hj1 hjk ⟨X, Y, htr, hW, hL⟩
  let P := paramsGe4 m hm
  have hH := P.trade_on_hyperplane htr hW hL
  rcases hH with ⟨hXon, hYon⟩
  have hX_cls : ∀ i : Fin j,
      P.typeVec (X i) = (1, 0, 0, MParam m) ∨
      P.typeVec (X i) = (0, m - 1, 0, 0) ∨
      P.typeVec (X i) = (0, 0, m - 1, sParam m) :=
    fun i => (hXon i).2
  have hY_cls : ∀ i : Fin j,
      P.typeVec (Y i) = (0, 1, 1, MParam m - 1) ∨
      P.typeVec (Y i) = (m - 2, 0, 0, 0) := by
    intro i
    have hb := P.typeVec_bounds (Y i)
    have hweq := (hYon i).1
    have hnotB := (hYon i).2
    have hfive := hyperplane_eq_five m hm (P.c1 (Y i)) (P.c2 (Y i)) (P.c3 (Y i)) (P.c4 (Y i))
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hweq
    rcases hfive with h1 | h2 | h3 | h4 | h5
    · exact False.elim (hnotB (Or.inl h1))
    · exact False.elim (hnotB (Or.inr (Or.inl h2)))
    · exact False.elim (hnotB (Or.inr (Or.inr h3)))
    · exact Or.inl h4
    · exact Or.inr h5
  let a1 := countTrue j (fun i => decide (P.c1 (X i) = 1))
  let a2 := countTrue j (fun i => decide (P.c2 (X i) = m - 1))
  let a3 := countTrue j (fun i => decide (P.c3 (X i) = m - 1))
  let b1 := countTrue j (fun i => decide (P.c2 (Y i) = 1))
  let b2 := countTrue j (fun i => decide (P.c1 (Y i) = m - 2))
  have ha_sum : a1 + a2 + a3 = j := by
    unfold a1 a2 a3 countTrue
    rw [← finSum_add, ← finSum_add]
    have h1 : ∀ i : Fin j,
        (if decide (P.c1 (X i) = 1) = true then 1 else 0) +
        (if decide (P.c2 (X i) = m - 1) = true then 1 else 0) +
        (if decide (P.c3 (X i) = m - 1) = true then 1 else 0) = 1 := by
      intro i
      rcases hX_cls i with h | h | h
      · have e1 : P.c1 (X i) = 1 := congrArg Prod.fst h
        have e2 : P.c2 (X i) = 0 := congrArg (fun t => t.2.1) h
        have e3 : P.c3 (X i) = 0 := congrArg (fun t => t.2.2.1) h
        simp [e1, e2, e3, show ¬ (0 = m - 1) by omega]
      · have e1 : P.c1 (X i) = 0 := congrArg Prod.fst h
        have e2 : P.c2 (X i) = m - 1 := congrArg (fun t => t.2.1) h
        have e3 : P.c3 (X i) = 0 := congrArg (fun t => t.2.2.1) h
        simp [e1, e2, e3, show ¬ (0 = m - 1) by omega]
      · have e1 : P.c1 (X i) = 0 := congrArg Prod.fst h
        have e2 : P.c2 (X i) = 0 := congrArg (fun t => t.2.1) h
        have e3 : P.c3 (X i) = m - 1 := congrArg (fun t => t.2.2.1) h
        simp [e1, e2, e3, show ¬ (0 = m - 1) by omega]
    rw [finSum_congr h1, finSum_const, Nat.mul_one]
  have hb_sum : b1 + b2 = j := by
    unfold b1 b2 countTrue
    rw [← finSum_add]
    have h1 : ∀ i : Fin j,
        (if decide (P.c2 (Y i) = 1) = true then 1 else 0) +
        (if decide (P.c1 (Y i) = m - 2) = true then 1 else 0) = 1 := by
      intro i
      rcases hY_cls i with h | h
      · have e1 : P.c1 (Y i) = 0 := congrArg Prod.fst h
        have e2 : P.c2 (Y i) = 1 := congrArg (fun t => t.2.1) h
        simp [e1, e2, show ¬ (0 = m - 2) by omega]
      · have e1 : P.c1 (Y i) = m - 2 := congrArg Prod.fst h
        have e2 : P.c2 (Y i) = 0 := congrArg (fun t => t.2.1) h
        simp [e1, e2]
    rw [finSum_congr h1, finSum_const, Nat.mul_one]
  rcases P.trade_class_sums htr with ⟨hs1, hs2, hs3, _⟩
  have hc1_eq : a1 = (m - 2) * b2 := by
    have hX1 : finSum j (fun i => P.c1 (X i)) = a1 := by
      unfold a1 countTrue
      apply finSum_congr; intro i
      rcases hX_cls i with h | h | h
      · have e1 : P.c1 (X i) = 1 := congrArg Prod.fst h; simp [e1]
      · have e1 : P.c1 (X i) = 0 := congrArg Prod.fst h; simp [e1]
      · have e1 : P.c1 (X i) = 0 := congrArg Prod.fst h; simp [e1]
    have hY1 : finSum j (fun i => P.c1 (Y i)) = (m - 2) * b2 := by
      unfold b2 countTrue
      rw [← finSum_mul_left]
      apply finSum_congr; intro i
      rcases hY_cls i with h | h
      · have e1 : P.c1 (Y i) = 0 := congrArg Prod.fst h
        simp [e1, show ¬ (0 = m - 2) by omega]
      · have e1 : P.c1 (Y i) = m - 2 := congrArg Prod.fst h; simp [e1]
    omega
  have hc2_eq : (m - 1) * a2 = b1 := by
    have hX2 : finSum j (fun i => P.c2 (X i)) = (m - 1) * a2 := by
      unfold a2 countTrue
      rw [← finSum_mul_left]
      apply finSum_congr; intro i
      rcases hX_cls i with h | h | h
      · have e2 : P.c2 (X i) = 0 := congrArg (fun t => t.2.1) h
        simp [e2, show ¬ (0 = m - 1) by omega]
      · have e2 : P.c2 (X i) = m - 1 := congrArg (fun t => t.2.1) h; simp [e2]
      · have e2 : P.c2 (X i) = 0 := congrArg (fun t => t.2.1) h
        simp [e2, show ¬ (0 = m - 1) by omega]
    have hY2 : finSum j (fun i => P.c2 (Y i)) = b1 := by
      unfold b1 countTrue
      apply finSum_congr; intro i
      rcases hY_cls i with h | h
      · have e2 : P.c2 (Y i) = 1 := congrArg (fun t => t.2.1) h; simp [e2]
      · have e2 : P.c2 (Y i) = 0 := congrArg (fun t => t.2.1) h; simp [e2]
    omega
  have hc3_eq : (m - 1) * a3 = b1 := by
    have hX3 : finSum j (fun i => P.c3 (X i)) = (m - 1) * a3 := by
      unfold a3 countTrue
      rw [← finSum_mul_left]
      apply finSum_congr; intro i
      rcases hX_cls i with h | h | h
      · have e3 : P.c3 (X i) = 0 := congrArg (fun t => t.2.2.1) h
        simp [e3, show ¬ (0 = m - 1) by omega]
      · have e3 : P.c3 (X i) = 0 := congrArg (fun t => t.2.2.1) h
        simp [e3, show ¬ (0 = m - 1) by omega]
      · have e3 : P.c3 (X i) = m - 1 := congrArg (fun t => t.2.2.1) h; simp [e3]
    have hY3 : finSum j (fun i => P.c3 (Y i)) = b1 := by
      unfold b1 countTrue
      apply finSum_congr; intro i
      rcases hY_cls i with h | h
      · have e2 : P.c2 (Y i) = 1 := congrArg (fun t => t.2.1) h
        have e3 : P.c3 (Y i) = 1 := congrArg (fun t => t.2.2.1) h
        simp [e2, e3]
      · have e2 : P.c2 (Y i) = 0 := congrArg (fun t => t.2.1) h
        have e3 : P.c3 (Y i) = 0 := congrArg (fun t => t.2.2.1) h
        simp [e2, e3]
    omega
  have ha23 : a2 = a3 := Nat.eq_of_mul_eq_mul_left (show 0 < m - 1 by omega) (by omega)
  have hb2_eq_a2 : b2 = a2 := by
    have hmul : (m - 3) * b2 = (m - 3) * a2 := by
      have h1 : (m - 2) * b2 = (m - 3) * b2 + b2 := by
        have : m - 2 = (m - 3) + 1 := by omega
        calc (m - 2) * b2 = ((m - 3) + 1) * b2 := by rw [this]
          _ = (m - 3) * b2 + b2 := by rw [Nat.add_mul, Nat.one_mul]
      have h2 : (m - 1) * a2 = (m - 3) * a2 + 2 * a2 := by
        have : m - 1 = (m - 3) + 2 := by omega
        calc (m - 1) * a2 = ((m - 3) + 2) * a2 := by rw [this]
          _ = (m - 3) * a2 + 2 * a2 := by rw [Nat.add_mul]
      omega
    exact Nat.eq_of_mul_eq_mul_left (show 0 < m - 3 by omega) hmul
  have hj_eq : j = m * a2 := by
    have : (m - 1) * a2 + a2 = m * a2 := by
      have hm1 : m = (m - 1) + 1 := by omega
      calc (m - 1) * a2 + a2 = ((m - 1) + 1) * a2 := by rw [Nat.add_mul, Nat.one_mul]
        _ = m * a2 := by rw [← hm1]
    omega
  have ha2_pos : 1 ≤ a2 := by
    cases ha2 : a2 with
    | zero => rw [ha2, Nat.mul_zero] at hj_eq; omega
    | succ _ => omega
  have hj_ge : m ≤ j := by
    rw [hj_eq]
    calc m = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * a2 := Nat.mul_le_mul_left m ha2_pos
  omega

/-- Explicit coalition-level m-trade certifying failure of m-trade robustness for paramsGe4 m (m >= 4). -/
theorem paramsGe4_not_mTradeRobust (m : Nat) (hm : m ≥ 4) :
    hasTradeOfLength (paramsGe4 m hm).toSimpleGame m := by
  let P := paramsGe4 m hm
  have hPn1 : P.n1 = m - 2 := rfl
  have hPn2 : P.n2 = m - 1 := rfl
  have hPn3 : P.n3 = m - 1 := rfl
  have hPn4 : P.n4 = MParam m := rfl
  have hM_def : MParam m = m + sParam m - 1 := rfl
  have hs_pos : 1 ≤ sParam m := sParam_pos m hm
  have hs_lt : sParam m + 1 ≤ MParam m := sParam_lt_MParam m hm
  let X : Fin m → Coalition P.N := fun i p =>
    if i.val < m - 2 then
      if p.val < P.n1 then decide (p.val = i.val)
      else if p.val < P.n1 + P.n2 + P.n3 then false
      else true
    else if i.val = m - 2 then
      if p.val < P.n1 then false
      else if p.val < P.n1 + P.n2 then true
      else false
    else
      if p.val < P.n1 + P.n2 then false
      else if p.val < P.n1 + P.n2 + P.n3 then true
      else decide (p.val - (P.n1 + P.n2 + P.n3) < sParam m)
  let Y : Fin m → Coalition P.N := fun i p =>
    if i.val < m - 1 then
      if p.val < P.n1 then false
      else if p.val < P.n1 + P.n2 then decide (p.val - P.n1 = i.val)
      else if p.val < P.n1 + P.n2 + P.n3 then decide (p.val - (P.n1 + P.n2) = i.val)
      else decide (p.val - (P.n1 + P.n2 + P.n3) ≠ sParam m + i.val)
    else
      decide (p.val < P.n1)
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro p
    by_cases hp1 : p.val < P.n1
    · have hX : countTrue m (fun i => X i p) = 1 := by
        have h : ∀ i : Fin m,
            (if X i p = true then 1 else 0) = (if decide (i.val = p.val) = true then 1 else 0) := by
          intro i
          dsimp only [X]
          by_cases hi : i.val < m - 2
          · simp only [hi, ↓reduceIte, hp1]
            by_cases heq : i.val = p.val
            · simp [heq]
            · simp [heq, Ne.symm heq]
          · have hne : i.val ≠ p.val := by omega
            by_cases hi2 : i.val = m - 2
            · simp [hi2, hp1]; omega
            · have hp12 : p.val < P.n1 + P.n2 := by omega
              simp [hi, hi2, hp12, hne]
        unfold countTrue
        rw [finSum_congr h]
        exact countTrue_val_eq m p.val (by omega)
      have hY : countTrue m (fun i => Y i p) = 1 := by
        have h : ∀ i : Fin m,
            (if Y i p = true then 1 else 0) = (if decide (i.val = m - 1) = true then 1 else 0) := by
          intro i
          dsimp only [Y]
          have := i.isLt
          by_cases hi : i.val < m - 1
          · simp [hi, hp1, show i.val ≠ m - 1 by omega]
          · have hi_eq : i.val = m - 1 := by omega
            simp [hp1, hi_eq]
        unfold countTrue
        rw [finSum_congr h]
        exact countTrue_val_eq m (m - 1) (by omega)
      rw [hX, hY]
    · by_cases hp2 : p.val < P.n1 + P.n2
      · have hX : countTrue m (fun i => X i p) = 1 := by
          have h : ∀ i : Fin m,
              (if X i p = true then 1 else 0) = (if decide (i.val = m - 2) = true then 1 else 0) := by
            intro i
            dsimp only [X]
            by_cases hi : i.val < m - 2
            · have hp123 : p.val < P.n1 + P.n2 + P.n3 := by omega
              simp [hi, hp1, hp123, show i.val ≠ m - 2 by omega]
            · by_cases hi2 : i.val = m - 2
              · simp [hi2, hp1, hp2]
              · simp [hi, hi2, hp2]
          unfold countTrue
          rw [finSum_congr h]
          exact countTrue_val_eq m (m - 2) (by omega)
        have hY : countTrue m (fun i => Y i p) = 1 := by
          have h : ∀ i : Fin m,
              (if Y i p = true then 1 else 0) =
              (if decide (i.val = p.val - P.n1) = true then 1 else 0) := by
            intro i
            dsimp only [Y]
            by_cases hi : i.val < m - 1
            · simp only [hi, ↓reduceIte, hp1, hp2]
              by_cases heq : i.val = p.val - P.n1
              · simp [heq]
              · simp [heq, Ne.symm heq]
            · have hne : i.val ≠ p.val - P.n1 := by omega
              simp [hi, hp1, hne]
          unfold countTrue
          rw [finSum_congr h]
          exact countTrue_val_eq m (p.val - P.n1) (by omega)
        rw [hX, hY]
      · by_cases hp3 : p.val < P.n1 + P.n2 + P.n3
        · have hX : countTrue m (fun i => X i p) = 1 := by
            have h : ∀ i : Fin m,
                (if X i p = true then 1 else 0) = (if decide (i.val = m - 1) = true then 1 else 0) := by
              intro i
              dsimp only [X]
              have := i.isLt
              by_cases hi : i.val < m - 2
              · simp [hi, hp1, hp3, show i.val ≠ m - 1 by omega]
              · by_cases hi2 : i.val = m - 2
                · simp [hi2, hp1, hp2]; omega
                · have hi_eq : i.val = m - 1 := by omega
                  simp [hi, hi2, hp2, hp3]; simp [hi_eq]
            unfold countTrue
            rw [finSum_congr h]
            exact countTrue_val_eq m (m - 1) (by omega)
          have hY : countTrue m (fun i => Y i p) = 1 := by
            have h : ∀ i : Fin m,
                (if Y i p = true then 1 else 0) =
                (if decide (i.val = p.val - (P.n1 + P.n2)) = true then 1 else 0) := by
              intro i
              dsimp only [Y]
              by_cases hi : i.val < m - 1
              · simp only [hi, ↓reduceIte, hp1, hp2, hp3]
                by_cases heq : i.val = p.val - (P.n1 + P.n2)
                · simp [heq]
                · simp [heq, Ne.symm heq]
              · have hne : i.val ≠ p.val - (P.n1 + P.n2) := by omega
                simp [hi, hp1, hne]
            unfold countTrue
            rw [finSum_congr h]
            exact countTrue_val_eq m (p.val - (P.n1 + P.n2)) (by omega)
          rw [hX, hY]
        · have hk_lt : p.val - (P.n1 + P.n2 + P.n3) < MParam m := by
            have hpN : p.val < P.n1 + P.n2 + P.n3 + P.n4 := p.isLt
            omega
          by_cases hks : p.val - (P.n1 + P.n2 + P.n3) < sParam m
          · have hX : countTrue m (fun i => X i p) = m - 1 := by
              have h : ∀ i : Fin m,
                  (if X i p = true then 1 else 0) = (if decide (i.val ≠ m - 2) = true then 1 else 0) := by
                intro i
                dsimp only [X]
                by_cases hi : i.val < m - 2
                · simp [hi, hp1, hp3, show i.val ≠ m - 2 by omega]
                · by_cases hi2 : i.val = m - 2
                  · simp [hi2, hp1, hp2]
                  · simp [hi, hi2, hp2, hp3, hks]
              unfold countTrue
              rw [finSum_congr h]
              exact countTrue_val_ne m (m - 2) (by omega)
            have hY : countTrue m (fun i => Y i p) = m - 1 := by
              have h : ∀ i : Fin m,
                  (if Y i p = true then 1 else 0) = (if decide (i.val < m - 1) = true then 1 else 0) := by
                intro i
                dsimp only [Y]
                by_cases hi : i.val < m - 1
                · have hne : p.val - (P.n1 + P.n2 + P.n3) ≠ sParam m + i.val := by omega
                  simp [hi, hp1, hp2, hp3, hne]
                · simp [hi, hp1]
              unfold countTrue
              rw [finSum_congr h]
              exact countTrue_lt m (m - 1) (by omega)
            rw [hX, hY]
          · have hX : countTrue m (fun i => X i p) = m - 2 := by
              have h : ∀ i : Fin m,
                  (if X i p = true then 1 else 0) = (if decide (i.val < m - 2) = true then 1 else 0) := by
                intro i
                dsimp only [X]
                by_cases hi : i.val < m - 2
                · simp [hi, hp1, hp3]
                · by_cases hi2 : i.val = m - 2
                  · simp [hi2, hp1, hp2]
                  · simp [hi, hi2, hp2, hp3, hks]
              unfold countTrue
              rw [finSum_congr h]
              exact countTrue_lt m (m - 2) (by omega)
            have hY : countTrue m (fun i => Y i p) = m - 2 := by
              have hks_lt : p.val - (P.n1 + P.n2 + P.n3) - sParam m < m - 1 := by omega
              have hsum : countTrue m (fun i => Y i p) +
                          countTrue m (fun i => decide (i.val = p.val - (P.n1 + P.n2 + P.n3) - sParam m)) =
                          countTrue m (fun i => decide (i.val < m - 1)) := by
                unfold countTrue
                rw [← finSum_add]
                apply finSum_congr
                intro i
                dsimp only [Y]
                by_cases hi : i.val < m - 1
                · simp only [hi, ↓reduceIte, hp1, hp2, hp3]
                  by_cases heq : i.val = p.val - (P.n1 + P.n2 + P.n3) - sParam m
                  · have hd1 : decide (p.val - (P.n1 + P.n2 + P.n3) ≠ sParam m + i.val) = false :=
                      decide_eq_false (by omega)
                    have hd2 : decide (i.val = p.val - (P.n1 + P.n2 + P.n3) - sParam m) = true :=
                      decide_eq_true heq
                    simp only [hd1, hd2]
                    decide
                  · have hd1 : decide (p.val - (P.n1 + P.n2 + P.n3) ≠ sParam m + i.val) = true :=
                      decide_eq_true (by omega)
                    have hd2 : decide (i.val = p.val - (P.n1 + P.n2 + P.n3) - sParam m) = false :=
                      decide_eq_false heq
                    simp only [hd1, hd2]
                    decide
                · have hne : i.val ≠ p.val - (P.n1 + P.n2 + P.n3) - sParam m := by omega
                  simp [hi, hp1, hne]
              rw [countTrue_val_eq m (p.val - (P.n1 + P.n2 + P.n3) - sParam m) (by omega),
                  countTrue_lt m (m - 1) (by omega)] at hsum
              omega
            rw [hX, hY]
  · intro i
    right
    unfold FourClassParams.typeVec
    by_cases hi : i.val < m - 2
    · left
      have hc1 : P.c1 (X i) = 1 := by
        calc P.c1 (X i)
            = countTrue P.n1 (fun k => decide (k.val = i.val)) := by
              unfold FourClassParams.c1 countTrue
              apply finSum_congr; intro k; dsimp only [X]; simp [hi, k.isLt]
          _ = 1 := countTrue_val_eq P.n1 i.val (by omega)
      have hc2 : P.c2 (X i) = 0 := by
        calc P.c2 (X i)
            = finSum P.n2 (fun _ => 0) := by
              unfold FourClassParams.c2 countTrue
              apply finSum_congr; intro k; dsimp only [X]
              have ha : ¬ (P.n1 + k.val < P.n1) := by omega
              have hb : P.n1 + k.val < P.n1 + P.n2 + P.n3 := by have := k.isLt; omega
              simp [hi, ha, hb]
          _ = 0 := finSum_zero P.n2
      have hc3 : P.c3 (X i) = 0 := by
        calc P.c3 (X i)
            = finSum P.n3 (fun _ => 0) := by
              unfold FourClassParams.c3 countTrue
              apply finSum_congr; intro k; dsimp only [X]
              have ha : ¬ (P.n1 + P.n2 + k.val < P.n1) := by omega
              have hb : P.n1 + P.n2 + k.val < P.n1 + P.n2 + P.n3 := by have := k.isLt; omega
              simp [hi, ha, hb]
          _ = 0 := finSum_zero P.n3
      have hc4 : P.c4 (X i) = MParam m := by
        calc P.c4 (X i)
            = finSum P.n4 (fun _ => 1) := by
              unfold FourClassParams.c4 countTrue
              apply finSum_congr; intro k; dsimp only [X]
              have ha : ¬ (P.n1 + P.n2 + P.n3 + k.val < P.n1) := by omega
              have hb : ¬ (P.n1 + P.n2 + P.n3 + k.val < P.n1 + P.n2 + P.n3) := by omega
              simp [hi, ha, hb]
          _ = MParam m := by rw [finSum_const, Nat.mul_one]; exact hPn4
      rw [hc1, hc2, hc3, hc4]
    · by_cases hi2 : i.val = m - 2
      · right; left
        have hc1 : P.c1 (X i) = 0 := by
          calc P.c1 (X i)
              = finSum P.n1 (fun _ => 0) := by
                unfold FourClassParams.c1 countTrue
                apply finSum_congr; intro k; dsimp only [X]; simp [hi2, k.isLt]
            _ = 0 := finSum_zero P.n1
        have hc2 : P.c2 (X i) = m - 1 := by
          calc P.c2 (X i)
              = finSum P.n2 (fun _ => 1) := by
                unfold FourClassParams.c2 countTrue
                apply finSum_congr; intro k; dsimp only [X]
                have ha : ¬ (P.n1 + k.val < P.n1) := by omega
                have hb : P.n1 + k.val < P.n1 + P.n2 := by have := k.isLt; omega
                simp [hi2, ha, hb]
            _ = m - 1 := by rw [finSum_const, Nat.mul_one]; exact hPn2
        have hc3 : P.c3 (X i) = 0 := by
          calc P.c3 (X i)
              = finSum P.n3 (fun _ => 0) := by
                unfold FourClassParams.c3 countTrue
                apply finSum_congr; intro k; dsimp only [X]
                have ha : ¬ (P.n1 + P.n2 + k.val < P.n1) := by omega
                have hb : ¬ (P.n1 + P.n2 + k.val < P.n1 + P.n2) := by omega
                simp [hi2, ha, hb]
            _ = 0 := finSum_zero P.n3
        have hc4 : P.c4 (X i) = 0 := by
          calc P.c4 (X i)
              = finSum P.n4 (fun _ => 0) := by
                unfold FourClassParams.c4 countTrue
                apply finSum_congr; intro k; dsimp only [X]
                have ha : ¬ (P.n1 + P.n2 + P.n3 + k.val < P.n1) := by omega
                have hb : ¬ (P.n1 + P.n2 + P.n3 + k.val < P.n1 + P.n2) := by omega
                simp [hi2, ha, hb]
            _ = 0 := finSum_zero P.n4
        rw [hc1, hc2, hc3, hc4]
      · right; right
        have hc1 : P.c1 (X i) = 0 := by
          calc P.c1 (X i)
              = finSum P.n1 (fun _ => 0) := by
                unfold FourClassParams.c1 countTrue
                apply finSum_congr; intro k; dsimp only [X]
                have ha : k.val < P.n1 + P.n2 := by have := k.isLt; omega
                simp [hi, hi2, ha]
            _ = 0 := finSum_zero P.n1
        have hc2 : P.c2 (X i) = 0 := by
          calc P.c2 (X i)
              = finSum P.n2 (fun _ => 0) := by
                unfold FourClassParams.c2 countTrue
                apply finSum_congr; intro k; dsimp only [X]
                have ha : P.n1 + k.val < P.n1 + P.n2 := by have := k.isLt; omega
                simp [hi, hi2, ha]
            _ = 0 := finSum_zero P.n2
        have hc3 : P.c3 (X i) = m - 1 := by
          calc P.c3 (X i)
              = finSum P.n3 (fun _ => 1) := by
                unfold FourClassParams.c3 countTrue
                apply finSum_congr; intro k; dsimp only [X]
                have ha : ¬ (P.n1 + P.n2 + k.val < P.n1 + P.n2) := by omega
                have hb : P.n1 + P.n2 + k.val < P.n1 + P.n2 + P.n3 := by have := k.isLt; omega
                simp [hi, hi2, ha, hb]
            _ = m - 1 := by rw [finSum_const, Nat.mul_one]; exact hPn3
        have hc4 : P.c4 (X i) = sParam m := by
          calc P.c4 (X i)
              = countTrue P.n4 (fun k => decide (k.val < sParam m)) := by
                unfold FourClassParams.c4 countTrue
                apply finSum_congr; intro k; dsimp only [X]
                have ha : ¬ (P.n1 + P.n2 + P.n3 + k.val < P.n1 + P.n2) := by omega
                have hb : ¬ (P.n1 + P.n2 + P.n3 + k.val < P.n1 + P.n2 + P.n3) := by omega
                have hsub : P.n1 + P.n2 + P.n3 + k.val - (P.n1 + P.n2 + P.n3) = k.val := by omega
                simp [hi, hi2, ha, hb, hsub]
            _ = sParam m := countTrue_lt P.n4 (sParam m) (by omega)
        rw [hc1, hc2, hc3, hc4]
  · intro i hWY
    by_cases hi : i.val < m - 1
    · have htv : P.typeVec (Y i) = (0, 1, 1, MParam m - 1) := by
        unfold FourClassParams.typeVec
        have hc1 : P.c1 (Y i) = 0 := by
          calc P.c1 (Y i)
              = finSum P.n1 (fun _ => 0) := by
                unfold FourClassParams.c1 countTrue
                apply finSum_congr; intro k; dsimp only [Y]; simp [hi, k.isLt]
            _ = 0 := finSum_zero P.n1
        have hc2 : P.c2 (Y i) = 1 := by
          calc P.c2 (Y i)
              = countTrue P.n2 (fun k => decide (k.val = i.val)) := by
                unfold FourClassParams.c2 countTrue
                apply finSum_congr; intro k; dsimp only [Y]
                have ha : ¬ (P.n1 + k.val < P.n1) := by omega
                have hb : P.n1 + k.val < P.n1 + P.n2 := by have := k.isLt; omega
                have hsub : P.n1 + k.val - P.n1 = k.val := by omega
                simp [hi, ha, hb, hsub]
            _ = 1 := countTrue_val_eq P.n2 i.val (by omega)
        have hc3 : P.c3 (Y i) = 1 := by
          calc P.c3 (Y i)
              = countTrue P.n3 (fun k => decide (k.val = i.val)) := by
                unfold FourClassParams.c3 countTrue
                apply finSum_congr; intro k; dsimp only [Y]
                have ha : ¬ (P.n1 + P.n2 + k.val < P.n1) := by omega
                have hb : ¬ (P.n1 + P.n2 + k.val < P.n1 + P.n2) := by omega
                have hc : P.n1 + P.n2 + k.val < P.n1 + P.n2 + P.n3 := by have := k.isLt; omega
                have hsub : P.n1 + P.n2 + k.val - (P.n1 + P.n2) = k.val := by omega
                simp [hi, ha, hb, hc, hsub]
            _ = 1 := countTrue_val_eq P.n3 i.val (by omega)
        have hc4 : P.c4 (Y i) = MParam m - 1 := by
          calc P.c4 (Y i)
              = countTrue P.n4 (fun k => decide (k.val ≠ sParam m + i.val)) := by
                unfold FourClassParams.c4 countTrue
                apply finSum_congr; intro k; dsimp only [Y]
                have ha : ¬ (P.n1 + P.n2 + P.n3 + k.val < P.n1) := by omega
                have hb : ¬ (P.n1 + P.n2 + P.n3 + k.val < P.n1 + P.n2) := by omega
                have hc : ¬ (P.n1 + P.n2 + P.n3 + k.val < P.n1 + P.n2 + P.n3) := by omega
                have hsub : P.n1 + P.n2 + P.n3 + k.val - (P.n1 + P.n2 + P.n3) = k.val := by omega
                simp [hi, ha, hb, hc, hsub]
            _ = MParam m - 1 := by
                rw [countTrue_val_ne P.n4 (sParam m + i.val) (by omega), hPn4]
        rw [hc1, hc2, hc3, hc4]
      change P.W (Y i) at hWY
      unfold FourClassParams.W at hWY
      rw [htv] at hWY
      rcases hWY with hgt | hb
      · unfold FourClassParams.weightOf at hgt
        simp only [P, paramsGe4, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hgt
        have hle : sParam m * (m - 3) ≤ (m - 2) * MParam m := by
          have h1 : m - 3 ≤ m - 2 := by omega
          have h2 : sParam m ≤ MParam m := by omega
          have h := Nat.mul_le_mul h2 h1; rw [Nat.mul_comm (MParam m) (m - 2)] at h; exact h
        have heq_w : (m - 2) * MParam m + ((m - 2) * MParam m - sParam m * (m - 3)) + (m - 1) * (m - 3) * (MParam m - 1) =
                     (m - 2) * (m - 1) * MParam m := by
          have h1 : (m - 1) * (m - 3) * (MParam m - 1) + (m - 1) * (m - 3) = (m - 1) * (m - 3) * MParam m := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel (by have := MParam_pos m hm; omega)]
          have h2 : (m - 1) * (m - 3) + sParam m * (m - 3) = MParam m * (m - 3) := by
            rw [← Nat.add_mul]; congr 1; omega
          have h3 : (m - 2) * MParam m + (m - 2) * MParam m + (m - 1) * (m - 3) * MParam m =
                    (m - 2) * (m - 1) * MParam m + MParam m * (m - 3) := by
            have ha : (m - 2) * (m - 1) = (m - 1) * (m - 3) + (m - 1) := by
              have : m - 2 = (m - 3) + 1 := by omega
              calc (m - 2) * (m - 1) = ((m - 3) + 1) * (m - 1) := by rw [this]
                _ = (m - 1) * (m - 3) + (m - 1) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m - 3) (m - 1)]
            rw [ha, Nat.add_mul]
            have hb : (m - 2) + (m - 2) = (m - 1) + (m - 3) := by omega
            have hc : (m - 2) * MParam m + (m - 2) * MParam m = ((m - 2) + (m - 2)) * MParam m := (Nat.add_mul _ _ _).symm
            rw [hc, hb, Nat.add_mul, Nat.mul_comm (MParam m) (m - 3)]
            omega
          omega
        omega
      · rcases hb with h | h | h <;> simp at h <;> omega
    · have htv : P.typeVec (Y i) = (m - 2, 0, 0, 0) := by
        unfold FourClassParams.typeVec
        have hc1 : P.c1 (Y i) = m - 2 := by
          calc P.c1 (Y i)
              = finSum P.n1 (fun _ => 1) := by
                unfold FourClassParams.c1 countTrue
                apply finSum_congr; intro k; dsimp only [Y]; simp [hi, k.isLt]
            _ = m - 2 := by rw [finSum_const, Nat.mul_one]; exact hPn1
        have hc2 : P.c2 (Y i) = 0 := by
          calc P.c2 (Y i)
              = finSum P.n2 (fun _ => 0) := by
                unfold FourClassParams.c2 countTrue
                apply finSum_congr; intro k; dsimp only [Y]
                simp [hi, show ¬ (P.n1 + k.val < P.n1) by omega]
            _ = 0 := finSum_zero P.n2
        have hc3 : P.c3 (Y i) = 0 := by
          calc P.c3 (Y i)
              = finSum P.n3 (fun _ => 0) := by
                unfold FourClassParams.c3 countTrue
                apply finSum_congr; intro k; dsimp only [Y]
                simp [hi, show ¬ (P.n1 + P.n2 + k.val < P.n1) by omega]
            _ = 0 := finSum_zero P.n3
        have hc4 : P.c4 (Y i) = 0 := by
          calc P.c4 (Y i)
              = finSum P.n4 (fun _ => 0) := by
                unfold FourClassParams.c4 countTrue
                apply finSum_congr; intro k; dsimp only [Y]
                simp [hi, show ¬ (P.n1 + P.n2 + P.n3 + k.val < P.n1) by omega]
            _ = 0 := finSum_zero P.n4
        rw [hc1, hc2, hc3, hc4]
      change P.W (Y i) at hWY
      unfold FourClassParams.W at hWY
      rw [htv] at hWY
      rcases hWY with hgt | hb
      · unfold FourClassParams.weightOf at hgt
        simp only [P, paramsGe4, Nat.mul_zero, Nat.add_zero] at hgt
        have : (m - 1) * MParam m * (m - 2) = (m - 2) * (m - 1) * MParam m := by
          rw [Nat.mul_comm ((m - 1) * MParam m) (m - 2), ← Nat.mul_assoc]
        omega
      · rcases hb with h | h | h <;> simp at h <;> omega

/-! ## Section 5: The Base Case k = 2 (m = 3) with t = 4 and N = 11 Voters -/

def paramsK2 : FourClassParams where
  n1 := 2
  n2 := 3
  n3 := 3
  n4 := 3
  w1 := 15
  w2 := 11
  w3 := 6
  w4 := 1
  q := 33
  onB := fun x => x = (0, 3, 0, 0) ∨ x = (1, 0, 3, 0) ∨ x = (2, 0, 0, 3)
  hn1 := by omega
  hn2 := by omega
  hn3 := by omega
  hn4 := by omega
  hw4 := by omega
  hw34 := by omega
  hw23 := by omega
  hw12 := by omega
  hq := by omega
  honB_eq := by intro x hx; rcases hx with rfl | rfl | rfl <;> decide
  hgrand := by decide

theorem hyperplane_eq_four_k2 (x1 x2 x3 x4 : Nat)
    (h1 : x1 ≤ 2) (h2 : x2 ≤ 3) (h3 : x3 ≤ 3) (h4 : x4 ≤ 3)
    (heq : 15 * x1 + 11 * x2 + 6 * x3 + 1 * x4 = 33) :
    (x1, x2, x3, x4) = (0, 3, 0, 0) ∨
    (x1, x2, x3, x4) = (1, 0, 3, 0) ∨
    (x1, x2, x3, x4) = (2, 0, 0, 3) ∨
    (x1, x2, x3, x4) = (1, 1, 1, 1) := by
  have hx1 : x1 = 0 ∨ x1 = 1 ∨ x1 = 2 := by omega
  have hx2 : x2 = 0 ∨ x2 = 1 ∨ x2 = 2 ∨ x2 = 3 := by omega
  rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with rfl | rfl | rfl | rfl
  · omega
  · omega
  · omega
  · have : x3 = 0 ∧ x4 = 0 := by omega
    rcases this with ⟨rfl, rfl⟩; left; rfl
  · have : x3 = 3 ∧ x4 = 0 := by omega
    rcases this with ⟨rfl, rfl⟩; right; left; rfl
  · have : x3 = 1 ∧ x4 = 1 := by omega
    rcases this with ⟨rfl, rfl⟩; right; right; right; rfl
  · omega
  · omega
  · have : x3 = 0 ∧ x4 = 3 := by omega
    rcases this with ⟨rfl, rfl⟩; right; right; left; rfl
  · omega
  · omega
  · omega

theorem paramsK2_exactVoterTypes : hasExactVoterTypes paramsK2.toSimpleGame 4 := by
  apply paramsK2.exactVoterTypes
  · exact ⟨1, 0, 0, 3, by decide, by decide, by decide, by decide, Or.inr (Or.inr rfl)⟩
  · exact ⟨0, 2, 0, 0, by decide, by decide, by decide, by decide, Or.inl rfl⟩
  · exact ⟨1, 0, 2, 0, by decide, by decide, by decide, by decide, Or.inr (Or.inl rfl)⟩

theorem paramsK2_2TradeRobust : isKTradeRobust paramsK2.toSimpleGame 2 := by
  intro j hj1 hj2 ⟨X, Y, htr, hW, hL⟩
  have hH := paramsK2.trade_on_hyperplane htr hW hL
  rcases hH with ⟨hXon, hYon⟩
  have hY_eq : ∀ i : Fin j, paramsK2.typeVec (Y i) = (1, 1, 1, 1) := by
    intro i
    have hb := paramsK2.typeVec_bounds (Y i)
    have hfour := hyperplane_eq_four_k2
      (paramsK2.c1 (Y i)) (paramsK2.c2 (Y i)) (paramsK2.c3 (Y i)) (paramsK2.c4 (Y i))
      hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 (hYon i).1
    rcases hfour with h1 | h2 | h3 | h4
    · exact False.elim ((hYon i).2 (Or.inl h1))
    · exact False.elim ((hYon i).2 (Or.inr (Or.inl h2)))
    · exact False.elim ((hYon i).2 (Or.inr (Or.inr h3)))
    · exact h4
  rcases paramsK2.trade_class_sums htr with ⟨_, hs2, _, _⟩
  let a1 := countTrue j (fun i => decide (paramsK2.c2 (X i) = 3))
  have hX2 : finSum j (fun i => paramsK2.c2 (X i)) = 3 * a1 := by
    unfold a1 countTrue
    rw [← finSum_mul_left]
    apply finSum_congr; intro i
    rcases (hXon i).2 with h | h | h
    · have e2 : paramsK2.c2 (X i) = 3 := congrArg (fun t => t.2.1) h; simp [e2]
    · have e2 : paramsK2.c2 (X i) = 0 := congrArg (fun t => t.2.1) h; simp [e2]
    · have e2 : paramsK2.c2 (X i) = 0 := congrArg (fun t => t.2.1) h; simp [e2]
  have hY2 : finSum j (fun i => paramsK2.c2 (Y i)) = j := by
    have h1 : ∀ i : Fin j, paramsK2.c2 (Y i) = 1 := fun i => congrArg (fun t => t.2.1) (hY_eq i)
    rw [finSum_congr h1, finSum_const, Nat.mul_one]
  omega

def k2X : Fin 3 → Coalition paramsK2.N := fun i p =>
  match i.val with
  | 0 => decide (2 ≤ p.val ∧ p.val < 5)
  | 1 => decide (p.val = 0 ∨ (5 ≤ p.val ∧ p.val < 8))
  | _ => decide (p.val < 2 ∨ 8 ≤ p.val)

def k2Y : Fin 3 → Coalition paramsK2.N := fun i p =>
  match i.val with
  | 0 => decide (p.val = 0 ∨ p.val = 2 ∨ p.val = 5 ∨ p.val = 8)
  | 1 => decide (p.val = 0 ∨ p.val = 3 ∨ p.val = 6 ∨ p.val = 9)
  | _ => decide (p.val = 1 ∨ p.val = 4 ∨ p.val = 7 ∨ p.val = 10)

theorem paramsK2_not_3TradeRobust : hasTradeOfLength paramsK2.toSimpleGame 3 := by
  refine ⟨k2X, k2Y, ?_, ?_, ?_⟩
  · have hall : ∀ p : Fin paramsK2.N, countTrue 3 (fun i => k2X i p) = countTrue 3 (fun i => k2Y i p) := by
      decide
    exact hall
  · have hW0 : paramsK2.typeVec (k2X ⟨0, by decide⟩) = (0, 3, 0, 0) := by decide
    have hW1 : paramsK2.typeVec (k2X ⟨1, by decide⟩) = (1, 0, 3, 0) := by decide
    have hW2 : paramsK2.typeVec (k2X ⟨2, by decide⟩) = (2, 0, 0, 3) := by decide
    intro i
    rcases i with ⟨iv, hiv⟩
    match iv with
    | 0 => right; left; exact hW0
    | 1 => right; right; left; exact hW1
    | 2 => right; right; right; exact hW2
  · have hY0 : paramsK2.typeVec (k2Y ⟨0, by decide⟩) = (1, 1, 1, 1) := by decide
    have hY1 : paramsK2.typeVec (k2Y ⟨1, by decide⟩) = (1, 1, 1, 1) := by decide
    have hY2 : paramsK2.typeVec (k2Y ⟨2, by decide⟩) = (1, 1, 1, 1) := by decide
    intro i hW
    have htv : paramsK2.typeVec (k2Y i) = (1, 1, 1, 1) := by
      rcases i with ⟨iv, hiv⟩
      match iv with
      | 0 => exact hY0
      | 1 => exact hY1
      | 2 => exact hY2
    change paramsK2.W (k2Y i) at hW
    unfold FourClassParams.W at hW
    rw [htv] at hW
    rcases hW with hgt | hb
    · unfold FourClassParams.weightOf paramsK2 at hgt; simp at hgt
    · rcases hb with h | h | h <;> simp at h

/-! ## Section 6: Unified Main Theorem (Resolution of Question 8.5 for t = 4) -/

/-- Main Theorem: For every k >= 2, there exists a complete simple game G_k with exactly
    t = 4 types of voters that is k-trade robust and not (k + 1)-trade robust (hence not weighted). -/
theorem question_8_5_t4_resolved :
    ∀ k : Nat, k ≥ 2 →
      ∃ (N : Nat) (G : SimpleGame N),
        isComplete G ∧
        hasExactVoterTypes G 4 ∧
        isKTradeRobust G k ∧
        hasTradeOfLength G (k + 1) ∧
        ¬ isIntWeighted G := by
  intro k hk
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨paramsK2.N, paramsK2.toSimpleGame,
      paramsK2.complete,
      paramsK2_exactVoterTypes,
      paramsK2_2TradeRobust,
      paramsK2_not_3TradeRobust,
      not_weighted_of_trade paramsK2.toSimpleGame 3 (by omega) paramsK2_not_3TradeRobust⟩
  · have hm : k + 1 ≥ 4 := by omega
    refine ⟨(paramsGe4 (k + 1) hm).N, (paramsGe4 (k + 1) hm).toSimpleGame,
      (paramsGe4 (k + 1) hm).complete,
      paramsGe4_exactVoterTypes (k + 1) hm,
      paramsGe4_kTradeRobust (k + 1) hm,
      paramsGe4_not_mTradeRobust (k + 1) hm,
      not_weighted_of_trade (paramsGe4 (k + 1) hm).toSimpleGame (k + 1) (by omega)
        (paramsGe4_not_mTradeRobust (k + 1) hm)⟩

#print axioms question_8_5_t4_resolved
#print axioms paramsGe4_kTradeRobust
#print axioms paramsGe4_not_mTradeRobust
#print axioms paramsGe4_exactVoterTypes
#print axioms paramsK2_2TradeRobust
#print axioms paramsK2_not_3TradeRobust

end ThresholdFunctionsQ85T4
