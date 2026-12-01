/-!
  Kourovka Notebook Problem 9.45 (Yu. D. Popov, I. V. Protasov):
  Necessary and sufficient conditions in terms of the coordinates of `a : Fin n → Rat`
  for the lattice `S(a) = Z * a + Z^n` to have an orthogonal Z-basis with respect to
  the standard Euclidean inner product.

  Self-contained formalization in Lean 4.36.0 core (no Mathlib, no sorry, standard axioms only).
-/

namespace Kourovka945

/-! ## 1. Finite sums and Euclidean dot products -/

/-- Sum of `f : Fin n → Int` over `Fin n`. -/
def sumFinZ : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinZ n (fun i => f i.castSucc) + f (Fin.last n)

/-- Sum of `f : Fin n → Rat` over `Fin n`. -/
def sumFinQ : (n : Nat) → (Fin n → Rat) → Rat
  | 0, _ => 0
  | n + 1, f => sumFinQ n (fun i => f i.castSucc) + f (Fin.last n)

theorem sumFinZ_zero (n : Nat) : sumFinZ n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinZ, ih]

theorem sumFinQ_zero (n : Nat) : sumFinQ n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumFinQ, ih, Rat.add_zero]

theorem sumFinZ_add (n : Nat) (f g : Fin n → Int) :
    sumFinZ n (fun i => f i + g i) = sumFinZ n f + sumFinZ n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinZ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    omega

theorem sumFinZ_neg (n : Nat) (f : Fin n → Int) :
    sumFinZ n (fun i => -f i) = -sumFinZ n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinZ]
    rw [ih (fun i => f i.castSucc)]
    omega

theorem sumFinZ_mul_left (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFinZ n (fun i => c * f i) = c * sumFinZ n f := by
  induction n with
  | zero => simp [sumFinZ]
  | succ n ih =>
    simp only [sumFinZ]
    rw [ih (fun i => f i.castSucc), Int.mul_add]

theorem sumFinZ_nonneg (n : Nat) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinZ n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ n ih =>
    simp only [sumFinZ]
    have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last n)
    omega

theorem sumFinZ_eq_zero_of_nonneg (n : Nat) (f : Fin n → Int) (hf : ∀ i, 0 ≤ f i)
    (hsum : sumFinZ n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFinZ] at hsum
    have h1 := sumFinZ_nonneg n (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last n)
    have h1z : sumFinZ n (fun i => f i.castSucc) = 0 := by omega
    have h2z : f (Fin.last n) = 0 := by omega
    have ih' := ih (fun i => f i.castSucc) (fun i => hf i.castSucc) h1z
    intro i
    exact Fin.lastCases h2z (fun j => ih' j) i

theorem sumFinZ_basis (n : Nat) (j : Fin n) (c : Int) :
    sumFinZ n (fun i => if i = j then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [sumFinZ]
    refine Fin.lastCases ?last ?cast j
    · simp only [↓reduceIte]
      have hz : (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = (fun _ => 0) := by
        funext i
        have hne : i.castSucc ≠ Fin.last n := by
          intro heq
          have := congrArg Fin.val heq
          simp only [Fin.val_castSucc, Fin.val_last] at this
          omega
        simp [hne]
      rw [hz, sumFinZ_zero, Int.zero_add]
    · intro j'
      have hne : Fin.last n ≠ j'.castSucc := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_last, Fin.val_castSucc] at this
        omega
      simp only [hne, ↓reduceIte, Int.add_zero]
      have heq : (fun i : Fin n => if i.castSucc = j'.castSucc then c else 0) =
                 (fun i : Fin n => if i = j' then c else 0) := by
        funext i
        have hij : i.castSucc = j'.castSucc ↔ i = j' := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
          · intro h; subst h; rfl
        simp [hij]
      rw [heq]
      exact ih j'

theorem rat_add_right_comm (a b c : Rat) : a + b + c = a + c + b := by
  rw [Rat.add_assoc, Rat.add_comm b c, ← Rat.add_assoc]

theorem rat_neg_add (a b : Rat) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b)
        = (a + -a) + (b + -b) := by
          rw [Rat.add_assoc, ← Rat.add_assoc b (-a) (-b), Rat.add_comm b (-a),
              Rat.add_assoc (-a) b (-b), ← Rat.add_assoc]
      _ = 0 + 0 := by rw [Rat.add_neg_cancel, Rat.add_neg_cancel]
      _ = 0 := Rat.add_zero 0
  have h2 : -(a + b) = -(a + b) + ((a + b) + (-a + -b)) := by
    rw [h, Rat.add_zero]
  rw [h2, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]

theorem rat_neg_neg (a : Rat) : -(-a) = a := by
  have h : -(-a) = -(-a) + (-a + a) := by rw [Rat.neg_add_cancel, Rat.add_zero]
  rw [h, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]

theorem rat_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]

theorem sumFinQ_add (n : Nat) (f g : Fin n → Rat) :
    sumFinQ n (fun i => f i + g i) = sumFinQ n f + sumFinQ n g := by
  induction n with
  | zero => simp [sumFinQ, Rat.add_zero]
  | succ n ih =>
    simp only [sumFinQ]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [← Rat.add_assoc, ← Rat.add_assoc]
    congr 1
    rw [Rat.add_assoc, Rat.add_comm (sumFinQ n fun i => g i.castSucc), ← Rat.add_assoc]

theorem sumFinQ_neg (n : Nat) (f : Fin n → Rat) :
    sumFinQ n (fun i => -f i) = -sumFinQ n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinQ]
    rw [ih (fun i => f i.castSucc), rat_neg_add]

theorem sumFinQ_sub (n : Nat) (f g : Fin n → Rat) :
    sumFinQ n (fun i => f i - g i) = sumFinQ n f - sumFinQ n g := by
  have h1 : (fun i => f i - g i) = (fun i => f i + -g i) := by
    funext i; exact Rat.sub_eq_add_neg (f i) (g i)
  rw [h1, sumFinQ_add, sumFinQ_neg, ← Rat.sub_eq_add_neg]

theorem sumFinQ_mul_left (n : Nat) (c : Rat) (f : Fin n → Rat) :
    sumFinQ n (fun i => c * f i) = c * sumFinQ n f := by
  induction n with
  | zero => simp [sumFinQ]
  | succ n ih =>
    simp only [sumFinQ]
    rw [ih (fun i => f i.castSucc), Rat.mul_add]

theorem sumFinQ_mul_right (n : Nat) (f : Fin n → Rat) (c : Rat) :
    sumFinQ n (fun i => f i * c) = sumFinQ n f * c := by
  simp only [Rat.mul_comm _ c]
  exact sumFinQ_mul_left n c f

theorem sumFinQ_intCast (n : Nat) (f : Fin n → Int) :
    sumFinQ n (fun i => (f i : Rat)) = (sumFinZ n f : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinQ, sumFinZ, Rat.intCast_add]
    rw [ih (fun i => f i.castSucc)]

theorem sumFinQ_nonneg (n : Nat) (f : Fin n → Rat) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinQ n f := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    simp only [sumFinQ]
    exact Rat.add_nonneg (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf (Fin.last n))

theorem rat_sq_nonneg (x : Rat) : 0 ≤ x * x := by
  have htot : (0 : Rat) ≤ x ∨ x ≤ (0 : Rat) := Rat.le_total
  rcases htot with h | h
  · exact Rat.mul_nonneg h h
  · have hn : (0 : Rat) ≤ -x := by
      rw [Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.zero_add] at h
      exact h
    have hmul := Rat.mul_nonneg hn hn
    rwa [Rat.neg_mul, Rat.mul_neg, rat_neg_neg] at hmul

theorem rat_sq_eq_zero {x : Rat} (h : x * x = 0) : x = 0 := by
  if hne : x = 0 then
    exact hne
  else
    have hinv := Rat.mul_inv_cancel x hne
    have hx : x = (x * x) * x⁻¹ := by rw [Rat.mul_assoc, hinv, Rat.mul_one]
    rw [h, Rat.zero_mul] at hx
    exact hx

theorem sumFinQ_eq_zero_of_nonneg (n : Nat) (f : Fin n → Rat) (hf : ∀ i, 0 ≤ f i)
    (hsum : sumFinQ n f = 0) : ∀ i, f i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    simp only [sumFinQ] at hsum
    have h1 := sumFinQ_nonneg n (fun i => f i.castSucc) (fun i => hf i.castSucc)
    have h2 := hf (Fin.last n)
    have h1le : sumFinQ n (fun i => f i.castSucc) ≤ 0 := by
      have h0 : sumFinQ n (fun i => f i.castSucc) = -f (Fin.last n) := by
        calc sumFinQ n (fun i => f i.castSucc)
            = sumFinQ n (fun i => f i.castSucc) + f (Fin.last n) - f (Fin.last n) :=
              (rat_add_sub_cancel _ _).symm
          _ = 0 - f (Fin.last n) := by rw [hsum]
          _ = -f (Fin.last n) := by rw [Rat.sub_eq_add_neg, Rat.zero_add]
      rw [h0, Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.zero_add, rat_neg_neg]
      exact h2
    have h1z : sumFinQ n (fun i => f i.castSucc) = 0 := Rat.le_antisymm h1le h1
    have h2z : f (Fin.last n) = 0 := by
      rw [h1z, Rat.zero_add] at hsum
      exact hsum
    have ih' := ih (fun i => f i.castSucc) (fun i => hf i.castSucc) h1z
    intro i
    exact Fin.lastCases h2z (fun j => ih' j) i

theorem sumFinQ_swap (n m : Nat) (f : Fin n → Fin m → Rat) :
    sumFinQ n (fun i => sumFinQ m (fun j => f i j)) =
    sumFinQ m (fun j => sumFinQ n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [sumFinQ]
    exact (sumFinQ_zero m).symm
  | succ n ih =>
    simp only [sumFinQ]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← sumFinQ_add]

theorem sumFinQ_basis (n : Nat) (j : Fin n) (c : Rat) :
    sumFinQ n (fun i => if i = j then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    simp only [sumFinQ]
    refine Fin.lastCases ?last ?cast j
    · simp only [↓reduceIte]
      have hz : (fun i : Fin n => if i.castSucc = Fin.last n then c else 0) = (fun _ => 0) := by
        funext i
        have hne : i.castSucc ≠ Fin.last n := by
          intro heq
          have := congrArg Fin.val heq
          simp only [Fin.val_castSucc, Fin.val_last] at this
          omega
        simp [hne]
      rw [hz, sumFinQ_zero, Rat.zero_add]
    · intro j'
      have hne : Fin.last n ≠ j'.castSucc := by
        intro heq
        have := congrArg Fin.val heq
        simp only [Fin.val_last, Fin.val_castSucc] at this
        omega
      simp only [hne, ↓reduceIte, Rat.add_zero]
      have heq : (fun i : Fin n => if i.castSucc = j'.castSucc then c else 0) =
                 (fun i : Fin n => if i = j' then c else 0) := by
        funext i
        have hij : i.castSucc = j'.castSucc ↔ i = j' := by
          constructor
          · intro h; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
          · intro h; subst h; rfl
        simp [hij]
      rw [heq]
      exact ih j'

/-! ## 2. Dot products, Cauchy-Schwarz, Bessel identity, and Splitting Vectors -/

def dotZ {n : Nat} (x y : Fin n → Int) : Int :=
  sumFinZ n (fun j => x j * y j)

def normSqZ {n : Nat} (x : Fin n → Int) : Int :=
  dotZ x x

def dotQ {n : Nat} (x y : Fin n → Rat) : Rat :=
  sumFinQ n (fun j => x j * y j)

def normSqQ {n : Nat} (x : Fin n → Rat) : Rat :=
  dotQ x x

def unitVecQ (n : Nat) (j : Fin n) : Fin n → Rat :=
  fun i => if i = j then 1 else 0

def unitVecZ (n : Nat) (j : Fin n) : Fin n → Int :=
  fun i => if i = j then 1 else 0

theorem dotQ_comm {n : Nat} (x y : Fin n → Rat) : dotQ x y = dotQ y x := by
  simp only [dotQ, Rat.mul_comm]

theorem dotQ_add_left {n : Nat} (x y z : Fin n → Rat) :
    dotQ (fun j => x j + y j) z = dotQ x z + dotQ y z := by
  simp only [dotQ, Rat.add_mul, sumFinQ_add]

theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

theorem dotQ_sub_left {n : Nat} (x y z : Fin n → Rat) :
    dotQ (fun j => x j - y j) z = dotQ x z - dotQ y z := by
  simp only [dotQ, rat_sub_mul, sumFinQ_sub]

theorem dotQ_sub_right {n : Nat} (x y z : Fin n → Rat) :
    dotQ x (fun j => y j - z j) = dotQ x y - dotQ x z := by
  rw [dotQ_comm, dotQ_sub_left, dotQ_comm y x, dotQ_comm z x]

theorem dotQ_mul_left {n : Nat} (c : Rat) (x y : Fin n → Rat) :
    dotQ (fun j => c * x j) y = c * dotQ x y := by
  simp only [dotQ, Rat.mul_assoc, sumFinQ_mul_left]

theorem dotQ_mul_right {n : Nat} (x : Fin n → Rat) (c : Rat) (y : Fin n → Rat) :
    dotQ x (fun j => c * y j) = c * dotQ x y := by
  rw [dotQ_comm, dotQ_mul_left, dotQ_comm]

theorem dotQ_neg_right {n : Nat} (x y : Fin n → Rat) :
    dotQ x (fun j => -y j) = -dotQ x y := by
  simp only [dotQ, Rat.mul_neg, sumFinQ_neg]

theorem dotQ_unit_right {n : Nat} (x : Fin n → Rat) (j : Fin n) :
    dotQ x (unitVecQ n j) = x j := by
  simp only [dotQ, unitVecQ]
  have hf : (fun i : Fin n => x i * if i = j then (1 : Rat) else 0) =
            (fun i : Fin n => if i = j then x j else 0) := by
    funext i
    split
    · next h => subst h; exact Rat.mul_one _
    · exact Rat.mul_zero _
  rw [hf, sumFinQ_basis]

theorem dotQ_unit_left {n : Nat} (j : Fin n) (x : Fin n → Rat) :
    dotQ (unitVecQ n j) x = x j := by
  rw [dotQ_comm, dotQ_unit_right]

theorem normSqQ_nonneg {n : Nat} (x : Fin n → Rat) : 0 ≤ normSqQ x :=
  sumFinQ_nonneg n _ (fun j => rat_sq_nonneg (x j))

theorem normSqQ_eq_zero_iff {n : Nat} (x : Fin n → Rat) :
    normSqQ x = 0 ↔ ∀ j, x j = 0 := by
  constructor
  · intro h j
    have h0 := sumFinQ_eq_zero_of_nonneg n (fun i => x i * x i) (fun i => rat_sq_nonneg (x i)) h j
    exact rat_sq_eq_zero h0
  · intro h
    simp only [normSqQ, dotQ]
    have hz : (fun j : Fin n => x j * x j) = fun _ => 0 := by
      funext j; rw [h j, Rat.zero_mul]
    rw [hz, sumFinQ_zero]

theorem normSqQ_pos_of_nonzero {n : Nat} {x : Fin n → Rat} (hx : ∃ j, x j ≠ 0) :
    0 < normSqQ x := by
  have hle := normSqQ_nonneg x
  have hne : normSqQ x ≠ 0 := by
    intro hz
    have h0 := (normSqQ_eq_zero_iff x).mp hz
    rcases hx with ⟨j, hj⟩
    exact hj (h0 j)
  rcases Rat.le_iff_lt_or_eq.mp hle with hlt | heq
  · exact hlt
  · exact absurd heq.symm hne

theorem rat_sub_self_add (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

theorem rat_le_of_sub_nonneg {a b : Rat} (h : 0 ≤ b - a) : a ≤ b :=
  (Rat.le_iff_sub_nonneg a b).mpr h

theorem rat_mul_pos_cancel_le {c a b : Rat} (hc : 0 < c) (h : 0 ≤ c * (b - a)) : a ≤ b := by
  have hcne : c ≠ 0 := by
    intro heq
    subst heq
    have hlt : ¬ ((0 : Rat) < 0) := by decide
    exact hlt hc
  have hinv : 0 ≤ c⁻¹ := by
    have htot : (0 : Rat) ≤ c⁻¹ ∨ c⁻¹ ≤ 0 := Rat.le_total
    rcases htot with h1 | h1
    · exact h1
    · have hc0 : 0 ≤ c := Rat.le_of_lt hc
      have hprod := Rat.mul_nonneg hc0 (by
        rw [Rat.le_iff_sub_nonneg, Rat.sub_eq_add_neg, Rat.zero_add] at h1
        exact h1)
      rw [Rat.mul_neg, Rat.mul_inv_cancel c hcne] at hprod
      have hnot : ¬ ((0 : Rat) ≤ -1) := by decide
      exact False.elim (hnot hprod)
  have h2 := Rat.mul_nonneg hinv h
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel c hcne, Rat.one_mul] at h2
  exact rat_le_of_sub_nonneg h2

theorem rat_sub_sub_eq_add_sub (a b c : Rat) : a - b - (b - c) = a + c - (b + b) := by
  rw [Rat.sub_eq_add_neg (a - b) (b - c), Rat.sub_eq_add_neg a b, Rat.sub_eq_add_neg b c,
      rat_neg_add, rat_neg_neg, Rat.sub_eq_add_neg (a + c) (b + b), rat_neg_add]
  rw [Rat.add_assoc a (-b), ← Rat.add_assoc (-b) (-b) c, Rat.add_comm (-b + -b) c,
      ← Rat.add_assoc a c (-b + -b)]

theorem rat_add_sub_sub_cancel (a b : Rat) : a + b - (b + b) = a - b := by
  rw [Rat.sub_eq_add_neg, rat_neg_add, ← Rat.add_assoc, Rat.add_assoc a b (-b),
      Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg]

theorem normSqQ_sub_mul {n : Nat} (a b : Rat) (x y : Fin n → Rat) :
    normSqQ (fun j => a * x j - b * y j) =
      a * a * normSqQ x + b * b * normSqQ y - (a * b * dotQ x y + a * b * dotQ x y) := by
  have h1 : normSqQ (fun j => a * x j - b * y j) =
      dotQ (fun j => a * x j - b * y j) (fun j => a * x j - b * y j) := rfl
  rw [h1, dotQ_sub_left, dotQ_sub_right, dotQ_sub_right]
  simp only [dotQ_mul_left, dotQ_mul_right, dotQ_comm y x]
  change a * (a * normSqQ x) - b * (a * dotQ x y) - (a * (b * dotQ x y) - b * (b * normSqQ y)) = _
  rw [← Rat.mul_assoc a a (normSqQ x), ← Rat.mul_assoc b b (normSqQ y)]
  rw [← Rat.mul_assoc b a (dotQ x y), Rat.mul_comm b a, ← Rat.mul_assoc a b (dotQ x y)]
  exact rat_sub_sub_eq_add_sub _ _ _

theorem cauchy_schwarz_Q {n : Nat} (x y : Fin n → Rat) :
    dotQ x y * dotQ x y ≤ normSqQ x * normSqQ y := by
  by_cases hy : ∃ j, y j ≠ 0
  · have hypos : 0 < normSqQ y := normSqQ_pos_of_nonzero hy
    let d := normSqQ y
    let p := dotQ x y
    let z : Fin n → Rat := fun j => d * x j - p * y j
    have hz : 0 ≤ normSqQ z := normSqQ_nonneg z
    have hexp : normSqQ z = d * (normSqQ x * d - p * p) := by
      have hsub := normSqQ_sub_mul d p x y
      change normSqQ z = _ at hsub
      rw [hsub]
      change d * d * normSqQ x + p * p * d - (d * p * p + d * p * p) = d * (normSqQ x * d - p * p)
      have h1 : d * p * p = p * p * d := by
        rw [Rat.mul_assoc, Rat.mul_comm d (p * p)]
      rw [h1, rat_add_sub_sub_cancel]
      have h2 : d * d * normSqQ x = d * (normSqQ x * d) := by
        rw [Rat.mul_assoc, Rat.mul_comm d (normSqQ x)]
      have h3 : p * p * d = d * (p * p) := Rat.mul_comm (p * p) d
      rw [h2, h3, rat_mul_sub]
    exact rat_mul_pos_cancel_le hypos (hexp ▸ hz)
  · have hy0 : ∀ j, y j = 0 := fun j => Classical.byContradiction (fun h => hy ⟨j, h⟩)
    have hdot : dotQ x y = 0 := by
      simp only [dotQ]
      have hz : (fun j : Fin n => x j * y j) = fun _ => 0 := by
        funext j; rw [hy0 j, Rat.mul_zero]
      rw [hz, sumFinQ_zero]
    have hny : normSqQ y = 0 := (normSqQ_eq_zero_iff y).mpr hy0
    rw [hdot, hny, Rat.mul_zero, Rat.mul_zero]
    exact Rat.le_refl

/-! ## 3. Bessel's identity, Splitting Vectors, and Orthogonal Bases -/

theorem rat_sub_zero_eq (a : Rat) : a - 0 = a := by
  rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero]

theorem rat_sub_self_eq_zero (a : Rat) : a - a = 0 := Rat.sub_self

theorem int_prod_zero_or_one {p q : Int} (h0 : 0 ≤ p * q) (h1 : p * q ≤ 1) :
    p * q = 0 ∨ p * q = 1 := by omega

theorem rat_sub_sub_cancel (a b c : Rat) : a - b - c = a - (b + c) := by
  rw [Rat.sub_eq_add_neg (a - b) c, Rat.sub_eq_add_neg a b, Rat.add_assoc,
      ← rat_neg_add b c, ← Rat.sub_eq_add_neg]

theorem bessel_step {n : Nat} (x y : Fin n → Rat) (hy : ∃ j, y j ≠ 0) :
    normSqQ (fun j => x j - (dotQ x y / normSqQ y) * y j) =
      normSqQ x - (dotQ x y * dotQ x y) / normSqQ y := by
  have hypos := normSqQ_pos_of_nonzero hy
  have hyne : normSqQ y ≠ 0 := by
    intro heq; rw [heq] at hypos; exact (by decide : ¬ (0 : Rat) < 0) hypos
  let d := normSqQ y
  let p := dotQ x y
  let c := p / d
  have hsub := normSqQ_sub_mul (1 : Rat) c x y
  have hfn : (fun j => (1 : Rat) * x j - c * y j) = (fun j => x j - c * y j) := by
    funext j; rw [Rat.one_mul]
  rw [hfn] at hsub
  rw [hsub, Rat.one_mul, Rat.one_mul, Rat.one_mul]
  have hcd : c * d = p := Rat.div_mul_cancel hyne
  have h1 : c * c * d = c * p := by rw [Rat.mul_assoc, hcd]
  rw [h1, rat_add_sub_sub_cancel]
  have hcp : c * p = (p * p) / d := by
    simp only [c, Rat.div_def]
    rw [Rat.mul_assoc, Rat.mul_comm d⁻¹ p, ← Rat.mul_assoc]
  rw [hcp]

theorem dotQ_sub_proj_orth {n : Nat} (x y z : Fin n → Rat) (c : Rat)
    (hyz : dotQ y z = 0) : dotQ (fun j => x j - c * y j) z = dotQ x z := by
  rw [dotQ_sub_left, dotQ_mul_left, hyz, Rat.mul_zero, rat_sub_zero_eq]

theorem bessel_ineq {n : Nat} : (m : Nat) → (B : Fin m → Fin n → Rat) →
    (hB_nz : ∀ i, ∃ j, B i j ≠ 0) →
    (hB_orth : ∀ i₁ i₂, i₁ ≠ i₂ → dotQ (B i₁) (B i₂) = 0) →
    ∀ x : Fin n → Rat,
    normSqQ (fun j => x j - sumFinQ m (fun i => (dotQ x (B i) / normSqQ (B i)) * B i j)) =
      normSqQ x - sumFinQ m (fun i => (dotQ x (B i) * dotQ x (B i)) / normSqQ (B i))
  | 0, _, _, _, x => by
    simp only [sumFinQ]
    have hx : (fun j => x j - 0) = x := by funext j; exact rat_sub_zero_eq (x j)
    rw [hx, rat_sub_zero_eq]
  | m + 1, B, hB_nz, hB_orth, x => by
    let B' : Fin m → Fin n → Rat := fun i => B i.castSucc
    have hB'_nz : ∀ i, ∃ j, B' i j ≠ 0 := fun i => hB_nz i.castSucc
    have hB'_orth : ∀ i₁ i₂, i₁ ≠ i₂ → dotQ (B' i₁) (B' i₂) = 0 := by
      intro i₁ i₂ hne
      apply hB_orth
      intro heq
      apply hne
      exact Fin.ext (by have := congrArg Fin.val heq; simpa using this)
    let cLast := dotQ x (B (Fin.last m)) / normSqQ (B (Fin.last m))
    let x' : Fin n → Rat := fun j => x j - cLast * B (Fin.last m) j
    have ih := bessel_ineq m B' hB'_nz hB'_orth x'
    have hstep := bessel_step x (B (Fin.last m)) (hB_nz (Fin.last m))
    have hdots : ∀ i : Fin m, dotQ x' (B' i) = dotQ x (B' i) := by
      intro i
      apply dotQ_sub_proj_orth
      apply hB_orth
      intro heq
      have := congrArg Fin.val heq
      simp only [Fin.val_last, Fin.val_castSucc] at this
      omega
    have hlhs : (fun j => x j - sumFinQ (m + 1) (fun i => (dotQ x (B i) / normSqQ (B i)) * B i j)) =
                (fun j => x' j - sumFinQ m (fun i => (dotQ x' (B' i) / normSqQ (B' i)) * B' i j)) := by
      funext j
      simp only [sumFinQ, x', cLast, B']
      have hcongr : (fun i : Fin m => (dotQ x' (B i.castSucc) / normSqQ (B i.castSucc)) * B i.castSucc j) =
                    (fun i : Fin m => (dotQ x (B i.castSucc) / normSqQ (B i.castSucc)) * B i.castSucc j) := by
        funext i; rw [hdots i]
      rw [hcongr, Rat.add_comm]
      exact (rat_sub_sub_cancel _ _ _).symm
    have hrhs : sumFinQ (m + 1) (fun i => (dotQ x (B i) * dotQ x (B i)) / normSqQ (B i)) =
                ((dotQ x (B (Fin.last m)) * dotQ x (B (Fin.last m))) / normSqQ (B (Fin.last m))) +
                sumFinQ m (fun i => (dotQ x' (B' i) * dotQ x' (B' i)) / normSqQ (B' i)) := by
      simp only [sumFinQ, B']
      have hcongr : (fun i : Fin m => (dotQ x' (B i.castSucc) * dotQ x' (B i.castSucc)) / normSqQ (B i.castSucc)) =
                    (fun i : Fin m => (dotQ x (B i.castSucc) * dotQ x (B i.castSucc)) / normSqQ (B i.castSucc)) := by
        funext i; rw [hdots i]
      rw [hcongr, Rat.add_comm]
    rw [hlhs, ih, hstep, hrhs, rat_sub_sub_cancel]

theorem sumFinQ_unit_sq_norm {n : Nat} (y : Fin n → Rat) (hy : ∃ j, y j ≠ 0) :
    sumFinQ n (fun j => (dotQ (unitVecQ n j) y * dotQ (unitVecQ n j) y) / normSqQ y) = 1 := by
  have hypos := normSqQ_pos_of_nonzero hy
  have hyne : normSqQ y ≠ 0 := by
    intro heq; rw [heq] at hypos; exact (by decide : ¬ (0 : Rat) < 0) hypos
  have h1 : (fun j : Fin n => (dotQ (unitVecQ n j) y * dotQ (unitVecQ n j) y) / normSqQ y) =
            (fun j : Fin n => (y j * y j) * (normSqQ y)⁻¹) := by
    funext j; rw [dotQ_unit_left, Rat.div_def]
  rw [h1, sumFinQ_mul_right]
  change normSqQ y * (normSqQ y)⁻¹ = 1
  exact Rat.mul_inv_cancel _ hyne

theorem sumFinQ_const_one (n : Nat) : sumFinQ n (fun _ => (1 : Rat)) = (n : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFinQ, ih]
    have hnat : ((n + 1 : Nat) : Rat) = (n : Rat) + (1 : Rat) := by
      change (((n + 1 : Nat) : Int) : Rat) = ((n : Int) : Rat) + ((1 : Int) : Rat)
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hcast, Rat.intCast_add]
    exact hnat.symm

theorem sum_bessel_unit {n m : Nat} (B : Fin m → Fin n → Rat)
    (hB_nz : ∀ i, ∃ j, B i j ≠ 0)
    (hB_orth : ∀ i₁ i₂, i₁ ≠ i₂ → dotQ (B i₁) (B i₂) = 0) :
    sumFinQ n (fun j => normSqQ (fun t => unitVecQ n j t -
      sumFinQ m (fun i => (dotQ (unitVecQ n j) (B i) / normSqQ (B i)) * B i t))) =
      (n : Rat) - (m : Rat) := by
  have hterm : ∀ j : Fin n,
      normSqQ (fun t => unitVecQ n j t -
        sumFinQ m (fun i => (dotQ (unitVecQ n j) (B i) / normSqQ (B i)) * B i t)) =
      1 - sumFinQ m (fun i => (dotQ (unitVecQ n j) (B i) * dotQ (unitVecQ n j) (B i)) / normSqQ (B i)) := by
    intro j
    rw [bessel_ineq m B hB_nz hB_orth (unitVecQ n j)]
    have hu : normSqQ (unitVecQ n j) = 1 := by
      simp only [normSqQ]
      rw [dotQ_unit_left, unitVecQ]
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    rw [hu]
  have hcongr : (fun j : Fin n => normSqQ (fun t => unitVecQ n j t -
        sumFinQ m (fun i => (dotQ (unitVecQ n j) (B i) / normSqQ (B i)) * B i t))) =
      (fun j : Fin n => 1 - sumFinQ m (fun i => (dotQ (unitVecQ n j) (B i) * dotQ (unitVecQ n j) (B i)) / normSqQ (B i))) := by
    funext j; exact hterm j
  rw [hcongr, sumFinQ_sub, sumFinQ_const_one, sumFinQ_swap]
  have hinner : (fun i : Fin m => sumFinQ n (fun j : Fin n =>
      (dotQ (unitVecQ n j) (B i) * dotQ (unitVecQ n j) (B i)) / normSqQ (B i))) =
      (fun _ : Fin m => (1 : Rat)) := by
    funext i; exact sumFinQ_unit_sq_norm (B i) (hB_nz i)
  rw [hinner, sumFinQ_const_one]

theorem rat_intCast_le_iff (a b : Int) : (a : Rat) ≤ (b : Rat) ↔ a ≤ b := by
  rw [Rat.le_iff_sub_nonneg]
  have h : (b : Rat) - (a : Rat) = ((b - a : Int) : Rat) := by
    rw [Rat.sub_eq_add_neg, ← Rat.intCast_neg, ← Rat.intCast_add]
    rfl
  rw [h, Rat.intCast_nonneg]
  omega

theorem rat_intCast_lt_iff (a b : Int) : (a : Rat) < (b : Rat) ↔ a < b := by
  rw [← Rat.not_le, rat_intCast_le_iff]
  omega

theorem orth_count_le_dim {n m : Nat} (B : Fin m → Fin n → Rat)
    (hB_nz : ∀ i, ∃ j, B i j ≠ 0)
    (hB_orth : ∀ i₁ i₂, i₁ ≠ i₂ → dotQ (B i₁) (B i₂) = 0) : m ≤ n := by
  have hnonneg : 0 ≤ (n : Rat) - (m : Rat) := by
    rw [← sum_bessel_unit B hB_nz hB_orth]
    exact sumFinQ_nonneg n _ (fun j => normSqQ_nonneg _)
  have hle : ((m : Int) : Rat) ≤ ((n : Int) : Rat) := rat_le_of_sub_nonneg hnonneg
  have hile : (m : Int) ≤ (n : Int) := (rat_intCast_le_iff m n).mp hle
  omega

theorem orth_basis_span {n : Nat} (B : Fin n → Fin n → Rat)
    (hB_nz : ∀ i, ∃ j, B i j ≠ 0)
    (hB_orth : ∀ i₁ i₂, i₁ ≠ i₂ → dotQ (B i₁) (B i₂) = 0) :
    ∀ (x : Fin n → Rat) (t : Fin n),
      x t = sumFinQ n (fun i => (dotQ x (B i) / normSqQ (B i)) * B i t) := by
  have hsum : sumFinQ n (fun j => normSqQ (fun t => unitVecQ n j t -
      sumFinQ n (fun i => (dotQ (unitVecQ n j) (B i) / normSqQ (B i)) * B i t))) = 0 := by
    rw [sum_bessel_unit B hB_nz hB_orth, Rat.sub_self]
  have hzero : ∀ j t : Fin n, unitVecQ n j t =
      sumFinQ n (fun i => (dotQ (unitVecQ n j) (B i) / normSqQ (B i)) * B i t) := by
    intro j
    have hj := sumFinQ_eq_zero_of_nonneg n _ (fun j' => normSqQ_nonneg _) hsum j
    have hpt := (normSqQ_eq_zero_iff _).mp hj
    intro t
    have ht := hpt t
    calc unitVecQ n j t
        = (unitVecQ n j t - sumFinQ n (fun i => (dotQ (unitVecQ n j) (B i) / normSqQ (B i)) * B i t))
          + sumFinQ n (fun i => (dotQ (unitVecQ n j) (B i) / normSqQ (B i)) * B i t) :=
          (rat_sub_self_add _ _).symm
      _ = 0 + _ := by rw [ht]
      _ = _ := Rat.zero_add _
  intro x t
  have hx1 : x t = sumFinQ n (fun j => x j * unitVecQ n j t) := by
    have hf : (fun j : Fin n => x j * unitVecQ n j t) =
              (fun j : Fin n => if j = t then x t else 0) := by
      funext j
      simp only [unitVecQ]
      split
      · next h => subst h; rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), Rat.mul_one]
      · next h => rw [ite_eq_right_iff.mpr (fun heq => absurd heq.symm h), Rat.mul_zero]
    rw [hf, sumFinQ_basis]
  rw [hx1]
  have hsub : (fun j : Fin n => x j * unitVecQ n j t) =
              (fun j : Fin n => sumFinQ n (fun i => (x j * (B i j / normSqQ (B i))) * B i t)) := by
    funext j
    rw [hzero j t, ← sumFinQ_mul_left]
    congr 1
    funext i
    rw [dotQ_unit_left, Rat.mul_assoc]
  rw [hsub, sumFinQ_swap]
  congr 1
  funext i
  have h1 : (fun j : Fin n => x j * (B i j / normSqQ (B i)) * B i t) =
            (fun j : Fin n => (x j * B i j) * ((normSqQ (B i))⁻¹ * B i t)) := by
    funext j
    rw [Rat.div_def, Rat.mul_assoc (x j), Rat.mul_assoc (B i j), ← Rat.mul_assoc (x j)]
  rw [h1, sumFinQ_mul_right]
  change dotQ x (B i) * ((normSqQ (B i))⁻¹ * B i t) = (dotQ x (B i) / normSqQ (B i)) * B i t
  rw [← Rat.mul_assoc, ← Rat.div_def]

/-! ## 4. Lattice `S(a)`, Orthogonal Basis, and Splitting Vectors -/

/-- Membership in `S(a) = Z * a + Z^n`. -/
def InLattice {n : Nat} (a x : Fin n → Rat) : Prop :=
  ∃ (k : Int) (b : Fin n → Int), ∀ j : Fin n, x j = (k : Rat) * a j + (b j : Rat)

/-- An orthogonal Z-basis of `S(a)`. -/
def IsOrthogonalBasis {n : Nat} (a : Fin n → Rat) (B : Fin n → Fin n → Rat) : Prop :=
  (∀ i, InLattice a (B i)) ∧
  (∀ i, ∃ j, B i j ≠ 0) ∧
  (∀ i₁ i₂, i₁ ≠ i₂ → dotQ (B i₁) (B i₂) = 0) ∧
  (∀ x, InLattice a x → ∃ c : Fin n → Int, ∀ j, x j = sumFinQ n (fun i => (c i : Rat) * B i j))

/-- Existence of an orthogonal Z-basis of `S(a)`. -/
def HasOrthogonalBasis {n : Nat} (a : Fin n → Rat) : Prop :=
  ∃ B, IsOrthogonalBasis a B

/-- `y` lies in the dual lattice `S(a)^*`. -/
def InDual {n : Nat} (a y : Fin n → Rat) : Prop :=
  ∀ x, InLattice a x → ∃ m : Int, dotQ x y = (m : Rat)

/-- `b` is a splitting vector of `S(a)`: nonzero in `S(a)` with `b / ‖b‖² ∈ S(a)^*`. -/
def IsSplitting {n : Nat} (a b : Fin n → Rat) : Prop :=
  InLattice a b ∧ (∃ j, b j ≠ 0) ∧ InDual a (fun j => b j / normSqQ b)

theorem basis_isSplitting {n : Nat} {a : Fin n → Rat} {B : Fin n → Fin n → Rat}
    (hB : IsOrthogonalBasis a B) (i : Fin n) : IsSplitting a (B i) := by
  rcases hB with ⟨hIn, hNz, hOrth, hSpan⟩
  refine ⟨hIn i, hNz i, ?_⟩
  intro x hx
  rcases hSpan x hx with ⟨c, hcx⟩
  refine ⟨c i, ?_⟩
  have hxvec : x = fun j => sumFinQ n (fun t => (c t : Rat) * B t j) := funext hcx
  rw [hxvec]
  simp only [dotQ]
  have hterm : (fun j : Fin n => sumFinQ n (fun t => (c t : Rat) * B t j) * (B i j / normSqQ (B i))) =
               (fun j : Fin n => sumFinQ n (fun t => ((c t : Rat) * (B t j * B i j)) / normSqQ (B i))) := by
    funext j
    rw [← sumFinQ_mul_right]
    congr 1
    funext t
    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc (c t : Rat), ← Rat.mul_assoc (B t j), ← Rat.mul_assoc (c t : Rat)]
  rw [hterm, sumFinQ_swap]
  have hinner : (fun t : Fin n => sumFinQ n (fun j => ((c t : Rat) * (B t j * B i j)) / normSqQ (B i))) =
                (fun t : Fin n => if t = i then (c i : Rat) else 0) := by
    funext t
    have h1 : (fun j : Fin n => ((c t : Rat) * (B t j * B i j)) / normSqQ (B i)) =
              (fun j : Fin n => (B t j * B i j) * ((c t : Rat) / normSqQ (B i))) := by
      funext j
      rw [Rat.div_def, Rat.div_def, Rat.mul_comm (c t : Rat) (B t j * B i j), Rat.mul_assoc]
    rw [h1, sumFinQ_mul_right]
    change dotQ (B t) (B i) * ((c t : Rat) / normSqQ (B i)) = if t = i then (c i : Rat) else 0
    by_cases hti : t = i
    · subst hti
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      change normSqQ (B t) * ((c t : Rat) / normSqQ (B t)) = (c t : Rat)
      have hpos := normSqQ_pos_of_nonzero (hNz t)
      have hne : normSqQ (B t) ≠ 0 := fun h => by rw [h] at hpos; exact (by decide : ¬ (0 : Rat) < 0) hpos
      rw [Rat.div_def, Rat.mul_comm (c t : Rat), ← Rat.mul_assoc, Rat.mul_inv_cancel _ hne, Rat.one_mul]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hti), hOrth t i hti, Rat.zero_mul]
  rw [hinner, sumFinQ_basis]

theorem int_mul_eq_one {p q : Int} (h : p * q = 1) : (p = 1 ∧ q = 1) ∨ (p = -1 ∧ q = -1) := by
  have hp1 : p = 1 ∨ p = -1 ∨ p = 0 ∨ 2 ≤ p ∨ p ≤ -2 := by omega
  rcases hp1 with rfl | rfl | rfl | hp2 | hp2
  · left; exact ⟨rfl, by omega⟩
  · right; exact ⟨rfl, by omega⟩
  · simp at h
  · have hq : q ≥ 1 ∨ q ≤ 0 := by omega
    rcases hq with hq1 | hq0
    · have : p * q ≥ 2 * 1 := Int.mul_le_mul hp2 hq1 (by omega) (by omega)
      omega
    · have : p * q ≤ p * 0 := Int.mul_le_mul_of_nonneg_left hq0 (by omega)
      omega
  · have hq : q ≤ -1 ∨ q ≥ 0 := by omega
    rcases hq with hq1 | hq0
    · have : (-p) * (-q) ≥ 2 * 1 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have heq : (-p) * (-q) = p * q := by rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega
    · have : (-p) * q ≥ 0 := Int.mul_nonneg (by omega) hq0
      have heq : (-p) * q = -(p * q) := Int.neg_mul p q
      omega

theorem normSqQ_add_mul {n : Nat} (a b : Rat) (x y : Fin n → Rat) :
    normSqQ (fun j => a * x j + b * y j) =
      a * a * normSqQ x + b * b * normSqQ y + (a * b * dotQ x y + a * b * dotQ x y) := by
  have h1 : (fun j => a * x j + b * y j) = (fun j => a * x j - (-b) * y j) := by
    funext j; rw [Rat.neg_mul, Rat.sub_eq_add_neg, rat_neg_neg]
  rw [h1, normSqQ_sub_mul]
  rw [Rat.neg_mul b (-b), Rat.mul_neg b b, rat_neg_neg, Rat.mul_neg a b, Rat.neg_mul (a * b)]
  rw [← rat_neg_add (a * b * dotQ x y), Rat.sub_eq_add_neg, rat_neg_neg]

theorem rat_mul_pos_nonneg {a b : Rat} (hb : 0 < b) (h : 0 ≤ a * b) : 0 ≤ a := by
  have h1 : 0 ≤ b * (a - 0) := by
    rw [rat_sub_zero_eq, Rat.mul_comm]; exact h
  exact rat_mul_pos_cancel_le hb h1

theorem rat_mul_pos_le {a b c : Rat} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  have h1 : 0 ≤ c * (b - a) := by
    rw [rat_mul_sub, Rat.mul_comm c b, Rat.mul_comm c a]
    exact (Rat.le_iff_sub_nonneg _ _).mp h
  exact rat_mul_pos_cancel_le hc h1

theorem splitting_orth_or_eq_neg {n : Nat} {a b v : Fin n → Rat}
    (hb : IsSplitting a b) (hv : IsSplitting a v) :
    dotQ b v = 0 ∨ (∀ j, v j = b j) ∨ (∀ j, v j = -b j) := by
  rcases hb with ⟨hbL, hbnz, hbD⟩
  rcases hv with ⟨hvL, hvnz, hvD⟩
  rcases hbD v hvL with ⟨q, hq⟩
  rcases hvD b hbL with ⟨p, hp⟩
  have hnbpos := normSqQ_pos_of_nonzero hbnz
  have hnvpos := normSqQ_pos_of_nonzero hvnz
  have hnbne : normSqQ b ≠ 0 := fun h => by rw [h] at hnbpos; exact (by decide : ¬ (0 : Rat) < 0) hnbpos
  have hnvne : normSqQ v ≠ 0 := fun h => by rw [h] at hnvpos; exact (by decide : ¬ (0 : Rat) < 0) hnvpos
  have hq' : dotQ b v / normSqQ b = (q : Rat) := by
    have h1 : dotQ v (fun j => b j / normSqQ b) = dotQ b v / normSqQ b := by
      simp only [dotQ]
      have hf : (fun j : Fin n => v j * (b j / normSqQ b)) =
                (fun j : Fin n => (b j * v j) * (normSqQ b)⁻¹) := by
        funext j; rw [Rat.div_def, ← Rat.mul_assoc, Rat.mul_comm (v j) (b j)]
      rw [hf, sumFinQ_mul_right, Rat.div_def]
    rw [← h1, hq]
  have hp' : dotQ b v / normSqQ v = (p : Rat) := by
    have h1 : dotQ b (fun j => v j / normSqQ v) = dotQ b v / normSqQ v := by
      simp only [dotQ]
      have hf : (fun j : Fin n => b j * (v j / normSqQ v)) =
                (fun j : Fin n => (b j * v j) * (normSqQ v)⁻¹) := by
        funext j; rw [Rat.div_def, ← Rat.mul_assoc]
      rw [hf, sumFinQ_mul_right, Rat.div_def]
    rw [← h1, hp]
  have hdotq : dotQ b v = (q : Rat) * normSqQ b := by
    rw [← hq', Rat.div_mul_cancel hnbne]
  have hdotp : dotQ b v = (p : Rat) * normSqQ v := by
    rw [← hp', Rat.div_mul_cancel hnvne]
  have hpq : ((p * q : Int) : Rat) * (normSqQ b * normSqQ v) = dotQ b v * dotQ b v := by
    rw [Rat.intCast_mul]
    have hswap : ((p : Rat) * (q : Rat)) * (normSqQ b * normSqQ v) =
        ((p : Rat) * normSqQ v) * ((q : Rat) * normSqQ b) := by
      calc ((p : Rat) * (q : Rat)) * (normSqQ b * normSqQ v)
          = (p : Rat) * ((q : Rat) * (normSqQ b * normSqQ v)) := Rat.mul_assoc _ _ _
        _ = (p : Rat) * (((q : Rat) * normSqQ b) * normSqQ v) := by rw [Rat.mul_assoc (q : Rat)]
        _ = (p : Rat) * (normSqQ v * ((q : Rat) * normSqQ b)) := by rw [Rat.mul_comm ((q : Rat) * normSqQ b)]
        _ = ((p : Rat) * normSqQ v) * ((q : Rat) * normSqQ b) := (Rat.mul_assoc _ _ _).symm
    rw [hswap, ← hdotp, ← hdotq]
  have hprod_pos : 0 < normSqQ b * normSqQ v := Rat.mul_pos hnbpos hnvpos
  have hpq_nonneg : (0 : Rat) ≤ ((p * q : Int) : Rat) := by
    apply rat_mul_pos_nonneg hprod_pos
    rw [hpq]
    exact rat_sq_nonneg _
  have hpq_le1 : ((p * q : Int) : Rat) ≤ (1 : Rat) := by
    apply rat_mul_pos_le hprod_pos
    rw [hpq, Rat.one_mul]
    exact cauchy_schwarz_Q b v
  have hpq0 : 0 ≤ p * q := (rat_intCast_le_iff 0 (p * q)).mp hpq_nonneg
  have hpq1 : p * q ≤ 1 := (rat_intCast_le_iff (p * q) 1).mp hpq_le1
  rcases int_prod_zero_or_one hpq0 hpq1 with hz | ho
  · left
    rw [hz] at hpq
    change (0 : Rat) * (normSqQ b * normSqQ v) = dotQ b v * dotQ b v at hpq
    rw [Rat.zero_mul] at hpq
    exact rat_sq_eq_zero hpq.symm
  · rcases int_mul_eq_one ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; left
      simp only [Rat.intCast_one, Rat.one_mul] at hdotq hdotp
      have hn0 : normSqQ (fun j => (1 : Rat) * b j - (1 : Rat) * v j) = 0 := by
        rw [normSqQ_sub_mul, Rat.one_mul, Rat.one_mul, Rat.one_mul, Rat.one_mul, ← hdotq, ← hdotp]
        exact Rat.sub_self
      have hpt := (normSqQ_eq_zero_iff _).mp hn0
      intro j
      have hj := hpt j
      rw [Rat.one_mul, Rat.one_mul] at hj
      have hj' : b j = v j := by
        calc b j = b j - v j + v j := (rat_sub_self_add _ _).symm
          _ = 0 + v j := by rw [hj]
          _ = v j := Rat.zero_add _
      exact hj'.symm
    · right; right
      have hm1 : ((-1 : Int) : Rat) = -(1 : Rat) := rfl
      rw [hm1, Rat.neg_mul, Rat.one_mul] at hdotq hdotp
      have hn0 : normSqQ (fun j => (1 : Rat) * b j + (1 : Rat) * v j) = 0 := by
        rw [normSqQ_add_mul, Rat.one_mul, Rat.one_mul, Rat.one_mul, Rat.one_mul]
        have hbd : dotQ b v = -normSqQ b := hdotq
        have hvd : normSqQ v = normSqQ b := by
          have : -normSqQ v = -normSqQ b := by rw [← hdotp, hdotq]
          calc normSqQ v = -(-normSqQ v) := (rat_neg_neg _).symm
            _ = -(-normSqQ b) := by rw [this]
            _ = normSqQ b := rat_neg_neg _
        rw [hvd, hbd]
        have hsum : normSqQ b + normSqQ b + (-normSqQ b + -normSqQ b) = 0 := by
          rw [← rat_neg_add (normSqQ b) (normSqQ b), Rat.add_neg_cancel]
        exact hsum
      have hpt := (normSqQ_eq_zero_iff _).mp hn0
      intro j
      have hj := hpt j
      rw [Rat.one_mul, Rat.one_mul] at hj
      calc v j = -b j + (b j + v j) := by
              rw [← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
        _ = -b j + 0 := by rw [hj]
        _ = -b j := Rat.add_zero _

theorem n_splitting_isOrthogonalBasis {n : Nat} {a : Fin n → Rat} (B : Fin n → Fin n → Rat)
    (hSplit : ∀ i, IsSplitting a (B i))
    (hDistinct : ∀ i₁ i₂, i₁ ≠ i₂ → (∃ j, B i₁ j ≠ B i₂ j) ∧ (∃ j, B i₁ j ≠ -B i₂ j)) :
    IsOrthogonalBasis a B := by
  have hIn : ∀ i, InLattice a (B i) := fun i => (hSplit i).1
  have hNz : ∀ i, ∃ j, B i j ≠ 0 := fun i => (hSplit i).2.1
  have hOrth : ∀ i₁ i₂, i₁ ≠ i₂ → dotQ (B i₁) (B i₂) = 0 := by
    intro i₁ i₂ hne
    rcases splitting_orth_or_eq_neg (hSplit i₁) (hSplit i₂) with horth | heq | hneg
    · exact horth
    · exfalso; rcases (hDistinct i₁ i₂ hne).1 with ⟨j, hj⟩; exact hj (heq j).symm
    · exfalso; rcases (hDistinct i₁ i₂ hne).2 with ⟨j, hj⟩
      apply hj
      have h := hneg j
      have : -B i₂ j = -(-B i₁ j) := by rw [h]
      rw [this, rat_neg_neg]
  refine ⟨hIn, hNz, hOrth, ?_⟩
  intro x hx
  have hcoef : ∀ i : Fin n, ∃ c : Int, dotQ x (B i) / normSqQ (B i) = (c : Rat) := by
    intro i
    rcases (hSplit i).2.2 x hx with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [← hc]
    simp only [dotQ]
    have hf : (fun j : Fin n => x j * (B i j / normSqQ (B i))) =
              (fun j : Fin n => (x j * B i j) * (normSqQ (B i))⁻¹) := by
      funext j; rw [Rat.div_def, Rat.mul_assoc]
    rw [hf, sumFinQ_mul_right, Rat.div_def]
  -- Extract coefficient function using Classical.choose
  refine ⟨fun i => Classical.choose (hcoef i), ?_⟩
  intro j
  rw [orth_basis_span B hNz hOrth x j]
  congr 1
  funext i
  rw [Classical.choose_spec (hcoef i)]

/-! ## 5. Division Helpers, Extended GCD, and Coordinate Normalization -/

theorem rat_intCast_ne_zero {z : Int} (hz : z ≠ 0) : (z : Rat) ≠ 0 :=
  fun h => hz (Rat.intCast_inj.mp h)

theorem rat_natCast_ne_zero {k : Nat} (hk : k ≠ 0) : ((k : Int) : Rat) ≠ 0 :=
  rat_intCast_ne_zero (by omega)

theorem rat_div_eq_iff {a b x : Rat} (hb : b ≠ 0) : a / b = x ↔ a = x * b := by
  constructor
  · intro h; rw [← h, Rat.div_mul_cancel hb]
  · intro h; rw [h, Rat.mul_div_cancel hb]

theorem rat_mul_right_cancel {a c b : Rat} (hb : b ≠ 0) (h : a * b = c * b) : a = c := by
  calc a = (a * b) / b := (Rat.mul_div_cancel hb).symm
    _ = (c * b) / b := by rw [h]
    _ = c := Rat.mul_div_cancel hb

theorem rat_div_eq_div_of_mul_eq {a b c d : Rat} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d = c * b) : a / b = c / d := by
  refine (rat_div_eq_iff hb).mpr ?_
  apply rat_mul_right_cancel hd
  calc a * d = c * b := h
    _ = ((c / d) * d) * b := by rw [Rat.div_mul_cancel hd]
    _ = ((c / d) * b) * d := by rw [Rat.mul_assoc, Rat.mul_comm d b, ← Rat.mul_assoc]

theorem rat_of_num_den (q : Rat) : (q.num : Rat) / ((q.den : Int) : Rat) = q := by
  rw [← Rat.divInt_eq_div, Rat.num_divInt_den]

def xgcd (m n : Nat) : Int × Int :=
  match m with
  | 0 => (0, 1)
  | m' + 1 =>
    let res := xgcd (n % (m' + 1)) (m' + 1)
    (res.2 - ((n / (m' + 1) : Nat) : Int) * res.1, res.1)
termination_by m
decreasing_by exact Nat.mod_lt n (Nat.succ_pos m')

theorem xgcd_spec : (m n : Nat) →
    (m : Int) * (xgcd m n).1 + (n : Int) * (xgcd m n).2 = (Nat.gcd m n : Int)
  | 0, n => by
    rw [xgcd]
    simp only [Nat.gcd_zero_left]
    omega
  | m' + 1, n => by
    have _ : n % (m' + 1) < m' + 1 := Nat.mod_lt n (Nat.succ_pos m')
    have ih := xgcd_spec (n % (m' + 1)) (m' + 1)
    rw [xgcd]
    simp only
    rw [Nat.gcd_rec (m' + 1) n]
    let d := m' + 1
    let p := (xgcd (n % d) d).1
    let q := (xgcd (n % d) d).2
    have hmod : ((d * (n / d) + n % d : Nat) : Int) = (n : Int) := by
      rw [Nat.div_add_mod n d]
    have hmod' : (d : Int) * ((n / d : Nat) : Int) + ((n % d : Nat) : Int) = (n : Int) := by
      have h1 : ((d * (n / d) + n % d : Nat) : Int) =
          (d : Int) * ((n / d : Nat) : Int) + ((n % d : Nat) : Int) := by
        rw [Int.natCast_add, Int.natCast_mul]
      omega
    calc (d : Int) * (q - ((n / d : Nat) : Int) * p) + (n : Int) * p
        = (d : Int) * q - (d : Int) * (((n / d : Nat) : Int) * p) + (n : Int) * p := by
            rw [Int.mul_sub]
      _ = (d : Int) * q - ((d : Int) * ((n / d : Nat) : Int)) * p + (n : Int) * p := by
            rw [Int.mul_assoc]
      _ = ((n : Int) - (d : Int) * ((n / d : Nat) : Int)) * p + (d : Int) * q := by
            rw [Int.sub_mul]; omega
      _ = ((n % d : Nat) : Int) * p + (d : Int) * q := by
            have heq : (n : Int) - (d : Int) * ((n / d : Nat) : Int) = ((n % d : Nat) : Int) := by
              omega
            rw [heq]
      _ = (Nat.gcd (n % d) d : Int) := ih
termination_by m => m

theorem dvd_sumFinZ {d : Int} : (n : Nat) → (f : Fin n → Int) → (∀ j, d ∣ f j) → d ∣ sumFinZ n f
  | 0, _, _ => ⟨0, by simp [sumFinZ]⟩
  | n + 1, f, hf => by
    simp only [sumFinZ]
    exact Int.dvd_add (dvd_sumFinZ n (fun j => f j.castSucc) (fun j => hf j.castSucc)) (hf (Fin.last n))

def gcdList : {n : Nat} → Nat → (Fin n → Int) → Nat
  | 0, m, _ => m
  | n + 1, m, r => Nat.gcd (gcdList m (fun j => r j.castSucc)) (r (Fin.last n)).natAbs

theorem gcdList_dvd_m : {n : Nat} → (m : Nat) → (r : Fin n → Int) → gcdList m r ∣ m
  | 0, m, _ => Nat.dvd_refl m
  | n + 1, m, r =>
    Nat.dvd_trans (Nat.gcd_dvd_left _ _) (gcdList_dvd_m m (fun j : Fin n => r j.castSucc))

theorem gcdList_dvd_coord : {n : Nat} → (m : Nat) → (r : Fin n → Int) →
    ∀ j : Fin n, (gcdList m r : Int) ∣ r j
  | 0, _, _, j => Fin.elim0 j
  | n + 1, m, r, j => by
    by_cases hlt : j.val < n
    · have hj : j = (⟨j.val, hlt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hj]
      have hd1 : gcdList m r ∣ gcdList m (fun k => r k.castSucc) := Nat.gcd_dvd_left _ _
      have hd2 := gcdList_dvd_coord m (fun k => r k.castSucc) ⟨j.val, hlt⟩
      exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr hd1) hd2
    · have hj : j = Fin.last n := Fin.ext (show j.val = (Fin.last n).val from by change j.val = n; omega)
      rw [hj]
      have hd1 : gcdList m r ∣ (r (Fin.last n)).natAbs := Nat.gcd_dvd_right _ _
      exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd1)

theorem gcdList_bezout : {n : Nat} → (m : Nat) → (r : Fin n → Int) →
    ∃ (u : Int) (v : Fin n → Int), u * (m : Int) + sumFinZ n (fun j => v j * r j) = (gcdList m r : Int)
  | 0, m, _ => ⟨1, Fin.elim0, by simp [gcdList, sumFinZ]⟩
  | n + 1, m, r => by
    rcases gcdList_bezout m (fun j => r j.castSucc) with ⟨u0, v0, h0⟩
    let g0 := gcdList m (fun j => r j.castSucc)
    let rn := r (Fin.last n)
    let an := rn.natAbs
    let p := (xgcd g0 an).1
    let q := (xgcd g0 an).2
    have hxg : (g0 : Int) * p + (an : Int) * q = (Nat.gcd g0 an : Int) := xgcd_spec g0 an
    let sgn : Int := if 0 ≤ rn then 1 else -1
    have han : (an : Int) = sgn * rn := by
      by_cases hpos : 0 ≤ rn
      · simp only [sgn, ite_eq_left_iff.mpr (fun h => absurd hpos h), Int.one_mul]
        exact Int.ofNat_natAbs_of_nonneg hpos
      · simp only [sgn, ite_eq_right_iff.mpr (fun h => absurd h hpos)]
        have hneg : 0 ≤ -rn := by omega
        have h1 := Int.ofNat_natAbs_of_nonneg hneg
        rw [Int.natAbs_neg] at h1
        omega
    let v : Fin (n + 1) → Int := fun j =>
      if h : j.val < n then p * v0 ⟨j.val, h⟩ else q * sgn
    refine ⟨p * u0, v, ?_⟩
    simp only [gcdList, sumFinZ]
    have hhead : (fun j : Fin n => v j.castSucc * r j.castSucc) =
                 (fun j : Fin n => p * (v0 j * r j.castSucc)) := by
      funext j
      have hj : j.castSucc.val < n := j.isLt
      simp only [v]
      split
      · have hfin : (⟨j.castSucc.val, hj⟩ : Fin n) = j := Fin.ext rfl
        rw [hfin, Int.mul_assoc]
      · contradiction
    have hlast : v (Fin.last n) = q * sgn := by
      have hn : ¬ (Fin.last n).val < n := by simp
      simp only [v]
      split
      · contradiction
      · rfl
    rw [hhead, hlast, sumFinZ_mul_left n p _]
    calc (p * u0) * (m : Int) + (p * sumFinZ n (fun j => v0 j * r j.castSucc) + (q * sgn) * rn)
        = p * (u0 * (m : Int) + sumFinZ n (fun j => v0 j * r j.castSucc)) + q * (sgn * rn) := by
            rw [Int.mul_add, Int.mul_assoc p u0 (m : Int), Int.mul_assoc q sgn rn]
            omega
      _ = p * (g0 : Int) + q * (an : Int) := by rw [h0, han]
      _ = (g0 : Int) * p + (an : Int) * q := by rw [Int.mul_comm p (g0 : Int), Int.mul_comm q (an : Int)]
      _ = (Nat.gcd g0 an : Int) := hxg

theorem gcdList_eq_one_of_bezout {n : Nat} {m : Nat} {r : Fin n → Int}
    (u : Int) (v : Fin n → Int) (h : u * (m : Int) + sumFinZ n (fun j => v j * r j) = 1) :
    gcdList m r = 1 := by
  have hd_m : (gcdList m r : Int) ∣ (m : Int) := Int.natCast_dvd_natCast.mpr (gcdList_dvd_m m r)
  have hd_sum : (gcdList m r : Int) ∣ sumFinZ n (fun j => v j * r j) :=
    dvd_sumFinZ n _ (fun j => Int.dvd_mul_of_dvd_right (gcdList_dvd_coord m r j))
  have hd_one : (gcdList m r : Int) ∣ 1 := by
    rw [← h]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right hd_m) hd_sum
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hd_one)

theorem gcdList_mul_cancel {n : Nat} {m : Nat} {r : Fin n → Int}
    (hgcd : gcdList m r = 1) {k : Int} (hdvd : ∀ j : Fin n, (m : Int) ∣ k * r j) :
    (m : Int) ∣ k := by
  rcases gcdList_bezout m r with ⟨u, v, huv⟩
  rw [hgcd] at huv
  have hk : k = k * ((u * (m : Int) + sumFinZ n (fun j => v j * r j))) := by
    have h1 : ((1 : Nat) : Int) = 1 := rfl
    rw [huv, h1, Int.mul_one]
  rw [hk, Int.mul_add, ← sumFinZ_mul_left]
  refine Int.dvd_add ⟨k * u, by rw [← Int.mul_assoc, Int.mul_comm (k * u) (m : Int)]⟩ ?_
  refine dvd_sumFinZ n _ (fun j => ?_)
  have h1 : k * (v j * r j) = v j * (k * r j) := by
    rw [← Int.mul_assoc, Int.mul_comm k (v j), Int.mul_assoc]
  rw [h1]
  exact Int.dvd_mul_of_dvd_right (hdvd j)

def lcmDen : {n : Nat} → (Fin n → Rat) → Nat
  | 0, _ => 1
  | n + 1, a => Nat.lcm (lcmDen (fun j => a j.castSucc)) (a (Fin.last n)).den

theorem lcmDen_pos : {n : Nat} → (a : Fin n → Rat) → 1 ≤ lcmDen a
  | 0, _ => Nat.le_refl 1
  | n + 1, a => by
    simp only [lcmDen]
    have h1 : 0 < lcmDen (fun j => a j.castSucc) := lcmDen_pos _
    have h2 : 0 < (a (Fin.last n)).den := (a (Fin.last n)).den_pos
    exact Nat.lcm_pos h1 h2

theorem dvd_lcmDen : {n : Nat} → (a : Fin n → Rat) → ∀ j : Fin n, (a j).den ∣ lcmDen a
  | 0, _, j => Fin.elim0 j
  | n + 1, a, j => by
    by_cases hlt : j.val < n
    · have hj : j = (⟨j.val, hlt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hj]
      exact Nat.dvd_trans (dvd_lcmDen (fun k => a k.castSucc) ⟨j.val, hlt⟩) (Nat.dvd_lcm_left _ _)
    · have hj : j = Fin.last n := Fin.ext (show j.val = (Fin.last n).val from by change j.val = n; omega)
      rw [hj]
      exact Nat.dvd_lcm_right _ _

theorem isOrthogonalBasis_of_sub_intVec {n : Nat} (a : Fin n → Rat) (q : Fin n → Int)
    (B : Fin n → Fin n → Rat) :
    IsOrthogonalBasis a B ↔ IsOrthogonalBasis (fun j => a j - (q j : Rat)) B := by
  have hlattice : ∀ x, InLattice a x ↔ InLattice (fun j => a j - (q j : Rat)) x := by
    intro x
    constructor
    · rintro ⟨k, b, hxb⟩
      refine ⟨k, fun j => b j + k * q j, fun j => ?_⟩
      rw [hxb j, Rat.intCast_add, Rat.intCast_mul, rat_mul_sub]
      calc (k : Rat) * a j + (b j : Rat)
          = ((k : Rat) * a j - (k : Rat) * (q j : Rat) + (k : Rat) * (q j : Rat)) + (b j : Rat) := by
              rw [rat_sub_self_add]
        _ = ((k : Rat) * a j - (k : Rat) * (q j : Rat)) + ((b j : Rat) + (k : Rat) * (q j : Rat)) := by
              rw [Rat.add_assoc, Rat.add_comm ((k : Rat) * (q j : Rat)) (b j : Rat)]
    · rintro ⟨k, b, hxb⟩
      refine ⟨k, fun j => b j - k * q j, fun j => ?_⟩
      rw [hxb j]
      have hsub : ((b j - k * q j : Int) : Rat) = (b j : Rat) - (k : Rat) * (q j : Rat) := by
        rw [Int.sub_eq_add_neg, Rat.intCast_add, Rat.intCast_neg, Rat.intCast_mul, Rat.sub_eq_add_neg]
      calc (k : Rat) * (a j - (q j : Rat)) + (b j : Rat)
          = ((k : Rat) * a j - (k : Rat) * (q j : Rat)) + (b j : Rat) := by rw [rat_mul_sub]
        _ = ((k : Rat) * a j + -((k : Rat) * (q j : Rat))) + (b j : Rat) := by rw [Rat.sub_eq_add_neg]
        _ = (k : Rat) * a j + (-((k : Rat) * (q j : Rat)) + (b j : Rat)) := Rat.add_assoc _ _ _
        _ = (k : Rat) * a j + ((b j : Rat) + -((k : Rat) * (q j : Rat))) := by
              rw [Rat.add_comm (-((k : Rat) * (q j : Rat))) (b j : Rat)]
        _ = (k : Rat) * a j + ((b j : Rat) - (k : Rat) * (q j : Rat)) := by rw [← Rat.sub_eq_add_neg]
        _ = (k : Rat) * a j + ((b j - k * q j : Int) : Rat) := by rw [hsub]
  simp only [IsOrthogonalBasis, hlattice]

def rawNumVec {n : Nat} (a : Fin n → Rat) : Fin n → Int :=
  let D := lcmDen a
  fun j => (a j).num * ((D / (a j).den : Nat) : Int)

def normDenom {n : Nat} (a : Fin n → Rat) : Nat :=
  let D := lcmDen a
  let g := gcdList D (rawNumVec a)
  D / g

def normQuot {n : Nat} (a : Fin n → Rat) : Fin n → Int :=
  let D := lcmDen a
  let g := gcdList D (rawNumVec a)
  let m := D / g
  fun j => (rawNumVec a j / (g : Int)) / (m : Int)

def normNum {n : Nat} (a : Fin n → Rat) : Fin n → Int :=
  let D := lcmDen a
  let g := gcdList D (rawNumVec a)
  let m := D / g
  fun j => (rawNumVec a j / (g : Int)) % (m : Int)

theorem normDenom_pos {n : Nat} (a : Fin n → Rat) : 1 ≤ normDenom a := by
  simp only [normDenom]
  have hDpos : 1 ≤ lcmDen a := lcmDen_pos a
  have hgdvd : gcdList (lcmDen a) (rawNumVec a) ∣ lcmDen a := gcdList_dvd_m _ _
  have hmul : gcdList (lcmDen a) (rawNumVec a) * (lcmDen a / gcdList (lcmDen a) (rawNumVec a)) = lcmDen a :=
    Nat.mul_div_cancel' hgdvd
  by_cases hz : lcmDen a / gcdList (lcmDen a) (rawNumVec a) = 0
  · rw [hz, Nat.mul_zero] at hmul; omega
  · exact Nat.pos_of_ne_zero hz

theorem normNum_bounds {n : Nat} (a : Fin n → Rat) (j : Fin n) :
    0 ≤ normNum a j ∧ normNum a j < (normDenom a : Int) := by
  have hm1 : 1 ≤ normDenom a := normDenom_pos a
  have hmpos : (0 : Int) < (normDenom a : Int) := by omega
  have hmne : (normDenom a : Int) ≠ 0 := by omega
  change 0 ≤ (rawNumVec a j / (gcdList (lcmDen a) (rawNumVec a) : Int)) % (normDenom a : Int) ∧
         (rawNumVec a j / (gcdList (lcmDen a) (rawNumVec a) : Int)) % (normDenom a : Int) < (normDenom a : Int)
  exact ⟨Int.emod_nonneg _ hmne, Int.emod_lt_of_pos _ hmpos⟩

theorem norm_coord_eq {n : Nat} (a : Fin n → Rat) (j : Fin n) :
    a j - (normQuot a j : Rat) = (normNum a j : Rat) / ((normDenom a : Int) : Rat) := by
  let D := lcmDen a
  let g := gcdList D (rawNumVec a)
  let m := D / g
  have hDpos : 1 ≤ D := lcmDen_pos a
  have hgdvd : g ∣ D := gcdList_dvd_m D (rawNumVec a)
  have hgm : g * m = D := Nat.mul_div_cancel' hgdvd
  have hgpos : 1 ≤ g := by
    by_cases hgz : g = 0
    · rw [hgz, Nat.zero_mul] at hgm; omega
    · omega
  have hmpos : 1 ≤ m := normDenom_pos a
  have hgne : (g : Int) ≠ 0 := by omega
  have hden_pos : 0 < (a j).den := (a j).den_pos
  have hden_dvd : (a j).den ∣ D := dvd_lcmDen a j
  have hdk : (a j).den * (D / (a j).den) = D := Nat.mul_div_cancel' hden_dvd
  have hraw_rat : (rawNumVec a j : Rat) / ((D : Int) : Rat) = a j := by
    have hden_ne : (((a j).den : Int) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hD_ne : ((D : Int) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    calc (rawNumVec a j : Rat) / ((D : Int) : Rat)
        = (a j).num / (((a j).den : Int) : Rat) := by
            apply rat_div_eq_div_of_mul_eq hD_ne hden_ne
            simp only [rawNumVec]
            rw [Rat.intCast_mul, Rat.mul_assoc, Rat.mul_comm (((D / (a j).den : Nat) : Int) : Rat)]
            rw [← Rat.intCast_mul, ← Rat.intCast_mul]
            congr 1
            have hk : ((a j).den : Int) * ((D / (a j).den : Nat) : Int) = (D : Int) := by
              rw [← Int.natCast_mul, hdk]
            rw [hk, Rat.intCast_mul]
      _ = a j := rat_of_num_den (a j)
  rcases gcdList_dvd_coord D (rawNumVec a) j with ⟨u, hu⟩
  have hu_eq : rawNumVec a j / (g : Int) = u := by
    rw [hu]
    exact Int.mul_ediv_cancel_left u hgne
  have hm_ne : ((m : Int) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  have hD_ne : ((D : Int) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  have hu_rat : (u : Rat) / ((m : Int) : Rat) = a j := by
    rw [← hraw_rat]
    apply rat_div_eq_div_of_mul_eq hm_ne hD_ne
    rw [← Rat.intCast_mul, ← Rat.intCast_mul]
    congr 1
    have hD_int : (D : Int) = (g : Int) * (m : Int) := by
      rw [← hgm, Int.natCast_mul]
    rw [hu, hD_int]
    rw [← Int.mul_assoc, Int.mul_comm u (g : Int), Int.mul_assoc]
  have hdivmod : normQuot a j * (m : Int) + normNum a j = u := by
    simp only [normQuot, normNum]
    rw [hu_eq]
    exact Int.ediv_mul_add_emod u (m : Int)
  have hu_split : (u : Rat) = (normNum a j : Rat) + (normQuot a j : Rat) * ((m : Int) : Rat) := by
    rw [← hdivmod, Rat.intCast_add, Rat.intCast_mul]
    exact Rat.add_comm _ _
  apply Eq.symm
  refine (rat_div_eq_iff hm_ne).mpr ?_
  apply Eq.symm
  calc (a j - (normQuot a j : Rat)) * ((m : Int) : Rat)
      = a j * ((m : Int) : Rat) - (normQuot a j : Rat) * ((m : Int) : Rat) := rat_sub_mul _ _ _
    _ = ((u : Rat) / ((m : Int) : Rat)) * ((m : Int) : Rat) - (normQuot a j : Rat) * ((m : Int) : Rat) := by
          rw [hu_rat]
    _ = (u : Rat) - (normQuot a j : Rat) * ((m : Int) : Rat) := by
          rw [Rat.div_mul_cancel hm_ne]
    _ = (normNum a j : Rat) := by
          rw [hu_split, rat_add_sub_cancel]

theorem normNum_gcd {n : Nat} (a : Fin n → Rat) : gcdList (normDenom a) (normNum a) = 1 := by
  let D := lcmDen a
  let g := gcdList D (rawNumVec a)
  let m := normDenom a
  have hDpos : 1 ≤ D := lcmDen_pos a
  have hgdvd : g ∣ D := gcdList_dvd_m D (rawNumVec a)
  have hgm : g * m = D := Nat.mul_div_cancel' hgdvd
  have hgpos : 1 ≤ g := by
    by_cases hgz : g = 0
    · rw [hgz, Nat.zero_mul] at hgm; omega
    · omega
  have hgne : (g : Int) ≠ 0 := by omega
  rcases gcdList_bezout D (rawNumVec a) with ⟨u, v, huv⟩
  have hraw : ∀ j, rawNumVec a j = (g : Int) * (rawNumVec a j / (g : Int)) := by
    intro j
    rcases gcdList_dvd_coord D (rawNumVec a) j with ⟨t, ht⟩
    rw [ht, Int.mul_ediv_cancel_left t hgne]
  have hcancel : u * (m : Int) + sumFinZ n (fun j => v j * (rawNumVec a j / (g : Int))) = 1 := by
    apply Int.eq_of_mul_eq_mul_left hgne
    rw [Int.mul_one, Int.mul_add, ← sumFinZ_mul_left]
    have h1 : (g : Int) * (u * (m : Int)) = u * (D : Int) := by
      have hD : (D : Int) = (g : Int) * (m : Int) := by rw [← hgm, Int.natCast_mul]
      rw [hD, ← Int.mul_assoc, Int.mul_comm (g : Int) u, Int.mul_assoc]
    have h2 : (fun j => (g : Int) * (v j * (rawNumVec a j / (g : Int)))) =
              (fun j => v j * rawNumVec a j) := by
      funext j
      rw [← Int.mul_assoc, Int.mul_comm (g : Int) (v j), Int.mul_assoc, ← hraw j]
    rw [h1, h2]
    exact huv
  have hsplit : (fun j => v j * (rawNumVec a j / (g : Int))) =
                (fun j => (m : Int) * (v j * normQuot a j) + v j * normNum a j) := by
    funext j
    have hdm : normQuot a j * (m : Int) + normNum a j = rawNumVec a j / (g : Int) := by
      simp only [normQuot, normNum, m, normDenom]
      exact Int.ediv_mul_add_emod _ _
    rw [← hdm, Int.mul_add, ← Int.mul_assoc, Int.mul_comm (v j) (normQuot a j), Int.mul_comm (normQuot a j * v j) (m : Int), Int.mul_comm (normQuot a j) (v j)]
  rw [hsplit, sumFinZ_add, sumFinZ_mul_left] at hcancel
  exact gcdList_eq_one_of_bezout (u + sumFinZ n (fun j => v j * normQuot a j)) v (by
    change (u + sumFinZ n (fun j => v j * normQuot a j)) * (m : Int) +
      sumFinZ n (fun j => v j * normNum a j) = 1
    rw [Int.add_mul, Int.mul_comm (sumFinZ n (fun j => v j * normQuot a j)) (m : Int)]
    omega)

theorem norm_isOrthogonalBasis {n : Nat} (a : Fin n → Rat) (B : Fin n → Fin n → Rat) :
    IsOrthogonalBasis a B ↔
      IsOrthogonalBasis (fun j => (normNum a j : Rat) / ((normDenom a : Int) : Rat)) B := by
  have hfun : (fun j => a j - (normQuot a j : Rat)) =
              (fun j => (normNum a j : Rat) / ((normDenom a : Int) : Rat)) := by
    funext j; exact norm_coord_eq a j
  rw [← hfun]
  exact isOrthogonalBasis_of_sub_intVec a (normQuot a) B

theorem norm_hasOrthogonalBasis {n : Nat} (a : Fin n → Rat) :
    HasOrthogonalBasis a ↔
      HasOrthogonalBasis (fun j => (normNum a j : Rat) / ((normDenom a : Int) : Rat)) := by
  constructor <;> rintro ⟨B, hB⟩
  · exact ⟨B, (norm_isOrthogonalBasis a B).mp hB⟩
  · exact ⟨B, (norm_isOrthogonalBasis a B).mpr hB⟩

/-! ## 6. Cyclic-Coset Algorithm, Counting, and Vector Predicates -/

def FirstPos {n : Nat} (w : Fin n → Int) : Prop :=
  ∃ j : Fin n, 0 < w j ∧ ∀ j' : Fin n, j'.val < j.val → w j' = 0

def firstPosAux (n : Nat) (w : Fin n → Int) (i fuel : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if h : i < n then
      if w ⟨i, h⟩ = 0 then firstPosAux n w (i + 1) fuel'
      else decide (0 < w ⟨i, h⟩)
    else false

def firstPosBool {n : Nat} (w : Fin n → Int) : Bool := firstPosAux n w 0 n

theorem firstPosAux_eq_true_iff (n : Nat) (w : Fin n → Int) (fuel i : Nat) (hfuel : n - i ≤ fuel) :
    firstPosAux n w i fuel = true ↔
      ∃ j : Fin n, i ≤ j.val ∧ 0 < w j ∧ ∀ j' : Fin n, i ≤ j'.val → j'.val < j.val → w j' = 0 := by
  induction fuel generalizing i with
  | zero =>
    have hge : ¬ (i < n) := by omega
    simp only [firstPosAux]
    constructor
    · intro hf; cases hf
    · rintro ⟨j, hij, _⟩; exfalso; have := j.isLt; omega
  | succ fuel' ih =>
    by_cases h : i < n
    · have ih' := ih (i + 1) (by omega)
      simp only [firstPosAux, h, ↓reduceDIte]
      by_cases hz : w ⟨i, h⟩ = 0
      · simp only [hz, ↓reduceIte, ih']
        constructor
        · rintro ⟨j, hij, hjpos, hjz⟩
          refine ⟨j, by omega, hjpos, ?_⟩
          intro j' hj'1 hj'2
          by_cases heqi : j'.val = i
          · have hj'eq : j' = ⟨i, h⟩ := Fin.ext heqi
            rw [hj'eq, hz]
          · exact hjz j' (by omega) hj'2
        · rintro ⟨j, hij, hjpos, hjz⟩
          have hne : j.val ≠ i := by
            intro heq
            have hj_eq : j = ⟨i, h⟩ := Fin.ext heq
            rw [hj_eq, hz] at hjpos
            omega
          refine ⟨j, by omega, hjpos, ?_⟩
          intro j' hj'1 hj'2
          exact hjz j' (by omega) hj'2
      · simp only [hz, ↓reduceIte, decide_eq_true_eq]
        constructor
        · intro hpos
          refine ⟨⟨i, h⟩, Nat.le_refl i, hpos, ?_⟩
          intro j' hj'1 hj'2
          dsimp only at hj'2
          omega
        · rintro ⟨j, hij, hjpos, hjz⟩
          by_cases heqi : j.val = i
          · have hj_eq : j = ⟨i, h⟩ := Fin.ext heqi
            rw [← hj_eq]; exact hjpos
          · have hlt : (⟨i, h⟩ : Fin n).val < j.val := by dsimp only; omega
            have := hjz ⟨i, h⟩ (Nat.le_refl i) hlt
            contradiction
    · simp only [firstPosAux, h, ↓reduceDIte]
      constructor
      · intro hf; cases hf
      · rintro ⟨j, hij, _⟩; exfalso; have := j.isLt; omega

theorem firstPosBool_eq_true_iff {n : Nat} (w : Fin n → Int) :
    firstPosBool w = true ↔ FirstPos w := by
  simp only [firstPosBool, firstPosAux_eq_true_iff n w n 0 (by omega), FirstPos]
  constructor <;> rintro ⟨j, h⟩
  · exact ⟨j, h.2.1, fun j' hj' => h.2.2 j' (Nat.zero_le _) hj'⟩
  · exact ⟨j, Nat.zero_le _, h.1, fun j' _ hj' => h.2 j' hj'⟩

theorem firstPosAux_or_neg (n : Nat) (w : Fin n → Int) (fuel i : Nat) (hfuel : n - i ≤ fuel)
    (hnz : ∃ j : Fin n, i ≤ j.val ∧ w j ≠ 0) :
    firstPosAux n w i fuel = true ∨ firstPosAux n (fun j => -w j) i fuel = true := by
  induction fuel generalizing i with
  | zero =>
    exfalso; rcases hnz with ⟨j, hij, _⟩; have := j.isLt; omega
  | succ fuel' ih =>
    by_cases h : i < n
    · simp only [firstPosAux, h, ↓reduceDIte]
      by_cases hz : w ⟨i, h⟩ = 0
      · simp only [hz, ↓reduceIte, Int.neg_zero]
        rcases hnz with ⟨j, hij, hjne⟩
        have hjne_i : j.val ≠ i := by
          intro heq
          have hj_eq : j = ⟨i, h⟩ := Fin.ext heq
          rw [hj_eq] at hjne
          contradiction
        exact ih (i + 1) (by omega) ⟨j, by omega, hjne⟩
      · have hnegnz : -w ⟨i, h⟩ ≠ 0 := by omega
        rw [ite_eq_right_iff.mpr (fun a => absurd a hz),
            ite_eq_right_iff.mpr (fun a => absurd a hnegnz),
            decide_eq_true_eq, decide_eq_true_eq]
        omega
    · exfalso
      rcases hnz with ⟨j, hij, _⟩
      have := j.isLt; omega

theorem firstPos_or_neg {n : Nat} (w : Fin n → Int) (hnz : ∃ j, w j ≠ 0) :
    FirstPos w ∨ FirstPos (fun j => -w j) := by
  rcases hnz with ⟨j, hj⟩
  rcases firstPosAux_or_neg n w n 0 (by omega) ⟨j, Nat.zero_le _, hj⟩ with h1 | h2
  · left; exact (firstPosBool_eq_true_iff w).mp h1
  · right; exact (firstPosBool_eq_true_iff (fun t => -w t)).mp h2

theorem not_firstPos_and_neg {n : Nat} {w : Fin n → Int}
    (h1 : FirstPos w) (h2 : FirstPos (fun j => -w j)) : False := by
  rcases h1 with ⟨j1, hj1pos, hj1z⟩
  rcases h2 with ⟨j2, hj2pos, hj2z⟩
  dsimp only at hj2pos hj2z
  by_cases h12 : j1.val < j2.val
  · have hzero : -w j1 = 0 := hj2z j1 h12; omega
  · by_cases h21 : j2.val < j1.val
    · have hzero : w j2 = 0 := hj1z j2 h21; omega
    · have heq : j1 = j2 := Fin.ext (by omega)
      subst heq; omega

def filterFinAux (n : Nat) (p : Fin n → Bool) (i fuel : Nat) : List (Fin n) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    if h : i < n then
      if p ⟨i, h⟩ then ⟨i, h⟩ :: filterFinAux n p (i + 1) fuel'
      else filterFinAux n p (i + 1) fuel'
    else []

def filterFin {n : Nat} (p : Fin n → Bool) : List (Fin n) := filterFinAux n p 0 n

theorem mem_filterFinAux (n : Nat) (p : Fin n → Bool) (fuel i : Nat) (hfuel : n - i ≤ fuel)
    (j : Fin n) : j ∈ filterFinAux n p i fuel ↔ i ≤ j.val ∧ p j = true := by
  induction fuel generalizing i with
  | zero =>
    simp only [filterFinAux, List.not_mem_nil]
    constructor
    · intro hf; cases hf
    · rintro ⟨hij, _⟩; have := j.isLt; omega
  | succ fuel' ih =>
    by_cases h : i < n
    · have ih' := ih (i + 1) (by omega)
      simp only [filterFinAux, h, ↓reduceDIte]
      by_cases hp : p ⟨i, h⟩ = true
      · simp only [hp, ↓reduceIte, List.mem_cons, ih']
        constructor
        · rintro (rfl | ⟨hij, hpj⟩)
          · exact ⟨Nat.le_refl i, hp⟩
          · exact ⟨by omega, hpj⟩
        · rintro ⟨hij, hpj⟩
          by_cases heq : j.val = i
          · left; exact Fin.ext heq
          · right; exact ⟨by omega, hpj⟩
      · have hpf : p ⟨i, h⟩ = false := by cases hpv : p ⟨i, h⟩ <;> simp_all
        simp only [hpf, Bool.false_eq_true, ↓reduceIte, ih']
        constructor
        · rintro ⟨hij, hpj⟩; exact ⟨by omega, hpj⟩
        · rintro ⟨hij, hpj⟩
          have hne : j.val ≠ i := by
            intro heq
            have hj_eq : j = ⟨i, h⟩ := Fin.ext heq
            rw [hj_eq, hpf] at hpj
            cases hpj
          exact ⟨by omega, hpj⟩
    · simp only [filterFinAux, h, ↓reduceDIte, List.not_mem_nil]
      constructor
      · intro hf; cases hf
      · rintro ⟨hij, _⟩; have := j.isLt; omega

theorem mem_filterFin {n : Nat} (p : Fin n → Bool) (j : Fin n) :
    j ∈ filterFin p ↔ p j = true := by
  simp only [filterFin, mem_filterFinAux n p n 0 (by omega)]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨Nat.zero_le _, h⟩

theorem filterFinAux_ge (n : Nat) (p : Fin n → Bool) :
    (fuel i : Nat) → ∀ j ∈ filterFinAux n p i fuel, i ≤ j.val
  | 0, _, _, hj => by simp [filterFinAux] at hj
  | fuel' + 1, i, j, hj => by
    by_cases h : i < n
    · simp only [filterFinAux, h, ↓reduceDIte] at hj
      split at hj
      · rcases List.mem_cons.mp hj with rfl | hrest
        · exact Nat.le_refl _
        · have := filterFinAux_ge n p fuel' (i + 1) j hrest; omega
      · have := filterFinAux_ge n p fuel' (i + 1) j hj; omega
    · simp only [filterFinAux, h, ↓reduceDIte, List.not_mem_nil] at hj

theorem filterFinAux_nodup (n : Nat) (p : Fin n → Bool) (fuel i : Nat) :
    (filterFinAux n p i fuel).Nodup := by
  induction fuel generalizing i with
  | zero => exact List.nodup_nil
  | succ fuel' ih =>
    by_cases h : i < n
    · simp only [filterFinAux, h, ↓reduceDIte]
      split
      · refine List.nodup_cons.mpr ⟨?_, ih (i + 1)⟩
        intro hmem
        have hge : i + 1 ≤ i := filterFinAux_ge n p fuel' (i + 1) ⟨i, h⟩ hmem
        omega
      · exact ih (i + 1)
    · simp only [filterFinAux, h, ↓reduceDIte, List.nodup_nil]

theorem filterFin_nodup {n : Nat} (p : Fin n → Bool) : (filterFin p).Nodup :=
  filterFinAux_nodup n p n 0

def zeroIndices {n : Nat} (r : Fin n → Int) : List (Fin n) :=
  filterFin (fun j => decide (r j = 0))

def zeroCount {n : Nat} (r : Fin n → Int) : Nat := (zeroIndices r).length

theorem mem_zeroIndices {n : Nat} (r : Fin n → Int) (j : Fin n) :
    j ∈ zeroIndices r ↔ r j = 0 := by
  simp only [zeroIndices, mem_filterFin, decide_eq_true_eq]

theorem zeroIndices_nodup {n : Nat} (r : Fin n → Int) : (zeroIndices r).Nodup :=
  filterFin_nodup _

theorem list_nodup_getElem_inj {α : Type} : (l : List α) → l.Nodup →
    ∀ (i₁ i₂ : Nat) (h₁ : i₁ < l.length) (h₂ : i₂ < l.length),
      l[i₁] = l[i₂] → i₁ = i₂
  | [], _, _, _, h₁, _, _ => by cases h₁
  | x :: xs, hnd, 0, 0, _, _, _ => rfl
  | x :: xs, hnd, 0, i₂ + 1, _, h₂, heq => by
    exfalso
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hlt2 : i₂ < xs.length := by simp at h₂; omega
    have hmem : xs[i₂]'hlt2 ∈ xs := List.getElem_mem hlt2
    have hval : x = xs[i₂]'hlt2 := heq
    exact hx (hval ▸ hmem)
  | x :: xs, hnd, i₁ + 1, 0, h₁, _, heq => by
    exfalso
    have hx : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hlt1 : i₁ < xs.length := by simp at h₁; omega
    have hmem : xs[i₁]'hlt1 ∈ xs := List.getElem_mem hlt1
    have hval : xs[i₁]'hlt1 = x := heq
    exact hx (hval ▸ hmem)
  | x :: xs, hnd, i₁ + 1, i₂ + 1, h₁, h₂, heq => by
    have hlt1 : i₁ < xs.length := by simp at h₁; omega
    have hlt2 : i₂ < xs.length := by simp at h₂; omega
    have hrest := list_nodup_getElem_inj xs (List.nodup_cons.mp hnd).2 i₁ i₂ hlt1 hlt2 heq
    omega

theorem list_nodup_map {α β : Type} (f : α → β) (hf : ∀ x y, f x = f y → x = y) :
    (l : List α) → l.Nodup → (l.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    refine List.nodup_cons.mpr ⟨?_, list_nodup_map f hf xs hxs⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact hx (hf y x hfy ▸ hy)

def omitFin {k : Nat} (i₀ : Fin (k + 1)) (i : Fin k) : Fin (k + 1) :=
  if h : i.val < i₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

theorem omitFin_ne {k : Nat} (i₀ : Fin (k + 1)) (i : Fin k) : omitFin i₀ i ≠ i₀ := by
  intro heq
  have hval : (omitFin i₀ i).val = i₀.val := congrArg Fin.val heq
  simp only [omitFin] at hval
  split at hval
  · dsimp only at hval; omega
  · dsimp only at hval; omega

theorem omitFin_inj {k : Nat} (i₀ : Fin (k + 1)) (i₁ i₂ : Fin k)
    (h : omitFin i₀ i₁ = omitFin i₀ i₂) : i₁ = i₂ := by
  have hval : (omitFin i₀ i₁).val = (omitFin i₀ i₂).val := congrArg Fin.val h
  simp only [omitFin] at hval
  split at hval <;> split at hval <;> dsimp only at hval <;> exact Fin.ext (by omega)

theorem fin_inj_le : (M : Nat) → (n : Nat) → (f : Fin n → Fin M) →
    (∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂) → n ≤ M
  | 0, 0, _, _ => Nat.le_refl 0
  | 0, _ + 1, f, _ => Fin.elim0 (f ⟨0, Nat.succ_pos _⟩)
  | M + 1, 0, _, _ => Nat.zero_le _
  | M + 1, k + 1, f, hinj => by
    by_cases hhit : ∃ i₀ : Fin (k + 1), f i₀ = Fin.last M
    · rcases hhit with ⟨i₀, hi₀⟩
      have hne_last : ∀ i : Fin k, (f (omitFin i₀ i)).val < M := by
        intro i
        have hne : f (omitFin i₀ i) ≠ Fin.last M := by
          intro hlast
          have heq : f (omitFin i₀ i) = f i₀ := hlast.trans hi₀.symm
          exact omitFin_ne i₀ i (hinj _ _ heq)
        have hval_ne : (f (omitFin i₀ i)).val ≠ M := by
          intro hval
          exact hne (Fin.ext (show (f (omitFin i₀ i)).val = (Fin.last M).val from by change _ = M; exact hval))
        have hlt := (f (omitFin i₀ i)).isLt
        omega
      let g : Fin k → Fin M := fun i => ⟨(f (omitFin i₀ i)).val, hne_last i⟩
      have hg_inj : ∀ i₁ i₂, g i₁ = g i₂ → i₁ = i₂ := by
        intro i₁ i₂ heq
        have hval : (g i₁).val = (g i₂).val := congrArg Fin.val heq
        exact omitFin_inj i₀ i₁ i₂ (hinj _ _ (Fin.ext hval))
      have hle := fin_inj_le M k g hg_inj
      omega
    · have hne_last : ∀ i : Fin (k + 1), (f i).val < M := by
        intro i
        have hval_ne : (f i).val ≠ M := by
          intro hval
          apply hhit
          exact ⟨i, Fin.ext (show (f i).val = (Fin.last M).val from by change _ = M; exact hval)⟩
        have hlt := (f i).isLt
        omega
      let g : Fin (k + 1) → Fin M := fun i => ⟨(f i).val, hne_last i⟩
      have hg_inj : ∀ i₁ i₂, g i₁ = g i₂ → i₁ = i₂ := by
        intro i₁ i₂ heq
        have hval : (g i₁).val = (g i₂).val := congrArg Fin.val heq
        exact hinj i₁ i₂ (Fin.ext hval)
      have hle := fin_inj_le M (k + 1) g hg_inj
      omega

theorem sumFinZ_mono : (n : Nat) → (f g : Fin n → Int) →
    (∀ j, f j ≤ g j) → sumFinZ n f ≤ sumFinZ n g
  | 0, _, _, _ => Int.le_refl 0
  | n + 1, f, g, hfg => by
    simp only [sumFinZ]
    have h1 := sumFinZ_mono n (fun j => f j.castSucc) (fun j => g j.castSucc) (fun j => hfg j.castSucc)
    have h2 := hfg (Fin.last n)
    omega

theorem sumFinZ_ge_three_of_three_ge_one {n : Nat} (f : Fin n → Int)
    (hf : ∀ j, 0 ≤ f j) (j₁ j₂ j₃ : Fin n)
    (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃)
    (hf₁ : 1 ≤ f j₁) (hf₂ : 1 ≤ f j₂) (hf₃ : 1 ≤ f j₃) :
    3 ≤ sumFinZ n f := by
  let g : Fin n → Int := fun j =>
    (if j = j₁ then 1 else 0) + (if j = j₂ then 1 else 0) + (if j = j₃ then 1 else 0)
  have hle : ∀ j, g j ≤ f j := by
    intro j
    simp only [g]
    by_cases h1 : j = j₁
    · subst h1
      have hne2 : ¬ j = j₂ := h₁₂
      have hne3 : ¬ j = j₃ := h₁₃
      simp only [ite_eq_right_iff.mpr (fun h => absurd h hne2),
                 ite_eq_right_iff.mpr (fun h => absurd h hne3)]
      omega
    · by_cases h2 : j = j₂
      · subst h2
        have hne3 : ¬ j = j₃ := h₂₃
        simp only [ite_eq_right_iff.mpr (fun h => absurd h h1),
                   ite_eq_right_iff.mpr (fun h => absurd h hne3)]
        omega
      · by_cases h3 : j = j₃
        · subst h3
          simp only [ite_eq_right_iff.mpr (fun h => absurd h h1),
                     ite_eq_right_iff.mpr (fun h => absurd h h2)]
          omega
        · simp only [ite_eq_right_iff.mpr (fun h => absurd h h1),
                     ite_eq_right_iff.mpr (fun h => absurd h h2),
                     ite_eq_right_iff.mpr (fun h => absurd h h3)]
          exact hf j
  have hmono := sumFinZ_mono n g f hle
  have hgsum : sumFinZ n g = 3 := by
    simp only [g]
    rw [sumFinZ_add, sumFinZ_add, sumFinZ_basis, sumFinZ_basis, sumFinZ_basis]
    omega
  omega

def baseCoord (m : Nat) (res : Int) : Int :=
  if 2 * res ≤ (m : Int) then res else res - (m : Int)

def flipAt {n : Nat} (jFlip : Fin n) (s : Bool) (w : Fin n → Int) : Fin n → Int :=
  fun j => if j = jFlip then (if s then w j else -w j) else w j

def candVecsForCoset (n m : Nat) (r : Fin n → Int) (k : Nat) : List (Fin n → Int) :=
  let res : Fin n → Int := fun j => ((k : Int) * r j) % (m : Int)
  let w0 : Fin n → Int := fun j => baseCoord m (res j)
  let ties := filterFin (fun j => decide (2 * res j = (m : Int)))
  match ties with
  | [] => [w0]
  | [j1] => [w0, flipAt j1 false w0]
  | [j1, j2] => [w0, flipAt j2 false w0, flipAt j1 false w0, flipAt j1 false (flipAt j2 false w0)]
  | _ => []

def isCosetCandidateBool (n m : Nat) (r w : Fin n → Int) : Bool :=
  let Q := normSqZ w
  firstPosBool w &&
  decide (0 < Q) &&
  decide ((sumFinZ n (fun j => w j * r j)) % Q = 0) &&
  (filterFin (fun j => decide ((m : Int) * w j % Q ≠ 0))).isEmpty

def cosetRangeAux (n m : Nat) (r : Fin n → Int) (k fuel : Nat) : List (Fin n → Int) :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    (candVecsForCoset n m r k).filter (isCosetCandidateBool n m r) ++
      cosetRangeAux n m r (k + 1) fuel'

def cosetSplittingList (n m : Nat) (r : Fin n → Int) : List (Fin n → Int) :=
  cosetRangeAux n m r 1 (m - 1)

theorem mem_cosetRangeAux {n m : Nat} (r : Fin n → Int) (k0 fuel : Nat) (w : Fin n → Int) :
    w ∈ cosetRangeAux n m r k0 fuel ↔
      ∃ k, k0 ≤ k ∧ k < k0 + fuel ∧
        w ∈ candVecsForCoset n m r k ∧ isCosetCandidateBool n m r w = true := by
  induction fuel generalizing k0 with
  | zero =>
    simp only [cosetRangeAux, List.not_mem_nil]
    constructor
    · intro h; cases h
    · rintro ⟨k, hk1, hk2, _⟩; omega
  | succ fuel ih =>
    simp only [cosetRangeAux, List.mem_append, List.mem_filter, ih (k0 + 1)]
    constructor
    · rintro (⟨hc, hok⟩ | ⟨k, hk1, hk2, hc, hok⟩)
      · exact ⟨k0, Nat.le_refl _, by omega, hc, hok⟩
      · exact ⟨k, by omega, by omega, hc, hok⟩
    · rintro ⟨k, hk1, hk2, hc, hok⟩
      by_cases heq : k = k0
      · subst heq; left; exact ⟨hc, hok⟩
      · right; exact ⟨k, by omega, by omega, hc, hok⟩

theorem mem_cosetSplittingList {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int) (w : Fin n → Int) :
    w ∈ cosetSplittingList n m r ↔
      ∃ k, 1 ≤ k ∧ k < m ∧
        w ∈ candVecsForCoset n m r k ∧ isCosetCandidateBool n m r w = true := by
  simp only [cosetSplittingList, mem_cosetRangeAux]
  have hadd : 1 + (m - 1) = m := by omega
  rw [hadd]

theorem int_natAbs_sq (x : Int) : x * x = ((x.natAbs : Int) * (x.natAbs : Int)) := by
  by_cases hx : 0 ≤ x
  · have h1 : (x.natAbs : Int) = x := Int.ofNat_natAbs_of_nonneg hx
    rw [h1]
  · have hneg : 0 ≤ -x := by omega
    have h1 : ((-x).natAbs : Int) = -x := Int.ofNat_natAbs_of_nonneg hneg
    rw [Int.natAbs_neg] at h1
    rw [h1, Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem int_two_le_sq_of_two_le {x : Nat} (hx : 2 ≤ x) : 2 * (x : Int) ≤ (x : Int) * (x : Int) := by
  have h1 : (2 : Int) ≤ (x : Int) := by omega
  have h0 : (0 : Int) ≤ (x : Int) := by omega
  exact Int.mul_le_mul_of_nonneg_right h1 h0

theorem sumFinZ_ge_one {n : Nat} (f : Fin n → Int) (hf : ∀ j, 0 ≤ f j) (j₀ : Fin n) :
    f j₀ ≤ sumFinZ n f := by
  let g : Fin n → Int := fun j => if j = j₀ then f j₀ else 0
  have hle : ∀ j, g j ≤ f j := by
    intro j
    simp only [g]
    by_cases h : j = j₀
    · subst h; rw [ite_eq_left_iff.mpr (fun a => absurd rfl a)]; exact Int.le_refl _
    · rw [ite_eq_right_iff.mpr (fun a => absurd a h)]; exact hf j
  have hmono := sumFinZ_mono n g f hle
  have hg : sumFinZ n g = f j₀ := sumFinZ_basis n j₀ (f j₀)
  omega

theorem sumFinZ_ge_two {n : Nat} (f : Fin n → Int) (hf : ∀ j, 0 ≤ f j)
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    f j₁ + f j₂ ≤ sumFinZ n f := by
  let g : Fin n → Int := fun j => (if j = j₁ then f j₁ else 0) + (if j = j₂ then f j₂ else 0)
  have hle : ∀ j, g j ≤ f j := by
    intro j
    simp only [g]
    by_cases h1 : j = j₁
    · subst h1
      rw [ite_eq_left_iff.mpr (fun a => absurd rfl a), ite_eq_right_iff.mpr (fun a => absurd a hne)]
      omega
    · by_cases h2 : j = j₂
      · subst h2
        rw [ite_eq_right_iff.mpr (fun a => absurd a h1), ite_eq_left_iff.mpr (fun a => absurd rfl a)]
        omega
      · rw [ite_eq_right_iff.mpr (fun a => absurd a h1), ite_eq_right_iff.mpr (fun a => absurd a h2)]
        exact hf j
  have hmono := sumFinZ_mono n g f hle
  have hg : sumFinZ n g = f j₁ + f j₂ := by
    simp only [g]; rw [sumFinZ_add, sumFinZ_basis, sumFinZ_basis]
  omega

theorem baseCoord_congr_and_bounds {m : Nat} (hm : 1 ≤ m) (k : Int) (rj0 : Int) :
    let res := (k * rj0) % (m : Int)
    let b := baseCoord m res
    (∃ t : Int, b = k * rj0 + (m : Int) * t) ∧
    (2 * res ≤ (m : Int) → (0 ≤ b ∧ 2 * b ≤ (m : Int))) ∧
    ((m : Int) < 2 * res → (-(m : Int) < 2 * b ∧ b < 0)) := by
  intro res b
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have hm_ne : (m : Int) ≠ 0 := by omega
  have hmod_ge : 0 ≤ res := Int.emod_nonneg _ hm_ne
  have hmod_lt : res < (m : Int) := Int.emod_lt_of_pos _ hm_pos
  have hdiv : (m : Int) * ((k * rj0) / (m : Int)) + res = k * rj0 :=
    Int.mul_ediv_add_emod (k * rj0) (m : Int)
  refine ⟨?_, ?_, ?_⟩
  · by_cases hle : 2 * res ≤ (m : Int)
    · refine ⟨-((k * rj0) / (m : Int)), ?_⟩
      simp only [b, baseCoord, ite_eq_left_iff.mpr (fun a => absurd hle a)]
      rw [Int.mul_neg]; omega
    · refine ⟨-((k * rj0) / (m : Int)) - 1, ?_⟩
      simp only [b, baseCoord, ite_eq_right_iff.mpr (fun a => absurd a hle)]
      rw [Int.mul_sub, Int.mul_neg, Int.mul_one]; omega
  · intro hle
    simp only [b, baseCoord, ite_eq_left_iff.mpr (fun a => absurd hle a)]
    omega
  · intro hlt
    have hnot : ¬ (2 * res ≤ (m : Int)) := by omega
    simp only [b, baseCoord, ite_eq_right_iff.mpr (fun a => absurd a hnot)]
    omega

theorem candVecsForCoset_props {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int) (k : Nat) :
    ∀ w ∈ candVecsForCoset n m r k,
      (∀ j : Fin n, ∃ t : Int, w j = (k : Int) * r j + (m : Int) * t) ∧
      (∀ j : Fin n, -(m : Int) ≤ 2 * w j ∧ 2 * w j ≤ (m : Int)) := by
  let res : Fin n → Int := fun j => ((k : Int) * r j) % (m : Int)
  let w0 : Fin n → Int := fun j => baseCoord m (res j)
  let ties := filterFin (fun j => decide (2 * res j = (m : Int)))
  have hw0_ok : (∀ j : Fin n, ∃ t : Int, w0 j = (k : Int) * r j + (m : Int) * t) ∧
                (∀ j : Fin n, -(m : Int) ≤ 2 * w0 j ∧ 2 * w0 j ≤ (m : Int)) := by
    constructor
    · intro j; exact (baseCoord_congr_and_bounds hm (k : Int) (r j)).1
    · intro j
      have hb := baseCoord_congr_and_bounds hm (k : Int) (r j)
      dsimp only at hb
      dsimp only [w0, res]
      by_cases hle : 2 * (((k : Int) * r j) % (m : Int)) ≤ (m : Int)
      · have hpos := hb.2.1 hle; omega
      · have hneg := hb.2.2 (by omega); omega
  have hflip_ok : ∀ {w : Fin n → Int} {jFlip : Fin n}, jFlip ∈ ties →
      ((∀ j : Fin n, ∃ t : Int, w j = (k : Int) * r j + (m : Int) * t) ∧
       (∀ j : Fin n, -(m : Int) ≤ 2 * w j ∧ 2 * w j ≤ (m : Int))) →
      (∀ j : Fin n, ∃ t : Int, flipAt jFlip false w j = (k : Int) * r j + (m : Int) * t) ∧
      (∀ j : Fin n, -(m : Int) ≤ 2 * flipAt jFlip false w j ∧ 2 * flipAt jFlip false w j ≤ (m : Int)) := by
    intro w jFlip hmem hw
    have htie : 2 * res jFlip = (m : Int) := by
      have := (mem_filterFin _ jFlip).mp hmem
      simp only [decide_eq_true_eq] at this
      exact this
    have hdiv : (m : Int) * (((k : Int) * r jFlip) / (m : Int)) + res jFlip = (k : Int) * r jFlip :=
      Int.mul_ediv_add_emod _ _
    constructor
    · intro j
      simp only [flipAt]
      by_cases hj : j = jFlip
      · subst hj
        rcases hw.1 j with ⟨t, ht⟩
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨-t - 2 * (((k : Int) * r j) / (m : Int)) - 1, ?_⟩
        rw [ht, Int.mul_sub, Int.mul_sub, Int.mul_neg]
        have hmul2 : (m : Int) * (2 * (((k : Int) * r j) / (m : Int))) =
            2 * ((m : Int) * (((k : Int) * r j) / (m : Int))) := by
          rw [Int.mul_comm (m : Int) (2 * _), Int.mul_assoc, Int.mul_comm (((k : Int) * r j) / (m : Int)) (m : Int)]
        rw [hmul2]
        dsimp only [res] at htie hdiv
        omega
      · rw [ite_eq_right_iff.mpr (fun a => absurd a hj)]; exact hw.1 j
    · intro j
      simp only [flipAt]
      by_cases hj : j = jFlip
      · subst hj; simp only [Bool.false_eq_true, ↓reduceIte]; have := hw.2 j; omega
      · rw [ite_eq_right_iff.mpr (fun a => absurd a hj)]; exact hw.2 j
  intro w hw
  simp only [candVecsForCoset] at hw
  change w ∈ match ties with
    | [] => [w0]
    | [j1] => [w0, flipAt j1 false w0]
    | [j1, j2] => [w0, flipAt j2 false w0, flipAt j1 false w0, flipAt j1 false (flipAt j2 false w0)]
    | _ => [] at hw
  cases hties : ties with
  | nil =>
    rw [hties] at hw; simp only [List.mem_singleton] at hw; rw [hw]; exact hw0_ok
  | cons j1 t1 =>
    cases t1 with
    | nil =>
      rw [hties] at hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      have hj1 : j1 ∈ ties := by rw [hties]; exact List.mem_cons_self
      rcases hw with rfl | rfl
      · exact hw0_ok
      · exact hflip_ok hj1 hw0_ok
    | cons j2 t2 =>
      cases t2 with
      | nil =>
        rw [hties] at hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        have hj1 : j1 ∈ ties := by rw [hties]; exact List.mem_cons_self
        have hj2 : j2 ∈ ties := by rw [hties]; exact List.mem_cons_of_mem _ List.mem_cons_self
        rcases hw with rfl | rfl | rfl | rfl
        · exact hw0_ok
        · exact hflip_ok hj2 hw0_ok
        · exact hflip_ok hj1 hw0_ok
        · exact hflip_ok hj1 (hflip_ok hj2 hw0_ok)
      | cons j3 t3 =>
        rw [hties] at hw; cases hw

theorem coset_coord_unique {m : Nat} (hm : 1 ≤ m) (k : Int) (rj0 wj : Int)
    (hcongr : ∃ t : Int, wj = k * rj0 + (m : Int) * t)
    (hbd : -(m : Int) ≤ 2 * wj ∧ 2 * wj ≤ (m : Int)) :
    let res := (k * rj0) % (m : Int)
    (2 * res ≠ (m : Int) → wj = baseCoord m res) ∧
    (2 * res = (m : Int) → wj = baseCoord m res ∨ wj = -baseCoord m res) := by
  intro res
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have hm_ne : (m : Int) ≠ 0 := by omega
  have hmod_ge : 0 ≤ res := Int.emod_nonneg _ hm_ne
  have hmod_lt : res < (m : Int) := Int.emod_lt_of_pos _ hm_pos
  rcases hcongr with ⟨t0, ht0⟩
  have hdiv : (m : Int) * ((k * rj0) / (m : Int)) + res = k * rj0 :=
    Int.mul_ediv_add_emod (k * rj0) (m : Int)
  let s : Int := t0 + (k * rj0) / (m : Int)
  have hwj : wj = res + (m : Int) * s := by
    simp only [s]; rw [Int.mul_add]; omega
  have hs_range : s = 0 ∨ s = -1 := by
    by_cases hs1 : 1 ≤ s
    · have hmle : (m : Int) ≤ (m : Int) * s := by
        calc (m : Int) = (m : Int) * 1 := (Int.mul_one _).symm
          _ ≤ (m : Int) * s := Int.mul_le_mul_of_nonneg_left hs1 (by omega)
      omega
    · by_cases hs2 : s ≤ -2
      · have hmle : 2 * (m : Int) ≤ (m : Int) * (-s) := by
          have : (2 : Int) ≤ -s := by omega
          calc 2 * (m : Int) = (m : Int) * 2 := Int.mul_comm _ _
            _ ≤ (m : Int) * (-s) := Int.mul_le_mul_of_nonneg_left this (by omega)
        have hneg : (m : Int) * s = -((m : Int) * (-s)) := by rw [Int.mul_neg, Int.neg_neg]
        omega
      · omega
  constructor
  · intro hne
    rcases hs_range with hs0 | hsm1
    · rw [hs0, Int.mul_zero, Int.add_zero] at hwj
      have hle : 2 * res ≤ (m : Int) := by omega
      simp only [baseCoord, ite_eq_left_iff.mpr (fun a => absurd hle a)]
      exact hwj
    · rw [hsm1, Int.mul_neg, Int.mul_one] at hwj
      have hgt : (m : Int) < 2 * res := by omega
      have hnot : ¬ (2 * res ≤ (m : Int)) := by omega
      simp only [baseCoord, ite_eq_right_iff.mpr (fun a => absurd a hnot)]
      omega
  · intro heq
    have hle : 2 * res ≤ (m : Int) := by omega
    simp only [baseCoord, ite_eq_left_iff.mpr (fun a => absurd hle a)]
    rcases hs_range with hs0 | hsm1
    · left; rw [hs0, Int.mul_zero, Int.add_zero] at hwj; exact hwj
    · right; rw [hsm1, Int.mul_neg, Int.mul_one] at hwj; omega

theorem candVecsForCoset_mem_of_centered {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int) (k : Nat)
    (w : Fin n → Int)
    (hcongr : ∀ j : Fin n, ∃ t : Int, w j = (k : Int) * r j + (m : Int) * t)
    (hbd : ∀ j : Fin n, -(m : Int) ≤ 2 * w j ∧ 2 * w j ≤ (m : Int))
    (hties : (filterFin (fun j => decide (2 * (((k : Int) * r j) % (m : Int)) = (m : Int)))).length ≤ 2) :
    w ∈ candVecsForCoset n m r k := by
  let res : Fin n → Int := fun j => ((k : Int) * r j) % (m : Int)
  let w0 : Fin n → Int := fun j => baseCoord m (res j)
  let ties := filterFin (fun j => decide (2 * res j = (m : Int)))
  have hw_non_tie : ∀ j : Fin n, j ∉ ties → w j = w0 j := by
    intro j hjnot
    have hne : 2 * res j ≠ (m : Int) := by
      intro heq
      apply hjnot
      exact (mem_filterFin _ j).mpr (decide_eq_true_eq.mpr heq)
    exact (coset_coord_unique hm (k : Int) (r j) (w j) (hcongr j) (hbd j)).1 hne
  have hw_tie : ∀ j : Fin n, j ∈ ties → w j = w0 j ∨ w j = -w0 j := by
    intro j hjmem
    have heq : 2 * res j = (m : Int) := decide_eq_true_eq.mp ((mem_filterFin _ j).mp hjmem)
    exact (coset_coord_unique hm (k : Int) (r j) (w j) (hcongr j) (hbd j)).2 heq
  have hnodup : ties.Nodup := filterFin_nodup _
  simp only [candVecsForCoset]
  change w ∈ match ties with
    | [] => [w0]
    | [j1] => [w0, flipAt j1 false w0]
    | [j1, j2] => [w0, flipAt j2 false w0, flipAt j1 false w0, flipAt j1 false (flipAt j2 false w0)]
    | _ => []
  cases hts : ties with
  | nil =>
    simp only [List.mem_singleton]
    funext j
    apply hw_non_tie j
    rw [hts]; exact List.not_mem_nil
  | cons j1 t1 =>
    cases t1 with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      have hj1 : j1 ∈ ties := by rw [hts]; exact List.mem_cons_self
      rcases hw_tie j1 hj1 with hj1p | hj1n
      · left; funext j
        by_cases h : j = j1
        · subst h; exact hj1p
        · apply hw_non_tie j; intro hmem; rw [hts] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; exact h hmem
      · right; funext j
        simp only [flipAt]
        by_cases h : j = j1
        · subst h; rw [ite_eq_left_iff.mpr (fun a => absurd rfl a)]; exact hj1n
        · rw [ite_eq_right_iff.mpr (fun a => absurd a h)]
          apply hw_non_tie j; intro hmem; rw [hts] at hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; exact h hmem
    | cons j2 t2 =>
      cases t2 with
      | nil =>
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        have hj1 : j1 ∈ ties := by rw [hts]; exact List.mem_cons_self
        have hj2 : j2 ∈ ties := by rw [hts]; exact List.mem_cons_of_mem _ List.mem_cons_self
        have hj12 : j1 ≠ j2 := by
          rw [hts] at hnodup
          have := (List.nodup_cons.mp hnodup).1
          intro heq; apply this; rw [heq]; exact List.mem_cons_self
        rcases hw_tie j1 hj1 with hj1p | hj1n <;> rcases hw_tie j2 hj2 with hj2p | hj2n
        · left; funext j
          by_cases h1 : j = j1
          · subst h1; exact hj1p
          · by_cases h2 : j = j2
            · subst h2; exact hj2p
            · apply hw_non_tie j
              rw [hts]; simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro (rfl | rfl) <;> contradiction
        · right; left; funext j
          simp only [flipAt]
          by_cases h1 : j = j1
          · subst h1; rw [ite_eq_right_iff.mpr (fun a => absurd a hj12)]; exact hj1p
          · by_cases h2 : j = j2
            · subst h2; rw [ite_eq_left_iff.mpr (fun a => absurd rfl a)]; exact hj2n
            · rw [ite_eq_right_iff.mpr (fun a => absurd a h2)]
              apply hw_non_tie j
              rw [hts]; simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro (rfl | rfl) <;> contradiction
        · right; right; left; funext j
          simp only [flipAt]
          by_cases h1 : j = j1
          · subst h1; rw [ite_eq_left_iff.mpr (fun a => absurd rfl a)]; exact hj1n
          · by_cases h2 : j = j2
            · subst h2; rw [ite_eq_right_iff.mpr (fun a => absurd a h1)]; exact hj2p
            · rw [ite_eq_right_iff.mpr (fun a => absurd a h1)]
              apply hw_non_tie j
              rw [hts]; simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro (rfl | rfl) <;> contradiction
        · right; right; right; funext j
          simp only [flipAt]
          by_cases h1 : j = j1
          · subst h1; rw [ite_eq_left_iff.mpr (fun a => absurd rfl a), ite_eq_right_iff.mpr (fun a => absurd a hj12)]; exact hj1n
          · by_cases h2 : j = j2
            · subst h2; rw [ite_eq_right_iff.mpr (fun a => absurd a h1), ite_eq_left_iff.mpr (fun a => absurd rfl a)]; exact hj2n
            · rw [ite_eq_right_iff.mpr (fun a => absurd a h1), ite_eq_right_iff.mpr (fun a => absurd a h2)]
              apply hw_non_tie j
              rw [hts]; simp only [List.mem_cons, List.not_mem_nil, or_false]
              rintro (rfl | rfl) <;> contradiction
      | cons j3 t3 =>
        exfalso
        change ties.length ≤ 2 at hties
        rw [hts] at hties
        simp only [List.length_cons] at hties
        omega

theorem two_abs_eq_normSqZ_at_most_two {n : Nat} (c : Fin n → Int)
    (hD : 2 ≤ normSqZ c) (j₁ j₂ j₃ : Fin n)
    (h₁₂ : j₁ ≠ j₂) (h₁₃ : j₁ ≠ j₃) (h₂₃ : j₂ ≠ j₃)
    (hc₁ : 2 * ((c j₁).natAbs : Int) = normSqZ c)
    (hc₂ : 2 * ((c j₂).natAbs : Int) = normSqZ c)
    (hc₃ : 2 * ((c j₃).natAbs : Int) = normSqZ c) : False := by
  have ha1 : 1 ≤ (c j₁).natAbs := by omega
  have ha2 : 1 ≤ (c j₂).natAbs := by omega
  have ha3 : 1 ≤ (c j₃).natAbs := by omega
  have hnonneg : ∀ j : Fin n, 0 ≤ c j * c j := fun j => by
    rw [int_natAbs_sq]; exact Int.mul_nonneg (by omega) (by omega)
  by_cases ha1_eq : (c j₁).natAbs = 1
  · have hD2 : normSqZ c = 2 := by rw [← hc₁, ha1_eq]; rfl
    have hsq1 : 1 ≤ c j₁ * c j₁ := by rw [int_natAbs_sq, ha1_eq]; decide
    have hsq2 : 1 ≤ c j₂ * c j₂ := by
      rw [int_natAbs_sq]; have h1 : (1 : Int) ≤ (c j₂).natAbs := by omega
      exact Int.mul_le_mul h1 h1 (by omega) (by omega)
    have hsq3 : 1 ≤ c j₃ * c j₃ := by
      rw [int_natAbs_sq]; have h1 : (1 : Int) ≤ (c j₃).natAbs := by omega
      exact Int.mul_le_mul h1 h1 (by omega) (by omega)
    have hge3 := sumFinZ_ge_three_of_three_ge_one (fun j => c j * c j) hnonneg j₁ j₂ j₃ h₁₂ h₁₃ h₂₃ hsq1 hsq2 hsq3
    change normSqZ c = 2 at hD2
    change 3 ≤ normSqZ c at hge3
    omega
  · have ha1_ge2 : 2 ≤ (c j₁).natAbs := by omega
    have hsq1 : normSqZ c ≤ c j₁ * c j₁ := by
      rw [int_natAbs_sq, ← hc₁]
      exact int_two_le_sq_of_two_le ha1_ge2
    have hsq2 : 1 ≤ c j₂ * c j₂ := by
      rw [int_natAbs_sq]; have h1 : (1 : Int) ≤ (c j₂).natAbs := by omega
      exact Int.mul_le_mul h1 h1 (by omega) (by omega)
    have hge := sumFinZ_ge_two (fun j => c j * c j) hnonneg h₁₂
    change c j₁ * c j₁ + c j₂ * c j₂ ≤ normSqZ c at hge
    omega

theorem isCosetCandidateBool_iff {n m : Nat} (r w : Fin n → Int) :
    isCosetCandidateBool n m r w = true ↔
      FirstPos w ∧ 0 < normSqZ w ∧
      (normSqZ w ∣ sumFinZ n (fun j => w j * r j)) ∧
      (∀ j : Fin n, normSqZ w ∣ (m : Int) * w j) := by
  simp only [isCosetCandidateBool, Bool.and_eq_true, decide_eq_true_eq,
             firstPosBool_eq_true_iff, List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
  constructor
  · rintro ⟨⟨⟨hfp, hq⟩, hdot⟩, hdvd⟩
    refine ⟨hfp, hq, Int.dvd_of_emod_eq_zero hdot, fun j => ?_⟩
    have hj := hdvd j
    rw [mem_filterFin] at hj
    simp only [decide_eq_true_eq] at hj
    exact Int.dvd_of_emod_eq_zero (by by_cases h : (m : Int) * w j % normSqZ w = 0; exact h; exact absurd h hj)
  · rintro ⟨hfp, hq, hdot, hdvd⟩
    refine ⟨⟨⟨hfp, hq⟩, Int.emod_eq_zero_of_dvd hdot⟩, fun j => ?_⟩
    rw [mem_filterFin]
    simp only [decide_eq_true_eq]
    intro heq
    exact heq (Int.emod_eq_zero_of_dvd (hdvd j))

theorem candVecsForCoset_nodup {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int) (k : Nat) :
    (candVecsForCoset n m r k).Nodup := by
  let res : Fin n → Int := fun j => ((k : Int) * r j) % (m : Int)
  let w0 : Fin n → Int := fun j => baseCoord m (res j)
  let ties := filterFin (fun j => decide (2 * res j = (m : Int)))
  have hw0_tie : ∀ j, j ∈ ties → 1 ≤ w0 j := by
    intro j hj
    have heq : 2 * res j = (m : Int) := decide_eq_true_eq.mp ((mem_filterFin _ j).mp hj)
    have hle : 2 * res j ≤ (m : Int) := by omega
    simp only [w0, baseCoord, ite_eq_left_iff.mpr (fun a => absurd hle a)]
    omega
  have hnodup : ties.Nodup := filterFin_nodup _
  simp only [candVecsForCoset]
  change (match ties with
    | [] => [w0]
    | [j1] => [w0, flipAt j1 false w0]
    | [j1, j2] => [w0, flipAt j2 false w0, flipAt j1 false w0, flipAt j1 false (flipAt j2 false w0)]
    | _ => []).Nodup
  cases hts : ties with
  | nil => exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | cons j1 t1 =>
    cases t1 with
    | nil =>
      have hj1 : 1 ≤ w0 j1 := hw0_tie j1 (by rw [hts]; exact List.mem_cons_self)
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
      simp only [List.mem_singleton]
      intro heq
      have hval := congrFun heq j1
      simp only [flipAt, Bool.false_eq_true, ↓reduceIte] at hval
      omega
    | cons j2 t2 =>
      cases t2 with
      | nil =>
        have hj1 : 1 ≤ w0 j1 := hw0_tie j1 (by rw [hts]; exact List.mem_cons_self)
        have hj2 : 1 ≤ w0 j2 := hw0_tie j2 (by rw [hts]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        have hj12 : j1 ≠ j2 := by
          rw [hts] at hnodup
          have := (List.nodup_cons.mp hnodup).1
          intro heq; apply this; rw [heq]; exact List.mem_cons_self
        have hv12 : w0 ≠ flipAt j2 false w0 := by
          intro h; have := congrFun h j2
          simp only [flipAt, Bool.false_eq_true, ↓reduceIte] at this; omega
        have hv13 : w0 ≠ flipAt j1 false w0 := by
          intro h; have := congrFun h j1
          simp only [flipAt, Bool.false_eq_true, ↓reduceIte] at this; omega
        have hv14 : w0 ≠ flipAt j1 false (flipAt j2 false w0) := by
          intro h; have := congrFun h j1
          simp only [flipAt, ite_eq_right_iff.mpr (fun a => absurd a hj12), Bool.false_eq_true, ↓reduceIte] at this; omega
        have hv23 : flipAt j2 false w0 ≠ flipAt j1 false w0 := by
          intro h; have := congrFun h j2
          simp only [flipAt, ite_eq_right_iff.mpr (fun a => absurd a hj12.symm), Bool.false_eq_true, ↓reduceIte] at this; omega
        have hv24 : flipAt j2 false w0 ≠ flipAt j1 false (flipAt j2 false w0) := by
          intro h; have := congrFun h j1
          simp only [flipAt, ite_eq_right_iff.mpr (fun a => absurd a hj12), Bool.false_eq_true, ↓reduceIte] at this; omega
        have hv34 : flipAt j1 false w0 ≠ flipAt j1 false (flipAt j2 false w0) := by
          intro h; have := congrFun h j2
          simp only [flipAt, ite_eq_right_iff.mpr (fun a => absurd a hj12.symm), Bool.false_eq_true, ↓reduceIte] at this; omega
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩⟩⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h | h); exact hv12 h; exact hv13 h; exact hv14 h
        · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (h | h); exact hv23 h; exact hv24 h
        · simp only [List.mem_singleton]; exact hv34
      | cons j3 t3 => exact List.nodup_nil

theorem list_nodup_filter {α : Type} (p : α → Bool) : (l : List α) → l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    have ih := list_nodup_filter p xs hxs
    simp only [List.filter]
    cases hp : p x
    · exact ih
    · refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hmem
      exact hx (List.mem_filter.mp hmem).1

theorem cosetRangeAux_nodup {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int) (hgcd : gcdList m r = 1) :
    (fuel k0 : Nat) → 1 ≤ k0 → k0 + fuel ≤ m → (cosetRangeAux n m r k0 fuel).Nodup
  | 0, _, _, _ => List.nodup_nil
  | fuel' + 1, k0, hk0, hbound => by
    simp only [cosetRangeAux]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact list_nodup_filter _ _ (candVecsForCoset_nodup hm r k0)
    · exact cosetRangeAux_nodup hm r hgcd fuel' (k0 + 1) (by omega) (by omega)
    · intro w1 hw1 w2 hw2 heq
      subst heq
      rcases List.mem_filter.mp hw1 with ⟨hw1c, _⟩
      rcases (mem_cosetRangeAux r (k0 + 1) fuel' w1).mp hw2 with ⟨k1, hk1_lo, hk1_hi, hw1c', _⟩
      have hc0 := (candVecsForCoset_props hm r k0 w1 hw1c).1
      have hc1 := (candVecsForCoset_props hm r k1 w1 hw1c').1
      have hdvd : ∀ j : Fin n, (m : Int) ∣ ((k1 : Int) - (k0 : Int)) * r j := by
        intro j
        rcases hc0 j with ⟨t0, ht0⟩
        rcases hc1 j with ⟨t1, ht1⟩
        refine ⟨t0 - t1, ?_⟩
        rw [Int.sub_mul, Int.mul_sub]
        omega
      have hdvd_diff : (m : Int) ∣ (k1 : Int) - (k0 : Int) := gcdList_mul_cancel hgcd hdvd
      rcases hdvd_diff with ⟨t, ht⟩
      by_cases ht1 : 1 ≤ t
      · have hle : (m : Int) ≤ (m : Int) * t := by
          calc (m : Int) = (m : Int) * 1 := (Int.mul_one _).symm
            _ ≤ (m : Int) * t := Int.mul_le_mul_of_nonneg_left ht1 (by omega)
        omega
      · have ht0 : t ≤ 0 := by omega
        have hle : (m : Int) * t ≤ 0 := by
          have : 0 ≤ (m : Int) * (-t) := Int.mul_nonneg (by omega) (by omega)
          rw [Int.mul_neg] at this
          omega
        omega

theorem cosetSplittingList_nodup {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int) (hgcd : gcdList m r = 1) :
    (cosetSplittingList n m r).Nodup :=
  cosetRangeAux_nodup hm r hgcd (m - 1) 1 (Nat.le_refl 1) (by omega)

/-! ## 7. Soundness of Splitting Basis Candidates -/

def normVec {n : Nat} (m : Nat) (r : Fin n → Int) : Fin n → Rat :=
  fun j => (r j : Rat) / ((m : Int) : Rat)

theorem normSqQ_unitVecQ {n : Nat} (j : Fin n) : normSqQ (unitVecQ n j) = 1 := by
  simp only [normSqQ]
  rw [dotQ_unit_left, unitVecQ, ite_eq_left_iff.mpr (fun a => absurd rfl a)]

theorem normSqQ_neg {n : Nat} (x : Fin n → Rat) : normSqQ (fun j => -x j) = normSqQ x := by
  simp only [normSqQ, dotQ]
  congr 1; funext j
  rw [Rat.neg_mul, Rat.mul_neg, rat_neg_neg]

theorem normSqQ_div_int {n : Nat} (w : Fin n → Int) {d : Int} (hd : d ≠ 0) :
    normSqQ (fun j => (w j : Rat) / (d : Rat)) = (normSqZ w : Rat) / ((d * d : Int) : Rat) := by
  have hdRat : (d : Rat) ≠ 0 := rat_intCast_ne_zero hd
  have hd2Rat : ((d * d : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (Int.mul_ne_zero hd hd)
  apply Eq.symm
  refine (rat_div_eq_iff hd2Rat).mpr ?_
  apply Eq.symm
  simp only [normSqQ, dotQ]
  rw [← sumFinQ_mul_right, Rat.intCast_mul]
  have hterm : (fun j : Fin n => ((w j : Rat) / (d : Rat) * ((w j : Rat) / (d : Rat))) * ((d : Rat) * (d : Rat))) =
               (fun j : Fin n => ((w j * w j : Int) : Rat)) := by
    funext j
    rw [Rat.intCast_mul]
    calc ((w j : Rat) / (d : Rat) * ((w j : Rat) / (d : Rat))) * ((d : Rat) * (d : Rat))
        = ((w j : Rat) / (d : Rat)) * (((d : Rat) * (d : Rat)) * ((w j : Rat) / (d : Rat))) := by
            rw [Rat.mul_assoc ((w j : Rat) / (d : Rat)), Rat.mul_comm ((w j : Rat) / (d : Rat)) ((d : Rat) * (d : Rat))]
      _ = (((w j : Rat) / (d : Rat)) * (d : Rat)) * ((d : Rat) * ((w j : Rat) / (d : Rat))) := by
            rw [Rat.mul_assoc (d : Rat) (d : Rat) ((w j : Rat) / (d : Rat)), ← Rat.mul_assoc ((w j : Rat) / (d : Rat)) (d : Rat)]
      _ = (((w j : Rat) / (d : Rat)) * (d : Rat)) * (((w j : Rat) / (d : Rat)) * (d : Rat)) := by
            rw [Rat.mul_comm (d : Rat) ((w j : Rat) / (d : Rat))]
      _ = (w j : Rat) * (w j : Rat) := by rw [Rat.div_mul_cancel hdRat]
  rw [hterm, sumFinQ_intCast]
  rfl

theorem unitVecQ_isSplitting_iff {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int)
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j < (m : Int)) (j₀ : Fin n) :
    IsSplitting (normVec m r) (unitVecQ n j₀) ↔ r j₀ = 0 := by
  constructor
  · rintro ⟨_, _, hbD⟩
    have haIn : InLattice (normVec m r) (normVec m r) :=
      ⟨1, fun _ => 0, fun j => by simp only [Rat.intCast_one, Rat.one_mul, Rat.intCast_zero, Rat.add_zero]⟩
    rcases hbD (normVec m r) haIn with ⟨t, ht⟩
    rw [normSqQ_unitVecQ] at ht
    have hdiv1 : (fun j => unitVecQ n j₀ j / (1 : Rat)) = unitVecQ n j₀ := by
      funext j; exact (rat_div_eq_iff (by decide : (1 : Rat) ≠ 0)).mpr (Rat.mul_one _).symm
    rw [hdiv1, dotQ_unit_right] at ht
    change (r j₀ : Rat) / ((m : Int) : Rat) = (t : Rat) at ht
    have hmRat : ((m : Int) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hmul : (r j₀ : Rat) = (t : Rat) * ((m : Int) : Rat) := (rat_div_eq_iff hmRat).mp ht
    rw [← Rat.intCast_mul] at hmul
    have hint : r j₀ = t * (m : Int) := Rat.intCast_inj.mp hmul
    rcases hr j₀ with ⟨hge, hlt⟩
    by_cases ht1 : 1 ≤ t
    · have hle : (m : Int) ≤ t * (m : Int) := by
        calc (m : Int) = 1 * (m : Int) := (Int.one_mul _).symm
          _ ≤ t * (m : Int) := Int.mul_le_mul_of_nonneg_right ht1 (by omega)
      omega
    · by_cases ht2 : t ≤ -1
      · have hle : (m : Int) ≤ (-t) * (m : Int) := by
          have : (1 : Int) ≤ -t := by omega
          calc (m : Int) = 1 * (m : Int) := (Int.one_mul _).symm
            _ ≤ (-t) * (m : Int) := Int.mul_le_mul_of_nonneg_right this (by omega)
        rw [Int.neg_mul] at hle
        omega
      · have ht0 : t = 0 := by omega
        rw [ht0, Int.zero_mul] at hint
        exact hint
  · intro hj₀
    refine ⟨⟨0, unitVecZ n j₀, fun j => ?_⟩, ⟨j₀, by simp [unitVecQ]⟩, ?_⟩
    · simp only [Rat.intCast_zero, Rat.zero_mul, Rat.zero_add, unitVecQ, unitVecZ]
      split <;> rfl
    · rintro x ⟨k, y, hxy⟩
      refine ⟨y j₀, ?_⟩
      rw [normSqQ_unitVecQ]
      have hdiv1 : (fun j => unitVecQ n j₀ j / (1 : Rat)) = unitVecQ n j₀ := by
        funext j; exact (rat_div_eq_iff (by decide : (1 : Rat) ≠ 0)).mpr (Rat.mul_one _).symm
      rw [hdiv1, dotQ_unit_right, hxy j₀]
      simp only [normVec, hj₀]
      have h0 : ((0 : Int) : Rat) / ((m : Int) : Rat) = 0 := by
        have hmRat : ((m : Int) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
        exact (rat_div_eq_iff hmRat).mpr (by rw [Rat.zero_mul]; rfl)
      rw [h0, Rat.mul_zero, Rat.zero_add]

theorem coset_vec_isSplitting {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int) {w : Fin n → Int}
    (hw : w ∈ cosetSplittingList n m r) :
    IsSplitting (normVec m r) (fun j => (w j : Rat) / ((m : Int) : Rat)) ∧
      normSqQ (fun j => (w j : Rat) / ((m : Int) : Rat)) < 1 := by
  rcases (mem_cosetSplittingList hm r w).mp hw with ⟨k, hk1, hkm, hcand, hbool⟩
  have hprops := candVecsForCoset_props hm r k w hcand
  rcases (isCosetCandidateBool_iff r w).mp hbool with ⟨hfp, hQpos, hQdot, hQmw⟩
  let b : Fin n → Rat := fun j => (w j : Rat) / ((m : Int) : Rat)
  let Q := normSqZ w
  have hm_ne : (m : Int) ≠ 0 := by omega
  have hmRat : ((m : Int) : Rat) ≠ 0 := rat_intCast_ne_zero hm_ne
  have hQ_ne : Q ≠ 0 := by change normSqZ w ≠ 0; omega
  have hQRat : (Q : Rat) ≠ 0 := rat_intCast_ne_zero hQ_ne
  have hm2Rat : (((m : Int) * (m : Int) : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (Int.mul_ne_zero hm_ne hm_ne)
  have hnorm_b : normSqQ b = (Q : Rat) / (((m : Int) * (m : Int) : Int) : Rat) :=
    normSqQ_div_int w hm_ne
  rcases hfp with ⟨j₀, hj₀pos, _⟩
  have hb_nz : ∃ j, b j ≠ 0 := by
    refine ⟨j₀, ?_⟩
    intro heq
    have hmul : (w j₀ : Rat) = 0 * ((m : Int) : Rat) := (rat_div_eq_iff hmRat).mp heq
    rw [Rat.zero_mul] at hmul
    have hint : w j₀ = 0 := Rat.intCast_inj.mp hmul
    omega
  have hb_in : InLattice (normVec m r) b := by
    refine ⟨(k : Int), fun j => Classical.choose (hprops.1 j), fun j => ?_⟩
    have ht : w j = (k : Int) * r j + (m : Int) * Classical.choose (hprops.1 j) :=
      Classical.choose_spec (hprops.1 j)
    simp only [b, normVec]
    refine (rat_div_eq_iff hmRat).mpr ?_
    rw [Rat.add_mul, Rat.mul_assoc (((k : Nat) : Int) : Rat), Rat.div_mul_cancel hmRat]
    rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_add]
    congr 1
    rw [Int.mul_comm (Classical.choose (hprops.1 j)) (m : Int)]
    exact ht
  let c : Fin n → Int := fun j => ((m : Int) * w j) / Q
  have hc_mul : ∀ j, Q * c j = (m : Int) * w j := by
    intro j
    rcases hQmw j with ⟨u, hu⟩
    simp only [c]
    change Q * (((m : Int) * w j) / normSqZ w) = (m : Int) * w j
    rw [hu, Int.mul_ediv_cancel_left u hQ_ne]
  have hc_div : ∀ j, b j / normSqQ b = (c j : Rat) := by
    intro j
    have hnb_pos := normSqQ_pos_of_nonzero hb_nz
    have hnb_ne : normSqQ b ≠ 0 := fun h => by rw [h] at hnb_pos; exact (by decide : ¬ (0 : Rat) < 0) hnb_pos
    refine (rat_div_eq_iff hnb_ne).mpr ?_
    rw [hnorm_b]
    apply rat_mul_right_cancel hm2Rat
    have hm2_eq : (((m : Int) * (m : Int) : Int) : Rat) = ((m : Int) : Rat) * ((m : Int) : Rat) :=
      Rat.intCast_mul _ _
    have hL : b j * (((m : Int) * (m : Int) : Int) : Rat) = (((m : Int) * w j : Int) : Rat) := by
      simp only [b]
      rw [hm2_eq, ← Rat.mul_assoc, Rat.div_mul_cancel hmRat, Rat.intCast_mul, Rat.mul_comm]
    have hR : ((c j : Rat) * ((Q : Rat) / (((m : Int) * (m : Int) : Int) : Rat))) * (((m : Int) * (m : Int) : Int) : Rat) =
        ((Q * c j : Int) : Rat) := by
      rw [Rat.mul_assoc, Rat.div_mul_cancel hm2Rat, Rat.intCast_mul, Rat.mul_comm]
    rw [hL, hR, hc_mul j]
  have hQdot_sum : ∃ s : Int, sumFinZ n (fun j => c j * r j) = (m : Int) * s := by
    rcases hQdot with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    apply Int.eq_of_mul_eq_mul_left hQ_ne
    have hL : Q * sumFinZ n (fun j => c j * r j) = (m : Int) * sumFinZ n (fun j => w j * r j) := by
      rw [← sumFinZ_mul_left, ← sumFinZ_mul_left]
      congr 1
      funext j
      rw [← Int.mul_assoc, hc_mul j, Int.mul_assoc]
    rw [hL, hs]
    rw [← Int.mul_assoc, Int.mul_comm (m : Int) Q, Int.mul_assoc]
  have hb_dual : InDual (normVec m r) (fun j => b j / normSqQ b) := by
    have hcf : (fun j => b j / normSqQ b) = (fun j => (c j : Rat)) := funext hc_div
    rw [hcf]
    rintro x ⟨t, y, hxy⟩
    rcases hQdot_sum with ⟨s, hs⟩
    refine ⟨t * s + sumFinZ n (fun j => y j * c j), ?_⟩
    have hxvec : (fun j => x j * (c j : Rat)) =
        (fun j => (t : Rat) * (((r j * c j : Int) : Rat) / ((m : Int) : Rat)) + ((y j * c j : Int) : Rat)) := by
      funext j
      rw [hxy j, Rat.add_mul, Rat.intCast_mul, Rat.intCast_mul]
      congr 1
      simp only [normVec]
      rw [Rat.div_def, Rat.div_def, Rat.mul_assoc (t : Rat) ((r j : Rat) * ((m : Int) : Rat)⁻¹) (c j : Rat)]
      rw [Rat.mul_assoc (r j : Rat) ((m : Int) : Rat)⁻¹ (c j : Rat)]
      rw [Rat.mul_comm ((m : Int) : Rat)⁻¹ (c j : Rat), ← Rat.mul_assoc (r j : Rat)]
    simp only [dotQ]
    rw [hxvec, sumFinQ_add, sumFinQ_mul_left, sumFinQ_intCast]
    have hfrac : sumFinQ n (fun j => ((r j * c j : Int) : Rat) / ((m : Int) : Rat)) = (s : Rat) := by
      have hterm : (fun j : Fin n => ((r j * c j : Int) : Rat) / ((m : Int) : Rat)) =
                   (fun j : Fin n => ((r j * c j : Int) : Rat) * ((m : Int) : Rat)⁻¹) := by
        funext j; rw [Rat.div_def]
      rw [hterm, sumFinQ_mul_right, sumFinQ_intCast, ← Rat.div_def]
      refine (rat_div_eq_iff hmRat).mpr ?_
      rw [← Rat.intCast_mul]
      congr 1
      have hcomm : sumFinZ n (fun j => r j * c j) = sumFinZ n (fun j => c j * r j) := by
        congr 1; funext j; exact Int.mul_comm _ _
      rw [hcomm, hs, Int.mul_comm]
    rw [hfrac, ← Rat.intCast_mul, ← Rat.intCast_add]
  have hnorm_lt : normSqQ b < 1 := by
    have hmul_pos : 0 < Q * c j₀ := by
      rw [hc_mul j₀]
      exact Int.mul_pos (by omega) hj₀pos
    have hc_pos : 1 ≤ c j₀ := by
      by_cases hle0 : c j₀ ≤ 0
      · have hle : Q * (-c j₀) ≥ 0 := Int.mul_nonneg (by omega) (by omega)
        rw [Int.mul_neg] at hle
        omega
      · omega
    have hQ_le_mw : Q ≤ (m : Int) * w j₀ := by
      calc Q = Q * 1 := (Int.mul_one Q).symm
        _ ≤ Q * c j₀ := Int.mul_le_mul_of_nonneg_left hc_pos (by omega)
        _ = (m : Int) * w j₀ := hc_mul j₀
    have hw_bd : 2 * w j₀ ≤ (m : Int) := (hprops.2 j₀).2
    have h2Q_le_m2 : 2 * Q ≤ (m : Int) * (m : Int) := by
      have h1 : 2 * ((m : Int) * w j₀) = (m : Int) * (2 * w j₀) := by
        rw [← Int.mul_assoc, Int.mul_comm 2 (m : Int), Int.mul_assoc]
      have h2 : (m : Int) * (2 * w j₀) ≤ (m : Int) * (m : Int) :=
        Int.mul_le_mul_of_nonneg_left hw_bd (by omega)
      omega
    have hQ_lt_m2 : Q < (m : Int) * (m : Int) := by omega
    have hQ_lt_m2R : (Q : Rat) < (((m : Int) * (m : Int) : Int) : Rat) :=
      (rat_intCast_lt_iff Q ((m : Int) * (m : Int))).mpr hQ_lt_m2
    have hm2_nonneg : (0 : Rat) ≤ (((m : Int) * (m : Int) : Int) : Rat) :=
      (rat_intCast_le_iff 0 ((m : Int) * (m : Int))).mpr (Int.mul_nonneg (by omega) (by omega))
    rw [hnorm_b, ← Rat.not_le]
    intro hge1
    have h1 : (((m : Int) * (m : Int) : Int) : Rat) ≤ (Q : Rat) := by
      have := Rat.mul_le_mul_of_nonneg_right hge1 hm2_nonneg
      rw [Rat.one_mul, Rat.div_mul_cancel hm2Rat] at this
      exact this
    exact (Rat.not_le.mpr hQ_lt_m2R) h1
  exact ⟨⟨hb_in, hb_nz, hb_dual⟩, hnorm_lt⟩

def basisCandidateList {n : Nat} (m : Nat) (r : Fin n → Int) : List (Fin n → Rat) :=
  (zeroIndices r).map (unitVecQ n) ++
    (cosetSplittingList n m r).map (fun w j => (w j : Rat) / ((m : Int) : Rat))

theorem basisCandidateList_length {n : Nat} (m : Nat) (r : Fin n → Int) :
    (basisCandidateList m r).length = zeroCount r + (cosetSplittingList n m r).length := by
  simp only [basisCandidateList, List.length_append, List.length_map, zeroCount]

theorem unitVecQ_inj {n : Nat} {j₁ j₂ : Fin n} (h : unitVecQ n j₁ = unitVecQ n j₂) : j₁ = j₂ := by
  have h1 := congrFun h j₁
  simp only [unitVecQ] at h1
  by_cases heq : j₁ = j₂
  · exact heq
  · exfalso
    rw [ite_eq_right_iff.mpr (fun a => absurd a heq)] at h1
    exact (by decide : (1 : Rat) ≠ 0) h1

theorem div_m_inj {n m : Nat} (hm : 1 ≤ m) {w₁ w₂ : Fin n → Int}
    (h : (fun j => (w₁ j : Rat) / ((m : Int) : Rat)) = (fun j => (w₂ j : Rat) / ((m : Int) : Rat))) :
    w₁ = w₂ := by
  funext j
  have hmRat : ((m : Int) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
  have hj := congrFun h j
  have hmul : (w₁ j : Rat) = (w₂ j : Rat) := by
    calc (w₁ j : Rat) = ((w₁ j : Rat) / ((m : Int) : Rat)) * ((m : Int) : Rat) := (Rat.div_mul_cancel hmRat).symm
      _ = ((w₂ j : Rat) / ((m : Int) : Rat)) * ((m : Int) : Rat) := by rw [hj]
      _ = (w₂ j : Rat) := Rat.div_mul_cancel hmRat
  exact Rat.intCast_inj.mp hmul

theorem basisCandidateList_nodup {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int) (hgcd : gcdList m r = 1) :
    (basisCandidateList m r).Nodup := by
  simp only [basisCandidateList]
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · exact list_nodup_map (unitVecQ n) (fun _ _ h => unitVecQ_inj h) (zeroIndices r) (zeroIndices_nodup r)
  · exact list_nodup_map (fun w j => (w j : Rat) / ((m : Int) : Rat)) (fun _ _ h => div_m_inj hm h)
      (cosetSplittingList n m r) (cosetSplittingList_nodup hm r hgcd)
  · intro v₁ hv₁ v₂ hv₂ heq
    subst heq
    rcases List.mem_map.mp hv₁ with ⟨j, _, hju⟩
    rcases List.mem_map.mp hv₂ with ⟨w, hw, hwu⟩
    have hnorm1 : normSqQ v₁ = 1 := by rw [← hju]; exact normSqQ_unitVecQ j
    have hnorm2 : normSqQ v₁ < 1 := by rw [← hwu]; exact (coset_vec_isSplitting hm r hw).2
    rw [hnorm1] at hnorm2
    exact (by decide : ¬ (1 : Rat) < 1) hnorm2

theorem basisCandidateList_isSplitting {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int)
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j < (m : Int)) :
    ∀ v ∈ basisCandidateList m r, IsSplitting (normVec m r) v := by
  intro v hv
  simp only [basisCandidateList, List.mem_append, List.mem_map] at hv
  rcases hv with ⟨j, hj, rfl⟩ | ⟨w, hw, rfl⟩
  · exact (unitVecQ_isSplitting_iff hm r hr j).mpr ((mem_zeroIndices r j).mp hj)
  · exact (coset_vec_isSplitting hm r hw).1

theorem basisCandidateList_no_neg_pair {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int) :
    ∀ v₁ ∈ basisCandidateList m r, ∀ v₂ ∈ basisCandidateList m r, (∀ t, v₁ t = -v₂ t) → False := by
  intro v₁ hv₁ v₂ hv₂ hneg
  simp only [basisCandidateList, List.mem_append, List.mem_map] at hv₁ hv₂
  rcases hv₁ with ⟨j₁, _, rfl⟩ | ⟨w₁, hw₁, rfl⟩ <;> rcases hv₂ with ⟨j₂, _, rfl⟩ | ⟨w₂, hw₂, rfl⟩
  · have h1 := hneg j₁
    simp only [unitVecQ] at h1
    by_cases heq : j₁ = j₂
    · subst heq; rw [ite_eq_left_iff.mpr (fun a => absurd rfl a)] at h1
      exact (by decide : (1 : Rat) ≠ -1) h1
    · rw [ite_eq_right_iff.mpr (fun a => absurd a heq)] at h1
      exact (by decide : (1 : Rat) ≠ -0) h1
  · have hnorm1 : normSqQ (unitVecQ n j₁) = 1 := normSqQ_unitVecQ j₁
    have hfun : unitVecQ n j₁ = (fun t => -((w₂ t : Rat) / ((m : Int) : Rat))) := funext hneg
    have hnorm2 : normSqQ (unitVecQ n j₁) < 1 := by
      rw [hfun, normSqQ_neg]; exact (coset_vec_isSplitting hm r hw₂).2
    rw [hnorm1] at hnorm2
    exact (by decide : ¬ (1 : Rat) < 1) hnorm2
  · have hnorm2 : normSqQ (unitVecQ n j₂) = 1 := normSqQ_unitVecQ j₂
    have hfun : (fun t => (w₁ t : Rat) / ((m : Int) : Rat)) = (fun t => -unitVecQ n j₂ t) := funext hneg
    have hnorm1 : normSqQ (unitVecQ n j₂) < 1 := by
      rw [← normSqQ_neg (unitVecQ n j₂), ← hfun]; exact (coset_vec_isSplitting hm r hw₁).2
    rw [hnorm2] at hnorm1
    exact (by decide : ¬ (1 : Rat) < 1) hnorm1
  · rcases (mem_cosetSplittingList hm r w₁).mp hw₁ with ⟨_, _, _, _, hb1⟩
    rcases (mem_cosetSplittingList hm r w₂).mp hw₂ with ⟨_, _, _, _, hb2⟩
    have hfp1 : FirstPos w₁ := ((isCosetCandidateBool_iff r w₁).mp hb1).1
    have hfp2 : FirstPos w₂ := ((isCosetCandidateBool_iff r w₂).mp hb2).1
    have hmRat : ((m : Int) : Rat) ≠ 0 := rat_natCast_ne_zero (by omega)
    have hw_neg : w₁ = (fun t => -w₂ t) := by
      funext t
      have ht : (w₁ t : Rat) / ((m : Int) : Rat) = -((w₂ t : Rat) / ((m : Int) : Rat)) := hneg t
      have hmul : (w₁ t : Rat) = (-w₂ t : Int) := by
        calc (w₁ t : Rat) = ((w₁ t : Rat) / ((m : Int) : Rat)) * ((m : Int) : Rat) := (Rat.div_mul_cancel hmRat).symm
          _ = (-((w₂ t : Rat) / ((m : Int) : Rat))) * ((m : Int) : Rat) := by rw [ht]
          _ = -(((w₂ t : Rat) / ((m : Int) : Rat)) * ((m : Int) : Rat)) := Rat.neg_mul _ _
          _ = -(w₂ t : Rat) := by rw [Rat.div_mul_cancel hmRat]
          _ = ((-w₂ t : Int) : Rat) := (Rat.intCast_neg _).symm
      exact Rat.intCast_inj.mp hmul
    rw [hw_neg] at hfp1
    exact not_firstPos_and_neg hfp2 hfp1

theorem basisCandidateList_le_dim {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int)
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j < (m : Int)) (hgcd : gcdList m r = 1) :
    zeroCount r + (cosetSplittingList n m r).length ≤ n := by
  let L := basisCandidateList m r
  let B : Fin L.length → Fin n → Rat := fun i => L[i.val]'i.isLt
  have hSplit : ∀ i, IsSplitting (normVec m r) (B i) := fun i =>
    basisCandidateList_isSplitting hm r hr (B i) (List.getElem_mem i.isLt)
  have hNz : ∀ i, ∃ j, B i j ≠ 0 := fun i => (hSplit i).2.1
  have hOrth : ∀ i₁ i₂, i₁ ≠ i₂ → dotQ (B i₁) (B i₂) = 0 := by
    intro i₁ i₂ hne
    rcases splitting_orth_or_eq_neg (hSplit i₁) (hSplit i₂) with horth | heq | hneg
    · exact horth
    · exfalso
      have hfun : B i₁ = B i₂ := funext (fun t => (heq t).symm)
      have hidx : i₁.val = i₂.val :=
        list_nodup_getElem_inj L (basisCandidateList_nodup hm r hgcd) i₁.val i₂.val i₁.isLt i₂.isLt hfun
      exact hne (Fin.ext hidx)
    · exfalso
      exact basisCandidateList_no_neg_pair hm r (B i₁) (List.getElem_mem i₁.isLt)
        (B i₂) (List.getElem_mem i₂.isLt) (fun t => by
          have := hneg t
          have h1 : B i₁ t = -(-B i₁ t) := (rat_neg_neg _).symm
          rw [h1, ← this])
  have hle := orth_count_le_dim B hNz hOrth
  simpa [L, basisCandidateList_length] using hle

/-! ## 8. Completeness of Candidates and Full Characterization Theorem -/

theorem isSplitting_neg {n : Nat} {a b : Fin n → Rat} (hb : IsSplitting a b) :
    IsSplitting a (fun j => -b j) := by
  rcases hb with ⟨⟨k, y, hxy⟩, ⟨j₀, hj₀⟩, hbD⟩
  refine ⟨⟨-k, fun j => -y j, fun j => ?_⟩, ⟨j₀, fun h => hj₀ (by
      have h0 : -b j₀ = 0 := h
      rw [← rat_neg_neg (b j₀), h0, Rat.neg_zero])⟩, ?_⟩
  · change -b j = ((-k : Int) : Rat) * a j + ((-y j : Int) : Rat)
    rw [hxy j, Rat.intCast_neg, Rat.intCast_neg, Rat.neg_mul, rat_neg_add]
  · intro x hx
    rcases hbD x hx with ⟨t, ht⟩
    refine ⟨-t, ?_⟩
    rw [normSqQ_neg]
    have hfun : (fun j => (-b j) / normSqQ b) = (fun j => -(b j / normSqQ b)) := by
      funext j; rw [Rat.div_def, Rat.div_def, Rat.neg_mul]
    rw [hfun, dotQ_neg_right, ht, Rat.intCast_neg]

theorem two_abs_le_normSqZ {n : Nat} (c : Fin n → Int) (hD : 2 ≤ normSqZ c) (j : Fin n) :
    -(normSqZ c) ≤ 2 * c j ∧ 2 * c j ≤ normSqZ c := by
  have ha : (c j).natAbs = 0 ∨ (c j).natAbs = 1 ∨ 2 ≤ (c j).natAbs := by omega
  rcases ha with ha0 | ha1 | ha2
  · have hcj : c j = 0 := by omega
    rw [hcj]; omega
  · have hcj : c j = 1 ∨ c j = -1 := by omega
    rcases hcj with h | h <;> rw [h] <;> omega
  · have hnonneg : ∀ t : Fin n, 0 ≤ c t * c t := fun t => by
      rw [int_natAbs_sq]; exact Int.mul_nonneg (by omega) (by omega)
    have hle_sum : c j * c j ≤ normSqZ c := sumFinZ_ge_one (fun t => c t * c t) hnonneg j
    have h2le : 2 * ((c j).natAbs : Int) ≤ c j * c j := by
      rw [int_natAbs_sq]; exact int_two_le_sq_of_two_le ha2
    have hbd : 2 * ((c j).natAbs : Int) ≤ normSqZ c := by omega
    rcases Int.natAbs_eq (c j) with heq | heq <;> rw [heq] <;> omega

theorem ties_neg_coset {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int) (k : Nat) (hk : 1 ≤ k ∧ k < m) :
    filterFin (fun j => decide (2 * (((m - k : Nat) : Int) * r j % (m : Int)) = (m : Int))) =
      filterFin (fun j => decide (2 * (((k : Int) * r j) % (m : Int)) = (m : Int))) := by
  congr 1
  funext j
  have hm_pos : (0 : Int) < (m : Int) := by omega
  have hm_ne : (m : Int) ≠ 0 := by omega
  let a1 := ((k : Int) * r j) % (m : Int)
  let a2 := (((m - k : Nat) : Int) * r j) % (m : Int)
  have ha1_0 : 0 ≤ a1 := Int.emod_nonneg _ hm_ne
  have ha1_lt : a1 < (m : Int) := Int.emod_lt_of_pos _ hm_pos
  have ha2_0 : 0 ≤ a2 := Int.emod_nonneg _ hm_ne
  have ha2_lt : a2 < (m : Int) := Int.emod_lt_of_pos _ hm_pos
  have h1 : (m : Int) * (((k : Int) * r j) / (m : Int)) + a1 = (k : Int) * r j :=
    Int.mul_ediv_add_emod _ _
  have h2 : (m : Int) * ((((m - k : Nat) : Int) * r j) / (m : Int)) + a2 = ((m - k : Nat) : Int) * r j :=
    Int.mul_ediv_add_emod _ _
  have hmk : ((m - k : Nat) : Int) = (m : Int) - (k : Int) := by omega
  have h2' : (m : Int) * ((((m - k : Nat) : Int) * r j) / (m : Int)) + a2 = (m : Int) * r j - (k : Int) * r j := by
    calc (m : Int) * ((((m - k : Nat) : Int) * r j) / (m : Int)) + a2
        = ((m - k : Nat) : Int) * r j := h2
      _ = ((m : Int) - (k : Int)) * r j := by rw [hmk]
      _ = (m : Int) * r j - (k : Int) * r j := Int.sub_mul _ _ _
  have hsum : a1 + a2 = (m : Int) * (r j - (((k : Int) * r j) / (m : Int)) - ((((m - k : Nat) : Int) * r j) / (m : Int))) := by
    rw [Int.mul_sub, Int.mul_sub]
    omega
  let t := r j - (((k : Int) * r j) / (m : Int)) - ((((m - k : Nat) : Int) * r j) / (m : Int))
  change decide (2 * a2 = (m : Int)) = decide (2 * a1 = (m : Int))
  have ht_cases : t = 0 ∨ t = 1 := by
    by_cases ht_neg : t ≤ -1
    · have hle : (m : Int) * (-t) ≥ (m : Int) := by
        calc (m : Int) = (m : Int) * 1 := (Int.mul_one _).symm
          _ ≤ (m : Int) * (-t) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [Int.mul_neg] at hle
      change a1 + a2 = (m : Int) * t at hsum
      omega
    · by_cases ht2 : 2 ≤ t
      · have hle : 2 * (m : Int) ≤ (m : Int) * t := by
          calc 2 * (m : Int) = (m : Int) * 2 := Int.mul_comm _ _
            _ ≤ (m : Int) * t := Int.mul_le_mul_of_nonneg_left ht2 (by omega)
        change a1 + a2 = (m : Int) * t at hsum
        omega
      · omega
  rcases ht_cases with ht0 | ht1
  · have hsum0 : a1 + a2 = 0 := by rw [hsum]; change (m : Int) * t = 0; rw [ht0, Int.mul_zero]
    have ha1z : a1 = 0 := by omega
    have ha2z : a2 = 0 := by omega
    rw [ha1z, ha2z]
  · have hsum1 : a1 + a2 = (m : Int) := by rw [hsum]; change (m : Int) * t = (m : Int); rw [ht1, Int.mul_one]
    by_cases heq : 2 * a1 = (m : Int)
    · have heq2 : 2 * a2 = (m : Int) := by omega
      simp only [heq, heq2]
    · have hne2 : 2 * a2 ≠ (m : Int) := by omega
      simp only [decide_eq_false heq, decide_eq_false hne2]

theorem normSqZ_neg {n : Nat} (w : Fin n → Int) : normSqZ (fun j => -w j) = normSqZ w := by
  simp only [normSqZ, dotZ]
  congr 1; funext j
  rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]

theorem splitting_hits_candidate {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int)
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j < (m : Int)) (_hgcd : gcdList m r = 1)
    (b : Fin n → Rat) (hb : IsSplitting (normVec m r) b) :
    ∃ v ∈ basisCandidateList m r, (∀ j : Fin n, b j = v j) ∨ (∀ j : Fin n, b j = -v j) := by
  rcases hb with ⟨hbL, hbnz, hbD⟩
  have hnb_pos : 0 < normSqQ b := normSqQ_pos_of_nonzero hbnz
  have hnb_ne : normSqQ b ≠ 0 := fun h => by rw [h] at hnb_pos; exact (by decide : ¬ (0 : Rat) < 0) hnb_pos
  have hc_ex : ∀ j : Fin n, ∃ cj : Int, b j / normSqQ b = (cj : Rat) := by
    intro j
    have huIn : InLattice (normVec m r) (unitVecQ n j) :=
      ⟨0, unitVecZ n j, fun t => by
        simp only [Rat.intCast_zero, Rat.zero_mul, Rat.zero_add, unitVecQ, unitVecZ]
        split <;> rfl⟩
    rcases hbD (unitVecQ n j) huIn with ⟨cj, hcj⟩
    rw [dotQ_unit_left] at hcj
    exact ⟨cj, hcj⟩
  let c : Fin n → Int := fun j => Classical.choose (hc_ex j)
  have hc_spec : ∀ j : Fin n, b j / normSqQ b = (c j : Rat) :=
    fun j => Classical.choose_spec (hc_ex j)
  have hb_mul_c : ∀ j : Fin n, b j = (c j : Rat) * normSqQ b :=
    fun j => (rat_div_eq_iff hnb_ne).mp (hc_spec j)
  let D : Int := normSqZ c
  have hD_prod : 1 = (D : Rat) * normSqQ b := by
    have hnb_eq : normSqQ b = (D : Rat) * (normSqQ b * normSqQ b) := by
      have hf : (fun j : Fin n => b j * b j) =
                (fun j : Fin n => ((c j * c j : Int) : Rat) * (normSqQ b * normSqQ b)) := by
        funext j
        rw [hb_mul_c j, Rat.intCast_mul]
        calc ((c j : Rat) * normSqQ b) * ((c j : Rat) * normSqQ b)
            = (c j : Rat) * (normSqQ b * ((c j : Rat) * normSqQ b)) := Rat.mul_assoc _ _ _
          _ = (c j : Rat) * ((c j : Rat) * (normSqQ b * normSqQ b)) := by
                rw [Rat.mul_comm (normSqQ b) ((c j : Rat) * normSqQ b), Rat.mul_assoc]
          _ = ((c j : Rat) * (c j : Rat)) * (normSqQ b * normSqQ b) := (Rat.mul_assoc _ _ _).symm
      calc normSqQ b = sumFinQ n (fun j => b j * b j) := rfl
        _ = sumFinQ n (fun j => ((c j * c j : Int) : Rat) * (normSqQ b * normSqQ b)) := by
              congr 1
        _ = (sumFinQ n fun j => ((c j * c j : Int) : Rat)) * (normSqQ b * normSqQ b) := by
              rw [sumFinQ_mul_right]
        _ = (D : Rat) * (normSqQ b * normSqQ b) := by
              rw [sumFinQ_intCast]; rfl
    apply rat_mul_right_cancel hnb_ne
    calc 1 * normSqQ b = normSqQ b := Rat.one_mul _
      _ = (D : Rat) * (normSqQ b * normSqQ b) := hnb_eq
      _ = ((D : Rat) * normSqQ b) * normSqQ b := (Rat.mul_assoc _ _ _).symm
  have hD_nonneg : 0 ≤ D := sumFinZ_nonneg n (fun j => c j * c j) (fun j => by
    rw [int_natAbs_sq]; exact Int.mul_nonneg (by omega) (by omega))
  have hD_pos : 1 ≤ D := by
    by_cases hD0 : D = 0
    · rw [hD0] at hD_prod
      change (1 : Rat) = (0 : Rat) * normSqQ b at hD_prod
      rw [Rat.zero_mul] at hD_prod
      exact absurd hD_prod (by decide)
    · omega
  have hD_ne : D ≠ 0 := by omega
  have hDRat : (D : Rat) ≠ 0 := rat_intCast_ne_zero hD_ne
  have hb_div_D : ∀ j : Fin n, b j = (c j : Rat) / (D : Rat) := by
    intro j
    refine ((rat_div_eq_iff hDRat).mpr ?_).symm
    rw [hb_mul_c j, Rat.mul_assoc, Rat.mul_comm (normSqQ b) (D : Rat), ← hD_prod, Rat.mul_one]
  by_cases hD1 : D = 1
  · have hc_ex_nz : ∃ j₀ : Fin n, c j₀ ≠ 0 := by
      by_cases hex : ∃ j₀ : Fin n, c j₀ ≠ 0
      · exact hex
      · exfalso
        have hz : ∀ j : Fin n, c j * c j = 0 := fun j => by
          have : c j = 0 := by by_cases h : c j = 0; exact h; exact absurd ⟨j, h⟩ hex
          rw [this, Int.mul_zero]
        have hsum0 : D = 0 := by
          change normSqZ c = 0
          simp only [normSqZ, dotZ]
          rw [show (fun j => c j * c j) = fun _ => 0 from funext hz, sumFinZ_zero]
        omega
    rcases hc_ex_nz with ⟨j₀, hj₀⟩
    have hnonneg : ∀ j : Fin n, 0 ≤ c j * c j := fun j => by
      rw [int_natAbs_sq]; exact Int.mul_nonneg (by omega) (by omega)
    have hj₀_ge1 : 1 ≤ c j₀ * c j₀ := by
      rw [int_natAbs_sq]; have h1 : (1 : Int) ≤ (c j₀).natAbs := by omega
      exact Int.mul_le_mul h1 h1 (by omega) (by omega)
    have hc_other0 : ∀ j : Fin n, j ≠ j₀ → c j = 0 := by
      intro j hjne
      by_cases hcz : c j = 0
      · exact hcz
      · exfalso
        have hj_ge1 : 1 ≤ c j * c j := by
          rw [int_natAbs_sq]; have h1 : (1 : Int) ≤ (c j).natAbs := by omega
          exact Int.mul_le_mul h1 h1 (by omega) (by omega)
        have hge2 := sumFinZ_ge_two (fun t => c t * c t) hnonneg hjne
        change c j * c j + c j₀ * c j₀ ≤ D at hge2
        omega
    have hj₀_le1 : c j₀ * c j₀ ≤ 1 := by
      have := sumFinZ_ge_one (fun t => c t * c t) hnonneg j₀
      change c j₀ * c j₀ ≤ D at this
      omega
    have hj₀_sq1 : c j₀ * c j₀ = 1 := by omega
    rcases int_mul_eq_one hj₀_sq1 with ⟨hj₀1, _⟩ | ⟨hj₀m1, _⟩
    · have hbu : b = unitVecQ n j₀ := by
        funext j
        rw [hb_div_D j, hD1]
        change (c j : Rat) / (1 : Rat) = unitVecQ n j₀ j
        rw [(rat_div_eq_iff (by decide : (1 : Rat) ≠ 0)).mpr (Rat.mul_one _).symm]
        simp only [unitVecQ]
        by_cases hj : j = j₀
        · subst hj; rw [hj₀1, ite_eq_left_iff.mpr (fun a => absurd rfl a)]; rfl
        · rw [hc_other0 j hj, ite_eq_right_iff.mpr (fun a => absurd a hj)]; rfl
      have hsplit_u : IsSplitting (normVec m r) (unitVecQ n j₀) := hbu ▸ ⟨hbL, hbnz, hbD⟩
      have hr0 : r j₀ = 0 := (unitVecQ_isSplitting_iff hm r hr j₀).mp hsplit_u
      have hmem_z : j₀ ∈ zeroIndices r := (mem_zeroIndices r j₀).mpr hr0
      refine ⟨unitVecQ n j₀, ?_, Or.inl (fun j => congrFun hbu j)⟩
      simp only [basisCandidateList, List.mem_append, List.mem_map]
      left; exact ⟨j₀, hmem_z, rfl⟩
    · have hbu : (fun j => -b j) = unitVecQ n j₀ := by
        funext j
        rw [hb_div_D j, hD1]
        change -((c j : Rat) / (1 : Rat)) = unitVecQ n j₀ j
        rw [(rat_div_eq_iff (by decide : (1 : Rat) ≠ 0)).mpr (Rat.mul_one _).symm]
        simp only [unitVecQ]
        by_cases hj : j = j₀
        · subst hj; rw [hj₀m1, ite_eq_left_iff.mpr (fun a => absurd rfl a)]; rfl
        · rw [hc_other0 j hj, ite_eq_right_iff.mpr (fun a => absurd a hj)]; rfl
      have hsplit_u : IsSplitting (normVec m r) (unitVecQ n j₀) :=
        hbu ▸ isSplitting_neg ⟨hbL, hbnz, hbD⟩
      have hr0 : r j₀ = 0 := (unitVecQ_isSplitting_iff hm r hr j₀).mp hsplit_u
      have hmem_z : j₀ ∈ zeroIndices r := (mem_zeroIndices r j₀).mpr hr0
      refine ⟨unitVecQ n j₀, ?_, Or.inr (fun j => ?_)⟩
      · simp only [basisCandidateList, List.mem_append, List.mem_map]
        left; exact ⟨j₀, hmem_z, rfl⟩
      · have := congrFun hbu j
        calc b j = -(-b j) := (rat_neg_neg _).symm
          _ = -unitVecQ n j₀ j := by rw [this]
  · have hD_ge2 : 2 ≤ D := by omega
    rcases hbL with ⟨k0, b0, hkb0⟩
    have hm_ne : (m : Int) ≠ 0 := by omega
    have hm_pos : (0 : Int) < (m : Int) := by omega
    have hmRat : ((m : Int) : Rat) ≠ 0 := rat_intCast_ne_zero hm_ne
    let q0 : Int := k0 / (m : Int)
    let kInt : Int := k0 % (m : Int)
    have hkInt_0 : 0 ≤ kInt := Int.emod_nonneg _ hm_ne
    have hkInt_lt : kInt < (m : Int) := Int.emod_lt_of_pos _ hm_pos
    let k : Nat := kInt.toNat
    have hk_eq : (k : Int) = kInt := Int.toNat_of_nonneg hkInt_0
    have hdivk0 : (m : Int) * q0 + (k : Int) = k0 := by
      rw [hk_eq]; exact Int.mul_ediv_add_emod k0 (m : Int)
    let b1 : Fin n → Int := fun j => b0 j + q0 * r j
    let w : Fin n → Int := fun j => (k : Int) * r j + (m : Int) * b1 j
    have hb_div_m : ∀ j : Fin n, b j = (w j : Rat) / ((m : Int) : Rat) := by
      intro j
      refine ((rat_div_eq_iff hmRat).mpr ?_).symm
      rw [hkb0 j, Rat.add_mul]
      simp only [normVec]
      rw [Rat.mul_assoc (k0 : Rat), Rat.div_mul_cancel hmRat]
      rw [← Rat.intCast_mul, ← Rat.intCast_mul, ← Rat.intCast_add]
      congr 1
      simp only [w, b1]
      rw [← hdivk0, Int.add_mul, Int.mul_add]
      have hcomm1 : (m : Int) * q0 * r j = (m : Int) * (q0 * r j) := Int.mul_assoc _ _ _
      have hcomm2 : b0 j * (m : Int) = (m : Int) * b0 j := Int.mul_comm _ _
      omega
    have hk_ne0 : k ≠ 0 := by
      intro hk0
      have hw_mul : ∀ j : Fin n, w j = (m : Int) * b1 j := fun j => by
        simp only [w, hk0]; change (0 : Int) * r j + (m : Int) * b1 j = (m : Int) * b1 j
        rw [Int.zero_mul, Int.zero_add]
      have hb_int : ∀ j : Fin n, b j = (b1 j : Rat) := fun j => by
        rw [hb_div_m j, hw_mul j]
        exact (rat_div_eq_iff hmRat).mpr (by rw [Rat.intCast_mul, Rat.mul_comm])
      have hnb_int : normSqQ b = (normSqZ b1 : Rat) := by
        simp only [normSqQ, dotQ]
        have hf : (fun j => b j * b j) = fun j => ((b1 j * b1 j : Int) : Rat) := by
          funext j; rw [hb_int j, Rat.intCast_mul]
        rw [hf, sumFinQ_intCast]; rfl
      rw [hnb_int, ← Rat.intCast_mul] at hD_prod
      have hint1 : 1 = D * normSqZ b1 := Rat.intCast_inj.mp hD_prod
      rcases int_mul_eq_one hint1.symm with ⟨hD1', _⟩ | ⟨hDm1', _⟩
      · omega
      · omega
    have hk_range : 1 ≤ k ∧ k < m := ⟨Nat.pos_of_ne_zero hk_ne0, by omega⟩
    have hDw_mc : ∀ j : Fin n, D * w j = (m : Int) * c j := by
      intro j
      have hqeq : (c j : Rat) / (D : Rat) = (w j : Rat) / ((m : Int) : Rat) := by
        rw [← hb_div_D j, hb_div_m j]
      have hmul := (rat_div_eq_iff hmRat).mp hqeq.symm
      have hmul2 : (w j : Rat) * (D : Rat) = (c j : Rat) * ((m : Int) : Rat) := by
        calc (w j : Rat) * (D : Rat)
            = (((c j : Rat) / (D : Rat)) * ((m : Int) : Rat)) * (D : Rat) := by rw [← hmul]
          _ = (((c j : Rat) / (D : Rat)) * (D : Rat)) * ((m : Int) : Rat) := by
                rw [Rat.mul_assoc, Rat.mul_comm ((m : Int) : Rat) (D : Rat), ← Rat.mul_assoc]
          _ = (c j : Rat) * ((m : Int) : Rat) := by rw [Rat.div_mul_cancel hDRat]
      rw [← Rat.intCast_mul, ← Rat.intCast_mul] at hmul2
      have hsame := Rat.intCast_inj.mp hmul2
      rw [Int.mul_comm (w j) D, Int.mul_comm (c j) (m : Int)] at hsame
      exact hsame
    have hw_bd : ∀ j : Fin n, -(m : Int) ≤ 2 * w j ∧ 2 * w j ≤ (m : Int) := by
      intro j
      have hc_bd := two_abs_le_normSqZ c hD_ge2 j
      have hmul1 : -(D * (m : Int)) ≤ D * (2 * w j) := by
        have h1 : (-D) * (m : Int) ≤ (2 * c j) * (m : Int) :=
          Int.mul_le_mul_of_nonneg_right hc_bd.1 (by omega)
        have h2 : (-D) * (m : Int) = -(D * (m : Int)) := Int.neg_mul _ _
        have h3 : (2 * c j) * (m : Int) = 2 * ((m : Int) * c j) := by
          rw [Int.mul_assoc, Int.mul_comm (c j) (m : Int)]
        have h4 : D * (2 * w j) = 2 * (D * w j) := by
          rw [← Int.mul_assoc, Int.mul_comm D 2, Int.mul_assoc]
        rw [h2, h3, ← hDw_mc j, ← h4] at h1
        exact h1
      have hmul2 : D * (2 * w j) ≤ D * (m : Int) := by
        have h1 : (2 * c j) * (m : Int) ≤ D * (m : Int) :=
          Int.mul_le_mul_of_nonneg_right hc_bd.2 (by omega)
        have h3 : (2 * c j) * (m : Int) = 2 * ((m : Int) * c j) := by
          rw [Int.mul_assoc, Int.mul_comm (c j) (m : Int)]
        have h4 : D * (2 * w j) = 2 * (D * w j) := by
          rw [← Int.mul_assoc, Int.mul_comm D 2, Int.mul_assoc]
        rw [h3, ← hDw_mc j, ← h4] at h1
        exact h1
      constructor
      · by_cases hlt : 2 * w j < -(m : Int)
        · exfalso
          have hbig : D * (m : Int) < D * (-(2 * w j)) := by
            have h1 : (m : Int) + 1 ≤ -(2 * w j) := by omega
            have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ D)
            rw [Int.mul_add, Int.mul_one] at h2
            omega
          rw [Int.mul_neg] at hbig
          omega
        · omega
      · by_cases hgt : (m : Int) < 2 * w j
        · exfalso
          have h1 : (m : Int) + 1 ≤ 2 * w j := by omega
          have h2 := Int.mul_le_mul_of_nonneg_left h1 (by omega : 0 ≤ D)
          rw [Int.mul_add, Int.mul_one] at h2
          omega
        · omega
    let ties := filterFin (fun j => decide (2 * (((k : Int) * r j) % (m : Int)) = (m : Int)))
    have hties_le2 : ties.length ≤ 2 := by
      have hnodup : ties.Nodup := filterFin_nodup _
      cases hts : ties with
      | nil => simp
      | cons j1 t1 =>
        cases t1 with
        | nil => simp
        | cons j2 t2 =>
          cases t2 with
          | nil => simp
          | cons j3 t3 =>
            exfalso
            have hmem1 : j1 ∈ ties := by rw [hts]; exact List.mem_cons_self
            have hmem2 : j2 ∈ ties := by rw [hts]; exact List.mem_cons_of_mem _ List.mem_cons_self
            have hmem3 : j3 ∈ ties := by
              rw [hts]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            have hnd1 : j1 ∉ j2 :: j3 :: t3 := by
              rw [hts] at hnodup; exact (List.nodup_cons.mp hnodup).1
            have hnd2 : j2 ∉ j3 :: t3 := by
              rw [hts] at hnodup; exact (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
            have h12 : j1 ≠ j2 := fun h => hnd1 (h ▸ List.mem_cons_self)
            have h13 : j1 ≠ j3 := fun h => hnd1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
            have h23 : j2 ≠ j3 := fun h => hnd2 (h ▸ List.mem_cons_self)
            have htie_eq_c : ∀ ji : Fin n, ji ∈ ties → 2 * ((c ji).natAbs : Int) = D := by
              intro ji hmemi
              have htie : 2 * (((k : Int) * r ji) % (m : Int)) = (m : Int) :=
                decide_eq_true_eq.mp ((mem_filterFin _ ji).mp hmemi)
              have hcongr : ∃ t : Int, w ji = (k : Int) * r ji + (m : Int) * t := ⟨b1 ji, rfl⟩
              have hu := (coset_coord_unique hm (k : Int) (r ji) (w ji) hcongr (hw_bd ji)).2 htie
              have hle : 2 * (((k : Int) * r ji) % (m : Int)) ≤ (m : Int) := by omega
              have hw_abs : 2 * ((w ji).natAbs : Int) = (m : Int) := by
                rcases hu with hpos | hneg
                · simp only [baseCoord, ite_eq_left_iff.mpr (fun a => absurd hle a)] at hpos
                  have hnn : 0 ≤ w ji := by omega
                  have hwa := Int.ofNat_natAbs_of_nonneg hnn
                  omega
                · simp only [baseCoord, ite_eq_left_iff.mpr (fun a => absurd hle a)] at hneg
                  have hnn : 0 ≤ -w ji := by omega
                  have hwa := Int.ofNat_natAbs_of_nonneg hnn
                  rw [Int.natAbs_neg] at hwa
                  omega
              have hnat_mul : D.natAbs * (w ji).natAbs = m * (c ji).natAbs := by
                have h1 := congrArg Int.natAbs (hDw_mc ji)
                rw [Int.natAbs_mul, Int.natAbs_mul] at h1
                have hm_abs : (m : Int).natAbs = m := Int.natAbs_natCast m
                rw [hm_abs] at h1
                exact h1
              have hD_abs : (D.natAbs : Int) = D := Int.ofNat_natAbs_of_nonneg hD_nonneg
              have hmul_int : D * ((w ji).natAbs : Int) = (m : Int) * ((c ji).natAbs : Int) := by
                have := congrArg (fun x : Nat => (x : Int)) hnat_mul
                rw [Int.natCast_mul, Int.natCast_mul, hD_abs] at this
                exact this
              apply Int.eq_of_mul_eq_mul_left hm_ne
              calc (m : Int) * (2 * ((c ji).natAbs : Int))
                  = 2 * ((m : Int) * ((c ji).natAbs : Int)) := by
                      rw [← Int.mul_assoc, Int.mul_comm (m : Int) 2, Int.mul_assoc]
                _ = 2 * (D * ((w ji).natAbs : Int)) := by rw [← hmul_int]
                _ = D * (2 * ((w ji).natAbs : Int)) := by
                      rw [← Int.mul_assoc, Int.mul_comm 2 D, Int.mul_assoc]
                _ = (m : Int) * D := by rw [hw_abs, Int.mul_comm]
            exact two_abs_eq_normSqZ_at_most_two c hD_ge2 j1 j2 j3 h12 h13 h23
              (htie_eq_c j1 hmem1) (htie_eq_c j2 hmem2) (htie_eq_c j3 hmem3)
    let Q := normSqZ w
    have hDQ_m2 : D * Q = (m : Int) * (m : Int) := by
      have h1 : (Q : Rat) / (((m : Int) * (m : Int) : Int) : Rat) = (D : Rat) / ((D * D : Int) : Rat) := by
        rw [← normSqQ_div_int w hm_ne, ← normSqQ_div_int c hD_ne]
        congr 1; funext j; rw [← hb_div_m j, hb_div_D j]
      have hm2Rat : (((m : Int) * (m : Int) : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (Int.mul_ne_zero hm_ne hm_ne)
      have hD2Rat : ((D * D : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (Int.mul_ne_zero hD_ne hD_ne)
      have hmul := (rat_div_eq_iff hD2Rat).mp h1.symm
      have hmul2 : (Q : Rat) * ((D * D : Int) : Rat) = (D : Rat) * (((m : Int) * (m : Int) : Int) : Rat) := by
        calc (Q : Rat) * ((D * D : Int) : Rat)
            = ((Q : Rat) / (((m : Int) * (m : Int) : Int) : Rat) * ((D * D : Int) : Rat)) *
                (((m : Int) * (m : Int) : Int) : Rat) := by
                rw [Rat.mul_assoc, Rat.mul_comm ((D * D : Int) : Rat), ← Rat.mul_assoc, Rat.div_mul_cancel hm2Rat]
          _ = (D : Rat) * (((m : Int) * (m : Int) : Int) : Rat) := by rw [hmul]
      rw [← Rat.intCast_mul, ← Rat.intCast_mul] at hmul2
      have hint := Rat.intCast_inj.mp hmul2
      apply Int.eq_of_mul_eq_mul_left hD_ne
      calc D * (D * Q) = Q * (D * D) := by rw [← Int.mul_assoc, Int.mul_comm Q (D * D)]
        _ = D * ((m : Int) * (m : Int)) := hint
    have hQ_pos : 0 < Q := by
      by_cases hQ0 : Q ≤ 0
      · have hle : D * (-Q) ≥ 0 := Int.mul_nonneg hD_nonneg (by omega)
        rw [Int.mul_neg] at hle
        have hm2pos : 0 < (m : Int) * (m : Int) := Int.mul_pos hm_pos hm_pos
        omega
      · omega
    have hQ_dvd_mw : ∀ j : Fin n, Q ∣ (m : Int) * w j := by
      intro j
      refine ⟨c j, ?_⟩
      apply Int.eq_of_mul_eq_mul_left hm_ne
      calc (m : Int) * ((m : Int) * w j) = ((m : Int) * (m : Int)) * w j := (Int.mul_assoc _ _ _).symm
        _ = (D * Q) * w j := by rw [hDQ_m2]
        _ = Q * (D * w j) := by rw [Int.mul_comm D Q, Int.mul_assoc]
        _ = Q * ((m : Int) * c j) := by rw [hDw_mc j]
        _ = (m : Int) * (Q * c j) := by rw [← Int.mul_assoc, Int.mul_comm Q (m : Int), Int.mul_assoc]
    have haIn : InLattice (normVec m r) (normVec m r) :=
      ⟨1, fun _ => 0, fun j => by simp only [Rat.intCast_one, Rat.one_mul, Rat.intCast_zero, Rat.add_zero]⟩
    rcases hbD (normVec m r) haIn with ⟨s, hs⟩
    have hs_sum : sumFinZ n (fun j => r j * c j) = (m : Int) * s := by
      have hdot : dotQ (normVec m r) (fun j => (c j : Rat)) = (s : Rat) := by
        have hcf : (fun j => b j / normSqQ b) = fun j => (c j : Rat) := funext hc_spec
        rw [← hcf]; exact hs
      simp only [dotQ, normVec] at hdot
      have hterm : (fun j : Fin n => ((r j : Rat) / ((m : Int) : Rat)) * (c j : Rat)) =
                   (fun j : Fin n => ((r j * c j : Int) : Rat) * ((m : Int) : Rat)⁻¹) := by
        funext j
        rw [Rat.div_def, Rat.mul_assoc (r j : Rat), Rat.mul_comm ((m : Int) : Rat)⁻¹ (c j : Rat),
            ← Rat.mul_assoc (r j : Rat), Rat.intCast_mul]
      rw [hterm, sumFinQ_mul_right, sumFinQ_intCast, ← Rat.div_def] at hdot
      have hmul := (rat_div_eq_iff hmRat).mp hdot
      rw [← Rat.intCast_mul] at hmul
      have hsame := Rat.intCast_inj.mp hmul
      rw [hsame, Int.mul_comm]
    have hQ_dvd_wr : Q ∣ sumFinZ n (fun j => w j * r j) := by
      refine ⟨s, ?_⟩
      apply Int.eq_of_mul_eq_mul_left hm_ne
      have hL : (m : Int) * sumFinZ n (fun j => w j * r j) = Q * sumFinZ n (fun j => r j * c j) := by
        rw [← sumFinZ_mul_left, ← sumFinZ_mul_left]
        congr 1; funext j
        rcases hQ_dvd_mw j with ⟨u, hu⟩
        -- directly use Q * c j = m * w j
        have hQcj : Q * c j = (m : Int) * w j := by
          apply Int.eq_of_mul_eq_mul_left hm_ne
          calc (m : Int) * (Q * c j) = Q * ((m : Int) * c j) := by
                  rw [← Int.mul_assoc, Int.mul_comm (m : Int) Q, Int.mul_assoc]
            _ = Q * (D * w j) := by rw [hDw_mc j]
            _ = (D * Q) * w j := by rw [← Int.mul_assoc, Int.mul_comm Q D]
            _ = ((m : Int) * (m : Int)) * w j := by rw [hDQ_m2]
            _ = (m : Int) * ((m : Int) * w j) := Int.mul_assoc _ _ _
        calc (m : Int) * (w j * r j) = ((m : Int) * w j) * r j := (Int.mul_assoc _ _ _).symm
          _ = (Q * c j) * r j := by rw [hQcj]
          _ = Q * (r j * c j) := by rw [Int.mul_assoc, Int.mul_comm (c j) (r j)]
      rw [hL, hs_sum]
      rw [← Int.mul_assoc, Int.mul_comm Q (m : Int), Int.mul_assoc]
    have hw_nz : ∃ j : Fin n, w j ≠ 0 := by
      rcases hbnz with ⟨j, hj⟩
      refine ⟨j, fun hwj => hj ?_⟩
      rw [hb_div_m j, hwj]
      exact (rat_div_eq_iff hmRat).mpr (by rw [Rat.zero_mul]; rfl)
    rcases firstPos_or_neg w hw_nz with hfp | hfp_neg
    · have hcand : w ∈ candVecsForCoset n m r k :=
        candVecsForCoset_mem_of_centered hm r k w (fun j => ⟨b1 j, rfl⟩) hw_bd hties_le2
      have hbool : isCosetCandidateBool n m r w = true :=
        (isCosetCandidateBool_iff r w).mpr ⟨hfp, hQ_pos, hQ_dvd_wr, hQ_dvd_mw⟩
      have hmem : w ∈ cosetSplittingList n m r :=
        (mem_cosetSplittingList hm r w).mpr ⟨k, hk_range.1, hk_range.2, hcand, hbool⟩
      refine ⟨fun j => (w j : Rat) / ((m : Int) : Rat), ?_, Or.inl (fun j => hb_div_m j)⟩
      simp only [basisCandidateList, List.mem_append, List.mem_map]
      right; exact ⟨w, hmem, rfl⟩
    · let k' : Nat := m - k
      let w' : Fin n → Int := fun j => -w j
      have hk'_range : 1 ≤ k' ∧ k' < m := ⟨by omega, by omega⟩
      have hw'_congr : ∀ j : Fin n, ∃ t : Int, w' j = (k' : Int) * r j + (m : Int) * t := by
        intro j
        refine ⟨-(b1 j + r j), ?_⟩
        have hk'eq : (k' : Int) = (m : Int) - (k : Int) := by omega
        simp only [w']
        rw [hk'eq, Int.sub_mul, Int.mul_neg, Int.mul_add]
        change -( (k : Int) * r j + (m : Int) * b1 j ) = _
        omega
      have hw'_bd : ∀ j : Fin n, -(m : Int) ≤ 2 * w' j ∧ 2 * w' j ≤ (m : Int) := by
        intro j; simp only [w']; have := hw_bd j; omega
      have hties'_le2 : (filterFin (fun j => decide (2 * (((k' : Int) * r j) % (m : Int)) = (m : Int)))).length ≤ 2 := by
        rw [ties_neg_coset hm r k hk_range]
        exact hties_le2
      have hcand : w' ∈ candVecsForCoset n m r k' :=
        candVecsForCoset_mem_of_centered hm r k' w' hw'_congr hw'_bd hties'_le2
      have hQ'_pos : 0 < normSqZ w' := by rw [normSqZ_neg w]; exact hQ_pos
      have hQ'_dot : normSqZ w' ∣ sumFinZ n (fun j => w' j * r j) := by
        rw [normSqZ_neg w]
        have hsum_neg : sumFinZ n (fun j => (-w j) * r j) = -sumFinZ n (fun j => w j * r j) := by
          have : (fun j => (-w j) * r j) = fun j => -(w j * r j) := by
            funext j; exact Int.neg_mul _ _
          rw [this, sumFinZ_neg]
        change Q ∣ sumFinZ n (fun j => (-w j) * r j)
        rw [hsum_neg]
        exact Int.dvd_neg.mpr hQ_dvd_wr
      have hQ'_mw : ∀ j : Fin n, normSqZ w' ∣ (m : Int) * w' j := by
        intro j
        rw [normSqZ_neg w]
        change Q ∣ (m : Int) * (-w j)
        rw [Int.mul_neg]
        exact Int.dvd_neg.mpr (hQ_dvd_mw j)
      have hbool : isCosetCandidateBool n m r w' = true :=
        (isCosetCandidateBool_iff r w').mpr ⟨hfp_neg, hQ'_pos, hQ'_dot, hQ'_mw⟩
      have hmem : w' ∈ cosetSplittingList n m r :=
        (mem_cosetSplittingList hm r w').mpr ⟨k', hk'_range.1, hk'_range.2, hcand, hbool⟩
      refine ⟨fun j => (w' j : Rat) / ((m : Int) : Rat), ?_, Or.inr (fun j => ?_)⟩
      · simp only [basisCandidateList, List.mem_append, List.mem_map]
        right; exact ⟨w', hmem, rfl⟩
      · rw [hb_div_m j]
        simp only [w', Rat.intCast_neg, Rat.div_def, Rat.neg_mul]
        exact (rat_neg_neg _).symm

def candidateBasis {n m : Nat} (r : Fin n → Int)
    (hlen : zeroCount r + (cosetSplittingList n m r).length = n) :
    Fin n → Fin n → Rat :=
  let L := basisCandidateList m r
  fun i => L[i.val]'(by rw [basisCandidateList_length, hlen]; exact i.isLt)

theorem candidateBasis_isOrthogonalBasis {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int)
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j < (m : Int)) (hgcd : gcdList m r = 1)
    (hlen : zeroCount r + (cosetSplittingList n m r).length = n) :
    IsOrthogonalBasis (normVec m r) (candidateBasis r hlen) := by
  let L := basisCandidateList m r
  refine n_splitting_isOrthogonalBasis (candidateBasis r hlen) ?_ ?_
  · intro i
    exact basisCandidateList_isSplitting hm r hr _ (List.getElem_mem _)
  · intro i₁ i₂ hne
    have hm₁ : candidateBasis r hlen i₁ ∈ L := List.getElem_mem _
    have hm₂ : candidateBasis r hlen i₂ ∈ L := List.getElem_mem _
    constructor
    · by_cases heq : ∀ j, candidateBasis r hlen i₁ j = candidateBasis r hlen i₂ j
      · exfalso
        have hfun : candidateBasis r hlen i₁ = candidateBasis r hlen i₂ := funext heq
        have hidx : i₁.val = i₂.val :=
          list_nodup_getElem_inj L (basisCandidateList_nodup hm r hgcd) i₁.val i₂.val _ _ hfun
        exact hne (Fin.ext hidx)
      · exact Classical.not_forall.mp heq
    · by_cases hneg : ∀ j, candidateBasis r hlen i₁ j = -candidateBasis r hlen i₂ j
      · exfalso; exact basisCandidateList_no_neg_pair hm r _ hm₁ _ hm₂ hneg
      · exact Classical.not_forall.mp hneg

theorem norm_criterion_iff {n m : Nat} (hm : 1 ≤ m) (r : Fin n → Int)
    (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j < (m : Int)) (hgcd : gcdList m r = 1) :
    HasOrthogonalBasis (normVec m r) ↔ zeroCount r + (cosetSplittingList n m r).length = n := by
  constructor
  · rintro ⟨B, hB⟩
    let L := basisCandidateList m r
    have hhit : ∀ i : Fin n, ∃ idx : Fin L.length,
        (∀ t : Fin n, B i t = (L[idx.val]'idx.isLt) t) ∨
        (∀ t : Fin n, B i t = -((L[idx.val]'idx.isLt) t)) := by
      intro i
      rcases splitting_hits_candidate hm r hr hgcd (B i) (basis_isSplitting hB i) with ⟨v, hv, hveq⟩
      rcases List.mem_iff_getElem.mp hv with ⟨idx, hlt, hget⟩
      refine ⟨⟨idx, hlt⟩, ?_⟩
      rcases hveq with heq | hneg
      · left; intro t; rw [hget]; exact heq t
      · right; intro t; rw [hget]; exact hneg t
    let f : Fin n → Fin L.length := fun i => Classical.choose (hhit i)
    have hf_inj : ∀ i₁ i₂, f i₁ = f i₂ → i₁ = i₂ := by
      intro i₁ i₂ hfeq
      by_cases hne : i₁ = i₂
      · exact hne
      · exfalso
        have h1 := Classical.choose_spec (hhit i₁)
        have h2 := Classical.choose_spec (hhit i₂)
        have hv12 : (L[(f i₁).val]'(f i₁).isLt) = (L[(f i₂).val]'(f i₂).isLt) := by
          rw [hfeq]
        have horth : dotQ (B i₁) (B i₂) = 0 := hB.2.2.1 i₁ i₂ hne
        have hnz : ∃ j, B i₁ j ≠ 0 := hB.2.1 i₁
        have hpos : 0 < normSqQ (B i₁) := normSqQ_pos_of_nonzero hnz
        rcases h1 with heq1 | hneg1 <;> rcases h2 with heq2 | hneg2
        · have hB_eq : B i₁ = B i₂ := funext fun t => by rw [heq1 t, heq2 t, ← hv12]
          rw [← hB_eq] at horth
          change normSqQ (B i₁) = 0 at horth
          rw [horth] at hpos; exact (by decide : ¬ (0 : Rat) < 0) hpos
        · have hB_neg : B i₂ = fun t => -B i₁ t := funext fun t => by
            rw [hneg2 t, ← hv12, ← heq1 t]
          rw [hB_neg, dotQ_neg_right] at horth
          change -normSqQ (B i₁) = 0 at horth
          have h0 : normSqQ (B i₁) = 0 := by
            calc normSqQ (B i₁) = -(-normSqQ (B i₁)) := (rat_neg_neg _).symm
              _ = -0 := by rw [horth]
              _ = 0 := Rat.neg_zero
          rw [h0] at hpos; exact (by decide : ¬ (0 : Rat) < 0) hpos
        · have hB_neg : B i₂ = fun t => -B i₁ t := funext fun t => by
            rw [heq2 t, ← hv12, hneg1 t, rat_neg_neg]
          rw [hB_neg, dotQ_neg_right] at horth
          change -normSqQ (B i₁) = 0 at horth
          have h0 : normSqQ (B i₁) = 0 := by
            calc normSqQ (B i₁) = -(-normSqQ (B i₁)) := (rat_neg_neg _).symm
              _ = -0 := by rw [horth]
              _ = 0 := Rat.neg_zero
          rw [h0] at hpos; exact (by decide : ¬ (0 : Rat) < 0) hpos
        · have hB_eq : B i₁ = B i₂ := funext fun t => by rw [hneg1 t, hneg2 t, ← hv12]
          rw [← hB_eq] at horth
          change normSqQ (B i₁) = 0 at horth
          rw [horth] at hpos; exact (by decide : ¬ (0 : Rat) < 0) hpos
    have hge := fin_inj_le L.length n f hf_inj
    have hle := basisCandidateList_le_dim hm r hr hgcd
    have hlen_L : L.length = zeroCount r + (cosetSplittingList n m r).length := basisCandidateList_length m r
    rw [hlen_L] at hge
    omega
  · intro hlen
    exact ⟨candidateBasis r hlen, candidateBasis_isOrthogonalBasis hm r hr hgcd hlen⟩

/-- **Main Theorem (Kourovka Notebook Problem 9.45)**:
    For any dimension `n : Nat` and any rational vector `a : Fin n → Rat`,
    the lattice `S(a) = Z * a + Z^n` has an orthogonal Z-basis with respect to
    the standard Euclidean inner product if and only if, after reducing `a mod Z^n`
    to `r / m` with `gcd(m, r_0, ..., r_{n-1}) = 1` and `0 ≤ r_j < m`,
    the number of zero coordinates of `r` plus the number of valid centered
    cyclic-coset splitting vectors equals `n`. -/
theorem kourovka_9_45 {n : Nat} (a : Fin n → Rat) :
    HasOrthogonalBasis a ↔
      zeroCount (normNum a) + (cosetSplittingList n (normDenom a) (normNum a)).length = n := by
  rw [norm_hasOrthogonalBasis a]
  exact norm_criterion_iff (normDenom_pos a) (normNum a) (normNum_bounds a) (normNum_gcd a)

/-- Explicit orthogonal Z-basis construction whenever the criterion of `kourovka_9_45` holds. -/
theorem kourovka_9_45_basis {n : Nat} (a : Fin n → Rat)
    (hlen : zeroCount (normNum a) + (cosetSplittingList n (normDenom a) (normNum a)).length = n) :
    IsOrthogonalBasis a (candidateBasis (normNum a) hlen) :=
  (norm_isOrthogonalBasis a (candidateBasis (normNum a) hlen)).mpr
    (candidateBasis_isOrthogonalBasis (normDenom_pos a) (normNum a) (normNum_bounds a) (normNum_gcd a) hlen)

/-! ## 9. Prime-Power Theorem (`m = p^k`) -/

def nonzeroIndices {n : Nat} (r : Fin n → Int) : List (Fin n) :=
  filterFin (fun j => decide (r j ≠ 0))

def nonzeroCount {n : Nat} (r : Fin n → Int) : Nat := (nonzeroIndices r).length

theorem mem_nonzeroIndices {n : Nat} (r : Fin n → Int) (j : Fin n) :
    j ∈ nonzeroIndices r ↔ r j ≠ 0 := by
  simp only [nonzeroIndices, mem_filterFin, decide_eq_true_eq]

theorem nonzeroIndices_nodup {n : Nat} (r : Fin n → Int) : (nonzeroIndices r).Nodup :=
  filterFin_nodup _

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

theorem isPrime_dvd_mul {p : Nat} (hp : IsPrime p) {a b : Int}
    (h : (p : Int) ∣ a * b) : (p : Int) ∣ a ∨ (p : Int) ∣ b := by
  let g := Nat.gcd p a.natAbs
  have hgp : g ∣ p := Nat.gcd_dvd_left p a.natAbs
  rcases hp.2 g hgp with hg1 | hgp_eq
  · right
    have hxg := xgcd_spec p a.natAbs
    change Nat.gcd p a.natAbs = 1 at hg1
    rw [hg1] at hxg
    let u := (xgcd p a.natAbs).1
    let v := (xgcd p a.natAbs).2
    let sgn : Int := if 0 ≤ a then 1 else -1
    have ha_abs : (a.natAbs : Int) = sgn * a := by
      by_cases hpos : 0 ≤ a
      · simp only [sgn, ite_eq_left_iff.mpr (fun x => absurd hpos x), Int.one_mul]
        exact Int.ofNat_natAbs_of_nonneg hpos
      · simp only [sgn, ite_eq_right_iff.mpr (fun x => absurd x hpos)]
        have hneg : 0 ≤ -a := by omega
        have h1 := Int.ofNat_natAbs_of_nonneg hneg
        rw [Int.natAbs_neg] at h1
        omega
    have h1 : (p : Int) * u + a * (v * sgn) = 1 := by
      have hcomm : a * (v * sgn) = (sgn * a) * v := by
        calc a * (v * sgn) = (a * v) * sgn := (Int.mul_assoc a v sgn).symm
          _ = (v * a) * sgn := by rw [Int.mul_comm a v]
          _ = v * (a * sgn) := Int.mul_assoc v a sgn
          _ = (a * sgn) * v := Int.mul_comm v (a * sgn)
          _ = (sgn * a) * v := by rw [Int.mul_comm a sgn]
      rw [hcomm, ← ha_abs]
      exact hxg
    have hmul : (p : Int) * (u * b) + (a * b) * (v * sgn) = b := by
      calc (p : Int) * (u * b) + (a * b) * (v * sgn)
          = ((p : Int) * u + a * (v * sgn)) * b := by
              rw [Int.add_mul, Int.mul_assoc (p : Int) u b]
              congr 1
              rw [Int.mul_assoc a (v * sgn) b, Int.mul_comm (v * sgn) b, ← Int.mul_assoc a b (v * sgn)]
        _ = 1 * b := by rw [h1]
        _ = b := Int.one_mul b
    rw [← hmul]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_left (Int.dvd_refl _)) (Int.dvd_mul_of_dvd_left h)
  · left
    have hga : g ∣ a.natAbs := Nat.gcd_dvd_right p a.natAbs
    rw [hgp_eq] at hga
    exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hga)

theorem isPrime_dvd_pow_nat {p : Nat} (hp : IsPrime p) :
    (k d : Nat) → 2 ≤ d → d ∣ p ^ k → p ∣ d
  | 0, d, hd, hdvd => by
    have h1 : d ∣ 1 := hdvd
    have := Nat.eq_one_of_dvd_one h1
    omega
  | k + 1, d, hd, hdvd => by
    let g := Nat.gcd p d
    have hgp : g ∣ p := Nat.gcd_dvd_left p d
    rcases hp.2 g hgp with hg1 | hgp_eq
    · have hxg := xgcd_spec p d
      change Nat.gcd p d = 1 at hg1
      rw [hg1] at hxg
      let u := (xgcd p d).1
      let v := (xgcd p d).2
      rw [Nat.pow_succ] at hdvd
      rcases hdvd with ⟨q, hq⟩
      have hdiv_int : (d : Int) ∣ ((p ^ k : Nat) : Int) := by
        have hp_pk : ((p ^ k : Nat) : Int) * (p : Int) = (d : Int) * (q : Int) := by
          have := congrArg (fun x : Nat => (x : Int)) hq
          rw [Int.natCast_mul, Int.natCast_mul] at this
          exact this
        have h1 : ((p ^ k : Nat) : Int) =
            (d : Int) * (u * (q : Int) + v * ((p ^ k : Nat) : Int)) := by
          have h1_cast : (1 : Int) = ((1 : Nat) : Int) := rfl
          calc ((p ^ k : Nat) : Int) = (1 : Int) * ((p ^ k : Nat) : Int) := (Int.one_mul _).symm
            _ = ((1 : Nat) : Int) * ((p ^ k : Nat) : Int) := by rw [h1_cast]
            _ = ((p : Int) * u + (d : Int) * v) * ((p ^ k : Nat) : Int) := by rw [← hxg]
            _ = u * (((p ^ k : Nat) : Int) * (p : Int)) + (d : Int) * (v * ((p ^ k : Nat) : Int)) := by
                  rw [Int.add_mul, Int.mul_assoc, Int.mul_comm u ((p ^ k : Nat) : Int)]
                  rw [← Int.mul_assoc (p : Int), Int.mul_comm (p : Int) ((p ^ k : Nat) : Int)]
                  rw [Int.mul_comm (((p ^ k : Nat) : Int) * (p : Int)) u]
                  rw [Int.mul_assoc (d : Int) v _]
            _ = u * ((d : Int) * (q : Int)) + (d : Int) * (v * ((p ^ k : Nat) : Int)) := by rw [hp_pk]
            _ = (d : Int) * (u * (q : Int) + v * ((p ^ k : Nat) : Int)) := by
                  rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm u (d : Int), Int.mul_assoc]
        exact ⟨_, h1⟩
      have hdvd_k : d ∣ p ^ k := Int.natCast_dvd_natCast.mp hdiv_int
      exact isPrime_dvd_pow_nat hp k d hd hdvd_k
    · have hgd : g ∣ d := Nat.gcd_dvd_right p d
      rw [hgp_eq] at hgd
      exact hgd

theorem dvd_gcdList {d : Nat} : {n : Nat} → (m : Nat) → (r : Fin n → Int) →
    d ∣ m → (∀ j : Fin n, (d : Int) ∣ r j) → d ∣ gcdList m r
  | 0, m, _, hm, _ => hm
  | n + 1, m, r, hm, hr => by
    simp only [gcdList]
    refine Nat.dvd_gcd (dvd_gcdList m (fun j => r j.castSucc) hm (fun j => hr j.castSucc)) ?_
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (hr (Fin.last n)))

theorem dotQ_linear_comb {n m : Nat} (α : Fin m → Rat) (V : Fin m → Fin n → Rat) (z : Fin n → Rat) :
    dotQ (fun j => sumFinQ m (fun i => α i * V i j)) z = sumFinQ m (fun i => α i * dotQ (V i) z) := by
  simp only [dotQ]
  have hterm : (fun j : Fin n => sumFinQ m (fun i => α i * V i j) * z j) =
               (fun j : Fin n => sumFinQ m (fun i => α i * (V i j * z j))) := by
    funext j
    rw [← sumFinQ_mul_right]
    congr 1; funext i; exact Rat.mul_assoc _ _ _
  rw [hterm, sumFinQ_swap]
  congr 1; funext i
  rw [sumFinQ_mul_left]

theorem dotZ_mod_prime_of_orth_basis {n m p k : Nat} (hp : IsPrime p) (_hk : 1 ≤ k) (hm : m = p ^ k)
    (r : Fin n → Int) (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j < (m : Int)) (hgcd : gcdList m r = 1)
    {B : Fin n → Fin n → Rat} (hB : IsOrthogonalBasis (normVec m r) B)
    (y₁ y₂ : Fin n → Int)
    (hy₁_z : ∀ j : Fin n, r j = 0 → y₁ j = 0) (hy₁_d : (m : Int) ∣ dotZ r y₁)
    (hy₂_z : ∀ j : Fin n, r j = 0 → y₂ j = 0) (hy₂_d : (m : Int) ∣ dotZ r y₂) :
    (p : Int) ∣ dotZ y₁ y₂ := by
  have hm_pos : 1 ≤ m := by
    rw [hm]
    exact Nat.one_le_pow k p (by have := hp.1; omega)
  have hm_ne : (m : Int) ≠ 0 := by omega
  have hmRat : ((m : Int) : Rat) ≠ 0 := rat_intCast_ne_zero hm_ne
  have hSplit : ∀ i : Fin n, IsSplitting (normVec m r) (B i) := fun i => basis_isSplitting hB i
  have hdual_int : ∀ i : Fin n, ∃ c : Fin n → Int, ∀ j : Fin n, B i j / normSqQ (B i) = (c j : Rat) := by
    intro i
    have hex : ∀ j : Fin n, ∃ cj : Int, B i j / normSqQ (B i) = (cj : Rat) := by
      intro j
      have huIn : InLattice (normVec m r) (unitVecQ n j) :=
        ⟨0, unitVecZ n j, fun t => by
          simp only [Rat.intCast_zero, Rat.zero_mul, Rat.zero_add, unitVecQ, unitVecZ]
          split <;> rfl⟩
      rcases (hSplit i).2.2 (unitVecQ n j) huIn with ⟨cj, hcj⟩
      rw [dotQ_unit_left] at hcj
      exact ⟨cj, hcj⟩
    exact ⟨fun j => Classical.choose (hex j), fun j => Classical.choose_spec (hex j)⟩
  let c : Fin n → Fin n → Int := fun i => Classical.choose (hdual_int i)
  have hc_spec : ∀ i j : Fin n, B i j / normSqQ (B i) = (c i j : Rat) :=
    fun i j => Classical.choose_spec (hdual_int i) j
  let cVec : Fin n → Fin n → Rat := fun i j => (c i j : Rat)
  have hnb_ne : ∀ i : Fin n, normSqQ (B i) ≠ 0 := fun i => by
    have hpos := normSqQ_pos_of_nonzero (hB.2.1 i)
    exact fun h => by rw [h] at hpos; exact (by decide : ¬ (0 : Rat) < 0) hpos
  have hc_nz : ∀ i : Fin n, ∃ j : Fin n, cVec i j ≠ 0 := by
    intro i
    rcases hB.2.1 i with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    intro hc0
    have hdiv0 : B i j / normSqQ (B i) = 0 := by rw [hc_spec i j]; exact hc0
    have hmul0 := (rat_div_eq_iff (hnb_ne i)).mp hdiv0
    rw [Rat.zero_mul] at hmul0
    exact hj hmul0
  have hc_orth : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → dotQ (cVec i₁) (cVec i₂) = 0 := by
    intro i₁ i₂ hne
    have hfun1 : cVec i₁ = fun j => B i₁ j / normSqQ (B i₁) := (funext (hc_spec i₁)).symm
    have hfun2 : cVec i₂ = fun j => B i₂ j / normSqQ (B i₂) := (funext (hc_spec i₂)).symm
    rw [hfun1, hfun2]
    simp only [dotQ]
    have hf : (fun j : Fin n => (B i₁ j / normSqQ (B i₁)) * (B i₂ j / normSqQ (B i₂))) =
              (fun j : Fin n => (B i₁ j * B i₂ j) * ((normSqQ (B i₁))⁻¹ * (normSqQ (B i₂))⁻¹)) := by
      funext j
      rw [Rat.div_def, Rat.div_def, Rat.mul_assoc (B i₁ j) (normSqQ (B i₁))⁻¹ (B i₂ j * (normSqQ (B i₂))⁻¹)]
      rw [← Rat.mul_assoc (normSqQ (B i₁))⁻¹ (B i₂ j) (normSqQ (B i₂))⁻¹]
      rw [Rat.mul_comm (normSqQ (B i₁))⁻¹ (B i₂ j), Rat.mul_assoc (B i₂ j) (normSqQ (B i₁))⁻¹ (normSqQ (B i₂))⁻¹]
      rw [← Rat.mul_assoc (B i₁ j)]
    rw [hf, sumFinQ_mul_right]
    change dotQ (B i₁) (B i₂) * _ = 0
    rw [hB.2.2.1 i₁ i₂ hne, Rat.zero_mul]
  have hc_self : ∀ i : Fin n, normSqQ (B i) * normSqQ (cVec i) = 1 := by
    intro i
    have hfun : cVec i = fun j => B i j / normSqQ (B i) := (funext (hc_spec i)).symm
    calc normSqQ (B i) * normSqQ (cVec i)
        = normSqQ (B i) * sumFinQ n (fun j => (B i j / normSqQ (B i)) * (B i j / normSqQ (B i))) := by
            rw [hfun]; rfl
      _ = normSqQ (B i) * sumFinQ n (fun j => (B i j * B i j) * ((normSqQ (B i))⁻¹ * (normSqQ (B i))⁻¹)) := by
            congr 2; funext j
            rw [Rat.div_def, Rat.mul_assoc (B i j) (normSqQ (B i))⁻¹ (B i j * (normSqQ (B i))⁻¹)]
            rw [← Rat.mul_assoc (normSqQ (B i))⁻¹ (B i j) (normSqQ (B i))⁻¹]
            rw [Rat.mul_comm (normSqQ (B i))⁻¹ (B i j), Rat.mul_assoc (B i j) (normSqQ (B i))⁻¹ (normSqQ (B i))⁻¹]
            rw [← Rat.mul_assoc (B i j)]
      _ = normSqQ (B i) * (normSqQ (B i) * ((normSqQ (B i))⁻¹ * (normSqQ (B i))⁻¹)) := by
            rw [sumFinQ_mul_right]; rfl
      _ = ((normSqQ (B i) * normSqQ (B i)) * (normSqQ (B i))⁻¹) * (normSqQ (B i))⁻¹ := by
            rw [← Rat.mul_assoc (normSqQ (B i)) (normSqQ (B i)), ← Rat.mul_assoc (normSqQ (B i) * normSqQ (B i))]
      _ = (normSqQ (B i) * (normSqQ (B i) * (normSqQ (B i))⁻¹)) * (normSqQ (B i))⁻¹ := by
            rw [Rat.mul_assoc (normSqQ (B i)) (normSqQ (B i)) (normSqQ (B i))⁻¹]
      _ = (normSqQ (B i) * 1) * (normSqQ (B i))⁻¹ := by
            congr 2; exact Rat.mul_inv_cancel _ (hnb_ne i)
      _ = normSqQ (B i) * (normSqQ (B i))⁻¹ := by rw [Rat.mul_one]
      _ = 1 := Rat.mul_inv_cancel _ (hnb_ne i)
  have hc_div_norm : ∀ i j : Fin n, cVec i j / normSqQ (cVec i) = B i j := by
    intro i j
    have hnc_pos := normSqQ_pos_of_nonzero (hc_nz i)
    have hnc_ne : normSqQ (cVec i) ≠ 0 := fun h => by rw [h] at hnc_pos; exact (by decide : ¬ (0 : Rat) < 0) hnc_pos
    refine (rat_div_eq_iff hnc_ne).mpr ?_
    have hmul : B i j = cVec i j * normSqQ (B i) := (rat_div_eq_iff (hnb_ne i)).mp (hc_spec i j)
    apply rat_mul_right_cancel (hnb_ne i)
    calc cVec i j * normSqQ (B i) = B i j := hmul.symm
      _ = B i j * 1 := (Rat.mul_one _).symm
      _ = B i j * (normSqQ (B i) * normSqQ (cVec i)) := by rw [hc_self i]
      _ = (B i j * normSqQ (cVec i)) * normSqQ (B i) := by
            rw [Rat.mul_comm (normSqQ (B i)) (normSqQ (cVec i)), ← Rat.mul_assoc]
  have hy_expand : ∀ y : Fin n → Int, (∀ j : Fin n, r j = 0 → y j = 0) → (m : Int) ∣ dotZ r y →
      ∃ μ : Fin n → Int,
        (∀ j : Fin n, y j = sumFinZ n (fun i => μ i * c i j)) ∧
        (∀ i : Fin n, μ i ≠ 0 → (p : Int) ∣ normSqZ (c i)) := by
    intro y hyz hyd
    let yQ : Fin n → Rat := fun j => (y j : Rat)
    have hdot_yQ : ∀ i : Fin n, dotQ yQ (cVec i) / normSqQ (cVec i) = dotQ yQ (B i) := by
      intro i
      have hf : (fun j : Fin n => yQ j * cVec i j * (normSqQ (cVec i))⁻¹) =
                (fun j : Fin n => yQ j * B i j) := by
        funext j; rw [Rat.mul_assoc, ← Rat.div_def, hc_div_norm i j]
      calc dotQ yQ (cVec i) / normSqQ (cVec i)
          = sumFinQ n (fun j => yQ j * cVec i j) * (normSqQ (cVec i))⁻¹ := Rat.div_def _ _
        _ = sumFinQ n (fun j => yQ j * cVec i j * (normSqQ (cVec i))⁻¹) := (sumFinQ_mul_right n _ _).symm
        _ = sumFinQ n (fun j => yQ j * B i j) := by rw [hf]
        _ = dotQ yQ (B i) := rfl
    have hcoef_ex : ∀ i : Fin n, ∃ μi : Int, dotQ yQ (cVec i) / normSqQ (cVec i) = (μi : Rat) := by
      intro i
      rcases hB.1 i with ⟨ki, bi, hBi⟩
      rcases hyd with ⟨s, hs⟩
      refine ⟨ki * s + dotZ y bi, ?_⟩
      rw [hdot_yQ i]
      have hxvec : (fun j : Fin n => yQ j * B i j) =
                   (fun j : Fin n => (ki : Rat) * (((y j * r j : Int) : Rat) / ((m : Int) : Rat)) + ((y j * bi j : Int) : Rat)) := by
        funext j
        rw [hBi j, Rat.mul_add, Rat.intCast_mul, Rat.intCast_mul]
        congr 1
        simp only [yQ, normVec]
        rw [Rat.div_def, Rat.div_def]
        calc (y j : Rat) * ((ki : Rat) * ((r j : Rat) * ((m : Int) : Rat)⁻¹))
            = (y j : Rat) * ((r j : Rat) * ((m : Int) : Rat)⁻¹) * (ki : Rat) := by
                rw [Rat.mul_comm (ki : Rat) _, ← Rat.mul_assoc]
          _ = (ki : Rat) * ((y j : Rat) * ((r j : Rat) * ((m : Int) : Rat)⁻¹)) := Rat.mul_comm _ _
          _ = (ki : Rat) * (((y j : Rat) * (r j : Rat)) * ((m : Int) : Rat)⁻¹) := by
                rw [Rat.mul_assoc (y j : Rat) (r j : Rat)]
      simp only [dotQ]
      rw [hxvec, sumFinQ_add, sumFinQ_mul_left, sumFinQ_intCast]
      have hfrac : sumFinQ n (fun j => ((y j * r j : Int) : Rat) / ((m : Int) : Rat)) = (s : Rat) := by
        have hterm : (fun j : Fin n => ((y j * r j : Int) : Rat) / ((m : Int) : Rat)) =
                     (fun j : Fin n => ((y j * r j : Int) : Rat) * ((m : Int) : Rat)⁻¹) := by
          funext j; rw [Rat.div_def]
        rw [hterm, sumFinQ_mul_right, sumFinQ_intCast, ← Rat.div_def]
        refine (rat_div_eq_iff hmRat).mpr ?_
        rw [← Rat.intCast_mul]
        congr 1
        have hcomm : sumFinZ n (fun j => y j * r j) = sumFinZ n (fun j => r j * y j) := by
          congr 1; funext j; exact Int.mul_comm _ _
        change sumFinZ n (fun j => r j * y j) = (m : Int) * s at hs
        rw [hcomm, hs, Int.mul_comm]
      rw [hfrac, ← Rat.intCast_mul, ← Rat.intCast_add]; rfl
    let μ : Fin n → Int := fun i => Classical.choose (hcoef_ex i)
    have hμ_spec : ∀ i : Fin n, dotQ yQ (cVec i) / normSqQ (cVec i) = (μ i : Rat) :=
      fun i => Classical.choose_spec (hcoef_ex i)
    refine ⟨μ, fun j => ?_, fun i hμi => ?_⟩
    · have hspan := orth_basis_span cVec hc_nz hc_orth yQ j
      have hrat : (y j : Rat) = (sumFinZ n (fun i => μ i * c i j) : Rat) := by
        calc (y j : Rat) = yQ j := rfl
          _ = sumFinQ n (fun i => (dotQ yQ (cVec i) / normSqQ (cVec i)) * cVec i j) := hspan
          _ = sumFinQ n (fun i => ((μ i * c i j : Int) : Rat)) := by
                congr 1; funext i; rw [hμ_spec i, ← Rat.intCast_mul]
          _ = (sumFinZ n (fun i => μ i * c i j) : Rat) := sumFinQ_intCast n _
      exact Rat.intCast_inj.mp hrat
    · have hsplit_i : IsSplitting (normVec m r) (B i) := hSplit i
      rcases splitting_hits_candidate hm_pos r hr hgcd (B i) hsplit_i with ⟨v, hv, hveq⟩
      simp only [basisCandidateList, List.mem_append, List.mem_map] at hv
      rcases hv with ⟨t, ht_z, rfl⟩ | ⟨w, hw_c, rfl⟩
      · exfalso; apply hμi
        have hrt : r t = 0 := (mem_zeroIndices r t).mp ht_z
        have hyt : y t = 0 := hyz t hrt
        have hB_t : B i = unitVecQ n t ∨ B i = (fun j => -unitVecQ n t j) := by
          rcases hveq with heq | hneg
          · left; exact funext heq
          · right; exact funext hneg
        have hdot0 : dotQ yQ (cVec i) / normSqQ (cVec i) = 0 := by
          rw [hdot_yQ i]
          rcases hB_t with heq | hneg
          · rw [heq, dotQ_unit_right]; simp only [yQ, hyt]; rfl
          · rw [hneg, dotQ_neg_right, dotQ_unit_right]; simp only [yQ, hyt]; exact Rat.neg_zero
        rw [hμ_spec i] at hdot0
        exact Rat.intCast_inj.mp hdot0
      · have hw_split := coset_vec_isSplitting hm_pos r hw_c
        have hnorm_lt : normSqQ (B i) < 1 := by
          rcases hveq with heq | hneg
          · have hfun : B i = fun j => (w j : Rat) / ((m : Int) : Rat) := funext heq
            rw [hfun]; exact hw_split.2
          · have hfun : B i = fun j => -((w j : Rat) / ((m : Int) : Rat)) := funext hneg
            rw [hfun, normSqQ_neg]; exact hw_split.2
        have hex_w' : ∃ sgn : Fin n → Int, B i = fun j => (sgn j : Rat) / ((m : Int) : Rat) := by
          rcases hveq with heq | hneg
          · exact ⟨w, funext heq⟩
          · exact ⟨fun j => -w j, funext fun j => by rw [hneg j, Rat.intCast_neg, Rat.div_def, Rat.neg_mul, ← Rat.div_def]⟩
        let w' : Fin n → Int := Classical.choose hex_w'
        have hw'_eq : B i = fun j => (w' j : Rat) / ((m : Int) : Rat) := Classical.choose_spec hex_w'
        have hD_prod : normSqZ (c i) * normSqZ w' = (m : Int) * (m : Int) := by
          have h1 : normSqQ (cVec i) = (normSqZ (c i) : Rat) := by
            simp only [normSqQ, dotQ, cVec]
            have hf : (fun j : Fin n => (c i j : Rat) * (c i j : Rat)) = fun j => ((c i j * c i j : Int) : Rat) := by
              funext j; exact (Rat.intCast_mul _ _).symm
            rw [hf, sumFinQ_intCast]; rfl
          have h2 : normSqQ (B i) = (normSqZ w' : Rat) / (((m : Int) * (m : Int) : Int) : Rat) := by
            rw [hw'_eq]; exact normSqQ_div_int w' hm_ne
          have hprod := hc_self i
          rw [h1, h2] at hprod
          have hm2Rat : (((m : Int) * (m : Int) : Int) : Rat) ≠ 0 := rat_intCast_ne_zero (Int.mul_ne_zero hm_ne hm_ne)
          have hmul := (rat_div_eq_iff hm2Rat).mp (calc
            ((normSqZ w' : Rat) * (normSqZ (c i) : Rat)) / (((m : Int) * (m : Int) : Int) : Rat)
                = ((normSqZ w' : Rat) / (((m : Int) * (m : Int) : Int) : Rat)) * (normSqZ (c i) : Rat) := by
                    rw [Rat.div_def, Rat.div_def, Rat.mul_assoc (normSqZ w' : Rat) (normSqZ (c i) : Rat),
                        Rat.mul_comm (normSqZ (c i) : Rat) ((_)⁻¹), ← Rat.mul_assoc (normSqZ w' : Rat)]
              _ = 1 := hprod)
          rw [Rat.one_mul, ← Rat.intCast_mul] at hmul
          have hint := Rat.intCast_inj.mp hmul
          rw [Int.mul_comm] at hint
          exact hint
        have hD_ge2 : 2 ≤ normSqZ (c i) := by
          have h1 : 1 = normSqQ (B i) * (normSqZ (c i) : Rat) := by
            have hnc : normSqQ (cVec i) = (normSqZ (c i) : Rat) := by
              simp only [normSqQ, dotQ, cVec]
              have hf : (fun j : Fin n => (c i j : Rat) * (c i j : Rat)) = fun j => ((c i j * c i j : Int) : Rat) := by
                funext j; exact (Rat.intCast_mul _ _).symm
              rw [hf, sumFinQ_intCast]; rfl
            rw [← hnc]; exact (hc_self i).symm
          have hD_pos : 1 ≤ normSqZ (c i) := by
            have hnn : 0 ≤ normSqZ (c i) := sumFinZ_nonneg n _ (fun j => by
              rw [int_natAbs_sq]; exact Int.mul_nonneg (by omega) (by omega))
            by_cases h0 : normSqZ (c i) = 0
            · rw [h0] at h1; change (1 : Rat) = normSqQ (B i) * 0 at h1; rw [Rat.mul_zero] at h1
              exact absurd h1 (by decide)
            · omega
          by_cases hD1 : normSqZ (c i) = 1
          · rw [hD1] at h1
            change (1 : Rat) = normSqQ (B i) * 1 at h1
            rw [Rat.mul_one] at h1
            rw [← h1] at hnorm_lt
            exact absurd hnorm_lt (by decide)
          · omega
        have hpow : normSqZ (c i) ∣ ((p ^ (2 * k) : Nat) : Int) := by
          refine ⟨normSqZ w', ?_⟩
          rw [hD_prod]
          have hpow_mul : p ^ (2 * k) = p ^ k * p ^ k := by
            rw [show 2 * k = k + k from by omega, Nat.pow_add]
          rw [hpow_mul, Int.natCast_mul, hm]
        have hdvd_nat : (normSqZ (c i)).natAbs ∣ p ^ (2 * k) :=
          Int.natCast_dvd_natCast.mp (by rw [Int.ofNat_natAbs_of_nonneg (by omega)]; exact hpow)
        exact Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (isPrime_dvd_pow_nat hp (2 * k) _ (by omega) hdvd_nat))
  rcases hy_expand y₁ hy₁_z hy₁_d with ⟨μ₁, hμ₁_sum, hμ₁_dvd⟩
  rcases hy_expand y₂ hy₂_z hy₂_d with ⟨μ₂, hμ₂_sum, _⟩
  have hdot_rat : (dotZ y₁ y₂ : Rat) = (sumFinZ n (fun i => μ₁ i * μ₂ i * normSqZ (c i)) : Rat) := by
    have hy1_rat : (fun j : Fin n => (y₁ j : Rat)) = fun j => sumFinQ n (fun i => (μ₁ i : Rat) * cVec i j) := by
      funext j; rw [hμ₁_sum j, ← sumFinQ_intCast]; congr 1; funext i; exact Rat.intCast_mul _ _
    have hy2_rat : (fun j : Fin n => (y₂ j : Rat)) = fun j => sumFinQ n (fun i => (μ₂ i : Rat) * cVec i j) := by
      funext j; rw [hμ₂_sum j, ← sumFinQ_intCast]; congr 1; funext i; exact Rat.intCast_mul _ _
    calc (dotZ y₁ y₂ : Rat)
        = dotQ (fun j => (y₁ j : Rat)) (fun j => (y₂ j : Rat)) := by
            simp only [dotZ, dotQ]; rw [← sumFinQ_intCast]; congr 1; funext j; exact Rat.intCast_mul _ _
      _ = dotQ (fun j => sumFinQ n (fun i => (μ₁ i : Rat) * cVec i j)) (fun j => (y₂ j : Rat)) := by
            rw [hy1_rat]
      _ = sumFinQ n (fun i => (μ₁ i : Rat) * dotQ (cVec i) (fun j => (y₂ j : Rat))) :=
            dotQ_linear_comb _ cVec _
      _ = sumFinQ n (fun i => ((μ₁ i * μ₂ i * normSqZ (c i) : Int) : Rat)) := by
            congr 1; funext i
            have hdot_i : dotQ (cVec i) (fun j => (y₂ j : Rat)) = (μ₂ i : Rat) * (normSqZ (c i) : Rat) := by
              rw [hy2_rat, dotQ_comm, dotQ_linear_comb]
              have hterms : (fun i' : Fin n => (μ₂ i' : Rat) * dotQ (cVec i') (cVec i)) =
                            (fun i' : Fin n => if i' = i then (μ₂ i : Rat) * (normSqZ (c i) : Rat) else 0) := by
                funext i'
                by_cases heq : i' = i
                · subst heq; rw [ite_eq_left_iff.mpr (fun a => absurd rfl a)]
                  congr 1; simp only [dotQ, cVec, normSqZ, dotZ]
                  rw [← sumFinQ_intCast]; congr 1; funext j; exact (Rat.intCast_mul _ _).symm
                · rw [ite_eq_right_iff.mpr (fun a => absurd a heq), hc_orth i' i heq, Rat.mul_zero]
              rw [hterms, sumFinQ_basis]
            rw [hdot_i, Rat.intCast_mul, Rat.intCast_mul, Rat.mul_assoc]
      _ = (sumFinZ n (fun i => μ₁ i * μ₂ i * normSqZ (c i)) : Rat) := sumFinQ_intCast n _
  have hdot_int : dotZ y₁ y₂ = sumFinZ n (fun i => μ₁ i * μ₂ i * normSqZ (c i)) :=
    Rat.intCast_inj.mp hdot_rat
  rw [hdot_int]
  refine dvd_sumFinZ n _ (fun i => ?_)
  by_cases h0 : μ₁ i = 0
  · rw [h0, Int.zero_mul, Int.zero_mul]; exact ⟨0, by rw [Int.mul_zero]⟩
  · exact Int.dvd_mul_of_dvd_right (hμ₁_dvd i h0)

theorem coprime_pow_of_not_dvd {p k : Nat} (hp : IsPrime p) {x : Int}
    (hnp : ¬ ((p : Int) ∣ x)) : Nat.gcd (p ^ k) x.natAbs = 1 := by
  let g := Nat.gcd (p ^ k) x.natAbs
  have hgk : g ∣ p ^ k := Nat.gcd_dvd_left _ _
  have hgx : g ∣ x.natAbs := Nat.gcd_dvd_right _ _
  by_cases hg1 : g = 1
  · exact hg1
  · exfalso
    have hg0 : g ≠ 0 := by
      intro h0
      rw [h0] at hgk
      rcases hgk with ⟨q, hq⟩
      rw [Nat.zero_mul] at hq
      have hpos : 1 ≤ p ^ k := Nat.one_le_pow k p (by have := hp.1; omega)
      omega
    have hg2 : 2 ≤ g := by omega
    have hpd : p ∣ g := isPrime_dvd_pow_nat hp k g hg2 hgk
    have hpx : p ∣ x.natAbs := Nat.dvd_trans hpd hgx
    exact hnp (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpx))

theorem bezout_pair_vec_mod {m : Nat} (_hm : 1 ≤ m) {r1 r2 : Int}
    (hgcd : Nat.gcd m r1.natAbs = 1) :
    ∃ l : Int, (m : Int) ∣ l * r1 + r2 := by
  have hxg := xgcd_spec m r1.natAbs
  rw [hgcd] at hxg
  let u := (xgcd m r1.natAbs).1
  let v := (xgcd m r1.natAbs).2
  let sgn : Int := if 0 ≤ r1 then 1 else -1
  have hr1_abs : (r1.natAbs : Int) = sgn * r1 := by
    by_cases hpos : 0 ≤ r1
    · simp only [sgn, ite_eq_left_iff.mpr (fun x => absurd hpos x), Int.one_mul]
      exact Int.ofNat_natAbs_of_nonneg hpos
    · simp only [sgn, ite_eq_right_iff.mpr (fun x => absurd x hpos)]
      have hneg : 0 ≤ -r1 := by omega
      have h1 := Int.ofNat_natAbs_of_nonneg hneg
      rw [Int.natAbs_neg] at h1
      omega
  have h1 : (m : Int) * u + (v * sgn) * r1 = 1 := by
    have hcomm : (v * sgn) * r1 = (sgn * r1) * v := by
      calc (v * sgn) * r1 = v * (sgn * r1) := Int.mul_assoc _ _ _
        _ = (sgn * r1) * v := Int.mul_comm _ _
    rw [hcomm, ← hr1_abs]
    exact hxg
  refine ⟨-(v * sgn) * r2, ⟨u * r2, ?_⟩⟩
  calc -(v * sgn) * r2 * r1 + r2
      = r2 + -(r2 * ((v * sgn) * r1)) := by
          have hperm : -(v * sgn) * r2 * r1 = -(r2 * ((v * sgn) * r1)) := by
            rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc (v * sgn) r2 r1,
                Int.mul_comm r2 r1, ← Int.mul_assoc (v * sgn) r1 r2, Int.mul_comm ((v * sgn) * r1) r2]
          rw [hperm, Int.add_comm]
    _ = r2 - r2 * ((v * sgn) * r1) := Int.sub_eq_add_neg.symm
    _ = r2 * 1 - r2 * ((v * sgn) * r1) := by rw [Int.mul_one]
    _ = r2 * (1 - (v * sgn) * r1) := (Int.mul_sub _ _ _).symm
    _ = r2 * ((m : Int) * u) := by congr 1; omega
    _ = (m : Int) * (u * r2) := by
          rw [← Int.mul_assoc, Int.mul_comm r2 (m : Int), Int.mul_assoc, Int.mul_comm r2 u]

theorem list_filter_ne_of_not_mem {α : Type} [DecidableEq α] {x : α} :
    (l : List α) → x ∉ l → l.filter (fun y => decide (y ≠ x)) = l
  | [], _ => rfl
  | b :: bs, hnot => by
    simp only [List.mem_cons] at hnot
    have hbx : b ≠ x := fun h => hnot (Or.inl h.symm)
    have hxs : x ∉ bs := fun h => hnot (Or.inr h)
    simp only [List.filter, decide_eq_true_eq.mpr hbx]
    congr 1
    exact list_filter_ne_of_not_mem bs hxs

theorem list_filter_ne_length {α : Type} [DecidableEq α] {a : α} :
    (l : List α) → l.Nodup → a ∈ l →
      (l.filter (fun x => decide (x ≠ a))).length + 1 = l.length
  | [], _, hmem => by cases hmem
  | x :: xs, hnd, hmem => by
    rcases List.nodup_cons.mp hnd with ⟨hx_not, hxs_nd⟩
    simp only [List.filter]
    by_cases heq : x = a
    · subst heq
      rw [decide_eq_false (fun h => h rfl)]
      rw [list_filter_ne_of_not_mem xs hx_not]
      simp
    · rw [decide_eq_true_eq.mpr heq]
      have hmem_xs : a ∈ xs := by
        rcases List.mem_cons.mp hmem with rfl | h
        · exact absurd rfl heq
        · exact h
      have ih := list_filter_ne_length xs hxs_nd hmem_xs
      simp only [List.length_cons]
      omega

def pairVec {n : Nat} (j₁ j₂ : Fin n) (a b : Int) : Fin n → Int :=
  fun j => if j = j₁ then a else if j = j₂ then b else 0

theorem dotZ_pairVec_right {n : Nat} (v : Fin n → Int) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂)
    (a b : Int) : dotZ v (pairVec j₁ j₂ a b) = v j₁ * a + v j₂ * b := by
  simp only [dotZ, pairVec]
  have hterm : (fun j : Fin n => v j * (if j = j₁ then a else if j = j₂ then b else 0)) =
               (fun j : Fin n => (if j = j₁ then v j₁ * a else 0) + (if j = j₂ then v j₂ * b else 0)) := by
    funext j
    by_cases h1 : j = j₁
    · subst h1
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h),
          ite_eq_left_iff.mpr (fun h => absurd rfl h),
          ite_eq_right_iff.mpr (fun h => absurd h hne), Int.add_zero]
    · by_cases h2 : j = j₂
      · subst h2
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
            ite_eq_right_iff.mpr (fun h => absurd h h1),
            ite_eq_left_iff.mpr (fun h => absurd rfl h),
            ite_eq_left_iff.mpr (fun h => absurd rfl h), Int.zero_add]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
            ite_eq_right_iff.mpr (fun h => absurd h h1),
            ite_eq_right_iff.mpr (fun h => absurd h h2),
            ite_eq_right_iff.mpr (fun h => absurd h h2), Int.mul_zero, Int.add_zero]
  rw [hterm, sumFinZ_add, sumFinZ_basis, sumFinZ_basis]

theorem prime_power_at_most_two_nonzero {n m p k : Nat} (hp : IsPrime p) (hm : m = p ^ k)
    (r : Fin n → Int) (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j < (m : Int)) (hgcd : gcdList m r = 1)
    (hbasis : HasOrthogonalBasis (normVec m r)) :
    nonzeroCount r ≤ 2 := by
  by_cases hk0 : k = 0
  · have hm1 : m = 1 := by rw [hm, hk0, Nat.pow_zero]
    have hrz : ∀ j : Fin n, r j = 0 := fun j => by have := hr j; omega
    have hempty : nonzeroIndices r = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun j hj => ?_
      exact (mem_nonzeroIndices r j).mp hj (hrz j)
    simp only [nonzeroCount, hempty, List.length_nil]
    omega
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hpm : p ∣ m := by
      rw [hm, show k = (k - 1) + 1 from by omega, Nat.pow_succ]
      exact ⟨p ^ (k - 1), Nat.mul_comm _ _⟩
    have hm_pos : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow k p (by have := hp.1; omega)
    rcases hbasis with ⟨B, hB⟩
    have hex_j1 : ∃ j₁ : Fin n, ¬ ((p : Int) ∣ r j₁) := by
      by_cases h : ∃ j₁ : Fin n, ¬ ((p : Int) ∣ r j₁)
      · exact h
      · exfalso
        have hall : ∀ j : Fin n, (p : Int) ∣ r j := fun j => by
          by_cases hj : (p : Int) ∣ r j; exact hj; exact absurd ⟨j, hj⟩ h
        have hpd_g : p ∣ gcdList m r := dvd_gcdList m r hpm hall
        rw [hgcd] at hpd_g
        have := Nat.eq_one_of_dvd_one hpd_g
        have := hp.1
        omega
    rcases hex_j1 with ⟨j₁, hj₁_np⟩
    have hr1_nz : r j₁ ≠ 0 := fun h0 => hj₁_np (h0 ▸ ⟨0, by rw [Int.mul_zero]⟩)
    let nz := nonzeroIndices r
    have hnodup : nz.Nodup := nonzeroIndices_nodup r
    have hmem1 : j₁ ∈ nz := (mem_nonzeroIndices r j₁).mpr hr1_nz
    let nz_rest := nz.filter (fun j => decide (j ≠ j₁))
    by_cases hgt2 : nonzeroCount r ≤ 2
    · exact hgt2
    · exfalso
      have hnz_ge3 : 3 ≤ nz.length := by change 3 ≤ nonzeroCount r; omega
      have hrem : nz_rest.length + 1 = nz.length :=
        list_filter_ne_length nz hnodup hmem1
      have hrest_ge2 : 2 ≤ nz_rest.length := by omega
      cases hrl : nz_rest with
      | nil => rw [hrl] at hrest_ge2; simp at hrest_ge2
      | cons j₂ t2 =>
        cases t2 with
        | nil => rw [hrl] at hrest_ge2; simp at hrest_ge2
        | cons j₃ t3 =>
          have hmem2 : j₂ ∈ nz_rest := by rw [hrl]; exact List.mem_cons_self
          have hmem3 : j₃ ∈ nz_rest := by rw [hrl]; exact List.mem_cons_of_mem _ List.mem_cons_self
          have hj₂_mem : j₂ ∈ nz := (List.mem_filter.mp hmem2).1
          have hj₃_mem : j₃ ∈ nz := (List.mem_filter.mp hmem3).1
          have h21 : j₂ ≠ j₁ := decide_eq_true_eq.mp (List.mem_filter.mp hmem2).2
          have h31 : j₃ ≠ j₁ := decide_eq_true_eq.mp (List.mem_filter.mp hmem3).2
          have hrest_nd : nz_rest.Nodup := list_nodup_filter _ nz hnodup
          have h23 : j₂ ≠ j₃ := by
            rw [hrl] at hrest_nd
            have hnot := (List.nodup_cons.mp hrest_nd).1
            intro heq; apply hnot; rw [heq]; exact List.mem_cons_self
          have hr2_nz : r j₂ ≠ 0 := (mem_nonzeroIndices r j₂).mp hj₂_mem
          have hr3_nz : r j₃ ≠ 0 := (mem_nonzeroIndices r j₃).mp hj₃_mem
          have hcoprime : Nat.gcd m (r j₁).natAbs = 1 := by
            rw [hm]; exact coprime_pow_of_not_dvd hp hj₁_np
          rcases bezout_pair_vec_mod hm_pos (r2 := r j₂) hcoprime with ⟨l2, hl2⟩
          rcases bezout_pair_vec_mod hm_pos (r2 := r j₃) hcoprime with ⟨l3, hl3⟩
          let y₂ : Fin n → Int := pairVec j₁ j₂ l2 1
          let y₃ : Fin n → Int := pairVec j₁ j₃ l3 1
          have hy_zero : ∀ {ja jb : Fin n} (ra rb : Int) (ha : r ja ≠ 0) (hb : r jb ≠ 0),
              ∀ j : Fin n, r j = 0 → pairVec ja jb ra rb j = 0 := by
            intro ja jb ra rb ha hb j hrz
            simp only [pairVec]
            by_cases h1 : j = ja
            · subst h1; contradiction
            · rw [ite_eq_right_iff.mpr (fun x => absurd x h1)]
              by_cases h2 : j = jb
              · subst h2; contradiction
              · rw [ite_eq_right_iff.mpr (fun x => absurd x h2)]
          have hy2_z : ∀ j : Fin n, r j = 0 → y₂ j = 0 := hy_zero l2 1 hr1_nz hr2_nz
          have hy3_z : ∀ j : Fin n, r j = 0 → y₃ j = 0 := hy_zero l3 1 hr1_nz hr3_nz
          have hy2_d : (m : Int) ∣ dotZ r y₂ := by
            rw [dotZ_pairVec_right r h21.symm l2 1, Int.mul_one, Int.mul_comm (r j₁) l2]
            exact hl2
          have hy3_d : (m : Int) ∣ dotZ r y₃ := by
            rw [dotZ_pairVec_right r h31.symm l3 1, Int.mul_one, Int.mul_comm (r j₁) l3]
            exact hl3
          have hp22 : (p : Int) ∣ l2 * l2 + 1 := by
            have hd := dotZ_mod_prime_of_orth_basis hp hk1 hm r hr hgcd hB y₂ y₂ hy2_z hy2_d hy2_z hy2_d
            rw [dotZ_pairVec_right y₂ h21.symm l2 1] at hd
            simp only [y₂, pairVec, ite_eq_right_iff.mpr (fun x => absurd x h21), Int.mul_one] at hd
            exact hd
          have hp33 : (p : Int) ∣ l3 * l3 + 1 := by
            have hd := dotZ_mod_prime_of_orth_basis hp hk1 hm r hr hgcd hB y₃ y₃ hy3_z hy3_d hy3_z hy3_d
            rw [dotZ_pairVec_right y₃ h31.symm l3 1] at hd
            simp only [y₃, pairVec, ite_eq_right_iff.mpr (fun x => absurd x h31), Int.mul_one] at hd
            exact hd
          have hp23 : (p : Int) ∣ l2 * l3 := by
            have hd := dotZ_mod_prime_of_orth_basis hp hk1 hm r hr hgcd hB y₂ y₃ hy2_z hy2_d hy3_z hy3_d
            rw [dotZ_pairVec_right y₂ h31.symm l3 1] at hd
            simp only [y₂, pairVec, ite_eq_right_iff.mpr (fun x => absurd x h31),
                       ite_eq_right_iff.mpr (fun x => absurd x h23.symm), Int.zero_mul, Int.add_zero] at hd
            exact hd
          rcases isPrime_dvd_mul hp hp23 with hl2p | hl3p
          · have hp1 : (p : Int) ∣ 1 := by
              have hsq : (p : Int) ∣ l2 * l2 := Int.dvd_mul_of_dvd_left hl2p
              have h1 : l2 * l2 + 1 - l2 * l2 = 1 := by omega
              rw [← h1]
              exact Int.dvd_sub hp22 hsq
            have hp_nat : p ∣ 1 := Int.natCast_dvd_natCast.mp hp1
            have := Nat.eq_one_of_dvd_one hp_nat
            have := hp.1; omega
          · have hp1 : (p : Int) ∣ 1 := by
              have hsq : (p : Int) ∣ l3 * l3 := Int.dvd_mul_of_dvd_left hl3p
              have h1 : l3 * l3 + 1 - l3 * l3 = 1 := by omega
              rw [← h1]
              exact Int.dvd_sub hp33 hsq
            have hp_nat : p ∣ 1 := Int.natCast_dvd_natCast.mp hp1
            have := Nat.eq_one_of_dvd_one hp_nat
            have := hp.1; omega

theorem filterFinAux_all_length (n fuel i : Nat) (hi : i ≤ n) (hf : n - i ≤ fuel) :
    (filterFinAux n (fun _ => true) i fuel).length = n - i := by
  induction fuel generalizing i with
  | zero =>
    have heq : i = n := by omega
    subst heq; simp only [filterFinAux, List.length_nil, Nat.sub_self]
  | succ fuel' ih =>
    by_cases h : i < n
    · have ih' := ih (i + 1) h (by omega)
      simp only [filterFinAux, h, ↓reduceDIte, ↓reduceIte, List.length_cons]
      omega
    · have heq : i = n := by omega
      subst heq
      simp only [filterFinAux, Nat.lt_irrefl, ↓reduceDIte, List.length_nil, Nat.sub_self]

theorem mod4_three_no_neg_one_sq {p : Nat} (hp : IsPrime p) (hmod : p % 4 = 3)
    (a : Int) (hdvd : (p : Int) ∣ a * a + 1) : False := by
  have hp2 : 2 ≤ p := hp.1
  have hp_ge3 : 3 ≤ p := by omega
  have hp_pos : (0 : Int) < (p : Int) := by omega
  have hp_ne : (p : Int) ≠ 0 := by omega
  let aNat : Nat := (a % (p : Int)).toNat
  have ha0 : 0 ≤ a % (p : Int) := Int.emod_nonneg _ hp_ne
  have ha_lt : a % (p : Int) < (p : Int) := Int.emod_lt_of_pos _ hp_pos
  have ha_eq : (aNat : Int) = a % (p : Int) := Int.toNat_of_nonneg ha0
  have ha_div : (p : Int) * (a / (p : Int)) + (aNat : Int) = a := by
    rw [ha_eq]; exact Int.mul_ediv_add_emod a (p : Int)
  have hsq_int : (p : Int) ∣ (aNat : Int) * (aNat : Int) + 1 := by
    let q := a / (p : Int)
    have ha_div' : (p : Int) * q + (aNat : Int) = a := ha_div
    have hdiff : (a * a + 1) - ((aNat : Int) * (aNat : Int) + 1) =
        (p : Int) * (q * (a + (aNat : Int))) := by
      have ha_sub : a - (aNat : Int) = (p : Int) * q := by omega
      calc (a * a + 1) - ((aNat : Int) * (aNat : Int) + 1)
          = a * a - (aNat : Int) * (aNat : Int) := by omega
        _ = (a - (aNat : Int)) * (a + (aNat : Int)) := by
              rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm (aNat : Int) a]
              omega
        _ = ((p : Int) * q) * (a + (aNat : Int)) := by rw [ha_sub]
        _ = (p : Int) * (q * (a + (aNat : Int))) := Int.mul_assoc _ _ _
    have hsub := Int.dvd_sub hdvd ⟨q * (a + (aNat : Int)), hdiff⟩
    have heq : (a * a + 1) - ((a * a + 1) - ((aNat : Int) * (aNat : Int) + 1)) =
        (aNat : Int) * (aNat : Int) + 1 := by omega
    rw [← heq]; exact hsub
  have hsq_nat : p ∣ aNat * aNat + 1 := by
    refine Int.natCast_dvd_natCast.mp ?_
    rw [Int.natCast_add, Int.natCast_mul]
    exact hsq_int
  have ha_not_p : ¬ (p ∣ aNat) := by
    intro hpa
    have hp_sq : p ∣ aNat * aNat := by rcases hpa with ⟨u, hu⟩; exact ⟨u * aNat, by rw [hu, Nat.mul_assoc]⟩
    have hp1 : p ∣ 1 := by
      have hd := Int.dvd_sub hsq_int (Int.natCast_dvd_natCast.mpr hp_sq)
      have h1' : (aNat : Int) * (aNat : Int) + 1 - ((aNat * aNat : Nat) : Int) = 1 := by
        rw [Int.natCast_mul]; omega
      rw [h1'] at hd
      exact Int.natCast_dvd_natCast.mp hd
    have := Nat.eq_one_of_dvd_one hp1
    omega
  let mulA : Fin p → Fin p := fun x => ⟨(aNat * x.val) % p, Nat.mod_lt _ (by omega)⟩
  let negMod : Fin p → Fin p := fun x => if h : x.val = 0 then ⟨0, by omega⟩ else ⟨p - x.val, by omega⟩
  have hmulA_nz : ∀ x : Fin p, x.val ≠ 0 → (mulA x).val ≠ 0 := by
    intro x hxz hz
    have hval : (aNat * x.val) % p = 0 := hz
    have hdvd : p ∣ aNat * x.val := Nat.dvd_of_mod_eq_zero hval
    have hdvd_int : (p : Int) ∣ (aNat : Int) * (x.val : Int) := by
      rw [← Int.natCast_mul]; exact Int.natCast_dvd_natCast.mpr hdvd
    rcases isPrime_dvd_mul hp hdvd_int with hpa | hpx
    · exact ha_not_p (Int.natCast_dvd_natCast.mp hpa)
    · have hpx_nat : p ∣ x.val := Int.natCast_dvd_natCast.mp hpx
      rcases hpx_nat with ⟨q, hq⟩
      have hxlt := x.isLt
      cases q with
      | zero => rw [Nat.mul_zero] at hq; exact hxz hq
      | succ q' =>
        have hge : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
        omega
  have hneg_nz : ∀ x : Fin p, x.val ≠ 0 → (negMod x).val ≠ 0 := by
    intro x hxz
    simp only [negMod, hxz, ↓reduceDIte]
    have := x.isLt; omega
  have hneg_invol : ∀ x : Fin p, negMod (negMod x) = x := by
    intro x
    ext
    simp only [negMod]
    by_cases hx : x.val = 0
    · simp only [hx, ↓reduceDIte]
    · simp only [hx, ↓reduceDIte]
      have hne0 : ¬ (p - x.val = 0) := by have := x.isLt; omega
      simp only [hne0, ↓reduceDIte]
      have := x.isLt; omega
  have hmul_mul : ∀ x : Fin p, mulA (mulA x) = negMod x := by
    intro x
    ext
    simp only [mulA, negMod]
    by_cases hx : x.val = 0
    · simp only [hx, ↓reduceDIte, Nat.mul_zero, Nat.zero_mod]
    · simp only [hx, ↓reduceDIte]
      have hmod1 : (aNat * ((aNat * x.val) % p)) % p = ((aNat * aNat) * x.val) % p := by
        calc (aNat * ((aNat * x.val) % p)) % p
            = ((aNat % p) * (((aNat * x.val) % p) % p)) % p := Nat.mul_mod _ _ _
          _ = ((aNat % p) * ((aNat * x.val) % p)) % p := by rw [Nat.mod_mod]
          _ = (aNat * (aNat * x.val)) % p := (Nat.mul_mod _ _ _).symm
          _ = ((aNat * aNat) * x.val) % p := by rw [Nat.mul_assoc]
      rw [hmod1]
      rcases hsq_nat with ⟨q, hq⟩
      have hsum_eq : (aNat * aNat) * x.val + x.val = p * (q * x.val) := by
        calc (aNat * aNat) * x.val + x.val
            = (aNat * aNat + 1) * x.val := by rw [Nat.add_mul, Nat.one_mul]
          _ = (p * q) * x.val := by rw [hq]
          _ = p * (q * x.val) := Nat.mul_assoc _ _ _
      have hmod_px : (p - x.val) < p := by have := x.isLt; omega
      have hdiff_mod : ((aNat * aNat) * x.val) % p = p - x.val := by
        have hsum_mod : ((aNat * aNat) * x.val + x.val) % p = 0 := by
          rw [hsum_eq, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod]
        have hlt : x.val < p := x.isLt
        have hdvd_diff : p ∣ ((aNat * aNat) * x.val + x.val) := Nat.dvd_of_mod_eq_zero hsum_mod
        rcases hdvd_diff with ⟨t, ht⟩
        cases t with
        | zero => rw [Nat.mul_zero] at ht; exfalso; omega
        | succ t' =>
          have hadd : (aNat * aNat) * x.val = p * t' + (p - x.val) := by
            rw [Nat.mul_succ] at ht; omega
          rw [hadd, Nat.add_mod, Nat.mul_mod, Nat.mod_self, Nat.zero_mul, Nat.zero_mod, Nat.zero_add,
              Nat.mod_mod, Nat.mod_eq_of_lt hmod_px]
      exact hdiff_mod
  have hmul_neg : ∀ x : Fin p, mulA (negMod x) = negMod (mulA x) := by
    intro x
    calc mulA (negMod x) = mulA (mulA (mulA x)) := by rw [hmul_mul x]
      _ = negMod (mulA x) := hmul_mul (mulA x)
  have hdistinct : ∀ x : Fin p, x.val ≠ 0 →
      x ≠ mulA x ∧ x ≠ negMod x ∧ x ≠ negMod (mulA x) ∧
      mulA x ≠ negMod x ∧ mulA x ≠ negMod (mulA x) ∧ negMod x ≠ negMod (mulA x) := by
    intro x hxz
    have hx_ne_neg : ∀ z : Fin p, z.val ≠ 0 → z ≠ negMod z := by
      intro z hzz heq
      have hval : z.val = p - z.val := by
        have h1 := congrArg Fin.val heq
        simp only [negMod, hzz, ↓reduceDIte] at h1
        exact h1
      have := z.isLt; omega
    have hmul_not_neg_self : ∀ z : Fin p, z.val ≠ 0 → z ≠ mulA z := by
      intro z hzz heq
      have hval : (aNat * z.val) % p = z.val := (congrArg Fin.val heq).symm
      have hdiv : p * ((aNat * z.val) / p) + z.val = aNat * z.val := by
        have hdm := Nat.div_add_mod (aNat * z.val) p
        rw [hval] at hdm; exact hdm
      have ha1 : aNat ≥ 1 := by
        by_cases h0 : aNat = 0
        · rw [h0] at hsq_nat
          simp only [Nat.mul_zero, Nat.zero_add] at hsq_nat
          have := Nat.eq_one_of_dvd_one hsq_nat
          omega
        · omega
      have hdvd_az : p ∣ (aNat - 1) * z.val := by
        refine ⟨(aNat * z.val) / p, ?_⟩
        rw [Nat.sub_mul, Nat.one_mul]; omega
      have hdvd_int : (p : Int) ∣ ((aNat - 1 : Nat) : Int) * (z.val : Int) := by
        rw [← Int.natCast_mul]; exact Int.natCast_dvd_natCast.mpr hdvd_az
      rcases isPrime_dvd_mul hp hdvd_int with hpa | hpz
      · have hp_nat : p ∣ aNat - 1 := Int.natCast_dvd_natCast.mp hpa
        rcases hp_nat with ⟨t, ht⟩
        have h2 : p ∣ 2 := by
          have ha_eq1 : aNat = p * t + 1 := by omega
          have hsq' : p ∣ (p * t + 1) * (p * t + 1) + 1 := by rw [← ha_eq1]; exact hsq_nat
          rcases hsq' with ⟨q, hq⟩
          refine ⟨q - (p * t * t + 2 * t), ?_⟩
          have hexp : (p * t + 1) * (p * t + 1) + 1 = p * (p * t * t + 2 * t) + 2 := by
            have hpt : (p * t) * (p * t) = p * (p * t * t) := by
              rw [Nat.mul_assoc p t (p * t), Nat.mul_comm t (p * t)]
            have h2t : p * t + p * t = p * (2 * t) := by
              rw [Nat.two_mul t, Nat.mul_add]
            calc (p * t + 1) * (p * t + 1) + 1
                = (p * t) * (p * t) + (p * t + p * t) + 2 := by
                    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
              _ = p * (p * t * t) + p * (2 * t) + 2 := by rw [hpt, h2t]
              _ = p * (p * t * t + 2 * t) + 2 := by rw [← Nat.mul_add]
          rw [Nat.mul_sub, ← hq, hexp]
          omega
        have : p ≤ 2 := Nat.le_of_dvd (by decide) h2
        omega
      · have hpx_nat : p ∣ z.val := Int.natCast_dvd_natCast.mp hpz
        rcases hpx_nat with ⟨q, hq⟩
        have := z.isLt
        cases q with
        | zero => rw [Nat.mul_zero] at hq; exact hzz hq
        | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
          omega
    have hnot_neg_mul : ∀ z : Fin p, z.val ≠ 0 → z ≠ negMod (mulA z) := by
      intro z hzz heq
      have hval : (aNat * z.val) % p = p - z.val := by
        have hneg := congrArg negMod heq
        rw [hneg_invol (mulA z)] at hneg
        have hv := (congrArg Fin.val hneg).symm
        simp only [mulA, negMod, hzz, ↓reduceDIte] at hv
        exact hv
      have hdiv : p * ((aNat * z.val) / p) + (p - z.val) = aNat * z.val := by
        have := Nat.div_add_mod (aNat * z.val) p
        rw [hval] at this; exact this
      have hdvd_az : p ∣ (aNat + 1) * z.val := by
        refine ⟨(aNat * z.val) / p + 1, ?_⟩
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
        have := z.isLt; omega
      have hdvd_int : (p : Int) ∣ ((aNat + 1 : Nat) : Int) * (z.val : Int) := by
        rw [← Int.natCast_mul]; exact Int.natCast_dvd_natCast.mpr hdvd_az
      rcases isPrime_dvd_mul hp hdvd_int with hpa | hpz
      · have hp_nat : p ∣ aNat + 1 := Int.natCast_dvd_natCast.mp hpa
        rcases hp_nat with ⟨t, ht⟩
        have h2 : p ∣ 2 := by
          have hsq' : (aNat + 1) * (aNat + 1) = aNat * aNat + 2 * aNat + 1 := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
          have hdvd_sq : p ∣ aNat * aNat + 2 * aNat + 1 := by
            rw [← hsq']; exact ⟨t * (aNat + 1), by rw [ht, Nat.mul_assoc]⟩
          have hp_2a : p ∣ 2 * aNat := by
            rcases hdvd_sq with ⟨q1, hq1⟩
            rcases hsq_nat with ⟨q2, hq2⟩
            refine ⟨q1 - q2, ?_⟩
            rw [Nat.mul_sub, ← hq1, ← hq2]; omega
          have hp_2a1 : p ∣ 2 * (aNat + 1) :=
            ⟨2 * t, by rw [ht, ← Nat.mul_assoc, Nat.mul_comm 2 p, Nat.mul_assoc]⟩
          rcases hp_2a with ⟨u, hu⟩
          rcases hp_2a1 with ⟨v, hv⟩
          refine ⟨v - u, ?_⟩
          rw [Nat.mul_sub, ← hv, ← hu, Nat.mul_add, Nat.mul_one]; omega
        have : p ≤ 2 := Nat.le_of_dvd (by decide) h2
        omega
      · have hpx_nat : p ∣ z.val := Int.natCast_dvd_natCast.mp hpz
        rcases hpx_nat with ⟨q, hq⟩
        have := z.isLt
        cases q with
        | zero => rw [Nat.mul_zero] at hq; exact hzz hq
        | succ q' =>
          have : p ≤ p * (q' + 1) := Nat.le_mul_of_pos_right p (Nat.succ_pos q')
          omega
    have h1 := hmul_not_neg_self x hxz
    have h2 := hx_ne_neg x hxz
    have h3 := hnot_neg_mul x hxz
    have h4 : mulA x ≠ negMod x := by
      intro heq
      apply h1
      have hmul := congrArg mulA heq
      rw [hmul_mul x, hmul_neg x] at hmul
      have hneg := congrArg negMod hmul
      rw [hneg_invol x, hneg_invol (mulA x)] at hneg
      exact hneg
    have h5 : mulA x ≠ negMod (mulA x) := hx_ne_neg (mulA x) (hmulA_nz x hxz)
    have h6 : negMod x ≠ negMod (mulA x) := by
      intro heq
      apply h1
      have := congrArg negMod heq
      rw [hneg_invol x, hneg_invol (mulA x)] at this
      exact this
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  have horbit_dvd4 : ∀ (nLen : Nat) (L : List (Fin p)), L.length = nLen →
      L.Nodup → (∀ x ∈ L, x.val ≠ 0 ∧ mulA x ∈ L ∧ negMod x ∈ L) → 4 ∣ L.length := by
    intro nLen
    induction nLen using Nat.strongRecOn with
    | ind nLen ih =>
      intro L hlen hnd hclosed
      cases hL : L with
      | nil => simp
      | cons x₀ xs =>
        have hx₀_mem : x₀ ∈ L := by rw [hL]; exact List.mem_cons_self
        rcases hclosed x₀ hx₀_mem with ⟨hx₀_nz, hx₁_mem, hx₂_mem⟩
        have hx₃_mem : negMod (mulA x₀) ∈ L := (hclosed (mulA x₀) hx₁_mem).2.2
        let x₁ := mulA x₀
        let x₂ := negMod x₀
        let x₃ := negMod (mulA x₀)
        rcases hdistinct x₀ hx₀_nz with ⟨h01, h02, h03, h12, h13, h23⟩
        let L1 := L.filter (fun y => decide (y ≠ x₀))
        let L2 := L1.filter (fun y => decide (y ≠ x₁))
        let L3 := L2.filter (fun y => decide (y ≠ x₂))
        let L4 := L3.filter (fun y => decide (y ≠ x₃))
        have hnd1 : L1.Nodup := list_nodup_filter _ L hnd
        have hnd2 : L2.Nodup := list_nodup_filter _ L1 hnd1
        have hnd3 : L3.Nodup := list_nodup_filter _ L2 hnd2
        have hnd4 : L4.Nodup := list_nodup_filter _ L3 hnd3
        have hx₁_1 : x₁ ∈ L1 := List.mem_filter.mpr ⟨hx₁_mem, decide_eq_true_eq.mpr h01.symm⟩
        have hx₂_1 : x₂ ∈ L1 := List.mem_filter.mpr ⟨hx₂_mem, decide_eq_true_eq.mpr h02.symm⟩
        have hx₂_2 : x₂ ∈ L2 := List.mem_filter.mpr ⟨hx₂_1, decide_eq_true_eq.mpr h12.symm⟩
        have hx₃_1 : x₃ ∈ L1 := List.mem_filter.mpr ⟨hx₃_mem, decide_eq_true_eq.mpr h03.symm⟩
        have hx₃_2 : x₃ ∈ L2 := List.mem_filter.mpr ⟨hx₃_1, decide_eq_true_eq.mpr h13.symm⟩
        have hx₃_3 : x₃ ∈ L3 := List.mem_filter.mpr ⟨hx₃_2, decide_eq_true_eq.mpr h23.symm⟩
        have hlen1 : L1.length + 1 = L.length := list_filter_ne_length L hnd hx₀_mem
        have hlen2 : L2.length + 1 = L1.length := list_filter_ne_length L1 hnd1 hx₁_1
        have hlen3 : L3.length + 1 = L2.length := list_filter_ne_length L2 hnd2 hx₂_2
        have hlen4 : L4.length + 1 = L3.length := list_filter_ne_length L3 hnd3 hx₃_3
        have hlen_sub : L4.length + 4 = L.length := by omega
        have hlt : L4.length < nLen := by omega
        have hmem_L4 : ∀ y : Fin p, y ∈ L4 ↔ y ∈ L ∧ y ≠ x₀ ∧ y ≠ x₁ ∧ y ≠ x₂ ∧ y ≠ x₃ := by
          intro y
          simp only [L4, L3, L2, L1, List.mem_filter, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨⟨⟨hyL, h0⟩, h1⟩, h2⟩, h3⟩; exact ⟨hyL, h0, h1, h2, h3⟩
          · rintro ⟨hyL, h0, h1, h2, h3⟩; exact ⟨⟨⟨⟨hyL, h0⟩, h1⟩, h2⟩, h3⟩
        have hclosed4 : ∀ y ∈ L4, y.val ≠ 0 ∧ mulA y ∈ L4 ∧ negMod y ∈ L4 := by
          intro y hy
          rcases (hmem_L4 y).mp hy with ⟨hyL, hy0, hy1, hy2, hy3⟩
          rcases hclosed y hyL with ⟨hynz, hmulL, hnegL⟩
          refine ⟨hynz, (hmem_L4 _).mpr ⟨hmulL, ?_, ?_, ?_, ?_⟩, (hmem_L4 _).mpr ⟨hnegL, ?_, ?_, ?_, ?_⟩⟩
          · intro heq; apply hy3
            have := congrArg negMod (congrArg mulA heq)
            rw [hmul_mul y, hneg_invol y] at this; exact this
          · intro heq; apply hy0
            have := congrArg negMod (congrArg mulA heq)
            rw [hmul_mul y, hneg_invol y, hmul_mul x₀, hneg_invol x₀] at this
            exact this
          · intro heq; apply hy1
            have := congrArg mulA heq
            rw [hmul_mul y, hmul_neg x₀] at this
            have := congrArg negMod this
            rw [hneg_invol y, hneg_invol (mulA x₀)] at this; exact this
          · intro heq; apply hy2
            have := congrArg mulA heq
            rw [hmul_mul y, hmul_neg (mulA x₀), hmul_mul x₀] at this
            have := congrArg negMod this
            rw [hneg_invol y, hneg_invol (negMod x₀)] at this; exact this
          · intro heq; apply hy2
            have := congrArg negMod heq; rw [hneg_invol y] at this; exact this
          · intro heq; apply hy3
            have := congrArg negMod heq; rw [hneg_invol y] at this; exact this
          · intro heq; apply hy0
            have := congrArg negMod heq; rw [hneg_invol y, hneg_invol x₀] at this; exact this
          · intro heq; apply hy1
            have := congrArg negMod heq; rw [hneg_invol y, hneg_invol (mulA x₀)] at this; exact this
        have hdvd4 := ih L4.length hlt L4 rfl hnd4 hclosed4
        rcases hdvd4 with ⟨q, hq⟩
        have hlen_cons : L.length = (x₀ :: xs).length := congrArg List.length hL
        exact ⟨q + 1, by omega⟩
  let allP := filterFin (fun _ : Fin p => true)
  let zeroP : Fin p := ⟨0, by omega⟩
  let L0 := allP.filter (fun x : Fin p => decide (x ≠ zeroP))
  have hall_len : allP.length = p := by
    have := filterFinAux_all_length p p 0 (Nat.zero_le p) (by omega)
    simp only [allP, filterFin]
    omega
  have hall_nd : allP.Nodup := filterFin_nodup _
  have hzero_mem : zeroP ∈ allP := (mem_filterFin _ zeroP).mpr rfl
  have hL0_len : L0.length + 1 = p := by
    have h1 : L0.length + 1 = allP.length := list_filter_ne_length allP hall_nd hzero_mem
    omega
  have hL0_nd : L0.Nodup := list_nodup_filter _ allP hall_nd
  have hL0_closed : ∀ x ∈ L0, x.val ≠ 0 ∧ mulA x ∈ L0 ∧ negMod x ∈ L0 := by
    intro x hx
    rcases List.mem_filter.mp hx with ⟨_, hxne⟩
    have hxz : x.val ≠ 0 := by
      intro hz; apply (decide_eq_true_eq.mp hxne)
      exact Fin.ext hz
    refine ⟨hxz, List.mem_filter.mpr ⟨(mem_filterFin _ _).mpr rfl, decide_eq_true_eq.mpr ?_⟩,
                 List.mem_filter.mpr ⟨(mem_filterFin _ _).mpr rfl, decide_eq_true_eq.mpr ?_⟩⟩
    · intro h0; exact hmulA_nz x hxz (congrArg Fin.val h0)
    · intro h0; exact hneg_nz x hxz (congrArg Fin.val h0)
  have hdvd4 := horbit_dvd4 L0.length L0 rfl hL0_nd hL0_closed
  omega

theorem prime_power_mod4_three_at_most_one {n m p k : Nat} (hp : IsPrime p) (hmod : p % 4 = 3)
    (hm : m = p ^ k) (r : Fin n → Int) (hr : ∀ j : Fin n, 0 ≤ r j ∧ r j < (m : Int))
    (hgcd : gcdList m r = 1) (hbasis : HasOrthogonalBasis (normVec m r)) :
    nonzeroCount r ≤ 1 := by
  by_cases hk0 : k = 0
  · have hm1 : m = 1 := by rw [hm, hk0, Nat.pow_zero]
    have hrz : ∀ j : Fin n, r j = 0 := fun j => by have := hr j; omega
    have hempty : nonzeroIndices r = [] := by
      refine List.eq_nil_iff_forall_not_mem.mpr fun j hj => ?_
      exact (mem_nonzeroIndices r j).mp hj (hrz j)
    simp only [nonzeroCount, hempty, List.length_nil]
    omega
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hpm : p ∣ m := by
      rw [hm, show k = (k - 1) + 1 from by omega, Nat.pow_succ]
      exact ⟨p ^ (k - 1), Nat.mul_comm _ _⟩
    have hm_pos : 1 ≤ m := by rw [hm]; exact Nat.one_le_pow k p (by have := hp.1; omega)
    rcases hbasis with ⟨B, hB⟩
    have hex_j1 : ∃ j₁ : Fin n, ¬ ((p : Int) ∣ r j₁) := by
      by_cases h : ∃ j₁ : Fin n, ¬ ((p : Int) ∣ r j₁)
      · exact h
      · exfalso
        have hall : ∀ j : Fin n, (p : Int) ∣ r j := fun j => by
          by_cases hj : (p : Int) ∣ r j; exact hj; exact absurd ⟨j, hj⟩ h
        have hpd_g : p ∣ gcdList m r := dvd_gcdList m r hpm hall
        rw [hgcd] at hpd_g
        have := Nat.eq_one_of_dvd_one hpd_g
        have := hp.1; omega
    rcases hex_j1 with ⟨j₁, hj₁_np⟩
    have hr1_nz : r j₁ ≠ 0 := fun h0 => hj₁_np (h0 ▸ ⟨0, by rw [Int.mul_zero]⟩)
    let nz := nonzeroIndices r
    have hnodup : nz.Nodup := nonzeroIndices_nodup r
    have hmem1 : j₁ ∈ nz := (mem_nonzeroIndices r j₁).mpr hr1_nz
    let nz_rest := nz.filter (fun j => decide (j ≠ j₁))
    by_cases hle1 : nonzeroCount r ≤ 1
    · exact hle1
    · exfalso
      have hnz_ge2 : 2 ≤ nz.length := by change 2 ≤ nonzeroCount r; omega
      have hrem : nz_rest.length + 1 = nz.length := list_filter_ne_length nz hnodup hmem1
      have hrest_ge1 : 1 ≤ nz_rest.length := by omega
      cases hrl : nz_rest with
      | nil => rw [hrl] at hrest_ge1; simp at hrest_ge1
      | cons j₂ t2 =>
        have hmem2 : j₂ ∈ nz_rest := by rw [hrl]; exact List.mem_cons_self
        have hj₂_mem : j₂ ∈ nz := (List.mem_filter.mp hmem2).1
        have h21 : j₂ ≠ j₁ := decide_eq_true_eq.mp (List.mem_filter.mp hmem2).2
        have hr2_nz : r j₂ ≠ 0 := (mem_nonzeroIndices r j₂).mp hj₂_mem
        have hcoprime : Nat.gcd m (r j₁).natAbs = 1 := by
          rw [hm]; exact coprime_pow_of_not_dvd hp hj₁_np
        rcases bezout_pair_vec_mod hm_pos (r2 := r j₂) hcoprime with ⟨l2, hl2⟩
        let y₂ : Fin n → Int := pairVec j₁ j₂ l2 1
        have hy2_z : ∀ j : Fin n, r j = 0 → y₂ j = 0 := by
          intro j hrz
          simp only [y₂, pairVec]
          by_cases h1 : j = j₁
          · subst h1; contradiction
          · rw [ite_eq_right_iff.mpr (fun x => absurd x h1)]
            by_cases h2 : j = j₂
            · subst h2; contradiction
            · rw [ite_eq_right_iff.mpr (fun x => absurd x h2)]
        have hy2_d : (m : Int) ∣ dotZ r y₂ := by
          rw [dotZ_pairVec_right r h21.symm l2 1, Int.mul_one, Int.mul_comm (r j₁) l2]
          exact hl2
        have hp22 : (p : Int) ∣ l2 * l2 + 1 := by
          have hd := dotZ_mod_prime_of_orth_basis hp hk1 hm r hr hgcd hB y₂ y₂ hy2_z hy2_d hy2_z hy2_d
          rw [dotZ_pairVec_right y₂ h21.symm l2 1] at hd
          simp only [y₂, pairVec, ite_eq_right_iff.mpr (fun x => absurd x h21), Int.mul_one] at hd
          exact hd
        exact mod4_three_no_neg_one_sq hp hmod l2 hp22

/-! ## 10. Verified Concrete Instances -/

def listVecZ (n : Nat) (xs : List Int) (j : Fin n) : Int :=
  xs.getD j.val 0

def listVecQ (n : Nat) (xs : List Rat) (j : Fin n) : Rat :=
  xs.getD j.val 0

theorem hasOrthogonalBasis_congr {n : Nat} {a b : Fin n → Rat} (h : ∀ j, a j = b j) :
    HasOrthogonalBasis a ↔ HasOrthogonalBasis b := by
  have heq : a = b := funext h; rw [heq]

/-- `a = (1/6, 1/6)` in `Q^2` admits an orthogonal Z-basis (e.g., `(1/6, 1/6)` and `(1/2, -1/2)`). -/
theorem example_sixth_sixth : HasOrthogonalBasis (listVecQ 2 [1 / 6, 1 / 6]) := by
  have hnorm : HasOrthogonalBasis (normVec 6 (listVecZ 2 [1, 1])) :=
    (norm_criterion_iff (n := 2) (m := 6) (by decide) (listVecZ 2 [1, 1]) (by decide) (by decide)).mpr (by decide)
  exact (hasOrthogonalBasis_congr (fun j => by
    rcases j with ⟨k, hk⟩
    cases k with
    | zero => rfl
    | succ k' => cases k' with | zero => rfl | succ _ => omega)).mp hnorm

/-- `a = (1/2, 1/2, 1/2)` in `Q^3` has no orthogonal Z-basis. -/
theorem example_half_half_half : ¬ HasOrthogonalBasis (listVecQ 3 [1 / 2, 1 / 2, 1 / 2]) := by
  have hnorm : ¬ HasOrthogonalBasis (normVec 2 (listVecZ 3 [1, 1, 1])) := by
    rw [norm_criterion_iff (n := 3) (m := 2) (by decide) (listVecZ 3 [1, 1, 1]) (by decide) (by decide)]
    decide
  intro hpos
  apply hnorm
  exact (hasOrthogonalBasis_congr (fun j => by
    rcases j with ⟨k, hk⟩
    cases k with
    | zero => rfl
    | succ k' => cases k' with | zero => rfl | succ k'' => cases k'' with | zero => rfl | succ _ => omega)).mpr hpos

/-- `a = (1/6, 5/6, 2/6)` (`= (1/6, 5/6, 1/3)`) in `Q^3` admits an orthogonal Z-basis. -/
theorem example_sixth_5sixth_third : HasOrthogonalBasis (listVecQ 3 [1 / 6, 5 / 6, 1 / 3]) := by
  have hnorm : HasOrthogonalBasis (normVec 6 (listVecZ 3 [1, 5, 2])) :=
    (norm_criterion_iff (n := 3) (m := 6) (by decide) (listVecZ 3 [1, 5, 2]) (by decide) (by decide)).mpr (by decide)
  exact (hasOrthogonalBasis_congr (fun j => by
    rcases j with ⟨k, hk⟩
    cases k with
    | zero => rfl
    | succ k' =>
      cases k' with
      | zero => rfl
      | succ k'' =>
        cases k'' with
        | zero =>
          refine rat_div_eq_div_of_mul_eq (by decide) (by decide) ?_
          change ((2 : Int) : Rat) * ((3 : Int) : Rat) = ((1 : Int) : Rat) * ((6 : Int) : Rat)
          rw [← Rat.intCast_mul, ← Rat.intCast_mul]
          rfl
        | succ _ => omega)).mp hnorm

/-- `a = (18/30, 2/30, 1/30, 1/30)` in `Q^4` admits an orthogonal Z-basis. -/
theorem example_denom_30_dim4 : HasOrthogonalBasis (listVecQ 4 [18 / 30, 2 / 30, 1 / 30, 1 / 30]) := by
  have hnorm : HasOrthogonalBasis (normVec 30 (listVecZ 4 [18, 2, 1, 1])) :=
    (norm_criterion_iff (n := 4) (m := 30) (by decide) (listVecZ 4 [18, 2, 1, 1]) (by decide) (by decide)).mpr (by decide)
  exact (hasOrthogonalBasis_congr (fun j => by
    rcases j with ⟨k, hk⟩
    cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k =>
      cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ _ => omega)).mp hnorm

/-- `a = (19/42, 41/42, 10/42)` in `Q^3` admits an orthogonal Z-basis (`42 = 2 * 3 * 7`). -/
theorem example_denom_42_dim3 : HasOrthogonalBasis (listVecQ 3 [19 / 42, 41 / 42, 10 / 42]) := by
  have hnorm : HasOrthogonalBasis (normVec 42 (listVecZ 3 [19, 41, 10])) :=
    (norm_criterion_iff (n := 3) (m := 42) (by decide) (listVecZ 3 [19, 41, 10]) (by decide) (by decide)).mpr (by decide)
  exact (hasOrthogonalBasis_congr (fun j => by
    rcases j with ⟨k, hk⟩
    cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k =>
      cases k with | zero => rfl | succ _ => omega)).mp hnorm

/-- `a = (12/42, 22/42, 1/42, 1/42)` in `Q^4` admits an orthogonal Z-basis. -/
theorem example_denom_42_dim4 : HasOrthogonalBasis (listVecQ 4 [12 / 42, 22 / 42, 1 / 42, 1 / 42]) := by
  have hnorm : HasOrthogonalBasis (normVec 42 (listVecZ 4 [12, 22, 1, 1])) :=
    (norm_criterion_iff (n := 4) (m := 42) (by decide) (listVecZ 4 [12, 22, 1, 1]) (by decide) (by decide)).mpr (by decide)
  exact (hasOrthogonalBasis_congr (fun j => by
    rcases j with ⟨k, hk⟩
    cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ k =>
      cases k with | zero => rfl | succ k => cases k with | zero => rfl | succ _ => omega)).mp hnorm

end Kourovka945


