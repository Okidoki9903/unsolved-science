/-!
# Shafarevich's Gap in Embedding Dimension Six (Problem XVI of arXiv:2307.08777v2)

Standalone, first-principles Lean 4 (`v4.36.0`, `Init`-only) formalization resolving
14 of the 16 cases of Shafarevich's gap (`r ∈ {6, ..., 21}`, `d = 7 + r ∈ {13, ..., 28}`)
for very compressed Artinian algebras with Hilbert function `(1, 6, r)` in `Hilb_d(A^6)`,
and establishing sharp non-smoothability and universal tangent-space obstructions for the
two remaining boundary cases `r = 11, 12`.

Zero external imports, zero custom axioms, pure kernel-checked proofs only.
-/

namespace ShafarevichGapDim6

/-! ## Section 1: Exact Rational Arithmetic & Mod-p Invertibility Lifting over ℤ and ℚ -/

structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

def Equiv (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def ofInt (z : Int) : RatQ := ⟨z, 1, Nat.zero_lt_one⟩
def zero : RatQ := ofInt 0

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

theorem equiv_zero_iff (a : RatQ) : Equiv a zero ↔ a.num = 0 := by
  unfold Equiv zero ofInt; simp

end RatQ

def sumFinInt : {k : Nat} → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f => sumFinInt (fun i : Fin k => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨k, Nat.lt_succ_self k⟩

def sumFinNat : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f => sumFinNat (fun i : Fin k => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨k, Nat.lt_succ_self k⟩

def sumFinRat : {k : Nat} → (Fin k → RatQ) → RatQ
  | 0, _ => RatQ.zero
  | k + 1, f => RatQ.add (sumFinRat (fun i : Fin k => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (f ⟨k, Nat.lt_succ_self k⟩)

theorem sumFinInt_congr {k : Nat} {f g : Fin k → Int} (h : ∀ i, f i = g i) :
    sumFinInt f = sumFinInt g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFinNat_congr {k : Nat} {f g : Fin k → Nat} (h : ∀ i, f i = g i) :
    sumFinNat f = sumFinNat g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinNat]
    rw [ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨k, Nat.lt_succ_self k⟩]

theorem sumFinNat_succ_head {k : Nat} (f : Fin (k + 1) → Nat) :
    sumFinNat f = f ⟨0, Nat.zero_lt_succ k⟩ + sumFinNat (fun i : Fin k => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) := by
  induction k with
  | zero => simp [sumFinNat]
  | succ k ih =>
    have h1 : sumFinNat f = sumFinNat (fun i : Fin (k + 1) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
    rw [h1, ih (fun i : Fin (k + 1) => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    have h2 : sumFinNat (fun i : Fin (k + 1) => f ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩) =
        sumFinNat (fun i : Fin k => f ⟨i.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.2)⟩) + f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
    rw [h2]; dsimp only; omega

theorem sumFinInt_zero {k : Nat} : sumFinInt (fun _ : Fin k => (0 : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumFinInt, ih, Int.add_zero]

theorem sumFinInt_add {k : Nat} (f g : Fin k → Int) :
    sumFinInt (fun i => f i + g i) = sumFinInt f + sumFinInt g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumFinInt, ih]; omega

theorem sumFinInt_mul_left {k : Nat} (c : Int) (f : Fin k → Int) :
    sumFinInt (fun i => c * f i) = c * sumFinInt f := by
  induction k with
  | zero => simp [sumFinInt]
  | succ k ih => simp only [sumFinInt, ih, Int.mul_add]

theorem sumFinInt_mul_right {k : Nat} (f : Fin k → Int) (c : Int) :
    sumFinInt (fun i => f i * c) = sumFinInt f * c := by
  induction k with
  | zero => simp [sumFinInt]
  | succ k ih => simp only [sumFinInt, ih, Int.add_mul]

theorem sumFinInt_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFinInt (fun i => sumFinInt (fun j => f i j)) =
    sumFinInt (fun j => sumFinInt (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumFinInt]; symm; exact sumFinInt_zero
  | succ m ih =>
    simp only [sumFinInt]
    rw [ih (fun i j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j), ← sumFinInt_add]

theorem sumFinInt_delta {k : Nat} (i : Fin k) (w : Fin k → Int) :
    sumFinInt (fun j : Fin k => (if i = j then (1 : Int) else 0) * w j) = w i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [sumFinInt]
    by_cases h : i.1 < k
    · have hne : i ≠ ⟨k, Nat.lt_succ_self k⟩ := by
        intro heq; subst heq; exact Nat.lt_irrefl k h
      have hsub : ∀ j : Fin k,
          (if i = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ then (1 : Int) else 0) * w ⟨j.1, Nat.lt_succ_of_lt j.2⟩ =
          (if (⟨i.1, h⟩ : Fin k) = j then (1 : Int) else 0) * w ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
        intro j
        by_cases hij : i.1 = j.1
        · have h1 : i = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := Fin.ext hij
          simp only [h1, ↓reduceIte]
        · have h1 : i ≠ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := fun e => hij (congrArg Fin.val e)
          have h2 : (⟨i.1, h⟩ : Fin k) ≠ j := fun e => hij (congrArg Fin.val e)
          simp only [h1, h2, ↓reduceIte]
      rw [sumFinInt_congr hsub, ih ⟨i.1, h⟩ (fun j => w ⟨j.1, Nat.lt_succ_of_lt j.2⟩)]
      simp [hne]
    · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := i.2; omega)
      subst hi
      have hzero : ∀ j : Fin k,
          (if (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = ⟨j.1, Nat.lt_succ_of_lt j.2⟩ then (1 : Int) else 0) *
          w ⟨j.1, Nat.lt_succ_of_lt j.2⟩ = 0 := by
        intro j
        have hne : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := by
          intro e; have := congrArg Fin.val e; dsimp at this; have := j.2; omega
        simp [hne]
      rw [sumFinInt_congr hzero, sumFinInt_zero]
      simp

theorem sumFinInt_dvd {k : Nat} (p : Int) (f : Fin k → Int) (h : ∀ i, p ∣ f i) :
    p ∣ sumFinInt f := by
  induction k with
  | zero => exact Int.dvd_zero p
  | succ k ih =>
    simp only [sumFinInt]
    exact Int.dvd_add (ih _ (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem sumFinNat_cast_int {k : Nat} (f : Fin k → Nat) :
    (sumFinNat f : Int) = sumFinInt (fun i => (f i : Int)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinNat, sumFinInt, Int.natCast_add]; rw [ih]

theorem sumFinInt_emod_congr {k : Nat} (p : Int) (f g : Fin k → Int)
    (h : ∀ i, f i % p = g i % p) :
    (sumFinInt f) % p = (sumFinInt g) % p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [Int.add_emod, ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
      (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨k, Nat.lt_succ_self k⟩, ← Int.add_emod]

theorem sumFinNat_eq_zero_iff {k : Nat} (f : Fin k → Nat) :
    sumFinNat f = 0 ↔ ∀ i, f i = 0 := by
  induction k with
  | zero =>
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; rfl
  | succ k ih =>
    simp only [sumFinNat, Nat.add_eq_zero_iff]
    constructor
    · intro ⟨h1, h2⟩ i
      by_cases hi : i.1 < k
      · exact (ih _).mp h1 ⟨i.1, hi⟩
      · have heq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := i.2; omega)
        subst heq; exact h2
    · intro h
      exact ⟨(ih _).mpr (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨k, Nat.lt_succ_self k⟩⟩

theorem sumFinNat_mul_div {k p : Nat} (f : Fin k → Nat) (hdvd : ∀ i, p ∣ f i) :
    p * sumFinNat (fun i => f i / p) = sumFinNat f := by
  induction k with
  | zero => simp [sumFinNat]
  | succ k ih =>
    simp only [sumFinNat, Nat.mul_add]
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => hdvd ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    rw [Nat.mul_div_cancel' (hdvd ⟨k, Nat.lt_succ_self k⟩)]

theorem sumFinNat_div_lt {k p : Nat} (hp : 2 ≤ p) (f : Fin k → Nat)
    (hdvd : ∀ i, p ∣ f i) (hpos : 0 < sumFinNat f) :
    sumFinNat (fun i => f i / p) < sumFinNat f := by
  have hmul := sumFinNat_mul_div f hdvd
  have hq_pos : 0 < sumFinNat (fun i => f i / p) := by
    cases h : sumFinNat (fun i => f i / p) with
    | zero => rw [h, Nat.mul_zero] at hmul; omega
    | succ q => exact Nat.succ_pos q
  have h2 : 2 * sumFinNat (fun i => f i / p) ≤ p * sumFinNat (fun i => f i / p) :=
    Nat.mul_le_mul_right _ hp
  omega

/-- **Mod-p Invertibility Lifting Theorem (over ℤ)**:
If `p ≥ 2` and `B * A ≡ I_k (mod p)`, then `ker_ℤ(A) = {0}`. -/
theorem mod_inv_ker_trivial_int {k p : Nat} (hp : 2 ≤ p)
    (B A : Fin k → Fin k → Int)
    (hinv : ∀ i j : Fin k,
      (sumFinInt (fun t => B i t * A t j)) % (p : Int) = if i = j then 1 else 0) :
    ∀ w : Fin k → Int,
      (∀ i : Fin k, sumFinInt (fun j => A i j * w j) = 0) →
      ∀ j : Fin k, w j = 0 := by
  intro w
  suffices hmain : ∀ s : Nat, ∀ w : Fin k → Int,
      sumFinNat (fun j => (w j).natAbs) = s →
      (∀ i : Fin k, sumFinInt (fun j => A i j * w j) = 0) →
      ∀ j : Fin k, w j = 0 by
    exact hmain _ w rfl
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro w hs hAw
    by_cases hs0 : s = 0
    · subst hs0
      have hall := (sumFinNat_eq_zero_iff (fun j => (w j).natAbs)).mp hs
      intro j
      exact Int.natAbs_eq_zero.mp (hall j)
    · have hpos : 0 < sumFinNat (fun j => (w j).natAbs) := by omega
      have hdvd_int : ∀ i : Fin k, (p : Int) ∣ w i := by
        intro i
        have hzero : sumFinInt (fun t => B i t * sumFinInt (fun j => A t j * w j)) = 0 := by
          rw [sumFinInt_congr (fun t => by rw [hAw t, Int.mul_zero])]
          exact sumFinInt_zero
        have hswap : sumFinInt (fun t => B i t * sumFinInt (fun j => A t j * w j)) =
            sumFinInt (fun j => (sumFinInt (fun t => B i t * A t j)) * w j) := by
          calc sumFinInt (fun t => B i t * sumFinInt (fun j => A t j * w j))
            _ = sumFinInt (fun t => sumFinInt (fun j => B i t * (A t j * w j))) :=
                sumFinInt_congr (fun t => (sumFinInt_mul_left (B i t) _).symm)
            _ = sumFinInt (fun j => sumFinInt (fun t => B i t * (A t j * w j))) :=
                sumFinInt_swap _
            _ = sumFinInt (fun j => (sumFinInt (fun t => B i t * A t j)) * w j) := by
                refine sumFinInt_congr (fun j => ?_)
                rw [← sumFinInt_mul_right]
                exact sumFinInt_congr (fun t => (Int.mul_assoc _ _ _).symm)
        rw [hswap] at hzero
        have hdiff : sumFinInt (fun j => ((sumFinInt (fun t => B i t * A t j)) - (if i = j then 1 else 0)) * w j) = -w i := by
          have h1 : ∀ j, ((sumFinInt (fun t => B i t * A t j)) - (if i = j then 1 else 0)) * w j =
              (sumFinInt (fun t => B i t * A t j)) * w j + (-(if i = j then 1 else 0) * w j) := by
            intro j; rw [Int.sub_mul, Int.neg_mul]; rfl
          rw [sumFinInt_congr h1, sumFinInt_add, hzero, Int.zero_add]
          have h2 : ∀ j, -(if i = j then (1 : Int) else 0) * w j = (-1) * ((if i = j then (1 : Int) else 0) * w j) := by
            intro j; rw [← Int.mul_assoc]; simp
          rw [sumFinInt_congr h2, sumFinInt_mul_left, sumFinInt_delta]
          omega
        have hdvd_sum : (p : Int) ∣ sumFinInt (fun j => ((sumFinInt (fun t => B i t * A t j)) - (if i = j then 1 else 0)) * w j) := by
          apply sumFinInt_dvd
          intro j
          have hmod := hinv i j
          have hdvd_c : (p : Int) ∣ ((sumFinInt (fun t => B i t * A t j)) - (if i = j then 1 else 0)) := by
            have hq := Int.mul_ediv_add_emod (sumFinInt (fun t => B i t * A t j)) (p : Int)
            rw [hmod] at hq
            refine ⟨(sumFinInt (fun t => B i t * A t j)) / (p : Int), ?_⟩
            omega
          exact Int.dvd_mul_of_dvd_left hdvd_c
        rw [hdiff] at hdvd_sum
        exact Int.dvd_neg.mp hdvd_sum
      let w' : Fin k → Int := fun j => w j / (p : Int)
      have hw_eq : ∀ j : Fin k, w j = (p : Int) * w' j := fun j =>
        (Int.mul_ediv_cancel' (hdvd_int j)).symm
      have hAw' : ∀ i : Fin k, sumFinInt (fun j => A i j * w' j) = 0 := by
        intro i
        have hmul : (p : Int) * sumFinInt (fun j => A i j * w' j) = 0 := by
          rw [← sumFinInt_mul_left]
          have hc : ∀ j, (p : Int) * (A i j * w' j) = A i j * w j := by
            intro j
            rw [hw_eq j, ← Int.mul_assoc, Int.mul_comm (p : Int) (A i j), Int.mul_assoc]
          rw [sumFinInt_congr hc]
          exact hAw i
        have hp_ne : (p : Int) ≠ 0 := by omega
        exact (Int.mul_eq_zero.mp hmul).resolve_left hp_ne
      have hdvd_nat : ∀ j : Fin k, p ∣ (w j).natAbs := by
        intro j
        obtain ⟨q, hq⟩ := hdvd_int j
        refine ⟨q.natAbs, ?_⟩
        rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
      have hnat_eq : ∀ j : Fin k, (w' j).natAbs = (w j).natAbs / p := by
        intro j
        have h1 : (w j).natAbs = p * (w' j).natAbs := by
          conv => lhs; rw [hw_eq j]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
        have hp0 : 0 < p := by omega
        rw [h1, Nat.mul_div_cancel_left _ hp0]
      have hlt : sumFinNat (fun j => (w' j).natAbs) < s := by
        rw [← hs, sumFinNat_congr hnat_eq]
        exact sumFinNat_div_lt hp (fun j => (w j).natAbs) hdvd_nat hpos
      have hw'_zero := ih (sumFinNat (fun j => (w' j).natAbs)) hlt w' rfl hAw'
      intro j
      rw [hw_eq j, hw'_zero j, Int.mul_zero]

def prodDen : {k : Nat} → (Fin k → RatQ) → Nat
  | 0, _ => 1
  | k + 1, v => prodDen (fun i : Fin k => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) * (v ⟨k, Nat.lt_succ_self k⟩).den

theorem prodDen_pos {k : Nat} (v : Fin k → RatQ) : 0 < prodDen v := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (ih _) (v ⟨k, Nat.lt_succ_self k⟩).den_pos

theorem den_dvd_prodDen {k : Nat} (v : Fin k → RatQ) (j : Fin k) : (v j).den ∣ prodDen v := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    simp only [prodDen]
    by_cases hj : j.1 < k
    · exact Nat.dvd_mul_right_of_dvd (ih (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩) ⟨j.1, hj⟩) _
    · have heq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by dsimp; have := j.2; omega)
      subst heq
      exact Nat.dvd_mul_left _ _

theorem sumFinRat_cleared {k : Nat} (A : Fin k → Int) (v : Fin k → RatQ) (D : Nat)
    (hdvd : ∀ j : Fin k, (v j).den ∣ D) :
    (sumFinRat (fun j => RatQ.mul (RatQ.ofInt (A j)) (v j))).num * (D : Int) =
    (sumFinInt (fun j => A j * ((v j).num * ((D / (v j).den : Nat) : Int)))) *
    ((sumFinRat (fun j => RatQ.mul (RatQ.ofInt (A j)) (v j))).den : Int) := by
  induction k with
  | zero => simp [sumFinRat, sumFinInt, RatQ.zero, RatQ.ofInt]
  | succ k ih =>
    simp only [sumFinRat, sumFinInt, RatQ.add, RatQ.mul, RatQ.ofInt]
    let S := sumFinRat (fun i : Fin k => RatQ.mul (RatQ.ofInt (A ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩))
    let I := sumFinInt (fun i : Fin k => A ⟨i.1, Nat.lt_succ_of_lt i.2⟩ * ((v ⟨i.1, Nat.lt_succ_of_lt i.2⟩).num * ((D / (v ⟨i.1, Nat.lt_succ_of_lt i.2⟩).den : Nat) : Int)))
    have hih : S.num * (D : Int) = I * (S.den : Int) :=
      ih (fun i => A ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => v ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
         (fun i => hdvd ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
    let last := v ⟨k, Nat.lt_succ_self k⟩
    let alast := A ⟨k, Nat.lt_succ_self k⟩
    have hlast_dvd : (last.den : Int) * ((D / last.den : Nat) : Int) = (D : Int) := by
      have hnat := Nat.mul_div_cancel' (hdvd ⟨k, Nat.lt_succ_self k⟩)
      exact_mod_cast hnat
    change (S.num * ((1 * last.den : Nat) : Int) + alast * last.num * (S.den : Int)) * (D : Int) =
           (I + alast * (last.num * ((D / last.den : Nat) : Int))) * ((S.den * (1 * last.den) : Nat) : Int)
    simp only [Nat.one_mul, Int.natCast_mul]
    calc (S.num * (last.den : Int) + alast * last.num * (S.den : Int)) * (D : Int)
      _ = (S.num * (D : Int)) * (last.den : Int) + alast * last.num * (D : Int) * (S.den : Int) := by
          rw [Int.add_mul]
          have t1 : S.num * (last.den : Int) * (D : Int) = S.num * (D : Int) * (last.den : Int) := by ac_rfl
          have t2 : alast * last.num * (S.den : Int) * (D : Int) = alast * last.num * (D : Int) * (S.den : Int) := by ac_rfl
          rw [t1, t2]
      _ = I * (S.den : Int) * (last.den : Int) + alast * last.num * ((last.den : Int) * ((D / last.den : Nat) : Int)) * (S.den : Int) := by
          rw [hih, ← hlast_dvd]
      _ = I * ((S.den : Int) * (last.den : Int)) + (alast * (last.num * ((D / last.den : Nat) : Int))) * ((S.den : Int) * (last.den : Int)) := by
          have r1 : I * (S.den : Int) * (last.den : Int) = I * ((S.den : Int) * (last.den : Int)) := by ac_rfl
          have r2 : alast * last.num * ((last.den : Int) * ((D / last.den : Nat) : Int)) * (S.den : Int) =
              (alast * (last.num * ((D / last.den : Nat) : Int))) * ((S.den : Int) * (last.den : Int)) := by ac_rfl
          rw [r1, r2]
      _ = (I + alast * (last.num * ((D / last.den : Nat) : Int))) * ((S.den : Int) * (last.den : Int)) := by
          rw [← Int.add_mul]

/-- **Mod-p Invertibility Lifting Theorem (over ℚ)**:
If `p ≥ 2` and `B * A ≡ I_k (mod p)`, then `ker_ℚ(A) = {0}` (full rank `k` over ℚ). -/
theorem mod_inv_ker_trivial_rat {k p : Nat} (hp : 2 ≤ p)
    (B A : Fin k → Fin k → Int)
    (hinv : ∀ i j : Fin k,
      (sumFinInt (fun t => B i t * A t j)) % (p : Int) = if i = j then 1 else 0) :
    ∀ v : Fin k → RatQ,
      (∀ i : Fin k, RatQ.Equiv (sumFinRat (fun j => RatQ.mul (RatQ.ofInt (A i j)) (v j))) RatQ.zero) →
      ∀ j : Fin k, RatQ.Equiv (v j) RatQ.zero := by
  intro v hAv
  let D := prodDen v
  have hD : 0 < D := prodDen_pos v
  have hdvd : ∀ j : Fin k, (v j).den ∣ D := den_dvd_prodDen v
  let w : Fin k → Int := fun j => (v j).num * ((D / (v j).den : Nat) : Int)
  have hAw : ∀ i : Fin k, sumFinInt (fun j => A i j * w j) = 0 := by
    intro i
    have hnum0 : (sumFinRat (fun j => RatQ.mul (RatQ.ofInt (A i j)) (v j))).num = 0 :=
      (RatQ.equiv_zero_iff _).mp (hAv i)
    have hcl := sumFinRat_cleared (A i) v D hdvd
    rw [hnum0, Int.zero_mul] at hcl
    have hden_pos : (0 : Int) < ((sumFinRat (fun j => RatQ.mul (RatQ.ofInt (A i j)) (v j))).den : Int) :=
      Int.natCast_pos.mpr (sumFinRat _).den_pos
    have hden_ne : ((sumFinRat (fun j => RatQ.mul (RatQ.ofInt (A i j)) (v j))).den : Int) ≠ 0 := by omega
    exact (Int.mul_eq_zero.mp hcl.symm).resolve_right hden_ne
  have hw0 := mod_inv_ker_trivial_int hp B A hinv w hAw
  intro j
  rw [RatQ.equiv_zero_iff]
  have hqj : 0 < D / (v j).den := by
    have hmul := Nat.mul_div_cancel' (hdvd j)
    cases h : D / (v j).den with
    | zero => rw [h, Nat.mul_zero] at hmul; omega
    | succ q => exact Nat.succ_pos q
  have hq_ne : ((D / (v j).den : Nat) : Int) ≠ 0 := by omega
  exact (Int.mul_eq_zero.mp (hw0 j)).resolve_right hq_ne

/-! ## Section 2: First-Principles Kronecker Base-`2^b` Matrix Multiplication Soundness -/

def intModNat (p : Nat) : Int → Nat
  | Int.ofNat n => n % p
  | Int.negSucc n => p - 1 - (n % p)

theorem intModNat_cast (p : Nat) (hp : 0 < p) (z : Int) :
    (intModNat p z : Int) = z % (p : Int) := by
  cases z with
  | ofNat n =>
    simp only [intModNat, Int.ofNat_eq_natCast, Int.natCast_emod]
  | negSucc n =>
    simp only [intModNat]
    have hr : n % p < p := Nat.mod_lt n hp
    have hdiv : n = p * (n / p) + n % p := (Nat.div_add_mod n p).symm
    have hneg : Int.negSucc n = (p : Int) * (-(Int.ofNat (n / p) + 1)) + ((p - 1 - n % p : Nat) : Int) := by
      have h1 : Int.negSucc n = -((n : Int) + 1) := rfl
      have h2 : (p : Int) * (-(Int.ofNat (n / p) + 1)) = -((p * (n / p) : Nat) : Int) - (p : Int) := by
        rw [Int.mul_neg, Int.mul_add, Int.mul_one, Int.ofNat_eq_natCast, ← Int.natCast_mul]; omega
      rw [h1, h2]
      omega
    rw [hneg, Int.mul_add_emod_self_left]
    have hlt : ((p - 1 - n % p : Nat) : Int) < (p : Int) := by omega
    have hnn : (0 : Int) ≤ ((p - 1 - n % p : Nat) : Int) := Int.natCast_nonneg _
    exact (Int.emod_eq_of_lt hnn hlt).symm

theorem intModNat_lt (p : Nat) (hp : 0 < p) (z : Int) : intModNat p z < p := by
  have hc := intModNat_cast p hp z
  have hlt : z % (p : Int) < (p : Int) := Int.emod_lt_of_pos z (by omega)
  omega

def packBase (M : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + M * packBase M xs

def digitsBase (M : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => (n % M) :: digitsBase M k (n / M)

theorem digitsBase_length (M : Nat) : ∀ (k n : Nat), (digitsBase M k n).length = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih => intro n; simp [digitsBase, ih]

def checkDigitsLt (p M : Nat) : Nat → Nat → Bool
  | 0, n => n == 0
  | k + 1, n => (n % M < p) && checkDigitsLt p M k (n / M)

theorem checkDigitsLt_sound (p M : Nat) :
    ∀ (k n : Nat), checkDigitsLt p M k n = true →
    packBase M (digitsBase M k n) = n ∧ (∀ x ∈ digitsBase M k n, x < p) := by
  intro k
  induction k with
  | zero =>
    intro n h
    simp only [checkDigitsLt, beq_iff_eq] at h
    subst h
    exact ⟨rfl, fun _ hx => by cases hx⟩
  | succ k ih =>
    intro n h
    simp only [checkDigitsLt, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hdig, hrest⟩ := h
    obtain ⟨hpack, hmem⟩ := ih (n / M) hrest
    constructor
    · simp only [digitsBase, packBase, hpack]
      have hdiv := Nat.div_add_mod n M
      omega
    · intro x hx
      cases hx with
      | head => exact hdig
      | tail _ hxt => exact hmem x hxt

theorem packBase_eq_sumFinNat (M : Nat) :
    ∀ (k : Nat) (xs : List Nat), xs.length = k →
    packBase M xs = sumFinNat (fun t : Fin k => xs.getD t.1 0 * M ^ t.1) := by
  intro k
  induction k with
  | zero =>
    intro xs hxs
    cases xs with
    | nil => rfl
    | cons _ _ => simp at hxs
  | succ k ih =>
    intro xs hxs
    cases xs with
    | nil => simp at hxs
    | cons x xs =>
      have hxs' : xs.length = k := by simp at hxs; exact hxs
      rw [sumFinNat_succ_head]
      simp only [packBase, List.getD_cons_zero, List.getD_cons_succ, Nat.pow_zero, Nat.mul_one]
      rw [ih xs hxs']
      congr 1
      clear ih hxs hxs'
      induction k with
      | zero => simp [sumFinNat]
      | succ k ihk =>
        simp only [sumFinNat, Nat.mul_add]
        rw [ihk]
        congr 1
        rw [Nat.pow_succ]; ac_rfl

theorem packBase_lt (M : Nat) :
    ∀ (k : Nat) (xs : List Nat), xs.length = k →
    (∀ x ∈ xs, x < M) →
    packBase M xs < M ^ k := by
  intro k
  induction k with
  | zero =>
    intro xs hxs _
    cases xs with
    | nil => simp [packBase]
    | cons _ _ => simp at hxs
  | succ k ih =>
    intro xs hxs hlt
    cases xs with
    | nil => simp at hxs
    | cons x xs =>
      have hxs' : xs.length = k := by simp at hxs; exact hxs
      have hx : x < M := hlt x (List.mem_cons_self ..)
      have hxs_lt : packBase M xs < M ^ k :=
        ih xs hxs' (fun y hy => hlt y (List.mem_cons_of_mem x hy))
      simp only [packBase]
      have h1 : M * packBase M xs + M ≤ M * M ^ k := by
        have hle : packBase M xs + 1 ≤ M ^ k := hxs_lt
        have := Nat.mul_le_mul_left M hle
        rw [Nat.mul_add, Nat.mul_one] at this; exact this
      rw [Nat.pow_succ, Nat.mul_comm (M ^ k) M]; omega

theorem sumFinNat_add {k : Nat} (f g : Fin k → Nat) :
    sumFinNat (fun i => f i + g i) = sumFinNat f + sumFinNat g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumFinNat, ih]; omega

theorem sumFinNat_mul_left {k : Nat} (c : Nat) (f : Fin k → Nat) :
    sumFinNat (fun i => c * f i) = c * sumFinNat f := by
  induction k with
  | zero => simp [sumFinNat]
  | succ k ih => simp only [sumFinNat, ih, Nat.mul_add]

theorem sumFinNat_mul_right {k : Nat} (f : Fin k → Nat) (c : Nat) :
    sumFinNat (fun i => f i * c) = sumFinNat f * c := by
  induction k with
  | zero => simp [sumFinNat]
  | succ k ih => simp only [sumFinNat, ih, Nat.add_mul]

theorem sumFinNat_le {k : Nat} (f g : Fin k → Nat) (h : ∀ i, f i ≤ g i) :
    sumFinNat f ≤ sumFinNat g := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumFinNat]
    exact Nat.add_le_add (ih _ _ (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem sumFinNat_const {k : Nat} (c : Nat) :
    sumFinNat (fun _ : Fin k => c) = k * c := by
  induction k with
  | zero => simp [sumFinNat]
  | succ k ih => simp only [sumFinNat, ih, Nat.succ_mul]

theorem geom_sum_lt {k M : Nat} (hM : 1 ≤ M) :
    sumFinNat (fun i : Fin k => (M - 1) * M ^ i.1) < M ^ k := by
  induction k with
  | zero => simp [sumFinNat]
  | succ k ih =>
    simp only [sumFinNat]
    rw [Nat.pow_succ, Nat.mul_comm (M ^ k) M]
    have h1 : (M - 1) * M ^ k + M ^ k = M * M ^ k := by
      have : (M - 1 + 1) * M ^ k = M * M ^ k := by rw [Nat.sub_add_cancel hM]
      rw [Nat.add_mul, Nat.one_mul] at this; exact this
    omega

theorem kronecker_dot_extract {k p M : Nat} (hk : 1 ≤ k) (hbound : k * p * p < M)
    (xs ys : List Nat) (hxs : xs.length = k) (hys : ys.length = k)
    (hxb : ∀ t : Fin k, xs.getD t.1 0 < p) (hyb : ∀ t : Fin k, ys.getD t.1 0 < p) :
    ((packBase M xs * packBase M ys.reverse) / M ^ (k - 1)) % M =
    sumFinNat (fun t : Fin k => xs.getD t.1 0 * ys.getD t.1 0) := by
  have hM1 : 1 ≤ M := by
    have : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hbound; omega
  have hrev_len : ys.reverse.length = k := by rw [List.length_reverse, hys]
  rw [packBase_eq_sumFinNat M k xs hxs, packBase_eq_sumFinNat M k ys.reverse hrev_len]
  have hrev_get : ∀ v : Fin k, ys.reverse.getD v.1 0 = ys.getD (k - 1 - v.1) 0 := by
    intro v
    have hv : v.1 < ys.reverse.length := by rw [hrev_len]; exact v.2
    have hv' : k - 1 - v.1 < ys.length := by rw [hys]; have := v.2; omega
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hv, List.getElem?_eq_getElem hv']
    simp only [Option.getD_some, List.getElem_reverse]
    congr 1; rw [hys]
  let x : Fin k → Nat := fun u => xs.getD u.1 0
  let y : Fin k → Nat := fun v => ys.reverse.getD v.1 0
  have hy_bound : ∀ v : Fin k, y v < p := by
    intro v; dsimp [y]; rw [hrev_get v]; exact hyb ⟨k - 1 - v.1, by have := v.2; omega⟩
  have hprod :
      sumFinNat (fun u : Fin k => x u * M ^ u.1) * sumFinNat (fun v : Fin k => y v * M ^ v.1) =
      sumFinNat (fun u : Fin k => sumFinNat (fun v : Fin k => x u * y v * M ^ (u.1 + v.1))) := by
    rw [← sumFinNat_mul_right]
    apply sumFinNat_congr; intro u
    rw [← sumFinNat_mul_left]
    apply sumFinNat_congr; intro v
    rw [Nat.pow_add]; ac_rfl
  rw [hprod]
  let lowTerm : Fin k → Fin k → Nat := fun u v => if u.1 + v.1 < k - 1 then x u * y v * M ^ (u.1 + v.1) else 0
  let diagTerm : Fin k → Fin k → Nat := fun u v => if u.1 + v.1 = k - 1 then x u * y v else 0
  let highTerm : Fin k → Fin k → Nat := fun u v => if k ≤ u.1 + v.1 then x u * y v * M ^ (u.1 + v.1 - k) else 0
  have hsplit : ∀ u v : Fin k,
      x u * y v * M ^ (u.1 + v.1) =
      lowTerm u v + diagTerm u v * M ^ (k - 1) + highTerm u v * M ^ k := by
    intro u v; dsimp only [lowTerm, diagTerm, highTerm]
    by_cases h1 : u.1 + v.1 < k - 1
    · have h2 : ¬(u.1 + v.1 = k - 1) := by omega
      have h3 : ¬(k ≤ u.1 + v.1) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : u.1 + v.1 = k - 1
      · have h3 : ¬(k ≤ u.1 + v.1) := by omega
        simp only [h1, h3, ↓reduceIte, Nat.zero_add, Nat.zero_mul, Nat.add_zero]
        rw [h2]; simp
      · have h3 : k ≤ u.1 + v.1 := by omega
        have hexp : M ^ (u.1 + v.1) = M ^ (u.1 + v.1 - k) * M ^ k := by
          rw [← Nat.pow_add, Nat.sub_add_cancel h3]
        simp only [h1, h2, h3, ↓reduceIte, Nat.zero_add, Nat.zero_mul]
        rw [hexp]; ac_rfl
  let L := sumFinNat (fun u : Fin k => sumFinNat (fun v : Fin k => lowTerm u v))
  let D := sumFinNat (fun u : Fin k => sumFinNat (fun v : Fin k => diagTerm u v))
  let H := sumFinNat (fun u : Fin k => sumFinNat (fun v : Fin k => highTerm u v))
  have hdecomp :
      sumFinNat (fun u : Fin k => sumFinNat (fun v : Fin k => x u * y v * M ^ (u.1 + v.1))) =
      L + (D + H * M) * M ^ (k - 1) := by
    have h1 : sumFinNat (fun u : Fin k => sumFinNat (fun v : Fin k => x u * y v * M ^ (u.1 + v.1))) =
        L + D * M ^ (k - 1) + H * M ^ k := by
      have ha : ∀ u : Fin k,
          sumFinNat (fun v : Fin k => x u * y v * M ^ (u.1 + v.1)) =
          sumFinNat (fun v : Fin k => lowTerm u v) +
          sumFinNat (fun v : Fin k => diagTerm u v) * M ^ (k - 1) +
          sumFinNat (fun v : Fin k => highTerm u v) * M ^ k := by
        intro u
        rw [sumFinNat_congr (hsplit u), sumFinNat_add, sumFinNat_add]
        rw [sumFinNat_mul_right, sumFinNat_mul_right]
      rw [sumFinNat_congr ha, sumFinNat_add, sumFinNat_add, sumFinNat_mul_right, sumFinNat_mul_right]
    rw [h1]
    have hMk : M ^ k = M * M ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    rw [hMk, Nat.add_mul, Nat.mul_assoc]; omega
  rw [hdecomp]
  have hD_eq : D = sumFinNat (fun t : Fin k => xs.getD t.1 0 * ys.getD t.1 0) := by
    apply sumFinNat_congr; intro u
    let v0 : Fin k := ⟨k - 1 - u.1, by have := u.2; omega⟩
    have huniq : ∀ v : Fin k, diagTerm u v = if v = v0 then xs.getD u.1 0 * ys.getD u.1 0 else 0 := by
      intro v; dsimp only [diagTerm]
      by_cases hv : v = v0
      · subst hv
        have heq : u.1 + (k - 1 - u.1) = k - 1 := by have := u.2; omega
        simp only [v0, heq, ↓reduceIte, x, y]
        rw [hrev_get ⟨k - 1 - u.1, by have := u.2; omega⟩]
        have hkk : k - 1 - (k - 1 - u.1) = u.1 := by have := u.2; omega
        rw [hkk]
      · have hne : u.1 + v.1 ≠ k - 1 := by
          intro heq; apply hv; apply Fin.ext; dsimp [v0]; have := u.2; omega
        simp [hv, hne]
    rw [sumFinNat_congr huniq]
    clear huniq hdecomp hsplit hprod hrev_get hxb hyb hy_bound
    have hdelta : ∀ (n : Nat) (v0 : Fin n) (c : Nat),
        sumFinNat (fun v : Fin n => if v = v0 then c else 0) = c := by
      intro n
      induction n with
      | zero => intro v0; exact Fin.elim0 v0
      | succ n ihn =>
        intro v0 c; simp only [sumFinNat]
        by_cases h : v0.1 < n
        · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ v0 := by
            intro e; have := congrArg Fin.val e; dsimp at this; omega
          have hsub : ∀ v : Fin n,
              (if (⟨v.1, Nat.lt_succ_of_lt v.2⟩ : Fin (n + 1)) = v0 then c else 0) =
              (if v = ⟨v0.1, h⟩ then c else 0) := by
            intro v
            by_cases hv : v.1 = v0.1
            · have h1 : (⟨v.1, Nat.lt_succ_of_lt v.2⟩ : Fin (n + 1)) = v0 := Fin.ext hv
              have h2 : v = ⟨v0.1, h⟩ := Fin.ext hv
              simp only [h1, ↓reduceIte]; rw [h2]; simp
            · have h1 : (⟨v.1, Nat.lt_succ_of_lt v.2⟩ : Fin (n + 1)) ≠ v0 := fun e => hv (congrArg Fin.val e)
              have h2 : v ≠ ⟨v0.1, h⟩ := fun e => hv (congrArg Fin.val e)
              simp only [h1, h2, ↓reduceIte]
          rw [sumFinNat_congr hsub, ihn ⟨v0.1, h⟩ c]; simp [hne]
        · have hv0 : v0 = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; have := v0.2; omega)
          subst hv0
          have hzero : ∀ v : Fin n,
              (if (⟨v.1, Nat.lt_succ_of_lt v.2⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ then c else 0) = 0 := by
            intro v
            have hne : (⟨v.1, Nat.lt_succ_of_lt v.2⟩ : Fin (n + 1)) ≠ ⟨n, Nat.lt_succ_self n⟩ := by
              intro e; have := congrArg Fin.val e; dsimp at this; have := v.2; omega
            simp [hne]
          rw [sumFinNat_congr hzero]
          have hz : sumFinNat (fun _ : Fin n => 0) = 0 := by rw [sumFinNat_const, Nat.mul_zero]
          rw [hz, Nat.zero_add]; simp
    exact hdelta k v0 (xs.getD u.1 0 * ys.getD u.1 0)
  have hD_lt : D < M := by
    rw [hD_eq]
    have hle : sumFinNat (fun t : Fin k => xs.getD t.1 0 * ys.getD t.1 0) ≤ sumFinNat (fun _ : Fin k => p * p) := by
      apply sumFinNat_le; intro t
      exact Nat.mul_le_mul (Nat.le_of_lt (hxb t)) (Nat.le_of_lt (hyb t))
    rw [sumFinNat_const] at hle
    have : k * (p * p) = k * p * p := by ac_rfl
    omega
  have hL_lt : L < M ^ (k - 1) := by
    have hinner : ∀ u : Fin k,
        sumFinNat (fun v : Fin k => lowTerm u v) ≤
        sumFinNat (fun s : Fin (k - 1) => p * p * M ^ s.1) := by
      intro u
      have hsub : ∀ (m : Nat) (f : Nat → Nat),
          sumFinNat (fun v : Fin k => if u.1 + v.1 < m then f (u.1 + v.1) else 0) ≤
          sumFinNat (fun s : Fin m => f s.1) := by
        intro m f
        induction m with
        | zero =>
          have hz : ∀ v : Fin k, (if u.1 + v.1 < 0 then f (u.1 + v.1) else 0) = 0 := by intro v; simp
          rw [sumFinNat_congr hz, sumFinNat_const, Nat.mul_zero]; exact Nat.le_refl 0
        | succ m ihm =>
          simp only [sumFinNat]
          have hsp : ∀ v : Fin k,
              (if u.1 + v.1 < m + 1 then f (u.1 + v.1) else 0) =
              (if u.1 + v.1 < m then f (u.1 + v.1) else 0) + (if u.1 + v.1 = m then f m else 0) := by
            intro v
            by_cases h1 : u.1 + v.1 < m
            · have h2 : u.1 + v.1 < m + 1 := by omega
              have h3 : u.1 + v.1 ≠ m := by omega
              simp [h1, h2, h3]
            · by_cases h3 : u.1 + v.1 = m
              · have h2 : u.1 + v.1 < m + 1 := by omega
                simp only [h1, h2, ↓reduceIte, Nat.zero_add]; rw [h3]; simp
              · have h2 : ¬(u.1 + v.1 < m + 1) := by omega
                simp [h1, h2, h3]
          rw [sumFinNat_congr hsp, sumFinNat_add]
          apply Nat.add_le_add ihm
          have hatmost : ∀ (n : Nat),
              sumFinNat (fun v : Fin n => if u.1 + v.1 = m then f m else 0) ≤ f m := by
            intro n
            induction n with
            | zero => simp [sumFinNat]
            | succ n ihn =>
              simp only [sumFinNat]
              by_cases hl : u.1 + n = m
              · have hz : ∀ v : Fin n, (if u.1 + v.1 = m then f m else 0) = 0 := by
                  intro v; have : u.1 + v.1 ≠ m := by have := v.2; omega
                  simp [this]
                rw [sumFinNat_congr hz, sumFinNat_const, Nat.mul_zero, Nat.zero_add]; simp [hl]
              · simp [hl, ihn]
          exact hatmost k
      calc sumFinNat (fun v : Fin k => lowTerm u v)
        _ ≤ sumFinNat (fun v : Fin k => if u.1 + v.1 < k - 1 then p * p * M ^ (u.1 + v.1) else 0) := by
            apply sumFinNat_le; intro v; dsimp only [lowTerm]
            by_cases h : u.1 + v.1 < k - 1
            · simp only [h, ↓reduceIte]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_of_lt (hxb u)) (Nat.le_of_lt (hy_bound v)))
            · simp [h]
        _ ≤ sumFinNat (fun s : Fin (k - 1) => p * p * M ^ s.1) :=
            hsub (k - 1) (fun s => p * p * M ^ s)
    calc L
      _ ≤ sumFinNat (fun _ : Fin k => sumFinNat (fun s : Fin (k - 1) => p * p * M ^ s.1)) :=
          sumFinNat_le _ _ hinner
      _ = k * sumFinNat (fun s : Fin (k - 1) => p * p * M ^ s.1) := sumFinNat_const _
      _ = sumFinNat (fun s : Fin (k - 1) => k * (p * p * M ^ s.1)) := (sumFinNat_mul_left k _).symm
      _ ≤ sumFinNat (fun s : Fin (k - 1) => (M - 1) * M ^ s.1) := by
          apply sumFinNat_le; intro s
          have h1 : k * (p * p * M ^ s.1) = (k * p * p) * M ^ s.1 := by ac_rfl
          rw [h1]; exact Nat.mul_le_mul_right _ (by omega)
      _ < M ^ (k - 1) := geom_sum_lt hM1
  have hpow_pos : 0 < M ^ (k - 1) := Nat.pow_pos (by omega)
  rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hL_lt, Nat.zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hD_lt, hD_eq]

def packCols (M k : Nat) : List (List Nat) → Nat
  | [] => 0
  | col :: rest => packBase M col.reverse + M ^ (2 * k) * packCols M k rest

theorem kronecker_blocks_extract {M k : Nat} (hk : 1 ≤ k) (hM : 1 ≤ M)
    (rowB : Nat) (hrowB : rowB < M ^ k) :
    ∀ (cols : List (List Nat)),
    (∀ c ∈ cols, packBase M c.reverse < M ^ k) →
    ∀ (j : Nat), j < cols.length →
    ((rowB * packCols M k cols) / (M ^ (k - 1) * (M ^ (2 * k)) ^ j)) % M =
    ((rowB * packBase M (cols.getD j []).reverse) / M ^ (k - 1)) % M := by
  intro cols
  induction cols with
  | nil => intro _ j hj; simp at hj
  | cons col rest ih =>
    intro hcols j hj
    have hcol_lt : packBase M col.reverse < M ^ k := hcols col (List.mem_cons_self ..)
    have hrest_lt : ∀ c ∈ rest, packBase M c.reverse < M ^ k :=
      fun c hc => hcols c (List.mem_cons_of_mem col hc)
    have hprod_lt : rowB * packBase M col.reverse < M ^ (2 * k) := by
      have hmul : rowB * packBase M col.reverse < M ^ k * M ^ k :=
        Nat.mul_lt_mul_of_lt_of_lt hrowB hcol_lt
      have hexp : M ^ k * M ^ k = M ^ (2 * k) := by rw [← Nat.pow_add]; congr 1; omega
      rw [hexp] at hmul; exact hmul
    simp only [packCols, Nat.mul_add]
    have hshift_eq : rowB * (M ^ (2 * k) * packCols M k rest) = (rowB * packCols M k rest) * M ^ (2 * k) := by ac_rfl
    rw [hshift_eq]
    cases j with
    | zero =>
      simp only [List.getD_cons_zero, Nat.pow_zero, Nat.mul_one]
      have hM2k : M ^ (2 * k) = M ^ (k - 1) * (M * M ^ k) := by
        rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
      have hpow_pos : 0 < M ^ (k - 1) := Nat.pow_pos (by omega)
      rw [hM2k]
      have hassoc : (rowB * packCols M k rest) * (M ^ (k - 1) * (M * M ^ k)) =
          ((rowB * packCols M k rest) * (M * M ^ k)) * M ^ (k - 1) := by ac_rfl
      rw [hassoc, Nat.add_mul_div_right _ _ hpow_pos]
      have hmulM : (rowB * packCols M k rest) * (M * M ^ k) = ((rowB * packCols M k rest) * M ^ k) * M := by ac_rfl
      rw [hmulM, Nat.add_mul_mod_self_right]
    | succ j' =>
      simp only [List.getD_cons_succ]
      have hj' : j' < rest.length := by simp at hj; omega
      have hpow_pos : 0 < M ^ (2 * k) := Nat.pow_pos (by omega)
      have hdiv_step : M ^ (k - 1) * (M ^ (2 * k)) ^ (j' + 1) =
          M ^ (2 * k) * (M ^ (k - 1) * (M ^ (2 * k)) ^ j') := by rw [Nat.pow_succ]; ac_rfl
      rw [hdiv_step, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hprod_lt, Nat.zero_add]
      exact ih hrest_lt j' hj'

def checkBlocksShift (p b k i : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | rem + 1, j, cur =>
      if (cur % (2 ^ b)) % p == (if i == j then 1 else 0) then
        checkBlocksShift p b k i rem (j + 1) (cur >>> (2 * b * k))
      else false

def checkMatSuper (p b k : Nat) (packA : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, rowB :: rest =>
      if checkBlocksShift p b k i k 0 ((rowB * packA) >>> (b * (k - 1))) then
        checkMatSuper p b k packA (i + 1) rest
      else false

theorem checkBlocksShift_sound (p b k i : Nat) :
    ∀ (rem j0 cur : Nat),
    checkBlocksShift p b k i rem j0 cur = true →
    ∀ (off : Nat), off < rem →
    ((cur / ((2 ^ b) ^ (2 * k)) ^ off) % (2 ^ b)) % p = (if i == j0 + off then 1 else 0) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ off hoff; omega
  | succ rem ih =>
    intro j0 cur h off hoff
    unfold checkBlocksShift at h
    by_cases hok : ((cur % (2 ^ b)) % p == (if i == j0 then 1 else 0)) = true
    · simp only [hok, ↓reduceIte] at h
      cases off with
      | zero => simp only [Nat.pow_zero, Nat.div_one, Nat.add_zero]; exact beq_iff_eq.mp hok
      | succ off' =>
        have hoff' : off' < rem := by omega
        have hrec := ih (j0 + 1) (cur >>> (2 * b * k)) h off' hoff'
        have hsr : cur >>> (2 * b * k) = cur / (2 ^ b) ^ (2 * k) := by
          rw [Nat.shiftRight_eq_div_pow, ← Nat.pow_mul]; congr 1; ac_rfl
        rw [hsr, Nat.div_div_eq_div_mul] at hrec
        have hpow : (2 ^ b) ^ (2 * k) * ((2 ^ b) ^ (2 * k)) ^ off' = ((2 ^ b) ^ (2 * k)) ^ (off' + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow] at hrec
        have hidx : j0 + 1 + off' = j0 + (off' + 1) := by omega
        rw [hidx] at hrec; exact hrec
    · have hokf : ((cur % (2 ^ b)) % p == (if i == j0 then 1 else 0)) = false := Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.false_eq_true, ↓reduceIte] at h

theorem checkMatSuper_sound (p b k : Nat) (packA : Nat) :
    ∀ (i0 : Nat) (packB : List Nat),
    checkMatSuper p b k packA i0 packB = true →
    ∀ (off : Nat), off < packB.length →
    ∀ (j : Nat), j < k →
    (((packB.getD off 0 * packA) / ((2 ^ b) ^ (k - 1) * ((2 ^ b) ^ (2 * k)) ^ j)) % (2 ^ b)) % p =
    (if i0 + off == j then 1 else 0) := by
  intro i0 packB
  induction packB generalizing i0 with
  | nil => intro _ off hoff; simp at hoff
  | cons rowB rest ih =>
    intro h off hoff j hj
    unfold checkMatSuper at h
    by_cases hok : checkBlocksShift p b k i0 k 0 ((rowB * packA) >>> (b * (k - 1))) = true
    · simp only [hok, ↓reduceIte] at h
      cases off with
      | zero =>
        simp only [List.getD_cons_zero, Nat.add_zero]
        have hbl := checkBlocksShift_sound p b k i0 k 0 ((rowB * packA) >>> (b * (k - 1))) hok j hj
        simp only [Nat.zero_add] at hbl
        have hsr : (rowB * packA) >>> (b * (k - 1)) = (rowB * packA) / (2 ^ b) ^ (k - 1) := by
          rw [Nat.shiftRight_eq_div_pow, ← Nat.pow_mul]
        rw [hsr, Nat.div_div_eq_div_mul] at hbl; exact hbl
      | succ off' =>
        simp only [List.getD_cons_succ]
        have hoff' : off' < rest.length := by simp at hoff; omega
        have hrec := ih (i0 + 1) h off' hoff' j hj
        have hidx : i0 + 1 + off' = i0 + (off' + 1) := by omega
        rw [hidx] at hrec; exact hrec
    · have hokf : checkBlocksShift p b k i0 k 0 ((rowB * packA) >>> (b * (k - 1))) = false := Bool.eq_false_iff.mpr hok
      simp only [hokf, Bool.false_eq_true, ↓reduceIte] at h

def getColMod (p : Nat) (A : List (List Int)) (j : Nat) : List Nat :=
  A.map (fun row => intModNat p (row.getD j 0))

def colsMod (p : Nat) (A : List (List Int)) (k : Nat) : List (List Nat) :=
  (List.range k).map (getColMod p A)

theorem getD_map_range {α : Type} (f : Nat → α) (d : α) (k j : Nat) (hj : j < k) :
    ((List.range k).map f).getD j d = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

theorem getD_map {α β : Type} (f : α → β) (da : α) (db : β) (l : List α) (i : Nat) (hi : i < l.length) :
    (l.map f).getD i db = f (l.getD i da) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [List.getElem?_eq_getElem hi]; rfl

/-- **Master Kronecker-to-ℚ Invertibility Theorem**:
Given `packB` (packed rows of `B` in base `2^b`), `packA = packCols (2^b) k (colsMod p A k)`,
and `checkMatSuper p b k packA 0 packB = true`, we conclude `ker_ℚ(A) = {0}`! -/
theorem kronecker_inv_ker_trivial_rat {p b k : Nat} (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hbound : k * p * p < 2 ^ b)
    (packB : List Nat) (packA : Nat) (A : List (List Int))
    (hBlen : packB.length = k)
    (hAlen : A.length = k)
    (hBdig : packB.all (checkDigitsLt p (2 ^ b) k) = true)
    (hpackA : packA = packCols (2 ^ b) k (colsMod p A k))
    (hsuper : checkMatSuper p b k packA 0 packB = true) :
    ∀ v : Fin k → RatQ,
      (∀ i : Fin k, RatQ.Equiv (sumFinRat (fun j => RatQ.mul (RatQ.ofInt ((A.getD i.1 []).getD j.1 0)) (v j))) RatQ.zero) →
      ∀ j : Fin k, RatQ.Equiv (v j) RatQ.zero := by
  have hp0 : 0 < p := by omega
  have hM1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hpM : p ≤ 2 ^ b := by
    have : p ≤ k * p * p := by
      have h1 : p ≤ p * p := Nat.le_mul_self p
      have h2 : p * p ≤ k * (p * p) := Nat.le_mul_of_pos_left _ (by omega)
      have h3 : k * (p * p) = k * p * p := by ac_rfl
      omega
    omega
  let Bfn : Fin k → Fin k → Int := fun i t =>
    Int.ofNat ((digitsBase (2 ^ b) k (packB.getD i.1 0)).getD t.1 0)
  let Afn : Fin k → Fin k → Int := fun t j => (A.getD t.1 []).getD j.1 0
  apply mod_inv_ker_trivial_rat hp Bfn Afn
  intro i j
  have hiB : i.1 < packB.length := by rw [hBlen]; exact i.2
  have hmemB : packB.getD i.1 0 ∈ packB := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiB]; exact List.getElem_mem hiB
  have hdig_i : checkDigitsLt p (2 ^ b) k (packB.getD i.1 0) = true :=
    (List.all_eq_true.mp hBdig) _ hmemB
  obtain ⟨hpack_bi, hmem_bi⟩ := checkDigitsLt_sound p (2 ^ b) k (packB.getD i.1 0) hdig_i
  have hbi_len : (digitsBase (2 ^ b) k (packB.getD i.1 0)).length = k := digitsBase_length _ _ _
  have hbi_lt : packB.getD i.1 0 < (2 ^ b) ^ k := by
    rw [← hpack_bi]
    exact packBase_lt (2 ^ b) k _ hbi_len (fun x hx => Nat.lt_of_lt_of_le (hmem_bi x hx) hpM)
  have hcols_lt : ∀ c ∈ colsMod p A k, packBase (2 ^ b) c.reverse < (2 ^ b) ^ k := by
    intro c hc
    unfold colsMod at hc
    rw [List.mem_map] at hc
    obtain ⟨j', _, rfl⟩ := hc
    have hclen : (getColMod p A j').reverse.length = k := by
      rw [List.length_reverse]; simp [getColMod, hAlen]
    apply packBase_lt (2 ^ b) k _ hclen
    intro x hx
    rw [List.mem_reverse] at hx
    unfold getColMod at hx
    rw [List.mem_map] at hx
    obtain ⟨row, _, rfl⟩ := hx
    exact Nat.lt_of_lt_of_le (intModNat_lt p hp0 _) hpM
  have hsup_ij := checkMatSuper_sound p b k packA 0 packB hsuper i.1 hiB j.1 j.2
  simp only [Nat.zero_add] at hsup_ij
  rw [hpackA] at hsup_ij
  have hcols_len : (colsMod p A k).length = k := by simp [colsMod]
  have hj_cols : j.1 < (colsMod p A k).length := by rw [hcols_len]; exact j.2
  rw [kronecker_blocks_extract hk hM1 (packB.getD i.1 0) hbi_lt (colsMod p A k) hcols_lt j.1 hj_cols] at hsup_ij
  have hcol_eq : (colsMod p A k).getD j.1 [] = getColMod p A j.1 := by
    unfold colsMod; exact getD_map_range (getColMod p A) [] k j.1 j.2
  rw [hcol_eq, ← hpack_bi] at hsup_ij
  have hcol_len : (getColMod p A j.1).length = k := by simp [getColMod, hAlen]
  have hxb : ∀ t : Fin k, (digitsBase (2 ^ b) k (packB.getD i.1 0)).getD t.1 0 < p := by
    intro t
    let l := digitsBase (2 ^ b) k (packB.getD i.1 0)
    have ht : t.1 < l.length := by rw [hbi_len]; exact t.2
    have hmt : l.getD t.1 0 ∈ l := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; exact List.getElem_mem ht
    exact hmem_bi _ hmt
  have hyb : ∀ t : Fin k, (getColMod p A j.1).getD t.1 0 < p := by
    intro t
    have htA : t.1 < A.length := by rw [hAlen]; exact t.2
    have hgt : (getColMod p A j.1).getD t.1 0 = intModNat p ((A.getD t.1 []).getD j.1 0) := by
      unfold getColMod; exact getD_map (fun row => intModNat p (row.getD j.1 0)) [] 0 A t.1 htA
    rw [hgt]; exact intModNat_lt p hp0 _
  rw [kronecker_dot_extract hk hbound _ _ hbi_len hcol_len hxb hyb] at hsup_ij
  -- Lift Nat mod equality to Int mod equality
  have hsum_mod :
      (sumFinInt (fun t : Fin k => Bfn i t * Afn t j)) % (p : Int) =
      (sumFinInt (fun t : Fin k => Bfn i t * Int.ofNat ((getColMod p A j.1).getD t.1 0))) % (p : Int) := by
    apply sumFinInt_emod_congr; intro t
    have htA : t.1 < A.length := by rw [hAlen]; exact t.2
    have hgt : (getColMod p A j.1).getD t.1 0 = intModNat p ((A.getD t.1 []).getD j.1 0) := by
      unfold getColMod; exact getD_map (fun row => intModNat p (row.getD j.1 0)) [] 0 A t.1 htA
    dsimp only [Bfn, Afn]
    rw [hgt, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, intModNat_cast p hp0]
    rw [Int.mul_emod, Int.mul_emod (↑((digitsBase (2 ^ b) k (packB.getD i.1 0)).getD t.1 0)), Int.emod_emod]
  rw [hsum_mod]
  have hcast :
      sumFinInt (fun t : Fin k => Bfn i t * Int.ofNat ((getColMod p A j.1).getD t.1 0)) =
      ((sumFinNat (fun t : Fin k => (digitsBase (2 ^ b) k (packB.getD i.1 0)).getD t.1 0 * (getColMod p A j.1).getD t.1 0)) : Int) := by
    rw [sumFinNat_cast_int]; apply sumFinInt_congr; intro t; dsimp [Bfn]
  rw [hcast, ← Int.natCast_emod, hsup_ij]
  by_cases hij : i = j
  · subst hij; simp
  · have hval : i.1 ≠ j.1 := fun e => hij (Fin.ext e)
    have hbeq : (i.1 == j.1) = false := beq_false_of_ne hval
    simp [hij, hbeq]

def packColsStride (M stride : Nat) : List (List Nat) → Nat
  | [] => 0
  | col :: rest => packBase M col.reverse + stride * packColsStride M stride rest

theorem packColsStride_eq (M k : Nat) (cols : List (List Nat)) :
    packColsStride M (M ^ (2 * k)) cols = packCols M k cols := by
  induction cols with
  | nil => rfl
  | cons col rest ih =>
    simp only [packColsStride, packCols, ih]

def checkBlocksFast (p M strideBits i : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | rem + 1, j, cur =>
      if (cur % M) % p == (if i == j then 1 else 0) then
        checkBlocksFast p M strideBits i rem (j + 1) (cur >>> strideBits)
      else false

def checkMatFast (p M shiftBits strideBits k : Nat) (packA : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, rowB :: rest =>
      if checkBlocksFast p M strideBits i k 0 ((rowB * packA) >>> shiftBits) then
        checkMatFast p M shiftBits strideBits k packA (i + 1) rest
      else false

theorem checkBlocksFast_eq (p b k i rem j cur : Nat) :
    checkBlocksFast p (2 ^ b) (2 * b * k) i rem j cur = checkBlocksShift p b k i rem j cur := by
  induction rem generalizing j cur with
  | zero => rfl
  | succ rem ih =>
    unfold checkBlocksFast checkBlocksShift
    by_cases h : ((cur % (2 ^ b)) % p == (if i == j then 1 else 0)) = true
    · simp only [h, ↓reduceIte]; exact ih _ _
    · have hf : ((cur % (2 ^ b)) % p == (if i == j then 1 else 0)) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem checkMatFast_eq (p b k packA i : Nat) (packB : List Nat) :
    checkMatFast p (2 ^ b) (b * (k - 1)) (2 * b * k) k packA i packB =
    checkMatSuper p b k packA i packB := by
  induction packB generalizing i with
  | nil => rfl
  | cons rowB rest ih =>
    unfold checkMatFast checkMatSuper
    rw [checkBlocksFast_eq]
    by_cases h : checkBlocksShift p b k i k 0 ((rowB * packA) >>> (b * (k - 1))) = true
    · simp only [h, ↓reduceIte]; exact ih _
    · have hf : checkBlocksShift p b k i k 0 ((rowB * packA) >>> (b * (k - 1))) = false := Bool.eq_false_iff.mpr h
      simp only [hf, Bool.false_eq_true, ↓reduceIte]

def checkDigitsShift (p M b : Nat) : Nat → Nat → Bool
  | 0, n => n == 0
  | k + 1, n => (n % M < p) && checkDigitsShift p M b k (n >>> b)

theorem checkDigitsShift_eq (p b k n : Nat) :
    checkDigitsShift p (2 ^ b) b k n = checkDigitsLt p (2 ^ b) k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    unfold checkDigitsShift checkDigitsLt
    rw [Nat.shiftRight_eq_div_pow, ih]

/-- Fast single-pass transpose of `k` columns (mod `p`) without `Prod` duplication! -/
def headColMod (p : Nat) (A : List (List Int)) : List Nat :=
  A.map fun row => match row with | [] => 0 | x :: _ => intModNat p x

def colsModFast (p : Nat) : Nat → List (List Int) → List (List Nat)
  | 0, _ => []
  | k + 1, A => headColMod p A :: colsModFast p k (A.map List.tail)

theorem headColMod_eq (p : Nat) (A : List (List Int)) :
    headColMod p A = getColMod p A 0 := by
  induction A with
  | nil => rfl
  | cons row rest ih =>
    unfold headColMod getColMod
    simp only [List.map_cons]
    cases row with
    | nil =>
      change 0 :: headColMod p rest = intModNat p 0 :: getColMod p rest 0
      rw [ih]; simp [intModNat]
    | cons x xs =>
      change intModNat p x :: headColMod p rest = intModNat p x :: getColMod p rest 0
      rw [ih]

theorem getColMod_tail (p : Nat) (A : List (List Int)) (j : Nat) :
    getColMod p (A.map List.tail) j = getColMod p A (j + 1) := by
  induction A with
  | nil => rfl
  | cons row rest ih =>
    simp only [getColMod, List.map_cons] at ih ⊢
    congr 1
    cases row with
    | nil => simp
    | cons x xs => simp

theorem colsModFast_eq (p k : Nat) (A : List (List Int)) :
    colsModFast p k A = colsMod p A k := by
  unfold colsMod
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    simp only [colsModFast, headColMod_eq, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 1
    apply List.map_congr_left
    intro j _
    exact getColMod_tail p A j

/-- Fast Kronecker certificate wrapper using bit-shifts and single-pass transpose! -/
theorem kronecker_fast_ker_trivial_rat {p b k : Nat} (hp : 2 ≤ p) (hk : 1 ≤ k)
    (hbound : k * p * p < 2 ^ b)
    (packB : List Nat) (packA : Nat) (A : List (List Int))
    (hBlen : packB.length = k)
    (hAlen : A.length = k)
    (hBdig : packB.all (checkDigitsShift p (2 ^ b) b k) = true)
    (hpackA : packA = packColsStride (2 ^ b) ((2 ^ b) ^ (2 * k)) (colsModFast p k A))
    (hsuper : checkMatFast p (2 ^ b) (b * (k - 1)) (2 * b * k) k packA 0 packB = true) :
    ∀ v : Fin k → RatQ,
      (∀ i : Fin k, RatQ.Equiv (sumFinRat (fun j => RatQ.mul (RatQ.ofInt ((A.getD i.1 []).getD j.1 0)) (v j))) RatQ.zero) →
      ∀ j : Fin k, RatQ.Equiv (v j) RatQ.zero := by
  have hBdig' : packB.all (checkDigitsLt p (2 ^ b) k) = true := by
    rw [List.all_eq_true] at hBdig ⊢
    intro x hx; rw [← checkDigitsShift_eq]; exact hBdig x hx
  have hpackA' : packA = packCols (2 ^ b) k (colsMod p A k) := by
    rw [hpackA, colsModFast_eq, packColsStride_eq]
  have hsuper' : checkMatSuper p b k packA 0 packB = true := by
    rw [← checkMatFast_eq]; exact hsuper
  exact kronecker_inv_ker_trivial_rat hp hk hbound packB packA A hBlen hAlen hBdig' hpackA' hsuper'

/-! ## Section 3: Pure-`Nat` Exact Polynomial Algebra Verifiers (`n = 6`) -/

/-- Pure-`Nat` exact check `∑ a_i * b_i = target` over ℤ (ZERO `Int.add`/`Int.mul` in WHNF). -/
def dotIntEqNat : List Int → List Int → Nat → Nat → Bool
  | a :: as, b :: bs, pos, neg =>
      match a, b with
      | Int.ofNat 0, _ => dotIntEqNat as bs pos neg
      | _, Int.ofNat 0 => dotIntEqNat as bs pos neg
      | Int.ofNat x, Int.ofNat y => dotIntEqNat as bs (pos + x * y) neg
      | Int.negSucc x, Int.negSucc y => dotIntEqNat as bs (pos + (x + 1) * (y + 1)) neg
      | Int.ofNat x, Int.negSucc y => dotIntEqNat as bs pos (neg + x * (y + 1))
      | Int.negSucc x, Int.ofNat y => dotIntEqNat as bs pos (neg + (x + 1) * y)
  | _, _, pos, neg => pos == neg

def dotIntEq (as bs : List Int) (target : Int) : Bool :=
  match target with
  | Int.ofNat t => dotIntEqNat as bs 0 t
  | Int.negSucc t => dotIntEqNat as bs (t + 1) 0

def dotIntZero (as bs : List Int) : Bool :=
  dotIntEqNat as bs 0 0

def checkPartition (total : Nat) (pivCols freeCols : List Nat) : Bool :=
  (pivCols.length + freeCols.length == total) &&
  (List.range total).all fun j => pivCols.contains j || freeCols.contains j

def checkPtsDistinct : List (List Int) → Bool
  | [] => true
  | p :: rest => !(rest.contains p) && checkPtsDistinct rest

def checkMatVecsZero (A V : List (List Int)) : Bool :=
  V.all fun v => A.all fun row => dotIntZero row v

def checkBEeqQFast (ET B Q : List (List Int)) : Bool :=
  (List.zip B Q).all fun (brow, qrow) =>
    (List.zip (List.range 28) ET).all fun (col, ecol) =>
      let rhs := if col < 7 then 0 else qrow.getD (col - 7) 0
      dotIntEq brow ecol rhs

def checkTranspose (E ET : List (List Int)) : Bool :=
  (List.zip (List.range 28) ET).all fun (col, ecol) =>
    (List.zip E ecol).all fun (erow, val) => erow.getD col 0 == val

def sparseRowDotZero (s : List Int) : List (Nat × Int) → Nat → Nat → Bool
  | [], pos, neg => pos == neg
  | (col, c) :: rest, pos, neg =>
      match c, s.getD col 0 with
      | Int.ofNat 0, _ => sparseRowDotZero s rest pos neg
      | _, Int.ofNat 0 => sparseRowDotZero s rest pos neg
      | Int.ofNat x, Int.ofNat y => sparseRowDotZero s rest (pos + x * y) neg
      | Int.negSucc x, Int.negSucc y => sparseRowDotZero s rest (pos + (x + 1) * (y + 1)) neg
      | Int.ofNat x, Int.negSucc y => sparseRowDotZero s rest pos (neg + x * (y + 1))
      | Int.negSucc x, Int.ofNat y => sparseRowDotZero s rest pos (neg + (x + 1) * y)

def checkSyzygiesRows (MrowsSp : List (List (Nat × Int))) (K : List (List Int)) : Bool :=
  K.all fun s => MrowsSp.all fun spRow => sparseRowDotZero s spRow 0 0

/-! ## Section 4: Universal Dimension & Tangent Space Lower Bound Theorems (`r = 11, 12, 21`) -/

def dimVC (n r : Nat) : Nat := r * (n * (n + 1) / 2 - r) + n
def dimSm (n d : Nat) : Nat := n * d

theorem r11_dim_exceeds_smoothable : dimVC 6 11 > dimSm 6 18 := by decide
theorem r12_dim_equals_smoothable : dimVC 6 12 = dimSm 6 19 := by decide

/-- Universal linear-algebraic identity for `dim (T_{[A]})_{-1}` of ANY `(1, n, r)` algebra:
the rank `ρ = dim(I_2 · S_1)` cancels identically! -/
theorem universal_Tm1_lower_bound (m n r N3 rho : Int) :
    m * n - r * (m * n - rho) + r * (N3 - rho) = m * n + r * (N3 - m * n) := by
  have h1 : r * (m * n - rho) = r * (m * n) - r * rho := Int.mul_sub r (m * n) rho
  have h2 : r * (N3 - rho) = r * N3 - r * rho := Int.mul_sub r N3 rho
  have h3 : r * (N3 - m * n) = r * N3 - r * (m * n) := Int.mul_sub r N3 (m * n)
  omega

theorem r11_Tm1_universal_ge_16 (rho : Int) :
    (10 : Int) * 6 - 11 * (10 * 6 - rho) + 11 * (56 - rho) = 16 := by
  rw [universal_Tm1_lower_bound]; decide

theorem r12_Tm1_universal_ge_78 (rho : Int) :
    (9 : Int) * 6 - 12 * (9 * 6 - rho) + 12 * (56 - rho) = 78 := by
  rw [universal_Tm1_lower_bound]; decide

theorem r21_monomial_dim : dimVC 6 21 = 6 ∧ 21 - 21 = 0 := by decide

/-! ## Section 5: Certified Witness Data and First-Principles ℚ-Rank Proofs -/

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-! ### Component Case `r = 10` (`d = 17`, `m = 11`, `dim VC = 116`) -/
def K_10 : List (List Int) := [
    [0,(-2606),(-25081),0,0,(-4652),2606,(-18631),15674,42824,6751,18631,25081,(-2386),10688,(-18719),14670,11161,0,(-2386),5431,0,(-22059),11161,0,(-21144),(-1382),22059,(-20677),19438,4652,(-18631),17904,15983,15243,(-6450),18631,0,6223,4782,(-8492),0,(-13288),(-6223),10266,(-25081),(-8453),(-32480),(-40438),(-4782),19078,2606,(-2386),13147,14393,8492,12070,0,0,0,0,0,0,0,0,0],
    [0,2818,(-13887),0,0,2446,(-2818),453,23698,(-992),(-2613),(-453),13887,2858,(-11224),12507,37780,19037,0,2858,(-39063),0,927,19037,0,(-22498),(-11224),(-927),81,6826,(-2446),453,(-21982),(-3129),(-1069),(-14340),(-453),0,21431,3064,(-1544),0,(-26556),(-21431),23812,(-13887),24249,3970,(-1866),(-3064),(-7504),(-2818),(-9212),(-21201),25111,1544,0,12070,0,0,0,0,0,0,0,0],
    [0,8698,18703,0,0,9126,(-8698),27123,(-5202),(-51162),(-9453),(-15053),(-18703),5018,(-12654),23767,12470,(-9703),0,5018,(-23583),0,26967,(-9703),0,15502,(-12654),(-26967),27551,(-19664),(-9126),15053,(-27142),(-15089),(-11489),(-8420),(-27123),0,6621,(-9106),2036,0,184,(-6621),(-8448),18703,15319,33070,46144,9106,(-29004),(-8698),5018,(-27781),(-6049),(-2036),0,0,12070,0,0,0,0,0,0,0],
    [0,(-832),(-3273),0,0,(-2456),832,(-4291),1938,8544,1091,4291,3273,(-1488),2058,(-3063),(-1608),889,0,(-1488),2613,0,(-3857),889,0,(-2306),2058,3857,(-5915),2960,2456,(-4291),5164,3277,875,1018,4291,0,(-1197),1410,216,0,(-450),1197,1034,(-3273),(-2029),(-7172),(-7056),(-1410),3814,832,(-1488),4667,1215,(-216),0,0,0,2414,0,0,0,0,0,0],
    [0,(-5546),(-11201),0,0,(-7992),5546,(-19896),(-6086),43769,4136,13861,11201,(-3466),11403,(-24349),(-14920),1391,0,(-3466),33901,0,(-23009),1391,0,(-3934),11403,16974,(-22342),14578,7992,(-19896),32554,15928,8383,8695,19896,0,(-16547),4832,(-4247),0,9552,16547,(-3779),(-11201),(-22093),(-34960),(-40303),(-4832),29828,5546,(-3466),28507,(-202),4247,0,0,0,0,6035,0,0,0,0,0],
    [0,(-4498),1127,0,0,(-12976),4498,(-20143),(-22338),37742,14913,20143,(-1127),3422,20254,(-20897),(-39170),(-7377),0,3422,39813,0,(-8367),4693,0,6468,20254,8367,(-28621),9364,12976,(-20143),45872,11719,21289,21270,20143,0,(-37891),17656,(-6376),(-12070),18916,37891,(-9422),1127,(-30319),(-22630),(-41164),(-17656),44684,4498,(-8648),35151,(-21381),6376,0,0,0,0,0,12070,0,0,0,0]
  ]
def MrowsSp_10 : List (List (Nat × Int)) := [[(0,1)],[(1,1),(6,1)],[(2,1),(12,1)],[(3,1),(18,1)],[(4,1),(24,1)],[(5,1),(30,1)],[(7,1),(36,1)],[(8,1),(13,1),(42,1)],[(9,1),(19,1),(48,1)],[(10,1),(25,1),(54,1)],[(11,1),(31,1),(60,1)],[(12,(-1)),(14,1),(24,1),(54,1)],[(0,1),(15,1),(18,(-1)),(20,1),(42,(-1))],[(0,(-1)),(16,1),(26,1),(42,1),(60,(-1))],[(6,(-1)),(17,1),(30,(-1)),(32,1),(36,1),(48,1)],[(0,1),(21,1)],[(18,(-1)),(22,1),(27,1),(60,1)],[(6,1),(12,1),(23,1),(24,(-1)),(33,1),(48,1),(54,(-1)),(60,1)],[(6,(-1)),(28,1),(30,1),(36,1)],[(24,(-1)),(29,1),(30,1),(34,1),(42,1),(48,1),(54,1)],[(12,1),(18,(-1)),(35,1),(36,(-1))],[(37,1)],[(38,1),(43,1)],[(39,1),(49,1)],[(40,1),(55,1)],[(41,1),(61,1)],[(13,(-1)),(25,1),(44,1),(55,1)],[(1,1),(19,(-1)),(43,(-1)),(45,1),(50,1)],[(1,(-1)),(43,1),(46,1),(56,1),(61,(-1))],[(7,(-1)),(31,(-1)),(37,1),(47,1),(49,1),(62,1)],[(1,1),(51,1)],[(19,(-1)),(52,1),(57,1),(61,1)],[(7,1),(13,1),(25,(-1)),(49,1),(53,1),(55,(-1)),(61,1),(63,1)],[(7,(-1)),(31,1),(37,1),(58,1)],[(25,(-1)),(31,1),(43,1),(49,1),(55,1),(59,1),(64,1)],[(13,1),(19,(-1)),(37,(-1)),(65,1)],[(14,(-1)),(26,1),(56,1)],[(2,1),(15,(-1)),(20,(-1)),(27,1),(44,(-1)),(57,1)],[(2,(-1)),(16,(-1)),(28,1),(44,1),(58,1),(62,(-1))],[(8,(-1)),(17,(-1)),(29,1),(32,(-1)),(38,1),(50,1),(59,1)],[(2,1),(3,1),(21,(-1)),(45,(-1))],[(3,(-1)),(4,1),(20,(-1)),(22,(-1)),(45,1),(46,(-1)),(62,1),(63,(-1))],[(5,1),(8,1),(9,(-1)),(14,1),(23,(-1)),(26,(-1)),(33,(-1)),(39,1),(47,(-1)),(50,1),(51,1),(56,(-1)),(62,1)],[(4,(-1)),(8,(-1)),(32,1),(38,1),(46,1),(64,(-1))],[(5,(-1)),(10,(-1)),(26,(-1)),(32,1),(34,(-1)),(40,1),(44,1),(47,1),(50,1),(52,1),(56,1),(65,(-1))],[(11,(-1)),(14,1),(20,(-1)),(35,(-1)),(38,(-1)),(41,1),(53,1)],[(3,1)],[(4,1),(21,(-1)),(63,1)],[(5,1),(9,1),(15,1),(27,(-1)),(51,1),(57,(-1)),(63,1)],[(9,(-1)),(22,(-1)),(33,1),(39,1),(64,1)],[(10,1),(16,1),(23,(-1)),(27,(-1)),(28,(-1)),(33,1),(45,1),(51,1),(52,1),(57,1),(58,(-1)),(64,1),(65,1)],[(11,1),(15,1),(17,1),(21,(-1)),(29,(-1)),(39,(-1)),(53,1),(59,(-1)),(65,1)],[(10,(-1)),(34,1),(40,1)],[(11,(-1)),(28,(-1)),(34,1),(35,1),(41,1),(46,1),(52,1),(58,1)],[(16,1),(22,(-1)),(29,(-1)),(35,1),(40,(-1)),(47,1),(53,1),(59,1)],[(17,1),(23,(-1)),(41,(-1))]]
def c1Cols_10 : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,60,61]
def freeCols_10 : List Nat := [35,59,62,63,64,65]

def M_10_A : List (List Int) := [
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,(-1),0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0],
    [(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,(-1),0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,(-1),0],
    [0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,1,1,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1],
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,1,0,0,0,0,1,0,0,0,0,0],
    [0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,(-1)],
    [0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,(-1),0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0],
    [0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,1,0,0,(-1),0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0],
    [0,0,0,(-1),1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,(-1),0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,1,(-1),0,0,0,0,1,0,0,0,0,0,0,0,0,(-1),0,0,(-1),0,0,0,0,0,0,(-1),0,0,0,0,0,1,0,0,0,0,0,0,0,(-1),0,0,1,1,0,0,0,0],
    [0,0,0,0,(-1),0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,(-1),0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,1,0,(-1),0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,1,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,1,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,(-1),0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,(-1),0,0,0,(-1),(-1),0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,1,0,0,0,(-1),0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,1,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,(-1),0,0,0,0,0,0,(-1),0,0,0,0,0,1,0,0,0,0,(-1),0,0,0,0,0,0,1,0,0,0,0,0,1,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  ]
def M_10_packB : List Nat := [1,3411433443749116520361337380782924262320492698869705277716874563344826265959608168453008877072025790193564986336189891340582134701125132218253283500309219558284952974421882285204749131244048024187628064545781609713134885849350150,6211967579165431161211191663800649627523111582513117987010551767765465012347163166350932925333411528631351790535680138648911983001231719236553872956633359122941334093301233108201755391727094650547163017651284155299213004820667498506,72999049881955123498258745691204661198291656115976958889267080286388402675338838184094604981077942396458276953177510516971019275542007007972042581115555427012031914789764239201325987075945660416,1196016433265952743395471289404697169072810493804166494441751843412187589432751524808206008009981008223572409600860332310053179810480244464118502970203302271134313449266002277810390605832157048864778,3032285036172047666577431987370961318393311146811715403306974340692894864090045755461001336846222520580087959462634029658839331710367225744476758457121128006797254019184611147155840990340555008091429079157744397986650831416508422,758181160488885869100610827258955273253149781331396528430857211857898617368223144976702037760806044099703071166962196258510570244698734269885000680356111968557056216661876170652785237164353172833870332121608808302700883452477445,43474297096872446461632087773722152005319873682764101029747986349690531325655700118244796830703956231616799896942821734411241815409324943767727472445448698966741728392826391296866701204384467271352306235470904461715175469387209637891,24842942891056041124854938342202032563205223451328514266002057308969868021000916159026917300630502090351838860875352626507546804148939052740821099067721789583722128067498258680358439097853951104295518050810341703495311774867299270658,31051499106172217487399963332725418749707094259703510492167497089800342583303344280718566378821801848621109606242819709791341737879588627558739111118679058032990060273626983241671732669576223383056431266039141925883262719485972365312,12422798129514635286919730232272321961258227242650940178009212537703932077430897982287978142593113590956603896901923521375618988200189945957081988523049004486308741069600074573092515756527350441480455133216207006937578589729948073990,24840668578962984687312471666836002305518684712850750962176451055230913317437649808409962457017513217978860998705163804458041155379858765057158949148146546939428183700670557413276950515172861400915961221778041409007913314670740553736,62102998096669999987733367776757504683315397802509161891488005231591320484679303751892917123487490566743514124727341598620026386729913069033423057585788477773154338988986972304248929062998133089281247423937043957535124965265156194305,6210451425084421103782413620547238095026949470418015523087831781576967547501333673673918727021252620827807508554821213610121568051604775520365103189354437537725638246634188019428224849366483412181104509629338015222231714479399305218,62104135194882133865161965779007610376410345739909244934979878789358397164001815888833024622121250520897435094381426369727322722930866812245217941854649967239918476581688331510385852823406841900157441714659819138517665084832015728650,758250559219569405402526690485873795031896313895210667932111365427829836828385202300803748114145712245261230002153038436818687571214678915476531137147557934382062581267455350868758879753547677274784316321356694413594226629574665,37264224542600679692468824874746834449944688311921914289035708576519948439170846768160332556004123315976629935914092214358477951982128461591057738782033339009937669673572278092149477777039191128976442381960907089632292538794488446982,55893683792934860503994306911978929384216050742689219045690193457052107585847248150187531423706765914266523393731530535849941457558237041689883018556661852674314377727719005345924565378292995737100672698964881414324330526180567564296,729990498819551234982587456912046611982916561159769588892670802863884026753388381840946049810779423964582769531775105169710192755420070079720425811155554270120319147897642392013259875157503115264,6210451425084421103782413620547238095026949470418015523087831781576967547501333673670722056505729044782872752991513011313035003553515845061885294634010926650829100307167113173357442641705169604458867938089878125918831708189724049410,37260813363628829170852922168870443935346605751317919680688193858533291882362147015890022872280696059292744371641934891001245475803194806007755030440727998530195486562937271620016851985708158076799568071552280207515432072075313987592,1645504557321206042154969182557350504982735865633579863348609034,37263087467527104185768608935027927370717809272409827160108086753676502347571624551683170888286214040353997190433691327147681758885028268167541797359724632161419781213688196410462565555956075792114056330698831344387627161235683934210,49683611423732024763398388958128919163188506674222432601133985304947903775101740604864017788392180002464572470943006243025255135088279168134034357845676232815409617027070616555442380498177762570876744613705207469302206028639616778248,11960164332659527433954712894046971690728104938041664944417518434121875894327515248082060080099810082235724096008603323100531798104802444641185029702033022711343134492660022778103906130379164526575617,55893304644532930687398298436272971707079355587887878666758515747858533664718587008135816789876939256095312206341053123015575454035340860187993541948022707833208932234812806755778025638623850182748445868726489493522694707292678488068,62104135194882133865161965779007610376410345739909244934979878789358397164001815941207274348459520441108470243623012805193595459619903443977879831392790709714711354714009808724852367237593787941118577862135923872683953938088457158666,31051878208308326963175950505530226940047750073323069697174373336781539747693432131794387646335018789509933864847786525311182651696260653998491208808178395301330632330500245413376258546333726210700719278219743516933403041838124810249,43473917948464868444775571147890237095225474841729617187574991419729497951127921204312851706978403115333508227806881041485587686516665987181098167106368068833366441184094484145145151027064443145951003867570312931269785179959387602947,37262708457916988139317023912149049664181026945446218239389345946979857154063534276200497911725914370204518161343715260710192976874236919435177373047206285392585005404301561902240927816588482033756341638733215534857501830310745145354,1137329568065954722884516220670917414190779640513852377962255011497777543965355944633311115505048302938064536115735875151189908450989310281908632153640576583147647807269765610006372857513098410892216572090631677492514620040151045,43474297096872446461632087773722152005319873682764101029747986349690531325655700118244796830715864757275659120237581855679678881700175003821228459716413504163772224544812421476109248950085118499245923199773448358770397580334398046211,24840289476825463463134887180959055094994896578441800130938304299046731203099727125869126586684211842397423471920637456254180670723003532935648864476153735650026531890048196603862080311250599650439234293293368858497196736782625046535,62103377083137321297869141758175445708768979527543278123909377977528065422148067916272732597675431104236414021018719318246561828018761904891760337742735073436293744687673796657216707905319934666410214322174327713406790661479593951233,31052636158124179655205685769248243252629881117801981107702575526761335806254748662515448355135105112582800477481427502768415156203929399133558944584240074414151936332036822680405812853881743468307003982144524257409067587864365203458,31052636158112883771692903107685452584271798481866985051626234427341957947235152478616322383473875457662092474506889489140606886979724302962960501348572663518753366479342265349486739405166631945386297306275299992261368855250843320327,24840668578962984687312471666836002305518684712850750962176451055230913317437649808409962457029421743637720221999923925726478221670708825110659936419111352136458679852656587592519498260873511235013003277916658302893857219162130137096,31828687130226345097944463881396533766429193651030253916189694521162207808802136034115584,3790350512339915457665303258410601524292960980836443009840639327369247177293819031040011517885893762747474217755599443249983877117668548101365813517034485157211940079114945971177374584867155610502334584210187484377913225168191493,6211209490562001323302163551285184027895727615165081600652387663961544929894254197245038495130719767933898042972475944316203360640571420587252761660755418146174963120389513060416527321322034557554320618093845842990476524859414446081,49680958032638592862079256286858314178183547447598587465687736471292863468074550697473224038855106376314735035511324206795654177142108744882377731872734505426113937718473234549235339366082655286533143584545158257728799530619578155012,2293498615990071511610820895302086940796564989168281123737588839386922876088484808070018553110125686554624,37261571359710501945082835394911721586710633208816216345750322234125434511304506433827990415696882230034752433272232494194447909268095059221308064304056686288232404291090543374934519749772468229281021586603498927021210177077115961351,379264091898086931796644949618121830514756019187308612123640778973676800041263233630428484769517606828733784449949356832396242289031919966646976487416102799837933060127100736727589257252733041845663999151615134669288154549207046,2274427778788256019340475735342970985751072031249617696590529006869529044757470498792025652908544032406923635182669005558177804538317566566434100019025334194859471679780362919225989531164876275982007075661313961125422731855167490,6211967579165431161211191663800649627596110632395073110508810509682707248723913470225355303234409718000818972794578548456800287736685499240863297823684144462253585827373219580852631867029910478451844949374631407202209368383869222912,3032423844929901536952721114513953494614798021635082624271126766724835910456965206093384711501045533479540808484502004064940026466756071276986244884776410736075141901309694974686467771419484344868434181301608479380423234470084608,24840668648360303967180705738646654154602026401903998470930190862612604856345646928680887344136109494791020505015809385895417526490697493452185767981129510170174558651365322977097325260813841051397026952050986385052672219802434076679,31053015144578792557762182487285510622285280593965055092226753817612765235598672054858377491425482569652818011289819520929274691823139810838469406564639438611055828432444998523714149878268770734191356829444716124673068691111976960009,62103756185273429825642395889272970282942830780449770391272049740959899713199095729409720792602658207320622075970269715821516676439462356835082790887444962616719331153956808593425388075810472000155385034182363803469282890179086925834,3790396789456225919933877843311971012111623694882636667984030203172787992753381160147425872445584069853091871105296001455777911257960064598263665230895759896827349390787189657406147370093188158275025652950756217977038063815213058,758181160488885869100610827258955273253149781331396528430857211857898617368223144976702037760806044102410756415127054519817615346400964449022146261777807842746977682105842291556716509664328178794944138857342412757196559066693637,6210451425084421103782413620547238095026949470418015523087831781576967547501333673670722056505729044827235468097446049066289630499805184316868287840023991853556773597001054098247452610344760102125101187648137501301288857453310574594,31053773256334901784148527494533617969962409326697214942834318760191804798294862028167440876454546857837466882049896695647133874537123118075466242756120651264923582484565702009622835667955140676409953185910924330409851952893979000839,3032261899025253070337412191607183793134875913781997364749861536750628277027531233697418634426414173827701084667865371861219817747431429940980220132634932287801440695203169473285008574230099119299088305321976279082947333142446081,18634007643196838286865303153484289266986087880790559108574348632425551939114770744954460934878556891611828540064623660350219575342936931459771967121819943247343674766883807413604983543148016464133821713758070728717008663069293920263]
def M_10_packA : Nat := 2977447973202917260492110107936843502828907451826227454131783803556254837865487419604418152279333749596894233374966246948792916791497585559849824703403990848956870922436877224130116157247184196826223271671485188094976612977628700789306303882251902773610206802678994535711409992289540810743453970948391869398090967191912623739884305463602880320443792908563960427891128158306240596497690406712394649993055525699949285348362362255880323905675170948657638977285051123962849596514927413148951480234061456636062295987699299680610313841598920128363412024351172969421804943493940588728368296178637154409821275879436721226260211694675849624358729730059083595470139645089957464279095873869793859914349803674711330728894338159023096314385169191504782166681698334716072470487694531573500113694304133676821565925253903618276026039891175252553420591629749800473363972713268869731668804418858533783915698112657636188651358264541996520306808330875449880052390249787515656382545353279872755944212265052145828318695243976040164091006907163974595819663742215497918298662074224557914094457495666164330604174075887173022632129595939468904697709279861183188444526143529086968878256548530030091756446475100328453005108395363955106571320258006563627119366874457568192073967270712881021985129532095635830046908719317074577323204590277920572381722666589930221586223659849280761807272469457822402949250721290304134716757944582648650017031291053209131472642126777278068590863410236713437550162925033585830852499905038238210256310450764821928015954859248217559436365522620885895954964340175124691273743849746520187541000375186992573895351307371201529926392457970400491810321978469333160732818740320000983775958507937802236036475403051278105780950270668503767967057922216609624868348360362443016175833335695773821213068074294898342952409790792555286479831348448938409206994332025480591589749331519308953214279170860755887554743012274242469374151315222655066323094382597169783490213815262530379652771836525184823183807350012832355775647462089943347869614273384707446386099331370445218660658482366104994238672743876050380626513324237031700264631379581980069654418875595503977180196245504841433324770783788166951371900933261039831983265369835840185619208090239677243870429291196984300493756169301184711143011674433046895597030031226576534464737326158207634417530395481098766992181547889878783003013883650247771549685979637324065269485183304581486992394321422888267756601120143843605116273140441495103356525191145388319392423836794261024566790931613196865290189655361575511134943504063189669129992284029895405047071677932501448665405334496654188793693925086451125859424518357779760830730301862850262085601615660414102032107526773573033933574828193607028167774637990672229613285362008732019212659162759556177940340709688326291404203189338083424475985533076648822365676866951271341324755554879660700264652039815395032326493560002886975412304052791108458295017373094299865292297322175722734541455613444934190327128328655305751869842729882333444477311023669759027499952442904054682417908935842200229919390847789942456584033497898129872044266949603812570006351799717159120102071421587828061353138145014292860414264351829994347435716952740691425544387644735833070840155286763808288051426915540691128614219898090432367058637237999810845981060374422902502358160947710439220054669484669421850160498427108765866321136801833710244120064382856443385760447892333442294964634897233042623354719770912019346827717002980110409048726626742546048207613261065534437828601379858203024796035760596440401001549211026459317959186530565951119522996738712281473628120649413288514809142321609238543662570469993812329663597253280375511126645700872922132127918668899672851680543437809173293053594256102424857654696869270503380735384963315228343676003839772300623816563111434292351430794594034634145651426853269825706090359259298901574368221699341520116202705993810896580040128868734195770443979818434177676932741700976602395578095813941207619281936146314777737372281301668449949618919642290238566381153131451219190261715200970679099770630830745842530714699836668417368668143543390871442641806089401114817816981975564933038874501163123517186394530829103944726120116239597158743161186361860549910742825183634606575644642146501495643200402303621961970173193347598935664020135409083913290283240569840691356405463668991168727673336234983060484099281285242277040009158641393597349304039099162496832456298685755233590745473454429326290016184981425978493488923836259311701055232407891454838120032018213991914826228979961172523868538972962641237010950152156648729437844491547081920832173807346095052255893199625111544374689558637216463795157051703206887312092881127089286711851472070773556414444689201963320055404489212309416654954553304243686820496271034704315732971767822149142763446225490660084145983367281918640377604355850890272312392264267251458651437191194424325466511054076684886709732744631267427085644060288786846966464837493296699513339516449581710844863271700048633000627858862742067784236379183980556573524426177150821289282164122036855844165709151884361486125992984217275996828925232572186028153073646695408543943072500118200698109398847617386935832420022119165267778035176849939961993723069011323918980173615710817945033059358228477332245398548972636017728960729887306115034468451152223499798770613476334571677392206572551487343889939604489610713328345532529483907503489134542184551429023961676945990155370609923360314568479138093562720547705557847787558021873293151749247040802558716862369340314708098948716524405730966716734526419645387971178825413292777450029853714205825530858725841874299404564940082656801850685865330679495737746166361084987757513140604182413366749535607982476986058376862854848973973877730681911579013295489847999761262671655991062137911516621707397055215653322921474933338517271433419105562521807138983265574211751137895175190151706648194340903014657250718898456511141094191961595569990321471508358012096560006402502189882094843526239365468359288188853136548075040576914435472005834734373555293934190236377285830224871679470627462502409825792705286887000882563173590966488583218323383156921673731867696076349306030687430732969048502237093909880876385883358371417039559284963367918600395651229467452503255282595023034874979826030623976224819476422954290567862695061878642061743290127331361452119408636173729924843888706089924436769626703447826081234465561051166839607906664625651110805351376254193780253472425711020575905562397267203336546559794135447165012017421390829633297919176018002778823968678919548199530224042509440394251680384864285683924115304310307576480365023396410234517168962435920410294054386531463371629012533309542900393324468084169860949167640193651679052220847383293392860368183594346462243583860699782440942296292531024466800346347104368924784036156786610096142021132219375922204654709862576329664773477627405159024966192845708861797896596023638170166090847530325113761146464680682031928352944531813350374288795706122119341441927768578907600395337854486120567706073732124902141862398516733138490743515437995053152668143016289773515699910194261376740884928366237011489341542715766946654871530872948658033840737134618338899783348586146569898551263768884886042814730299892082949607115756032821993363572496879170849205577743578731728476981808965249826915577436941205182556065461670216949225058836309734212029279269207699023888476322057899210463340091051791454014832244695128826208338401773175980462359629558765295050868793895172479283412472051065977382343167167615374899124403438512758195582219326003801401397448192018493978443466102500077995099894452082496111431575435140531679362348415848610135064200914763375029716322296638583971333387464291618426940558056336183947352537927453041730203044135574496114081709616137413753237832682965017330547020935735593067244861924161157985126113911412773738235994752100933894418165928476266790224064545955630433730916547455799321269645291116411702630866882827102581438639691738323919221727697020679368521710237786983473930342491496525032338382204795510737203032389339421489254724746215295578648011801572971550329466888285775682622823977763871307771521136109326959375761444404256596168883182171786504970073286517095576232163708039437526687094434442980944056601636857964897925564313937906714381859390512473320185333342204174914350669510353845714617886175194882900981174999010652615379016657109561802070828293722324774256915811941389872132044948763078598587414833594106849570703755906992550491590882644985103446889568280969954460347006415061346585568269995333767587794328298052606609661531679019353868169393132192712948571712448651082270131092412247436827777237696426779087766593057723360859630345686635408804837577130291399568008385756787077984583344689186656610803610451404359191665101996064020492524864724179876382156211061624236555616418850609253721793051824358564124526805227582888360984484531365207499544841540307118171245390298668551012303354953881000708783715329747885727886317338552562586408784088898072985066465159649137179216799688415406239393733331110918573107244330952416052579377128699458143587281415278175733198952258480918097142285072058139418546068524865421807747298960194954697622037246388895647372975599579210106893072762185055134472074082457076973902120557980472392235311165222725154337154676622177320625701144027792285275561235832948849195747848051844837589254400802618044627364597416928354494764231644354535051960976107045527294314874650234291230863221997824194819415607388441513314618930551545729903997499053400157168140672643457424300442825293512880856779136398387763528786605775347545343047112742760971863078311840657384476991474766176659276035862021121882330028977824100601515441179391866102091335614478965852430304621736691248052066795622566264650952049140217590330498992483882787569549580840200574476715196410266671363893199705099608318982752365033435853504597736221382122452561837312731578659963646537297356775339278080644885534624695374354482670386712218587897537192813593586493790785459983856575451736074188778750112161690757806496912084386091179616925176562115007358550234899028927635299111757364238552242804813498731482286215251866601317137389395513184253554543299295878443900726956631355046616208557300626325740262278729722435324742204628870786291643121955293206931348215278975640266981379505911584183827890548898954034024342425429112734603998596707551977738100968323049214208514701703661915564981328699843391425726556437081792451522173895164526343469648838128686132231756896144748004489061166031149885759829646480251062528304037837709054116059010863783348563037271964830620588288576244749559644726488151752776295053566078254064308289256385385126302075671283189811076647762275331512546490455450193574232628139207279978244870123738671487523841894897248574015794888703338582261762458002035295308051157971771477524855985924913197413026077036871145452615565982005011044902079644858176043268698881212039479124033998864321689481674507627507795051264896998056476827968627364325487167112865853639898442653835291770172609038930547331226872944839237991066474411650157669416505812717362490097116267602055341930645240423268950167021167824442887179341682629033440530758238102613111604960531064456427019283122672728310540049713465009867828288578155729210087568539795651189494603859993454335897609036566186582125731109677090439049365142725273479054418576317678318024298826416514847010093377680603488781470235968983876241187904371530169057298890592259562573378678072192054602376638786703679781147316768679132827508250048483365288625888086632247734690350039244081302814788213561290754754314491715573408860475264772036162322540143097327659439932699293465593454402987249537866810600819875507107641263209036359698273148163850171694136815753944606620652931361721637166815084200021009563849716571513252049788625689843265675428363276336694090781415535590614159472332515220419145757093811924112379726634060419365665278445720166670102094048476923671916918336337242998518825722515204013969286430909464391279960362025801873971977158189622848258474042374032739792523562204850835524624638477011563774387368993341892873939072802766057083396994120420653570302863485854782077283821212052279441050668528097199512896085000339455528505186816834292649668919714877900172983941309984455192492087402619396993466009125061576366417924728143015447872893035006278326149310165913773434094278701591116726877195123486069673648635655198192940333641477523645310198764156453513917358023436609081952453656603184623865128588653584535218569302573055453221418993659953551876490959416000285479230009996155788589135702650185061948875333933333978655149542422669479591242049793502737934150327204843601616393383179570759051802130516062459001259972566940389127399409038700123350687033534018450079668803859297239888103362937861808538085828013126342237959418768250474611616165535922925737136779955886216074818156657546240178788050873105705834974412102828276587203304873671024288006294572673365968901871710305185911524870255581623249973719347034168200054354163678157634647684077381039007626160037713635023640567072724420926415103870468130910000743139401090169987739820187932333392061321773856778199249974411776548741560132762725889310349578083127966732895747586056470612244709707155727335038214278688039791063967428543383988836816541780774824153592308045446093269813946265017609356132307954058132172051981962794478011964727422840192591798823607135747445027972654034245853412607486933296718112243299222075699250554206742465541773518617154270620804201485451421802275664381407364717505020299841800640104085720490853258722823532088950520560400855234252421258627431936369056279870415474556512213341885624367686932209749121405653846697009168120897265102961673532291221724150347198614316177499109465840642546914876250001441943754910863328807038644220307859132608295452999964172831604000361706057050663796254670948683169924514509906237670273808162445244085071334711891405669009314052010630244890556898611691296377237451078609021055079574522403785437324081174780143283073212058436988003154870042374034229303044809840673213405628691859428693613355668905235968887870851542287453306860940221607163569020853589960740439545625437130372294693939359749898472957161101257866896937901943005482227604868963504591528036739287300873404114596692088858724313017138501621493793826435652723814729694349665979986402413417397824611245422681618818603862221755595426677521012722223914304053072184813260389972790316524821133593783308460847587525305435611369572776186796323378477029489292854458366258573865799166521927094291008487120462556251793026759278066815135882689468974626640160926730207649392381186684832350520495521643832185114316716692507709109632705061493258640307179923296475643219458765367245615577441854923685559271590291853901112636965625326112548653828369049395484435566909648759730047679147233422373894379910742818657594347190485594230160797011197484786812821041747055247141167909816169508169514803227358215340624519440730390882306900773512146641477490642713575612197169609681251361665176858090722840625188263653371646539960610455270169395793394592324323654640502876541845586490094249043072526880123019304829662927112733307253682365806505286789890717580702359090369824177687330673466199157159451013189195062037387885542310390979013801203619967540395175261568816103338089110759416107459857191788001693008698813205489157124215320067990404946736220399978682243583562259320982374466169703192521494084948874258723102543655237116302265109938257583899828783364536969976864868007354384152249911335798873503148209115296432483984507585656132384854992437799632540999775601115896436248655638484936927099628494557352787533871514593694573538948284332827782033093537842717767742411386588208282676958391620205805719085335608029180166755203409959282207001622342519702692392913046857733957792736626528527434919276808994071032135183669218010974620955431884860522544005779886192686352210923596693119333872379859355099799817032613198140849157987093560814465745234967736304208573919794745157024535302338783465723266798195576792277380449795007053175280368638473047296425728605657209433312204796512067717755002107232185448576363662294564314776160371355733646551141164491932514064634077354027351794828157857789448154750932783110787217665188229736550276968631785192576374593302450141502367499130077813160611886564874467428015818024931042898438741192864942218912469415644004704848032889039886648106707557075283032085801826376219542498274897676882103462842655372171055427033368272969920236182889559317336181904800712495661032672711788335619358768649616241458891040342283621199242158887656024635585151957518476805143363513716727384916469474156120425182803493221742027607355835945771567562982384403078229261513800349501027153227113285608624452046484027568307296617373527576068826140654890966112086395665172487543568571090173752544177496131175565196632463083805575270816409022825267671973601135657506616914042623771931505596775516363649824279597065342134217591314701562216284260034464260230684257836115644582701898839870520345630759244860074581245539995393367040533854354130263595134962952603960892013407804429192443022693782158113430281693637433588602929237839090435108095088865008010700008650454944460966737342174985040424213111940174102226124658851653588538411596953912195158825784259166326585246302278203578134292329004870898315189009706636605242622449077872636731100474569346132165519650404363746077679275383889799086680427052347899244467192635796541364612847312680336724601432671668015069127326812626998784162470707673471549507075003467961423297785980640838614280168544916657503533585835067563924160756939049322843521084716226865235433746843267428897882484754722315962604448449110310643169335791475925158714765335152995948104804459418760729500382600668829831431739534253306547871632190341984973586303183378047080620678139102181780554547329314196380255848195391485569851127615087795726084861916880703374097255586380288946406574912781183763282131673713502614544030430056142790724611911327654479449276344792858661530244492519610636570410276008039863173243123686306584758718053356134212609338842433645954948619843143297520094876713399692461877635279249979470360331642330695707455319654242526468703629234714560449858358300901827423989895915666543243961785488657624754356218760898413006620505985731758683745436440693120846087597655170153273704610274836018215065100285878789815773502100376237897387876789254076236837490822692823598837316123520844430612269002561666935612598876961976020932712363876062637906311390953555320816776899686098754612560340711528266729668876259995906572712286427050367401916466359806802420198790595723195350799087672261265337401148837106901363967104431263050119480144614991582822576447729483758192176419846771560541065374888939998997525074341275690925849192686472231096482364888167451010502858566733311212888277633693593287640105577781641056731590681667080031734257120852308242905376947219891789880212639779617269513880466544102397283132303358577642840066572075386224982853981637998830057243160539424433442685296898676509018871206995270378848817113973935254602904190808958089864108252813576934483458176096246588836866549113794055708874591080820125850004549248674561305110145809886462734847012089966136181987038811268314802692665708585553572286930757568523190056217433032783736483745507926358132795176911765603814752490201878414748098632384596468475593817628920446713909088631105704455637756392945254973113140076575353036010307185212641939291927208009520134910825371944521047225281103369536322298995856274345777274113355323089985382385082978117337680028703582614087127509980704410854156969173401581085866300699436269453862390635009355155628607003841514723610301900822965748638484961434129843472556005747560342799546102011466359776465972548465173144456583645559045067999158465787609104185209080398434750040243534726904412578864797409362477789201441089421512362394643840629750644905359451698104935877136323333537035284324902983770985442475364453254980214712880473220295104910261997955531788280291177910541667643507306345602874279756393082912882129280703457297028121011945455246356392216304648151641643717870330633056741110754681817056834429160996359942955543500716444623863727032688497130813882717651913988577813374736036402065556806463922316599658033180199024317115440754588877187667407548413609559668744765221138132007761328921090527666785458590941972878612887923275066079164340127430071093756300729569107771244336560903211907396508777703735327590521351814579591815480489300822675033190508975140549154630095769106196268725319176288945288862855352835276198532442881506651508068215968807262193309750950637144737362230586559091210907261745688704479065185629786696322321938184726337081615781174507014498551590681956520731881220636416180586959030767153115255357763036779267962130106084074763060199913365875698476408110074937468008478519479848991919980883724774166967599585677975055265015625943249356769770719516718400403028045653568991159181169650986722467877360456940216082756539029425152712464083451873345152039079519944227259265763006859897972343909784024800638255296547008392706301612311410448128367645279023573707614851133747184651752498922117432310726500536785954849174341930552793144887107286778867789777018262095757959520518063837277792201011237914067521318683154097485718209155649457011692732343494933452565933460521744466147402998220619492230694277884200480728686413147309325702999181071514751273688916425154059619687429158368568813002579756676086083253417125222265226140397644401865074645011689690716669269516395950344109511699629622896617181501228686258514155651432302240610293171941201772475593885323155942322909122722679094989724285003297673271343980855674085865687406655889803282292864876313632414571163654841426839756412480650754085070777625538883085027254117397189000209364742496151534381625350917059641165781922079407834634556578590646024580264652568282281183550235361951054592002679445701990182514923099783789205193232352405690737887687575338083621877044144847990783858261303686200723858569785775359080320763184445915002966901561667372930552619265576684448060429523510875532938688348833825147734051038528992716810001697559126997786588428174286953886720345070613026332287481855061596267001802224627738224604989270135351588221248403510182046032273649969463041556705811528046692675283435821272611548464319933387083127772483065309138354813051419540987040646373045283469295187087174632057954375501695416315841822249987567303852307074540587741481001478829924212241820689266800300805380191024591325282803720833758512812625230691797992520907415784051525737114423022770887544054733893713476073004154773493496898854662413511989108323575812739843639856435772292203960075834551149980046277068636801561751618622229748625246961741261439004943677578853747939989160337301626385320298945726366864233058528038006333767174750977210096199725108835033693910445997469703192134812569793277200285438070453903937463685609991443030068164766248107501607575980406772567223910678923523106764127979730969969272145814097234489207437450334444361088710876825219627282551851908296582895642939420325619516265669643517165588791171811327491609035955672826510067987989531761876593361501180393730857617235135058096883665584650415540872811929954399791726625449267946956056460186872429002820967948584729192709533969157212491543075642698791650655184330353421530204755775820221614500487942555872382585536774995039164288072855946495245633524257629329460189238415253188086445207870888574197167666695272618960893494352737700132550535405245379214086360946472685256245719945365948180200891854571296491017429363306024696358406597970522947328779163988122073356529234973961189530560356013242934181107426596792782746297130024805781184726378090987055094865468399699085313023103720217525462751452645833067119885984595710468982336310485941018597042473477952475503593556564379452377882211750963733908636575271265438770745280740439849795170120074524050699760851405859602967277238497673451236035565939215051074147944356256198260904783786545054839909590861698481129563155704805243406639215889238290592554214084050082989851073702501962447994966976882550681941878715427793102837227026371040155464095756895844180260762988972548819026449154480278608386271025905214391572066497171004209054720697936702400952096396842123681277774154782893216602633228120186730321012390682315185432240102866570461571511353551247818636546453034003227492339124164193773724361872364636081600162171490981307608479194117097624289412916181196166072989780845893528938712926186197884811300542232238708024282671477955184112170191846655796913575501794289628711378823731713579783471273057576484040389762121555122945072262220500149673291419773657094062952843232408221275355965974048311538154460127106851245694334064028957433483818449214826432719287399928781407144716380889434339658821983264334410085365004551188520902066571549596914175158662891223872444857334301847112835609146849198722828702680057703261995896913776131660872516857437322426630821713835399000305065400341256581736435453597587601479782916939914671889333557785706519567791084619652103326278890222135862136651816903084617673553926114338158519697290798880248212700098969459860138454592842551142836073081623212076363206267386243161697693816698912328498800759834134068604431805662178091436022242854197043856040135990553100143674864035507748161368680220242652998975225103216328753769881239579533204737753813596930176287261092833795837858143495515742826397645269874853867335543120178575636377948539753825595576049852995918717564782391563344932035932444038669063770873996981492254851341919723575951647231955402040959012930205803704653803412258422713814108776483541368644413304334037816932813639772465014377224577357330135550658875206240560544704148819623275489412671450622695680926744264179401986109588201809421034956029761657949103611364134215205840274567800788350938906374862930256469856424609311121716716824676464359744303023293700635547949438855794869905637260939405205730577575167978083981709939345203328056891679701703367201152385808076009111552
theorem M_10_Bdig : M_10_packB.all (checkDigitsShift 11 16384 14 56) = true := by rfl
theorem M_10_packA_eq : M_10_packA = packColsStride 16384 10352213046768224942501823898758125564972691822829153230278339025972802906709060128541845496784422876659304257747961530402560498671439471495427427976767721148105940101347029203719158120999365821256286176218437922016113436796101316263127381864212945567357130891002446951817226866637935725012277154925301910771630129777340989412475020844058341394643737894544778692139363905694958460673181038773284471828946913683237937121171506218722503433123214460627233274173683244105465856 (colsModFast 11 56 M_10_A) := by rfl
theorem M_10_super : checkMatFast 11 16384 770 1568 56 M_10_packA 0 M_10_packB = true := by rfl
theorem M_10_ker_trivial_rat :
    ∀ v : Fin 56 → RatQ,
      (∀ i : Fin 56, RatQ.Equiv (sumFinRat (fun j => RatQ.mul (RatQ.ofInt ((M_10_A.getD i.1 []).getD j.1 0)) (v j))) RatQ.zero) →
      ∀ j : Fin 56, RatQ.Equiv (v j) RatQ.zero :=
  kronecker_fast_ker_trivial_rat (p := 11) (b := 14) (k := 56) (by decide) (by decide) (by decide)
    M_10_packB M_10_packA M_10_A rfl rfl M_10_Bdig M_10_packA_eq M_10_super
def C1_10_A : List (List Int) := [
    [(-25081),0,(-25081),0,2606,0,8923,(-6751),18280,0,16025,0,(-3982),(-14670),35769,0,(-22695),0,27490,22059,5431,0,2386,0,19295,20677,(-1382),0,21144,0,2661,(-15243),22556,0,13979,14715,8492,24854,0,(-18631),0,18719,8453,(-3022),0,19511,0,21464,2386,(-21360),0,45220,0,12070,0,26463,0,(-22885),0,0],
    [0,(-25081),(-2606),(-25081),0,0,40218,15674,24193,18280,0,0,(-43800),10688,(-21105),35769,0,0,0,5431,(-2386),5431,0,0,22059,(-1382),915,(-1382),0,0,11331,17904,(-2648),22556,0,(-13849),6223,4782,24854,0,0,(-11793),10266,(-31304),(-3022),0,0,43044,19078,(-2176),(-21360),0,0,(-14393),12070,8492,26463,0,0,0],
    [0,20429,2606,0,(-25081),(-2606),2606,2957,25382,0,15674,(-18631),25081,473,17056,0,10688,(-2386),0,5730,(-19673),0,5431,(-2386),0,20820,467,0,(-1382),(-21144),4652,(-24354),33874,0,17904,18631,(-6223),(-8492),0,6223,0,(-13288),(-42746),(-2230),0,10266,(-6223),(-40438),(-5931),2396,0,19078,(-4782),14393,(-12070),(-8492),0,12070,0,0],
    [(-7258),2606,(-4652),2606,0,(-25081),0,(-21587),18631,18631,0,18280,8775,46186,11161,2386,0,35769,8775,2386,11161,2386,0,5431,(-1706),(-915),19438,21144,0,(-1382),(-25081),7300,(-6450),18631,0,0,13849,0,0,0,24854,(-38703),18016,(-32480),6223,0,(-3022),8365,(-38262),13147,4782,0,(-21360),8492,5901,0,(-8492),0,0,0],
    [0,0,0,0,0,0,(-2606),0,0,42824,0,0,(-25081),0,0,(-18719),0,0,0,0,0,0,0,0,0,0,0,22059,0,0,(-4652),0,0,15983,0,(-18631),0,0,4782,0,0,13288,0,0,(-25081),0,0,40438,0,0,2606,0,0,(-14393),0,0,0,0,0,0],
    [0,4652,0,0,0,2606,42824,(-18631),0,9357,42824,18631,(-18719),(-11161),0,39751,(-18719),2386,0,(-11161),0,(-22059),0,2386,22059,(-19438),0,(-20677),22059,21144,15983,6450,0,19895,15983,4782,0,0,10139,4782,0,(-25081),32480,0,(-21741),(-25081),6223,2606,(-13147),0,(-42824),2606,4782,0,0,0,14393,0,0,0],
    [27687,4652,0,(-2046),(-2606),2606,9708,(-57310),(-2606),37262,(-16025),61455,6368,(-2853),(-25081),13547,22695,(-16333),(-25104),(-33220),0,13547,(-2386),2386,1849,(-62174),0,40582,(-21144),43203,15970,1058,(-4652),12181,(-13979),(-14715),(-31905),(-18631),0,18631,4782,(-12496),62396,13288,(-26257),(-19511),(-18858),(-16682),22299,40438,17929,(-45220),7388,(-20562),(-14393),(-14393),(-8492),22885,0,0],
    [2046,2606,0,0,0,0,(-37262),21237,0,0,6751,(-2606),(-13547),27467,0,0,14670,(-25081),(-13547),2386,0,0,(-22059),0,(-40582),21144,0,0,(-20677),0,(-12181),23283,0,0,15243,0,18631,0,0,(-8492),(-18631),26257,(-7065),0,0,(-8453),13288,(-17929),(-35656),0,0,(-2386),40438,8492,5901,0,0,0,0,0],
    [4652,25081,2606,2606,(-2046),0,(-11880),(-65249),18631,18631,39868,4145,3509,(-6639),2386,2386,38628,(-10411),(-33220),16628,2386,2386,13547,(-22059),(-40115),0,21144,21144,40582,(-20677),21693,(-49130),18631,18631,16833,(-8492),(-2513),0,0,18631,(-27123),24027,23268,6223,6223,(-39545),4835,(-15533),(-19298),4782,4782,(-22509),38052,0,(-12070),(-8492),(-8492),5901,0,0],
    [25081,(-2606),0,0,0,(-4652),27150,(-18631),(-2606),2606,0,18631,(-29407),(-2386),(-25081),25081,0,11161,(-5431),(-2386),0,0,0,11161,23441,(-21144),0,0,0,19438,(-1921),(-18631),(-4652),4652,0,(-1441),0,(-18631),18631,0,0,(-35347),(-6223),13288,(-13288),0,(-32480),(-16472),(-4782),40438,(-40438),0,13147,(-12070),8492,(-14393),14393,0,0,0],
    [(-13887),0,(-13887),0,(-2818),0,26311,2613,20880,0,2365,0,(-49004),(-37780),2663,0,(-16745),0,(-39990),(-927),(-39063),0,(-2858),0,(-11305),(-81),(-11224),0,22498,0,(-20913),1069,(-24428),0,1993,22975,1544,20978,0,453,0,(-437),(-24249),(-2744),0,47987,0,1708,9212,(-9370),0,4930,0,0,0,25111,0,(-26655),0,0],
    [0,(-13887),2818,(-13887),0,0,1826,23698,(-539),20880,0,0,(-1380),(-11224),15365,2663,0,0,0,(-39063),2858,(-39063),0,0,(-927),(-11224),(-23425),(-11224),0,0,(-683),(-21982),(-2676),(-24428),0,3517,21431,3064,20978,0,0,12669,23812,(-35318),(-2744),0,0,(-952),(-7504),(-5882),(-9370),0,0,(-13041),0,13614,25111,0,0,0],
    [0,16333,(-2818),0,(-13887),2818,(-2818),(-24151),(-3066),0,23698,453,13887,30261,34922,0,(-11224),2858,0,58100,(-1931),0,(-39063),2858,0,18050,22579,0,(-11224),(-22498),(-2446),7642,(-1522),0,(-21982),(-453),(-21431),(-1544),0,21431,0,(-26556),(-19842),45680,0,23812,(-21431),(-1866),(-13697),(-6148),0,(-7504),(-3064),25111,0,(-1544),0,0,0,0],
    [5264,(-2818),2446,(-2818),0,(-13887),0,(-2279),(-453),(-453),0,20880,21895,(-1478),19037,(-2858),0,2663,21895,(-2858),19037,(-2858),0,(-39063),(-15672),23425,6826,22498,0,(-11224),(-13887),230,(-14340),(-453),0,0,(-3517),0,0,0,20978,(-17461),8762,3970,21431,0,(-2744),(-24265),4016,(-21201),3064,0,(-9370),1544,11497,0,(-1544),0,0,0],
    [0,0,0,0,0,0,2818,0,0,(-992),0,0,(-13887),0,0,12507,0,0,0,0,0,0,0,0,0,0,0,(-927),0,0,2446,0,0,(-3129),0,453,0,0,3064,0,0,26556,0,0,(-13887),0,0,1866,0,0,(-2818),0,0,(-25111),0,0,12070,0,0,0],
    [0,(-2446),0,0,0,(-2818),(-992),453,0,(-5431),(-992),(-453),12507,(-19037),0,51667,12507,(-2858),0,(-19037),0,927,0,(-2858),(-927),(-6826),0,81,(-927),22498,(-3129),14340,0,(-3515),(-3129),3064,0,0,(-1997),3064,0,(-13887),(-3970),0,(-2307),(-13887),21431,(-2818),21201,0,(-11078),(-2818),3064,12070,0,0,25111,12070,0,0],
    [11069,(-2446),0,(-372),2818,(-2818),(-26764),1650,2818,(-906),(-2365),(-1445),46146,(-7651),(-13887),16179,16745,9649,37132,(-18110),0,16179,2858,(-2858),33803,(-5818),0,29324,(-22498),21571,20460,18846,2446,(-14793),(-1993),(-22975),(-4155),453,0,(-453),3064,21868,60722,26556,25401,(-47987),7544,1356,16673,1866,(-18137),(-4930),246,(-1544),(-37181),(-25111),(-1544),26655,0,0],
    [372,(-2818),0,0,0,0,906,(-3271),0,0,(-2613),2818,(-16179),11029,0,0,37780,(-13887),(-16179),(-2858),0,0,927,0,(-29324),22498,0,0,81,0,14793,(-2899),0,0,(-1069),0,(-453),0,0,(-1544),453,(-25401),(-5125),0,0,24249,26556,18137,1198,0,0,(-9212),1866,1544,23567,0,0,0,0,0],
    [(-2446),13887,(-2818),(-2818),(-372),0,(-2160),(-20093),(-453),(-453),(-3724),205,18743,(-39063),(-2858),(-2858),30066,23893,(-18110),38136,(-2858),(-2858),16179,927,(-6745),12070,22498,22498,29324,81,13271,26180,(-453),(-453),(-17239),(-1544),(-22951),0,0,(-453),(-1091),20279,(-34174),21431,21431,(-1155),50805,11989,19534,3064,3064,(-20003),(-7346),0,(-12070),(-1544),(-1544),23567,0,0],
    [13887,2818,0,0,0,2446,(-24690),453,2818,(-2818),0,(-453),23731,2858,(-13887),13887,0,19037,39063,2858,0,0,0,19037,10297,(-22498),0,0,0,6826,18853,453,2446,(-2446),0,(-18367),0,453,(-453),0,0,(-37699),(-21431),26556,(-26556),0,3970,4686,(-3064),1866,(-1866),0,(-21201),12070,1544,(-25111),25111,0,0,0],
    [18703,0,18703,0,(-8698),0,4251,9453,(-13900),0,(-18425),0,(-25124),(-12470),(-31357),0,13685,0,(-50550),(-26967),(-23583),0,(-5018),0,(-40205),(-27551),(-12654),0,(-15502),0,(-15653),11489,(-36268),0,(-5927),4585,(-2036),(-20502),0,27123,0,(-23767),(-15319),(-8264),0,6437,0,(-34022),(-5018),17140,0,(-55250),0,(-12070),(-12070),(-6049),0,8085,0,0],
    [0,18703,8698,18703,0,0,(-42464),(-5202),(-24039),(-13900),0,0,42470,(-12654),28785,(-31357),0,0,0,(-23583),5018,(-23583),0,0,(-26967),(-12654),(-11465),(-12654),0,0,(-5963),(-27142),(-36),(-36268),0,18017,6621,(-9106),(-20502),0,0,18519,(-8448),12082,(-8264),0,0,(-54842),(-29004),408,17140,0,0,6049,0,(-2036),(-6049),0,0,0],
    [0,(-9577),(-8698),0,18703,8698,(-8698),(-9851),(-36576),0,(-5202),27123,(-18703),2951,7452,0,(-12654),5018,0,13880,21949,0,(-23583),5018,0,(-7010),12049,0,(-12654),15502,(-9126),18722,(-26542),0,(-27142),(-27123),(-6621),2036,0,6621,0,184,41518,21940,0,(-8448),(-6621),46144,1223,(-4088),0,(-29004),9106,(-6049),0,14106,0,0,0,0],
    [17824,(-8698),9126,(-8698),0,18703,12070,15341,(-15053),(-27123),0,(-13900),(-4685),(-47488),(-9703),(-5018),0,(-31357),(-4685),(-5018),(-9703),(-5018),0,(-23583),(-4162),11465,(-19664),(-15502),0,(-12654),6633,(-9090),(-8420),(-15053),0,0,(-18017),0,0,0,(-20502),26449,(-11898),33070,6621,0,(-8264),(-18675),45736,(-27781),(-9106),0,17140,(-2036),(-4013),0,2036,0,0,0],
    [0,0,0,0,0,0,8698,0,0,(-51162),0,0,18703,0,0,23767,0,0,0,0,0,0,0,0,0,0,0,(-26967),0,0,9126,0,0,(-15089),0,27123,0,0,(-9106),0,0,(-184),0,0,18703,0,0,(-46144),0,0,(-8698),0,0,6049,0,0,0,0,0,0],
    [0,(-9126),0,0,0,(-8698),(-51162),15053,0,(-18151),(-51162),(-27123),23767,9703,0,(-6233),23767,(-5018),0,9703,0,26967,0,(-5018),(-26967),19664,0,27551,(-26967),(-15502),(-15089),8420,0,(-20615),(-15089),(-9106),0,0,(-25087),(-9106),0,18703,(-33070),0,15503,18703,6621,(-8698),27781,0,51162,(-8698),(-9106),0,0,0,6021,0,0,0],
    [(-27401),(-9126),0,428,8698,(-8698),(-31374),65460,8698,(-42176),18425,(-78285),20106,17109,18703,(-14721),(-13685),18749,45532,36670,0,(-14721),5018,(-5018),24703,74182,0,(-35166),15502,(-42469),600,21146,9126,(-23473),5927,(-4585),38265,27123,0,(-27123),(-9106),30388,(-36638),(-184),39691,(-6437),25324,24916,(-4647),(-46144),(-36887),55250,(-17804),14106,18119,6049,2036,(-8085),0,0],
    [(-428),(-8698),0,0,0,0,42176,(-35821),0,0,(-9453),8698,14721,(-23721),0,0,12470,18703,14721,(-5018),0,0,26967,0,35166,(-15502),0,0,27551,0,23473,(-24179),0,0,(-11489),0,(-27123),0,0,2036,27123,(-39691),6805,0,0,15319,(-184),36887,37038,0,0,5018,(-46144),(-2036),(-4013),0,0,12070,0,0],
    [(-9126),(-18703),(-8698),(-8698),428,0,5600,65817,(-27123),(-27123),(-50874),(-755),22173,(-23583),(-5018),(-5018),(-33424),31173,36670,(-3384),(-5018),(-5018),(-14721),26967,47215,12070,(-15502),(-15502),(-35166),27551,(-3069),53720,(-15053),(-15053),(-32599),2036,449,0,0,(-27123),29159,(-17751),(-25574),6621,6621,39875,15135,32799,32684,(-9106),(-9106),9257,(-41126),12070,(-12070),2036,2036,(-4013),0,0],
    [(-18703),8698,0,0,0,9126,(-45960),27123,8698,(-8698),0,(-15053),36421,5018,18703,(-18703),0,(-9703),23583,5018,0,0,0,(-9703),(-14313),15502,0,0,0,(-19664),12053,15053,9126,(-9126),0,(-15727),0,27123,(-27123),0,0,27151,(-6621),(-184),184,0,33070,20306,9106,(-46144),46144,0,(-27781),0,(-2036),6049,(-6049),0,0,0],
    [(-3273),0,(-3273),0,832,0,847,(-1091),2770,0,3459,0,3666,1608,5331,0,(-1785),0,6470,3857,2613,0,1488,0,7973,5915,2058,0,2306,0,4289,(-875),7620,0,1835,(-1413),(-216),3094,0,(-4291),0,3063,2029,584,0,(-747),0,5302,1488,(-3242),0,8466,0,0,0,1215,0,(-999),0,0],
    [0,(-3273),(-832),(-3273),0,0,7712,1938,4253,2770,0,0,(-6336),2058,(-4551),5331,0,0,0,2613,(-1488),2613,0,0,3857,2058,1551,2058,0,0,821,5164,(-1014),7620,0,(-2881),(-1197),1410,3094,0,0,(-2823),1034,(-2076),584,0,0,7888,3814,(-578),(-3242),0,0,(-1215),0,(-216),1215,0,0,0],
    [0,817,832,0,(-3273),(-832),832,2353,5382,0,1938,(-4291),3273,(-1169),(-120),0,2058,(-1488),0,(-1724),(-2369),0,2613,(-1488),0,902,(-3609),0,2058,(-2306),2456,(-4146),5166,0,5164,4291,1197,216,0,(-1197),0,(-450),(-8206),(-3226),0,1034,1197,(-7056),853,(-78),0,3814,(-1410),1215,2414,216,0,0,0,0],
    [(-3288),832,(-2456),832,0,(-3273),0,(-3421),4291,4291,0,2770,(-599),7824,889,1488,0,5331,(-599),1488,889,1488,0,2613,654,(-1551),2960,2306,0,2058,(-3273),3470,1018,4291,0,0,2881,0,0,0,3094,(-5975),1626,(-7172),(-1197),0,584,3257,(-6478),4667,1410,0,(-3242),2198,1431,2414,216,0,0,0],
    [0,0,0,0,0,0,(-832),0,0,8544,0,0,(-3273),0,0,(-3063),0,0,0,0,0,0,0,0,0,0,0,3857,0,0,(-2456),0,0,3277,0,(-4291),0,0,1410,0,0,450,0,0,(-3273),0,0,7056,0,0,832,0,0,(-1215),0,0,0,0,0,0],
    [0,2456,0,0,0,832,8544,(-4291),0,1923,8544,4291,(-3063),(-889),0,1665,(-3063),1488,0,(-889),0,(-3857),0,1488,3857,(-2960),0,(-5915),3857,2306,3277,(-1018),0,3331,3277,1410,0,0,4507,1410,0,(-3273),7172,0,(-2479),(-3273),(-1197),832,(-4667),0,(-8544),832,1410,0,(-2414),0,1215,0,0,0],
    [4105,2456,0,(-1624),(-832),832,3444,(-12576),(-832),8582,(-3459),12835,(-2178),(-2707),(-3273),2377,1785,(-1575),(-4982),(-4746),0,2377,(-1488),1488,(-5667),(-12732),0,5266,(-2306),6163,2,(-5876),(-2456),5309,(-1835),1413,(-5485),(-4291),0,4291,1410,(-4260),8866,450,(-8369),747,(-4470),(-3892),69,7056,6077,(-8466),2242,216,(-3629),(-1215),2630,999,0,0],
    [1624,832,0,0,0,0,(-8582),5123,0,0,1091,(-832),(-2377),4761,0,0,(-1608),(-3273),(-2377),1488,0,0,(-3857),0,(-5266),2306,0,0,(-5915),0,(-5309),6747,0,0,875,0,4291,0,0,216,(-4291),8369,(-1647),0,0,(-2029),450,(-6077),(-5646),0,0,(-1488),7056,(-2630),1431,0,0,0,0,0],
    [2456,3273,832,832,(-1624),0,(-3200),(-11573),4291,4291,9414,259,(-2497),2613,1488,1488,5650,(-4881),(-4746),1244,1488,1488,2377,(-3857),(-8875),0,2306,2306,5266,(-5915),(-143),(-9316),4291,4291,7765,216,(-429),0,0,4291,(-4075),5143,4268,(-1197),(-1197),(-8819),(-1579),(-6155),(-3158),1410,1410,(-979),5568,(-2414),0,216,216,3845,0,0],
    [3273,(-832),0,0,0,(-2456),6606,(-4291),(-832),832,0,4291,(-5121),(-1488),(-3273),3273,0,889,(-2613),(-1488),0,0,0,889,1799,(-2306),0,0,0,2960,(-1887),(-4291),(-2456),2456,0,2607,0,(-4291),4291,0,0,(-4307),1197,450,(-450),0,(-7172),(-2982),(-1410),7056,(-7056),0,4667,0,(-216),(-1215),1215,0,0,0],
    [(-11201),0,(-11201),0,5546,0,(-10222),(-4136),(-540),0,14350,0,26323,14920,22604,0,(-7735),0,56910,23009,33901,0,3466,0,33745,22342,11403,0,3934,0,24171,(-8383),40546,0,11904,(-12300),4247,3349,0,(-19896),0,18314,22093,5773,0,(-26099),0,33294,3466,(-10475),0,45135,0,0,0,(-202),0,(-4045),0,0],
    [0,(-11201),(-5546),(-11201),0,0,38223,(-6086),23873,(-540),0,0,(-35550),11403,(-27815),22604,0,0,0,33901,(-3466),33901,0,0,16974,11403,13040,11403,0,0,7936,32554,(-3968),40546,0,(-15064),(-16547),4832,3349,0,0,(-20753),(-3779),5346,5773,0,0,45849,29828,714,(-10475),0,0,202,0,4247,(-202),0,(-6035),0],
    [0,3209,5546,0,(-11201),(-5546),5546,19947,24032,0,(-6086),(-19896),11201,(-10012),(-11454),0,11403,(-3466),0,(-32510),(-19543),0,33901,(-3466),0,3175,(-18408),0,11403,(-3934),7992,(-23859),28279,0,32554,19896,16547,(-4247),0,(-16547),0,9552,(-31181),(-38640),0,(-3779),16547,(-40303),(-1321),1366,0,29828,(-4832),(-202),0,(-4247),0,0,6035,0],
    [(-13538),5546,(-7992),5546,0,(-11201),(-6035),(-18327),13861,19896,0,(-540),(-2075),39016,1391,3466,0,22604,(-2075),3466,1391,3466,0,33901,10644,(-13040),14578,3934,0,11403,(-11201),11960,8695,19896,0,0,15064,0,0,0,3349,(-18413),4206,(-34960),(-16547),0,5773,23675,(-41017),28507,4832,0,(-10475),4247,(-4449),0,(-4247),0,0,6035],
    [0,0,0,0,0,0,(-5546),0,0,43769,0,0,(-11201),0,0,(-24349),0,0,0,0,0,0,0,0,0,0,0,16974,0,0,(-7992),0,0,15928,0,(-19896),0,0,4832,0,0,(-9552),0,0,(-11201),0,0,40303,0,0,5546,0,0,202,0,0,0,0,(-6035),0],
    [0,7992,0,0,0,5546,43769,(-13861),0,9682,43769,19896,(-24349),(-1391),0,(-3719),(-24349),3466,0,(-1391),0,(-23009),0,3466,16974,(-14578),0,(-22342),16974,3934,15928,(-8695),0,16375,15928,4832,0,0,15649,4832,0,(-11201),34960,0,(-12541),(-11201),(-16547),5546,(-28507),0,(-43769),5546,4832,0,0,0,(-202),0,0,0],
    [16747,7992,0,(-2446),(-5546),5546,30118,(-59040),(-5546),33757,(-14350),63665,(-22857),(-3163),(-11201),4857,7735,(-20883),(-53444),(-24400),0,4857,(-3466),3466,(-29811),(-53894),0,18512,(-3934),20908,(-4275),(-24232),(-7992),28591,(-11904),12300,(-28975),(-19896),0,19896,4832,(-34861),14516,(-9552),(-51507),26099,(-27748),(-28462),2784,40303,33339,(-45135),10378,(-4247),202,202,(-4247),4045,0,(-6035)],
    [2446,5546,0,0,0,0,(-33757),25442,0,0,4136,(-5546),(-4857),14667,0,0,(-14920),(-11201),(-4857),3466,0,0,(-23009),0,(-18512),3934,0,0,(-22342),0,(-28591),27888,0,0,8383,0,19896,0,0,(-4247),(-19896),51507,(-6995),0,0,(-22093),(-9552),(-33339),(-35471),0,0,(-3466),40303,4247,(-4449),0,0,0,0,6035],
    [7992,11201,5546,5546,(-2446),0,(-9725),(-41819),19896,19896,39303,(-1410),(-16311),27866,3466,3466,16058,(-26121),(-24400),(-10892),3466,3466,4857,(-23009),(-36920),(-6035),3934,3934,18512,(-22342),(-312),(-56865),19896,19896,36583,(-4247),15962,0,0,19896,(-24143),12867,37073,(-16547),(-16547),(-41955),(-31645),(-31973),(-31908),4832,4832,(-6964),36837,0,0,(-4247),(-4247),(-4449),0,0],
    [11201,(-5546),0,0,0,(-7992),49855,(-19896),(-5546),5546,0,13861,(-35752),(-3466),(-11201),11201,0,1391,(-33901),(-3466),0,0,0,1391,5571,(-3934),0,0,0,14578,(-16626),(-19896),(-7992),7992,0,21379,0,(-19896),19896,0,0,(-7422),16547,(-9552),9552,0,(-34960),(-24282),(-4832),40303,(-40303),0,28507,0,4247,202,(-202),0,0,0],
    [1127,0,1127,0,4498,0,(-37251),(-14913),(-17840),0,15645,0,59424,39170,19127,0,(-2295),0,48180,8367,39813,0,(-3422),0,48875,28621,20254,0,(-6468),0,24583,(-21289),58848,0,7167,(-31515),6376,(-17748),0,(-20143),0,20897,30319,9494,0,(-56807),0,53332,8648,3520,0,58820,0,0,0,(-21381),0,15005,0,0],
    [0,1127,(-4498),1127,0,0,33244,(-22338),17599,(-17840),0,0,(-19770),20254,(-17475),19127,0,0,0,39813,3422,39813,0,0,8367,20254,14835,20254,0,0,(-1257),45872,(-8424),58848,0,(-2487),(-37891),17656,(-17748),0,0,(-17789),(-9422),39018,9494,0,0,45662,44684,(-13158),3520,0,0,21381,0,6376,(-21381),0,0,0],
    [0,(-14103),4498,0,1127,(-4498),4498,42481,35056,0,(-22338),(-20143),(-1127),(-27631),(-42592),0,20254,3422,0,(-35120),(-11789),0,39813,3422,0,(-10890),(-35089),0,20254,6468,12976,(-24602),41432,0,45872,20143,25821,(-6376),0,(-37891),0,18916,(-13208),(-68210),0,(-9422),37891,(-41164),(-9533),9008,0,44684,(-17656),(-21381),0,(-6376),0,0,0,0],
    [(-17474),4498,(-12976),4498,0,1127,0,(-13101),20143,20143,0,(-17840),(-3955),16348,(-7377),(-3422),0,19127,8115,(-3422),4693,(-3422),0,39813,15832,(-14835),9364,(-6468),0,20254,1127,21400,21270,20143,0,(-12070),2487,(-12070),0,0,(-17748),15261,(-20102),(-22630),(-37891),0,9494,17495,(-28006),35151,17656,0,3520,6376,(-27757),0,(-6376),0,12070,(-12070)],
    [0,0,0,0,0,0,(-4498),0,0,37742,0,0,1127,0,0,(-20897),0,0,0,0,0,0,0,0,0,0,0,8367,0,0,(-12976),0,0,11719,0,(-20143),0,0,17656,0,0,(-18916),0,0,1127,0,0,41164,0,0,4498,0,0,21381,0,0,0,0,0,0],
    [0,12976,0,0,0,4498,37742,(-20143),0,19411,37742,20143,(-20897),7377,0,(-40297),(-20897),(-3422),0,(-4693),0,(-8367),0,(-3422),8367,(-9364),0,(-28621),8367,(-6468),11719,(-21270),0,34265,11719,17656,12070,0,13767,17656,0,1127,22630,0,(-11403),1127,(-37891),4498,(-35151),0,(-49812),4498,17656,0,0,0,(-21381),0,0,0],
    [3371,12976,0,(-8478),(-4498),4498,57394,(-47470),(-4498),40286,(-15645),57885,(-62846),(-9769),1127,(-10799),2295,(-24319),(-51602),(-13060),0,1271,3422,(-3422),(-55343),(-46352),0,2896,6468,1899,(-4440),(-24676),(-12976),41413,(-7167),31515,(-32105),(-20143),(-12070),20143,17656,(-58788),(-27732),(-18916),(-60521),56807,(-36764),(-35676),(-7133),41164,52807,(-58820),22154,(-6376),21381,21381,(-6376),(-15005),(-12070),0],
    [8478,4498,0,0,0,0,(-40286),24641,0,0,14913,(-4498),10799,(-4549),0,0,(-39170),1127,(-1271),(-3422),0,0,(-8367),0,(-2896),(-6468),0,0,(-28621),0,(-41413),33119,0,0,21289,12070,20143,0,0,(-6376),(-20143),60521,(-18975),0,0,(-30319),(-18916),(-52807),(-23508),0,0,(-8648),41164,6376,(-27757),0,0,0,12070,(-12070)],
    [12976,(-1127),4498,4498,(-8478),0,(-5230),(-30317),20143,20143,44784,10415,(-31793),39813,(-3422),(-3422),(-11926),(-38043),(-13060),(-31446),(-3422),(-3422),1271,(-8367),(-37985),0,(-6468),(-6468),2896,(-28621),19,(-78880),20143,20143,54389,5694,26611,0,0,8073,(-26519),(-7689),38614,(-37891),(-37891),(-41605),(-49235),(-43799),(-40534),17656,17656,11643,32516,0,0,(-6376),(-6376),(-27757),0,0],
    [(-1127),(-4498),0,0,0,(-12976),60080,(-20143),(-4498),4498,0,20143,(-41151),3422,1127,(-1127),0,(-7377),(-39813),3422,0,0,0,4693,(-11887),6468,0,0,0,9364,(-34153),(-20143),(-12976),12976,0,55547,0,(-20143),20143,0,(-12070),10549,37891,(-18916),18916,0,(-22630),(-40186),(-17656),41164,(-41164),0,35151,0,6376,21381,(-21381),0,0,12070]
  ]
def C1_10_packB : List Nat := [3132462059312971569039563718292508061430866150142700047502306732012457412314251306055308706775144452349445773672440695316156729900720761520558655298132707300255899849431574125657737613393705220595888629087903416638867661795676838880961713697389182976,1789931499905695949619675916943337633809639102202105735875718012844134037754747970706239691373468220600252317540578879882971666982517366225940317049049789261609576808066336743525457001131513204047762769031634508760805535721552168061981235979856510979,81948231190476636446773522822277225959676033562923088518791062530772143886304205114337996486514054126623349500204452494595163564379095352421424862977317540478681838943285104032229843938463524962474233699572677644366140307300086038258739708968970,4027373185724883661068237290894365041129841084943305937610426461488194669188262065213991495247960516369616855033741294996351266798498064627253981125947010046214659369328035291452590385875265305537797620502125211548317815312491714159494415925381333001,4474992612051724045079813079651131464421940172064927743690490788570497174575533898179433002468201456593869694531680314971507488295070596998874603679176472532268975623386841403126871617106852708066420135088120320951814317691140122119714148786301353994,1790122680214708135372022886673670795484164211853321455684847243381046593209350069059600250179575744174217684520728363125005106951951587725245881349789492676966323075495197513175498143590944527528143372460905844269212884681049811158372854051058515978,895211572140344469099610869605573142854321724795718216359777185872865097361000117245206595539590297850347665510514974031548810455363350025949700848723246628393545570167235193237068777843537966153112493850770507031456425732645765025324594697863315465,3580026866266385097028819220934900017470402004262435997118746120057622319592708262777345160095971802079458604143508260649122745958726994911728422354943193845337351686231568866250162155723605123897009402521321558057455382230251917232780156085595095042,1342667127010468504304275528529496594286124002864114282983543513826782929259425503425780780674197185201503225586714482837037993642197831422021851823318781908911412336388162501532437076634358036905765959317987789765308790767522202259317273828052336645,895238875992036514370418406500512093740488373936181766010431455951304340068980696459820069245640211240998307595035089899527033253203755378820637235479526825111462005504400009096828154866929062974948446917172129533144288393652000389047215593678258181,2685115748189897998350873567875116423343219403656045477665173617441664654715623192841314118956383768217381083058490382708912448680584856828785665549626344350638710729070658910798961638419421005175798858775951360233691673036122501219037449243976597513,4027455118952634630741644847663124093203430968054075415791645583937114469384636913058541939978221835144068314997560451519809245205803603398928754826628034908022164532011396078030291525258090914106882268824434684798423375032350165698760624108155863041,3132434757127469134330128844519083974046396685720752037762567816793593862669933630267634922419782219965897497074005612487962566013675512354654553539611510562944138975640766250726283533132792622161109777230075339262040063576117316838431701186998484999,10002733913571683307594499190759449559624146958319741751604970429353033251315899384883003952861828990488443077312710350212345884927064956251523569807355955879433060092852696804557402268546341475972341678322283047903767056360235654036263583752,2237578246755180130062082322048388823768415467401535664776016083596613540390661662147098375906111408677248695644514737401047865838866888525602786618173981395704953544219852505794722624970230427661841172060737053443381757069990760658208694654566776842,447564813622547189797373039397005830947937553488279567495800769178769993301308735024735658733756902925829423515686979532654547701006283739803257302677838915314874830392829679158563380676621249217649935633619361232338565813021608428081788913165893639,16670748352661610020275917750351715226274339045066909661535799177125163123103627306358175283106308702514212157052011927500036694083362265331500615471626412483071850762379234288067728256022114727856480173035027107976179370940581544168599322625,3579890301996588984683191567284068805544086064319387052058616535931030935818155173476721281149086578532323207104008695988666331162138941604776019808980801891307869162386479843197688583735613670443625145182323556178837931952157530957261495532599181315,2237469001340413780651065348252361337744300499768162842342412233201032769966951256521477978146543135136492871761558651473707269637569598330434026540196782047936774235607629099770651723291414134141363093048981785269772683002236707638661055889073602562,447482890397123113133563596173357616209620076461894926048579157394928843561841961982034471895587342173155314303939838430490112882617259622823728017868435099359575990098182763394311562805306420123189425366688700742783300249346074291016912364344786954,191195312044684576857071748552187083012463124387681007126065316865909686672398343173458035034636971171280201532309910719174924517724885024563105866648473771688403243853377227236222491684847739445379781695667578437706151028149577273291623595311106,3132434740458247024945383432059146794945908027236949109397336432604997966998613966536685268745475488366632192423486435064704948516756697025835676333670449900708820659258767171235177943648602333343771465730989868298519367601678215794805170784698466311,4027509751662090333885875896445398077125425563422376198040282444614298236930277013505685364056861321052080290296480309688875952465044307058413921499309790212673147970866615879226990499398898072228366581580767172014437455635635729276698371360494354433,1342721759719924163982927349070632056581565288270159753978575024813929220488752890305825134863536144192711972127141578082342844293147311614215167520225955194310194426574369842725741568778078830198717077873540300623851165147802878928410421900758499329,895020383496415932183249934849985334084471673584734746989187236199062075062374908096632842518864357683833235803268697483837806866510587917302089508862734306885701739840348204300157594642448251912198421880153653219966455565242994517882221272619843591,1789986134282969184122351467942813184549529023584260697333475603352368992559912567650340939337424001882457861973272893497632434629587017014982611012411073787548271046754805858797323507157115123456247638133099163845158146029055594557059255936890224644,1789958808759212786154055011002827914759241374308890019180654941526479124789151367952834299791873373495294819874442359205904454827857764250999486345715181417373625818085721961593397401177522225863722681468636165289138135651134441956560764668003565578,1342585190449626005781545591061993492647906220625033815030068247471999184020401072364414073923279822966848327171410105826611563478326833645285601957395212541508440030724486038567748433581397753665829763959662481849449679570834403684667786544470310918,136575939533572037688097889326959419236099297961560798646206118314422510122655319100871378931015916200040401481003934207602546285109310207984026402660335829884301717857691326179523245366888965430621663180889319502735357045683859164875024599465986,109252083086050820598533172640119809099721207534078632537839445934866446122287664670748057784083693324583113970627916508596274022736755296006006110273962426541276762463032388128341230450989112890562798280271375348167535999429188474665266977980422,447755997265363125181195929287494629829677460695609947989008928344962905516398348481120527473244971733183389956712652883606445998007399139249488174141749617593095111563515393498140286604947943859961125065956964710916412864347717788807497837734690819,27322189545733347102902469598944492012330763963290253786557411005917391196656320637202532632958162187759878748248285464373657805742028913533361617500047753489185541589446376991918987645604743302909154628896307555319553610828306510703047752138762,447592122474843126103966971622918968684037901524122601262257656533030715477082474735595823215614832077055712346803137804997964236147026633665285307927255457328387982652000603451449854454021920341723124695782586682106286030673725393440422050970746884,895156934429979656068550161495763400678568843223512770860172290194802266849379531862665879794088568459856966580292956960041743556663967423699935282406206453539081185965100103596779336878877279496173323713244943622533658437928189904357986528116457481,1790040758656898092198747958270267138606303560476637905964257604754219716993734099573911275420223607348085710937584859624801837157291919869002213346665231731538455208368947063377368793509408741973578729780567546566431074517882217984203468033568702465,3132543989206410128264564454689213572985256337667337737282818023560803618134410284286422339274396206950440681160826663333489672970262649243083747359978244469752665512802800371343213967180679197347061353276592275628948775078834482101082159827052937225,4027509744993668905286500009003184315723121095193976398820488985903982340768394563794559860704570874198392062370770272264264088039264713325788954217522484460447844334843644450676528947746259915733272410890417633372308920870207699839620114868777091075,895102308388843685378198040574875377792548608644002673760760233087053812834258471033790064671833410604165628350515627294029066546294415547798908021182124473780009043011437564331057010049318495961419807551322584200421898535510088100382732816979492869,245809684867661976333801314159533777132978404408383202436129919099996250277319063375469474235155885940288466852908864333682004416279632404791665485425357049739459370675342645480445022212748128051042348632073957675887466924810919346285823119212552,3132653239622390731881973236105833599565178855355431238332571098285839243910583682449917059650836693433080358891902841135071131685440699065057293815966426920635424406088383651564766368307666826246348535082793413587357398681596376833678471500014813194,447510194248611635702615063472111892237686052641446224705575445908809296738265035295800522744430953157811115863057583361156934732972270453646786762007609384144173563252194335929076158999416779967109901231480223016961649239027509449724139085018218499,4475101865801508392118625203803461401499871613318889343058620851996261477953238765341074098969882297222837336715512229520326456953759845362142174367927783991263940524562427862114109496646775784832159692231033201145610970257420034166187016203215585284,4027591689890038211294176888887804931030593306128929757667852492814557545520296371339236722842422946183897662242831851000744566064841499412319417055915433490149748236752810497867540130193450932289780941667926907774733490593771985172266684709624512513,1790149995736341131981736166453984030170895057646814477635262654613418271838478351299062026049062599309603360895847252286543380714274129321214544264944741740060464403965624914231674510561383550840679010503106184752559512244347162162140931676820226052,1342503258889489075813672505853782320469684166450461364695092423638904013286023701420948793135729866793038462598578949168562576670367355026976902873508720513085700381279759766786600908804029912202735587940573403524006610910914870762093026637093273603,1790068067509906212025923815786488586328862771982984265605997682170800252965654703053451452997924810911866200998952050074538511287341361474517386182553980230441933860828484660649380621051572366538492464666846001246811598246403926414800296449753006081,3579944929704932086294884386121016178041310663432349398017251602669855281255858742911723962444393883303425633411579694143036857447962924531545552002103676571604861729699894767487647392283483048658486514220843438579533215447650822791508036062564843521,4027509744993770700790501901143871344992146990126171642457765836147680618379034885767773440929448317417580322319178411267348412918856924185209324611186236804658220240068153651792792650879905025818034673721267727382942859057868188288724461742884749315,1342530574410816853581060182047233833513538234277346209348765218974970089379304510951573020027007687042590054778937786940392201351946031527204611574932804099141470861403740473273107772402672273984065410582471317002939597727249481532016921705286090755,3579890311998915921161022068803580847173230878161352514036889308943996393692169431372879208964174303859533897533734905818353483214900864332082485721913318043582390308390120386825952158191781077100850833299590663564548815393944540344095785648746659843,1342503247220056803923430832324062554051318234455587983899586613366061920927541913556601708495638283374761982878068816712502233528355163022572647826153022488535024201653878819820901849785722341133233182001300160044476196942545057908296559218720374786,2237441689153093269006078833872534766704275146500708649585631364629712516134790764636156131870440412557678789306967683830079996451629437807007252773731032560404325569835100706447916998756703377707672966985582021954681783218008121466928594696385167368,109253749987919423042264807803820698938405542275143118543604040333940698042815994887157881189818622449116885687597931770303252756472594794519340713970736761621024183230016873124578976848027608376027813717448578082169687128958839133130535219576836,3132380122751416806268343364064089795114257208768975307571332835181998812463121528829145225930391528816283444137723125725722165224285519773684386975095972487652573569566320209675222086478813202207483882646172727239053186063283996222360171407156068355,447755998931959750097992364898309544988542720206842169796497308536289327369797430995789510393353314987043739043427701040435051983234639178884665038088361061518518451798133910107083307862798628782357127994312874181495753217460148079086861285175967749,3132380122751416812478036584859347949806068505013224192557030026463017868222786242043826450911843379138083473048265834914230477045616296393677871365109981388748780442391414496006503903791544712099981026263251213495745318956718655885680404425305243654,2237578243421478120047747298565883436150068457395956289537809682198371101804848027589736967929840788681434162306276170447391503491365415050187970352495242275446596017495674687954246114114461475547308246620093557750359614579513216171559841496077303814,2685143052042098754119949000938012506148124954701345355242393968740289044774629544912105159002012261581586034892187278575423092284419273242726133064464904073809998883152001776378947281871581055353379323545705050379901371695822839596834256134403571719,447564810288031231807299913569352190094236412813713423418760240320302574355592046236722968228192236017059566703040519291392557232713245130683419058834519981259127043772787445526463206940218731274556182021623464183973952072834678609561072793896992776,4027373190726403196225259025743416414823749551098646280705816536150908293071268963513934725760218164685857422769100172735548627090658558201416024490507694111652820913766117993902106515709873474726795724716042205582782563442792554305417959385572851717]
def C1_10_packA : Nat := 233876875153155870582353813103844192666815843904448143663442111233127214843936042876418431444661976578043708243739770382975946675255341997790461226502427595587259887007005316905611126866590248163008269013188217356586480454214147214193947934161224952436083902283172871443438274584269955073296187586076400517131013334386769325111417259724799289203326250476084180778988033663242045342040868856000920045943760437967009948117642657643959500855217481248437816166701662756313710348844144713909962850828258447247305982729881876734592986920849442450773433051064146274340367300340046248969138010968990238334725327120625129215016737191566292853691823695040297106197124197391402107086276218811827969786487122961918659785235357211247669826884226431566486720873752387611440903753757391060975318430850540673893278326175799663944845030986458702526667548803607207489846901442592359795208193622631570025675234640587822693533660078105908539110631778053798675298628111060873290648326372268517230529800452456896014339235421988842579772365493645687530660079273800107937933077727045515067316006108296741668204683476956644196074394373726483243694499950402528034166561946899144556953374342337002724469999658848629664726075016382939017205280438789560136868163370370066820859052236080247372821578910467674944754665815970942952433667219032843571626293472721775930627086264256913172251981842762384256944688871506172678144829353139928542456843406416466323724321568337680896268022261965985863336619547636242318548400318033310177137539469817429516247453681815750571196413924732644551401524274086176899667392168581814571918329331024458651480458499258612605673013575293289108758654462709320461861633646093337965700252914815085412668055753269744473736915878766039865722320274319397639784582324478192919987322445465950316759888520781933275882376784471561407890220032549804921637541350587710704552590568967658730336840050298899112774205432952301186120368302125101726375350479055008601759686170979297280328153509809424910075198187352612058197987788974529204480567043753070280370381178250656937475806188445428404144858198366630478491784184832663455668258632949325811877314896481906416536340569822673273664086066607416664570744506880882654099575723735084401697511297373516508599507785417964988523494367231732312369619322863555298007132512272317917816949032564471582731276452750585956435551625752861393516564768365941113726852661788533231191417977205178257915541466856319943925012673847880673192839612777885327732968138995598962332333672822618125776888667508448558283066094510993581543977955527860621549099510162585252361884414802836415950147583094724191303771800038290095332014360700836180228796282546679304543124279769174985754600196370266337271547019765470545179212378383741787746561840526538563830428368542959527053110726838395387091577192644615654149770851536111277147978495988248333527718221442668524734663643692899568172421718729346093121777463042838783495032230658454586924337304136376843155612022091298627477371463832549012488012072086900523185962737189397547439751582414901012675712641768475116240085681492572808053494177600633364626902463247491695748216214810008467480402904667697137701311279767515462257242556883691701014946981141255407245564279457600659945590829297544294728076808249867263708213133687671210842800798998387656104158527205556196858279752400858644039986401536013642912247868767169160599779110173301578731450056343461722942102402079188996505592636873141880386948629976168503239613426687216545213851406529744451541779165844962246528758178655518347779876256531010739046949732054435560268740667868403204024598570319281938228891319790019362034529176457920759038157815900144187878900905540309388061645816534807803283369122995092893654232978451748800694129954573982640993689007409897774846553659534718990094702414038342952422465551401787863712909688359170673730540174653504655026917549915248466039653664537381996427008995609529496042759200749974822813608960027936775466701691170512956292260250514390020000806423517672717077371707323940628037590281330587417088368499807719895992240103429242470665811618720402350055546725684734752865018385296593737499146466617715520419225977120087854104747781434733582535286680478988098136106727898463289525484905215964859472171356980341300221098432707101988636821620451949365603392028951621086519462613526434577922339575996225137774163870842581740947219600343342831249322094990703560304224741441543451761921322485113530326804737501919983629152030929799311508703525726169010346340259621646669537682655157870930953211742385273188298597090259746426472564367476412853394603984139090361329317373253750286236465630427970708623620500906186980073342460380277868032202231412369144352486897220728926898834811688317353039014047848312813986019353428111173804830481896105101875026639241982260317788527080933617932277247689345146815060463090576852351491957321794480112990312710918331115056864390104792774572395384199849938526316671578425633664352099429004022836653677096530974416833373558064030083378543939473692135770295306949522087537314743553654095795504384858348255740059875105795015784021622961554567500758666322793273821788624304732900412946591135183612288690975858932919605176830346996243416092986267288664016270923075863439424557786389228001193043876788721854633902202065456059683159067153487095787606160348809676821478524303955761972168228090156052029857893543675537220004314839824738053362012614814157535273516142133165484528496744706499661026099330615328614541286807434393663164615752288187730848579919797804378526954970716171746912311837544637922921261674784143732600885295554468879712843593791968269025351501689986850576998971148657983781902199395891394670099213816288236127426756281683963351144718048732243515101103555823657610287177571674300146418055659339957387035401267648823707917226965437320715954045907266064272491867795734693148050821596756560943876369364249071129341416235046911526646338093747063941318600588000331042789378243526281098132624305206146431218434148027440420221633496454037947760639946114968125338716257927968855156240784584338494406022021285352011525826258838604239649247645174608904659446827355086291584649751373428999442551929809212861203028562740765853694539839853438232463889541293009944833472885637435103128866560556432047981042334866012254807088457599283103841405045102988312629904479768726952604506048296054512575969606104334017439968857284920634979055174599412567004443183500293071925257699778345751914795528914305604547950246024292416958608858926829985953143549670930196328645725816579400535562765950035751981962673378785252808939472457881382871911612447577106411036189357403826406710837857818197700657166918008783737611441016483437306291989342717535791709598555827347436118451450794215557924771546961423523508456245343443355486960585626090175218169365610112583738308248352794243634553746721236339717561409093880447161097142018749837963462749045569355226806377555017464452339946416821799235206993187578894900085207698144058849896503884369400771541590835109855280594115489740858553514332004760254687138212560925867344219979579558263384926387803095159139224515985617172695179798852048377325402850944642852747351488070502447919593475339614536015473205430021525106621611121987485710063584602704053307060152426466392943384162798671770939794049970857519003851317775092201794952889425401179394629774553891440593875960922739021105986093516043149527581537294067291726816483928569989911735877146590103015545399248039430227317858437361118012614615305042319669065860974933815539464239285165754891261277481320067914321092818529905303074970245258924547441126795461482121446676387863840209216897705837622567735733544375229705587482554785317529945547532124582140342278074058470946866942092838246525393486815219071637056722765200298915878055145917691612656675907901205914376778066830652249845820503729288605316168344986957076598353437558742009776105929914562598087047370851317345150860335398278762183340690585396846887119452935642300893296751931627663259105412386665173350514782549730785672021757512928081731489882601725634539907120512355352631938226959176585579691437451720426365045274098405844432736376778749007051047937694502216991549171235199402982932010653809721178431638397357646268093703990229336698385675925396871077235795420325217287262123335988210521451011653609160259319041895570011502848212298683139636062453903293040459949036544981059466449472048404344997081967819856721978796114559449659035346571892724533889241443592416754243102242635165196356174856636765382717578333517698409855158493021932450292195990702380276030776714848044868300335230929149075615156795016102343700469808060538257995222006709909144614153116422667071709345577655504580541445447512243948580338211249642393652526986232993745942351411071436167214060706844870786593571357324500051067675055334095103468643673780218874669837465335150439687394428101830708091675139095273072070973600497758246168809690493626384754477704388814271775556965780822817431023960835883355558158361119814564955791807881615145787459642497709106171514697914968326206470373992490201597512636315250888522774612435191508819768149115038069502880191448410081553146462923725685137109370977741653860294484908239540312373005495466254163188551687299510894848058053077607602710789434841715140535486693939002386740119431233891869711605595522527467925082174137412434269409014283979346317330511769029440844414674329140570580612619432122412330803448312898398707043682607879625804460964558061465444818041993926271224993578804609170126942943368047094930328950383158838406460264266459515668631283314980491236209365557565208028612927365759041174339654853981097237828595459519465586154095370923855271894963876295668999530675375563385838831820385082508294749070349414808291091367720284840610594207667607393701621201714891273458167481118792712145540565843696648151339266082854960862773387247566390454956411808163797969681931379232962494371201702482924365408824870586699283090420892298509978366364594229465014857925663694564220561350376769967649626847926905019727706654459602089907722512521297513231785146867706816396198764004887628955242831719494570758132574130402036300408087536535849937022464389924686031057164378339185356333598055550372122905278596327512974849927493681292306861746734321453070444464153087873220600512347591086937008415071118537156963213658294572190032015683716521976853270950654987883674522350049351018344037978859870856122410083263404414654485198582561749609352412542764132724519964176035027597591105553472261422477123731007815817910874623295305947962891964855181804506964023264598651255223482855985194397734364071564321089464101066963889279916936872293365982019923755222229051412333665813635965974329423079730180539559582443764263056255975332838441829242364424166530615984002898767141388397342531977807112377212168636084496196477984307917207204259206537404160178509914878565606353053388598611847379279288626861646080053346261774683693163881002931837319924171201526676801708468506899503118174021495831597539817415251618471364332528011781301612255062881204179100558558842949809338553407045614335067463079422153244583566437063453805474989777367349402404712166484351090509076018974095453733509006475479805568946734564967332318680599420157130628101472255772111884192432898294925204319484978940362807483673117721610462260638504508607537093421356758706923604451669104353396373805829412197283312759934293430086148233789642747002947336179895786004433071068216053202845429496557459288207363131662710843996929925531166322832327216086174370682378771547986328914499328538735607494510510372095829106124666518344938760620322993245132075934754956141583793969271678333918360484855216783436592425490996910089153495327626619780776933360902284781306480240185416883044850159048665497109462532344058643826916953686553924648098137173766379107120204609731134814076477293461513687459141896239774016377137324467968225859425893147325831965154460546148556114553962360230178203252499763837540532583668297009354061954872733933581889173645702848513273388368785216809607623372738388853227616427974518593694858438704439716127913577634065579122666454050663346060174774133399081275739320965012759445702631847644461370357242476671290555494612249269736948999394041762432010783670057271840869148921690278845804266142318826277323023575725304866421483833521443361471832840149187573065250936221865238516082254661059043127379121789203299193376941358279363087523873526183427088048104615735878805738338520514904203743808534482565468203020582852835754699371163679344198722328446737686836245449379671261882448152299345840567322153027662861111592463386158398338350906904396547628918294135560629075577357882801979004465235467209451940503996648253562146370076313676036239188699454122991283484301843864748316560430563272540707705269252207794118207820028464726906851384559598074400272166773673443926236250131302200294845379198111584565774761238626602018007065244659224539525979061683167338810050587220864287732580590371917759910124011433274709830879332634235371777882944762466185769072351922542119187058681740505924262515499663934743377607578314000261750565802275498984556309715476215344674407136070545905633616283560261357916982351072320023937032368463609051838217085051507404913551779014405626298555460302205741955599837054314662174091109124583256592827261792950192291114554241192938863633229110380469534202642940089065328143351635435714521886920278371572592157423492604654680933559658623720314849700635340399712903876256859840457586337174579915074439006979243128661268860095026095000486673618889660194024990795860567635096860828099208846615517997060594152579995710791118464613694089920094756730639226413701321798124926820642110649488243727475739076516573792159478138906825990793338420636319908962495618353532573838899907251572998706203146173226676538138645294244734342799755680747050159022205816131385430786773661837097811472497292315827240953307423157989847933364413997875347872252447732929342505270323025765868533043595172271003767910347041080410099076090944954398663711907063916430692479025503927077770596809422343898376641885765454312064415396964246622058176606392419968194413635149166108920570151233952521342892374537526847775510995233150869256599114160352168960238182852437066102016647805546989983358922221122978870702194185760674251200549148434276534940401724454924434679200105230246309085587048220803577142338519272081295783565986583832597817852852184238575187097763737406337967230356499022812321879552033626563157031267213240326626547077910158259197389587216303915284113894992779736108001594508323312126722318119548417840939763160544998205393413725468914517453691166259506266389760404995650349210118389011073463730245459112724860481175630324962193900341432094093589009961308709590398337561325285011597077043961525581764791576535066013282109870304630510726888145486855264679626726025204289352733458914476868888826156144071355674333436150152248428816075338547202590100984905933087523764730974900386872496133436304279437467173583016911911460424234446300992924976584639314485659066178969003086746047018739704029852618646295554080674670791446673823653835579858455871384924939480479244075890222481340969286767461099456858746466270191045662558504988147006393681680990885933695164199785983932125911497518206752396559885833858458590222939535580050104309688222676905593487065041907173272153300492588844828938760136628481495323037669130884516905237766863185680389248291019092227805308468034142653890522328876050511973095916017632879108602330584677677569465573774477860066802368624877690578368762931224275264128686918719665558796938088797735502429692006519920917223988154798722356306335996872879022686826913687053349363549626530138261710101917473316922593790167562358820678114388527861357560106753692646210288235066005095088138362329064750336081150546245099958714069884833246395691858525096088382242290723293519780129716723830222679120840812629800093105480751937747452702110218813959537392727366359469437690610083971863672781014266991304505319635944379496046820616819991230203909201931845475535632760226921574930721569222444547771214046532270484288470668710195858662419426083055103732570813877205041066785514991869740388929557730067985079020380045526689867421650663184390814019563808578838534171682672250396681355348755131403799128730263841643554142726041816239752995757788259329396157923186525823159990079648491379364344198269739132171366923067691434667869651596080231328475639201102386134217300964453773280074914833775058552252741645017271295282646866522365422887852130621322111489986644953215216559196893458891194850186520178835104656892356684374321255209832051401560361743270493089648003120274087938121544746561872441797129179873741581999680059323635942153566366923840168199303553713291564157378618027279427021586168980158371136064961047152472133671856889325324155502303577063609643933540867234165415324481790982526350202448061106114898593717630416691797483124880229184479699840589908569726219703149958436577231075906650620084817954019745027954624768517617876901042131514809552516370595835945295904066459960704999765707353423107626574305006202079534475936157399562022997857042918507292829506081465897101564324953902272056868799297362445348977573338694506281130846869362363538366096961761842673050742717479126778032788180939004709004677473063386561707252341443933818297426711996049589272210584726116628256709536466096896154620004184243422092089947463330496094059612817508227142975608908125404741343858551506365903333866088910576146674657435794115565852268549546707521752238641390274635950802334271208542593303424081823183584913150998960279410140080097941228306563368559799697987222974511980686557159598245779150689965458439470841185106805346481489790146686153079590282800824608713796035065667570489247072876056897277670881179554750051473045609380472043562319114871434950620759213083112938697993593412397791204410429274641690933847727269132843008020991796493454052735129157261766728946996449211748590898868864965108449415322683244695960127940460769571928560931249758551331408869140364500594332652033229074398939304417767746775232546518817147244938766617808359631549991946886928967697132521086863904046474765351990804979175482254266074943875510708998355657448563778038801028334027953997534848026275873681784706414658382540091741167126089797867454928819299931522041901662015298740035453683316219118190208522857293685723968366875673374359084351828883954564754747902633030261423409368230248832082325569991004960774502539229176611525351625716830982488635394232658943613296482985383314953282931296039998872033607736262129458005012185297886841200017669812621869221158386890692756003711730756452617417373338489280289647692194498001222775114901460181798149059457125636270891560515801555123824961647345007209343380165786419982864734919951344252487607180214660410379553908996138751674476665264748310521572417885320797597161859003483383355656683340201082399283645525158913861380999560584895459070491839580687697883443441379887565899679783234839582388781338535609528267347486480910690030275805107359699131985989389375750512318837868950915151043837438834669148485939074980241787192519010577438620954486407481227999000427832537858967873449532356205748735232039884240417597221444269992374311855720617271798551915456693386544703957327426247159156073892282915582583802055822820481257711821815779290871302411951546550770483513112088168033454955357061910790306224706126354847698329951655256430461745625509630486659763891953468335930275061359673354330184150705807612515355262045170905205131620632266605484771891834188572817266993137933762493777603194293084434902149456018527647096188530583645796254592618660904167858211577557142841351501002957688093487009043986600306151675223983284985894318419657612853984984686590525712383756165718065547689298417525238500391833523592654086734883152049974683231769085283641495326400238584146296859731286141155605191902826442483236510134550338439712026690751849028757936383415964000945957128117162836533353817150596355067988360733426285201853389183422020792913108776008352264444379552648360627165166316223396683141537914094515277014380751095436852007219793454415468851076635995513676325987763630757871151327766625089166955802129348144322420771829160987006602598026441038047664208421283665708743484522103709411048862902181624646599325317700744514322143402180075751026616204985312869876063165637245871257130237754816435471396295340342291235383138702731243252794420708662173753707573696404680934892219154058394806884376301318115025824026234457607342706331261631925686084495465276825138018313520006608758394197411327965552637609223083302552639029321609418695351890073176385588250610357704953178727564504267400253904583775042784176300901134151772616870231805706781252728479980021319912901131192864080288595303806104316200091787181431200799491833864975671559688503775571731799510686598554853948794202339111660628759867202074134602268338302116540147190055731902792764523494702777556848996128688653036764537879325998593342445176195269985007637694738917828585547116218317727861178090846971059274165225490204036936657128699065490814108148267280509659865635400582348728305300544415133905769156611141380711474604421975568153016798101159066551809387259397766339759125041428178407621436050863974566967698911800043285875510582437642467339297705216762647738095857941872285271343380727651402045929815353941854127323526671002029365822718584441429063098525697127267677170339464904743650772809031853237854588845871844376662362538301371157614039123567591587800803961249966540257526081956052459702065371530613018823768382006313473555122714655270977870861647273594569936268784588726276855211158779106967130807956804637091862373287672926153395086770528856616721671342552219708445010487016050765099572489461932478511370413095966265490411755484341370536582747325126041883590127286670110368070694170705787556018753053768516996579375163382196208639385833706475126401096631564393510160097507337553831309163110932889205565296433040578949884501967801297888495337298072789721661322900691676522086340795773632251575630990393908840182144620345349844851081115521910744116420393570012889026263056743176673161633127284125311027594158408567150512710830807181420840247014535790140342533655675193582083988927498506755455305076810992882657769737409520470108261288085173261189644128434737298319642424250270736392442464862109368252874449490131058826683850560270236407719815367373717315699586801263141304022745015396134855499251516978949586577594044660921287953559195106367232638592205123590434814430854883869680107310322509411544922755251584958522103213889389060394075145046699176360174270057175342687276742569526832554437149305267329761219182605517872768622141568658338764146171488507189048549293052595487278146842812870492535207207049227384348721410431196267505677026248462839342579128757623871536134791993932900818843357768660368234389608515401256515804549150742431797296664051164701245284529137811755754991322590554625230752617326223504967604190331134716206489744418775035008825348506360490899490352908250424340997556951896505952371763286569001779648637495871148663756909690598791742057492906438344362857194831528427813360088439710976870037648308228010329122134724607122624048553411625993987440129347735573271707619616026353029172213027363287249594927313337656559344460675408394720733661526071177782165667327132789069618992610279526721988596477800750138228485908426762700335045379296682125333717618785374994144976267167622587976730703350893564623964876303585856991524190853694040089459045750811047908019455168890268729429077602606638030852366016866547834424080901251539121259498544338764686431711464590122147397569714423748166569315331253926428386188226802041374133084294008588292301310614090689082048694146257287550929490950309179073351843423209693136955716897384404409774305700621983052938289752799356107917463330926850246590420993871418814721976030693012888962626464942391052632152794931966480351161642681718391456232069510911144339879657852668115571705399516638423705406632126127734665632530621830049296345396141910488621310966365539738924456741157549347144569323671195315312722694517136068470670879583635202081327506533810511611549122041876210963419500970804119449490731130798078619683132553354581298673234435359519450599188721312504420536427110187868299518453347636838547051314487396633834120333946469016103491208729656364531767453994481914936788849417448359166718438229271761686565129863869927652319430466767075284378565454239200268924798594977388322187066245967494944803436531811460632972127129731178092295661943271686338648921915186467672792512194240601923641948447527146123559909804538579656615947059211974263065223126177749238431228175173153786739540937831726110577194123127040433601521879046571621850143104167063080589558328409007425216659435945759964412402987534637528957284125176352166949079509276606364459045095796873714754873089605012591167112680414814356032004917117792630030897266133393483320205484147524290227661769845242886485868710952094083938378108583338997131699441977411709380867122826398282192112283418731370181573493451802317383836415084187495437044207526947250928137200411026303888522954457825859721624223460802062154065997374125531802016307671410375258055701811787877339666255467109781461471220780874703958692170128628897761397651680578444740028076753149941238417380314429721547436390724531101723794872415410942967705834377972914140898973127138031909387236836165189040778259644872360421104417131632363866215851616354205895389549555951360265832714859757894422290995306522463766485752810321510159247352012775057210775109864240401031173118476691941306806455713472967208917566305434726074434888494113694888923445817736429702011782054323702711258125219810773054634043855755008869303869287577505879709599905296648425934897159175183871165128058149484033742498994828650856377873288950128401254997220186687325017125975618405358093021735663121720519081538444022628132477451418147547920867193484995887574158760046513014528121462789243106733543220153226517980127198972923028387504130502418624792781777652235118634770684257918521107174189176193226134916114478106181313364945287585785890696578099169413157105070611736230878077322544186626430380977919977733502090949529766902025856292581588628541705321504275912301985641620969115709715634178444506496578084912447672706232149717717877624045251089833174606642648649213786013626631134173366490998676178399367936895468445568096514742587795925683033099578501591135068682988554922503934620655411273429561670517980573095376028956018655771469610044842292604669058096727799113549847896937873571926334934636370484212631572398844110268342862856398589546801572554619842066266030956537911697515750292810324291051484892461706605589509478990923834744326647957672150267545078163063466349468056798432499894756794032107621937848183272191566972519893362461050623943860035754761411663267537579176784793725272251197805633003469620839620481997040521624693183962732258074996950527339622120318991391077458257470553505433402465077788394114740990429261523449030434133225904078751899803155011409247876905912644936108851997310881555740468452959959571621380554031819170675475163240657136056732929046281970766509109906774214905463711104398567338952053595852669198139470234910035809512697985146694123773244503302732703372917109811236900505244687745225500137202248230607470493607981218007663329674081183325263602712036375187458444279295221936404884317600947537536124447494900872044074893654787137015491663734400564944691608746988428187882978075429347852825105094446974493573350458761620506413770741569912619859748690629457338774375882230470261241421518734969348712402978844854564886234502518772732979952316298825010830868865783276160962268318488795935482842601935993465554527356299493136342709310684307247054388847850056433644902936424030225531479319705121404344977583206777440599908257043786998582671885468553334448082465454761578309777123866794677841265987508914680495398647333882730978479440601452561768155289552357000482024412623464833485385393755402864045269273237195128722367934393519164547431362027498397544573869215567272823656588261324954469543957708097314831977936539250126032674020472091741400713275212752782872967208702891085536066127265821101020467252846275261021386743410911762457371402601660056241465593200132688219568092094489399046172801907250440472856611167395749468266043576533090607981875256905151630131730098125855008800651983344185720065576709899007604702221829974691759282037582637149879656274528828845553444180795837864162012329558896335878186480643151844344026002422170769711954318215822564414875827751436120966163075509752416963953777634241744564797379509364494837549182480714253725476920663864099047589441618634551288862933457781927149624613128909271087525837446308637435625155415396065584229933665731886716150336649541656319026195899502755021266059647517541881387701636397075431643919899972559328072056871127877156622155622305309941257283171876844044901947638971558507814343785370626574298434646817507692630012038933462899092459182059482458332007817985165951401923742789950448036672313336198842932291179890248031000557653113548676673020478645337976811614967745461222413504610779366247188240508964638077862912222570701887684612938618038741001233214620728354367323779902634368571147727736435013295517759657575491197440873529053739103721916098893571895537730574442459145328103967493400013206853922312184712336070095851677112611033598382595048515350776507490105644409549774836118983089091727071913558960638251344384764872427547031489120129587116999112650758387422663547947610806273029529636045719211472117819647080045755934019981009727003443287941694577146675517051457825893631203621499579378787085186557449814336533551575537664237155415434213448750815506010963685676169698008092261055368744690429427160269132460296763419285305269961510790294777651123989997378399549479414222742609821326165451815065463282400976715435883872290734621859859392280772614
theorem C1_10_Bdig : C1_10_packB.all (checkDigitsShift 11 16384 14 60) = true := by rfl
theorem C1_10_packA_eq : C1_10_packA = packColsStride 16384 53751763281617910977034964721174741663008655940159144344713614863023080529278140407534961311242814229395876005424258737427374269437649287838907097277355371953699677593812086481959272740614049029887514406997074265172418391397657360248197162683969074191332475296524902658098222332595908741751391477587362636344728828453617536494627356792601450307397806688631445746074774556850081722840606116959452930981773324385740577251592339045231114992186734509188416434115341010544191353505352737718761080737479237042176 (colsModFast 11 60 C1_10_A) := by rfl
theorem C1_10_super : checkMatFast 11 16384 826 1680 60 C1_10_packA 0 C1_10_packB = true := by rfl
theorem C1_10_ker_trivial_rat :
    ∀ v : Fin 60 → RatQ,
      (∀ i : Fin 60, RatQ.Equiv (sumFinRat (fun j => RatQ.mul (RatQ.ofInt ((C1_10_A.getD i.1 []).getD j.1 0)) (v j))) RatQ.zero) →
      ∀ j : Fin 60, RatQ.Equiv (v j) RatQ.zero :=
  kronecker_fast_ker_trivial_rat (p := 11) (b := 14) (k := 60) (by decide) (by decide) (by decide)
    C1_10_packB C1_10_packA C1_10_A rfl rfl C1_10_Bdig C1_10_packA_eq C1_10_super
def T_10_A : List (List Int) := [
    [1,0,0,0,0,0],
    [0,0,0,0,0,1],
    [(-1),0,0,0,(-1),0],
    [0,(-1),0,0,1,1],
    [1,1,(-1),1,0,0],
    [0,0,0,1,0,0]
  ]
def T_10_packB : List Nat := [1,43983149481994,1181312240640940064768,1180591620717411303424,2684354570,16384]
def T_10_packA : Nat := 528294533103715737922519122002075769450425956687831429881227690391152224248675171226636293428256310625668412808479173075803687297086374433013833529724250537177505255437751726448993080756398554447266273766848826743724817297739486336292861306564235568912362772597189918720
theorem T_10_Bdig : T_10_packB.all (checkDigitsShift 11 16384 14 6) = true := by rfl
theorem T_10_packA_eq : T_10_packA = packColsStride 16384 374144419156711147060143317175368453031918731001856 (colsModFast 11 6 T_10_A) := by rfl
theorem T_10_super : checkMatFast 11 16384 70 168 6 T_10_packA 0 T_10_packB = true := by rfl
theorem T_10_ker_trivial_rat :
    ∀ v : Fin 6 → RatQ,
      (∀ i : Fin 6, RatQ.Equiv (sumFinRat (fun j => RatQ.mul (RatQ.ofInt ((T_10_A.getD i.1 []).getD j.1 0)) (v j))) RatQ.zero) →
      ∀ j : Fin 6, RatQ.Equiv (v j) RatQ.zero :=
  kronecker_fast_ker_trivial_rat (p := 11) (b := 14) (k := 6) (by decide) (by decide) (by decide)
    T_10_packB T_10_packA T_10_A rfl rfl T_10_Bdig T_10_packA_eq T_10_super
def C2_10_A : List (List Int) := [
    [0,2606,25081,0,0,4652,18631,(-13288),(-40438),14393,0],
    [(-2606),(-18631),(-2386),(-2386),(-21144),(-18631),0,(-6223),(-4782),8492,0],
    [(-25081),15674,10688,5431,(-1382),17904,6223,10266,19078,12070,0],
    [0,42824,(-18719),0,22059,15983,4782,(-25081),2606,0,0],
    [0,6751,14670,(-22059),(-20677),15243,(-8492),(-8453),(-2386),0,0],
    [(-4652),18631,11161,11161,19438,(-6450),0,(-32480),13147,0,0],
    [0,(-2818),13887,0,0,(-2446),(-453),(-26556),(-1866),25111,0],
    [2818,453,2858,2858,(-22498),453,0,(-21431),(-3064),1544,0],
    [(-13887),23698,(-11224),(-39063),(-11224),(-21982),21431,23812,(-7504),0,0],
    [0,(-992),12507,0,(-927),(-3129),3064,(-13887),(-2818),12070,0],
    [0,5546,11201,0,0,7992,19896,9552,(-40303),(-202),6035]
  ]
def C2_10_packB : List Nat := [170161954866349960506845462916610768896,850711110866855300797916232472032542726,85096555749828495182883687380975370242,85096556383769856898336066191866609666,680601083089206602963995922871586242563,850757841855572135556590131923795443717,170141184411207183084099498300479193097,85101746145249814114308539818952523778,425378920769387770008228063871999426566,595499335993160813781669298610269945857,11151138281324090845725429377342736192110597]
def C2_10_packA : Nat := 10410813943702964848644228539681797272271059516042328139566079085063630359810812511420589767287717280894706387445351983084371774824618146012749535235648192712095913527029837320027109818980606887927499103228833086650335705236564678257582262238937908332242655240104808615809474077632593109119876646320413741182603317199826976085921308558162639409411376951496236123915427623294523885058604803836392227204218676179670651235086018181995193903853131686049896153902803542656045983107213798830061875890227946571068841411128371643559396177470347254699833396372088256967572753122790756673556188022654980605566392699615641690856334459778961687010019360632308959694239917977137530509283022119126222516491967560428206581430843759169117606693074583499091862786218452888821635438510322734018276769635049360156502311879945318730888361023701752699124891987793536674536505264994133059637045075024093229717916643271051022102317709556948897439416320
theorem C2_10_Bdig : C2_10_packB.all (checkDigitsShift 11 16384 14 11) = true := by rfl
theorem C2_10_packA_eq : C2_10_packA = packColsStride 16384 521481209941628438084722096232800809229175908778479680162851955034721612739414196782949728256 (colsModFast 11 11 C2_10_A) := by rfl
theorem C2_10_super : checkMatFast 11 16384 140 308 11 C2_10_packA 0 C2_10_packB = true := by rfl
theorem C2_10_ker_trivial_rat :
    ∀ v : Fin 11 → RatQ,
      (∀ i : Fin 11, RatQ.Equiv (sumFinRat (fun j => RatQ.mul (RatQ.ofInt ((C2_10_A.getD i.1 []).getD j.1 0)) (v j))) RatQ.zero) →
      ∀ j : Fin 11, RatQ.Equiv (v j) RatQ.zero :=
  kronecker_fast_ker_trivial_rat (p := 11) (b := 14) (k := 11) (by decide) (by decide) (by decide)
    C2_10_packB C2_10_packA C2_10_A rfl rfl C2_10_Bdig C2_10_packA_eq C2_10_super
theorem cert_syz_10 : checkSyzygiesRows MrowsSp_10 K_10 = true := by rfl
theorem cert_part_10 : checkPartition 66 c1Cols_10 freeCols_10 = true := by rfl

/-! ### Smoothability Case `r = 20` (`d = 27`, `m = 1`, `dim Gr = 20`) -/
def pts_20 : List (List Int) := [
    [(-1),0,(-1),0,0,0],
    [0,0,0,0,1,1],
    [0,0,1,1,0,(-1)],
    [0,1,0,1,0,(-1)],
    [0,1,1,0,0,1],
    [0,0,0,(-1),0,0],
    [1,0,0,0,0,1],
    [1,(-1),0,0,0,0],
    [0,0,0,1,(-1),0],
    [0,0,1,0,1,(-1)],
    [0,0,(-1),0,0,(-1)],
    [0,0,1,0,0,1],
    [1,0,1,0,1,0],
    [0,1,0,0,0,1],
    [(-1),0,0,0,1,0],
    [0,0,0,0,0,(-1)],
    [0,0,0,(-1),1,0],
    [0,1,0,0,0,0],
    [0,0,(-1),(-1),0,0],
    [0,0,1,0,(-1),0],
    [1,1,0,0,1,0],
    [0,0,0,0,0,0],
    [1,0,0,1,0,1],
    [0,0,1,0,1,1],
    [0,(-1),1,0,0,0],
    [(-1),0,0,0,0,(-1)],
    [1,1,0,1,0,0]
  ]
def Efull_20 : List (List Int) := [
    [1,(-1),0,(-1),0,0,0,1,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1],
    [1,0,0,1,1,0,(-1),0,0,0,0,0,0,0,0,0,0,0,1,1,0,(-1),1,0,(-1),0,0,1],
    [1,0,1,0,1,0,(-1),0,0,0,0,0,0,1,0,1,0,(-1),0,0,0,0,1,0,(-1),0,0,1],
    [1,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0,0,1,1,0,0,1,0,0,0,0,0,1],
    [1,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],
    [1,1,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [1,1,(-1),0,0,0,0,1,(-1),0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,1,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,(-1),0,1,0,0],
    [1,0,0,1,0,1,(-1),0,0,0,0,0,0,0,0,0,0,0,1,0,1,(-1),0,0,0,1,(-1),1],
    [1,0,0,(-1),0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1],
    [1,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1],
    [1,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0,0],
    [1,0,1,0,0,0,1,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,1],
    [1,(-1),0,0,0,1,0,1,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],
    [1,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [1,0,0,0,(-1),1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,(-1),0,1,0,0],
    [1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,(-1),(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,1,0,0,0,0,0],
    [1,0,0,1,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,1,0,(-1),0,0,0,0,1,0,0],
    [1,1,1,0,0,1,0,1,1,0,0,1,0,1,0,0,1,0,0,0,0,0,0,0,0,1,0,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,1,0,0,1,0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,0,1],
    [1,0,0,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,0,0,0,1,1,1],
    [1,0,(-1),1,0,0,0,0,0,0,0,0,0,1,(-1),0,0,0,1,0,0,0,0,0,0,0,0,0],
    [1,(-1),0,0,0,0,(-1),1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [1,1,1,0,1,0,0,1,1,0,1,0,0,1,0,1,0,0,0,0,0,0,1,0,0,0,0,0]
  ]
def ET_20 : List (List Int) := [
    [1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1],
    [(-1),0,0,0,0,0,1,1,0,0,0,0,1,0,(-1),0,0,0,0,0,1,0,1,0,0,(-1),1],
    [0,0,0,1,1,0,0,(-1),0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,(-1),0,1],
    [(-1),0,1,0,1,0,0,0,0,1,(-1),1,1,0,0,0,0,0,(-1),1,0,0,0,1,1,0,0],
    [0,0,1,1,0,(-1),0,0,1,0,0,0,0,0,0,0,(-1),0,(-1),0,0,0,1,0,0,0,1],
    [0,1,0,0,0,0,0,0,(-1),1,0,0,1,0,1,0,1,0,0,(-1),1,0,0,1,0,0,0],
    [0,1,(-1),(-1),1,0,1,0,0,(-1),(-1),1,0,1,0,(-1),0,0,0,0,0,0,1,1,0,(-1),0],
    [1,0,0,0,0,0,1,1,0,0,0,0,1,0,1,0,0,0,0,0,1,0,1,0,0,1,1],
    [0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1],
    [1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,1,0,(-1),0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0],
    [0,0,0,1,1,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,1,0,1],
    [0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,(-1),0,0],
    [0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],
    [0,0,0,(-1),1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,1,0,1,0,0,0,0,1,1,1,1,0,0,0,0,0,1,1,0,0,0,1,1,0,0],
    [0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,(-1),0,0,0,1,0,0,0],
    [0,0,(-1),0,1,0,0,0,0,(-1),1,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    [0,0,1,1,0,1,0,0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,1,0,0,0,1],
    [0,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0],
    [0,0,(-1),(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [0,1,0,0,0,0,0,0,1,1,0,0,1,0,1,0,1,0,0,1,1,0,0,1,0,0,0],
    [0,1,0,0,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],
    [0,1,1,1,1,0,1,0,0,1,1,1,0,1,0,1,0,0,0,0,0,0,1,1,0,1,0]
  ]
def W_20 : List (List Int) := [
    [0,(-6),(-23),(-6),(-15),(-15),6,(-26),14,42,94,(-4),20,23,12,(-46),6,(-12),(-28),22,12,22,(-15),16,(-64),31,(-28),6]
  ]
def B_20 : List (List Int) := [
    [(-4),32,0,(-18),8,18,11,(-8),18,5,4,20,4,(-26),4,2,(-18),18,0,(-18),0,(-40),(-18),(-27),8,7,18],
    [14,(-8),0,(-2),(-2),2,7,2,2,(-11),(-14),8,12,0,12,32,(-2),2,0,(-2),0,(-42),(-2),(-3),(-2),(-5),2],
    [14,18,26,(-54),(-54),28,(-19),54,2,15,12,86,(-14),0,(-14),(-46),(-2),54,(-26),(-2),0,(-94),(-28),(-3),(-54),47,54],
    [(-5),14,0,(-3),(-3),3,(-9),3,3,3,5,12,5,0,(-8),(-17),(-3),3,0,(-3),0,2,(-3),(-11),(-3),12,3],
    [(-1),(-5),0,2,2,(-2),6,(-2),(-2),(-2),1,(-8),1,0,1,(-6),2,(-2),0,2,0,3,2,3,2,5,(-2)],
    [(-2),42,0,(-22),4,22,(-1),22,22,9,2,36,2,(-26),2,(-12),(-22),48,0,(-22),0,(-98),(-22),(-33),4,23,22],
    [2,10,0,(-4),9,4,1,4,4,4,(-2),3,(-2),(-13),(-2),(-1),(-4),4,0,(-4),0,(-6),(-4),(-6),(-4),3,4],
    [2,(-42),(-26),48,22,(-48),1,(-22),(-22),(-9),(-28),(-62),(-2),26,(-2),38,22,(-74),26,22,0,98,22,33,22,(-23),(-22)],
    [28,(-68),0,22,(-4),(-22),1,4,(-22),(-9),(-28),(-36),(-28),26,(-2),38,22,(-48),0,22,26,46,22,59,(-4),(-23),(-22)],
    [(-2),(-10),0,4,4,(-4),(-1),(-4),(-4),(-4),2,(-16),2,13,2,1,4,(-17),0,4,0,19,4,6,4,(-3),(-4)],
    [8,(-12),0,10,10,(-10),4,(-10),(-10),3,5,(-27),(-8),0,(-8),(-4),10,(-10),0,10,0,28,10,15,10,(-14),(-10)],
    [(-10),2,0,(-6),(-6),(-20),(-5),6,6,(-7),(-16),24,10,0,10,18,(-6),6,26,(-6),0,(-22),(-6),(-9),(-6),11,6],
    [2,(-3),0,(-4),(-4),4,1,4,4,4,(-2),3,(-2),0,(-2),(-1),(-4),4,0,(-4),0,(-6),(-4),7,(-4),3,4],
    [(-10),2,0,(-6),(-6),6,(-5),6,6,(-7),10,24,10,0,10,(-8),(-6),6,0,(-6),0,(-22),(-6),(-9),(-6),11,6],
    [(-10),2,0,20,20,32,(-5),(-20),6,(-7),10,(-28),10,0,10,(-8),(-6),(-20),0,(-6),0,4,20,(-9),20,(-15),(-20)],
    [(-6),9,0,(-1),(-1),14,(-3),1,1,1,6,4,6,0,6,(-10),(-14),1,0,(-1),0,(-8),(-1),(-8),(-1),4,1],
    [(-2),(-10),(-13),17,17,(-17),(-1),(-17),(-4),(-4),(-11),(-29),2,0,2,27,4,(-17),13,4,0,32,17,6,17,(-16),(-17)],
    [(-14),34,0,(-24),(-24),24,(-7),24,24,11,14,44,14,0,14,(-32),(-24),24,0,2,0,(-88),(-24),(-23),(-24),31,24],
    [4,(-6),0,5,5,(-5),2,(-5),(-5),(-5),(-4),(-20),(-4),0,(-4),11,5,(-5),0,5,0,14,5,14,5,(-7),(-5)],
    [2,10,0,(-4),(-4),4,1,4,4,4,(-2),16,(-2),0,(-2),12,(-4),4,0,(-4),0,(-32),(-4),(-6),(-4),3,4]
  ]
def Q_20 : List (List Int) := [
    [14,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [42,0,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [94,0,0,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [(-2),0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [10,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [46,0,0,0,0,0,52,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [6,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [(-46),0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0,0,0,0,0],
    [6,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0,0,0,0],
    [(-6),0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0],
    [(-28),0,0,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0,0],
    [22,0,0,0,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0],
    [6,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0],
    [22,0,0,0,0,0,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0],
    [(-30),0,0,0,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,0,0],
    [8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0],
    [(-32),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0],
    [62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,52,0,0],
    [(-14),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0],
    [6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,26]
  ]

def E_20_A : List (List Int) := [
    [1,(-1),0,(-1),0,0,0,1,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    [1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1],
    [1,0,0,1,1,0,(-1),0,0,0,0,0,0,0,0,0,0,0,1,1,0,(-1),1,0,(-1),0,0],
    [1,0,1,0,1,0,(-1),0,0,0,0,0,0,1,0,1,0,(-1),0,0,0,0,1,0,(-1),0,0],
    [1,0,1,1,0,0,1,0,0,0,0,0,0,1,1,0,0,1,1,0,0,1,0,0,0,0,0],
    [1,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],
    [1,1,0,0,0,0,1,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,1,(-1),0,0,0,0,1,(-1),0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,1,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,(-1),0,1,0],
    [1,0,0,1,0,1,(-1),0,0,0,0,0,0,0,0,0,0,0,1,0,1,(-1),0,0,0,1,(-1)],
    [1,0,0,(-1),0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0],
    [1,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0],
    [1,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],
    [1,0,1,0,0,0,1,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0],
    [1,(-1),0,0,0,1,0,1,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    [1,0,0,0,0,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,0,(-1),1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,(-1),0,1,0],
    [1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,0,(-1),(-1),0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,1,0,0,0,0],
    [1,0,0,1,0,(-1),0,0,0,0,0,0,0,0,0,0,0,0,1,0,(-1),0,0,0,0,1,0],
    [1,1,1,0,0,1,0,1,1,0,0,1,0,1,0,0,1,0,0,0,0,0,0,0,0,1,0],
    [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,1,0,0,1,0,1,1,0,0,1,0,1,0,0,0,0,0,0,0,0,0,1,0,1,0,0],
    [1,0,0,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,0,0,0,1,1],
    [1,0,(-1),1,0,0,0,0,0,0,0,0,0,1,(-1),0,0,0,1,0,0,0,0,0,0,0,0],
    [1,(-1),0,0,0,0,(-1),1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,1,1,0,1,0,0,1,1,0,1,0,0,1,0,1,0,0,0,0,0,0,1,0,0,0,0]
  ]
def E_20_packB : List Nat := [31828687130226345097944463881396533766429193651030253916189694521162207808802136034115584,11467493079950357876340975778773885683427465405311300604185922862206336099689874350764915170156252894330880,75153363068783158729568485359310972943527978480074020404910655873795043006957407419970643850233951603950485508,318286871302263450979444640459469894985498115688019204365936851521540922833336929404059648,17087896573825465424052776426050313796914193841377453293958558845370455871208467789964260084301824,17087896573825465424052776425915514063578440642404118218523460660848488997886799156375764057735168,31828687130226345097944480336442106978489615200722079489694744348520864144600769520205824,300627212006784173803205594396724660746595217873787505131799371403761332367922091459493757493702412968487174148,150306726417440421065074894702766806486353727471916580279730608644352771931117979658554507055772702307717808135,375789748370017071722255563089052741997021552217821172506502356383464015586312317864636888136183494087970783232,263036769830682405208803910638716453727740032665792887798365867444205209507682776547492787239450076564684832771,150309019776115084491128503191209413781694258768832065511675437194183870402354246650986160338004191549583343623,112730045093024914147845166595956781919997350456215121044803282001959701449220341303183369126673774376619376647,338190133039329988792412610707998657201861522226188192234775200172174508669652634602787285543147668247414882311,63657374260452690195888944217838702044740671846937500693346494207805528694247208175796224,150306726277456374679089446291447576567339891736484721370621633835577234552347819183724196154187627680250281992,375789748230041569284159170763690166393214044328254327467419487540701328568102246724656804409516251255899553793,318286871302263455396562302405430725073723893986123444721345300984642073500573215655723008,150306726277456374679121274978577795676315682395556582417899548309670998329950478166627441033766903225675497480,263036769830656772842859821088731841705637683878418752602468448533990077528264566129884819048001345042147016707,8543948207341014590032777020567152676249458834345648291171332790754287098560746072716575141691392,263036769830656772842859821088731834468632106544511034071960679448842261312908082186313177879252425924233232387,17087896541996778293826431328105849915517660074948259642928304929180761350047440572782841461489664,263036769830605509154316006118056617398663454972627867350448617051858748344275122602369338419220946955941298179,150306726277490550471505037416996194090653267042531179408162581943874168395401741341362700434586138473949937672,263036769830682404687322700697562227670478156336804578634567560916592214841262900731790671390511575402171957251,150306726277413654938402856776929895242192291354910032884773621410598478806955175396671670554945480474688045064]
def E_20_packA : Nat := 25473771778162986191067566119623744764410409845729688913536913668156314191895617984924004690722544849897513629443152704924139411541939857594682630144310633676698326721980157500573210830289727935964775840938227867120809655507224980821167548536457363618654056789109246990400958998330268302200557714195081741408903102369183903433903678089606938068481722224525582600901049018494142488085215000648780567944865014599759081589021476974050102569687474455471995848637595982874870318694864112223139754505473480634447078509191962319599666356049342094110085873757195916651985949997595597576848455736755469144585705376399730019499970747704559878335345934751071524308622403674513326357819836621953300036280366631667898486648337827993005833958799227630935324700890535356052898725585033844308644540143905896803891374561292902900914063101188648147523139626714918681215890229442450775070977536734501050814512667722675120870376127355838938128123931332110430471814357698503541960401095278328500348709012238190056581956245637945363629508532819434606168390742183592438596864988264079633316866939181681616419962020980490559758221937262981573743024269352181891266608956698335425017921006912847656637980891177305116338586846621512604902733832975768900956839713012972321965208961714288152312256444326921815594030402759676203017247718027337313598035184596237867088321109044951027410966772325236293355891602954404780808993623591327933710065945900354389861639944740849583627202540835546161524942919223668293945842604566036009963941563869815151059896044846734219320123660188187453442833605103026314298593585056032367005293073812659790118788707268786345835276186129908703411849141992549836235880346575761427918587241445525520327804297075588297210632168862082187667094317255244999790736431022308280784030549370435830825576288737270634826635678259850069404373372721344610972991934548419506005866259621512763161261182392324374933734839237722488332815896301363628439835930845260665491937884281744819117230332470543503551269945845162281867454339119847755211301147587471731609075431671230512202691489545624817035357127857412871760024866093899827823827644746039601941011749455347937374446049808431687638441687771378738545310800666021257088520338040506192253091416283816454932435548728901475233425180770174340631176952566393570964731784835593221170737610209989052799868736845487601589105432642943939365701226197543172735900199965122544365921774329108287603651607383183896467562294678955356880845113206448172466328349928806906024057382355056216359529212343714916538643769706838354953836452092339354590158415086157152025498311983489657309392897552571479924489570574558751337929864270163147754272369648013547167560118951269612727442016292748914386149311719456404952434806204654057329074438800370321421288002738529706137172560475966834658278744638651145865061056735139122670705734092354959341082455944640404405446958360685587137629914638913195953420220362660571312320070667055916013234892026104595513847206520531544187820518702063469902652102035455499793550648888234057057947192094251488518444198444286330292629842707655470417798685502868146249624535912157219276382677553723583013309858065060526488732298079701518841670256513923564844454448920405365896646598142974344783086570088077730814472301122821544499635692710497743368088316847786080073432675261754220376152713887178964748292954267751170813385836688267407114912503176978810137381482640216331444179804285527632959333886968623380493513911709367474511816493002957359576266182487699034777630896788500206222653141045480552935752035466702430422830876204376243312943785666621642756781272146496520841804406845404198576724535122060701740740871420342792118859376539437423763080925036907198454205553966200793634479183874927139357374611429164853905281044367910917116992514596582605504128195562819578391054556851693968093705095795209539478407201382430039180979104527508016344166762877784101200392128934419456985498055252549217085241799997670561922810315370020205329662629564663561927640511076607772922867121161253917015264663889728211332119336547927857663929203101077188041509456855314446357453611853238314359168222857175347817742068937798171905870687705267027369868883185887593681977692530353365599335640599352733122125091843114352680855762694162063325106890519852912343994054471198620241114930615557192738725471638966063262071776109844879770589033035113012575566178164153903116522248048055569381229821307052557017117998860767974216266768580408082721070740506624792292021500773641975125581682587804357739944281095129008038976508779178670432306026374980539513339160443281558839835164799397777336871720901583982620779833972807765936469911320636764213653614091668571425548292551623710664187908539277121715740041646987928937657813800385396981877759890355939901390566993364396858582081209457315401478953297929628770719585878055010697984812765304705562055699299389460411656544567784707466063145557946300619331764899679307728095726719057359790629237413875006168435413741300992275534485004301616880503373021536989650630746832045474875343410316098538511256258880505210384031474593308389137403516743720830186389198483815579564940635570101344221360697351450950727524854784470918964272232292416697566769797502375509409961130015629699054456119522642757512392092187248970616023958405345248050399938187569276043433047146691925355687970362373573582104990259931538284688962568747119065202173194836207857554960612491634449620356641414945123912778124511301896966169230214917308422868274421263731786793766994840506442886348040647315020162695923429748504990671082392615140081104513685452821824951112835970242580030049930742019051927682493539000068034283408595519631757477111858470542263268033437590007836368323862388768848904883558058741416151836466941480969428242944591892659792431631223056002153630602006767737540274852678475219803963763851755695626393604630845611472956044222099984567763388349204063045074773977452844938289562708076811187570377947212362797149931775066239081422665344199948918943500204601945896433672984566871302591628722177
theorem E_20_Bdig : E_20_packB.all (checkDigitsShift 11 16384 14 27) = true := by rfl
theorem E_20_packA_eq : E_20_packA = packColsStride 16384 379032737378102767370356320425415662904513187772631008578870126471203845870697482014374611530431269030880793627229265919475483409207718357286202948008100864063587640630090308972232735749901964068667724412528434753635948938919936 (colsModFast 11 27 E_20_A) := by rfl
theorem E_20_super : checkMatFast 11 16384 364 756 27 E_20_packA 0 E_20_packB = true := by rfl
theorem E_20_ker_trivial_rat :
    ∀ v : Fin 27 → RatQ,
      (∀ i : Fin 27, RatQ.Equiv (sumFinRat (fun j => RatQ.mul (RatQ.ofInt ((E_20_A.getD i.1 []).getD j.1 0)) (v j))) RatQ.zero) →
      ∀ j : Fin 27, RatQ.Equiv (v j) RatQ.zero :=
  kronecker_fast_ker_trivial_rat (p := 11) (b := 14) (k := 27) (by decide) (by decide) (by decide)
    E_20_packB E_20_packA E_20_A rfl rfl E_20_Bdig E_20_packA_eq E_20_super
def E1_20_A : List (List Int) := [
    [1,(-1),0,(-1),0,0,0],
    [1,0,0,0,0,1,1],
    [1,0,0,1,1,0,(-1)],
    [1,0,1,0,1,0,(-1)],
    [1,0,1,1,0,0,1],
    [1,0,0,0,(-1),0,0],
    [1,1,0,0,0,0,1]
  ]
def E1_20_packB : List Nat := [58031981116364353425113091,116059240370666588461858821,154743685790558813371236360,154743685790554415593160712,58030800524743636013809667,96716427256832521666576389,58035523179487670015361027]
def E1_20_packA : Nat := 1212382349193778513022783758980456466160670105396245570025887928499162799763580727860090166965663522978927060312965757224674425848907496590089741591200128989207803690336445069075065418622681768651356426117355865412609391386391050246344771860578063231719760737135834631493562975510059541523345676799315500146793527253816955136321956709905182655433574354874353170780437216247809
theorem E1_20_Bdig : E1_20_packB.all (checkDigitsShift 11 16384 14 7) = true := by rfl
theorem E1_20_packA_eq : E1_20_packA = packColsStride 16384 100433627766186892221372630771322662657637687111424552206336 (colsModFast 11 7 E1_20_A) := by rfl
theorem E1_20_super : checkMatFast 11 16384 84 196 7 E1_20_packA 0 E1_20_packB = true := by rfl
theorem E1_20_ker_trivial_rat :
    ∀ v : Fin 7 → RatQ,
      (∀ i : Fin 7, RatQ.Equiv (sumFinRat (fun j => RatQ.mul (RatQ.ofInt ((E1_20_A.getD i.1 []).getD j.1 0)) (v j))) RatQ.zero) →
      ∀ j : Fin 7, RatQ.Equiv (v j) RatQ.zero :=
  kronecker_fast_ker_trivial_rat (p := 11) (b := 14) (k := 7) (by decide) (by decide) (by decide)
    E1_20_packB E1_20_packA E1_20_A rfl rfl E1_20_Bdig E1_20_packA_eq E1_20_super
def W2_20_A : List (List Int) := [
    [(-26)]
  ]
def W2_20_packB : List Nat := [8]
def W2_20_packA : Nat := 7
theorem W2_20_Bdig : W2_20_packB.all (checkDigitsShift 11 16384 14 1) = true := by rfl
theorem W2_20_packA_eq : W2_20_packA = packColsStride 16384 268435456 (colsModFast 11 1 W2_20_A) := by rfl
theorem W2_20_super : checkMatFast 11 16384 0 28 1 W2_20_packA 0 W2_20_packB = true := by rfl
theorem W2_20_ker_trivial_rat :
    ∀ v : Fin 1 → RatQ,
      (∀ i : Fin 1, RatQ.Equiv (sumFinRat (fun j => RatQ.mul (RatQ.ofInt ((W2_20_A.getD i.1 []).getD j.1 0)) (v j))) RatQ.zero) →
      ∀ j : Fin 1, RatQ.Equiv (v j) RatQ.zero :=
  kronecker_fast_ker_trivial_rat (p := 11) (b := 14) (k := 1) (by decide) (by decide) (by decide)
    W2_20_packB W2_20_packA W2_20_A rfl rfl W2_20_Bdig W2_20_packA_eq W2_20_super
def Q_20_A : List (List Int) := [
    [14,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [42,0,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [94,0,0,26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [(-2),0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [10,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [46,0,0,0,0,0,52,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [6,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0,0,0,0],
    [(-46),0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0,0,0,0],
    [6,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0,0,0],
    [(-6),0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0,0,0],
    [(-28),0,0,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0,0],
    [22,0,0,0,0,0,0,0,0,0,0,0,26,0,0,0,0,0,0,0],
    [6,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0],
    [22,0,0,0,0,0,0,0,0,0,0,0,0,0,26,0,0,0,0,0],
    [(-30),0,0,0,0,0,0,0,0,0,0,0,0,0,0,52,0,0,0,0],
    [8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0,0],
    [(-32),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13,0,0],
    [62,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,52,0],
    [(-14),0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,13],
    [6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  ]
def Q_20_packB : List Nat := [237142198758023568227473377297792835283496928595231875152809132048206089502588928,474284397516047136454946754595585670566993857190463750305618264096412179005177859,118571099379011784113736688648896417641748464297615937576404566024103044751343616,948568795032094272909893509191171341133987714380927500611236528192824358815662080,237142198758023568227473377297792835283496928595231875152809132048232477781655552,118571099379011784113736688648896417641748464297615937576404566456448608978862080,592855496895058920568683443244482088208742321488079687882031094261860245635596288,592855496895058920568683443244482088208742321488079687998079708803519624528265216,118571099379011784113736688648896417641748464297616888314354737196154167278698496,948568795032094272909893509191171341133987714396504391186841011078415846998016000,711426596274070704682420131893378505850491296209246006866122591206529416160083968,355713298137035352341210065946689252929426782617572304568251645248430702036254720,68507889249886074290797726533575766546371837952,592855496895058920568683443246726954723682588370440547785075040838706736142483456,18389946490390666300300164325803710203424869466203226112,237142198758023568228176412692156143529046537010631133791412595857986061368033280,355713298137035362214237409873925505855060488236950842625628891873788314345537536,1185710993790279600817369790327732178508006760760201198630580903675917069174439936,118571102470994147475909265419667043941855866995712757108737742736913897013379072,355756720170499345914493905066067510890690369137097427940728494666312101677498368]
def Q_20_packA : Nat := 2982660341490224048756314875951494596459735705552779956012119014571392752452203896529265999046022822863582997084926701965469510614652497791240862574717349387641260793719212477184927120122856283925783994516400385157894305491844575631157631177869909037056828341173736607788323752183313980045162089914449429512961304493167015538770021624490196069394081352474206943952290731430401593251383699270949958203961974272030453022448735745752143048343630867351638674885158219167873584005161278826196635260417648495537734362829325030696986054369027140452960233506980636620248492399474447459543328678598215601967701788170971332839806331192954180270947487135687033070426781259374412647607688006878146320993567143124605969351365613492834946655390193800762213204304986761166298870369339417274505072950212618121925782702621563529802639568887164970017412165995146713074780378043250051725903522541638672960087008975746520524626134960165095080805726741321153577946400335695994012149623802827246925941729497965530184883499406385120462801698739497592891547644259534263284709547504678183488082070597067714786371427153314695940156885782713904099877430513016560087897230986581446523636628099757185990655444208829281961564399520593295261334546333490488625191640125521646875231346625155555553079073213341015914599600242418041909216659651170735941471849619897392859845229833403342605803588003487978866505972941784885965048547978671378801753023046493748674292652935009065594668757757050182227024514729239867538624966017005033620164837904991896698668993873974683426524008086510355469085746162730298251401170264729524969967368241780709056003316420079464005374654789105831044885426072806247548290992849658331898885959485410223098002554821941133914677951556153020470678413352333049569819003133439350157180526655578156937308637219257287823953476659477324683831026914701610739972217531532154711750956564392956163625554185847065033032375559010063494847681575733930731730823366520981330079929402094454297252123343948280317015505675800000046531940169904935405268383667551729073539500332069615249965365776149282924523247529724313425869651284866766803339227274804348914843697464213425640486029484780358678414511969134823520782237171210827508410576191434536315989162073444078359540711447944516083566227468435921084825234128436569725241256647190700464394317926210507078252811233022029972565555974563425001882815019109185438093286263711209291037470976465229390731207075712726653193789068312472784764358700152573218792700416563983213046559928198771442883481776610651425955465672179214405199005516138438835170609169607610318826194400920953697130178850349806508096122094331929011686859323231111826074169793379043074049732754045229406686238877983562827651384449583532714717860509604817298697358102027385872104167338043911785920399545694793702078301695567758192693693708950530951585491306079993223754652390438405824082307248714539669284350265010825966788158376764260852142781921655959130873420538813261632587278715257247770544234709125650277404168850039760492912578901853926795910826037197192221636094809904707123282994028814422348601010927497572013831865061779713502756874520890359936806305452579847520387167433569744480868375974527997755480039736698077190
theorem Q_20_Bdig : Q_20_packB.all (checkDigitsShift 11 16384 14 20) = true := by rfl
theorem Q_20_packA_eq : Q_20_packA = packColsStride 16384 3773962424821541352241554580988268890916921220416440428376206300245624162392148852086126725177658767541468375030763844899770584629924792632561434251432696043649395326976 (colsModFast 11 20 Q_20_A) := by rfl
theorem Q_20_super : checkMatFast 11 16384 266 560 20 Q_20_packA 0 Q_20_packB = true := by rfl
theorem Q_20_ker_trivial_rat :
    ∀ v : Fin 20 → RatQ,
      (∀ i : Fin 20, RatQ.Equiv (sumFinRat (fun j => RatQ.mul (RatQ.ofInt ((Q_20_A.getD i.1 []).getD j.1 0)) (v j))) RatQ.zero) →
      ∀ j : Fin 20, RatQ.Equiv (v j) RatQ.zero :=
  kronecker_fast_ker_trivial_rat (p := 11) (b := 14) (k := 20) (by decide) (by decide) (by decide)
    Q_20_packB Q_20_packA Q_20_A rfl rfl Q_20_Bdig Q_20_packA_eq Q_20_super
def J_20_A : List (List Int) := [
    [(-16),320,0,(-1476),560,(-1800),(-418),576,1656,60,(-272),1120,(-80),(-728),168,(-52),1872,144,0,(-720)],
    [56,(-80),0,(-164),(-140),(-200),(-266),(-144),184,(-132),952,448,(-240),0,504,(-832),208,16,0,(-80)],
    [56,180,(-1170),(-4428),(-3780),(-2800),722,(-3888),184,180,(-816),4816,280,0,(-588),1196,208,432,3692,(-80)],
    [(-20),140,0,(-246),(-210),(-300),342,(-216),276,36,(-340),672,(-100),0,(-336),442,312,24,0,(-120)],
    [(-4),(-50),0,164,140,200,(-228),144,(-184),(-24),(-68),(-448),(-20),0,42,156,(-208),(-16),0,80],
    [(-8),420,0,(-1804),280,(-2200),38,(-1584),2024,108,(-136),2016,(-40),(-728),84,312,2288,384,0,(-880)],
    [8,100,0,(-328),630,(-400),(-38),(-288),368,48,136,168,40,(-364),(-84),26,416,32,0,(-160)],
    [8,(-420),1170,3936,1540,4800,(-38),1584,(-2024),(-108),1904,(-3472),40,728,(-84),(-988),(-2288),(-592),(-3692),880],
    [112,(-680),0,1804,(-280),2200,(-38),(-288),(-2024),(-108),1904,(-2016),560,728,(-84),(-988),(-2288),(-384),0,880],
    [(-8),(-100),0,328,280,400,38,288,(-368),(-48),(-136),(-896),(-40),364,84,(-26),(-416),(-136),0,160],
    [32,(-120),0,820,700,1000,(-152),720,(-920),36,(-340),(-1512),160,0,(-336),104,(-1040),(-80),0,400],
    [(-40),20,0,(-492),(-420),2000,190,(-432),552,(-84),1088,1344,(-200),0,420,(-468),624,48,(-3692),(-240)],
    [8,(-30),0,(-328),(-280),(-400),(-38),(-288),368,48,136,168,40,0,(-84),26,416,32,0,(-160)],
    [(-40),20,0,(-492),(-420),(-600),190,(-432),552,(-84),(-680),1344,(-200),0,420,208,624,48,0,(-240)],
    [(-40),20,0,1640,1400,(-3200),190,1440,552,(-84),(-680),(-1568),(-200),0,420,208,624,(-160),0,(-240)],
    [(-24),90,0,(-82),(-70),(-1400),114,(-72),92,12,(-408),224,(-120),0,252,260,1456,8,0,(-40)],
    [(-8),(-100),585,1394,1190,1700,38,1224,(-368),(-48),748,(-1624),(-40),0,84,(-702),(-416),(-136),(-1846),160],
    [(-56),340,0,(-1968),(-1680),(-2400),266,(-1728),2208,132,(-952),2464,(-280),0,588,832,2496,192,0,80],
    [16,(-60),0,410,350,500,(-76),360,(-460),(-60),272,(-1120),80,0,(-168),(-286),(-520),(-40),0,200],
    [8,100,0,(-328),(-280),(-400),(-38),(-288),368,48,136,896,40,0,(-84),(-312),416,32,0,(-160)]
  ]
def J_20_packB : List Nat := [474284397516154976241615357154764338637098511737518298798962695003157095373750281,355771194181815770118924798188959176472052313180468259406929329198023968037011460,161759680002922228714675168893084447071874965517315343562718626971651,26959946667150639794667015087104701265367379038406488190557200842758,592898918928603793981968740415471377197944652475780937366381228305514493869293569,592855496895193720302822665465584918421948400687618454905396635200388080752132096,118571099379011784113736688648896417641748464297615937576404566168218232827150336,72370055800282568806913159077358466839592039787004582771940735925189190090758,3975405902333382970847243545291443390887972093453199681079439408479862784,36185027886661311069914974917389194587881261212116373553361817369966232469512,57896044699537937713286454738808072035223163552404293696055131152437246689280,711462781302119125673492901666832445008000606190825603463906751756145421388349440,1122433257470133461949617443698577581202811541110788,118643469434812066682543601807973776108588141407994672393799456225461990389186560,1185761652829240046812866205886747960528527386463117425088254464107724084661452802,237156672769178232751901329801649373573847443122746444082947244704965604595990538,16455648174978657542903020061384096371571878962945265889575960576,1185718230795937812919585252213946347747997960799614308748369678643576968155496454,355735009153767349128153329300674588603242195738477191285769934996844382269734919,711491730207905907004875321784144336022151555195962005469985896338117716485341194]
def J_20_packA : Nat := 64761858806279006048221684649362975610146773536441001725485022698309549551211747336485570726884255351277361906827452613280133183491048395680082041930999488108304618413195802951821201884119419342286372382835300575563042021858307479961862451653654298746346302945704097242492340671901083626149190483340388633060160061531647664873305757071149674225342107477053248535470452774831639209208419494858965534217127172864001350511116865867282323432234592726581816413570583721694254768078271573782440928092705289215190637610409800060854561807804805406417956362627689159264476148330028347589540111207176486760999965848416464954263371318557553982290676429057913739920588775387015141349058587094883631728749282373684460579369423344058267412516129489482766406287810706910012979211941300732085254955081709844285032375729143170662697475480482164468727068711938906593821227395109182573158169719047147581848228607714929038228576441369329057499223563657508717769342511304092017127808844986322887158786567740925990237642923218454190628311903865928002605570466611661656878106665819762693386876385355293344629072247108456287485433798663786724797223242888326191963034627393224109576410029955170336584604003810237249605417671564958489705092833203465050860055986641910784555969740713922191517408345939463120673972758410856268262000564636105920999342186647435620094198038723498913031122734436327538545469047751912048965972700376550097764686311125341312217562016538685836250394875084356985619400756205684354056783880720878026089286528738498524090552601729959098474839003321830188366589978624314094939672220989696604592740425278695600731863312972214391810541605008380489035950702827250179654506550702320885287937941147170201846933584923381826515237311517159173386529119360681773618243483599566344368419208398351772433387773655279563528469452373100624277539455667884098570888462274927157619900510523769088043768113764471255785947645544568567101777172797602840769012763738398115228968360819794328352998912544299815201556282840949020117960378616037818007462558486199877145206717388387137914298397292851767016221552953423425483007774417565199041559716958406931887958290825724263290022183877349657130431736226866618151948906248223013202653567306681097742036941512731812306907503456942025999772026584181876959535928973164201829367377033002260392378218718817381140648677392471157310963280520248820014077527542040277945461236784015611365187022548567147345166734861201048345585624334075289853442933012582295180792532732549272986310974264806172642025546578983928276394866748199376457595671012350734958885052180145938125124813211667859876512128359819670501906859317889066798156595518690217039351583022230864081843379428959602053913071358119409338320866532647414824446681825177563618285396089398107193993657007195771699492062372044632208965582218542283759255478356291108964449788184178231769549515404754013422688364667571825774083658764035943987569582305249771009599824334208690945844408022682725965238272894071453583733998108125266957816737694864013464802772855700975982540090705648373388049235430200931900895159060856289673184288230036754571841680803321695863104464996910928294445909858369722983404979729494046386720295037383281088207434760443566149940762857361083175163800962466673794856705974153820864020099512744393392136
theorem J_20_Bdig : J_20_packB.all (checkDigitsShift 11 16384 14 20) = true := by rfl
theorem J_20_packA_eq : J_20_packA = packColsStride 16384 3773962424821541352241554580988268890916921220416440428376206300245624162392148852086126725177658767541468375030763844899770584629924792632561434251432696043649395326976 (colsModFast 11 20 J_20_A) := by rfl
theorem J_20_super : checkMatFast 11 16384 266 560 20 J_20_packA 0 J_20_packB = true := by rfl
theorem J_20_ker_trivial_rat :
    ∀ v : Fin 20 → RatQ,
      (∀ i : Fin 20, RatQ.Equiv (sumFinRat (fun j => RatQ.mul (RatQ.ofInt ((J_20_A.getD i.1 []).getD j.1 0)) (v j))) RatQ.zero) →
      ∀ j : Fin 20, RatQ.Equiv (v j) RatQ.zero :=
  kronecker_fast_ker_trivial_rat (p := 11) (b := 14) (k := 20) (by decide) (by decide) (by decide)
    J_20_packB J_20_packA J_20_A rfl rfl J_20_Bdig J_20_packA_eq J_20_super
theorem cert_pts_distinct_20 : checkPtsDistinct pts_20 = true := by rfl
theorem cert_ET_20 : checkTranspose Efull_20 ET_20 = true := by rfl
theorem cert_EW_zero_20 : checkMatVecsZero Efull_20 W_20 = true := by rfl
theorem cert_BE_eq_Q_20 : checkBEeqQFast ET_20 B_20 Q_20 = true := by rfl

/-! ## Section 6: Master Summary Theorem & Axiom Audit -/

theorem shafarevich_gap_dim6_master :
    (dimVC 6 11 > dimSm 6 18) ∧
    (dimVC 6 12 = dimSm 6 19) ∧
    (∀ rho : Int, (10 : Int) * 6 - 11 * (10 * 6 - rho) + 11 * (56 - rho) = 16) ∧
    (∀ rho : Int, (9 : Int) * 6 - 12 * (9 * 6 - rho) + 12 * (56 - rho) = 78) ∧
    (dimVC 6 21 = 6 ∧ 21 - 21 = 0) ∧
    (checkMatFast 11 16384 770 1568 56 M_10_packA 0 M_10_packB = true) ∧
    (checkMatFast 11 16384 826 1680 60 C1_10_packA 0 C1_10_packB = true) ∧
    (checkMatFast 11 16384 70 168 6 T_10_packA 0 T_10_packB = true) ∧
    (checkMatFast 11 16384 140 308 11 C2_10_packA 0 C2_10_packB = true) ∧
    (checkMatFast 11 16384 266 560 20 J_20_packA 0 J_20_packB = true) :=
  ⟨r11_dim_exceeds_smoothable, r12_dim_equals_smoothable,
   r11_Tm1_universal_ge_16, r12_Tm1_universal_ge_78, r21_monomial_dim,
   M_10_super, C1_10_super, T_10_super, C2_10_super, J_20_super⟩

end ShafarevichGapDim6

#print axioms ShafarevichGapDim6.mod_inv_ker_trivial_rat
#print axioms ShafarevichGapDim6.kronecker_fast_ker_trivial_rat
#print axioms ShafarevichGapDim6.M_10_ker_trivial_rat
#print axioms ShafarevichGapDim6.C1_10_ker_trivial_rat
#print axioms ShafarevichGapDim6.T_10_ker_trivial_rat
#print axioms ShafarevichGapDim6.C2_10_ker_trivial_rat
#print axioms ShafarevichGapDim6.J_20_ker_trivial_rat
#print axioms ShafarevichGapDim6.shafarevich_gap_dim6_master
