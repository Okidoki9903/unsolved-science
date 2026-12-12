/-
  Complete Negative Resolution (Disproof) of Problem 3 from:
    Oswaldo Lezama, "Some open problems in the context of skew PBW extensions
    and semi-graded rings", Communications in Mathematics and Statistics 9 (2021),
    347-378 (arXiv:1908.04880), Section 3.1 (Problem 3),
  and refutation of the underlying Theorem 5.2 (Quillen-Suslin theorem) of:
    V. Artamonov, O. Lezama, and W. Fajardo, "Extended modules and Ore extensions",
    Communications in Mathematics and Statistics 4(2) (2016), 189-202 (arXiv:1503.02056).

  Pure Lean 4 (v4.36.0), Init-only, zero external imports, zero custom axioms.
-/

namespace SkewPBWDisproof

/-! ## Part 1: Fields and Field Automorphisms -/

class FieldStruct (K : Type) where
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
variable {K : Type} [FieldStruct K]

def fzero : K := FieldStruct.zero
def fone : K := FieldStruct.one
def fadd (a b : K) : K := FieldStruct.add a b
def fneg (a : K) : K := FieldStruct.neg a
def fsub (a b : K) : K := FieldStruct.add a (FieldStruct.neg b)
def fmul (a b : K) : K := FieldStruct.mul a b
def finv (a : K) : K := FieldStruct.inv a

theorem fadd_assoc (a b c : K) : fadd (fadd a b) c = fadd a (fadd b c) := FieldStruct.add_assoc a b c
theorem fadd_comm (a b : K) : fadd a b = fadd b a := FieldStruct.add_comm a b
theorem fzero_add (a : K) : fadd fzero a = a := FieldStruct.zero_add a
theorem fadd_left_neg (a : K) : fadd (fneg a) a = fzero := FieldStruct.add_left_neg a
theorem fmul_assoc (a b c : K) : fmul (fmul a b) c = fmul a (fmul b c) := FieldStruct.mul_assoc a b c
theorem fmul_comm (a b : K) : fmul a b = fmul b a := FieldStruct.mul_comm a b
theorem fone_mul (a : K) : fmul fone a = a := FieldStruct.one_mul a
theorem fleft_distrib (a b c : K) : fmul a (fadd b c) = fadd (fmul a b) (fmul a c) := FieldStruct.left_distrib a b c
theorem fzero_ne_one : (fzero (K := K)) ≠ fone := FieldStruct.zero_ne_one
theorem fmul_inv_cancel {a : K} (ha : a ≠ fzero) : fmul a (finv a) = fone := FieldStruct.mul_inv_cancel a ha

theorem fadd_zero (a : K) : fadd a fzero = a := by
  rw [fadd_comm, fzero_add]

theorem fadd_right_neg (a : K) : fadd a (fneg a) = fzero := by
  rw [fadd_comm, fadd_left_neg]

theorem fmul_one (a : K) : fmul a fone = a := by
  rw [fmul_comm, fone_mul]

theorem fright_distrib (a b c : K) : fmul (fadd a b) c = fadd (fmul a c) (fmul b c) := by
  rw [fmul_comm, fleft_distrib, fmul_comm c a, fmul_comm c b]

theorem fadd_left_cancel {a b c : K} (h : fadd a b = fadd a c) : b = c := by
  have h1 := congrArg (fadd (fneg a)) h
  rw [← fadd_assoc, ← fadd_assoc, fadd_left_neg, fzero_add, fzero_add] at h1
  exact h1

theorem fmul_zero (a : K) : fmul a fzero = fzero := by
  apply fadd_left_cancel (a := fmul a fzero)
  rw [← fleft_distrib, fadd_zero, fadd_zero]

theorem fzero_mul (a : K) : fmul fzero a = fzero := by
  rw [fmul_comm, fmul_zero]

theorem fneg_eq_of_add_eq_zero {a b : K} (h : fadd a b = fzero) : fneg a = b := by
  apply fadd_left_cancel (a := a)
  rw [fadd_right_neg, h]

theorem fneg_zero : fneg (fzero (K := K)) = fzero :=
  fneg_eq_of_add_eq_zero (fzero_add fzero)

theorem fneg_neg (a : K) : fneg (fneg a) = a :=
  fneg_eq_of_add_eq_zero (fadd_left_neg a)

theorem fneg_add (a b : K) : fneg (fadd a b) = fadd (fneg a) (fneg b) := by
  apply fneg_eq_of_add_eq_zero
  rw [fadd_assoc, ← fadd_assoc b (fneg a) (fneg b),
      fadd_comm b (fneg a), fadd_assoc (fneg a) b (fneg b),
      fadd_right_neg, fadd_zero, fadd_right_neg]

theorem fmul_neg (a b : K) : fmul a (fneg b) = fneg (fmul a b) := by
  symm
  apply fneg_eq_of_add_eq_zero
  rw [← fleft_distrib, fadd_right_neg, fmul_zero]

theorem fneg_mul (a b : K) : fmul (fneg a) b = fneg (fmul a b) := by
  rw [fmul_comm, fmul_neg, fmul_comm]

theorem fneg_mul_neg (a b : K) : fmul (fneg a) (fneg b) = fmul a b := by
  rw [fneg_mul, fmul_neg, fneg_neg]

theorem fsub_def (a b : K) : fsub a b = fadd a (fneg b) := rfl

theorem fsub_self (a : K) : fsub a a = fzero := fadd_right_neg a

theorem fsub_eq_zero {a b : K} (h : fsub a b = fzero) : a = b := by
  have h1 := congrArg (fun x => fadd x b) h
  change fadd (fadd a (fneg b)) b = fadd fzero b at h1
  rw [fadd_assoc, fadd_left_neg, fadd_zero, fzero_add] at h1
  exact h1

theorem fsub_ne_zero {a b : K} (h : a ≠ b) : fsub a b ≠ fzero :=
  fun h0 => h (fsub_eq_zero h0)

theorem finv_mul_cancel {a : K} (ha : a ≠ fzero) : fmul (finv a) a = fone := by
  rw [fmul_comm, fmul_inv_cancel ha]

theorem fmul_eq_zero {a b : K} (h : fmul a b = fzero) : a = fzero ∨ b = fzero := by
  cases Classical.em (a = fzero) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    have h1 := congrArg (fmul (finv a)) h
    rw [← fmul_assoc, finv_mul_cancel ha, fone_mul, fmul_zero] at h1
    exact h1

theorem fmul_ne_zero {a b : K} (ha : a ≠ fzero) (hb : b ≠ fzero) : fmul a b ≠ fzero := by
  intro h
  cases fmul_eq_zero h with
  | inl h0 => exact ha h0
  | inr h0 => exact hb h0

theorem fone_ne_zero : (fone (K := K)) ≠ fzero :=
  fun h => fzero_ne_one h.symm

end FieldLemmas

structure FieldAut (K : Type) [FieldStruct K] where
  fn : K → K
  invFn : K → K
  map_one : fn fone = fone
  map_add : ∀ a b, fn (fadd a b) = fadd (fn a) (fn b)
  map_mul : ∀ a b, fn (fmul a b) = fmul (fn a) (fn b)
  left_inv : ∀ a, invFn (fn a) = a
  right_inv : ∀ a, fn (invFn a) = a

namespace FieldAut
variable {K : Type} [FieldStruct K] (σ : FieldAut K)

theorem map_zero : σ.fn fzero = fzero := by
  apply fadd_left_cancel (a := σ.fn fzero)
  rw [← σ.map_add, fadd_zero, fadd_zero]

theorem map_neg (a : K) : σ.fn (fneg a) = fneg (σ.fn a) := by
  symm
  apply fneg_eq_of_add_eq_zero
  rw [← σ.map_add, fadd_right_neg, σ.map_zero]

theorem injective {a b : K} (h : σ.fn a = σ.fn b) : a = b := by
  have h1 := congrArg σ.invFn h
  rw [σ.left_inv, σ.left_inv] at h1
  exact h1

theorem map_ne_zero {a : K} (ha : a ≠ fzero) : σ.fn a ≠ fzero := by
  intro h
  apply ha
  apply σ.injective
  rw [h, σ.map_zero]

def iter : Nat → K → K
  | 0, a => a
  | k + 1, a => σ.fn (iter k a)

theorem iter_zero (a : K) : σ.iter 0 a = a := rfl
theorem iter_one (a : K) : σ.iter 1 a = σ.fn a := rfl
theorem iter_succ (k : Nat) (a : K) : σ.iter (k + 1) a = σ.fn (σ.iter k a) := rfl

theorem iter_add (j k : Nat) (a : K) : σ.iter (j + k) a = σ.iter j (σ.iter k a) := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
    have h : (j + 1) + k = (j + k) + 1 := by omega
    rw [h, iter_succ, iter_succ, ih]

theorem iter_map_zero (k : Nat) : σ.iter k fzero = fzero := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, ih, σ.map_zero]

theorem iter_map_one (k : Nat) : σ.iter k fone = fone := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, ih, σ.map_one]

theorem iter_map_add (k : Nat) (a b : K) : σ.iter k (fadd a b) = fadd (σ.iter k a) (σ.iter k b) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, ih, σ.map_add, iter_succ, iter_succ]

theorem iter_map_mul (k : Nat) (a b : K) : σ.iter k (fmul a b) = fmul (σ.iter k a) (σ.iter k b) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, ih, σ.map_mul, iter_succ, iter_succ]

theorem iter_map_neg (k : Nat) (a : K) : σ.iter k (fneg a) = fneg (σ.iter k a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iter_succ, ih, σ.map_neg, iter_succ]

theorem iter_map_ne_zero (k : Nat) {a : K} (ha : a ≠ fzero) : σ.iter k a ≠ fzero := by
  induction k with
  | zero => exact ha
  | succ k ih => rw [iter_succ]; exact σ.map_ne_zero ih

end FieldAut

/-! ## Part 2: Multi-indices, Lex Order, and Finite Summation -/

abbrev Monom (n : Nat) := Fin n → Nat

def monomZero (n : Nat) : Monom n := fun _ => 0

def monomUnit {n : Nat} (i : Fin n) : Monom n :=
  fun j => if j = i then 1 else 0

def monomAdd {n : Nat} (α β : Monom n) : Monom n :=
  fun i => α i + β i

def monomSub {n : Nat} (γ α : Monom n) : Monom n :=
  fun i => γ i - α i

def monomLe {n : Nat} (α γ : Monom n) : Prop :=
  ∀ i : Fin n, α i ≤ γ i

def finSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSum (fun i => f i.succ)

def monomDeg {n : Nat} (α : Monom n) : Nat := finSum α

theorem finSum_zero (n : Nat) : finSum (monomZero n) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact Nat.zero_add _ |>.trans ih

theorem finSum_add {n : Nat} (α β : Monom n) :
    finSum (monomAdd α β) = finSum α + finSum β := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum monomAdd
    have ih' := ih (fun i => α i.succ) (fun i => β i.succ)
    unfold monomAdd at ih'
    rw [ih']
    omega

theorem finSum_unit {n : Nat} (i : Fin n) : finSum (monomUnit i) = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      unfold finSum monomUnit
      have h00 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
      simp only [h00, ite_true]
      have h0 : (fun j : Fin n => if j.succ = (0 : Fin (n + 1)) then 1 else 0) =
                monomZero n := by
        funext j
        have hne : j.succ ≠ 0 := Fin.succ_ne_zero j
        simp [hne, monomZero]
      rw [h0, finSum_zero]
    | succ i' =>
      unfold finSum monomUnit
      have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ i'.succ := (Fin.succ_ne_zero i').symm
      simp only [hne, ite_false, Nat.zero_add]
      have h1 : (fun j : Fin n => if j.succ = i'.succ then 1 else 0) = monomUnit i' := by
        funext j
        by_cases hj : j = i'
        · subst hj; simp [monomUnit]
        · have hjs : j.succ ≠ i'.succ := fun h => hj (Fin.succ_inj.mp h)
          simp [hj, hjs, monomUnit]
      rw [h1, ih i']

theorem monomDeg_zero (n : Nat) : monomDeg (monomZero n) = 0 := finSum_zero n
theorem monomDeg_unit {n : Nat} (i : Fin n) : monomDeg (monomUnit i) = 1 := finSum_unit i
theorem monomDeg_add {n : Nat} (α β : Monom n) :
    monomDeg (monomAdd α β) = monomDeg α + monomDeg β := finSum_add α β

theorem monomAdd_comm {n : Nat} (α β : Monom n) : monomAdd α β = monomAdd β α := by
  funext i; exact Nat.add_comm (α i) (β i)

theorem monomAdd_assoc {n : Nat} (α β γ : Monom n) :
    monomAdd (monomAdd α β) γ = monomAdd α (monomAdd β γ) := by
  funext i; exact Nat.add_assoc (α i) (β i) (γ i)

theorem monomAdd_zero {n : Nat} (α : Monom n) : monomAdd α (monomZero n) = α := by
  funext i; exact Nat.add_zero (α i)

theorem monomZero_add {n : Nat} (α : Monom n) : monomAdd (monomZero n) α = α := by
  funext i; exact Nat.zero_add (α i)

theorem monomDeg_sub_add {n : Nat} {α γ : Monom n} (h : monomLe α γ) :
    monomDeg α + monomDeg (monomSub γ α) = monomDeg γ := by
  rw [← monomDeg_add]
  have heq : monomAdd α (monomSub γ α) = γ := by
    funext i; exact Nat.add_sub_of_le (h i)
  rw [heq]

theorem monomDeg_eq_zero {n : Nat} {α : Monom n} (h : monomDeg α = 0) : α = monomZero n := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    unfold monomDeg finSum at h
    have h0 : α ⟨0, Nat.zero_lt_succ n⟩ = 0 := by omega
    have hr : finSum (fun i : Fin n => α i.succ) = 0 := by omega
    have ihr := ih hr
    funext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun ihr j

theorem monomLe_refl {n : Nat} (α : Monom n) : monomLe α α := fun _ => Nat.le_refl _
theorem monomZero_le {n : Nat} (α : Monom n) : monomLe (monomZero n) α := fun _ => Nat.zero_le _

theorem monomLe_zero_iff {n : Nat} {α : Monom n} : monomLe α (monomZero n) ↔ α = monomZero n := by
  constructor
  · intro h; funext i; exact Nat.le_zero.mp (h i)
  · rintro rfl; exact monomLe_refl _

/-! ### Lexicographic order on Monom n -/

def monomCons {n : Nat} (a : Nat) (α : Monom n) : Monom (n + 1) :=
  fun i => Fin.cases a α i

theorem monomCons_inj {n : Nat} {a b : Nat} {α β : Monom n}
    (h : monomCons a α = monomCons b β) : a = b ∧ α = β := by
  constructor
  · exact congrFun h ⟨0, Nat.zero_lt_succ n⟩
  · funext j; exact congrFun h j.succ

theorem monomDeg_cons {n : Nat} (a : Nat) (α : Monom n) :
    monomDeg (monomCons a α) = a + monomDeg α := rfl

def monomLexLt : {n : Nat} → Monom n → Monom n → Prop
  | 0, _, _ => False
  | _ + 1, α, β =>
    α ⟨0, Nat.zero_lt_succ _⟩ < β ⟨0, Nat.zero_lt_succ _⟩ ∨
    (α ⟨0, Nat.zero_lt_succ _⟩ = β ⟨0, Nat.zero_lt_succ _⟩ ∧
     monomLexLt (fun i => α i.succ) (fun i => β i.succ))

theorem monomLexLt_irrefl {n : Nat} (α : Monom n) : ¬ monomLexLt α α := by
  induction n with
  | zero => intro h; exact h
  | succ n ih =>
    intro h
    rcases h with hlt | ⟨_, hrec⟩
    · exact Nat.lt_irrefl _ hlt
    · exact ih (fun i => α i.succ) hrec

theorem monomLexLt_trans {n : Nat} {α β γ : Monom n}
    (h1 : monomLexLt α β) (h2 : monomLexLt β γ) : monomLexLt α γ := by
  induction n with
  | zero => exact False.elim h1
  | succ n ih =>
    rcases h1 with h1 | ⟨heq1, hr1⟩
    · rcases h2 with h2 | ⟨heq2, _⟩
      · exact Or.inl (Nat.lt_trans h1 h2)
      · exact Or.inl (heq2 ▸ h1)
    · rcases h2 with h2 | ⟨heq2, hr2⟩
      · exact Or.inl (heq1 ▸ h2)
      · exact Or.inr ⟨heq1.trans heq2, ih hr1 hr2⟩

theorem monomLexLt_trichotomy {n : Nat} (α β : Monom n) :
    monomLexLt α β ∨ α = β ∨ monomLexLt β α := by
  induction n with
  | zero =>
    right; left; funext i; exact Fin.elim0 i
  | succ n ih =>
    have h0 := Nat.lt_trichotomy (α ⟨0, Nat.zero_lt_succ n⟩) (β ⟨0, Nat.zero_lt_succ n⟩)
    rcases h0 with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases ih (fun i => α i.succ) (fun i => β i.succ) with hr | hreq | hrgt
      · exact Or.inl (Or.inr ⟨heq, hr⟩)
      · right; left
        funext i
        cases i using Fin.cases with
        | zero => exact heq
        | succ j => exact congrFun hreq j
      · right; right; exact Or.inr ⟨heq.symm, hrgt⟩
    · right; right; exact Or.inl hgt

theorem monomLexLt_add_left {n : Nat} {α β : Monom n} (γ : Monom n)
    (h : monomLexLt α β) : monomLexLt (monomAdd γ α) (monomAdd γ β) := by
  induction n with
  | zero => exact False.elim h
  | succ n ih =>
    rcases h with hlt | ⟨heq, hr⟩
    · exact Or.inl (Nat.add_lt_add_left hlt _)
    · exact Or.inr ⟨congrArg (γ ⟨0, Nat.zero_lt_succ n⟩ + ·) heq,
                    ih (fun i => γ i.succ) hr⟩

theorem monomLexLt_add_right {n : Nat} {α β : Monom n} (γ : Monom n)
    (h : monomLexLt α β) : monomLexLt (monomAdd α γ) (monomAdd β γ) := by
  rw [monomAdd_comm α γ, monomAdd_comm β γ]
  exact monomLexLt_add_left γ h

theorem exists_nat_max {B : Nat} {P : Nat → Prop} (hex : ∃ a, a ≤ B ∧ P a) :
    ∃ a₀, a₀ ≤ B ∧ P a₀ ∧ ∀ b, b ≤ B → P b → b ≤ a₀ := by
  induction B with
  | zero =>
    rcases hex with ⟨a, ha, hPa⟩
    have h0 : a = 0 := Nat.le_zero.mp ha
    subst h0
    exact ⟨0, Nat.le_refl 0, hPa, fun b hb _ => hb⟩
  | succ B ih =>
    cases Classical.em (P (B + 1)) with
    | inl htop =>
      exact ⟨B + 1, Nat.le_refl _, htop, fun b hb _ => hb⟩
    | inr hnot =>
      have hex' : ∃ a, a ≤ B ∧ P a := by
        rcases hex with ⟨a, ha, hPa⟩
        have hlt : a ≠ B + 1 := fun heq => hnot (heq ▸ hPa)
        exact ⟨a, by omega, hPa⟩
      rcases ih hex' with ⟨a₀, ha₀, hPa₀, hmax⟩
      refine ⟨a₀, by omega, hPa₀, fun b hb hPb => ?_⟩
      have hne : b ≠ B + 1 := fun heq => hnot (heq ▸ hPb)
      exact hmax b (by omega) hPb

theorem exists_monom_lexMax {n d : Nat} {P : Monom n → Prop}
    (hex : ∃ α : Monom n, monomDeg α = d ∧ P α) :
    ∃ α₀ : Monom n, monomDeg α₀ = d ∧ P α₀ ∧
      ∀ β : Monom n, monomDeg β = d → P β → ¬ monomLexLt α₀ β := by
  induction n generalizing d with
  | zero =>
    rcases hex with ⟨α, hd, hP⟩
    exact ⟨α, hd, hP, fun _ _ _ h => h⟩
  | succ n ih =>
    let Q : Nat → Prop := fun a => ∃ α' : Monom n, monomDeg α' = d - a ∧ P (monomCons a α')
    have hQex : ∃ a, a ≤ d ∧ Q a := by
      rcases hex with ⟨α, hd, hP⟩
      refine ⟨α ⟨0, Nat.zero_lt_succ n⟩, ?_, fun j => α j.succ, ?_, ?_⟩
      · unfold monomDeg finSum at hd; omega
      · unfold monomDeg finSum at hd; unfold monomDeg; omega
      · have heq : monomCons (α ⟨0, Nat.zero_lt_succ n⟩) (fun j => α j.succ) = α := by
          funext i; cases i using Fin.cases <;> rfl
        rw [heq]; exact hP
    rcases exists_nat_max hQex with ⟨a₀, ha₀_le, hQa₀, ha₀_max⟩
    rcases ih (d := d - a₀) (P := fun α' => P (monomCons a₀ α')) hQa₀ with ⟨α₀', hdeg', hP', hmax'⟩
    refine ⟨monomCons a₀ α₀', ?_, hP', ?_⟩
    · rw [monomDeg_cons, hdeg']; omega
    · intro β hβdeg hPβ hlt
      have hβ0_le : β ⟨0, Nat.zero_lt_succ n⟩ ≤ d := by
        unfold monomDeg finSum at hβdeg; omega
      have hQβ : Q (β ⟨0, Nat.zero_lt_succ n⟩) := by
        refine ⟨fun j => β j.succ, ?_, ?_⟩
        · unfold monomDeg finSum at hβdeg; unfold monomDeg; omega
        · have heq : monomCons (β ⟨0, Nat.zero_lt_succ n⟩) (fun j => β j.succ) = β := by
            funext i; cases i using Fin.cases <;> rfl
          rw [heq]; exact hPβ
      have hle_a₀ := ha₀_max (β ⟨0, Nat.zero_lt_succ n⟩) hβ0_le hQβ
      rcases hlt with h0lt | ⟨h0eq, hrlt⟩
      · exact Nat.not_lt.mpr hle_a₀ h0lt
      · have hβ'_deg : monomDeg (fun j => β j.succ) = d - a₀ := by
          unfold monomDeg finSum at hβdeg
          change a₀ = β ⟨0, Nat.zero_lt_succ n⟩ at h0eq
          unfold monomDeg; omega
        have hβ'_P : P (monomCons a₀ (fun j => β j.succ)) := by
          have heq : monomCons a₀ (fun j => β j.succ) = β := by
            funext i
            cases i using Fin.cases with
            | zero => exact h0eq
            | succ j => rfl
          rw [heq]; exact hPβ
        exact hmax' (fun j => β j.succ) hβ'_deg hβ'_P hrlt

/-! ### Enumerating all α ≤ γ as a Nodup List -/

def rangeLe : Nat → List Nat
  | 0 => [0]
  | k + 1 => rangeLe k ++ [k + 1]

theorem mem_rangeLe {k a : Nat} : a ∈ rangeLe k ↔ a ≤ k := by
  induction k with
  | zero => simp [rangeLe]
  | succ k ih =>
    simp [rangeLe, ih]
    omega

theorem nodup_rangeLe (k : Nat) : (rangeLe k).Nodup := by
  induction k with
  | zero => simp [rangeLe]
  | succ k ih =>
    unfold rangeLe
    rw [List.nodup_append]
    refine ⟨ih, by simp, ?_⟩
    intro a ha b hb heq
    simp at hb
    subst hb
    subst heq
    have hle := mem_rangeLe.mp ha
    omega

theorem nodup_flatMap_aux {α β : Type} {l : List α} {f : α → List β}
    (hnd : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a (List.Mem.head _), ?_, ?_⟩
    · exact ih hnd.2
        (fun b hb => hf b (List.Mem.tail _ hb))
        (fun b hb c hc hbc => hdisj b (List.Mem.tail _ hb) c (List.Mem.tail _ hc) hbc)
    · intro x hx y hy hxy
      subst hxy
      rw [List.mem_flatMap] at hy
      rcases hy with ⟨b, hb, hxb⟩
      have hab : a ≠ b := fun heq => hnd.1 (heq ▸ hb)
      exact hdisj a (List.Mem.head _) b (List.Mem.tail _ hb) hab x hx hxb

def subMonoms : {n : Nat} → Monom n → List (Monom n)
  | 0, _ => [monomZero 0]
  | _ + 1, γ =>
    (rangeLe (γ ⟨0, Nat.zero_lt_succ _⟩)).flatMap fun a =>
      (subMonoms (fun i => γ i.succ)).map (monomCons a)

theorem mem_subMonoms {n : Nat} {γ α : Monom n} :
    α ∈ subMonoms γ ↔ monomLe α γ := by
  induction n with
  | zero =>
    simp only [subMonoms, List.mem_singleton, monomLe]
    constructor
    · intro _ i; exact Fin.elim0 i
    · intro _; funext i; exact Fin.elim0 i
  | succ n ih =>
    simp only [subMonoms, List.mem_flatMap, List.mem_map, mem_rangeLe, ih]
    constructor
    · rintro ⟨a, ha, α', hα', rfl⟩ i
      cases i using Fin.cases with
      | zero => exact ha
      | succ j => exact hα' j
    · intro h
      refine ⟨α ⟨0, Nat.zero_lt_succ n⟩, h ⟨0, Nat.zero_lt_succ n⟩,
              fun j => α j.succ, fun j => h j.succ, ?_⟩
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl

theorem nodup_map_inj {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x y, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hnd.2⟩
    rintro ⟨y, hy, heq⟩
    exact hnd.1 (hinj y x heq ▸ hy)

theorem nodup_subMonoms {n : Nat} (γ : Monom n) : (subMonoms γ).Nodup := by
  induction n with
  | zero => simp [subMonoms]
  | succ n ih =>
    unfold subMonoms
    apply nodup_flatMap_aux (nodup_rangeLe _)
    · intro a _
      exact nodup_map_inj (ih (fun i => γ i.succ)) (fun _ _ h => (monomCons_inj h).2)
    · intro a _ b _ hab x hxa hxb
      rw [List.mem_map] at hxa hxb
      rcases hxa with ⟨α, _, rfl⟩
      rcases hxb with ⟨β, _, hba⟩
      exact hab (monomCons_inj hba).1.symm

/-! ### Finite List Summation in a Field -/

section ListSum
variable {K : Type} [FieldStruct K]

def listSum : List K → K
  | [] => fzero
  | x :: xs => fadd x (listSum xs)

theorem listSum_nil : listSum ([] : List K) = fzero := rfl
theorem listSum_cons (x : K) (xs : List K) : listSum (x :: xs) = fadd x (listSum xs) := rfl

theorem listSum_append (l1 l2 : List K) : listSum (l1 ++ l2) = fadd (listSum l1) (listSum l2) := by
  induction l1 with
  | nil => simp [listSum, fzero_add]
  | cons x xs ih => simp [listSum, ih, fadd_assoc]

theorem listSum_map_zero {α : Type} (l : List α) :
    listSum (l.map (fun _ => (fzero (K := K)))) = fzero := by
  induction l with
  | nil => rfl
  | cons _ xs ih => simp [listSum, ih, fzero_add]

theorem listSum_map_congr {α : Type} {l : List α} {f g : α → K}
    (h : ∀ x ∈ l, f x = g x) : listSum (l.map f) = listSum (l.map g) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons]
    rw [h x (List.Mem.head _), ih (fun y hy => h y (List.Mem.tail _ hy))]

theorem listSum_map_add {α : Type} (l : List α) (f g : α → K) :
    listSum (l.map (fun x => fadd (f x) (g x))) =
    fadd (listSum (l.map f)) (listSum (l.map g)) := by
  induction l with
  | nil => simp [listSum, fzero_add]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih]
    rw [fadd_assoc, fadd_assoc]
    congr 1
    rw [← fadd_assoc, fadd_comm (g x), fadd_assoc]

theorem listSum_map_mul_left {α : Type} (c : K) (l : List α) (f : α → K) :
    listSum (l.map (fun x => fmul c (f x))) = fmul c (listSum (l.map f)) := by
  induction l with
  | nil => simp [listSum, fmul_zero]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih, fleft_distrib]

theorem listSum_map_mul_right {α : Type} (c : K) (l : List α) (f : α → K) :
    listSum (l.map (fun x => fmul (f x) c)) = fmul (listSum (l.map f)) c := by
  induction l with
  | nil => simp [listSum, fzero_mul]
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, ih, fright_distrib]

theorem listSum_map_aut {α : Type} (σ : FieldAut K) (k : Nat) (l : List α) (f : α → K) :
    σ.iter k (listSum (l.map f)) = listSum (l.map (fun x => σ.iter k (f x))) := by
  induction l with
  | nil => exact σ.iter_map_zero k
  | cons x xs ih =>
    simp only [List.map_cons, listSum_cons, σ.iter_map_add, ih]

theorem listSum_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → K) :
    listSum ((l.flatMap g).map f) = listSum (l.map (fun a => listSum ((g a).map f))) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, listSum_append, List.map_cons, listSum_cons, ih]

theorem listSum_single {α : Type} {l : List α} (hnd : l.Nodup) {a₀ : α} (hmem : a₀ ∈ l)
    {f : α → K} (hzero : ∀ a ∈ l, a ≠ a₀ → f a = fzero) :
    listSum (l.map f) = f a₀ := by
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, listSum_cons]
    by_cases hx : x = a₀
    · subst hx
      have hrest : listSum (xs.map f) = fzero := by
        rw [listSum_map_congr (g := fun _ => fzero) (fun y hy =>
              hzero y (List.Mem.tail _ hy) (fun h => hnd.1 (h ▸ hy)))]
        exact listSum_map_zero xs
      rw [hrest, fadd_zero]
    · have hfx : f x = fzero := hzero x (List.Mem.head _) hx
      have hmem' : a₀ ∈ xs := by
        cases hmem with
        | head => exact absurd rfl hx
        | tail _ h => exact h
      rw [hfx, fzero_add]
      exact ih hnd.2 hmem' (fun y hy => hzero y (List.Mem.tail _ hy))

private noncomputable def removeOne {β : Type} (b₀ : β) : List β → List β
  | [] => []
  | b :: bs =>
    letI := Classical.propDecidable (b = b₀)
    if b = b₀ then bs else b :: removeOne b₀ bs

private theorem mem_removeOne {β : Type} {b₀ : β} {l : List β} (hnd : l.Nodup) {x : β} :
    x ∈ removeOne b₀ l ↔ x ∈ l ∧ x ≠ b₀ := by
  induction l with
  | nil => simp [removeOne]
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    unfold removeOne
    split
    · rename_i hbb
      subst hbb
      constructor
      · intro hx; exact ⟨List.Mem.tail _ hx, fun h => hnd.1 (h ▸ hx)⟩
      · rintro ⟨hx, hne⟩
        cases hx with
        | head => exact absurd rfl hne
        | tail _ h => exact h
    · rename_i hbb
      simp only [List.mem_cons, ih hnd.2]
      constructor
      · rintro (rfl | ⟨hx, hne⟩)
        · exact ⟨Or.inl rfl, hbb⟩
        · exact ⟨Or.inr hx, hne⟩
      · rintro ⟨rfl | hx, hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hne⟩

private theorem nodup_removeOne {β : Type} {b₀ : β} {l : List β} (hnd : l.Nodup) :
    (removeOne b₀ l).Nodup := by
  induction l with
  | nil => simp [removeOne]
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    unfold removeOne
    split
    · exact hnd.2
    · rw [List.nodup_cons]
      refine ⟨fun hmem => hnd.1 ((mem_removeOne hnd.2).mp hmem).1, ih hnd.2⟩

private theorem listSum_removeOne {β : Type} {b₀ : β} {l : List β}
    (hnd : l.Nodup) (hmem : b₀ ∈ l) (g : β → K) :
    listSum (l.map g) = fadd (g b₀) (listSum ((removeOne b₀ l).map g)) := by
  induction l with
  | nil => cases hmem
  | cons b bs ih =>
    rw [List.nodup_cons] at hnd
    unfold removeOne
    split
    · rename_i hbb
      subst hbb
      rfl
    · rename_i hbb
      have hmem' : b₀ ∈ bs := by
        cases hmem with
        | head => exact absurd rfl hbb
        | tail _ h => exact h
      simp only [List.map_cons, listSum_cons, ih hnd.2 hmem']
      rw [← fadd_assoc, fadd_comm (g b) (g b₀), fadd_assoc]

theorem listSum_eq_of_bij {α β : Type} {l1 : List α} {l2 : List β}
    (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (e : α → β) (eInv : β → α)
    (he_mem : ∀ a ∈ l1, e a ∈ l2)
    (heInv_mem : ∀ b ∈ l2, eInv b ∈ l1)
    (he_left : ∀ a ∈ l1, eInv (e a) = a)
    (he_right : ∀ b ∈ l2, e (eInv b) = b)
    (f : α → K) (g : β → K)
    (hfg : ∀ a ∈ l1, f a = g (e a)) :
    listSum (l1.map f) = listSum (l2.map g) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => rfl
    | cons b bs =>
      have := heInv_mem b (List.Mem.head _)
      cases this
  | cons a as ih =>
    rw [List.nodup_cons] at hnd1
    have hea_mem : e a ∈ l2 := he_mem a (List.Mem.head _)
    rw [listSum_removeOne hnd2 hea_mem g]
    simp only [List.map_cons, listSum_cons]
    rw [hfg a (List.Mem.head _)]
    congr 1
    apply ih hnd1.2 (nodup_removeOne hnd2)
    · intro x hx
      rw [mem_removeOne hnd2]
      refine ⟨he_mem x (List.Mem.tail _ hx), fun heq => ?_⟩
      have h1 := congrArg eInv heq
      rw [he_left x (List.Mem.tail _ hx), he_left a (List.Mem.head _)] at h1
      exact hnd1.1 (h1 ▸ hx)
    · intro b hb
      rw [mem_removeOne hnd2] at hb
      have hmem := heInv_mem b hb.1
      cases hmem with
      | head =>
        exfalso
        apply hb.2
        have h1 := he_right b hb.1
        exact h1.symm
      | tail _ h => exact h
    · intro x hx; exact he_left x (List.Mem.tail _ hx)
    · intro b hb; exact he_right b ((mem_removeOne hnd2).mp hb).1
    · intro x hx; exact hfg x (List.Mem.tail _ hx)

end ListSum

/-! ## Part 3: The Multivariate Skew Polynomial Ring A = K[x_1, ..., x_n; σ] -/

structure SkewPoly (K : Type) [FieldStruct K] (σ : FieldAut K) (n : Nat) where
  coeff : Monom n → K
  hasBound : ∃ d : Nat, ∀ α : Monom n, monomDeg α > d → coeff α = fzero

namespace SkewPoly
variable {K : Type} [FieldStruct K] {σ : FieldAut K} {n : Nat}

@[ext]
theorem ext {p q : SkewPoly K σ n} (h : ∀ α, p.coeff α = q.coeff α) : p = q := by
  cases p; cases q
  simp only [mk.injEq]
  funext α
  exact h α

def zero : SkewPoly K σ n :=
  ⟨fun _ => fzero, ⟨0, fun _ _ => rfl⟩⟩

noncomputable def const (c : K) : SkewPoly K σ n :=
  ⟨fun α => letI := Classical.propDecidable (α = monomZero n); if α = monomZero n then c else fzero,
   ⟨0, fun α hdeg => by
     have hne : α ≠ monomZero n := fun h => by rw [h, monomDeg_zero] at hdeg; omega
     simp [hne]⟩⟩

noncomputable def one : SkewPoly K σ n := const fone

noncomputable def var (i : Fin n) : SkewPoly K σ n :=
  ⟨fun α => letI := Classical.propDecidable (α = monomUnit i); if α = monomUnit i then fone else fzero,
   ⟨1, fun α hdeg => by
     have hne : α ≠ monomUnit i := fun h => by rw [h, monomDeg_unit] at hdeg; omega
     simp [hne]⟩⟩

def add (p q : SkewPoly K σ n) : SkewPoly K σ n :=
  ⟨fun α => fadd (p.coeff α) (q.coeff α),
   by
     rcases p.hasBound with ⟨dp, hdp⟩
     rcases q.hasBound with ⟨dq, hdq⟩
     refine ⟨max dp dq, fun α hdeg => ?_⟩
     rw [hdp α (by omega), hdq α (by omega), fadd_zero]⟩

def neg (p : SkewPoly K σ n) : SkewPoly K σ n :=
  ⟨fun α => fneg (p.coeff α),
   by
     rcases p.hasBound with ⟨dp, hdp⟩
     exact ⟨dp, fun α hdeg => by rw [hdp α hdeg, fneg_zero]⟩⟩

def sub (p q : SkewPoly K σ n) : SkewPoly K σ n := add p (neg q)

def mul (p q : SkewPoly K σ n) : SkewPoly K σ n :=
  ⟨fun γ => listSum ((subMonoms γ).map fun α =>
      fmul (p.coeff α) (σ.iter (monomDeg α) (q.coeff (monomSub γ α)))),
   by
     rcases p.hasBound with ⟨dp, hdp⟩
     rcases q.hasBound with ⟨dq, hdq⟩
     refine ⟨dp + dq, fun γ hdeg => ?_⟩
     rw [listSum_map_congr (g := fun _ => fzero)]
     · exact listSum_map_zero _
     · intro α hα
       have hle := mem_subMonoms.mp hα
       have hsum := monomDeg_sub_add hle
       by_cases h1 : monomDeg α > dp
       · rw [hdp α h1, fzero_mul]
       · have h2 : monomDeg (monomSub γ α) > dq := by omega
         rw [hdq _ h2, σ.iter_map_zero, fmul_zero]⟩

theorem add_assoc (p q r : SkewPoly K σ n) : add (add p q) r = add p (add q r) := by
  ext α; exact fadd_assoc _ _ _

theorem add_comm (p q : SkewPoly K σ n) : add p q = add q p := by
  ext α; exact fadd_comm _ _

theorem zero_add (p : SkewPoly K σ n) : add zero p = p := by
  ext α; exact fzero_add _

theorem add_zero (p : SkewPoly K σ n) : add p zero = p := by
  ext α; exact fadd_zero _

theorem add_left_neg (p : SkewPoly K σ n) : add (neg p) p = zero := by
  ext α; exact fadd_left_neg _

theorem add_right_neg (p : SkewPoly K σ n) : add p (neg p) = zero := by
  ext α; exact fadd_right_neg _

theorem mul_zero (p : SkewPoly K σ n) : mul p zero = zero := by
  ext γ
  change listSum ((subMonoms γ).map _) = fzero
  rw [listSum_map_congr (g := fun _ => fzero) (fun α _ => by
        change fmul (p.coeff α) (σ.iter (monomDeg α) fzero) = fzero
        rw [σ.iter_map_zero, fmul_zero])]
  exact listSum_map_zero _

theorem zero_mul (p : SkewPoly K σ n) : mul zero p = zero := by
  ext γ
  change listSum ((subMonoms γ).map _) = fzero
  rw [listSum_map_congr (g := fun _ => fzero) (fun α _ => by
        change fmul fzero _ = fzero; exact fzero_mul _)]
  exact listSum_map_zero _

theorem left_distrib (p q r : SkewPoly K σ n) : mul p (add q r) = add (mul p q) (mul p r) := by
  ext γ
  change listSum ((subMonoms γ).map _) = fadd (listSum _) (listSum _)
  rw [listSum_map_congr (g := fun α => fadd
        (fmul (p.coeff α) (σ.iter (monomDeg α) (q.coeff (monomSub γ α))))
        (fmul (p.coeff α) (σ.iter (monomDeg α) (r.coeff (monomSub γ α))))) (fun α _ => by
        change fmul (p.coeff α) (σ.iter (monomDeg α) (fadd _ _)) = _
        rw [σ.iter_map_add, fleft_distrib])]
  exact listSum_map_add _ _ _

theorem right_distrib (p q r : SkewPoly K σ n) : mul (add p q) r = add (mul p r) (mul q r) := by
  ext γ
  change listSum ((subMonoms γ).map _) = fadd (listSum _) (listSum _)
  rw [listSum_map_congr (g := fun α => fadd
        (fmul (p.coeff α) (σ.iter (monomDeg α) (r.coeff (monomSub γ α))))
        (fmul (q.coeff α) (σ.iter (monomDeg α) (r.coeff (monomSub γ α))))) (fun α _ => by
        change fmul (fadd _ _) _ = _
        exact fright_distrib _ _ _)]
  exact listSum_map_add _ _ _

theorem const_mul_coeff (c : K) (p : SkewPoly K σ n) (γ : Monom n) :
    (mul (const c) p).coeff γ = fmul c (p.coeff γ) := by
  change listSum ((subMonoms γ).map _) = fmul c (p.coeff γ)
  rw [listSum_single (nodup_subMonoms γ) (mem_subMonoms.mpr (monomZero_le γ))]
  · simp only [const, ite_true, monomDeg_zero, FieldAut.iter_zero]
    have hsub : monomSub γ (monomZero n) = γ := by funext i; exact Nat.sub_zero _
    rw [hsub]
  · intro α _ hne
    simp only [const, hne, ite_false, fzero_mul]

theorem mul_const_coeff (p : SkewPoly K σ n) (c : K) (γ : Monom n) :
    (mul p (const c)).coeff γ = fmul (p.coeff γ) (σ.iter (monomDeg γ) c) := by
  change listSum ((subMonoms γ).map _) = fmul (p.coeff γ) (σ.iter (monomDeg γ) c)
  rw [listSum_single (nodup_subMonoms γ) (mem_subMonoms.mpr (monomLe_refl γ))]
  · have hsub : monomSub γ γ = monomZero n := by funext i; exact Nat.sub_self _
    simp only [const, hsub, ite_true]
  · intro α hα hne
    have hle := mem_subMonoms.mp hα
    have hsubne : monomSub γ α ≠ monomZero n := by
      intro h0
      apply hne
      funext i
      have hi : γ i - α i = 0 := congrFun h0 i
      have hlei := hle i
      omega
    simp only [const, hsubne, ite_false, σ.iter_map_zero, fmul_zero]

theorem one_mul (p : SkewPoly K σ n) : mul one p = p := by
  ext γ
  rw [one, const_mul_coeff, fone_mul]

theorem mul_one (p : SkewPoly K σ n) : mul p one = p := by
  ext γ
  rw [one, mul_const_coeff, σ.iter_map_one, fmul_one]

theorem mul_assoc (p q r : SkewPoly K σ n) : mul (mul p q) r = mul p (mul q r) := by
  ext δ
  change listSum ((subMonoms δ).map fun γ =>
      fmul (listSum ((subMonoms γ).map fun α =>
        fmul (p.coeff α) (σ.iter (monomDeg α) (q.coeff (monomSub γ α)))))
        (σ.iter (monomDeg γ) (r.coeff (monomSub δ γ)))) =
    listSum ((subMonoms δ).map fun α =>
      fmul (p.coeff α) (σ.iter (monomDeg α)
        (listSum ((subMonoms (monomSub δ α)).map fun β =>
          fmul (q.coeff β) (σ.iter (monomDeg β) (r.coeff (monomSub (monomSub δ α) β)))))))
  -- Expand LHS into flatMap over pairs (γ, α) with α ≤ γ ≤ δ
  have hLHS : listSum ((subMonoms δ).map fun γ =>
      fmul (listSum ((subMonoms γ).map fun α =>
        fmul (p.coeff α) (σ.iter (monomDeg α) (q.coeff (monomSub γ α)))))
        (σ.iter (monomDeg γ) (r.coeff (monomSub δ γ)))) =
    listSum ((((subMonoms δ).flatMap fun γ => (subMonoms γ).map fun α => (γ, α)).map
      fun x => fmul (fmul (p.coeff x.2) (σ.iter (monomDeg x.2) (q.coeff (monomSub x.1 x.2))))
                    (σ.iter (monomDeg x.1) (r.coeff (monomSub δ x.1))))) := by
    rw [listSum_flatMap]
    apply listSum_map_congr
    intro γ _
    rw [← listSum_map_mul_right, List.map_map]
    rfl
  -- Expand RHS into flatMap over pairs (α, β) with α ≤ δ and β ≤ δ - α
  have hRHS : listSum ((subMonoms δ).map fun α =>
      fmul (p.coeff α) (σ.iter (monomDeg α)
        (listSum ((subMonoms (monomSub δ α)).map fun β =>
          fmul (q.coeff β) (σ.iter (monomDeg β) (r.coeff (monomSub (monomSub δ α) β))))))) =
    listSum ((((subMonoms δ).flatMap fun α => (subMonoms (monomSub δ α)).map fun β => (α, β)).map
      fun y => fmul (p.coeff y.1)
        (fmul (σ.iter (monomDeg y.1) (q.coeff y.2))
              (σ.iter (monomDeg y.1 + monomDeg y.2) (r.coeff (monomSub (monomSub δ y.1) y.2)))))) := by
    rw [listSum_flatMap]
    apply listSum_map_congr
    intro α _
    rw [listSum_map_aut, ← listSum_map_mul_left, List.map_map]
    apply listSum_map_congr
    intro β _
    dsimp
    rw [σ.iter_map_mul, ← σ.iter_add]
  rw [hLHS, hRHS]
  have hnd1 : ((subMonoms δ).flatMap fun γ => (subMonoms γ).map fun α => (γ, α)).Nodup := by
    apply nodup_flatMap_aux (nodup_subMonoms δ)
    · intro γ _; exact nodup_map_inj (nodup_subMonoms γ) (fun _ _ h => (Prod.mk.inj h).2)
    · intro γ1 _ γ2 _ hne x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hnd2 : ((subMonoms δ).flatMap fun α => (subMonoms (monomSub δ α)).map fun β => (α, β)).Nodup := by
    apply nodup_flatMap_aux (nodup_subMonoms δ)
    · intro α _; exact nodup_map_inj (nodup_subMonoms _) (fun _ _ h => (Prod.mk.inj h).2)
    · intro α1 _ α2 _ hne x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  apply listSum_eq_of_bij hnd1 hnd2
    (fun x => (x.2, monomSub x.1 x.2))
    (fun y => (monomAdd y.1 y.2, y.1))
  · intro x hx
    rw [List.mem_flatMap] at hx ⊢
    rcases hx with ⟨γ, hγ, hxm⟩
    rw [List.mem_map] at hxm
    rcases hxm with ⟨α, hα, rfl⟩
    have hγle := mem_subMonoms.mp hγ
    have hαle := mem_subMonoms.mp hα
    refine ⟨α, mem_subMonoms.mpr (fun i => Nat.le_trans (hαle i) (hγle i)), ?_⟩
    rw [List.mem_map]
    refine ⟨monomSub γ α, mem_subMonoms.mpr (fun i => Nat.sub_le_sub_right (hγle i) _), rfl⟩
  · intro y hy
    rw [List.mem_flatMap] at hy ⊢
    rcases hy with ⟨α, hα, hym⟩
    rw [List.mem_map] at hym
    rcases hym with ⟨β, hβ, rfl⟩
    have hαle := mem_subMonoms.mp hα
    have hβle := mem_subMonoms.mp hβ
    refine ⟨monomAdd α β, mem_subMonoms.mpr (fun i => by have := hαle i; have := hβle i; unfold monomSub at *; unfold monomAdd; omega), ?_⟩
    rw [List.mem_map]
    refine ⟨α, mem_subMonoms.mpr (fun i => Nat.le_add_right _ _), rfl⟩
  · intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨γ, _, hxm⟩
    rw [List.mem_map] at hxm
    rcases hxm with ⟨α, hα, rfl⟩
    have hαle := mem_subMonoms.mp hα
    dsimp
    congr 1
    funext i; exact Nat.add_sub_of_le (hαle i)
  · intro y hy
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨α, _, hym⟩
    rw [List.mem_map] at hym
    rcases hym with ⟨β, _, rfl⟩
    dsimp
    congr 1
    funext i; exact Nat.add_sub_cancel_left _ _
  · intro x hx
    rw [List.mem_flatMap] at hx
    rcases hx with ⟨γ, hγ, hxm⟩
    rw [List.mem_map] at hxm
    rcases hxm with ⟨α, hα, rfl⟩
    have hγle := mem_subMonoms.mp hγ
    have hαle := mem_subMonoms.mp hα
    dsimp
    rw [fmul_assoc, monomDeg_sub_add hαle]
    have hsubeq : monomSub (monomSub δ α) (monomSub γ α) = monomSub δ γ := by
      funext i
      unfold monomSub
      have := hγle i; have := hαle i; omega
    rw [hsubeq]

theorem neg_mul (p q : SkewPoly K σ n) : mul (neg p) q = neg (mul p q) := by
  have h : add (mul p q) (mul (neg p) q) = zero := by
    rw [← right_distrib, add_right_neg, zero_mul]
  have h1 := congrArg (add (neg (mul p q))) h
  rw [← add_assoc, add_left_neg, zero_add, add_zero] at h1
  exact h1

theorem mul_neg (p q : SkewPoly K σ n) : mul p (neg q) = neg (mul p q) := by
  have h : add (mul p q) (mul p (neg q)) = zero := by
    rw [← left_distrib, add_right_neg, mul_zero]
  have h1 := congrArg (add (neg (mul p q))) h
  rw [← add_assoc, add_left_neg, zero_add, add_zero] at h1
  exact h1

/-! ### Defining Skew PBW / Ore Relations: x_i x_j = x_j x_i and x_i r = σ(r) x_i -/

theorem var_mul_coeff (i : Fin n) (p : SkewPoly K σ n) (γ : Monom n) :
    (mul (var i) p).coeff γ =
    letI := Classical.propDecidable (monomLe (monomUnit i) γ)
    if monomLe (monomUnit i) γ then σ.fn (p.coeff (monomSub γ (monomUnit i))) else fzero := by
  change listSum ((subMonoms γ).map _) = _
  split
  · rename_i hle
    rw [listSum_single (nodup_subMonoms γ) (mem_subMonoms.mpr hle)]
    · simp only [var, ite_true, fone_mul, monomDeg_unit, FieldAut.iter_one]
    · intro α _ hne
      simp only [var, hne, ite_false, fzero_mul]
  · rename_i hnle
    rw [listSum_map_congr (g := fun _ => fzero)]
    · exact listSum_map_zero _
    · intro α hα
      have hne : α ≠ monomUnit i := fun heq => hnle (heq ▸ mem_subMonoms.mp hα)
      simp only [var, hne, ite_false, fzero_mul]

theorem mul_var_coeff (p : SkewPoly K σ n) (i : Fin n) (γ : Monom n) :
    (mul p (var i)).coeff γ =
    letI := Classical.propDecidable (monomLe (monomUnit i) γ)
    if monomLe (monomUnit i) γ then p.coeff (monomSub γ (monomUnit i)) else fzero := by
  change listSum ((subMonoms γ).map _) = _
  split
  · rename_i hle
    let α₀ := monomSub γ (monomUnit i)
    have hα₀le : monomLe α₀ γ := fun j => Nat.sub_le _ _
    rw [listSum_single (nodup_subMonoms γ) (mem_subMonoms.mpr hα₀le)]
    · have hsub : monomSub γ α₀ = monomUnit i := by
        funext j; unfold α₀ monomSub
        have := hle j; omega
      simp only [var, hsub, ite_true, σ.iter_map_one, fmul_one]
      rfl
    · intro α hα hne
      have hαle := mem_subMonoms.mp hα
      have hsubne : monomSub γ α ≠ monomUnit i := by
        intro heq
        apply hne
        funext j
        have hj : γ j - α j = monomUnit i j := congrFun heq j
        have := hαle j; have := hle j
        unfold α₀ monomSub; omega
      simp only [var, hsubne, ite_false, σ.iter_map_zero, fmul_zero]
  · rename_i hnle
    rw [listSum_map_congr (g := fun _ => fzero)]
    · exact listSum_map_zero _
    · intro α hα
      have hαle := mem_subMonoms.mp hα
      have hsubne : monomSub γ α ≠ monomUnit i := by
        intro heq
        apply hnle
        intro j
        have hj : γ j - α j = monomUnit i j := congrFun heq j
        have := hαle j; omega
      simp only [var, hsubne, ite_false, σ.iter_map_zero, fmul_zero]

theorem var_comm (i j : Fin n) :
    mul (var (K := K) (σ := σ) i) (var j) = mul (var j) (var i) := by
  ext γ
  rw [var_mul_coeff, var_mul_coeff]
  have h1 : ∀ a b : Fin n,
      (letI := Classical.propDecidable (monomLe (monomUnit a) γ)
       if monomLe (monomUnit a) γ then σ.fn ((var (K := K) (σ := σ) b).coeff (monomSub γ (monomUnit a))) else fzero) =
      (letI := Classical.propDecidable (γ = monomAdd (monomUnit a) (monomUnit b))
       if γ = monomAdd (monomUnit a) (monomUnit b) then fone else fzero) := by
    intro a b
    by_cases h : γ = monomAdd (monomUnit a) (monomUnit b)
    · subst h
      have hle : monomLe (monomUnit a) (monomAdd (monomUnit a) (monomUnit b)) :=
        fun k => Nat.le_add_right _ _
      have hsub : monomSub (monomAdd (monomUnit a) (monomUnit b)) (monomUnit a) = monomUnit b := by
        funext k; exact Nat.add_sub_cancel_left _ _
      simp [hle, hsub, var, σ.map_one]
    · simp only [h, ite_false]
      split
      · rename_i hle
        have hne : monomSub γ (monomUnit a) ≠ monomUnit b := by
          intro heq; apply h; funext k
          have hk := congrFun heq k
          have hlek := hle k
          unfold monomSub at hk; unfold monomAdd; omega
        simp [var, hne, σ.map_zero]
      · rfl
  rw [h1 i j, h1 j i, monomAdd_comm]

theorem var_const (i : Fin n) (r : K) :
    mul (var (K := K) (σ := σ) i) (const r) = mul (const (σ.fn r)) (var i) := by
  ext γ
  rw [mul_const_coeff, const_mul_coeff]
  by_cases h : γ = monomUnit i
  · subst h
    simp [var, monomDeg_unit, FieldAut.iter_one, fone_mul, fmul_one]
  · simp [var, h, fzero_mul, fmul_zero]

/-! ### Augmentation Homomorphism ε : A → K -/

def aug (p : SkewPoly K σ n) : K := p.coeff (monomZero n)

theorem aug_zero : aug (zero (K := K) (σ := σ) (n := n)) = fzero := rfl

theorem aug_one : aug (one (K := K) (σ := σ) (n := n)) = fone := by
  simp [aug, one, const]

theorem aug_const (c : K) : aug (const (K := K) (σ := σ) (n := n) c) = c := by
  simp [aug, const]

theorem aug_add (p q : SkewPoly K σ n) : aug (add p q) = fadd (aug p) (aug q) := rfl

theorem aug_mul (p q : SkewPoly K σ n) : aug (mul p q) = fmul (aug p) (aug q) := by
  unfold aug
  change listSum ((subMonoms (monomZero n)).map _) = fmul (p.coeff (monomZero n)) (q.coeff (monomZero n))
  rw [listSum_single (nodup_subMonoms _) (mem_subMonoms.mpr (monomLe_refl _))]
  · have hsub : monomSub (monomZero n) (monomZero n) = monomZero n := by funext i; rfl
    rw [monomDeg_zero, FieldAut.iter_zero, hsub]
  · intro α hα hne
    exact absurd (monomLe_zero_iff.mp (mem_subMonoms.mp hα)) hne

/-! ### Total Degree and Domain / Degree-Additivity -/

def IsDegLe (p : SkewPoly K σ n) (d : Nat) : Prop :=
  ∀ α : Monom n, monomDeg α > d → p.coeff α = fzero

def HasDeg (p : SkewPoly K σ n) (d : Nat) : Prop :=
  IsDegLe p d ∧ ∃ α : Monom n, monomDeg α = d ∧ p.coeff α ≠ fzero

theorem hasDeg_ne_zero {p : SkewPoly K σ n} {d : Nat} (h : HasDeg p d) : p ≠ zero := by
  intro heq
  rcases h.2 with ⟨α, _, hne⟩
  rw [heq] at hne
  exact hne rfl

theorem hasDeg_unique {p : SkewPoly K σ n} {d1 d2 : Nat}
    (h1 : HasDeg p d1) (h2 : HasDeg p d2) : d1 = d2 := by
  rcases Nat.lt_trichotomy d1 d2 with hlt | heq | hgt
  · rcases h2.2 with ⟨α, hα, hne⟩
    exact absurd (h1.1 α (by omega)) hne
  · exact heq
  · rcases h1.2 with ⟨α, hα, hne⟩
    exact absurd (h2.1 α (by omega)) hne

theorem exists_hasDeg {p : SkewPoly K σ n} (hne : p ≠ zero) : ∃ d, HasDeg p d := by
  rcases p.hasBound with ⟨B, hB⟩
  induction B with
  | zero =>
    refine ⟨0, hB, ?_⟩
    cases Classical.em (p.coeff (monomZero n) = fzero) with
    | inl h0 =>
      exfalso; apply hne; ext α
      by_cases hd : monomDeg α = 0
      · rw [monomDeg_eq_zero hd]; exact h0
      · exact hB α (by omega)
    | inr hne0 =>
      exact ⟨monomZero n, monomDeg_zero n, hne0⟩
  | succ B ih =>
    cases Classical.em (IsDegLe p B) with
    | inl hleB => exact ih hleB
    | inr hnleB =>
      refine ⟨B + 1, hB, ?_⟩
      -- ¬ IsDegLe p B means ∃ α, monomDeg α > B ∧ p.coeff α ≠ 0
      have hex : ∃ α, monomDeg α > B ∧ p.coeff α ≠ fzero := by
        apply Classical.byContradiction
        intro hno
        apply hnleB
        intro α hgt
        apply Classical.byContradiction
        intro hne0
        exact hno ⟨α, hgt, hne0⟩
      rcases hex with ⟨α, hgt, hne0⟩
      have hle : monomDeg α ≤ B + 1 := by
        apply Classical.byContradiction
        intro hgt1
        exact hne0 (hB α (by omega))
      exact ⟨α, by omega, hne0⟩

theorem hasDeg_mul {p q : SkewPoly K σ n} {dp dq : Nat}
    (hp : HasDeg p dp) (hq : HasDeg q dq) : HasDeg (mul p q) (dp + dq) := by
  constructor
  · intro γ hdeg
    change listSum ((subMonoms γ).map _) = fzero
    rw [listSum_map_congr (g := fun _ => fzero)]
    · exact listSum_map_zero _
    · intro α hα
      have hsum := monomDeg_sub_add (mem_subMonoms.mp hα)
      by_cases h1 : monomDeg α > dp
      · rw [hp.1 α h1, fzero_mul]
      · rw [hq.1 _ (by omega), σ.iter_map_zero, fmul_zero]
  · rcases exists_monom_lexMax hp.2 with ⟨α₀, hα₀_deg, hα₀_ne, hα₀_max⟩
    rcases exists_monom_lexMax hq.2 with ⟨β₀, hβ₀_deg, hβ₀_ne, hβ₀_max⟩
    refine ⟨monomAdd α₀ β₀, by rw [monomDeg_add, hα₀_deg, hβ₀_deg], ?_⟩
    change listSum ((subMonoms (monomAdd α₀ β₀)).map _) ≠ fzero
    have hle0 : monomLe α₀ (monomAdd α₀ β₀) := fun i => Nat.le_add_right _ _
    rw [listSum_single (nodup_subMonoms _) (mem_subMonoms.mpr hle0)]
    · have hsub : monomSub (monomAdd α₀ β₀) α₀ = β₀ := by
        funext i; exact Nat.add_sub_cancel_left _ _
      rw [hsub]
      exact fmul_ne_zero hα₀_ne (σ.iter_map_ne_zero _ hβ₀_ne)
    · intro α hα hne
      have hle := mem_subMonoms.mp hα
      let β := monomSub (monomAdd α₀ β₀) α
      have hsum : monomDeg α + monomDeg β = dp + dq := by
        have := monomDeg_sub_add hle
        rw [monomDeg_add, hα₀_deg, hβ₀_deg] at this
        exact this
      by_cases h1 : monomDeg α > dp
      · rw [hp.1 α h1, fzero_mul]
      · by_cases h2 : monomDeg β > dq
        · rw [hq.1 β h2, σ.iter_map_zero, fmul_zero]
        · have hdα : monomDeg α = dp := by omega
          have hdβ : monomDeg β = dq := by omega
          rcases monomLexLt_trichotomy α α₀ with hlt | heq | hgt
          · -- α < α₀ implies β₀ < β
            have hβgt : monomLexLt β₀ β := by
              rcases monomLexLt_trichotomy β₀ β with hβlt | hβeq | hβgt'
              · exact hβlt
              · exfalso
                have heq' : monomAdd α β = monomAdd α₀ β₀ := by
                  funext i; exact Nat.add_sub_of_le (hle i)
                have hlt' := monomLexLt_add_right β₀ hlt
                rw [← hβeq] at heq'
                rw [heq'] at hlt'
                exact monomLexLt_irrefl _ hlt'
              · exfalso
                have heq' : monomAdd α β = monomAdd α₀ β₀ := by
                  funext i; exact Nat.add_sub_of_le (hle i)
                have hlt1 := monomLexLt_add_right β hlt
                have hlt2 := monomLexLt_add_left α₀ hβgt'
                have hlt3 := monomLexLt_trans hlt1 hlt2
                rw [heq'] at hlt3
                exact monomLexLt_irrefl _ hlt3
            cases Classical.em (q.coeff β = fzero) with
            | inl hq0 => rw [hq0, σ.iter_map_zero, fmul_zero]
            | inr hqne => exact False.elim (hβ₀_max β hdβ hqne hβgt)
          · exact absurd heq hne
          · cases Classical.em (p.coeff α = fzero) with
            | inl hp0 => rw [hp0, fzero_mul]
            | inr hpne => exact False.elim (hα₀_max α hdα hpne hgt)

theorem isDegLe_zero_eq_const {p : SkewPoly K σ n} (h : IsDegLe p 0) :
    p = const (p.coeff (monomZero n)) := by
  ext α
  by_cases h0 : α = monomZero n
  · subst h0; simp [const]
  · simp only [const, h0, ite_false]
    have hpos : monomDeg α > 0 := by
      cases Nat.eq_zero_or_pos (monomDeg α) with
      | inl hz => exact absurd (monomDeg_eq_zero hz) h0
      | inr hp => exact hp
    exact h α hpos

end SkewPoly

/-! ## Part 4: Universal Rank-1 Stably Free Non-Free Module over K[x_1,...,x_n; σ] (n ≥ 2) -/

section Counterexample
variable {K : Type} [FieldStruct K] {σ : FieldAut K} {n : Nat}

abbrev A (K : Type) [FieldStruct K] (σ : FieldAut K) (n : Nat) := SkewPoly K σ n

def idx0 (hn : n ≥ 2) : Fin n := ⟨0, by omega⟩
def idx1 (hn : n ≥ 2) : Fin n := ⟨1, by omega⟩

theorem idx0_ne_idx1 (hn : n ≥ 2) : idx0 hn ≠ idx1 hn := by
  intro h
  have := congrArg Fin.val h
  simp [idx0, idx1] at this

noncomputable def polyX (hn : n ≥ 2) : A K σ n := SkewPoly.var (idx0 hn)
noncomputable def polyY (hn : n ≥ 2) : A K σ n := SkewPoly.var (idx1 hn)

noncomputable def polyF (hn : n ≥ 2) : A K σ n := SkewPoly.add (polyX hn) SkewPoly.one
noncomputable def polyG (hn : n ≥ 2) (b : K) : A K σ n := SkewPoly.add (polyY hn) (SkewPoly.const b)

def lam (σ : FieldAut K) (b : K) : K := fsub (σ.fn b) b

theorem lam_ne_zero {b : K} (hb : σ.fn b ≠ b) : lam σ b ≠ fzero := fsub_ne_zero hb

noncomputable def polyU (hn : n ≥ 2) (b : K) : A K σ n :=
  SkewPoly.mul (SkewPoly.const (finv (lam σ b)))
               (SkewPoly.add (polyY hn) (SkewPoly.const (σ.fn b)))

noncomputable def polyV (hn : n ≥ 2) (b : K) : A K σ n :=
  SkewPoly.mul (SkewPoly.const (fneg (finv (lam σ b))))
               (SkewPoly.add (polyX hn) SkewPoly.one)

/-- Key unimodularity identity: u * f + v * g = 1 in A = K[x_1, ..., x_n; σ]. -/
theorem unimodular (hn : n ≥ 2) {b : K} (hb : σ.fn b ≠ b) :
    SkewPoly.add (SkewPoly.mul (polyU (σ := σ) hn b) (polyF hn))
                 (SkewPoly.mul (polyV (σ := σ) hn b) (polyG hn b)) = SkewPoly.one := by
  unfold polyU polyV polyF polyG
  let x : A K σ n := polyX hn
  let y : A K σ n := polyY hn
  let c : K := finv (lam σ b)
  change SkewPoly.add (SkewPoly.mul (SkewPoly.mul (SkewPoly.const c) (SkewPoly.add y (SkewPoly.const (σ.fn b)))) (SkewPoly.add x SkewPoly.one))
                      (SkewPoly.mul (SkewPoly.mul (SkewPoly.const (fneg c)) (SkewPoly.add x SkewPoly.one)) (SkewPoly.add y (SkewPoly.const b))) = SkewPoly.one
  have hdiff : SkewPoly.add
      (SkewPoly.mul (SkewPoly.add y (SkewPoly.const (σ.fn b))) (SkewPoly.add x SkewPoly.one))
      (SkewPoly.neg (SkewPoly.mul (SkewPoly.add x SkewPoly.one) (SkewPoly.add y (SkewPoly.const b)))) =
      SkewPoly.const (lam σ b) := by
    ext γ
    have h1 : SkewPoly.mul (SkewPoly.add y (SkewPoly.const (σ.fn b))) (SkewPoly.add x SkewPoly.one) =
        SkewPoly.add (SkewPoly.add (SkewPoly.mul y x) y)
                     (SkewPoly.add (SkewPoly.mul (SkewPoly.const (σ.fn b)) x) (SkewPoly.const (σ.fn b))) := by
      rw [SkewPoly.right_distrib, SkewPoly.left_distrib, SkewPoly.left_distrib,
          SkewPoly.mul_one, SkewPoly.mul_one]
    have h2 : SkewPoly.mul (SkewPoly.add x SkewPoly.one) (SkewPoly.add y (SkewPoly.const b)) =
        SkewPoly.add (SkewPoly.add (SkewPoly.mul x y) (SkewPoly.mul (SkewPoly.const (σ.fn b)) x))
                     (SkewPoly.add y (SkewPoly.const b)) := by
      rw [SkewPoly.right_distrib, SkewPoly.left_distrib, SkewPoly.left_distrib,
          SkewPoly.one_mul, SkewPoly.one_mul]
      have hxb : SkewPoly.mul x (SkewPoly.const b) = SkewPoly.mul (SkewPoly.const (σ.fn b)) x :=
        SkewPoly.var_const (idx0 hn) b
      rw [hxb]
    have hxy : SkewPoly.mul y x = SkewPoly.mul x y := SkewPoly.var_comm (idx1 hn) (idx0 hn)
    rw [h1, h2, hxy]
    change fadd (fadd (fadd ((SkewPoly.mul x y).coeff γ) (y.coeff γ))
                      (fadd ((SkewPoly.mul (SkewPoly.const (σ.fn b)) x).coeff γ) ((SkewPoly.const (σ.fn b)).coeff γ)))
                (fneg (fadd (fadd ((SkewPoly.mul x y).coeff γ) ((SkewPoly.mul (SkewPoly.const (σ.fn b)) x).coeff γ))
                            (fadd (y.coeff γ) ((SkewPoly.const b).coeff γ)))) =
           (SkewPoly.const (lam σ b)).coeff γ
    let t1 := (SkewPoly.mul x y).coeff γ
    let t2 := y.coeff γ
    let t3 := (SkewPoly.mul (SkewPoly.const (σ.fn b)) x).coeff γ
    let t4 := (SkewPoly.const (σ := σ) (σ.fn b)).coeff γ
    let t5 := (SkewPoly.const (σ := σ) b).coeff γ
    change fadd (fadd (fadd t1 t2) (fadd t3 t4)) (fneg (fadd (fadd t1 t3) (fadd t2 t5))) =
           (SkewPoly.const (lam σ b)).coeff γ
    have hcancel : fadd (fadd (fadd t1 t2) (fadd t3 t4))
                        (fneg (fadd (fadd t1 t3) (fadd t2 t5))) = fsub t4 t5 := by
      rw [fneg_add, fneg_add, fneg_add]
      have hstep : fadd (fadd (fadd t1 t2) (fadd t3 t4))
                        (fadd (fadd (fneg t1) (fneg t3)) (fadd (fneg t2) (fneg t5))) =
                   fadd (fadd (fadd t1 (fneg t1)) (fadd t2 (fneg t2)))
                        (fadd (fadd t3 (fneg t3)) (fadd t4 (fneg t5))) := by
        have l1 : fadd (fadd t1 t2) (fadd t3 t4) = fadd t1 (fadd t2 (fadd t3 t4)) := by
          rw [fadd_assoc]
        have l2 : fadd (fadd (fneg t1) (fneg t3)) (fadd (fneg t2) (fneg t5)) =
                  fadd (fneg t1) (fadd (fneg t2) (fadd (fneg t3) (fneg t5))) := by
          rw [fadd_assoc, ← fadd_assoc (fneg t3) (fneg t2), fadd_comm (fneg t3) (fneg t2), fadd_assoc]
        rw [l1, l2]
        have pair4 : ∀ a1 a2 a3 a4 b1 b2 b3 b4 : K,
            fadd (fadd a1 (fadd a2 (fadd a3 a4))) (fadd b1 (fadd b2 (fadd b3 b4))) =
            fadd (fadd (fadd a1 b1) (fadd a2 b2)) (fadd (fadd a3 b3) (fadd a4 b4)) := by
          intro a1 a2 a3 a4 b1 b2 b3 b4
          have p2 : ∀ p q r s : K, fadd (fadd p q) (fadd r s) = fadd (fadd p r) (fadd q s) := by
            intro p q r s
            rw [fadd_assoc, ← fadd_assoc q r s, fadd_comm q r, fadd_assoc r q s, ← fadd_assoc]
          rw [p2 a1 _ b1 _, p2 a2 _ b2 _, p2 a3 a4 b3 b4, ← fadd_assoc (fadd a1 b1)]
        exact pair4 t1 t2 t3 t4 (fneg t1) (fneg t2) (fneg t3) (fneg t5)
      rw [hstep, fadd_right_neg, fadd_right_neg, fadd_right_neg, fzero_add, fzero_add, fzero_add]
      rfl
    rw [hcancel]
    by_cases hγ : γ = monomZero n
    · subst hγ; simp [t4, t5, SkewPoly.const, fsub_def, lam]
    · simp [t4, t5, SkewPoly.const, hγ, fsub_def, fneg_zero, fadd_zero]
  have hmul := congrArg (SkewPoly.mul (SkewPoly.const c)) hdiff
  rw [SkewPoly.left_distrib, SkewPoly.mul_neg, ← SkewPoly.mul_assoc, ← SkewPoly.mul_assoc] at hmul
  have hneg_c : SkewPoly.neg (SkewPoly.mul (SkewPoly.const c) (SkewPoly.add x SkewPoly.one)) =
      SkewPoly.mul (SkewPoly.const (fneg c)) (SkewPoly.add x SkewPoly.one) := by
    ext γ
    change fneg ((SkewPoly.mul (SkewPoly.const c) _).coeff γ) =
           (SkewPoly.mul (SkewPoly.const (fneg c)) _).coeff γ
    rw [SkewPoly.const_mul_coeff, SkewPoly.const_mul_coeff, fneg_mul]
  have hneg_prod : SkewPoly.neg (SkewPoly.mul (SkewPoly.mul (SkewPoly.const c) (SkewPoly.add x SkewPoly.one))
                                              (SkewPoly.add y (SkewPoly.const b))) =
      SkewPoly.mul (SkewPoly.mul (SkewPoly.const (fneg c)) (SkewPoly.add x SkewPoly.one))
                   (SkewPoly.add y (SkewPoly.const b)) := by
    rw [← SkewPoly.neg_mul, hneg_c]
  rw [hneg_prod] at hmul
  rw [hmul]
  ext γ
  rw [SkewPoly.const_mul_coeff]
  by_cases hγ : γ = monomZero n
  · subst hγ
    simp only [SkewPoly.one, SkewPoly.const, ite_true]
    exact finv_mul_cancel (lam_ne_zero hb)
  · simp [SkewPoly.one, SkewPoly.const, hγ, fmul_zero]

/-! ### 2×2 Matrices over A and the Idempotent Matrix E -/

structure Mat2 (R : Type) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R

noncomputable def mat2Id : Mat2 (A K σ n) :=
  ⟨SkewPoly.one, SkewPoly.zero, SkewPoly.zero, SkewPoly.one⟩

def mat2Zero : Mat2 (A K σ n) :=
  ⟨SkewPoly.zero, SkewPoly.zero, SkewPoly.zero, SkewPoly.zero⟩

noncomputable def mat2Diag01 : Mat2 (A K σ n) :=
  ⟨SkewPoly.zero, SkewPoly.zero, SkewPoly.zero, SkewPoly.one⟩

noncomputable def mat2DiagBlock : Nat → Mat2 (A K σ n)
  | 0 => mat2Zero
  | 1 => mat2Diag01
  | _ => mat2Id

def mat2Mul (M N : Mat2 (A K σ n)) : Mat2 (A K σ n) :=
  ⟨SkewPoly.add (SkewPoly.mul M.a11 N.a11) (SkewPoly.mul M.a12 N.a21),
   SkewPoly.add (SkewPoly.mul M.a11 N.a12) (SkewPoly.mul M.a12 N.a22),
   SkewPoly.add (SkewPoly.mul M.a21 N.a11) (SkewPoly.mul M.a22 N.a21),
   SkewPoly.add (SkewPoly.mul M.a21 N.a12) (SkewPoly.mul M.a22 N.a22)⟩

def rowMulMat2 (v : A K σ n × A K σ n) (M : Mat2 (A K σ n)) : A K σ n × A K σ n :=
  (SkewPoly.add (SkewPoly.mul v.1 M.a11) (SkewPoly.mul v.2 M.a21),
   SkewPoly.add (SkewPoly.mul v.1 M.a12) (SkewPoly.mul v.2 M.a22))

theorem mat2Mul_assoc (L M N : Mat2 (A K σ n)) :
    mat2Mul (mat2Mul L M) N = mat2Mul L (mat2Mul M N) := by
  have h1 : ∀ a b c d e f g h : A K σ n,
      SkewPoly.add (SkewPoly.mul (SkewPoly.add (SkewPoly.mul a b) (SkewPoly.mul c d)) e)
                   (SkewPoly.mul (SkewPoly.add (SkewPoly.mul a f) (SkewPoly.mul c g)) h) =
      SkewPoly.add (SkewPoly.mul a (SkewPoly.add (SkewPoly.mul b e) (SkewPoly.mul f h)))
                   (SkewPoly.mul c (SkewPoly.add (SkewPoly.mul d e) (SkewPoly.mul g h))) := by
    intro a b c d e f g h
    rw [SkewPoly.right_distrib, SkewPoly.right_distrib, SkewPoly.left_distrib, SkewPoly.left_distrib,
        SkewPoly.mul_assoc, SkewPoly.mul_assoc, SkewPoly.mul_assoc, SkewPoly.mul_assoc]
    rw [SkewPoly.add_assoc, ← SkewPoly.add_assoc (SkewPoly.mul c (SkewPoly.mul d e)),
        SkewPoly.add_comm (SkewPoly.mul c (SkewPoly.mul d e)),
        SkewPoly.add_assoc (SkewPoly.mul a (SkewPoly.mul f h)), ← SkewPoly.add_assoc]
  cases L; cases M; cases N
  unfold mat2Mul
  congr 1 <;> apply h1

theorem mat2Mul_id_left (M : Mat2 (A K σ n)) : mat2Mul mat2Id M = M := by
  cases M; unfold mat2Mul mat2Id
  simp only [SkewPoly.one_mul, SkewPoly.zero_mul, SkewPoly.add_zero, SkewPoly.zero_add]

theorem mat2Mul_id_right (M : Mat2 (A K σ n)) : mat2Mul M mat2Id = M := by
  cases M; unfold mat2Mul mat2Id
  simp only [SkewPoly.mul_one, SkewPoly.mul_zero, SkewPoly.add_zero, SkewPoly.zero_add]

theorem rowMulMat2_assoc (v : A K σ n × A K σ n) (M N : Mat2 (A K σ n)) :
    rowMulMat2 (rowMulMat2 v M) N = rowMulMat2 v (mat2Mul M N) := by
  have h1 : ∀ a b c d e f g h : A K σ n,
      SkewPoly.add (SkewPoly.mul (SkewPoly.add (SkewPoly.mul a b) (SkewPoly.mul c d)) e)
                   (SkewPoly.mul (SkewPoly.add (SkewPoly.mul a f) (SkewPoly.mul c g)) h) =
      SkewPoly.add (SkewPoly.mul a (SkewPoly.add (SkewPoly.mul b e) (SkewPoly.mul f h)))
                   (SkewPoly.mul c (SkewPoly.add (SkewPoly.mul d e) (SkewPoly.mul g h))) := by
    intro a b c d e f g h
    rw [SkewPoly.right_distrib, SkewPoly.right_distrib, SkewPoly.left_distrib, SkewPoly.left_distrib,
        SkewPoly.mul_assoc, SkewPoly.mul_assoc, SkewPoly.mul_assoc, SkewPoly.mul_assoc]
    rw [SkewPoly.add_assoc, ← SkewPoly.add_assoc (SkewPoly.mul c (SkewPoly.mul d e)),
        SkewPoly.add_comm (SkewPoly.mul c (SkewPoly.mul d e)),
        SkewPoly.add_assoc (SkewPoly.mul a (SkewPoly.mul f h)), ← SkewPoly.add_assoc]
  cases v; cases M; cases N
  unfold rowMulMat2 mat2Mul
  congr 1 <;> apply h1

/-- The explicit 2×2 idempotent matrix E = I_2 - [f; g][u, v] ∈ M_2(A). -/
noncomputable def Emat (hn : n ≥ 2) (b : K) : Mat2 (A K σ n) :=
  ⟨SkewPoly.sub SkewPoly.one (SkewPoly.mul (polyF hn) (polyU hn b)),
   SkewPoly.neg (SkewPoly.mul (polyF hn) (polyV hn b)),
   SkewPoly.neg (SkewPoly.mul (polyG hn b) (polyU hn b)),
   SkewPoly.sub SkewPoly.one (SkewPoly.mul (polyG hn b) (polyV hn b))⟩

theorem rowMul_Emat (hn : n ≥ 2) (b : K) (p q : A K σ n) :
    rowMulMat2 (p, q) (Emat hn b) =
    (SkewPoly.sub p (SkewPoly.mul (SkewPoly.add (SkewPoly.mul p (polyF hn)) (SkewPoly.mul q (polyG hn b))) (polyU hn b)),
     SkewPoly.sub q (SkewPoly.mul (SkewPoly.add (SkewPoly.mul p (polyF hn)) (SkewPoly.mul q (polyG hn b))) (polyV hn b))) := by
  unfold rowMulMat2 Emat SkewPoly.sub
  dsimp only
  have hneg_add : ∀ x y : A K σ n, SkewPoly.neg (SkewPoly.add x y) = SkewPoly.add (SkewPoly.neg x) (SkewPoly.neg y) := by
    intro x y; ext γ; exact fneg_add _ _
  congr 1
  · rw [SkewPoly.left_distrib, SkewPoly.mul_one, SkewPoly.mul_neg, SkewPoly.mul_neg,
        SkewPoly.right_distrib, SkewPoly.mul_assoc, SkewPoly.mul_assoc, hneg_add, SkewPoly.add_assoc]
  · rw [SkewPoly.left_distrib, SkewPoly.mul_one, SkewPoly.mul_neg, SkewPoly.mul_neg,
        SkewPoly.right_distrib, SkewPoly.mul_assoc, SkewPoly.mul_assoc, hneg_add,
        SkewPoly.add_comm (SkewPoly.neg (SkewPoly.mul p (SkewPoly.mul (polyF hn) (polyV hn b)))),
        SkewPoly.add_assoc,
        SkewPoly.add_comm (SkewPoly.neg (SkewPoly.mul q (SkewPoly.mul (polyG hn b) (polyV hn b)))),
        ← SkewPoly.add_assoc]

/-- The projective left A-module P = ker(φ : A² → A, (p, q) ↦ p f + q g). -/
def InP (hn : n ≥ 2) (b : K) (p q : A K σ n) : Prop :=
  SkewPoly.add (SkewPoly.mul p (polyF hn)) (SkewPoly.mul q (polyG hn b)) = SkewPoly.zero

theorem rowMul_Emat_inP (hn : n ≥ 2) {b : K} (hb : σ.fn b ≠ b) (p q : A K σ n) :
    InP hn b (rowMulMat2 (p, q) (Emat hn b)).1 (rowMulMat2 (p, q) (Emat hn b)).2 := by
  rw [rowMul_Emat]
  unfold InP SkewPoly.sub
  dsimp only
  rw [SkewPoly.right_distrib p, SkewPoly.right_distrib q, SkewPoly.neg_mul, SkewPoly.neg_mul,
      SkewPoly.mul_assoc, SkewPoly.mul_assoc]
  have hrearr : ∀ a1 b1 a2 b2 : A K σ n,
      SkewPoly.add (SkewPoly.add a1 (SkewPoly.neg b1)) (SkewPoly.add a2 (SkewPoly.neg b2)) =
      SkewPoly.add (SkewPoly.add a1 a2) (SkewPoly.neg (SkewPoly.add b1 b2)) := by
    intro a1 b1 a2 b2; ext γ
    change fadd (fadd (a1.coeff γ) (fneg (b1.coeff γ))) (fadd (a2.coeff γ) (fneg (b2.coeff γ))) =
           fadd (fadd (a1.coeff γ) (a2.coeff γ)) (fneg (fadd (b1.coeff γ) (b2.coeff γ)))
    rw [fneg_add, fadd_assoc, ← fadd_assoc (fneg (b1.coeff γ)) (a2.coeff γ),
        fadd_comm (fneg (b1.coeff γ)) (a2.coeff γ), fadd_assoc (a2.coeff γ), ← fadd_assoc]
  rw [hrearr, ← SkewPoly.left_distrib, unimodular hn hb, SkewPoly.mul_one, SkewPoly.add_right_neg]

theorem rowMul_Emat_of_inP {hn : n ≥ 2} {b : K} {p q : A K σ n} (h : InP hn b p q) :
    rowMulMat2 (p, q) (Emat hn b) = (p, q) := by
  rw [rowMul_Emat, h]
  unfold SkewPoly.sub
  have hneg0 : SkewPoly.neg (SkewPoly.zero (K := K) (σ := σ) (n := n)) = SkewPoly.zero := by
    ext γ; exact fneg_zero
  rw [SkewPoly.zero_mul, SkewPoly.zero_mul, hneg0, SkewPoly.add_zero, SkewPoly.add_zero]

/-- Characterization: P coincides with the left row space ⟨E⟩ of the idempotent matrix E. -/
theorem rowspace_Emat_iff (hn : n ≥ 2) {b : K} (hb : σ.fn b ≠ b) (p q : A K σ n) :
    (∃ a c : A K σ n, rowMulMat2 (a, c) (Emat hn b) = (p, q)) ↔ InP hn b p q := by
  constructor
  · rintro ⟨a, c, heq⟩
    have h := rowMul_Emat_inP hn hb a c
    rw [heq] at h
    exact h
  · intro h
    exact ⟨p, q, rowMul_Emat_of_inP h⟩

/-- E is an idempotent 2×2 matrix over A: E² = E. -/
theorem Emat_idempotent (hn : n ≥ 2) {b : K} (hb : σ.fn b ≠ b) :
    mat2Mul (Emat (σ := σ) hn b) (Emat hn b) = Emat hn b := by
  have hrow1 : rowMulMat2 (SkewPoly.one, SkewPoly.zero) (mat2Mul (Emat (σ := σ) hn b) (Emat hn b)) =
               rowMulMat2 (SkewPoly.one, SkewPoly.zero) (Emat hn b) := by
    rw [← rowMulMat2_assoc]
    exact rowMul_Emat_of_inP (rowMul_Emat_inP hn hb SkewPoly.one SkewPoly.zero)
  have hrow2 : rowMulMat2 (SkewPoly.zero, SkewPoly.one) (mat2Mul (Emat (σ := σ) hn b) (Emat hn b)) =
               rowMulMat2 (SkewPoly.zero, SkewPoly.one) (Emat hn b) := by
    rw [← rowMulMat2_assoc]
    exact rowMul_Emat_of_inP (rowMul_Emat_inP hn hb SkewPoly.zero SkewPoly.one)
  have hsimp1 : ∀ M : Mat2 (A K σ n),
      rowMulMat2 (SkewPoly.one, SkewPoly.zero) M = (M.a11, M.a12) := by
    intro M; unfold rowMulMat2
    simp only [SkewPoly.one_mul, SkewPoly.zero_mul, SkewPoly.add_zero]
  have hsimp2 : ∀ M : Mat2 (A K σ n),
      rowMulMat2 (SkewPoly.zero, SkewPoly.one) M = (M.a21, M.a22) := by
    intro M; unfold rowMulMat2
    simp only [SkewPoly.one_mul, SkewPoly.zero_mul, SkewPoly.zero_add]
  rw [hsimp1, hsimp1] at hrow1
  rw [hsimp2, hsimp2] at hrow2
  have h1 := Prod.mk.inj hrow1
  have h2 := Prod.mk.inj hrow2
  cases hm : mat2Mul (Emat (σ := σ) hn b) (Emat hn b)
  cases he : Emat (σ := σ) hn b
  rw [hm, he] at h1 h2
  dsimp only at h1 h2
  rw [h1.1, h1.2, h2.1, h2.2]

/-- P is stably free of rank 1: explicit left A-module isomorphism P ⊕ A ≅ A². -/
theorem stably_free_rank_1 (hn : n ≥ 2) {b : K} (hb : σ.fn b ≠ b) :
    ∃ (toA2 : { v : A K σ n × A K σ n // InP hn b v.1 v.2 } × A K σ n → A K σ n × A K σ n)
      (fromA2 : A K σ n × A K σ n → { v : A K σ n × A K σ n // InP hn b v.1 v.2 } × A K σ n),
      (∀ x, fromA2 (toA2 x) = x) ∧
      (∀ y, toA2 (fromA2 y) = y) ∧
      (∀ (r : A K σ n) (v : { v : A K σ n × A K σ n // InP hn b v.1 v.2 }) (a : A K σ n),
        toA2 (⟨(SkewPoly.mul r v.1.1, SkewPoly.mul r v.1.2), by
          unfold InP; rw [SkewPoly.mul_assoc, SkewPoly.mul_assoc, ← SkewPoly.left_distrib, v.2, SkewPoly.mul_zero]⟩,
          SkewPoly.mul r a) =
        (SkewPoly.mul r (toA2 (v, a)).1, SkewPoly.mul r (toA2 (v, a)).2)) := by
  let toA2 : { v : A K σ n × A K σ n // InP hn b v.1 v.2 } × A K σ n → A K σ n × A K σ n :=
    fun ⟨⟨(p, q), _⟩, a⟩ =>
      (SkewPoly.add p (SkewPoly.mul a (polyU hn b)),
       SkewPoly.add q (SkewPoly.mul a (polyV hn b)))
  let fromA2 : A K σ n × A K σ n → { v : A K σ n × A K σ n // InP hn b v.1 v.2 } × A K σ n :=
    fun (x, y) =>
      (⟨rowMulMat2 (x, y) (Emat hn b), rowMul_Emat_inP hn hb x y⟩,
       SkewPoly.add (SkewPoly.mul x (polyF hn)) (SkewPoly.mul y (polyG hn b)))
  refine ⟨toA2, fromA2, ?_, ?_, ?_⟩
  · rintro ⟨⟨⟨p, q⟩, hP⟩, a⟩
    unfold toA2 fromA2
    have hphi : SkewPoly.add (SkewPoly.mul (SkewPoly.add p (SkewPoly.mul a (polyU hn b))) (polyF hn))
                             (SkewPoly.mul (SkewPoly.add q (SkewPoly.mul a (polyV hn b))) (polyG hn b)) = a := by
      rw [SkewPoly.right_distrib, SkewPoly.right_distrib, SkewPoly.mul_assoc, SkewPoly.mul_assoc]
      have hre : ∀ w1 w2 w3 w4 : A K σ n,
          SkewPoly.add (SkewPoly.add w1 w2) (SkewPoly.add w3 w4) =
          SkewPoly.add (SkewPoly.add w1 w3) (SkewPoly.add w2 w4) := by
        intro w1 w2 w3 w4
        rw [SkewPoly.add_assoc, ← SkewPoly.add_assoc w2 w3 w4, SkewPoly.add_comm w2 w3,
            SkewPoly.add_assoc w3 w2 w4, ← SkewPoly.add_assoc]
      rw [hre, hP, SkewPoly.zero_add, ← SkewPoly.left_distrib, unimodular hn hb, SkewPoly.mul_one]
    have hrow : rowMulMat2 (SkewPoly.add p (SkewPoly.mul a (polyU hn b)),
                            SkewPoly.add q (SkewPoly.mul a (polyV hn b))) (Emat hn b) = (p, q) := by
      rw [rowMul_Emat, hphi]
      unfold SkewPoly.sub
      rw [SkewPoly.add_assoc, SkewPoly.add_right_neg, SkewPoly.add_zero,
          SkewPoly.add_assoc, SkewPoly.add_right_neg, SkewPoly.add_zero]
    simp only [hphi, Prod.mk.injEq, Subtype.mk.injEq, and_true]
    exact hrow
  · rintro ⟨x, y⟩
    unfold toA2 fromA2
    dsimp only
    rw [rowMul_Emat]
    unfold SkewPoly.sub
    dsimp only
    rw [SkewPoly.add_assoc, SkewPoly.add_left_neg, SkewPoly.add_zero,
        SkewPoly.add_assoc, SkewPoly.add_left_neg, SkewPoly.add_zero]
  · intro r ⟨⟨p, q⟩, hP⟩ a
    unfold toA2
    dsimp only
    rw [SkewPoly.left_distrib, SkewPoly.left_distrib, SkewPoly.mul_assoc, SkewPoly.mul_assoc]

/-! ### No Nonzero Degree ≤ 1 Syzygies in P -/

theorem no_deg_le_1_syzygy (hn : n ≥ 2) {b : K} (hb : σ.fn b ≠ b) {p q : A K σ n}
    (hP : InP hn b p q)
    (hp : SkewPoly.IsDegLe p 1) (hq : SkewPoly.IsDegLe q 1) :
    p = SkewPoly.zero ∧ q = SkewPoly.zero := by
  have hcoeff : ∀ γ : Monom n,
      fadd ((SkewPoly.mul p (polyF hn)).coeff γ) ((SkewPoly.mul q (polyG hn b)).coeff γ) = fzero := by
    intro γ
    exact congrArg (fun r => r.coeff γ) hP
  have hpf : ∀ γ : Monom n,
      (SkewPoly.mul p (polyF hn)).coeff γ =
      fadd ((SkewPoly.mul p (polyX hn)).coeff γ) (p.coeff γ) := by
    intro γ; unfold polyF; rw [SkewPoly.left_distrib, SkewPoly.mul_one]; rfl
  have hqg : ∀ γ : Monom n,
      (SkewPoly.mul q (polyG hn b)).coeff γ =
      fadd ((SkewPoly.mul q (polyY hn)).coeff γ) (fmul (q.coeff γ) (σ.iter (monomDeg γ) b)) := by
    intro γ; unfold polyG; rw [SkewPoly.left_distrib]
    change fadd ((SkewPoly.mul q (polyY hn)).coeff γ) ((SkewPoly.mul q (SkewPoly.const b)).coeff γ) = _
    rw [SkewPoly.mul_const_coeff]
  have hp_var : ∀ k : Fin n, k ≠ idx1 hn → p.coeff (monomUnit k) = fzero := by
    intro k hk
    let γ := monomAdd (monomUnit k) (monomUnit (idx0 hn))
    have hγdeg : monomDeg γ = 2 := by rw [monomDeg_add, monomDeg_unit, monomDeg_unit]
    have h1 := hcoeff γ
    rw [hpf, hqg, hp γ (by omega), hq γ (by omega), fadd_zero, fzero_mul, fadd_zero] at h1
    have hle0 : monomLe (monomUnit (idx0 hn)) γ := fun i => Nat.le_add_left _ _
    have hsub0 : monomSub γ (monomUnit (idx0 hn)) = monomUnit k := by
      funext i; exact Nat.add_sub_cancel _ _
    have hpx : (SkewPoly.mul p (polyX hn)).coeff γ = p.coeff (monomUnit k) := by
      unfold polyX; rw [SkewPoly.mul_var_coeff]; simp [hle0, hsub0]
    have hqy : (SkewPoly.mul q (polyY hn)).coeff γ = fzero := by
      unfold polyY; rw [SkewPoly.mul_var_coeff]
      have hnle : ¬ monomLe (monomUnit (idx1 hn)) γ := by
        intro hle
        have := hle (idx1 hn)
        have h10 : idx1 hn ≠ idx0 hn := (idx0_ne_idx1 hn).symm
        simp [γ, monomAdd, monomUnit, h10, hk.symm] at this
      simp [hnle]
    rw [hpx, hqy, fadd_zero] at h1
    exact h1
  have hq_var : ∀ k : Fin n, k ≠ idx0 hn → q.coeff (monomUnit k) = fzero := by
    intro k hk
    let γ := monomAdd (monomUnit k) (monomUnit (idx1 hn))
    have hγdeg : monomDeg γ = 2 := by rw [monomDeg_add, monomDeg_unit, monomDeg_unit]
    have h1 := hcoeff γ
    rw [hpf, hqg, hp γ (by omega), hq γ (by omega), fadd_zero, fzero_mul, fadd_zero] at h1
    have hle1 : monomLe (monomUnit (idx1 hn)) γ := fun i => Nat.le_add_left _ _
    have hsub1 : monomSub γ (monomUnit (idx1 hn)) = monomUnit k := by
      funext i; exact Nat.add_sub_cancel _ _
    have hqy : (SkewPoly.mul q (polyY hn)).coeff γ = q.coeff (monomUnit k) := by
      unfold polyY; rw [SkewPoly.mul_var_coeff]; simp [hle1, hsub1]
    have hpx : (SkewPoly.mul p (polyX hn)).coeff γ = fzero := by
      unfold polyX; rw [SkewPoly.mul_var_coeff]
      have hnle : ¬ monomLe (monomUnit (idx0 hn)) γ := by
        intro hle
        have := hle (idx0 hn)
        have h01 : idx0 hn ≠ idx1 hn := idx0_ne_idx1 hn
        simp [γ, monomAdd, monomUnit, h01, hk.symm] at this
      simp [hnle]
    rw [hpx, hqy, fzero_add] at h1
    exact h1
  have hxy : fadd (p.coeff (monomUnit (idx1 hn))) (q.coeff (monomUnit (idx0 hn))) = fzero := by
    let γ := monomAdd (monomUnit (idx0 hn)) (monomUnit (idx1 hn))
    have hγdeg : monomDeg γ = 2 := by rw [monomDeg_add, monomDeg_unit, monomDeg_unit]
    have h1 := hcoeff γ
    rw [hpf, hqg, hp γ (by omega), hq γ (by omega), fadd_zero, fzero_mul, fadd_zero] at h1
    have hle0 : monomLe (monomUnit (idx0 hn)) γ := fun i => Nat.le_add_right _ _
    have hsub0 : monomSub γ (monomUnit (idx0 hn)) = monomUnit (idx1 hn) := by
      funext i; exact Nat.add_sub_cancel_left _ _
    have hle1 : monomLe (monomUnit (idx1 hn)) γ := fun i => Nat.le_add_left _ _
    have hsub1 : monomSub γ (monomUnit (idx1 hn)) = monomUnit (idx0 hn) := by
      funext i; exact Nat.add_sub_cancel _ _
    have hpx : (SkewPoly.mul p (polyX hn)).coeff γ = p.coeff (monomUnit (idx1 hn)) := by
      unfold polyX; rw [SkewPoly.mul_var_coeff]; simp [hle0, hsub0]
    have hqy : (SkewPoly.mul q (polyY hn)).coeff γ = q.coeff (monomUnit (idx0 hn)) := by
      unfold polyY; rw [SkewPoly.mul_var_coeff]; simp [hle1, hsub1]
    rw [hpx, hqy] at h1
    exact h1
  have hq0_eq : q.coeff (monomUnit (idx0 hn)) = fneg (p.coeff (monomUnit (idx1 hn))) :=
    (fneg_eq_of_add_eq_zero hxy).symm
  have hx0 : fadd (p.coeff (monomZero n)) (fmul (q.coeff (monomUnit (idx0 hn))) (σ.fn b)) = fzero := by
    let γ := monomUnit (idx0 hn)
    have h1 := hcoeff γ
    rw [hpf, hqg, monomDeg_unit, FieldAut.iter_one] at h1
    have hpx : (SkewPoly.mul p (polyX hn)).coeff γ = p.coeff (monomZero n) := by
      unfold polyX; rw [SkewPoly.mul_var_coeff]
      have hle : monomLe (monomUnit (idx0 hn)) γ := monomLe_refl γ
      have hsub : monomSub γ (monomUnit (idx0 hn)) = monomZero n := by funext i; exact Nat.sub_self _
      simp [hle, hsub]
    have hqy : (SkewPoly.mul q (polyY hn)).coeff γ = fzero := by
      unfold polyY; rw [SkewPoly.mul_var_coeff]
      have hnle : ¬ monomLe (monomUnit (idx1 hn)) γ := by
        intro hle; have := hle (idx1 hn)
        have h10 : idx1 hn ≠ idx0 hn := (idx0_ne_idx1 hn).symm
        simp [γ, monomUnit, h10] at this
      simp [hnle]
    have hp0 : p.coeff γ = fzero := hp_var (idx0 hn) (idx0_ne_idx1 hn)
    rw [hpx, hqy, hp0, fadd_zero, fzero_add] at h1
    exact h1
  have hx1 : fadd (p.coeff (monomUnit (idx1 hn))) (q.coeff (monomZero n)) = fzero := by
    let γ := monomUnit (idx1 hn)
    have h1 := hcoeff γ
    rw [hpf, hqg] at h1
    have hpx : (SkewPoly.mul p (polyX hn)).coeff γ = fzero := by
      unfold polyX; rw [SkewPoly.mul_var_coeff]
      have hnle : ¬ monomLe (monomUnit (idx0 hn)) γ := by
        intro hle; have := hle (idx0 hn)
        have h01 : idx0 hn ≠ idx1 hn := idx0_ne_idx1 hn
        simp [γ, monomUnit, h01] at this
      simp [hnle]
    have hqy : (SkewPoly.mul q (polyY hn)).coeff γ = q.coeff (monomZero n) := by
      unfold polyY; rw [SkewPoly.mul_var_coeff]
      have hle : monomLe (monomUnit (idx1 hn)) γ := monomLe_refl γ
      have hsub : monomSub γ (monomUnit (idx1 hn)) = monomZero n := by funext i; exact Nat.sub_self _
      simp [hle, hsub]
    have hq1 : q.coeff γ = fzero := hq_var (idx1 hn) (idx0_ne_idx1 hn).symm
    rw [hpx, hqy, hq1, fzero_add, fzero_mul, fadd_zero] at h1
    exact h1
  have hconst : fadd (p.coeff (monomZero n)) (fmul (q.coeff (monomZero n)) b) = fzero := by
    let γ := monomZero n
    have h1 := hcoeff γ
    rw [hpf, hqg, monomDeg_zero, FieldAut.iter_zero] at h1
    have hpx : (SkewPoly.mul p (polyX hn)).coeff γ = fzero := by
      unfold polyX; rw [SkewPoly.mul_var_coeff]
      have hnle : ¬ monomLe (monomUnit (idx0 hn)) γ := by
        intro hle; have := hle (idx0 hn); simp [γ, monomZero, monomUnit] at this
      simp [hnle]
    have hqy : (SkewPoly.mul q (polyY hn)).coeff γ = fzero := by
      unfold polyY; rw [SkewPoly.mul_var_coeff]
      have hnle : ¬ monomLe (monomUnit (idx1 hn)) γ := by
        intro hle; have := hle (idx1 hn); simp [γ, monomZero, monomUnit] at this
      simp [hnle]
    rw [hpx, hqy, fzero_add, fzero_add] at h1
    exact h1
  have hqzero_eq : q.coeff (monomZero n) = fneg (p.coeff (monomUnit (idx1 hn))) :=
    (fneg_eq_of_add_eq_zero hx1).symm
  have hpzero_eq1 : p.coeff (monomZero n) = fmul (p.coeff (monomUnit (idx1 hn))) (σ.fn b) := by
    rw [hq0_eq, fneg_mul] at hx0
    have := fneg_eq_of_add_eq_zero hx0
    have h2 := congrArg fneg this
    rw [fneg_neg, fneg_neg] at h2
    exact h2
  have hkey : fmul (p.coeff (monomUnit (idx1 hn))) (lam σ b) = fzero := by
    rw [hpzero_eq1, hqzero_eq, fneg_mul] at hconst
    rw [lam, fsub_def, fleft_distrib, fmul_neg]
    exact hconst
  have hp1_zero : p.coeff (monomUnit (idx1 hn)) = fzero := by
    cases fmul_eq_zero hkey with
    | inl h0 => exact h0
    | inr h0 => exact absurd h0 (lam_ne_zero hb)
  have hq0_zero : q.coeff (monomUnit (idx0 hn)) = fzero := by
    rw [hq0_eq, hp1_zero, fneg_zero]
  have hp0_zero : p.coeff (monomZero n) = fzero := by
    rw [hpzero_eq1, hp1_zero, fzero_mul]
  have hqzero_zero : q.coeff (monomZero n) = fzero := by
    rw [hqzero_eq, hp1_zero, fneg_zero]
  have deg1_eq_unit : ∀ α : Monom n, monomDeg α = 1 → ∃ k : Fin n, α = monomUnit k := by
    intro α hdeg
    have hex : ∃ k : Fin n, α k ≠ 0 := by
      apply Classical.byContradiction
      intro hno
      have h0 : α = monomZero n := by
        funext i
        apply Classical.byContradiction
        intro hne; exact hno ⟨i, hne⟩
      rw [h0, monomDeg_zero] at hdeg; omega
    rcases hex with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hle : monomLe (monomUnit k) α := by
      intro i
      by_cases hi : i = k
      · subst hi; simp [monomUnit]; omega
      · simp [monomUnit, hi]
    have hsub_deg : monomDeg (monomSub α (monomUnit k)) = 0 := by
      have := monomDeg_sub_add hle
      rw [monomDeg_unit, hdeg] at this; omega
    have hsub0 := monomDeg_eq_zero hsub_deg
    funext i
    have hi := congrFun hsub0 i
    have hlei := hle i
    unfold monomSub at hi; unfold monomZero at hi; omega
  constructor
  · ext α
    by_cases hd0 : monomDeg α = 0
    · rw [monomDeg_eq_zero hd0]; exact hp0_zero
    · by_cases hd1 : monomDeg α = 1
      · rcases deg1_eq_unit α hd1 with ⟨k, rfl⟩
        by_cases hk : k = idx1 hn
        · subst hk; exact hp1_zero
        · exact hp_var k hk
      · exact hp α (by omega)
  · ext α
    by_cases hd0 : monomDeg α = 0
    · rw [monomDeg_eq_zero hd0]; exact hqzero_zero
    · by_cases hd1 : monomDeg α = 1
      · rcases deg1_eq_unit α hd1 with ⟨k, rfl⟩
        by_cases hk : k = idx0 hn
        · subst hk; exact hq0_zero
        · exact hq_var k hk
      · exact hq α (by omega)

/-! ### Two Explicit K-Linearly Independent Degree-2 Syzygies in P -/

noncomputable def polyX2 (hn : n ≥ 2) : A K σ n := SkewPoly.mul (polyX hn) (polyX hn)
noncomputable def polyXY (hn : n ≥ 2) : A K σ n := SkewPoly.mul (polyX hn) (polyY hn)
noncomputable def polyY2 (hn : n ≥ 2) : A K σ n := SkewPoly.mul (polyY hn) (polyY hn)

noncomputable def syzP1 (hn : n ≥ 2) (b : K) : A K σ n :=
  let b0 := b
  let b1 := σ.fn b
  let b2 := σ.fn b1
  SkewPoly.add
    (SkewPoly.add
      (SkewPoly.mul (SkewPoly.const (fsub b1 b0)) (polyY2 hn))
      (SkewPoly.mul (SkewPoly.const (fmul b1 (fsub b2 b0))) (polyY hn)))
    (SkewPoly.const (fmul (fmul b0 b1) (fsub b2 b1)))

noncomputable def syzQ1 (hn : n ≥ 2) (b : K) : A K σ n :=
  let b0 := b
  let b1 := σ.fn b
  let b2 := σ.fn b1
  SkewPoly.add
    (SkewPoly.add
      (SkewPoly.mul (SkewPoly.const (fsub b0 b1)) (polyXY hn))
      (SkewPoly.mul (SkewPoly.const (fmul b0 (fsub b1 b2))) (polyX hn)))
    (SkewPoly.add
      (SkewPoly.mul (SkewPoly.const (fsub b0 b1)) (polyY hn))
      (SkewPoly.const (fmul b1 (fsub b1 b2))))

noncomputable def syzP2 (hn : n ≥ 2) (b : K) : A K σ n :=
  let b0 := b
  let b1 := σ.fn b
  let b2 := σ.fn b1
  SkewPoly.add
    (SkewPoly.add
      (SkewPoly.mul (SkewPoly.const (fsub b0 b1)) (polyXY hn))
      (SkewPoly.mul (SkewPoly.const (fmul b2 (fsub b0 b1))) (polyX hn)))
    (SkewPoly.add
      (SkewPoly.mul (SkewPoly.const (fsub b1 b2)) (polyY hn))
      (SkewPoly.const (fmul b0 (fsub b1 b2))))

noncomputable def syzQ2 (hn : n ≥ 2) (b : K) : A K σ n :=
  let b0 := b
  let b1 := σ.fn b
  let b2 := σ.fn b1
  SkewPoly.add
    (SkewPoly.add
      (SkewPoly.mul (SkewPoly.const (fsub b1 b0)) (polyX2 hn))
      (SkewPoly.mul (SkewPoly.const (fsub b2 b0)) (polyX hn)))
    (SkewPoly.const (fsub b2 b1))

/-! ### Helper lemmas for degree bounds and polynomial identities -/

theorem isDegLe_const (c : K) (d : Nat) :
    SkewPoly.IsDegLe (SkewPoly.const (σ := σ) (n := n) c) d := by
  intro α hdeg
  have hne : α ≠ monomZero n := fun h => by rw [h, monomDeg_zero] at hdeg; omega
  simp [SkewPoly.const, hne]

theorem isDegLe_var (i : Fin n) {d : Nat} (hd : 1 ≤ d) :
    SkewPoly.IsDegLe (SkewPoly.var (K := K) (σ := σ) i) d := by
  intro α hdeg
  have hne : α ≠ monomUnit i := fun h => by rw [h, monomDeg_unit] at hdeg; omega
  simp [SkewPoly.var, hne]

theorem isDegLe_add {p q : A K σ n} {d : Nat}
    (hp : SkewPoly.IsDegLe p d) (hq : SkewPoly.IsDegLe q d) :
    SkewPoly.IsDegLe (SkewPoly.add p q) d := by
  intro α hdeg
  change fadd (p.coeff α) (q.coeff α) = fzero
  rw [hp α hdeg, hq α hdeg, fadd_zero]

theorem isDegLe_const_mul {p : A K σ n} {d : Nat} (c : K) (hp : SkewPoly.IsDegLe p d) :
    SkewPoly.IsDegLe (SkewPoly.mul (SkewPoly.const c) p) d := by
  intro α hdeg
  rw [SkewPoly.const_mul_coeff, hp α hdeg, fmul_zero]

theorem isDegLe_mul {p q : A K σ n} {dp dq : Nat}
    (hp : SkewPoly.IsDegLe p dp) (hq : SkewPoly.IsDegLe q dq) :
    SkewPoly.IsDegLe (SkewPoly.mul p q) (dp + dq) := by
  intro γ hdeg
  change listSum ((subMonoms γ).map _) = fzero
  rw [listSum_map_congr (g := fun _ => fzero)]
  · exact listSum_map_zero _
  · intro α hα
    have hsum := monomDeg_sub_add (mem_subMonoms.mp hα)
    by_cases h1 : monomDeg α > dp
    · rw [hp α h1, fzero_mul]
    · rw [hq _ (by omega), σ.iter_map_zero, fmul_zero]

theorem const_mul_const (c1 c2 : K) :
    SkewPoly.mul (SkewPoly.const (σ := σ) (n := n) c1) (SkewPoly.const c2) =
    SkewPoly.const (fmul c1 c2) := by
  ext γ
  rw [SkewPoly.const_mul_coeff]
  by_cases h : γ = monomZero n
  · subst h; simp [SkewPoly.const]
  · simp [SkewPoly.const, h, fmul_zero]

theorem polyX_mul_const (hn : n ≥ 2) (c : K) :
    SkewPoly.mul (polyX (σ := σ) hn) (SkewPoly.const c) =
    SkewPoly.mul (SkewPoly.const (σ.fn c)) (polyX hn) :=
  SkewPoly.var_const (idx0 hn) c

theorem polyY_mul_const (hn : n ≥ 2) (c : K) :
    SkewPoly.mul (polyY (σ := σ) hn) (SkewPoly.const c) =
    SkewPoly.mul (SkewPoly.const (σ.fn c)) (polyY hn) :=
  SkewPoly.var_const (idx1 hn) c

theorem polyY_mul_polyX (hn : n ≥ 2) :
    SkewPoly.mul (polyY (σ := σ) hn) (polyX hn) = polyXY hn :=
  SkewPoly.var_comm (idx1 hn) (idx0 hn)

theorem polyXY_mul_const (hn : n ≥ 2) (c : K) :
    SkewPoly.mul (polyXY (σ := σ) hn) (SkewPoly.const c) =
    SkewPoly.mul (SkewPoly.const (σ.fn (σ.fn c))) (polyXY hn) := by
  unfold polyXY
  rw [SkewPoly.mul_assoc, polyY_mul_const, ← SkewPoly.mul_assoc, polyX_mul_const, SkewPoly.mul_assoc]

theorem polyX2_mul_const (hn : n ≥ 2) (c : K) :
    SkewPoly.mul (polyX2 (σ := σ) hn) (SkewPoly.const c) =
    SkewPoly.mul (SkewPoly.const (σ.fn (σ.fn c))) (polyX2 hn) := by
  unfold polyX2
  rw [SkewPoly.mul_assoc, polyX_mul_const, ← SkewPoly.mul_assoc, polyX_mul_const, SkewPoly.mul_assoc]

theorem polyY2_mul_x (hn : n ≥ 2) :
    SkewPoly.mul (polyY2 (σ := σ) hn) (polyX hn) = SkewPoly.mul (polyXY hn) (polyY hn) := by
  unfold polyY2 polyXY polyX polyY
  rw [SkewPoly.mul_assoc, SkewPoly.var_comm (idx1 hn) (idx0 hn), ← SkewPoly.mul_assoc,
      SkewPoly.var_comm (idx1 hn) (idx0 hn)]

theorem polyX2_mul_y (hn : n ≥ 2) :
    SkewPoly.mul (polyX2 (σ := σ) hn) (polyY hn) = SkewPoly.mul (polyXY hn) (polyX hn) := by
  unfold polyX2 polyXY polyX polyY
  rw [SkewPoly.mul_assoc, SkewPoly.var_comm (idx0 hn) (idx1 hn), ← SkewPoly.mul_assoc,
      SkewPoly.var_comm (idx1 hn) (idx0 hn)]

theorem const_mul_add_const_mul (c1 c2 : K) (m : A K σ n) :
    SkewPoly.add (SkewPoly.mul (SkewPoly.const c1) m) (SkewPoly.mul (SkewPoly.const c2) m) =
    SkewPoly.mul (SkewPoly.const (fadd c1 c2)) m := by
  ext γ
  change fadd ((SkewPoly.mul (SkewPoly.const c1) m).coeff γ) ((SkewPoly.mul (SkewPoly.const c2) m).coeff γ) = _
  rw [SkewPoly.const_mul_coeff, SkewPoly.const_mul_coeff, SkewPoly.const_mul_coeff, fright_distrib]

theorem const_zero_eq_zero : SkewPoly.const (σ := σ) (n := n) fzero = SkewPoly.zero := by
  ext γ
  by_cases h : γ = monomZero n
  · subst h; simp [SkewPoly.const, SkewPoly.zero]
  · simp [SkewPoly.const, SkewPoly.zero]

private theorem fsub_add_fsub_eq_zero (a c : K) : fadd (fsub a c) (fsub c a) = fzero := by
  rw [fsub_def, fsub_def, fadd_assoc, ← fadd_assoc (fneg c) c, fadd_left_neg, fzero_add, fadd_right_neg]

private theorem fcancel_syz1 (b0 b1 b2 : K) :
    fadd (fmul b1 (fsub b2 b0))
         (fadd (fmul (fsub b0 b1) b2) (fmul b0 (fsub b1 b2))) = fzero := by
  rw [fsub_def, fsub_def, fsub_def, fleft_distrib, fleft_distrib, fright_distrib,
      fmul_neg, fmul_neg, fneg_mul]
  have hinner : fadd (fadd (fmul b0 b2) (fneg (fmul b1 b2))) (fadd (fmul b0 b1) (fneg (fmul b0 b2))) =
                fadd (fneg (fmul b1 b2)) (fmul b0 b1) := by
    rw [fadd_comm (fmul b0 b2), fadd_assoc, fadd_comm (fmul b0 b2),
        fadd_assoc (fmul b0 b1), fadd_left_neg, fadd_zero]
  rw [hinner, fmul_comm b0 b1, fadd_assoc, ← fadd_assoc (fneg (fmul b1 b0)),
      fadd_comm (fneg (fmul b1 b0)), fadd_assoc (fneg (fmul b1 b2)),
      fadd_left_neg, fadd_zero, fadd_right_neg]

private theorem fcancel_syz1_y (b0 b1 b2 : K) :
    fadd (fmul b1 (fsub b2 b0))
         (fadd (fmul (fsub b0 b1) b1) (fmul b1 (fsub b1 b2))) = fzero := by
  rw [fsub_def, fsub_def, fsub_def, fleft_distrib, fleft_distrib, fright_distrib,
      fmul_neg, fmul_neg, fneg_mul]
  have hinner : fadd (fadd (fmul b0 b1) (fneg (fmul b1 b1))) (fadd (fmul b1 b1) (fneg (fmul b1 b2))) =
                fadd (fmul b0 b1) (fneg (fmul b1 b2)) := by
    rw [fadd_assoc, ← fadd_assoc (fneg (fmul b1 b1)), fadd_left_neg, fzero_add]
  rw [hinner, fmul_comm b0 b1, fadd_assoc, ← fadd_assoc (fneg (fmul b1 b0)),
      fadd_left_neg, fzero_add, fadd_right_neg]

private theorem fcancel_syz2_x (b0 b1 b2 : K) :
    fadd (fadd (fmul b2 (fsub b0 b1)) (fmul b0 (fsub b1 b2))) (fmul (fsub b2 b0) b1) = fzero := by
  rw [fsub_def, fsub_def, fsub_def, fleft_distrib, fleft_distrib, fright_distrib,
      fmul_neg, fmul_neg, fneg_mul]
  have h1 : fadd (fadd (fmul b2 b0) (fneg (fmul b2 b1))) (fadd (fmul b0 b1) (fneg (fmul b0 b2))) =
            fadd (fneg (fmul b2 b1)) (fmul b0 b1) := by
    rw [fmul_comm b0 b2, fadd_comm (fmul b2 b0), fadd_assoc, fadd_comm (fmul b2 b0),
        fadd_assoc (fmul b0 b1), fadd_left_neg, fadd_zero]
  rw [h1, fadd_assoc, fadd_comm (fmul b0 b1), fadd_assoc, fadd_left_neg, fadd_zero,
      fadd_comm (fneg (fmul b2 b1)), fadd_right_neg]

private theorem fcancel_syz2_xy (b0 b1 b2 : K) :
    fadd (fadd (fsub b0 b1) (fsub b1 b2)) (fsub b2 b0) = fzero := by
  rw [fsub_def, fsub_def, fsub_def]
  rw [fadd_assoc b0 (fneg b1), ← fadd_assoc (fneg b1) b1, fadd_left_neg, fzero_add,
      fadd_assoc b0 (fneg b2), ← fadd_assoc (fneg b2) b2, fadd_left_neg, fzero_add, fadd_right_neg]

private theorem padd_pair2 {p1 p2 q1 q2 : A K σ n} :
    SkewPoly.add (SkewPoly.add p1 p2) (SkewPoly.add q1 q2) =
    SkewPoly.add (SkewPoly.add p1 q1) (SkewPoly.add p2 q2) := by
  rw [SkewPoly.add_assoc, ← SkewPoly.add_assoc p2 q1 q2, SkewPoly.add_comm p2 q1,
      SkewPoly.add_assoc q1 p2 q2, ← SkewPoly.add_assoc]

private theorem padd_pair6 {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : A K σ n} :
    SkewPoly.add (SkewPoly.add (SkewPoly.add (SkewPoly.add a1 a2) (SkewPoly.add a3 a4)) (SkewPoly.add a5 a6))
                 (SkewPoly.add (SkewPoly.add (SkewPoly.add b1 b2) (SkewPoly.add b3 b4)) (SkewPoly.add b5 b6)) =
    SkewPoly.add (SkewPoly.add (SkewPoly.add (SkewPoly.add a1 b1) (SkewPoly.add a2 b2))
                               (SkewPoly.add (SkewPoly.add a3 b3) (SkewPoly.add a4 b4)))
                 (SkewPoly.add (SkewPoly.add a5 b5) (SkewPoly.add a6 b6)) := by
  rw [padd_pair2]
  congr 1
  · rw [padd_pair2]
    congr 1
    · exact padd_pair2
    · exact padd_pair2
  · exact padd_pair2

/-- First universal degree-2 syzygy (syzP1, syzQ1) ∈ P. -/
theorem syz1_inP (hn : n ≥ 2) (b : K) :
    InP (σ := σ) hn b (syzP1 hn b) (syzQ1 hn b) := by
  unfold InP syzP1 syzQ1 polyF polyG
  let b0 := b
  let b1 := σ.fn b
  let b2 := σ.fn b1
  let x : A K σ n := polyX hn
  let y : A K σ n := polyY hn
  let xy : A K σ n := polyXY hn
  let y2 : A K σ n := polyY2 hn
  let xy2 : A K σ n := SkewPoly.mul xy y
  have hP1 : SkewPoly.mul
      (SkewPoly.add (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b1 b0)) y2)
                                  (SkewPoly.mul (SkewPoly.const (fmul b1 (fsub b2 b0))) y))
                    (SkewPoly.const (fmul (fmul b0 b1) (fsub b2 b1))))
      (SkewPoly.add x SkewPoly.one) =
    SkewPoly.add
      (SkewPoly.add
        (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b1 b0)) xy2)
                      (SkewPoly.mul (SkewPoly.const (fsub b1 b0)) y2))
        (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fmul b1 (fsub b2 b0))) xy)
                      (SkewPoly.mul (SkewPoly.const (fmul b1 (fsub b2 b0))) y)))
      (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fmul (fmul b0 b1) (fsub b2 b1))) x)
                    (SkewPoly.const (fmul (fmul b0 b1) (fsub b2 b1)))) := by
    rw [SkewPoly.right_distrib, SkewPoly.right_distrib,
        SkewPoly.left_distrib, SkewPoly.left_distrib, SkewPoly.left_distrib,
        SkewPoly.mul_one, SkewPoly.mul_one, SkewPoly.mul_one,
        SkewPoly.mul_assoc, SkewPoly.mul_assoc,
        polyY2_mul_x hn, polyY_mul_polyX hn]
  have hQ1 : SkewPoly.mul
      (SkewPoly.add (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b0 b1)) xy)
                                  (SkewPoly.mul (SkewPoly.const (fmul b0 (fsub b1 b2))) x))
                    (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b0 b1)) y)
                                  (SkewPoly.const (fmul b1 (fsub b1 b2)))))
      (SkewPoly.add y (SkewPoly.const b0)) =
    SkewPoly.add
      (SkewPoly.add
        (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b0 b1)) xy2)
                      (SkewPoly.mul (SkewPoly.const (fsub b0 b1)) y2))
        (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fadd (fmul (fsub b0 b1) b2) (fmul b0 (fsub b1 b2)))) xy)
                      (SkewPoly.mul (SkewPoly.const (fadd (fmul (fsub b0 b1) b1) (fmul b1 (fsub b1 b2)))) y)))
      (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fmul (fmul b0 b1) (fsub b1 b2))) x)
                    (SkewPoly.const (fmul (fmul b0 b1) (fsub b1 b2)))) := by
    rw [SkewPoly.right_distrib, SkewPoly.right_distrib, SkewPoly.right_distrib,
        SkewPoly.left_distrib, SkewPoly.left_distrib, SkewPoly.left_distrib, SkewPoly.left_distrib]
    rw [SkewPoly.mul_assoc (SkewPoly.const (fsub b0 b1)) xy y,
        SkewPoly.mul_assoc (SkewPoly.const (fsub b0 b1)) xy (SkewPoly.const b0),
        polyXY_mul_const hn b0,
        ← SkewPoly.mul_assoc (SkewPoly.const (fsub b0 b1)) (SkewPoly.const (σ.fn (σ.fn b0))) (polyXY hn),
        const_mul_const,
        SkewPoly.mul_assoc (SkewPoly.const (fmul b0 (fsub b1 b2))) x y,
        SkewPoly.mul_assoc (SkewPoly.const (fmul b0 (fsub b1 b2))) x (SkewPoly.const b0),
        polyX_mul_const hn b0,
        ← SkewPoly.mul_assoc (SkewPoly.const (fmul b0 (fsub b1 b2))) (SkewPoly.const (σ.fn b0)) (polyX hn),
        const_mul_const,
        SkewPoly.mul_assoc (SkewPoly.const (fsub b0 b1)) y y,
        SkewPoly.mul_assoc (SkewPoly.const (fsub b0 b1)) y (SkewPoly.const b0),
        polyY_mul_const hn b0,
        ← SkewPoly.mul_assoc (SkewPoly.const (fsub b0 b1)) (SkewPoly.const (σ.fn b0)) (polyY hn),
        const_mul_const,
        const_mul_const]
    have hcoeff_x : fmul (fmul b0 (fsub b1 b2)) b1 = fmul (fmul b0 b1) (fsub b1 b2) := by
      rw [fmul_assoc, fmul_comm (fsub b1 b2) b1, ← fmul_assoc]
    have hcoeff_1 : fmul (fmul b1 (fsub b1 b2)) b0 = fmul (fmul b0 b1) (fsub b1 b2) := by
      rw [fmul_comm _ b0, ← fmul_assoc]
    rw [hcoeff_x, hcoeff_1, ← const_mul_add_const_mul, ← const_mul_add_const_mul]
    have hrearr8 : ∀ u1 u2 u3 u4 u5 u6 u7 u8 : A K σ n,
        SkewPoly.add (SkewPoly.add (SkewPoly.add u1 u2) (SkewPoly.add u3 u4))
                     (SkewPoly.add (SkewPoly.add u5 u6) (SkewPoly.add u7 u8)) =
        SkewPoly.add (SkewPoly.add (SkewPoly.add u1 u5) (SkewPoly.add (SkewPoly.add u2 u3) (SkewPoly.add u6 u7)))
                     (SkewPoly.add u4 u8) := by
      intro u1 u2 u3 u4 u5 u6 u7 u8
      have hL : SkewPoly.add (SkewPoly.add u1 u2) (SkewPoly.add u3 u4) =
                SkewPoly.add u1 (SkewPoly.add (SkewPoly.add u2 u3) u4) := by
        rw [SkewPoly.add_assoc, ← SkewPoly.add_assoc u2 u3 u4]
      have hR : SkewPoly.add (SkewPoly.add u5 u6) (SkewPoly.add u7 u8) =
                SkewPoly.add u5 (SkewPoly.add (SkewPoly.add u6 u7) u8) := by
        rw [SkewPoly.add_assoc, ← SkewPoly.add_assoc u6 u7 u8]
      rw [hL, hR,
          padd_pair2 (p1 := u1) (p2 := SkewPoly.add (SkewPoly.add u2 u3) u4)
                     (q1 := u5) (q2 := SkewPoly.add (SkewPoly.add u6 u7) u8),
          padd_pair2 (p1 := SkewPoly.add u2 u3) (p2 := u4)
                     (q1 := SkewPoly.add u6 u7) (q2 := u8),
          ← SkewPoly.add_assoc]
    exact hrearr8 _ _ _ _ _ _ _ _
  rw [hP1, hQ1, padd_pair6]
  rw [const_mul_add_const_mul, const_mul_add_const_mul, const_mul_add_const_mul,
      const_mul_add_const_mul, const_mul_add_const_mul]
  have hconst_add : ∀ c1 c2 : K,
      SkewPoly.add (SkewPoly.const (σ := σ) (n := n) c1) (SkewPoly.const c2) = SkewPoly.const (fadd c1 c2) := by
    intro c1 c2; ext γ
    change fadd ((SkewPoly.const (σ := σ) (n := n) c1).coeff γ) ((SkewPoly.const c2).coeff γ) = _
    by_cases h : γ = monomZero n
    · subst h; simp [SkewPoly.const]
    · simp [SkewPoly.const, h, fadd_zero]
  rw [hconst_add]
  have hcx : fadd (fmul (fmul b0 b1) (fsub b2 b1)) (fmul (fmul b0 b1) (fsub b1 b2)) = fzero := by
    rw [← fleft_distrib, fsub_add_fsub_eq_zero, fmul_zero]
  rw [fsub_add_fsub_eq_zero b1 b0, fcancel_syz1 b0 b1 b2, fcancel_syz1_y b0 b1 b2, hcx,
      const_zero_eq_zero]
  simp only [SkewPoly.zero_mul, SkewPoly.add_zero]

/-- Second universal degree-2 syzygy (syzP2, syzQ2) ∈ P. -/
theorem syz2_inP (hn : n ≥ 2) (b : K) :
    InP (σ := σ) hn b (syzP2 hn b) (syzQ2 hn b) := by
  unfold InP syzP2 syzQ2 polyF polyG
  let b0 := b
  let b1 := σ.fn b
  let b2 := σ.fn b1
  let x : A K σ n := polyX hn
  let y : A K σ n := polyY hn
  let x2 : A K σ n := polyX2 hn
  let xy : A K σ n := polyXY hn
  let x2y : A K σ n := SkewPoly.mul xy x
  have hP2 : SkewPoly.mul
      (SkewPoly.add (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b0 b1)) xy)
                                  (SkewPoly.mul (SkewPoly.const (fmul b2 (fsub b0 b1))) x))
                    (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b1 b2)) y)
                                  (SkewPoly.const (fmul b0 (fsub b1 b2)))))
      (SkewPoly.add x SkewPoly.one) =
    SkewPoly.add
      (SkewPoly.add
        (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b0 b1)) x2y)
                      (SkewPoly.mul (SkewPoly.const (fmul b2 (fsub b0 b1))) x2))
        (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fadd (fsub b0 b1) (fsub b1 b2))) xy)
                      (SkewPoly.mul (SkewPoly.const (fadd (fmul b2 (fsub b0 b1)) (fmul b0 (fsub b1 b2)))) x)))
      (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b1 b2)) y)
                    (SkewPoly.const (fmul b0 (fsub b1 b2)))) := by
    rw [SkewPoly.right_distrib, SkewPoly.right_distrib, SkewPoly.right_distrib,
        SkewPoly.left_distrib, SkewPoly.left_distrib, SkewPoly.left_distrib, SkewPoly.left_distrib,
        SkewPoly.mul_one, SkewPoly.mul_one, SkewPoly.mul_one, SkewPoly.mul_one,
        SkewPoly.mul_assoc, SkewPoly.mul_assoc, SkewPoly.mul_assoc,
        polyY_mul_polyX hn]
    rw [← const_mul_add_const_mul (fsub b0 b1) (fsub b1 b2),
        ← const_mul_add_const_mul (fmul b2 (fsub b0 b1)) (fmul b0 (fsub b1 b2))]
    have hrearr8' : ∀ u1 u2 u3 u4 u5 u6 u7 u8 : A K σ n,
        SkewPoly.add (SkewPoly.add (SkewPoly.add u1 u2) (SkewPoly.add u3 u4))
                     (SkewPoly.add (SkewPoly.add u5 u6) (SkewPoly.add u7 u8)) =
        SkewPoly.add (SkewPoly.add (SkewPoly.add u1 u3) (SkewPoly.add (SkewPoly.add u2 u5) (SkewPoly.add u4 u7)))
                     (SkewPoly.add u6 u8) := by
      intro u1 u2 u3 u4 u5 u6 u7 u8
      rw [padd_pair2 (p1 := u1) (p2 := u2) (q1 := u3) (q2 := u4),
          padd_pair2 (p1 := u5) (p2 := u6) (q1 := u7) (q2 := u8),
          ← padd_pair2 (p1 := u2) (p2 := u4) (q1 := u5) (q2 := u7),
          ← SkewPoly.add_assoc (SkewPoly.add u1 u3) (SkewPoly.add u2 u4),
          ← SkewPoly.add_assoc (SkewPoly.add (SkewPoly.add u1 u3) (SkewPoly.add u2 u4)) (SkewPoly.add u5 u7) (SkewPoly.add u6 u8),
          SkewPoly.add_assoc (SkewPoly.add u1 u3) (SkewPoly.add u2 u4) (SkewPoly.add u5 u7)]
    exact hrearr8' _ _ _ _ _ _ _ _
  have hQ2 : SkewPoly.mul
      (SkewPoly.add (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b1 b0)) x2)
                                  (SkewPoly.mul (SkewPoly.const (fsub b2 b0)) x))
                    (SkewPoly.const (fsub b2 b1)))
      (SkewPoly.add y (SkewPoly.const b0)) =
    SkewPoly.add
      (SkewPoly.add
        (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b1 b0)) x2y)
                      (SkewPoly.mul (SkewPoly.const (fmul (fsub b1 b0) b2)) x2))
        (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b2 b0)) xy)
                      (SkewPoly.mul (SkewPoly.const (fmul (fsub b2 b0) b1)) x)))
      (SkewPoly.add (SkewPoly.mul (SkewPoly.const (fsub b2 b1)) y)
                    (SkewPoly.const (fmul (fsub b2 b1) b0))) := by
    rw [SkewPoly.right_distrib, SkewPoly.right_distrib,
        SkewPoly.left_distrib, SkewPoly.left_distrib, SkewPoly.left_distrib,
        SkewPoly.mul_assoc (SkewPoly.const (fsub b1 b0)) x2 y, polyX2_mul_y hn,
        SkewPoly.mul_assoc (SkewPoly.const (fsub b1 b0)) x2 (SkewPoly.const b0),
        polyX2_mul_const hn b0,
        ← SkewPoly.mul_assoc (SkewPoly.const (fsub b1 b0)) (SkewPoly.const (σ.fn (σ.fn b0))) (polyX2 hn),
        const_mul_const,
        SkewPoly.mul_assoc (SkewPoly.const (fsub b2 b0)) x y,
        SkewPoly.mul_assoc (SkewPoly.const (fsub b2 b0)) x (SkewPoly.const b0),
        polyX_mul_const hn b0,
        ← SkewPoly.mul_assoc (SkewPoly.const (fsub b2 b0)) (SkewPoly.const (σ.fn b0)) (polyX hn),
        const_mul_const,
        const_mul_const]
    rfl
  rw [hP2, hQ2, padd_pair6]
  rw [const_mul_add_const_mul, const_mul_add_const_mul, const_mul_add_const_mul,
      const_mul_add_const_mul, const_mul_add_const_mul]
  have hconst_add : ∀ c1 c2 : K,
      SkewPoly.add (SkewPoly.const (σ := σ) (n := n) c1) (SkewPoly.const c2) = SkewPoly.const (fadd c1 c2) := by
    intro c1 c2; ext γ
    change fadd ((SkewPoly.const (σ := σ) (n := n) c1).coeff γ) ((SkewPoly.const c2).coeff γ) = _
    by_cases h : γ = monomZero n
    · subst h; simp [SkewPoly.const]
    · simp [SkewPoly.const, h, fadd_zero]
  rw [hconst_add]
  have hcx2 : fadd (fmul b2 (fsub b0 b1)) (fmul (fsub b1 b0) b2) = fzero := by
    rw [fmul_comm (fsub b1 b0) b2, ← fleft_distrib, fsub_add_fsub_eq_zero, fmul_zero]
  have hc1 : fadd (fmul b0 (fsub b1 b2)) (fmul (fsub b2 b1) b0) = fzero := by
    rw [fmul_comm (fsub b2 b1) b0, ← fleft_distrib, fsub_add_fsub_eq_zero, fmul_zero]
  rw [fsub_add_fsub_eq_zero b0 b1, hcx2, fcancel_syz2_xy b0 b1 b2, fcancel_syz2_x b0 b1 b2,
      fsub_add_fsub_eq_zero b1 b2, hc1,
      const_zero_eq_zero]
  simp only [SkewPoly.zero_mul, SkewPoly.add_zero]

/-! ### Degree Bounds and Coefficient Values of the Two Degree-2 Syzygies -/

theorem syzP1_degLe2 (hn : n ≥ 2) (b : K) : SkewPoly.IsDegLe (syzP1 (σ := σ) hn b) 2 := by
  unfold syzP1 polyY2 polyY
  exact isDegLe_add (isDegLe_add (isDegLe_const_mul _ (isDegLe_mul (isDegLe_var _ (Nat.le_refl 1)) (isDegLe_var _ (Nat.le_refl 1))))
                                 (isDegLe_const_mul _ (isDegLe_var _ (by omega))))
                    (isDegLe_const _ 2)

theorem syzQ1_degLe2 (hn : n ≥ 2) (b : K) : SkewPoly.IsDegLe (syzQ1 (σ := σ) hn b) 2 := by
  unfold syzQ1 polyXY polyX polyY
  exact isDegLe_add (isDegLe_add (isDegLe_const_mul _ (isDegLe_mul (isDegLe_var _ (Nat.le_refl 1)) (isDegLe_var _ (Nat.le_refl 1))))
                                 (isDegLe_const_mul _ (isDegLe_var _ (by omega))))
                    (isDegLe_add (isDegLe_const_mul _ (isDegLe_var _ (by omega)))
                                 (isDegLe_const _ 2))

theorem syzP2_degLe2 (hn : n ≥ 2) (b : K) : SkewPoly.IsDegLe (syzP2 (σ := σ) hn b) 2 := by
  unfold syzP2 polyXY polyX polyY
  exact isDegLe_add (isDegLe_add (isDegLe_const_mul _ (isDegLe_mul (isDegLe_var _ (Nat.le_refl 1)) (isDegLe_var _ (Nat.le_refl 1))))
                                 (isDegLe_const_mul _ (isDegLe_var _ (by omega))))
                    (isDegLe_add (isDegLe_const_mul _ (isDegLe_var _ (by omega)))
                                 (isDegLe_const _ 2))

theorem syzQ2_degLe2 (hn : n ≥ 2) (b : K) : SkewPoly.IsDegLe (syzQ2 (σ := σ) hn b) 2 := by
  unfold syzQ2 polyX2 polyX
  exact isDegLe_add (isDegLe_add (isDegLe_const_mul _ (isDegLe_mul (isDegLe_var _ (Nat.le_refl 1)) (isDegLe_var _ (Nat.le_refl 1))))
                                 (isDegLe_const_mul _ (isDegLe_var _ (by omega))))
                    (isDegLe_const _ 2)

def monom20 (hn : n ≥ 2) : Monom n := monomAdd (monomUnit (idx0 hn)) (monomUnit (idx0 hn))
def monom02 (hn : n ≥ 2) : Monom n := monomAdd (monomUnit (idx1 hn)) (monomUnit (idx1 hn))

theorem syzP1_coeff_02 (hn : n ≥ 2) (b : K) :
    (syzP1 (σ := σ) hn b).coeff (monom02 hn) = lam σ b := by
  unfold syzP1 polyY2 polyY
  have hdeg2 : monomDeg (monom02 hn) = 2 := by unfold monom02; rw [monomDeg_add, monomDeg_unit]
  have hy_zero : (SkewPoly.var (K := K) (σ := σ) (idx1 hn)).coeff (monom02 hn) = fzero :=
    isDegLe_var (idx1 hn) (Nat.le_refl 1) (monom02 hn) (by omega)
  have hc_zero : (SkewPoly.const (K := K) (σ := σ) (n := n) (fmul (fmul b (σ.fn b)) (fsub (σ.fn (σ.fn b)) (σ.fn b)))).coeff (monom02 hn) = fzero :=
    isDegLe_const _ 0 (monom02 hn) (by omega)
  have hy2 : (SkewPoly.mul (SkewPoly.var (K := K) (σ := σ) (idx1 hn)) (SkewPoly.var (idx1 hn))).coeff (monom02 hn) = fone := by
    rw [SkewPoly.mul_var_coeff]
    have hle : monomLe (monomUnit (idx1 hn)) (monom02 hn) := fun i => Nat.le_add_left _ _
    have hsub : monomSub (monom02 hn) (monomUnit (idx1 hn)) = monomUnit (idx1 hn) := by
      funext i; exact Nat.add_sub_cancel _ _
    simp [hle, hsub, SkewPoly.var]
  change fadd (fadd ((SkewPoly.mul (SkewPoly.const (fsub (σ.fn b) b)) _).coeff (monom02 hn))
                    ((SkewPoly.mul (SkewPoly.const _) _).coeff (monom02 hn))) _ = _
  rw [SkewPoly.const_mul_coeff, SkewPoly.const_mul_coeff, hy2, hy_zero, hc_zero,
      fmul_one, fmul_zero, fadd_zero, fadd_zero]
  rfl

theorem syzQ1_coeff_20 (hn : n ≥ 2) (b : K) :
    (syzQ1 (σ := σ) hn b).coeff (monom20 hn) = fzero := by
  unfold syzQ1 polyXY polyX polyY
  have hdeg2 : monomDeg (monom20 hn) = 2 := by unfold monom20; rw [monomDeg_add, monomDeg_unit]
  have hx_zero : (SkewPoly.var (K := K) (σ := σ) (idx0 hn)).coeff (monom20 hn) = fzero :=
    isDegLe_var (idx0 hn) (Nat.le_refl 1) (monom20 hn) (by omega)
  have hy_zero : (SkewPoly.var (K := K) (σ := σ) (idx1 hn)).coeff (monom20 hn) = fzero :=
    isDegLe_var (idx1 hn) (Nat.le_refl 1) (monom20 hn) (by omega)
  have hc_zero : (SkewPoly.const (K := K) (σ := σ) (n := n) (fmul (σ.fn b) (fsub (σ.fn b) (σ.fn (σ.fn b))))).coeff (monom20 hn) = fzero :=
    isDegLe_const _ 0 (monom20 hn) (by omega)
  have hxy_zero : (SkewPoly.mul (SkewPoly.var (K := K) (σ := σ) (idx0 hn)) (SkewPoly.var (idx1 hn))).coeff (monom20 hn) = fzero := by
    rw [SkewPoly.mul_var_coeff]
    have hnle : ¬ monomLe (monomUnit (idx1 hn)) (monom20 hn) := by
      intro hle; have := hle (idx1 hn)
      have h10 : idx1 hn ≠ idx0 hn := (idx0_ne_idx1 hn).symm
      simp [monom20, monomAdd, monomUnit, h10] at this
    simp [hnle]
  change fadd (fadd ((SkewPoly.mul (SkewPoly.const _) _).coeff (monom20 hn))
                    ((SkewPoly.mul (SkewPoly.const _) _).coeff (monom20 hn)))
              (fadd ((SkewPoly.mul (SkewPoly.const _) _).coeff (monom20 hn)) _) = fzero
  rw [SkewPoly.const_mul_coeff, SkewPoly.const_mul_coeff, SkewPoly.const_mul_coeff,
      hxy_zero, hx_zero, hy_zero, hc_zero]
  simp only [fmul_zero, fadd_zero]

theorem syzQ2_coeff_20 (hn : n ≥ 2) (b : K) :
    (syzQ2 (σ := σ) hn b).coeff (monom20 hn) = lam σ b := by
  unfold syzQ2 polyX2 polyX
  have hdeg2 : monomDeg (monom20 hn) = 2 := by unfold monom20; rw [monomDeg_add, monomDeg_unit]
  have hx_zero : (SkewPoly.var (K := K) (σ := σ) (idx0 hn)).coeff (monom20 hn) = fzero :=
    isDegLe_var (idx0 hn) (Nat.le_refl 1) (monom20 hn) (by omega)
  have hc_zero : (SkewPoly.const (K := K) (σ := σ) (n := n) (fsub (σ.fn (σ.fn b)) (σ.fn b))).coeff (monom20 hn) = fzero :=
    isDegLe_const _ 0 (monom20 hn) (by omega)
  have hx2 : (SkewPoly.mul (SkewPoly.var (K := K) (σ := σ) (idx0 hn)) (SkewPoly.var (idx0 hn))).coeff (monom20 hn) = fone := by
    rw [SkewPoly.mul_var_coeff]
    have hle : monomLe (monomUnit (idx0 hn)) (monom20 hn) := fun i => Nat.le_add_left _ _
    have hsub : monomSub (monom20 hn) (monomUnit (idx0 hn)) = monomUnit (idx0 hn) := by
      funext i; exact Nat.add_sub_cancel _ _
    simp [hle, hsub, SkewPoly.var]
  change fadd (fadd ((SkewPoly.mul (SkewPoly.const (fsub (σ.fn b) b)) _).coeff (monom20 hn))
                    ((SkewPoly.mul (SkewPoly.const _) _).coeff (monom20 hn))) _ = _
  rw [SkewPoly.const_mul_coeff, SkewPoly.const_mul_coeff, hx2, hx_zero, hc_zero,
      fmul_one, fmul_zero, fadd_zero, fadd_zero]
  rfl

/-! ### Core Non-Freeness Theorem: P is NOT Cyclic (hence not Free of Rank 1) -/

theorem P_not_cyclic (hn : n ≥ 2) {b : K} (hb : σ.fn b ≠ b) :
    ¬ ∃ p0 q0 : A K σ n, InP hn b p0 q0 ∧
        ∀ p q : A K σ n, InP hn b p q →
          ∃ h : A K σ n, p = SkewPoly.mul h p0 ∧ q = SkewPoly.mul h q0 := by
  rintro ⟨p0, q0, hP0, hgen⟩
  -- Both syz1 and syz2 are left multiples of (p0, q0)
  rcases hgen (syzP1 hn b) (syzQ1 hn b) (syz1_inP hn b) with ⟨h1, hp1, hq1⟩
  rcases hgen (syzP2 hn b) (syzQ2 hn b) (syz2_inP hn b) with ⟨h2, hp2, hq2⟩
  -- Neither (syzP1, syzQ1) nor (syzP2, syzQ2) is (0, 0)
  have hP1_ne : syzP1 (σ := σ) hn b ≠ SkewPoly.zero := by
    intro h0
    have := congrArg (fun r => r.coeff (monom02 hn)) h0
    rw [syzP1_coeff_02] at this
    exact lam_ne_zero hb this
  have hQ2_ne : syzQ2 (σ := σ) hn b ≠ SkewPoly.zero := by
    intro h0
    have := congrArg (fun r => r.coeff (monom20 hn)) h0
    rw [syzQ2_coeff_20] at this
    exact lam_ne_zero hb this
  -- Hence h1 ≠ 0, p0 ≠ 0, h2 ≠ 0, q0 ≠ 0
  have hh1_ne : h1 ≠ SkewPoly.zero := by
    intro h0; rw [h0, SkewPoly.zero_mul] at hp1; exact hP1_ne hp1
  have hp0_ne : p0 ≠ SkewPoly.zero := by
    intro h0; rw [h0, SkewPoly.mul_zero] at hp1; exact hP1_ne hp1
  have hh2_ne : h2 ≠ SkewPoly.zero := by
    intro h0; rw [h0, SkewPoly.zero_mul] at hq2; exact hQ2_ne hq2
  have hq0_ne : q0 ≠ SkewPoly.zero := by
    intro h0; rw [h0, SkewPoly.mul_zero] at hq2; exact hQ2_ne hq2
  -- Get exact degrees of h1, h2, p0, q0
  rcases SkewPoly.exists_hasDeg hh1_ne with ⟨dh1, hdh1⟩
  rcases SkewPoly.exists_hasDeg hh2_ne with ⟨dh2, hdh2⟩
  rcases SkewPoly.exists_hasDeg hp0_ne with ⟨dp0, hdp0⟩
  rcases SkewPoly.exists_hasDeg hq0_ne with ⟨dq0, hdq0⟩
  -- By no_deg_le_1_syzygy, max(dp0, dq0) ≥ 2
  have hmax_ge2 : dp0 ≥ 2 ∨ dq0 ≥ 2 := by
    apply Classical.byContradiction
    intro hno
    have hdp0_le1 : SkewPoly.IsDegLe p0 1 := fun α hdeg => hdp0.1 α (by omega)
    have hdq0_le1 : SkewPoly.IsDegLe q0 1 := fun α hdeg => hdq0.1 α (by omega)
    have hz := no_deg_le_1_syzygy hn hb hP0 hdp0_le1 hdq0_le1
    exact hp0_ne hz.1
  -- Show dh1 = 0 and dh2 = 0
  have hmul1p := SkewPoly.hasDeg_mul hdh1 hdp0
  have hmul1q := SkewPoly.hasDeg_mul hdh1 hdq0
  have hmul2p := SkewPoly.hasDeg_mul hdh2 hdp0
  have hmul2q := SkewPoly.hasDeg_mul hdh2 hdq0
  rw [← hp1] at hmul1p
  rw [← hq1] at hmul1q
  rw [← hp2] at hmul2p
  rw [← hq2] at hmul2q
  have hle1p : dh1 + dp0 ≤ 2 := by
    rcases hmul1p.2 with ⟨α, hα, hne⟩
    apply Classical.byContradiction
    intro hgt
    exact hne (syzP1_degLe2 hn b α (by omega))
  have hle1q : dh1 + dq0 ≤ 2 := by
    rcases hmul1q.2 with ⟨α, hα, hne⟩
    apply Classical.byContradiction
    intro hgt
    exact hne (syzQ1_degLe2 hn b α (by omega))
  have hle2p : dh2 + dp0 ≤ 2 := by
    rcases hmul2p.2 with ⟨α, hα, hne⟩
    apply Classical.byContradiction
    intro hgt
    exact hne (syzP2_degLe2 hn b α (by omega))
  have hle2q : dh2 + dq0 ≤ 2 := by
    rcases hmul2q.2 with ⟨α, hα, hne⟩
    apply Classical.byContradiction
    intro hgt
    exact hne (syzQ2_degLe2 hn b α (by omega))
  have hdh1_zero : dh1 = 0 := by omega
  have hdh2_zero : dh2 = 0 := by omega
  -- So h1 = const c1, h2 = const c2 with c1 ≠ 0
  have hh1_const : h1 = SkewPoly.const (h1.coeff (monomZero n)) :=
    SkewPoly.isDegLe_zero_eq_const (hdh1_zero ▸ hdh1.1)
  have hh2_const : h2 = SkewPoly.const (h2.coeff (monomZero n)) :=
    SkewPoly.isDegLe_zero_eq_const (hdh2_zero ▸ hdh2.1)
  let c1 := h1.coeff (monomZero n)
  let c2 := h2.coeff (monomZero n)
  have hc1_ne : c1 ≠ fzero := by
    intro h0
    apply hh1_ne
    rw [hh1_const]
    change SkewPoly.const c1 = SkewPoly.zero
    rw [h0, const_zero_eq_zero]
  -- Compare coeff (monom20 hn) of syzQ1 = const c1 * q0 and syzQ2 = const c2 * q0!
  have hq1_20 : (syzQ1 (σ := σ) hn b).coeff (monom20 hn) = fmul c1 (q0.coeff (monom20 hn)) := by
    rw [hq1, hh1_const, SkewPoly.const_mul_coeff]
  have hq2_20 : (syzQ2 (σ := σ) hn b).coeff (monom20 hn) = fmul c2 (q0.coeff (monom20 hn)) := by
    rw [hq2, hh2_const, SkewPoly.const_mul_coeff]
  rw [syzQ1_coeff_20] at hq1_20
  rw [syzQ2_coeff_20] at hq2_20
  have hq0_20 : q0.coeff (monom20 hn) = fzero := by
    cases fmul_eq_zero hq1_20.symm with
    | inl h0 => exact absurd h0 hc1_ne
    | inr h0 => exact h0
  rw [hq0_20, fmul_zero] at hq2_20
  exact lam_ne_zero hb hq2_20

/-! ### Direct Refutation of Proposition 3.2 / eq. (3.1) of Lezama (2021) -/

/-- No invertible matrix U ∈ GL_2(A) conjugates the idempotent matrix E to diag(0,...,0,1,...,1). -/
theorem Emat_not_conjugate_to_diag (hn : n ≥ 2) {b : K} (hb : σ.fn b ≠ b) :
    ¬ ∃ (U V : Mat2 (A K σ n)) (r : Nat),
        mat2Mul U V = mat2Id ∧
        mat2Mul V U = mat2Id ∧
        mat2Mul (mat2Mul U (Emat hn b)) V = mat2DiagBlock r := by
  rintro ⟨U, V, r, hUV, hVU, hconj⟩
  match r with
  | 0 =>
    -- U E V = 0 → E = V (U E V) U = 0, contradicting (syzP1, syzQ1) ∈ rowspace(E)
    have hE0 : Emat (σ := σ) hn b = mat2Zero := by
      have h1 := congrArg (fun M => mat2Mul V (mat2Mul M U)) hconj
      rw [mat2Mul_assoc (mat2Mul U (Emat hn b)) V U, hVU, mat2Mul_id_right,
          ← mat2Mul_assoc V U (Emat hn b), hVU, mat2Mul_id_left] at h1
      rw [h1]
      unfold mat2DiagBlock mat2Zero mat2Mul
      simp only [SkewPoly.zero_mul, SkewPoly.mul_zero, SkewPoly.add_zero]
    have hrow := rowMul_Emat_of_inP (σ := σ) (syz1_inP hn b)
    rw [hE0] at hrow
    unfold rowMulMat2 mat2Zero at hrow
    simp only [SkewPoly.mul_zero, SkewPoly.add_zero] at hrow
    have hP1_0 := (Prod.mk.inj hrow).1.symm
    have h02 := congrArg (fun p => p.coeff (monom02 hn)) hP1_0
    rw [syzP1_coeff_02] at h02
    exact lam_ne_zero hb h02
  | 1 =>
    -- U E V = diag(0, 1) → U E = diag(0, 1) U → row 2 of U generates P!
    have hUE : mat2Mul U (Emat hn b) = mat2Mul mat2Diag01 U := by
      have h1 := congrArg (fun M => mat2Mul M U) hconj
      rw [mat2Mul_assoc (mat2Mul U (Emat hn b)) V U, hVU, mat2Mul_id_right] at h1
      exact h1
    apply P_not_cyclic hn hb
    refine ⟨U.a21, U.a22, ?_, ?_⟩
    · -- (U.a21, U.a22) = (0, 1) * diag(0, 1) * U = (0, 1) * U * E ∈ P
      have hrow : rowMulMat2 (U.a21, U.a22) (Emat hn b) = (U.a21, U.a22) := by
        have h2 := congrArg (fun M => rowMulMat2 (SkewPoly.zero, SkewPoly.one) M) hUE
        rw [← rowMulMat2_assoc, ← rowMulMat2_assoc] at h2
        have hl : rowMulMat2 (SkewPoly.zero, SkewPoly.one) U = (U.a21, U.a22) := by
          unfold rowMulMat2; simp only [SkewPoly.zero_mul, SkewPoly.one_mul, SkewPoly.zero_add]
        have hr : rowMulMat2 (SkewPoly.zero, SkewPoly.one) (mat2Diag01 (K := K) (σ := σ) (n := n)) =
                  (SkewPoly.zero, SkewPoly.one) := by
          unfold rowMulMat2 mat2Diag01
          simp only [SkewPoly.zero_mul, SkewPoly.one_mul, SkewPoly.add_zero, SkewPoly.zero_add]
        rw [hl, hr, hl] at h2
        exact h2
      exact (rowspace_Emat_iff hn hb U.a21 U.a22).mp ⟨U.a21, U.a22, hrow⟩
    · -- Any (p, q) ∈ P satisfies (p, q) = (p, q) E = ((p, q) V) diag(0, 1) U = h * (U.a21, U.a22)
      intro p q hP
      have h1 : (p, q) = rowMulMat2 (rowMulMat2 (rowMulMat2 (p, q) V) mat2Diag01) U := by
        rw [rowMulMat2_assoc, rowMulMat2_assoc, ← hUE, ← mat2Mul_assoc V U (Emat hn b),
            hVU, mat2Mul_id_left]
        exact (rowMul_Emat_of_inP hP).symm
      let w := rowMulMat2 (p, q) V
      have hdiag : rowMulMat2 w mat2Diag01 = (SkewPoly.zero, w.2) := by
        unfold rowMulMat2 mat2Diag01
        simp only [SkewPoly.mul_zero, SkewPoly.mul_one, SkewPoly.add_zero, SkewPoly.zero_add]
      change (p, q) = rowMulMat2 (rowMulMat2 w mat2Diag01) U at h1
      rw [hdiag] at h1
      unfold rowMulMat2 at h1
      simp only [SkewPoly.zero_mul, SkewPoly.zero_add] at h1
      exact ⟨w.2, (Prod.mk.inj h1).1, (Prod.mk.inj h1).2⟩
  | k + 2 =>
    -- U E V = I_2 → E = I_2 → (1, 0) = (1, 0) E ∈ P → 1 * f + 0 * g = 0 → f = 0, contradiction!
    have hEI : Emat (σ := σ) hn b = mat2Id := by
      have h1 := congrArg (fun M => mat2Mul V (mat2Mul M U)) hconj
      rw [mat2Mul_assoc (mat2Mul U (Emat hn b)) V U, hVU, mat2Mul_id_right,
          ← mat2Mul_assoc V U (Emat hn b), hVU, mat2Mul_id_left] at h1
      have hblk : mat2DiagBlock (K := K) (σ := σ) (n := n) (k + 2) = mat2Id := rfl
      rw [hblk, mat2Mul_id_left, hVU] at h1
      exact h1
    have h10_inP : InP (σ := σ) hn b SkewPoly.one SkewPoly.zero := by
      have h := rowMul_Emat_inP hn hb SkewPoly.one SkewPoly.zero
      rw [hEI] at h
      unfold rowMulMat2 mat2Id at h
      simp only [SkewPoly.one_mul, SkewPoly.zero_mul, SkewPoly.add_zero] at h
      exact h
    unfold InP at h10_inP
    rw [SkewPoly.one_mul, SkewPoly.zero_mul, SkewPoly.add_zero] at h10_inP
    have h0 := congrArg (fun p => p.coeff (monomZero n)) h10_inP
    unfold polyF polyX at h0
    change fadd ((SkewPoly.var (K := K) (σ := σ) (idx0 hn)).coeff (monomZero n))
                ((SkewPoly.one (K := K) (σ := σ) (n := n)).coeff (monomZero n)) = fzero at h0
    have hv0 : (SkewPoly.var (K := K) (σ := σ) (idx0 hn)).coeff (monomZero n) = fzero := by
      have hne : monomZero n ≠ monomUnit (idx0 hn) := by
        intro h
        have := congrArg monomDeg h
        rw [monomDeg_zero, monomDeg_unit] at this
        omega
      simp [SkewPoly.var, hne]
    rw [hv0, fzero_add] at h0
    simp only [SkewPoly.one, SkewPoly.const, ite_true] at h0
    exact fone_ne_zero h0

/-! ### Full Module-Theoretic Non-Freeness: P is NOT Free of ANY Rank r ∈ ℕ -/

/-- Helper over any field K: if M ∈ M_{m×2}(K) and N ∈ M_{2×m}(K) satisfy M*N = I_m and N*M = I_2,
    then m = 2. (5-line proof via 2×2 adjugate matrices.) -/
theorem field_mat_rank_eq_two {m : Nat}
    (M : Fin m → Fin 2 → K) (N : Fin 2 → Fin m → K)
    (hMN : ∀ i j : Fin m, fadd (fmul (M i ⟨0, by omega⟩) (N ⟨0, by omega⟩ j))
                               (fmul (M i ⟨1, by omega⟩) (N ⟨1, by omega⟩ j)) =
           if i = j then fone else fzero)
    (hNM : ∀ a b : Fin 2,
           listSum ((List.finRange m).map fun i => fmul (N a i) (M i b)) =
           if a = b then fone else fzero) :
    m = 2 := by
  match m with
  | 0 =>
    have h00 := hNM ⟨0, by omega⟩ ⟨0, by omega⟩
    simp [listSum] at h00
    exact absurd h00 fzero_ne_one
  | 1 =>
    have hfr1 : List.finRange 1 = [⟨0, by omega⟩] := rfl
    have h00 := hNM ⟨0, by omega⟩ ⟨0, by omega⟩
    have h01 := hNM ⟨0, by omega⟩ ⟨1, by omega⟩
    have h11 := hNM ⟨1, by omega⟩ ⟨1, by omega⟩
    rw [hfr1] at h00 h01 h11
    have h01ne : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
    simp only [List.map_cons, List.map_nil, listSum, fadd_zero, ite_true, h01ne, ite_false] at h00 h01 h11
    have ha_ne : N ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ fzero := by
      intro h0; rw [h0, fzero_mul] at h00; exact fzero_ne_one h00
    have hb_zero : M ⟨0, by omega⟩ ⟨1, by omega⟩ = fzero := by
      cases fmul_eq_zero h01 with
      | inl h0 => exact absurd h0 ha_ne
      | inr h0 => exact h0
    rw [hb_zero, fmul_zero] at h11
    exact absurd h11 fzero_ne_one
  | 2 => rfl
  | k + 3 =>
    exfalso
    let i0 : Fin (k + 3) := ⟨0, by omega⟩
    let i1 : Fin (k + 3) := ⟨1, by omega⟩
    let i2 : Fin (k + 3) := ⟨2, by omega⟩
    let a0 := M i0 ⟨0, by omega⟩; let b0 := M i0 ⟨1, by omega⟩
    let a1 := M i1 ⟨0, by omega⟩; let b1 := M i1 ⟨1, by omega⟩
    let a2 := M i2 ⟨0, by omega⟩; let b2 := M i2 ⟨1, by omega⟩
    let c0 := N ⟨0, by omega⟩ i0; let d0 := N ⟨1, by omega⟩ i0
    let c1 := N ⟨0, by omega⟩ i1; let d1 := N ⟨1, by omega⟩ i1
    have h00 : fadd (fmul a0 c0) (fmul b0 d0) = fone := by
      have h := hMN i0 i0; simp only [ite_true] at h; exact h
    have h01 : fadd (fmul a0 c1) (fmul b0 d1) = fzero := by
      have hne : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have h := hMN i0 i1; simp only [hne, ite_false] at h; exact h
    have h10 : fadd (fmul a1 c0) (fmul b1 d0) = fzero := by
      have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
      have h := hMN i1 i0; simp only [hne, ite_false] at h; exact h
    have h11 : fadd (fmul a1 c1) (fmul b1 d1) = fone := by
      have h := hMN i1 i1; simp only [ite_true] at h; exact h
    have h20 : fadd (fmul a2 c0) (fmul b2 d0) = fzero := by
      have hne : i2 ≠ i0 := by intro h; have := congrArg Fin.val h; simp [i0, i2] at this
      have h := hMN i2 i0; simp only [hne, ite_false] at h; exact h
    have h21 : fadd (fmul a2 c1) (fmul b2 d1) = fzero := by
      have hne : i2 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i1, i2] at this
      have h := hMN i2 i1; simp only [hne, ite_false] at h; exact h
    have h22 : fadd (fmul a2 (N ⟨0, by omega⟩ i2)) (fmul b2 (N ⟨1, by omega⟩ i2)) = fone := by
      have h := hMN i2 i2; simp only [ite_true] at h; exact h
    -- 2×2 determinant identity: det(S) * det(T) = 1 where S = [a0 b0; a1 b1], T = [c0 c1; d0 d1]
    let detT := fsub (fmul c0 d1) (fmul c1 d0)
    -- Compute a2 * detT = (a2*c0 + b2*d0)*d1 - (a2*c1 + b2*d1)*d0 = 0
    have ha2_det : fmul a2 detT = fzero := by
      have hcalc : fsub (fmul (fadd (fmul a2 c0) (fmul b2 d0)) d1)
                        (fmul (fadd (fmul a2 c1) (fmul b2 d1)) d0) = fmul a2 detT := by
        rw [fright_distrib, fright_distrib, fsub_def, fneg_add,
            fmul_assoc a2 c0 d1, fmul_assoc b2 d0 d1, fmul_assoc a2 c1 d0, fmul_assoc b2 d1 d0,
            fmul_comm d1 d0, fadd_assoc, ← fadd_assoc (fmul b2 (fmul d0 d1)),
            fadd_comm (fmul b2 (fmul d0 d1)), fadd_assoc (fneg (fmul a2 (fmul c1 d0))),
            fadd_right_neg, fadd_zero, ← fmul_neg, ← fleft_distrib]
        rfl
      rw [← hcalc, h20, h21, fzero_mul, fzero_mul, fsub_self]
    -- Compute b2 * detT = (a2*c1 + b2*d1)*c0 - (a2*c0 + b2*d0)*c1 = 0
    have hb2_det : fmul b2 detT = fzero := by
      have hcalc : fsub (fmul (fadd (fmul a2 c1) (fmul b2 d1)) c0)
                        (fmul (fadd (fmul a2 c0) (fmul b2 d0)) c1) = fmul b2 detT := by
        rw [fright_distrib, fright_distrib, fsub_def, fneg_add,
            fmul_assoc a2 c1 c0, fmul_assoc b2 d1 c0, fmul_assoc a2 c0 c1, fmul_assoc b2 d0 c1,
            fmul_comm c1 c0, fadd_comm (fmul a2 (fmul c0 c1)), fadd_assoc,
            ← fadd_assoc (fmul a2 (fmul c0 c1)), fadd_right_neg, fzero_add,
            fmul_comm d1 c0, fmul_comm d0 c1, ← fmul_neg, ← fleft_distrib]
        rfl
      rw [← hcalc, h20, h21, fzero_mul, fzero_mul, fsub_self]
    -- Show detT ≠ 0 using S * T = I_2: a0*detT = d1, a1*detT = -d0, b0*detT = -c1, b1*detT = c0
    have hdetT_ne : detT ≠ fzero := by
      intro h0
      have hd1 : d1 = fzero := by
        have hcalc : fsub (fmul (fadd (fmul a0 c0) (fmul b0 d0)) d1)
                          (fmul (fadd (fmul a0 c1) (fmul b0 d1)) d0) = fmul a0 detT := by
          rw [fright_distrib, fright_distrib, fsub_def, fneg_add,
              fmul_assoc a0 c0 d1, fmul_assoc b0 d0 d1, fmul_assoc a0 c1 d0, fmul_assoc b0 d1 d0,
              fmul_comm d1 d0, fadd_assoc, ← fadd_assoc (fmul b0 (fmul d0 d1)),
              fadd_comm (fmul b0 (fmul d0 d1)), fadd_assoc (fneg (fmul a0 (fmul c1 d0))),
              fadd_right_neg, fadd_zero, ← fmul_neg, ← fleft_distrib]
          rfl
        rw [h00, h01, fone_mul, fzero_mul, fsub_def, fneg_zero, fadd_zero, h0, fmul_zero] at hcalc
        exact hcalc
      have hc1 : c1 = fzero := by
        have hcalc : fsub (fmul (fadd (fmul a0 c1) (fmul b0 d1)) c0)
                          (fmul (fadd (fmul a0 c0) (fmul b0 d0)) c1) = fmul b0 detT := by
          rw [fright_distrib, fright_distrib, fsub_def, fneg_add,
              fmul_assoc a0 c1 c0, fmul_assoc b0 d1 c0, fmul_assoc a0 c0 c1, fmul_assoc b0 d0 c1,
              fmul_comm c1 c0, fadd_comm (fmul a0 (fmul c0 c1)), fadd_assoc,
              ← fadd_assoc (fmul a0 (fmul c0 c1)), fadd_right_neg, fzero_add,
              fmul_comm d1 c0, fmul_comm d0 c1, ← fmul_neg, ← fleft_distrib]
          rfl
        rw [h00, h01, fone_mul, fzero_mul, fsub_def, fzero_add, h0, fmul_zero] at hcalc
        have := congrArg fneg hcalc
        rw [fneg_neg, fneg_zero] at this
        exact this
      rw [hc1, hd1, fmul_zero, fmul_zero, fadd_zero] at h11
      exact fzero_ne_one h11
    have ha2 : a2 = fzero := (fmul_eq_zero ha2_det).resolve_right hdetT_ne
    have hb2 : b2 = fzero := (fmul_eq_zero hb2_det).resolve_right hdetT_ne
    rw [ha2, hb2, fzero_mul, fzero_mul, fadd_zero] at h22
    exact fzero_ne_one h22

/-- Main Disproof Theorem (Module-Theoretic):
    For EVERY field K, EVERY nontrivial automorphism σ ≠ id_K, and EVERY n ≥ 2,
    the finitely generated projective (stably free rank-1) left module P over
    A = K[x_1, ..., x_n; σ] is NOT free of ANY rank r ∈ ℕ. -/
theorem P_not_free (hn : n ≥ 2) {b : K} (hb : σ.fn b ≠ b) (r : Nat) :
    ¬ ∃ (φ : { v : A K σ n × A K σ n // InP hn b v.1 v.2 } → (Fin r → A K σ n))
        (ψ : (Fin r → A K σ n) → { v : A K σ n × A K σ n // InP hn b v.1 v.2 }),
        (∀ x, ψ (φ x) = x) ∧
        (∀ y, φ (ψ y) = y) ∧
        (∀ (a : A K σ n) (x : { v : A K σ n × A K σ n // InP hn b v.1 v.2 }),
          φ ⟨(SkewPoly.mul a x.1.1, SkewPoly.mul a x.1.2), by
            unfold InP; rw [SkewPoly.mul_assoc, SkewPoly.mul_assoc, ← SkewPoly.left_distrib, x.2, SkewPoly.mul_zero]⟩ =
          fun i => SkewPoly.mul a (φ x i)) ∧
        (∀ (x y : { v : A K σ n × A K σ n // InP hn b v.1 v.2 }),
          φ ⟨(SkewPoly.add x.1.1 y.1.1, SkewPoly.add x.1.2 y.1.2), by
            unfold InP; rw [SkewPoly.right_distrib, SkewPoly.right_distrib, padd_pair2, x.2, y.2, SkewPoly.add_zero]⟩ =
          fun i => SkewPoly.add (φ x i) (φ y i)) ∧
        (∀ (a : A K σ n) (y : Fin r → A K σ n),
          (ψ (fun i => SkewPoly.mul a (y i))).1 =
          (SkewPoly.mul a (ψ y).1.1, SkewPoly.mul a (ψ y).1.2)) ∧
        (∀ (y z : Fin r → A K σ n),
          (ψ (fun i => SkewPoly.add (y i) (z i))).1 =
          (SkewPoly.add (ψ y).1.1 (ψ z).1.1, SkewPoly.add (ψ y).1.2 (ψ z).1.2)) := by
  rintro ⟨φ, ψ, hψφ, hφψ, hφ_smul, hφ_add, hψ_smul, hψ_add⟩
  -- Helper: standard basis vector e_i in Fin m → A
  let stdBasis : {m : Nat} → Fin m → (Fin m → A K σ n) :=
    fun i j => if j = i then SkewPoly.one else SkewPoly.zero
  -- Combine P ≅ A^r with P ⊕ A ≅ A² to get an isomorphism A^{r+1} ≅ A²
  -- Define F : (Fin (r + 1) → A) → (Fin 2 → A) and G : (Fin 2 → A) → (Fin (r + 1) → A)
  let e_P : Fin r → { v : A K σ n × A K σ n // InP hn b v.1 v.2 } :=
    fun i => ψ (stdBasis i)
  let toA2 : (Fin (r + 1) → A K σ n) → (Fin 2 → A K σ n) := fun w =>
    let p_part := ψ (fun i : Fin r => w i.castSucc)
    let a_part := w (Fin.last r)
    fun j =>
      if j = ⟨0, by omega⟩ then SkewPoly.add p_part.1.1 (SkewPoly.mul a_part (polyU hn b))
      else SkewPoly.add p_part.1.2 (SkewPoly.mul a_part (polyV hn b))
  let fromA2 : (Fin 2 → A K σ n) → (Fin (r + 1) → A K σ n) := fun v =>
    let x := v ⟨0, by omega⟩
    let y := v ⟨1, by omega⟩
    let p_part : { w : A K σ n × A K σ n // InP hn b w.1 w.2 } :=
      ⟨rowMulMat2 (x, y) (Emat hn b), rowMul_Emat_inP hn hb x y⟩
    let a_part := SkewPoly.add (SkewPoly.mul x (polyF hn)) (SkewPoly.mul y (polyG hn b))
    fun i => Fin.lastCases a_part (fun j => φ p_part j) i
  -- Prove fromA2 ∘ toA2 = id and toA2 ∘ fromA2 = id
  have hGF : ∀ w, fromA2 (toA2 w) = w := by
    intro w
    let p_part := ψ (fun i : Fin r => w i.castSucc)
    let a_part := w (Fin.last r)
    have hphi : SkewPoly.add
        (SkewPoly.mul (SkewPoly.add p_part.1.1 (SkewPoly.mul a_part (polyU hn b))) (polyF hn))
        (SkewPoly.mul (SkewPoly.add p_part.1.2 (SkewPoly.mul a_part (polyV hn b))) (polyG hn b)) = a_part := by
      rw [SkewPoly.right_distrib, SkewPoly.right_distrib, SkewPoly.mul_assoc, SkewPoly.mul_assoc,
          padd_pair2, p_part.2, SkewPoly.zero_add, ← SkewPoly.left_distrib, unimodular hn hb, SkewPoly.mul_one]
    have hrow : rowMulMat2 (SkewPoly.add p_part.1.1 (SkewPoly.mul a_part (polyU hn b)),
                            SkewPoly.add p_part.1.2 (SkewPoly.mul a_part (polyV hn b))) (Emat hn b) = p_part.1 := by
      rw [rowMul_Emat, hphi]
      unfold SkewPoly.sub
      rw [SkewPoly.add_assoc, SkewPoly.add_right_neg, SkewPoly.add_zero,
          SkewPoly.add_assoc, SkewPoly.add_right_neg, SkewPoly.add_zero]
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp only [fromA2, toA2, Fin.lastCases_last, ite_true]
      have h10 : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
      simp only [h10, ite_false]
      exact hphi
    · intro j
      simp only [fromA2, toA2, Fin.lastCases_castSucc, ite_true]
      have h10 : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
      simp only [h10, ite_false]
      have hsubeq : (⟨rowMulMat2 (SkewPoly.add p_part.1.1 (SkewPoly.mul a_part (polyU hn b)),
                                  SkewPoly.add p_part.1.2 (SkewPoly.mul a_part (polyV hn b))) (Emat hn b),
                      rowMul_Emat_inP hn hb _ _⟩ : { v : A K σ n × A K σ n // InP hn b v.1 v.2 }) = p_part :=
        Subtype.ext hrow
      rw [hsubeq]
      exact congrFun (hφψ (fun k => w k.castSucc)) j
  have hFG : ∀ v, toA2 (fromA2 v) = v := by
    intro v
    funext j
    have h01 : (⟨1, by omega⟩ : Fin 2) ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
    simp only [toA2, fromA2, Fin.lastCases_castSucc, Fin.lastCases_last]
    rw [hψφ]
    dsimp only
    rw [rowMul_Emat]
    unfold SkewPoly.sub
    dsimp only
    have hj : j = ⟨0, by omega⟩ ∨ j = ⟨1, by omega⟩ := by
      rcases j with ⟨val, hlt⟩
      have : val = 0 ∨ val = 1 := by omega
      rcases this with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hj with rfl | rfl
    · simp only [ite_true]
      rw [SkewPoly.add_assoc, SkewPoly.add_left_neg, SkewPoly.add_zero]
    · simp only [h01, ite_false]
      rw [SkewPoly.add_assoc, SkewPoly.add_left_neg, SkewPoly.add_zero]
  -- Extract the (r+1)×2 matrix M and 2×(r+1) matrix N over A, then augment to K!
  let M_A : Fin (r + 1) → Fin 2 → A K σ n := fun i j => toA2 (stdBasis i) j
  let N_A : Fin 2 → Fin (r + 1) → A K σ n := fun a i => fromA2 (stdBasis a) i
  -- Prove left A-linearity of toA2 and fromA2
  have htoA2_add : ∀ w1 w2 j, toA2 (fun i => SkewPoly.add (w1 i) (w2 i)) j =
      SkewPoly.add (toA2 w1 j) (toA2 w2 j) := by
    intro w1 w2 j
    unfold toA2
    dsimp only
    rw [hψ_add]
    split
    · rw [SkewPoly.right_distrib, padd_pair2]
    · rw [SkewPoly.right_distrib, padd_pair2]
  have htoA2_smul : ∀ a w j, toA2 (fun i => SkewPoly.mul a (w i)) j = SkewPoly.mul a (toA2 w j) := by
    intro a w j
    unfold toA2
    dsimp only
    rw [hψ_smul]
    split
    · rw [SkewPoly.left_distrib, SkewPoly.mul_assoc]
    · rw [SkewPoly.left_distrib, SkewPoly.mul_assoc]
  have hfromA2_add : ∀ v1 v2 i, fromA2 (fun j => SkewPoly.add (v1 j) (v2 j)) i =
      SkewPoly.add (fromA2 v1 i) (fromA2 v2 i) := by
    intro v1 v2 i
    unfold fromA2
    dsimp only
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.lastCases_last]
      rw [SkewPoly.right_distrib, SkewPoly.right_distrib, padd_pair2]
    · intro k
      simp only [Fin.lastCases_castSucc]
      have hrow_add : rowMulMat2 (SkewPoly.add (v1 ⟨0, by omega⟩) (v2 ⟨0, by omega⟩),
                                  SkewPoly.add (v1 ⟨1, by omega⟩) (v2 ⟨1, by omega⟩)) (Emat hn b) =
          (SkewPoly.add (rowMulMat2 (v1 ⟨0, by omega⟩, v1 ⟨1, by omega⟩) (Emat hn b)).1
                        (rowMulMat2 (v2 ⟨0, by omega⟩, v2 ⟨1, by omega⟩) (Emat hn b)).1,
           SkewPoly.add (rowMulMat2 (v1 ⟨0, by omega⟩, v1 ⟨1, by omega⟩) (Emat hn b)).2
                        (rowMulMat2 (v2 ⟨0, by omega⟩, v2 ⟨1, by omega⟩) (Emat hn b)).2) := by
        unfold rowMulMat2
        dsimp only
        rw [SkewPoly.right_distrib, SkewPoly.right_distrib, SkewPoly.right_distrib, SkewPoly.right_distrib]
        congr 1
        · exact padd_pair2
        · exact padd_pair2
      let x1 : { v : A K σ n × A K σ n // InP hn b v.1 v.2 } :=
        ⟨rowMulMat2 (v1 ⟨0, by omega⟩, v1 ⟨1, by omega⟩) (Emat hn b), rowMul_Emat_inP hn hb _ _⟩
      let x2 : { v : A K σ n × A K σ n // InP hn b v.1 v.2 } :=
        ⟨rowMulMat2 (v2 ⟨0, by omega⟩, v2 ⟨1, by omega⟩) (Emat hn b), rowMul_Emat_inP hn hb _ _⟩
      have hsub : (⟨rowMulMat2 (SkewPoly.add (v1 ⟨0, by omega⟩) (v2 ⟨0, by omega⟩),
                                SkewPoly.add (v1 ⟨1, by omega⟩) (v2 ⟨1, by omega⟩)) (Emat hn b),
                    rowMul_Emat_inP hn hb _ _⟩ : { v : A K σ n × A K σ n // InP hn b v.1 v.2 }) =
          ⟨(SkewPoly.add x1.1.1 x2.1.1, SkewPoly.add x1.1.2 x2.1.2), by
            unfold InP; rw [SkewPoly.right_distrib, SkewPoly.right_distrib, padd_pair2, x1.2, x2.2, SkewPoly.add_zero]⟩ :=
        Subtype.ext hrow_add
      rw [hsub]
      exact congrFun (hφ_add x1 x2) k
  have hfromA2_smul : ∀ a v i, fromA2 (fun j => SkewPoly.mul a (v j)) i = SkewPoly.mul a (fromA2 v i) := by
    intro a v i
    unfold fromA2
    dsimp only
    refine Fin.lastCases ?_ ?_ i
    · simp only [Fin.lastCases_last]
      rw [SkewPoly.left_distrib, SkewPoly.mul_assoc, SkewPoly.mul_assoc]
    · intro k
      simp only [Fin.lastCases_castSucc]
      have hrow_smul : rowMulMat2 (SkewPoly.mul a (v ⟨0, by omega⟩), SkewPoly.mul a (v ⟨1, by omega⟩)) (Emat hn b) =
          (SkewPoly.mul a (rowMulMat2 (v ⟨0, by omega⟩, v ⟨1, by omega⟩) (Emat hn b)).1,
           SkewPoly.mul a (rowMulMat2 (v ⟨0, by omega⟩, v ⟨1, by omega⟩) (Emat hn b)).2) := by
        unfold rowMulMat2
        dsimp only
        rw [SkewPoly.left_distrib, SkewPoly.left_distrib, SkewPoly.mul_assoc, SkewPoly.mul_assoc,
            SkewPoly.mul_assoc, SkewPoly.mul_assoc]
      let x0 : { v : A K σ n × A K σ n // InP hn b v.1 v.2 } :=
        ⟨rowMulMat2 (v ⟨0, by omega⟩, v ⟨1, by omega⟩) (Emat hn b), rowMul_Emat_inP hn hb _ _⟩
      have hsub : (⟨rowMulMat2 (SkewPoly.mul a (v ⟨0, by omega⟩), SkewPoly.mul a (v ⟨1, by omega⟩)) (Emat hn b),
                    rowMul_Emat_inP hn hb _ _⟩ : { v : A K σ n × A K σ n // InP hn b v.1 v.2 }) =
          ⟨(SkewPoly.mul a x0.1.1, SkewPoly.mul a x0.1.2), by
            unfold InP; rw [SkewPoly.mul_assoc, SkewPoly.mul_assoc, ← SkewPoly.left_distrib, x0.2, SkewPoly.mul_zero]⟩ :=
        Subtype.ext hrow_smul
      rw [hsub]
      exact congrFun (hφ_smul a x0) k
  -- Show M_A * N_A = I_{r+1} and N_A * M_A = I_2, then apply aug to get r + 1 = 2
  have hMN_K : ∀ i j : Fin (r + 1),
      fadd (fmul (SkewPoly.aug (M_A i ⟨0, by omega⟩)) (SkewPoly.aug (N_A ⟨0, by omega⟩ j)))
           (fmul (SkewPoly.aug (M_A i ⟨1, by omega⟩)) (SkewPoly.aug (N_A ⟨1, by omega⟩ j))) =
      if i = j then fone else fzero := by
    intro i j
    have hdecomp : toA2 (stdBasis i) =
        fun t => SkewPoly.add (SkewPoly.mul (M_A i ⟨0, by omega⟩) (stdBasis ⟨0, by omega⟩ t))
                              (SkewPoly.mul (M_A i ⟨1, by omega⟩) (stdBasis ⟨1, by omega⟩ t)) := by
      funext t
      have ht : t = ⟨0, by omega⟩ ∨ t = ⟨1, by omega⟩ := by
        rcases t with ⟨val, hlt⟩
        have : val = 0 ∨ val = 1 := by omega
        rcases this with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      have h01 : (⟨0, by omega⟩ : Fin 2) ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; simp at this
      rcases ht with rfl | rfl
      · simp [stdBasis, M_A, SkewPoly.mul_one, SkewPoly.mul_zero, SkewPoly.add_zero]
      · simp [stdBasis, M_A, SkewPoly.mul_one, SkewPoly.mul_zero, SkewPoly.zero_add]
    have hval := congrFun (hGF (stdBasis i)) j
    rw [hdecomp] at hval
    rw [hfromA2_add (fun t => SkewPoly.mul (M_A i ⟨0, by omega⟩) (stdBasis ⟨0, by omega⟩ t))
                    (fun t => SkewPoly.mul (M_A i ⟨1, by omega⟩) (stdBasis ⟨1, by omega⟩ t)) j] at hval
    rw [hfromA2_smul (M_A i ⟨0, by omega⟩) (stdBasis ⟨0, by omega⟩) j,
        hfromA2_smul (M_A i ⟨1, by omega⟩) (stdBasis ⟨1, by omega⟩) j] at hval
    have haug := congrArg SkewPoly.aug hval
    rw [SkewPoly.aug_add, SkewPoly.aug_mul, SkewPoly.aug_mul] at haug
    rw [haug]
    by_cases hij : i = j
    · subst hij; simp [stdBasis, SkewPoly.aug_one]
    · have hji : j ≠ i := Ne.symm hij
      simp [stdBasis, hij, hji, SkewPoly.aug_zero]
  have hNM_K : ∀ a c : Fin 2,
      listSum ((List.finRange (r + 1)).map fun i =>
        fmul (SkewPoly.aug (N_A a i)) (SkewPoly.aug (M_A i c))) =
      if a = c then fone else fzero := by
    intro a c
    -- Write any vector u : Fin (r+1) → A as sum over List.finRange (r+1) of u i • stdBasis i
    let polyListSum : List (A K σ n) → A K σ n :=
      List.foldr SkewPoly.add SkewPoly.zero
    have haug_fold : ∀ l : List (A K σ n), SkewPoly.aug (polyListSum l) = listSum (l.map SkewPoly.aug) := by
      intro l
      induction l with
      | nil => exact SkewPoly.aug_zero
      | cons x xs ih =>
        change SkewPoly.aug (SkewPoly.add x (polyListSum xs)) = fadd (SkewPoly.aug x) (listSum (xs.map SkewPoly.aug))
        rw [SkewPoly.aug_add, ih]
    have htoA2_fold : ∀ (l : List (Fin (r + 1))) (u : Fin (r + 1) → A K σ n) (t : Fin 2),
        toA2 (fun k => polyListSum (l.map fun i => SkewPoly.mul (u i) (stdBasis i k))) t =
        polyListSum (l.map fun i => SkewPoly.mul (u i) (toA2 (stdBasis i) t)) := by
      intro l u t
      induction l with
      | nil =>
        have hto0 : toA2 (fun _ => SkewPoly.zero) t = SkewPoly.zero := by
          have h0 := htoA2_smul SkewPoly.zero (fun _ => SkewPoly.zero) t
          simp only [SkewPoly.zero_mul] at h0
          exact h0
        exact hto0
      | cons x xs ih =>
        change toA2 (fun k => SkewPoly.add (SkewPoly.mul (u x) (stdBasis x k))
                                           (polyListSum (xs.map fun i => SkewPoly.mul (u i) (stdBasis i k)))) t =
               SkewPoly.add (SkewPoly.mul (u x) (toA2 (stdBasis x) t))
                            (polyListSum (xs.map fun i => SkewPoly.mul (u i) (toA2 (stdBasis i) t)))
        rw [htoA2_add (fun k => SkewPoly.mul (u x) (stdBasis x k))
                      (fun k => polyListSum (xs.map fun i => SkewPoly.mul (u i) (stdBasis i k))) t,
            htoA2_smul (u x) (stdBasis x) t, ih]
    have hdecomp : fromA2 (stdBasis a) =
        fun k => polyListSum ((List.finRange (r + 1)).map fun i => SkewPoly.mul (N_A a i) (stdBasis i k)) := by
      funext k
      have hsingle : ∀ (l : List (Fin (r + 1))) (hnd : l.Nodup) (hmem : k ∈ l),
          polyListSum (l.map fun i => SkewPoly.mul (N_A a i) (stdBasis i k)) = N_A a k := by
        intro l hnd hmem
        induction l with
        | nil => cases hmem
        | cons x xs ih =>
          rw [List.nodup_cons] at hnd
          change SkewPoly.add (SkewPoly.mul (N_A a x) (stdBasis x k))
                              (polyListSum (xs.map fun i => SkewPoly.mul (N_A a i) (stdBasis i k))) = N_A a k
          by_cases hxk : x = k
          · subst hxk
            have hrest : polyListSum (xs.map fun i => SkewPoly.mul (N_A a i) (stdBasis i x)) = SkewPoly.zero := by
              have hall0 : ∀ y ∈ xs, SkewPoly.mul (N_A a y) (stdBasis y x) = SkewPoly.zero := by
                intro y hy
                have hne : x ≠ y := fun h => hnd.1 (h ▸ hy)
                simp [stdBasis, hne, SkewPoly.mul_zero]
              clear ih hmem hnd
              induction xs with
              | nil => rfl
              | cons z zs ihz =>
                change SkewPoly.add (SkewPoly.mul (N_A a z) (stdBasis z x))
                                    (polyListSum (zs.map fun i => SkewPoly.mul (N_A a i) (stdBasis i x))) = SkewPoly.zero
                rw [hall0 z (List.Mem.head _), ihz (fun y hy => hall0 y (List.Mem.tail _ hy)), SkewPoly.add_zero]
            rw [hrest]
            simp only [stdBasis, ite_true, SkewPoly.mul_one, SkewPoly.add_zero]
          · have hkx : k ≠ x := Ne.symm hxk
            simp only [stdBasis, hkx, ite_false, SkewPoly.mul_zero, SkewPoly.zero_add]
            have hmem' : k ∈ xs := by
              cases hmem with
              | head => exact absurd rfl hxk
              | tail _ h => exact h
            exact ih hnd.2 hmem'
      exact (hsingle (List.finRange (r + 1)) (List.nodup_finRange _) (List.mem_finRange k)).symm
    have hval := congrFun (hFG (stdBasis a)) c
    rw [hdecomp, htoA2_fold] at hval
    have haug := congrArg SkewPoly.aug hval
    rw [haug_fold, List.map_map] at haug
    have hcongr : listSum ((List.finRange (r + 1)).map fun i => fmul (SkewPoly.aug (N_A a i)) (SkewPoly.aug (M_A i c))) =
                  listSum ((List.finRange (r + 1)).map (SkewPoly.aug ∘ fun i => SkewPoly.mul (N_A a i) (toA2 (stdBasis i) c))) := by
      apply listSum_map_congr
      intro i _
      exact (SkewPoly.aug_mul _ _).symm
    rw [hcongr, haug]
    by_cases hac : a = c
    · subst hac; simp [stdBasis, SkewPoly.aug_one]
    · have hca : c ≠ a := Ne.symm hac
      simp [stdBasis, hac, hca, SkewPoly.aug_zero]
  have hr1 : r + 1 = 2 :=
    field_mat_rank_eq_two (fun i j => SkewPoly.aug (M_A i j)) (fun a i => SkewPoly.aug (N_A a i)) hMN_K hNM_K
  have hr : r = 1 := by omega
  subst hr
  -- Now P ≅ A¹, so P is cyclic, contradicting P_not_cyclic!
  apply P_not_cyclic hn hb
  let gen := ψ (fun _ => SkewPoly.one)
  refine ⟨gen.1.1, gen.1.2, gen.2, ?_⟩
  intro p q hP
  let h := φ ⟨(p, q), hP⟩ ⟨0, by omega⟩
  refine ⟨h, ?_⟩
  have h1 : ψ (fun _ : Fin 1 => h) = ⟨(p, q), hP⟩ := by
    have heq : (fun _ : Fin 1 => h) = φ ⟨(p, q), hP⟩ := by
      funext i
      have hi : i = ⟨0, by omega⟩ := by
        rcases i with ⟨v, hv⟩
        cases v with
        | zero => rfl
        | succ _ => omega
      rw [hi]
    rw [heq, hψφ]
  have h2 := hψ_smul h (fun _ : Fin 1 => SkewPoly.one)
  simp only [SkewPoly.mul_one] at h2
  rw [h1] at h2
  exact ⟨(Prod.mk.inj h2).1, (Prod.mk.inj h2).2⟩

end Counterexample

/-! ## Part 5: Concrete Instantiation over K = ℚ(i) (char 0), σ(a+bi) = a-bi (order 2), n = 2 -/

section ConcreteQi

abbrev RawRat := Int × { d : Int // 0 < d }

def ratRel (x y : RawRat) : Prop := x.1 * y.2.1 = y.1 * x.2.1

def Q := Quot ratRel

def mkQ (a : Int) (d : Int) (hd : 0 < d) : Q := Quot.mk ratRel (a, ⟨d, hd⟩)

theorem mkQ_eq {a c : Int} {b d : Int} {hb : 0 < b} {hd : 0 < d}
    (h : a * d = c * b) : mkQ a b hb = mkQ c d hd :=
  Quot.sound h

theorem ratRel_refl (x : RawRat) : ratRel x x := rfl
theorem ratRel_symm {x y : RawRat} (h : ratRel x y) : ratRel y x := h.symm
theorem ratRel_trans {x y z : RawRat} (h1 : ratRel x y) (h2 : ratRel y z) : ratRel x z := by
  unfold ratRel at *
  have hmul : (x.1 * z.2.1) * y.2.1 = (z.1 * x.2.1) * y.2.1 := by
    calc (x.1 * z.2.1) * y.2.1
        = (x.1 * y.2.1) * z.2.1 := by rw [Int.mul_assoc, Int.mul_comm z.2.1 y.2.1, ← Int.mul_assoc]
      _ = (y.1 * x.2.1) * z.2.1 := by rw [h1]
      _ = (y.1 * z.2.1) * x.2.1 := by rw [Int.mul_assoc, Int.mul_comm x.2.1 z.2.1, ← Int.mul_assoc]
      _ = (z.1 * y.2.1) * x.2.1 := by rw [h2]
      _ = (z.1 * x.2.1) * y.2.1 := by rw [Int.mul_assoc, Int.mul_comm y.2.1 x.2.1, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt y.2.2) hmul

theorem q_eq_iff {a c b d : Int} {hb : 0 < b} {hd : 0 < d} :
    mkQ a b hb = mkQ c d hd ↔ a * d = c * b := by
  constructor
  · intro h
    -- Use Equivalence.exact on Quot.exact via a helper lift to Prop
    let P : Q → Prop := Quot.lift (fun x => a * x.2.1 = x.1 * b) (by
      intro x y hxy
      apply propext
      constructor
      · intro hx; exact ratRel_trans (x := (a, ⟨b, hb⟩)) (y := x) (z := y) hx hxy
      · intro hy; exact ratRel_trans (x := (a, ⟨b, hb⟩)) (y := y) (z := x) hy (ratRel_symm hxy))
    have hP : P (mkQ a b hb) := rfl
    rw [h] at hP
    exact hP
  · exact mkQ_eq

def qZero : Q := mkQ 0 1 (by omega)
def qOne : Q := mkQ 1 1 (by omega)

def qAdd : Q → Q → Q :=
  Quot.lift (fun x => Quot.lift (fun y =>
    mkQ (x.1 * y.2.1 + y.1 * x.2.1) (x.2.1 * y.2.1) (Int.mul_pos x.2.2 y.2.2)) (by
      intro y1 y2 hy
      apply mkQ_eq
      unfold ratRel at hy
      grind)) (by
    intro x1 x2 hx
    funext y
    refine Quot.inductionOn y (fun y => ?_)
    apply mkQ_eq
    unfold ratRel at hx
    grind)

def qNeg : Q → Q :=
  Quot.lift (fun x => mkQ (-x.1) x.2.1 x.2.2) (by
    intro x y hxy
    apply mkQ_eq
    unfold ratRel at hxy
    grind)

def qMul : Q → Q → Q :=
  Quot.lift (fun x => Quot.lift (fun y =>
    mkQ (x.1 * y.1) (x.2.1 * y.2.1) (Int.mul_pos x.2.2 y.2.2)) (by
      intro y1 y2 hy
      apply mkQ_eq
      unfold ratRel at hy
      grind)) (by
    intro x1 x2 hx
    funext y
    refine Quot.inductionOn y (fun y => ?_)
    apply mkQ_eq
    unfold ratRel at hx
    grind)

def qInv : Q → Q :=
  Quot.lift (fun x =>
    if h : x.1 > 0 then mkQ x.2.1 x.1 h
    else if h' : x.1 < 0 then mkQ (-x.2.1) (-x.1) (by omega)
    else qZero) (by
    intro x y hxy
    unfold ratRel at hxy
    have hpos_iff : x.1 > 0 ↔ y.1 > 0 := by
      have hx2 := x.2.2; have hy2 := y.2.2
      constructor
      · intro hx1
        have h1 : x.1 * y.2.1 > 0 := Int.mul_pos hx1 hy2
        rw [hxy] at h1
        apply Classical.byContradiction
        intro hno
        have hle : y.1 ≤ 0 := by omega
        have h2 : y.1 * x.2.1 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
      · intro hy1
        have h1 : y.1 * x.2.1 > 0 := Int.mul_pos hy1 hx2
        rw [← hxy] at h1
        apply Classical.byContradiction
        intro hno
        have hle : x.1 ≤ 0 := by omega
        have h2 : x.1 * y.2.1 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    have hneg_iff : x.1 < 0 ↔ y.1 < 0 := by
      have hx2 := x.2.2; have hy2 := y.2.2
      constructor
      · intro hx1
        have h1 : (-x.1) * y.2.1 > 0 := Int.mul_pos (by omega) hy2
        rw [Int.neg_mul, hxy, ← Int.neg_mul] at h1
        apply Classical.byContradiction
        intro hno
        have hle : -y.1 ≤ 0 := by omega
        have h2 : (-y.1) * x.2.1 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
      · intro hy1
        have h1 : (-y.1) * x.2.1 > 0 := Int.mul_pos (by omega) hx2
        rw [Int.neg_mul, ← hxy, ← Int.neg_mul] at h1
        apply Classical.byContradiction
        intro hno
        have hle : -x.1 ≤ 0 := by omega
        have h2 : (-x.1) * y.2.1 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
    by_cases hx1 : x.1 > 0
    · have hy1 : y.1 > 0 := hpos_iff.mp hx1
      simp only [hx1, hy1, dite_true]
      apply mkQ_eq
      rw [Int.mul_comm x.2.1 y.1, Int.mul_comm y.2.1 x.1, hxy]
    · simp only [hx1, dite_false]
      have hny1 : ¬ y.1 > 0 := fun h => hx1 (hpos_iff.mpr h)
      simp only [hny1, dite_false]
      by_cases hx2 : x.1 < 0
      · have hy2 : y.1 < 0 := hneg_iff.mp hx2
        simp only [hx2, hy2, dite_true]
        apply mkQ_eq
        rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm x.2.1 y.1, Int.mul_comm y.2.1 x.1, hxy]
      · have hny2 : ¬ y.1 < 0 := fun h => hx2 (hneg_iff.mpr h)
        simp only [hx2, hny2, dite_false])

theorem qAdd_assoc (a b c : Q) : qAdd (qAdd a b) c = qAdd a (qAdd b c) := by
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z => ?_
  apply mkQ_eq
  grind

theorem qAdd_comm (a b : Q) : qAdd a b = qAdd b a := by
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
  apply mkQ_eq
  grind

theorem qZero_add (a : Q) : qAdd qZero a = a := by
  refine Quot.inductionOn a fun x => ?_
  apply mkQ_eq
  grind

theorem qAdd_left_neg (a : Q) : qAdd (qNeg a) a = qZero := by
  refine Quot.inductionOn a fun x => ?_
  apply mkQ_eq
  grind

theorem qMul_assoc (a b c : Q) : qMul (qMul a b) c = qMul a (qMul b c) := by
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z => ?_
  apply mkQ_eq
  grind

theorem qMul_comm (a b : Q) : qMul a b = qMul b a := by
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
  apply mkQ_eq
  grind

theorem qOne_mul (a : Q) : qMul qOne a = a := by
  refine Quot.inductionOn a fun x => ?_
  apply mkQ_eq
  grind

theorem qLeft_distrib (a b c : Q) : qMul a (qAdd b c) = qAdd (qMul a b) (qMul a c) := by
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z => ?_
  apply mkQ_eq
  grind

theorem qZero_ne_one : qZero ≠ qOne := by
  intro h
  have := q_eq_iff.mp h
  omega

theorem qMul_inv_cancel (a : Q) (ha : a ≠ qZero) : qMul a (qInv a) = qOne := by
  refine Quot.inductionOn a (fun x => ?_) ha
  intro ha
  have hx1_ne : x.1 ≠ 0 := by
    intro h0
    apply ha
    apply mkQ_eq
    grind
  by_cases hpos : x.1 > 0
  · have hinv : qInv (Quot.mk ratRel x) = mkQ x.2.1 x.1 hpos := by
      change (if h : x.1 > 0 then mkQ x.2.1 x.1 h else _) = _
      simp [hpos]
    rw [hinv]
    apply mkQ_eq
    grind
  · have hneg : x.1 < 0 := by omega
    have hinv : qInv (Quot.mk ratRel x) = mkQ (-x.2.1) (-x.1) (by omega) := by
      change (if h : x.1 > 0 then mkQ x.2.1 x.1 h else if h' : x.1 < 0 then mkQ (-x.2.1) (-x.1) (by omega) else qZero) = _
      simp [hpos, hneg]
    rw [hinv]
    apply mkQ_eq
    grind

instance : FieldStruct Q where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  add_assoc := qAdd_assoc
  add_comm := qAdd_comm
  zero_add := qZero_add
  add_left_neg := qAdd_left_neg
  mul_assoc := qMul_assoc
  mul_comm := qMul_comm
  one_mul := qOne_mul
  left_distrib := qLeft_distrib
  zero_ne_one := qZero_ne_one
  mul_inv_cancel := qMul_inv_cancel

theorem q_sq_add_sq_eq_zero {a b : Q} (h : qAdd (qMul a a) (qMul b b) = qZero) :
    a = qZero ∧ b = qZero := by
  refine Quot.inductionOn a (fun x => Quot.inductionOn b (fun y => ?_)) h
  intro h
  have h0 := q_eq_iff.mp h
  simp only [Int.mul_one, Int.zero_mul] at h0
  have int_sq_nonneg : ∀ t : Int, 0 ≤ t * t := by
    intro t
    cases Int.le_total 0 t with
    | inl h => exact Int.mul_nonneg h h
    | inr h => rw [← Int.neg_mul_neg]; exact Int.mul_nonneg (by omega) (by omega)
  have hxsq : 0 ≤ x.1 * x.1 := int_sq_nonneg x.1
  have hysq : 0 ≤ y.1 * y.1 := int_sq_nonneg y.1
  have hxd : 0 < x.2.1 * x.2.1 := Int.mul_pos x.2.2 x.2.2
  have hyd : 0 < y.2.1 * y.2.1 := Int.mul_pos y.2.2 y.2.2
  have ht1 : 0 ≤ (x.1 * x.1) * (y.2.1 * y.2.1) := Int.mul_nonneg hxsq (by omega)
  have ht2 : 0 ≤ (y.1 * y.1) * (x.2.1 * x.2.1) := Int.mul_nonneg hysq (by omega)
  have hz1 : (x.1 * x.1) * (y.2.1 * y.2.1) = 0 := by omega
  have hz2 : (y.1 * y.1) * (x.2.1 * x.2.1) = 0 := by omega
  have hx1 : x.1 = 0 := by
    have hsq : x.1 * x.1 = 0 := by
      cases Int.mul_eq_zero.mp hz1 with
      | inl h => exact h
      | inr h => omega
    exact (Int.mul_eq_zero.mp hsq).elim id id
  have hy1 : y.1 = 0 := by
    have hsq : y.1 * y.1 = 0 := by
      cases Int.mul_eq_zero.mp hz2 with
      | inl h => exact h
      | inr h => omega
    exact (Int.mul_eq_zero.mp hsq).elim id id
  constructor
  · apply mkQ_eq; simp [hx1, Int.zero_mul]
  · apply mkQ_eq; simp [hy1, Int.zero_mul]

/-- The quadratic number field ℚ(i) = Q × Q with characteristic 0. -/
abbrev Qi := Q × Q

def qiZero : Qi := (qZero, qZero)
def qiOne : Qi := (qOne, qZero)
def qiI : Qi := (qZero, qOne)
def qiAdd (z w : Qi) : Qi := (qAdd z.1 w.1, qAdd z.2 w.2)
def qiNeg (z : Qi) : Qi := (qNeg z.1, qNeg z.2)
def qiMul (z w : Qi) : Qi :=
  (qAdd (qMul z.1 w.1) (qNeg (qMul z.2 w.2)),
   qAdd (qMul z.1 w.2) (qMul z.2 w.1))
def qiNorm (z : Qi) : Q := qAdd (qMul z.1 z.1) (qMul z.2 z.2)
def qiInv (z : Qi) : Qi :=
  (qMul z.1 (qInv (qiNorm z)), qMul (qNeg z.2) (qInv (qiNorm z)))

theorem qiNorm_ne_zero {z : Qi} (hz : z ≠ qiZero) : qiNorm z ≠ qZero := by
  intro h0
  have h := q_sq_add_sq_eq_zero h0
  apply hz
  cases z
  exact Prod.ext h.1 h.2

instance : FieldStruct Qi where
  zero := qiZero
  one := qiOne
  add := qiAdd
  neg := qiNeg
  mul := qiMul
  inv := qiInv
  add_assoc := fun a b c => Prod.ext (qAdd_assoc _ _ _) (qAdd_assoc _ _ _)
  add_comm := fun a b => Prod.ext (qAdd_comm _ _) (qAdd_comm _ _)
  zero_add := fun a => Prod.ext (qZero_add _) (qZero_add _)
  add_left_neg := fun a => Prod.ext (qAdd_left_neg _) (qAdd_left_neg _)
  mul_assoc := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    apply Prod.ext
    · -- Real part: (a1b1 - a2b2)c1 - (a1b2 + a2b1)c2 = a1(b1c1 - b2c2) - a2(b1c2 + b2c1)
      change fadd (fmul (fadd (fmul a1 b1) (fneg (fmul a2 b2))) c1)
                  (fneg (fmul (fadd (fmul a1 b2) (fmul a2 b1)) c2)) =
             fadd (fmul a1 (fadd (fmul b1 c1) (fneg (fmul b2 c2))))
                  (fneg (fmul a2 (fadd (fmul b1 c2) (fmul b2 c1))))
      rw [fright_distrib, fright_distrib, fleft_distrib, fleft_distrib,
          fneg_mul, fmul_neg, fneg_add, fneg_add,
          fmul_assoc, fmul_assoc, fmul_assoc, fmul_assoc]
      rw [fadd_assoc, fadd_assoc, ← fadd_assoc (fneg (fmul a2 (fmul b2 c1))),
          fadd_comm (fneg (fmul a2 (fmul b2 c1))), fadd_assoc (fneg (fmul a1 (fmul b2 c2))),
          fadd_comm (fneg (fmul a2 (fmul b2 c1)))]
    · -- Imag part: (a1b1 - a2b2)c2 + (a1b2 + a2b1)c1 = a1(b1c2 + b2c1) + a2(b1c1 - b2c2)
      change fadd (fmul (fadd (fmul a1 b1) (fneg (fmul a2 b2))) c2)
                  (fmul (fadd (fmul a1 b2) (fmul a2 b1)) c1) =
             fadd (fmul a1 (fadd (fmul b1 c2) (fmul b2 c1)))
                  (fmul a2 (fadd (fmul b1 c1) (fneg (fmul b2 c2))))
      rw [fright_distrib, fright_distrib, fleft_distrib, fleft_distrib,
          fneg_mul, fmul_neg,
          fmul_assoc, fmul_assoc, fmul_assoc, fmul_assoc]
      rw [fadd_assoc, ← fadd_assoc (fneg (fmul a2 (fmul b2 c2))),
          fadd_comm (fneg (fmul a2 (fmul b2 c2))),
          fadd_assoc (fmul a1 (fmul b2 c1)), fadd_comm (fneg (fmul a2 (fmul b2 c2))),
          ← fadd_assoc (fmul a1 (fmul b1 c2))]
  mul_comm := fun ⟨a1, a2⟩ ⟨b1, b2⟩ => by
    apply Prod.ext
    · change fadd (fmul a1 b1) (fneg (fmul a2 b2)) = fadd (fmul b1 a1) (fneg (fmul b2 a2))
      rw [fmul_comm a1 b1, fmul_comm a2 b2]
    · change fadd (fmul a1 b2) (fmul a2 b1) = fadd (fmul b1 a2) (fmul b2 a1)
      rw [fmul_comm a1 b2, fmul_comm a2 b1, fadd_comm]
  one_mul := fun ⟨a1, a2⟩ => by
    apply Prod.ext
    · change fadd (fmul fone a1) (fneg (fmul fzero a2)) = a1
      rw [fone_mul, fzero_mul, fneg_zero, fadd_zero]
    · change fadd (fmul fone a2) (fmul fzero a1) = a2
      rw [fone_mul, fzero_mul, fadd_zero]
  left_distrib := fun ⟨a1, a2⟩ ⟨b1, b2⟩ ⟨c1, c2⟩ => by
    apply Prod.ext
    · change fadd (fmul a1 (fadd b1 c1)) (fneg (fmul a2 (fadd b2 c2))) =
             fadd (fadd (fmul a1 b1) (fneg (fmul a2 b2))) (fadd (fmul a1 c1) (fneg (fmul a2 c2)))
      rw [fleft_distrib, fleft_distrib, fneg_add,
          fadd_assoc, ← fadd_assoc (fmul a1 c1), fadd_comm (fmul a1 c1), fadd_assoc (fneg (fmul a2 b2)),
          ← fadd_assoc]
    · change fadd (fmul a1 (fadd b2 c2)) (fmul a2 (fadd b1 c1)) =
             fadd (fadd (fmul a1 b2) (fmul a2 b1)) (fadd (fmul a1 c2) (fmul a2 c1))
      rw [fleft_distrib, fleft_distrib,
          fadd_assoc, ← fadd_assoc (fmul a1 c2), fadd_comm (fmul a1 c2), fadd_assoc (fmul a2 b1),
          ← fadd_assoc]
  zero_ne_one := fun h => qZero_ne_one (Prod.mk.inj h).1
  mul_inv_cancel := fun ⟨a1, a2⟩ hz => by
    have hn : qiNorm (a1, a2) ≠ qZero := qiNorm_ne_zero hz
    apply Prod.ext
    · change fadd (fmul a1 (fmul a1 (finv (qiNorm (a1, a2)))))
                  (fneg (fmul a2 (fmul (fneg a2) (finv (qiNorm (a1, a2)))))) = fone
      rw [← fmul_assoc, ← fmul_assoc, fmul_neg, fneg_mul, fneg_neg, ← fright_distrib]
      exact fmul_inv_cancel hn
    · change fadd (fmul a1 (fmul (fneg a2) (finv (qiNorm (a1, a2)))))
                  (fmul a2 (fmul a1 (finv (qiNorm (a1, a2))))) = fzero
      rw [← fmul_assoc, ← fmul_assoc, fmul_neg, fmul_comm a2 a1, ← fright_distrib,
          fadd_left_neg, fzero_mul]

/-- Complex conjugation σ(a + bi) = a - bi on ℚ(i): a field automorphism of finite order 2. -/
def conjAut : FieldAut Qi where
  fn := fun z => (z.1, qNeg z.2)
  invFn := fun z => (z.1, qNeg z.2)
  map_one := Prod.ext rfl (fneg_zero (K := Q))
  map_add := fun a b => Prod.ext rfl (fneg_add (K := Q) a.2 b.2)
  map_mul := fun a b => by
    apply Prod.ext
    · change fadd (fmul a.1 b.1) (fneg (fmul a.2 b.2)) =
             fadd (fmul a.1 b.1) (fneg (fmul (fneg a.2) (fneg b.2)))
      rw [fneg_mul_neg]
    · change fneg (fadd (fmul a.1 b.2) (fmul a.2 b.1)) =
             fadd (fmul a.1 (fneg b.2)) (fmul (fneg a.2) b.1)
      rw [fneg_add, fmul_neg, fneg_mul]
  left_inv := fun a => Prod.ext rfl (fneg_neg (K := Q) a.2)
  right_inv := fun a => Prod.ext rfl (fneg_neg (K := Q) a.2)

theorem conjAut_order_two (z : Qi) : conjAut.fn (conjAut.fn z) = z :=
  conjAut.left_inv z

theorem conjAut_nontrivial : conjAut.fn qiI ≠ qiI := by
  intro h
  have h2 : mkQ (-1) 1 (by omega) = mkQ 1 1 (by omega) := (Prod.mk.inj h).2
  have h0 := q_eq_iff.mp h2
  omega

def qiOfNat : Nat → Qi
  | 0 => qiZero
  | k + 1 => qiAdd (qiOfNat k) qiOne

/-- ℚ(i) has characteristic 0 (so ord(σ) = 2 is invertible in ℚ(i)). -/
theorem qi_char_zero (k : Nat) (hk : k ≠ 0) : qiOfNat k ≠ qiZero := by
  have hval : ∀ m : Nat, (qiOfNat m).1 = mkQ (m : Int) 1 (by omega) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change qAdd (qiOfNat m).1 qOne = _
      rw [ih]
      apply mkQ_eq
      change ((m : Int) * 1 + 1 * 1) * 1 = ((m + 1 : Nat) : Int) * (1 * 1)
      omega
  intro h0
  have h1 := (Prod.mk.inj h0).1
  rw [hval k] at h1
  have h2 := q_eq_iff.mp h1
  omega

/-- Concrete Disproof of Lezama (2021) Problem 3 & Artamonov-Lezama-Fajardo (2016) Theorem 5.2
    for A = ℚ(i)[x_1, x_2; σ] (char 0, ord(σ) = 2):
    E ∈ M_2(A) is idempotent, ⟨E⟩ ⊕ A ≅ A², yet ⟨E⟩ is NOT free of any rank r ∈ ℕ. -/
theorem qi_Emat_idempotent :
    mat2Mul (Emat (K := Qi) (σ := conjAut) (n := 2) (Nat.le_refl 2) qiI)
            (Emat (K := Qi) (σ := conjAut) (n := 2) (Nat.le_refl 2) qiI) =
    Emat (K := Qi) (σ := conjAut) (n := 2) (Nat.le_refl 2) qiI :=
  Emat_idempotent (Nat.le_refl 2) conjAut_nontrivial

theorem qi_P_not_free (r : Nat) :
    ¬ ∃ (φ : { v : A Qi conjAut 2 × A Qi conjAut 2 // InP (Nat.le_refl 2) qiI v.1 v.2 } → (Fin r → A Qi conjAut 2))
        (ψ : (Fin r → A Qi conjAut 2) → { v : A Qi conjAut 2 × A Qi conjAut 2 // InP (Nat.le_refl 2) qiI v.1 v.2 }),
        (∀ x, ψ (φ x) = x) ∧
        (∀ y, φ (ψ y) = y) ∧
        (∀ (a : A Qi conjAut 2) (x : { v : A Qi conjAut 2 × A Qi conjAut 2 // InP (Nat.le_refl 2) qiI v.1 v.2 }),
          φ ⟨(SkewPoly.mul a x.1.1, SkewPoly.mul a x.1.2), by
            unfold InP; rw [SkewPoly.mul_assoc, SkewPoly.mul_assoc, ← SkewPoly.left_distrib, x.2, SkewPoly.mul_zero]⟩ =
          fun i => SkewPoly.mul a (φ x i)) ∧
        (∀ (x y : { v : A Qi conjAut 2 × A Qi conjAut 2 // InP (Nat.le_refl 2) qiI v.1 v.2 }),
          φ ⟨(SkewPoly.add x.1.1 y.1.1, SkewPoly.add x.1.2 y.1.2), by
            unfold InP; rw [SkewPoly.right_distrib, SkewPoly.right_distrib, padd_pair2, x.2, y.2, SkewPoly.add_zero]⟩ =
          fun i => SkewPoly.add (φ x i) (φ y i)) ∧
        (∀ (a : A Qi conjAut 2) (y : Fin r → A Qi conjAut 2),
          (ψ (fun i => SkewPoly.mul a (y i))).1 =
          (SkewPoly.mul a (ψ y).1.1, SkewPoly.mul a (ψ y).1.2)) ∧
        (∀ (y z : Fin r → A Qi conjAut 2),
          (ψ (fun i => SkewPoly.add (y i) (z i))).1 =
          (SkewPoly.add (ψ y).1.1 (ψ z).1.1, SkewPoly.add (ψ y).1.2 (ψ z).1.2)) :=
  P_not_free (Nat.le_refl 2) conjAut_nontrivial r

theorem qi_Emat_not_conjugate_to_diag :
    ¬ ∃ (U V : Mat2 (A Qi conjAut 2)) (r : Nat),
        mat2Mul U V = mat2Id ∧
        mat2Mul V U = mat2Id ∧
        mat2Mul (mat2Mul U (Emat (Nat.le_refl 2) qiI)) V = mat2DiagBlock r :=
  Emat_not_conjugate_to_diag (Nat.le_refl 2) conjAut_nontrivial

end ConcreteQi

end SkewPBWDisproof

#print axioms SkewPBWDisproof.P_not_free
#print axioms SkewPBWDisproof.Emat_not_conjugate_to_diag
#print axioms SkewPBWDisproof.qi_P_not_free
#print axioms SkewPBWDisproof.qi_Emat_not_conjugate_to_diag


