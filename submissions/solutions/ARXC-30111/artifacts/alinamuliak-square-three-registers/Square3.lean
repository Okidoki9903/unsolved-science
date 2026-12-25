/-
Three registers suffice for squaring on a Floyd–Knuth addition machine in O(log x) operations.

Model: R. W. Floyd and D. E. Knuth, "Addition machines", SIAM J. Comput. 19 (1990) 329–340.
An addition machine has a finite number of registers holding integers, a finite-state control,
and six operations:
    read x;   x ← y;   x ← x + y;   x ← x − y;   if x ≥ y;   write x.
Here a program is a list of instructions; the position in the list is the control state.
`ifge x y yes no` is the comparison "if x ≥ y", continuing at `yes` or at `no`.
Every other instruction continues at the next position. `halt` is the stop state and is not
counted as an operation.
-/
import Mathlib

namespace AdditionMachine

/-- Instructions of an addition machine with `k` registers. -/
inductive Instr (k : ℕ) where
  | read  (x : Fin k)
  | copy  (x y : Fin k)
  | add   (x y : Fin k)
  | sub   (x y : Fin k)
  | ifge  (x y : Fin k) (yes no : ℕ)
  | write (x : Fin k)
  | halt

/-- Machine configuration: control state, register contents, unread input, output so far. -/
structure Config (k : ℕ) where
  pc  : ℕ
  reg : Fin k → ℤ
  inp : List ℤ
  out : List ℤ

/-- One operation. `none` means: no instruction at `pc`, the stop state, or reading empty input. -/
def step {k : ℕ} (P : List (Instr k)) (c : Config k) : Option (Config k) :=
  match P[c.pc]? with
  | none => none
  | some Instr.halt => none
  | some (Instr.read x) =>
      match c.inp with
      | [] => none
      | v :: rest => some { c with pc := c.pc + 1, reg := Function.update c.reg x v, inp := rest }
  | some (Instr.copy x y) =>
      some { c with pc := c.pc + 1, reg := Function.update c.reg x (c.reg y) }
  | some (Instr.add x y) =>
      some { c with pc := c.pc + 1, reg := Function.update c.reg x (c.reg x + c.reg y) }
  | some (Instr.sub x y) =>
      some { c with pc := c.pc + 1, reg := Function.update c.reg x (c.reg x - c.reg y) }
  | some (Instr.ifge x y yes no) =>
      some { c with pc := if c.reg y ≤ c.reg x then yes else no }
  | some (Instr.write x) =>
      some { c with pc := c.pc + 1, out := c.out ++ [c.reg x] }

/-- `n` operations in a row. -/
def run {k : ℕ} (P : List (Instr k)) : ℕ → Config k → Option (Config k)
  | 0, c => some c
  | n + 1, c => (step P c).bind (run P n)

/-- Started in control state 0 with register contents `r0` and input `inputs`, the program performs
exactly `n` operations, reaches the stop state, has consumed all input and has written `outputs`. -/
def HaltsWith {k : ℕ} (P : List (Instr k)) (r0 : Fin k → ℤ) (inputs : List ℤ) (n : ℕ)
    (outputs : List ℤ) : Prop :=
  ∃ c : Config k, run P n ⟨0, r0, inputs, []⟩ = some c ∧ P[c.pc]? = some Instr.halt ∧
    c.inp = [] ∧ c.out = outputs

/-- The squaring program. Registers: 0 = X, 1 = C, 2 = T. Input: the constant 1, then x. -/
def squareProg : List (Instr 3) :=
  [ Instr.read 1,            --  0  C = 1
    Instr.read 0,            --  1  X = x
    Instr.copy 2 1,          --  2  T = 1
    Instr.sub 2 1,           --  3  T = 0
    Instr.ifge 0 2 7 5,      --  4  x ≥ 0 ?
    Instr.sub 2 0,           --  5  T = −x
    Instr.copy 0 2,          --  6  X = |x|
    Instr.copy 2 1,          --  7  T = 1
    Instr.ifge 0 1 9 13,     --  8  while C ≤ X
    Instr.add 1 1,           --  9      C = 2C
    Instr.add 2 2,           -- 10      T = 2T
    Instr.add 2 2,           -- 11      T = 2T
    Instr.ifge 0 1 9 13,     -- 12
    Instr.sub 2 0,           -- 13  T = M = 4^a − |x|
    Instr.add 0 0,           -- 14  repeat  X = 2X
    Instr.ifge 0 2 16 17,    -- 15          if X ≥ M
    Instr.sub 0 2,           -- 16              X = X − M
    Instr.add 0 0,           -- 17          X = 2X
    Instr.ifge 0 2 19 20,    -- 18          if X ≥ M
    Instr.sub 0 2,           -- 19              X = X − M
    Instr.add 1 1,           -- 20          C = 2C
    Instr.ifge 2 1 14 22,    -- 21  until C > M
    Instr.write 0,           -- 22
    Instr.halt ]             -- 23

theorem run_add {k : ℕ} (P : List (Instr k)) (m n : ℕ) (c : Config k) :
    run P (m + n) c = (run P m c).bind (run P n) := by
  induction m generalizing c with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [run]
    cases step P c with
    | none => simp
    | some c' => simp [ih]

theorem run_trans {k : ℕ} {P : List (Instr k)} {m n : ℕ} {c c' c'' : Config k}
    (h1 : run P m c = some c') (h2 : run P n c' = some c'') : run P (m + n) c = some c'' := by
  rw [run_add, h1]; simpa using h2

/-- Register contents given as three explicit integers: X, C, T. -/
def reg3 (a b c : ℤ) : Fin 3 → ℤ := ![a, b, c]

theorem reg3_upd0 (a b c v : ℤ) : Function.update (reg3 a b c) 0 v = reg3 v b c := by
  funext i; fin_cases i <;> simp [reg3]

theorem reg3_upd1 (a b c v : ℤ) : Function.update (reg3 a b c) 1 v = reg3 a v c := by
  funext i; fin_cases i <;> simp [reg3]

theorem reg3_upd2 (a b c v : ℤ) : Function.update (reg3 a b c) 2 v = reg3 a b v := by
  funext i; fin_cases i <;> simp [reg3]

theorem reg3_0 (a b c : ℤ) : reg3 a b c 0 = a := rfl

theorem reg3_1 (a b c : ℤ) : reg3 a b c 1 = b := rfl

theorem reg3_2 (a b c : ℤ) : reg3 a b c 2 = c := rfl

/-- Positions 0-2: read the constant 1 and `x`, set T = 1. All three registers are overwritten. -/
theorem seg_init (x : ℤ) (r0 : Fin 3 → ℤ) :
    run squareProg 3 ⟨0, r0, [1, x], []⟩ = some ⟨3, reg3 x 1 1, [], []⟩ := by
  have h : Function.update (Function.update (Function.update r0 1 1) 0 x) 2 1 = reg3 x 1 1 := by
    funext i; fin_cases i <;> simp [reg3]
  simp [run, step, squareProg]
  exact h

/-- Positions 3, 4, 7 when `x ≥ 0`. -/
theorem seg_nonneg (x : ℤ) (hx : 0 ≤ x) :
    run squareProg 3 ⟨3, reg3 x 1 1, [], []⟩ = some ⟨8, reg3 x 1 1, [], []⟩ := by
  simp [run, step, squareProg, reg3_upd2, reg3_0, reg3_1, reg3_2, hx]

/-- Positions 3, 4, 5, 6, 7 when `x < 0`. -/
theorem seg_neg (x : ℤ) (hx : x < 0) :
    run squareProg 5 ⟨3, reg3 x 1 1, [], []⟩ = some ⟨8, reg3 (-x) 1 1, [], []⟩ := by
  have hx' : ¬ (0 ≤ x) := not_le.mpr hx
  simp [run, step, squareProg, reg3_upd0, reg3_upd2, reg3_0, reg3_1, reg3_2, hx']

/-- First loop, test succeeds (at position 8 or 12): one full iteration, back at the test. -/
theorem loop1_cont (N C T : ℤ) (pc : ℕ) (hpc : pc = 8 ∨ pc = 12) (h : C ≤ N)
    (inp out : List ℤ) :
    run squareProg 4 ⟨pc, reg3 N C T, inp, out⟩ =
      some ⟨12, reg3 N (C + C) (T + T + (T + T)), inp, out⟩ := by
  rcases hpc with rfl | rfl <;>
    simp [run, step, squareProg, reg3_upd1, reg3_upd2, reg3_0, reg3_1, reg3_2, h]

/-- First loop, test fails (at position 8 or 12): leave the loop. -/
theorem loop1_exit (N C T : ℤ) (pc : ℕ) (hpc : pc = 8 ∨ pc = 12) (h : N < C)
    (inp out : List ℤ) :
    run squareProg 1 ⟨pc, reg3 N C T, inp, out⟩ = some ⟨13, reg3 N C T, inp, out⟩ := by
  have h' : ¬ (C ≤ N) := not_le.mpr h
  rcases hpc with rfl | rfl <;>
    simp [run, step, squareProg, reg3_0, reg3_1, h']

/-- First loop: exactly `j` iterations, `4 * j + 1` operations. -/
theorem loop1 (N : ℤ) (inp out : List ℤ) (j : ℕ) :
    ∀ (C T : ℤ) (pc : ℕ), (pc = 8 ∨ pc = 12) → (∀ i < j, C * 2 ^ i ≤ N) → N < C * 2 ^ j →
      run squareProg (4 * j + 1) ⟨pc, reg3 N C T, inp, out⟩ =
        some ⟨13, reg3 N (C * 2 ^ j) (T * 4 ^ j), inp, out⟩ := by
  induction j with
  | zero =>
    intro C T pc hpc _ h
    simpa using loop1_exit N C T pc hpc (by simpa using h) inp out
  | succ j ih =>
    intro C T pc hpc h1 h2
    have hC : C ≤ N := by simpa using h1 0 (Nat.succ_pos j)
    have e : 4 * (j + 1) + 1 = 4 + (4 * j + 1) := by ring
    have e1 : ∀ i : ℕ, (C + C) * 2 ^ i = C * 2 ^ (i + 1) := fun i => by ring
    have e2 : (T + T + (T + T)) * 4 ^ j = T * 4 ^ (j + 1) := by ring
    have h3 := ih (C + C) (T + T + (T + T)) 12 (Or.inr rfl)
      (fun i hi => by rw [e1]; exact h1 (i + 1) (by omega)) (by rw [e1]; exact h2)
    rw [e1, e2] at h3
    rw [e]
    exact run_trans (loop1_cont N C T pc hpc hC inp out) h3

/-- Position 13: T = T − X. -/
theorem seg13 (X C T : ℤ) (inp out : List ℤ) :
    run squareProg 1 ⟨13, reg3 X C T, inp, out⟩ = some ⟨14, reg3 X C (T - X), inp, out⟩ := by
  simp [run, step, squareProg, reg3_upd2, reg3_0, reg3_2]

/-- Positions 14-16 or 17-19: double X, subtract M once if X ≥ M. -/
theorem half_round (X C M : ℤ) (pc : ℕ) (hpc : pc = 14 ∨ pc = 17) (h0 : 0 ≤ X) (hM : X < M)
    (inp out : List ℤ) :
    ∃ n, n ≤ 3 ∧ run squareProg n ⟨pc, reg3 X C M, inp, out⟩ =
      some ⟨pc + 3, reg3 (2 * X % M) C M, inp, out⟩ := by
  by_cases h : M ≤ X + X
  · refine ⟨3, le_rfl, ?_⟩
    have e : 2 * X % M = X + X - M := by
      rw [Int.emod_eq_sub_self_emod, Int.emod_eq_of_lt (by omega) (by omega)]; ring
    rw [e]
    rcases hpc with rfl | rfl <;>
      simp [run, step, squareProg, reg3_upd0, reg3_0, reg3_2, h]
  · refine ⟨2, by norm_num, ?_⟩
    have e : 2 * X % M = X + X := by
      rw [Int.emod_eq_of_lt (by omega) (by omega)]; ring
    rw [e]
    rcases hpc with rfl | rfl <;>
      simp [run, step, squareProg, reg3_upd0, reg3_0, reg3_2, h]

/-- One round of the second loop (positions 14-21): X becomes 4X mod M, C doubles. -/
theorem round (X C M : ℤ) (h0 : 0 ≤ X) (hM : X < M) (inp out : List ℤ) :
    ∃ n, n ≤ 8 ∧ run squareProg n ⟨14, reg3 X C M, inp, out⟩ =
      some ⟨if C + C ≤ M then 14 else 22, reg3 (4 * X % M) (C + C) M, inp, out⟩ := by
  have hMpos : 0 < M := by omega
  obtain ⟨n1, hn1, h1⟩ := half_round X C M 14 (Or.inl rfl) h0 hM inp out
  obtain ⟨n2, hn2, h2⟩ := half_round (2 * X % M) C M 17 (Or.inr rfl)
    (Int.emod_nonneg _ hMpos.ne') (Int.emod_lt_of_pos _ hMpos) inp out
  have h3 : run squareProg 2 ⟨20, reg3 (2 * (2 * X % M) % M) C M, inp, out⟩ =
      some ⟨if C + C ≤ M then 14 else 22, reg3 (2 * (2 * X % M) % M) (C + C) M, inp, out⟩ := by
    by_cases hc : C + C ≤ M <;> simp [run, step, squareProg, reg3_upd1, reg3_1, reg3_2, hc]
  have e : 2 * (2 * X % M) % M = 4 * X % M := by
    have e' : 2 * (2 * X % M) % M = 2 * (2 * X) % M :=
      Int.ModEq.mul_left 2 (Int.mod_modEq (2 * X) M)
    rw [e']; congr 1; ring
  refine ⟨n1 + n2 + 2, by omega, ?_⟩
  rw [← e]
  exact run_trans (run_trans h1 h2) h3

/-- Second loop: exactly `k + 1` rounds, at most 8 operations each. -/
theorem loop2 (M : ℤ) (inp out : List ℤ) (k : ℕ) :
    ∀ (X C : ℤ), 0 ≤ X → X < M → (∀ i < k, C * 2 ^ (i + 1) ≤ M) → M < C * 2 ^ (k + 1) →
      ∃ n, n ≤ 8 * (k + 1) ∧ run squareProg n ⟨14, reg3 X C M, inp, out⟩ =
        some ⟨22, reg3 (X * 4 ^ (k + 1) % M) (C * 2 ^ (k + 1)) M, inp, out⟩ := by
  induction k with
  | zero =>
    intro X C h0 hM _ h2
    obtain ⟨n, hn, h⟩ := round X C M h0 hM inp out
    have e1 : X * 4 ^ (0 + 1) = 4 * X := by ring
    have e2 : C * 2 ^ (0 + 1) = C + C := by ring
    rw [e2] at h2
    simp only [not_le.mpr h2, ite_false] at h
    refine ⟨n, by omega, ?_⟩
    rw [e1, e2]
    exact h
  | succ k ih =>
    intro X C h0 hM h1 h2
    have hMpos : 0 < M := by omega
    obtain ⟨n, hn, h⟩ := round X C M h0 hM inp out
    have e0 : ∀ i : ℕ, (C + C) * 2 ^ (i + 1) = C * 2 ^ (i + 1 + 1) := fun i => by ring
    have hc : C + C ≤ M := by
      have h10 := h1 0 (Nat.succ_pos k)
      have e2 : C * 2 ^ (0 + 1) = C + C := by ring
      rw [e2] at h10
      exact h10
    simp only [hc, ite_true] at h
    obtain ⟨n', hn', h'⟩ := ih (4 * X % M) (C + C) (Int.emod_nonneg _ hMpos.ne')
      (Int.emod_lt_of_pos _ hMpos)
      (fun i hi => by rw [e0]; exact h1 (i + 1) (by omega)) (by rw [e0]; exact h2)
    have e1 : (4 * X % M) * 4 ^ (k + 1) % M = X * 4 ^ (k + 1 + 1) % M := by
      have e' : (4 * X % M) * 4 ^ (k + 1) % M = (4 * X) * 4 ^ (k + 1) % M :=
        Int.ModEq.mul_right _ (Int.mod_modEq (4 * X) M)
      rw [e']; congr 1; ring
    rw [e1, e0] at h'
    exact ⟨n + n', by omega, run_trans h h'⟩

/-- Position 22: write X. -/
theorem seg22 (X C T : ℤ) (inp out : List ℤ) :
    run squareProg 1 ⟨22, reg3 X C T, inp, out⟩ = some ⟨23, reg3 X C T, inp, out ++ [X]⟩ := by
  simp [run, step, squareProg, reg3_0]

/-- The arithmetic behind the program: with `a` the binary length of `N` and `M = 4^a − N`,
the second loop runs `max a 1` rounds and `N * 4^a ≡ N^2 (mod M)` with `0 ≤ N^2 < M`. -/
theorem arith (N : ℤ) (a : ℕ) (hlt : N < 2 ^ a) (hge : ∀ i < a, (2 : ℤ) ^ i ≤ N) (h0 : 0 ≤ N) :
    N < 4 ^ a - N ∧ (∀ i < a - 1, (2 : ℤ) ^ a * 2 ^ (i + 1) ≤ 4 ^ a - N) ∧
      4 ^ a - N < 2 ^ a * 2 ^ (a - 1 + 1) ∧ N * 4 ^ (a - 1 + 1) % (4 ^ a - N) = N ^ 2 := by
  cases a with
  | zero =>
    have hN : N = 0 := by
      have : N < 1 := by simpa using hlt
      omega
    subst hN
    simp
  | succ b =>
    have hP : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
    have hPN : (2 : ℤ) ^ b ≤ N := hge b (Nat.lt_succ_self b)
    have h2 : (2 : ℤ) ^ (b + 1) = 2 * 2 ^ b := by ring
    have h4 : (4 : ℤ) ^ (b + 1) = 4 * (2 ^ b * 2 ^ b) := by
      have : (4 : ℤ) = 2 * 2 := by norm_num
      rw [this, mul_pow]; ring
    have hpow : ∀ i < b, (2 : ℤ) ^ (i + 1) ≤ 2 ^ b := fun i hi =>
      pow_le_pow_right₀ (by norm_num) (by omega)
    rw [h2] at hlt
    simp only [Nat.add_sub_cancel]
    rw [h4, h2]
    generalize (2 : ℤ) ^ b = P at *
    have hsq : N ^ 2 < 4 * (P * P) - N := by nlinarith
    refine ⟨by nlinarith, ?_, by nlinarith, ?_⟩
    · intro i hi
      have hQ := hpow i hi
      have hPP : P ≤ P * P := by nlinarith
      have hPQ : 2 * P * 2 ^ (i + 1) ≤ 2 * P * P :=
        mul_le_mul_of_nonneg_left hQ (by linarith)
      linarith
    · have e : N * (4 * (P * P)) = N ^ 2 + N * (4 * (P * P) - N) := by ring
      rw [e, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by positivity) hsq

/-- From position 8 with X = N ≥ 0, C = T = 1: the machine writes `N ^ 2` and stops. -/
theorem square_abs (N : ℕ) :
    ∃ (n : ℕ) (r : Fin 3 → ℤ), n ≤ 12 * Nat.size N + 12 ∧
      run squareProg n ⟨8, reg3 N 1 1, [], []⟩ = some ⟨23, r, [], [(N : ℤ) ^ 2]⟩ := by
  have hlt : (N : ℤ) < 2 ^ Nat.size N := by exact_mod_cast Nat.lt_size_self N
  have hge : ∀ i < Nat.size N, (2 : ℤ) ^ i ≤ N := fun i hi => by
    exact_mod_cast Nat.lt_size.mp hi
  obtain ⟨a1, a2, a3, a4⟩ := arith N (Nat.size N) hlt hge (Int.natCast_nonneg N)
  generalize Nat.size N = a at *
  have L1 := loop1 N [] [] a 1 1 8 (Or.inl rfl) (by simpa using hge) (by simpa using hlt)
  rw [one_mul, one_mul] at L1
  have L13 := seg13 N (2 ^ a) (4 ^ a) [] []
  obtain ⟨n, hn, L2⟩ := loop2 (4 ^ a - N) [] [] (a - 1) N (2 ^ a) (Int.natCast_nonneg N) a1 a2 a3
  rw [a4] at L2
  have L22 := seg22 ((N : ℤ) ^ 2) (2 ^ a * 2 ^ (a - 1 + 1)) (4 ^ a - N) [] []
  rw [List.nil_append] at L22
  exact ⟨4 * a + 1 + 1 + n + 1, _, by omega, run_trans (run_trans (run_trans L1 L13) L2) L22⟩

/-- Main theorem. For every integer `x` and every initial register contents, the three-register
program `squareProg`, given the inputs 1 and `x`, writes `x ^ 2` and stops after at most
`12 * (number of binary digits of |x|) + 20` operations. -/
theorem square_three_registers (x : ℤ) (r0 : Fin 3 → ℤ) :
    ∃ n : ℕ, n ≤ 12 * Nat.size x.natAbs + 20 ∧ HaltsWith squareProg r0 [1, x] n [x ^ 2] := by
  obtain ⟨n, r, hn, h⟩ := square_abs x.natAbs
  rw [Int.natAbs_sq] at h
  rcases le_or_gt 0 x with hx | hx
  · rw [Int.natAbs_of_nonneg hx] at h
    refine ⟨3 + 3 + n, by omega, ?_⟩
    unfold HaltsWith
    exact ⟨_, run_trans (run_trans (seg_init x r0) (seg_nonneg x hx)) h, rfl, rfl, rfl⟩
  · rw [Int.ofNat_natAbs_of_nonpos hx.le] at h
    refine ⟨3 + 5 + n, by omega, ?_⟩
    unfold HaltsWith
    exact ⟨_, run_trans (run_trans (seg_init x r0) (seg_neg x hx)) h, rfl, rfl, rfl⟩

end AdditionMachine
