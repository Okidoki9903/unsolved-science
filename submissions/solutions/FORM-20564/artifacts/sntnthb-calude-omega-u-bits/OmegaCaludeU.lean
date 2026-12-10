/-!
# Exact Initial Bits of the Halting Probability Ω_U of Calude & Calude's Universal Register Machine U

Self-contained, `Init`-only Lean 4 (`v4.36.0`) formalization resolving Open Problem 4
(Dinneen [16]) of:

  Cristian S. Calude and Elena Calude,
  "Algorithmic Complexity of Mathematical Problems: An Overview of Results and Open Problems",
  CDMTCS Research Report 410 (2011/2012) / International Journal of Unconventional Computing
  9 (2013), 327–343 (FORM-20564).

The universal prefix-free binary register machine U is defined verbatim from Sections 4–5 of
CDMTCS-410 and Sections 2–3 of Calude & Calude, "Evaluating the Complexity of Mathematical
Problems. Part 2", Complex Systems 18-4 (2010), 387–401 (CDMTCS-369).
-/

namespace OmegaCaludeU

/-! ## Section 1: Exact Non-Negative Rational Arithmetic (`Q`) -/

/-- Exact non-negative rational numbers represented as `num / den` with `0 < den`. -/
structure Q where
  num : Nat
  den : Nat
  hden : 0 < den

namespace Q

def zero : Q := ⟨0, 1, Nat.zero_lt_one⟩
def one : Q := ⟨1, 1, Nat.zero_lt_one⟩

def ofNat (n : Nat) : Q := ⟨n, 1, Nat.zero_lt_one⟩

def mkPos (n d : Nat) (h : 0 < d := by decide) : Q := ⟨n, d, h⟩

def invPow2 (k : Nat) : Q := ⟨1, 2 ^ k, Nat.two_pow_pos k⟩

def add (a b : Q) : Q :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

instance : Add Q := ⟨Q.add⟩
instance : Mul Q := ⟨Q.mul⟩
instance : OfNat Q n := ⟨Q.ofNat n⟩

def eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
def le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : Q) : Prop := a.num * b.den < b.num * a.den

infix:50 " ≈q " => Q.eqv
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

instance (a b : Q) : Decidable (a ≈q b) := inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))
instance (a b : Q) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))
instance (a b : Q) : Decidable (a < b) := inferInstanceAs (Decidable (a.num * b.den < b.num * a.den))

theorem le_refl (a : Q) : a ≤ a := Nat.le_refl _

theorem le_trans {a b c : Q} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  change a.num * b.den ≤ b.num * a.den at h1
  change b.num * c.den ≤ c.num * b.den at h2
  change a.num * c.den ≤ c.num * a.den
  have hmul : a.num * c.den * b.den ≤ c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by
            rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
      _ = (b.num * c.den) * a.den := by
            rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
      _ ≤ (c.num * b.den) * a.den := Nat.mul_le_mul_right a.den h2
      _ = c.num * a.den * b.den := by
            rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hmul b.hden

theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  change a.num * b.den ≤ b.num * a.den at h1
  change b.num * c.den < c.num * b.den at h2
  change a.num * c.den < c.num * a.den
  have hmul : a.num * c.den * b.den < c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by
            rw [Nat.mul_assoc, Nat.mul_comm c.den b.den, ← Nat.mul_assoc]
      _ ≤ (b.num * a.den) * c.den := Nat.mul_le_mul_right c.den h1
      _ = (b.num * c.den) * a.den := by
            rw [Nat.mul_assoc, Nat.mul_comm a.den c.den, ← Nat.mul_assoc]
      _ < (c.num * b.den) * a.den := Nat.mul_lt_mul_of_pos_right h2 a.hden
      _ = c.num * a.den * b.den := by
            rw [Nat.mul_assoc, Nat.mul_comm b.den a.den, ← Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_right hmul

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  change a.num * b.den ≤ b.num * a.den at h1
  change c.num * d.den ≤ d.num * c.den at h2
  change (a.num * c.den + c.num * a.den) * (b.den * d.den) ≤
         (b.num * d.den + d.num * b.den) * (a.den * c.den)
  have t1 : a.num * c.den * (b.den * d.den) ≤ b.num * d.den * (a.den * c.den) := by
    calc a.num * c.den * (b.den * d.den)
        = (a.num * b.den) * (c.den * d.den) := by
            rw [Nat.mul_assoc, Nat.mul_left_comm c.den b.den d.den, ← Nat.mul_assoc]
      _ ≤ (b.num * a.den) * (c.den * d.den) := Nat.mul_le_mul_right _ h1
      _ = b.num * d.den * (a.den * c.den) := by
            rw [Nat.mul_assoc, Nat.mul_comm c.den d.den, Nat.mul_left_comm a.den d.den c.den,
                ← Nat.mul_assoc, Nat.mul_assoc b.num d.den]
  have t2 : c.num * a.den * (b.den * d.den) ≤ d.num * b.den * (a.den * c.den) := by
    calc c.num * a.den * (b.den * d.den)
        = (c.num * d.den) * (a.den * b.den) := by
            rw [Nat.mul_assoc, Nat.mul_comm b.den d.den, Nat.mul_left_comm a.den d.den b.den,
                ← Nat.mul_assoc]
      _ ≤ (d.num * c.den) * (a.den * b.den) := Nat.mul_le_mul_right _ h2
      _ = d.num * b.den * (a.den * c.den) := by
            rw [Nat.mul_assoc, Nat.mul_comm a.den b.den, Nat.mul_left_comm c.den b.den a.den,
                ← Nat.mul_assoc, Nat.mul_comm c.den a.den, Nat.mul_assoc d.num b.den]
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add t1 t2

theorem mul_le_mul {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d := by
  change a.num * b.den ≤ b.num * a.den at h1
  change c.num * d.den ≤ d.num * c.den at h2
  change (a.num * c.num) * (b.den * d.den) ≤ (b.num * d.num) * (a.den * c.den)
  calc (a.num * c.num) * (b.den * d.den)
      = (a.num * b.den) * (c.num * d.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm c.num b.den d.den, ← Nat.mul_assoc]
    _ ≤ (b.num * a.den) * (d.num * c.den) := Nat.mul_le_mul h1 h2
    _ = (b.num * d.num) * (a.den * c.den) := by
          rw [Nat.mul_assoc, Nat.mul_left_comm a.den d.num c.den, ← Nat.mul_assoc]

theorem add_comm_eqv (a b : Q) : a + b ≈q b + a := by
  change (a.num * b.den + b.num * a.den) * (b.den * a.den) =
         (b.num * a.den + a.num * b.den) * (a.den * b.den)
  rw [Nat.add_comm (a.num * b.den), Nat.mul_comm b.den a.den]

theorem le_of_eqv {a b : Q} (h : a ≈q b) : a ≤ b := Nat.le_of_eq h

theorem invPow2_add (m n : Nat) : invPow2 (m + n) ≈q invPow2 m * invPow2 n := by
  change 1 * (2 ^ m * 2 ^ n) = (1 * 1) * 2 ^ (m + n)
  simp [Nat.pow_add]

def listSum (xs : List Q) : Q :=
  xs.foldl (· + ·) 0

end Q

/-! ## Section 2: Exact Syntax, Binary Encoding, and Semantics of Universal Machine `U` -/

/-- Structural-recursion helper returning `(k, offset)` with `k ≥ 1` and `offset < 2^k`
    such that `n = (2^k - 2) + offset`. -/
def payloadAux : Nat → Nat → Nat → Nat × Nat
  | 0, _, k => (k, 0)
  | fuel + 1, n, k =>
      if n < 2 ^ k then (k, n)
      else payloadAux fuel (n - 2 ^ k) (k + 1)

def payloadLen (n : Nat) : Nat := (payloadAux (n + 1) n 1).1
def payloadOffset (n : Nat) : Nat := (payloadAux (n + 1) n 1).2

theorem payloadAux_fst_ge (fuel n k : Nat) : k ≤ (payloadAux fuel n k).1 := by
  induction fuel generalizing n k with
  | zero => exact Nat.le_refl k
  | succ f ih =>
    unfold payloadAux
    split
    · exact Nat.le_refl k
    · exact Nat.le_trans (Nat.le_succ k) (ih (n - 2 ^ k) (k + 1))

theorem payloadLen_pos (n : Nat) : 0 < payloadLen n :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (payloadAux_fst_ge (n + 1) n 1)

theorem payloadAux_spec :
    ∀ (fuel n k : Nat), n < fuel →
      let p := payloadAux fuel n k
      p.2 < 2 ^ p.1 ∧ n + 2 ^ k = 2 ^ p.1 + p.2
  | 0, _, _, h => by omega
  | fuel + 1, n, k, h => by
      unfold payloadAux
      split
      · rename_i hlt
        exact ⟨hlt, by simp [Nat.add_comm]⟩
      · rename_i hge
        have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
        have hlt' : n - 2 ^ k < fuel := by omega
        have ih := payloadAux_spec fuel (n - 2 ^ k) (k + 1) hlt'
        refine ⟨ih.1, ?_⟩
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
          rw [Nat.pow_succ, Nat.mul_two]
        omega

theorem payload_spec (n : Nat) :
    payloadOffset n < 2 ^ payloadLen n ∧ n + 2 = 2 ^ payloadLen n + payloadOffset n :=
  payloadAux_spec (n + 1) n 1 (Nat.lt_succ_self n)

/-- Fixed-width `k`-bit big-endian binary representation of `m`. -/
def toBitsBE : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, m => toBitsBE k (m / 2) ++ [m % 2 == 1]

theorem toBitsBE_length (k m : Nat) : (toBitsBE k m).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [toBitsBE, ih]

theorem toBitsBE_inj :
    ∀ {k m1 m2 : Nat}, m1 < 2 ^ k → m2 < 2 ^ k → toBitsBE k m1 = toBitsBE k m2 → m1 = m2
  | 0, m1, m2, h1, h2, _ => by omega
  | k + 1, m1, m2, h1, h2, heq => by
      simp only [toBitsBE] at heq
      have hlen : (toBitsBE k (m1 / 2)).length = (toBitsBE k (m2 / 2)).length := by
        rw [toBitsBE_length, toBitsBE_length]
      have ⟨hpre, hsuf⟩ := List.append_inj heq hlen
      have hdiv : m1 / 2 = m2 / 2 := by
        apply toBitsBE_inj (k := k)
        · rw [Nat.pow_succ] at h1; omega
        · rw [Nat.pow_succ] at h2; omega
        · exact hpre
      have hmod : m1 % 2 = m2 % 2 := by
        simp only [List.cons.injEq, and_true] at hsuf
        have h1lt : m1 % 2 < 2 := Nat.mod_lt m1 (by decide)
        have h2lt : m2 % 2 < 2 := Nat.mod_lt m2 (by decide)
        cases hm1 : m1 % 2 with
        | zero =>
            cases hm2 : m2 % 2 with
            | zero => rfl
            | succ b =>
                have : b = 0 := by omega
                subst this; simp [hm1, hm2] at hsuf
        | succ a =>
            have : a = 0 := by omega
            subst this
            cases hm2 : m2 % 2 with
            | zero => simp [hm1, hm2] at hsuf
            | succ b =>
                have : b = 0 := by omega
                subst this; rfl
      omega

/-- `code1 r` encodes register `R_{r+1}` as `0^k 1 x` (Table 2 of CDMTCS-410 / CDMTCS-369). -/
def code1 (r : Nat) : List Bool :=
  let k := payloadLen r
  List.replicate k false ++ [true] ++ toBitsBE k (payloadOffset r)

/-- `code2 n` encodes non-negative integer `n` as `1^k 0 x` (Table 3 of CDMTCS-410 / CDMTCS-369). -/
def code2 (n : Nat) : List Bool :=
  let k := payloadLen n
  List.replicate k true ++ [false] ++ toBitsBE k (payloadOffset n)

-- Exact bit-for-bit verification against Tables 2 & 3 of CDMTCS-410 / CDMTCS-369:
theorem code1_R1 : code1 0 = [false, true, false] := rfl
theorem code1_R2 : code1 1 = [false, true, true] := rfl
theorem code1_R3 : code1 2 = [false, false, true, false, false] := rfl
theorem code1_R6 : code1 5 = [false, false, true, true, true] := rfl
theorem code1_R7 : code1 6 = [false, false, false, true, false, false, false] := rfl
theorem code1_R14 : code1 13 = [false, false, false, true, true, true, true] := rfl
theorem code1_R15 : code1 14 = [false, false, false, false, true, false, false, false, false] := rfl

theorem code2_0 : code2 0 = [true, false, false] := rfl
theorem code2_1 : code2 1 = [true, false, true] := rfl
theorem code2_2 : code2 2 = [true, true, false, false, false] := rfl
theorem code2_5 : code2 5 = [true, true, false, true, true] := rfl
theorem code2_6 : code2 6 = [true, true, true, false, false, false, false] := rfl
theorem code2_13 : code2 13 = [true, true, true, false, true, true, true] := rfl
theorem code2_14 : code2 14 = [true, true, true, true, false, false, false, false, false] := rfl

/-- Operand of a register machine instruction: either a register `R_{r+1}` or an integer literal `n`. -/
inductive Arg where
  | reg (r : Nat)
  | lit (n : Nat)
  deriving DecidableEq, Repr

def encodeArg : Arg → List Bool
  | .reg r => code1 r
  | .lit n => code2 n

/-- Non-halt instructions of Calude & Calude's universal register machine `U`. -/
inductive Instr where
  | set (r1 : Nat) (a2 : Arg)         -- `& R1, R2`  (opcode `01`)
  | add (r1 : Nat) (a2 : Arg)         -- `+ R1, R2`  (opcode `111`)
  | read (r1 : Nat)                   -- `! R1`      (opcode `110`)
  | jeq (r1 : Nat) (a2 a3 : Arg)      -- `= R1,R2,R3` (opcode `00`)
  deriving DecidableEq, Repr

def encodeInstr : Instr → List Bool
  | .set r1 a2     => [false, true] ++ code1 r1 ++ encodeArg a2
  | .add r1 a2     => [true, true, true] ++ code1 r1 ++ encodeArg a2
  | .read r1       => [true, true, false] ++ code1 r1
  | .jeq r1 a2 a3  => [false, false] ++ code1 r1 ++ encodeArg a2 ++ encodeArg a3

/-- A register machine program is a finite list of non-halt instructions followed by `%` (`100`). -/
abbrev Prog := List Instr

def haltCode : List Bool := [true, false, false]

def encodeProg (p : Prog) : List Bool :=
  (p.flatMap encodeInstr) ++ haltCode

-- Exact verification of shortest programs from CDMTCS-369 p. 7 & CDMTCS-410 p. 7:
theorem shortest_halt_code : encodeProg [] = [true, false, false] := rfl
theorem shortest_set0_code :
    encodeProg [.set 0 (.lit 0)] =
      [false, true, false, true, false, true, false, false, true, false, false] := rfl
theorem shortest_setR2_code :
    encodeProg [.set 0 (.reg 1)] =
      [false, true, false, true, false, false, true, true, true, false, false] := rfl
theorem shortest_loop_code :
    encodeProg [.jeq 0 (.reg 0) (.lit 0)] =
      [false, false, false, true, false, false, true, false, true, false, false, true, false, false] := rfl

/-! ### Operational Semantics of `U` -/

abbrev Regs := Nat → Nat

def Regs.init : Regs := fun _ => 0

def Regs.update (regs : Regs) (r v : Nat) : Regs :=
  fun r' => if r' = r then v else regs r'

def evalArg (regs : Regs) : Arg → Nat
  | .reg r => regs r
  | .lit n => n

inductive ExecOutcome where
  | running (pc : Nat) (regs : Regs) (data : List Bool)
  | haltOk
  | errUnderRead
  | errOverRead
  | errIllegalBranch

/-- Single execution step of program `p`. Instruction `p.length` is `%`. -/
def step (p : Prog) (pc : Nat) (regs : Regs) (data : List Bool) : ExecOutcome :=
  if h : pc < p.length then
    match p[pc] with
    | .set r1 a2 =>
        .running (pc + 1) (regs.update r1 (evalArg regs a2)) data
    | .add r1 a2 =>
        .running (pc + 1) (regs.update r1 (regs r1 + evalArg regs a2)) data
    | .read r1 =>
        match data with
        | [] => .errOverRead
        | b :: rest => .running (pc + 1) (regs.update r1 (if b then 1 else 0)) rest
    | .jeq r1 a2 a3 =>
        if regs r1 = evalArg regs a2 then
          let target := evalArg regs a3
          if target ≤ p.length then .running target regs data
          else .errIllegalBranch
        else
          .running (pc + 1) regs data
  else if pc = p.length then
    match data with
    | [] => .haltOk
    | _ :: _ => .errUnderRead
  else
    .errIllegalBranch

/-- Execute `p` for at most `fuel` steps starting from `(pc, regs, data)`. -/
def runFuel (p : Prog) : Nat → Nat → Regs → List Bool → Bool
  | 0, _, _, _ => false
  | fuel + 1, pc, regs, data =>
      match step p pc regs data with
      | .haltOk => true
      | .running pc' regs' data' => runFuel p fuel pc' regs' data'
      | _ => false

/-- `HaltsOn p d` holds iff `U(encodeProg p ++ d)` successfully halts (no errors, all data read). -/
def HaltsOn (p : Prog) (d : List Bool) : Prop :=
  ∃ fuel : Nat, runFuel p fuel 0 Regs.init d = true

/-! ### Prefix-Free Theorems for `code1`, `code2`, `encodeArg`, `encodeInstr`, `encodeProg`, `dom(U)` -/

theorem code1_head (r : Nat) : ∃ rest, code1 r = false :: rest := by
  have hk : 0 < payloadLen r := payloadLen_pos r
  cases h : payloadLen r with
  | zero => omega
  | succ k =>
    refine ⟨List.replicate k false ++ [true] ++ toBitsBE (k + 1) (payloadOffset r), ?_⟩
    simp [code1, h, List.replicate]

theorem code2_head (n : Nat) : ∃ rest, code2 n = true :: rest := by
  have hk : 0 < payloadLen n := payloadLen_pos n
  cases h : payloadLen n with
  | zero => omega
  | succ k =>
    refine ⟨List.replicate k true ++ [false] ++ toBitsBE (k + 1) (payloadOffset n), ?_⟩
    simp [code2, h, List.replicate]

theorem unary_sep_unique {b : Bool} :
    ∀ {k1 k2 : Nat} {t1 t2 : List Bool},
      List.replicate k1 b ++ ((!b) :: t1) = List.replicate k2 b ++ ((!b) :: t2) →
      k1 = k2 ∧ t1 = t2
  | 0, 0, _, _, h => by simp at h; exact ⟨rfl, h⟩
  | 0, k2 + 1, _, _, h => by
      simp only [List.replicate, List.nil_append, List.cons_append, List.cons.injEq] at h
      cases b <;> simp at h
  | k1 + 1, 0, _, _, h => by
      simp only [List.replicate, List.nil_append, List.cons_append, List.cons.injEq] at h
      cases b <;> simp at h
  | k1 + 1, k2 + 1, t1, t2, h => by
      simp only [List.replicate, List.cons_append, List.cons.injEq] at h
      have ⟨hk, ht⟩ := unary_sep_unique h.2
      exact ⟨congrArg Nat.succ hk, ht⟩

theorem code1_prefix_free {r1 r2 : Nat} {s1 s2 : List Bool}
    (h : code1 r1 ++ s1 = code1 r2 ++ s2) : r1 = r2 ∧ s1 = s2 := by
  unfold code1 at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  have ⟨hk, htail⟩ := unary_sep_unique (b := false) h
  have hlen : (toBitsBE (payloadLen r1) (payloadOffset r1)).length =
              (toBitsBE (payloadLen r2) (payloadOffset r2)).length := by
    rw [toBitsBE_length, toBitsBE_length, hk]
  have ⟨hbits, hs⟩ := List.append_inj htail hlen
  have hspec1 := payload_spec r1
  have hspec2 := payload_spec r2
  rw [hk] at hbits hspec1
  have hoff : payloadOffset r1 = payloadOffset r2 :=
    toBitsBE_inj hspec1.1 hspec2.1 hbits
  exact ⟨by omega, hs⟩

theorem code2_prefix_free {n1 n2 : Nat} {s1 s2 : List Bool}
    (h : code2 n1 ++ s1 = code2 n2 ++ s2) : n1 = n2 ∧ s1 = s2 := by
  unfold code2 at h
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h
  have ⟨hk, htail⟩ := unary_sep_unique (b := true) h
  have hlen : (toBitsBE (payloadLen n1) (payloadOffset n1)).length =
              (toBitsBE (payloadLen n2) (payloadOffset n2)).length := by
    rw [toBitsBE_length, toBitsBE_length, hk]
  have ⟨hbits, hs⟩ := List.append_inj htail hlen
  have hspec1 := payload_spec n1
  have hspec2 := payload_spec n2
  rw [hk] at hbits hspec1
  have hoff : payloadOffset n1 = payloadOffset n2 :=
    toBitsBE_inj hspec1.1 hspec2.1 hbits
  exact ⟨by omega, hs⟩

theorem encodeArg_prefix_free {a1 a2 : Arg} {s1 s2 : List Bool}
    (h : encodeArg a1 ++ s1 = encodeArg a2 ++ s2) : a1 = a2 ∧ s1 = s2 := by
  cases a1 with
  | reg r1 =>
      cases a2 with
      | reg r2 => have ⟨hr, hs⟩ := code1_prefix_free h; exact ⟨congrArg Arg.reg hr, hs⟩
      | lit n2 =>
          obtain ⟨t1, ht1⟩ := code1_head r1
          obtain ⟨t2, ht2⟩ := code2_head n2
          simp [encodeArg, ht1, ht2] at h
  | lit n1 =>
      cases a2 with
      | reg r2 =>
          obtain ⟨t1, ht1⟩ := code2_head n1
          obtain ⟨t2, ht2⟩ := code1_head r2
          simp [encodeArg, ht1, ht2] at h
      | lit n2 => have ⟨hn, hs⟩ := code2_prefix_free h; exact ⟨congrArg Arg.lit hn, hs⟩

theorem encodeInstr_prefix_free {i1 i2 : Instr} {s1 s2 : List Bool}
    (h : encodeInstr i1 ++ s1 = encodeInstr i2 ++ s2) : i1 = i2 ∧ s1 = s2 := by
  cases i1 <;> cases i2 <;> simp only [encodeInstr, List.append_assoc, List.cons_append,
    List.nil_append, List.cons.injEq] at h
  · have ⟨h1, h2⟩ := code1_prefix_free h.2.2
    have ⟨h3, h4⟩ := encodeArg_prefix_free h2
    exact ⟨by rw [h1, h3], h4⟩
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.2.1 (by decide)
  · exact absurd h.1 (by decide)
  · have ⟨h1, h2⟩ := code1_prefix_free h.2.2.2
    have ⟨h3, h4⟩ := encodeArg_prefix_free h2
    exact ⟨by rw [h1, h3], h4⟩
  · exact absurd h.2.2.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.2.2.1 (by decide)
  · have ⟨h1, h2⟩ := code1_prefix_free h.2.2.2
    exact ⟨by rw [h1], h2⟩
  · exact absurd h.1 (by decide)
  · exact absurd h.2.1 (by decide)
  · exact absurd h.1 (by decide)
  · exact absurd h.1 (by decide)
  · have ⟨h1, h2⟩ := code1_prefix_free h.2.2
    have ⟨h3, h4⟩ := encodeArg_prefix_free h2
    have ⟨h5, h6⟩ := encodeArg_prefix_free h4
    exact ⟨by rw [h1, h3, h5], h6⟩

theorem encodeInstr_ne_halt (i : Instr) (s1 s2 : List Bool) :
    encodeInstr i ++ s1 ≠ haltCode ++ s2 := by
  cases i <;> simp [encodeInstr, haltCode]

theorem encodeProg_prefix_free :
    ∀ {p1 p2 : Prog} {d1 d2 : List Bool},
      encodeProg p1 ++ d1 = encodeProg p2 ++ d2 → p1 = p2 ∧ d1 = d2
  | [], [], d1, d2, h => by
      simp [encodeProg, haltCode] at h
      exact ⟨rfl, h⟩
  | [], i2 :: p2, d1, d2, h => by
      simp only [encodeProg, List.flatMap_nil, List.nil_append, List.flatMap_cons,
                 List.append_assoc] at h
      exact absurd h.symm (encodeInstr_ne_halt i2 _ _)
  | i1 :: p1, [], d1, d2, h => by
      simp only [encodeProg, List.flatMap_nil, List.nil_append, List.flatMap_cons,
                 List.append_assoc] at h
      exact absurd h (encodeInstr_ne_halt i1 _ _)
  | i1 :: p1, i2 :: p2, d1, d2, h => by
      simp only [encodeProg, List.flatMap_cons, List.append_assoc] at h
      have ⟨hi, hrest⟩ := encodeInstr_prefix_free h
      have ⟨hp, hd⟩ := encodeProg_prefix_free (p1 := p1) (p2 := p2) (d1 := d1) (d2 := d2) (by
        simpa [encodeProg, List.append_assoc] using hrest)
      exact ⟨by rw [hi, hp], hd⟩

/-- Appending extra unread data `w ≠ []` to a halting run causes an under-read error (never halts). -/
theorem runFuel_append_nonempty (p : Prog) :
    ∀ (f1 f2 pc : Nat) (regs : Regs) (d w : List Bool),
      w ≠ [] →
      runFuel p f1 pc regs d = true →
      runFuel p f2 pc regs (d ++ w) = false
  | 0, _, _, _, _, _, _, h1 => by simp [runFuel] at h1
  | _, 0, _, _, _, _, _, _ => rfl
  | f1 + 1, f2 + 1, pc, regs, d, w, hw, h1 => by
      simp only [runFuel] at h1 ⊢
      by_cases hlt : pc < p.length
      · simp only [step, hlt, ↓reduceDIte] at h1 ⊢
        cases hp : p[pc] with
        | set r1 a2 =>
            simp only [hp] at h1 ⊢
            exact runFuel_append_nonempty p f1 f2 (pc + 1) _ d w hw h1
        | add r1 a2 =>
            simp only [hp] at h1 ⊢
            exact runFuel_append_nonempty p f1 f2 (pc + 1) _ d w hw h1
        | read r1 =>
            simp only [hp] at h1 ⊢
            cases d with
            | nil => simp at h1
            | cons b rest =>
                simp only [List.cons_append] at h1 ⊢
                exact runFuel_append_nonempty p f1 f2 (pc + 1) _ rest w hw h1
        | jeq r1 a2 a3 =>
            simp only [hp] at h1 ⊢
            by_cases heq : regs r1 = evalArg regs a2
            · simp only [heq, ↓reduceIte] at h1 ⊢
              by_cases hle : evalArg regs a3 ≤ p.length
              · simp only [hle, ↓reduceIte] at h1 ⊢
                exact runFuel_append_nonempty p f1 f2 _ regs d w hw h1
              · simp only [hle, ↓reduceIte] at h1
                exact absurd h1 (by decide)
            · simp only [heq, ↓reduceIte] at h1 ⊢
              exact runFuel_append_nonempty p f1 f2 (pc + 1) regs d w hw h1
      · simp only [step, hlt, ↓reduceDIte] at h1 ⊢
        by_cases heq : pc = p.length
        · simp only [heq, ↓reduceIte] at h1 ⊢
          cases d with
          | nil =>
              cases w with
              | nil => exact absurd rfl hw
              | cons b rest => rfl
          | cons _ _ => simp at h1
        · simp only [heq, ↓reduceIte] at h1
          simp at h1

theorem haltsOn_data_prefix_free {p : Prog} {d1 d2 w : List Bool}
    (h1 : HaltsOn p d1) (h2 : HaltsOn p d2) (hpre : d1 ++ w = d2) : d1 = d2 := by
  cases w with
  | nil => simpa using hpre
  | cons b rest =>
      obtain ⟨f1, hf1⟩ := h1
      obtain ⟨f2, hf2⟩ := h2
      rw [← hpre] at hf2
      have hfalse := runFuel_append_nonempty p f1 f2 0 Regs.init d1 (b :: rest) (by simp) hf1
      rw [hfalse] at hf2
      exact absurd hf2 (by decide)

/-- The halting domain of `U` is strictly prefix-free! -/
theorem domU_prefix_free {p1 p2 : Prog} {d1 d2 w : List Bool}
    (h1 : HaltsOn p1 d1) (h2 : HaltsOn p2 d2)
    (hpre : (encodeProg p1 ++ d1) ++ w = encodeProg p2 ++ d2) : p1 = p2 ∧ d1 = d2 := by
  rw [List.append_assoc] at hpre
  have ⟨hp, hd⟩ := encodeProg_prefix_free hpre
  subst hp
  exact ⟨rfl, haltsOn_data_prefix_free h1 h2 hd⟩


/-! ## Section 3: Kraft Sum Theory & Exact Syntactic Measure of `U` -/

namespace Q

theorem eqv_refl (a : Q) : a ≈q a := rfl
theorem eqv_symm {a b : Q} (h : a ≈q b) : b ≈q a := h.symm
theorem eqv_trans {a b c : Q} (h1 : a ≈q b) (h2 : b ≈q c) : a ≈q c := by
  have hle1 := le_trans (le_of_eqv h1) (le_of_eqv h2)
  have hle2 := le_trans (le_of_eqv h2.symm) (le_of_eqv h1.symm)
  exact Nat.le_antisymm hle1 hle2

theorem add_zero_eqv (a : Q) : a + 0 ≈q a := by
  change (a.num * 1 + 0 * a.den) * a.den = a.num * (a.den * 1)
  simp [Nat.mul_comm]

theorem zero_add_eqv (a : Q) : 0 + a ≈q a :=
  eqv_trans (add_comm_eqv 0 a) (add_zero_eqv a)

theorem add_assoc_eqv (a b c : Q) : (a + b) + c ≈q a + (b + c) := by
  change ((a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den)) *
           (a.den * (b.den * c.den)) =
         (a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den) *
           (a.den * b.den * c.den)
  have h1 : (a.num * b.den + b.num * a.den) * c.den + c.num * (a.den * b.den) =
            a.num * (b.den * c.den) + (b.num * c.den + c.num * b.den) * a.den := by
    rw [Nat.add_mul, Nat.add_mul, Nat.add_assoc]
    congr 1
    · ac_rfl
    · congr 1 <;> ac_rfl
  rw [h1, Nat.mul_assoc a.den b.den c.den]

theorem mul_add_eqv (a b c : Q) : a * (b + c) ≈q a * b + a * c := by
  change (a.num * (b.num * c.den + c.num * b.den)) * ((a.den * b.den) * (a.den * c.den)) =
         ((a.num * b.num) * (a.den * c.den) + (a.num * c.num) * (a.den * b.den)) *
           (a.den * (b.den * c.den))
  rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  congr 1 <;> ac_rfl

theorem mul_zero_eqv (a : Q) : a * 0 ≈q 0 := by
  change (a.num * 0) * 1 = 0 * (a.den * 1)
  simp

theorem mul_one_eqv (a : Q) : a * 1 ≈q a := by
  change (a.num * 1) * a.den = a.num * (a.den * 1)
  simp

theorem one_mul_eqv (a : Q) : 1 * a ≈q a := by
  change (1 * a.num) * a.den = a.num * (1 * a.den)
  simp [Nat.mul_comm]

theorem mul_assoc_eqv (a b c : Q) : (a * b) * c ≈q a * (b * c) := by
  change (a.num * b.num * c.num) * (a.den * (b.den * c.den)) =
         (a.num * (b.num * c.num)) * (a.den * b.den * c.den)
  ac_rfl

theorem mul_comm_eqv (a b : Q) : a * b ≈q b * a := by
  change (a.num * b.num) * (b.den * a.den) = (b.num * a.num) * (a.den * b.den)
  ac_rfl

theorem le_congr {a b c d : Q} (h1 : a ≈q c) (h2 : b ≈q d) (hle : a ≤ b) : c ≤ d :=
  le_trans (le_of_eqv h1.symm) (le_trans hle (le_of_eqv h2))

theorem zero_le (a : Q) : (0 : Q) ≤ a := by
  change 0 * a.den ≤ a.num * 1
  simp

/-- Recursive list sum (easier for induction than `foldl`). -/
def sum : List Q → Q
  | [] => 0
  | x :: xs => x + sum xs

theorem sum_append (xs ys : List Q) : sum (xs ++ ys) ≈q sum xs + sum ys := by
  induction xs with
  | nil => exact (zero_add_eqv _).symm
  | cons x xs ih =>
      simp only [List.cons_append, sum]
      exact eqv_trans (add_le_add_eqv (eqv_refl x) ih) (add_assoc_eqv x (sum xs) (sum ys)).symm
where
  add_le_add_eqv {a b c d : Q} (h1 : a ≈q b) (h2 : c ≈q d) : a + c ≈q b + d :=
    Nat.le_antisymm (add_le_add (le_of_eqv h1) (le_of_eqv h2))
                    (add_le_add (le_of_eqv h1.symm) (le_of_eqv h2.symm))

theorem mul_eqv_congr {a b c d : Q} (h1 : a ≈q b) (h2 : c ≈q d) : a * c ≈q b * d :=
  Nat.le_antisymm (mul_le_mul (le_of_eqv h1) (le_of_eqv h2))
                  (mul_le_mul (le_of_eqv h1.symm) (le_of_eqv h2.symm))

theorem add_eqv_congr {a b c d : Q} (h1 : a ≈q b) (h2 : c ≈q d) : a + c ≈q b + d :=
  Nat.le_antisymm (add_le_add (le_of_eqv h1) (le_of_eqv h2))
                  (add_le_add (le_of_eqv h1.symm) (le_of_eqv h2.symm))

theorem sum_map_mul_left {α : Type} (c : Q) (f : α → Q) (xs : List α) :
    sum (xs.map (fun x => c * f x)) ≈q c * sum (xs.map f) := by
  induction xs with
  | nil => exact (mul_zero_eqv c).symm
  | cons x xs ih =>
      simp only [List.map_cons, sum]
      exact eqv_trans (add_eqv_congr (eqv_refl _) ih) (mul_add_eqv c (f x) (sum (xs.map f))).symm

theorem sum_map_le {α : Type} {f g : α → Q} {xs : List α}
    (h : ∀ x ∈ xs, f x ≤ g x) : sum (xs.map f) ≤ sum (xs.map g) := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
      simp only [List.map_cons, sum]
      exact add_le_add (h x (List.mem_cons_self ..))
                       (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem sum_filter_split {α : Type} (p : α → Bool) (f : α → Q) (xs : List α) :
    sum (xs.map f) ≈q sum ((xs.filter p).map f) + sum ((xs.filter (fun x => !p x)).map f) := by
  induction xs with
  | nil => exact (add_zero_eqv 0).symm
  | cons x xs ih =>
      cases hp : p x
      · simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte, List.map_cons, sum]
        have h1 : f x + sum (xs.map f) ≈q
                  f x + (sum ((xs.filter p).map f) + sum ((xs.filter (fun y => !p y)).map f)) :=
          add_eqv_congr (eqv_refl _) ih
        have h2 : f x + (sum ((xs.filter p).map f) + sum ((xs.filter (fun y => !p y)).map f)) ≈q
                  sum ((xs.filter p).map f) + (f x + sum ((xs.filter (fun y => !p y)).map f)) := by
          have s1 := (add_assoc_eqv (f x) (sum ((xs.filter p).map f)) (sum ((xs.filter (fun y => !p y)).map f))).symm
          have s2 := add_eqv_congr (add_comm_eqv (f x) (sum ((xs.filter p).map f))) (eqv_refl (sum ((xs.filter (fun y => !p y)).map f)))
          have s3 := add_assoc_eqv (sum ((xs.filter p).map f)) (f x) (sum ((xs.filter (fun y => !p y)).map f))
          exact eqv_trans s1 (eqv_trans s2 s3)
        exact eqv_trans h1 h2
      · simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true, List.map_cons, sum]
        exact eqv_trans (add_eqv_congr (eqv_refl _) ih)
                        (add_assoc_eqv (f x) (sum ((xs.filter p).map f)) _).symm

theorem sum_sublist_le {α : Type} [DecidableEq α] (f : α → Q) :
    ∀ {xs ys : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
      sum (xs.map f) ≤ sum (ys.map f)
  | [], ys, _, _ => zero_le _
  | x :: xs, ys, hnd, hsub => by
      have hnd' : x ∉ xs ∧ xs.Nodup := List.nodup_cons.mp hnd
      have hx : x ∈ ys := hsub x (List.mem_cons_self ..)
      have hys := sum_filter_split (fun y => decide (y = x)) f ys
      -- There is at least one element equal to x in ys:
      have hfilt_ne : ys.filter (fun y => decide (y = x)) ≠ [] := by
        intro heq
        have hmem : x ∈ ys.filter (fun y => decide (y = x)) :=
          List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩
        rw [heq] at hmem
        exact List.not_mem_nil hmem
      have hx_le : f x ≤ sum ((ys.filter (fun y => decide (y = x))).map f) := by
        cases hf : ys.filter (fun y => decide (y = x)) with
        | nil => exact absurd hf hfilt_ne
        | cons y rest =>
            have hy_mem : y ∈ ys.filter (fun y => decide (y = x)) := by
              rw [hf]; exact List.mem_cons_self ..
            have hy_eq : y = x := of_decide_eq_true (List.mem_filter.mp hy_mem).2
            subst hy_eq
            simp only [List.map_cons, sum]
            exact le_trans (le_of_eqv (add_zero_eqv (f y)).symm)
                           (add_le_add (le_refl _) (zero_le _))
      have hxs_le : sum (xs.map f) ≤ sum ((ys.filter (fun y => !decide (y = x))).map f) := by
        apply sum_sublist_le f hnd'.2
        intro z hz
        have hzy : z ∈ ys := hsub z (List.mem_cons_of_mem x hz)
        have hzx : z ≠ x := fun heq => hnd'.1 (heq ▸ hz)
        exact List.mem_filter.mpr ⟨hzy, by simp [hzx]⟩
      simp only [List.map_cons, sum]
      exact le_trans (add_le_add hx_le hxs_le) (le_of_eqv hys.symm)

theorem sum_flatMap {α β : Type} (g : α → List β) (f : β → Q) (xs : List α) :
    sum ((xs.flatMap g).map f) ≈q sum (xs.map (fun x => sum ((g x).map f))) := by
  induction xs with
  | nil => exact eqv_refl 0
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, sum]
      exact eqv_trans (sum_append _ _) (add_eqv_congr (eqv_refl _) ih)

end Q

/-! ### Prefix-Free Kraft Inequality -/

def PrefixFree (D : List (List Bool)) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, ∀ w : List Bool, x ++ w = y → x = y

def bitKraftSum (D : List (List Bool)) : Q :=
  Q.sum (D.map (fun s => Q.invPow2 s.length))

def maxBitLen : List (List Bool) → Nat
  | [] => 0
  | s :: ss => max s.length (maxBitLen ss)

theorem mem_le_maxBitLen {s : List Bool} {D : List (List Bool)} (h : s ∈ D) :
    s.length ≤ maxBitLen D := by
  induction D with
  | nil => exact absurd h (List.not_mem_nil)
  | cons x xs ih =>
      simp only [maxBitLen]
      cases List.mem_cons.mp h with
      | inl heq => subst heq; exact Nat.le_max_left _ _
      | inr hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

def stripBit (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | [] :: rest => stripBit b rest
  | (c :: t) :: rest => if c = b then t :: stripBit b rest else stripBit b rest

theorem mem_stripBit {b : Bool} {t : List Bool} {D : List (List Bool)} :
    t ∈ stripBit b D ↔ (b :: t) ∈ D := by
  induction D with
  | nil => simp [stripBit]
  | cons x xs ih =>
      cases x with
      | nil => simp [stripBit, ih]
      | cons c u =>
          unfold stripBit
          by_cases hcb : c = b
          · subst hcb
            simp only [↓reduceIte, List.mem_cons, List.cons.injEq, true_and, ih]
          · simp only [hcb, ↓reduceIte, List.mem_cons, List.cons.injEq, ih]
            constructor
            · intro h; exact Or.inr h
            · intro h; cases h with
              | inl heq => exact absurd heq.1.symm hcb
              | inr hm => exact hm

theorem nodup_stripBit {b : Bool} {D : List (List Bool)} (hnd : D.Nodup) :
    (stripBit b D).Nodup := by
  induction D with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      cases x with
      | nil => exact ih hxs
      | cons c u =>
          unfold stripBit
          by_cases hcb : c = b
          · subst hcb
            simp only [↓reduceIte, List.nodup_cons]
            exact ⟨fun hm => hx (mem_stripBit.mp hm), ih hxs⟩
          · simp only [hcb, ↓reduceIte]
            exact ih hxs

theorem prefixFree_stripBit {b : Bool} {D : List (List Bool)} (hpf : PrefixFree D) :
    PrefixFree (stripBit b D) := by
  intro x hx y hy w hpre
  have hx' := mem_stripBit.mp hx
  have hy' := mem_stripBit.mp hy
  have heq := hpf (b :: x) hx' (b :: y) hy' w (by simp [hpre])
  exact (List.cons.inj heq).2

theorem maxBitLen_stripBit {b : Bool} {D : List (List Bool)} {M : Nat}
    (hM : maxBitLen D ≤ M + 1) : maxBitLen (stripBit b D) ≤ M := by
  induction D with
  | nil => simp [stripBit, maxBitLen]
  | cons x xs ih =>
      simp only [maxBitLen] at hM
      have hxs : maxBitLen xs ≤ M + 1 := Nat.le_trans (Nat.le_max_right _ _) hM
      cases x with
      | nil => exact ih hxs
      | cons c u =>
          have hu : u.length + 1 ≤ M + 1 := Nat.le_trans (Nat.le_max_left _ _) hM
          unfold stripBit
          split
          · simp only [maxBitLen]
            exact Nat.max_le.mpr ⟨by omega, ih hxs⟩
          · exact ih hxs

theorem bitKraftSum_split_nonempty {D : List (List Bool)} (hne : [] ∉ D) :
    bitKraftSum D ≈q Q.invPow2 1 * bitKraftSum (stripBit false D) +
                     Q.invPow2 1 * bitKraftSum (stripBit true D) := by
  induction D with
  | nil =>
      simp only [bitKraftSum, stripBit, List.map_nil, Q.sum]
      exact (Q.eqv_trans (Q.add_eqv_congr (Q.mul_zero_eqv _) (Q.mul_zero_eqv _)) (Q.add_zero_eqv 0)).symm
  | cons x xs ih =>
      have hxne : x ≠ [] := fun h => hne (h ▸ List.mem_cons_self ..)
      have hxsne : [] ∉ xs := fun h => hne (List.mem_cons_of_mem x h)
      have ih' := ih hxsne
      cases x with
      | nil => exact absurd rfl hxne
      | cons c u =>
          have hpow : Q.invPow2 (u.length + 1) ≈q Q.invPow2 1 * Q.invPow2 u.length := by
            have h1 := Q.invPow2_add 1 u.length
            rw [Nat.add_comm] at h1
            exact h1
          cases c
          · simp only [bitKraftSum, stripBit, ↓reduceIte, Bool.false_eq_true, List.map_cons,
                       List.length_cons, Q.sum]
            have hstep1 := Q.add_eqv_congr hpow ih'
            have hstep2 := (Q.add_assoc_eqv (Q.invPow2 1 * Q.invPow2 u.length)
                                            (Q.invPow2 1 * bitKraftSum (stripBit false xs))
                                            (Q.invPow2 1 * bitKraftSum (stripBit true xs))).symm
            have hstep3 := Q.add_eqv_congr (Q.mul_add_eqv (Q.invPow2 1) (Q.invPow2 u.length)
                                                          (bitKraftSum (stripBit false xs))).symm
                                           (Q.eqv_refl (Q.invPow2 1 * bitKraftSum (stripBit true xs)))
            exact Q.eqv_trans hstep1 (Q.eqv_trans hstep2 hstep3)
          · simp only [bitKraftSum, stripBit, ↓reduceIte, Bool.true_eq_false, List.map_cons,
                       List.length_cons, Q.sum]
            have hstep1 := Q.add_eqv_congr hpow ih'
            have hswap : Q.invPow2 1 * Q.invPow2 u.length +
                         (Q.invPow2 1 * bitKraftSum (stripBit false xs) +
                          Q.invPow2 1 * bitKraftSum (stripBit true xs)) ≈q
                         Q.invPow2 1 * bitKraftSum (stripBit false xs) +
                         (Q.invPow2 1 * Q.invPow2 u.length +
                          Q.invPow2 1 * bitKraftSum (stripBit true xs)) := by
              have s1 := (Q.add_assoc_eqv (Q.invPow2 1 * Q.invPow2 u.length)
                                          (Q.invPow2 1 * bitKraftSum (stripBit false xs))
                                          (Q.invPow2 1 * bitKraftSum (stripBit true xs))).symm
              have s2 := Q.add_eqv_congr (Q.add_comm_eqv (Q.invPow2 1 * Q.invPow2 u.length)
                                                         (Q.invPow2 1 * bitKraftSum (stripBit false xs)))
                                         (Q.eqv_refl (Q.invPow2 1 * bitKraftSum (stripBit true xs)))
              have s3 := Q.add_assoc_eqv (Q.invPow2 1 * bitKraftSum (stripBit false xs))
                                         (Q.invPow2 1 * Q.invPow2 u.length)
                                         (Q.invPow2 1 * bitKraftSum (stripBit true xs))
              exact Q.eqv_trans s1 (Q.eqv_trans s2 s3)
            have hstep3 := Q.add_eqv_congr (Q.eqv_refl (Q.invPow2 1 * bitKraftSum (stripBit false xs)))
                             (Q.mul_add_eqv (Q.invPow2 1) (Q.invPow2 u.length)
                                            (bitKraftSum (stripBit true xs))).symm
            exact Q.eqv_trans hstep1 (Q.eqv_trans hswap hstep3)

theorem kraft_prefix_free_le_one_aux :
    ∀ (M : Nat) (D : List (List Bool)),
      D.Nodup → PrefixFree D → maxBitLen D ≤ M → bitKraftSum D ≤ 1
  | 0, D, hnd, hpf, hM => by
      cases D with
      | nil => exact Q.zero_le 1
      | cons x xs =>
          have hx0 : x.length = 0 := by
            have := mem_le_maxBitLen (s := x) (D := x :: xs) List.mem_cons_self
            omega
          cases x with
          | cons _ _ => simp at hx0
          | nil =>
              cases xs with
              | nil =>
                  change (1 * 1 + 0 * 1) * 1 ≤ 1 * (1 * 1)
                  decide
              | cons y ys =>
                  have hy_eq : [] = y := hpf [] (List.mem_cons_self ..) y
                    (List.mem_cons_of_mem [] (List.mem_cons_self ..)) y rfl
                  have hnd' := (List.nodup_cons.mp hnd).1
                  exact absurd (hy_eq ▸ List.mem_cons_self ..) hnd'
  | M + 1, D, hnd, hpf, hM => by
      by_cases hnil : [] ∈ D
      · -- If [] ∈ D and D is prefix-free and Nodup, then D = [[]]
        cases D with
        | nil => exact absurd hnil List.not_mem_nil
        | cons x xs =>
            have hx_nil : x = [] := by
              exact (hpf [] hnil x (List.mem_cons_self ..) x rfl).symm
            subst hx_nil
            cases xs with
            | nil =>
                change (1 * 1 + 0 * 1) * 1 ≤ 1 * (1 * 1)
                decide
            | cons y ys =>
                have hy_nil : y = [] :=
                  (hpf [] hnil y (List.mem_cons_of_mem [] (List.mem_cons_self ..)) y rfl).symm
                have hnd' := (List.nodup_cons.mp hnd).1
                exact absurd (hy_nil ▸ List.mem_cons_self ..) hnd'
      · have hsplit := bitKraftSum_split_nonempty hnil
        have h0 := kraft_prefix_free_le_one_aux M (stripBit false D)
                     (nodup_stripBit hnd) (prefixFree_stripBit hpf) (maxBitLen_stripBit hM)
        have h1 := kraft_prefix_free_le_one_aux M (stripBit true D)
                     (nodup_stripBit hnd) (prefixFree_stripBit hpf) (maxBitLen_stripBit hM)
        have hbound : Q.invPow2 1 * bitKraftSum (stripBit false D) +
                      Q.invPow2 1 * bitKraftSum (stripBit true D) ≤
                      Q.invPow2 1 * 1 + Q.invPow2 1 * 1 :=
          Q.add_le_add (Q.mul_le_mul (Q.le_refl _) h0) (Q.mul_le_mul (Q.le_refl _) h1)
        have hone : Q.invPow2 1 * 1 + Q.invPow2 1 * 1 ≤ 1 := by decide
        exact Q.le_trans (Q.le_of_eqv hsplit) (Q.le_trans hbound hone)

theorem kraft_prefix_free_le_one {D : List (List Bool)}
    (hnd : D.Nodup) (hpf : PrefixFree D) : bitKraftSum D ≤ 1 :=
  kraft_prefix_free_le_one_aux (maxBitLen D) D hnd hpf (Nat.le_refl _)

/-- If every string in a prefix-free duplicate-free list `D` begins with prefix `pre`,
    then `bitKraftSum D ≤ 2^{-|pre|}`. -/
theorem kraft_prefix_free_prefix (pre : List Bool) {D : List (List Bool)}
    (hnd : D.Nodup) (hpf : PrefixFree D)
    (hpre : ∀ s ∈ D, ∃ t, s = pre ++ t) :
    bitKraftSum D ≤ Q.invPow2 pre.length := by
  induction pre generalizing D with
  | nil => exact kraft_prefix_free_le_one hnd hpf
  | cons b pre ih =>
      have hne : [] ∉ D := by
        intro hmem
        obtain ⟨t, ht⟩ := hpre [] hmem
        simp at ht
      have hsplit := bitKraftSum_split_nonempty hne
      have hother_nil : stripBit (!b) D = [] := by
        cases h : stripBit (!b) D with
        | nil => rfl
        | cons t ts =>
            have hmem : ((!b) :: t) ∈ D := mem_stripBit.mp (h ▸ List.mem_cons_self ..)
            obtain ⟨u, hu⟩ := hpre _ hmem
            simp only [List.cons_append, List.cons.injEq] at hu
            cases b <;> simp at hu
      have hsub : ∀ s ∈ stripBit b D, ∃ t, s = pre ++ t := by
        intro s hs
        obtain ⟨t, ht⟩ := hpre (b :: s) (mem_stripBit.mp hs)
        exact ⟨t, (List.cons.inj ht).2⟩
      have hrec := ih (nodup_stripBit hnd) (prefixFree_stripBit hpf) hsub
      have hpow : Q.invPow2 1 * Q.invPow2 pre.length ≤ Q.invPow2 (b :: pre).length := by
        have := (Q.invPow2_add 1 pre.length).symm
        rw [Nat.add_comm] at this
        exact Q.le_of_eqv this
      cases b
      · simp only [Bool.not_false] at hother_nil
        rw [hother_nil] at hsplit
        have hzero : Q.invPow2 1 * bitKraftSum [] ≈q 0 := Q.mul_zero_eqv _
        have hstep : bitKraftSum D ≤ Q.invPow2 1 * bitKraftSum (stripBit false D) := by
          have h1 := Q.eqv_trans hsplit (Q.eqv_trans (Q.add_eqv_congr (Q.eqv_refl _) hzero) (Q.add_zero_eqv _))
          exact Q.le_of_eqv h1
        exact Q.le_trans hstep (Q.le_trans (Q.mul_le_mul (Q.le_refl _) hrec) hpow)
      · simp only [Bool.not_true] at hother_nil
        rw [hother_nil] at hsplit
        have hzero : Q.invPow2 1 * bitKraftSum [] ≈q 0 := Q.mul_zero_eqv _
        have hstep : bitKraftSum D ≤ Q.invPow2 1 * bitKraftSum (stripBit true D) := by
          have h1 := Q.eqv_trans hsplit (Q.eqv_trans (Q.add_eqv_congr hzero (Q.eqv_refl _)) (Q.zero_add_eqv _))
          exact Q.le_of_eqv h1
        exact Q.le_trans hstep (Q.le_trans (Q.mul_le_mul (Q.le_refl _) hrec) hpow)

/-! ### Exact Definition of `Ω_U` Bounds and Certified Initial Bits -/

def inputKraftSum (S : List (Prog × List Bool)) : Q :=
  Q.sum (S.map (fun x => Q.invPow2 ((encodeProg x.1).length + x.2.length)))

def ValidHaltSet (S : List (Prog × List Bool)) : Prop :=
  S.Nodup ∧ ∀ x ∈ S, HaltsOn x.1 x.2

/-- `Ω_U ≥ L`: there exists a finite duplicate-free set of halting inputs whose Kraft sum is `≥ L`. -/
def OmegaGe (L : Q) : Prop :=
  ∃ S : List (Prog × List Bool), ValidHaltSet S ∧ L ≤ inputKraftSum S

/-- `Ω_U ≤ H`: every finite duplicate-free set of halting inputs has Kraft sum `≤ H`. -/
def OmegaLe (H : Q) : Prop :=
  ∀ S : List (Prog × List Bool), ValidHaltSet S → inputKraftSum S ≤ H

/-- `Ω_U < H`: there is a strict rational upper bound `H' < H` on all finite halting sets. -/
def OmegaLt (H : Q) : Prop :=
  ∃ H' : Q, H' < H ∧ OmegaLe H'

/-- `ExactInitialBits K m` certifies that `m / 2^K ≤ Ω_U < (m + 1) / 2^K`,
    uniquely locking the first `K` bits of the binary expansion of `Ω_U`. -/
def ExactInitialBits (K m : Nat) : Prop :=
  OmegaGe ⟨m, 2 ^ K, Nat.two_pow_pos K⟩ ∧
  OmegaLt ⟨m + 1, 2 ^ K, Nat.two_pow_pos K⟩


/-! ## Section 4: Master Grouping Lemma, Syntactic Kraft Bounds (`1/5`, `6^{-(k+1)}`), and 3-Bit Proof -/

def isJeq : Instr → Bool
  | .jeq _ _ _ => true
  | _ => false

def countJeq (p : Prog) : Nat :=
  (p.filter isJeq).length

def countRead : Prog → Nat
  | [] => 0
  | .read _ :: rest => 1 + countRead rest
  | _ :: rest => countRead rest

def progKraftSum (P : List Prog) : Q :=
  Q.sum (P.map (fun p => Q.invPow2 (encodeProg p).length))

def instrKraftSum (L : List Instr) : Q :=
  Q.sum (L.map (fun i => Q.invPow2 (encodeInstr i).length))

def argKraftSum (L : List Arg) : Q :=
  Q.sum (L.map (fun a => Q.invPow2 (encodeArg a).length))

def code1KraftSum (L : List Nat) : Q :=
  Q.sum (L.map (fun r => Q.invPow2 (code1 r).length))

def code2KraftSum (L : List Nat) : Q :=
  Q.sum (L.map (fun n => Q.invPow2 (code2 n).length))

/-! ### Helper: `List.Nodup` and `PrefixFree` under injective/prefix-free maps -/

theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, nodup_map_of_inj hinj hxs⟩
      intro hmem
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hmem
      exact hx (hinj y x heq ▸ hy)

theorem code1_inj {r1 r2 : Nat} (h : code1 r1 = code1 r2) : r1 = r2 :=
  (code1_prefix_free (s1 := []) (s2 := []) (by simpa using h)).1

theorem code2_inj {n1 n2 : Nat} (h : code2 n1 = code2 n2) : n1 = n2 :=
  (code2_prefix_free (s1 := []) (s2 := []) (by simpa using h)).1

theorem encodeArg_inj {a1 a2 : Arg} (h : encodeArg a1 = encodeArg a2) : a1 = a2 :=
  (encodeArg_prefix_free (s1 := []) (s2 := []) (by simpa using h)).1

theorem encodeInstr_inj {i1 i2 : Instr} (h : encodeInstr i1 = encodeInstr i2) : i1 = i2 :=
  (encodeInstr_prefix_free (s1 := []) (s2 := []) (by simpa using h)).1

theorem encodeProg_inj {p1 p2 : Prog} (h : encodeProg p1 = encodeProg p2) : p1 = p2 :=
  (encodeProg_prefix_free (d1 := []) (d2 := []) (by simpa using h)).1

theorem code1_kraft_le_half {L : List Nat} (hnd : L.Nodup) :
    code1KraftSum L ≤ Q.invPow2 1 := by
  have hmap : code1KraftSum L = bitKraftSum (L.map code1) := by
    simp [code1KraftSum, bitKraftSum, List.map_map, Function.comp_def]
  rw [hmap]
  apply kraft_prefix_free_prefix [false]
  · exact nodup_map_of_inj (fun _ _ => code1_inj) hnd
  · intro x hx y hy w hpre
    obtain ⟨r1, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨r2, _, rfl⟩ := List.mem_map.mp hy
    have h := code1_prefix_free (r1 := r1) (r2 := r2) (s1 := w) (s2 := []) (by simpa using hpre)
    rw [h.1]
  · intro s hs
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨t, ht⟩ := code1_head r
    exact ⟨t, ht⟩

theorem code2_kraft_le_half {L : List Nat} (hnd : L.Nodup) :
    code2KraftSum L ≤ Q.invPow2 1 := by
  have hmap : code2KraftSum L = bitKraftSum (L.map code2) := by
    simp [code2KraftSum, bitKraftSum, List.map_map, Function.comp_def]
  rw [hmap]
  apply kraft_prefix_free_prefix [true]
  · exact nodup_map_of_inj (fun _ _ => code2_inj) hnd
  · intro x hx y hy w hpre
    obtain ⟨n1, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨n2, _, rfl⟩ := List.mem_map.mp hy
    have h := code2_prefix_free (n1 := n1) (n2 := n2) (s1 := w) (s2 := []) (by simpa using hpre)
    rw [h.1]
  · intro s hs
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨t, ht⟩ := code2_head n
    exact ⟨t, ht⟩

theorem arg_kraft_le_one {L : List Arg} (hnd : L.Nodup) :
    argKraftSum L ≤ 1 := by
  have hmap : argKraftSum L = bitKraftSum (L.map encodeArg) := by
    simp [argKraftSum, bitKraftSum, List.map_map, Function.comp_def]
  rw [hmap]
  apply kraft_prefix_free_le_one
  · exact nodup_map_of_inj (fun _ _ => encodeArg_inj) hnd
  · intro x hx y hy w hpre
    obtain ⟨a1, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨a2, _, rfl⟩ := List.mem_map.mp hy
    have h := encodeArg_prefix_free (a1 := a1) (a2 := a2) (s1 := w) (s2 := []) (by simpa using hpre)
    rw [h.1]

theorem encodeInstr_prefixFree_map (L : List Instr) :
    PrefixFree (L.map encodeInstr) := by
  intro x hx y hy w hpre
  obtain ⟨i1, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i2, _, rfl⟩ := List.mem_map.mp hy
  have h := encodeInstr_prefix_free (i1 := i1) (i2 := i2) (s1 := w) (s2 := []) (by simpa using hpre)
  rw [h.1]

theorem set_kraft_le_eighth {L : List Instr} (hnd : L.Nodup)
    (hset : ∀ i ∈ L, ∃ r a, i = .set r a) : instrKraftSum L ≤ Q.invPow2 3 := by
  have hmap : instrKraftSum L = bitKraftSum (L.map encodeInstr) := by
    simp [instrKraftSum, bitKraftSum, List.map_map, Function.comp_def]
  rw [hmap]
  apply kraft_prefix_free_prefix [false, true, false]
  · exact nodup_map_of_inj (fun _ _ => encodeInstr_inj) hnd
  · exact encodeInstr_prefixFree_map L
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    obtain ⟨r, a, rfl⟩ := hset i hi
    obtain ⟨t, ht⟩ := code1_head r
    exact ⟨t ++ encodeArg a, by simp [encodeInstr, ht]⟩

theorem add_kraft_le_sixteenth {L : List Instr} (hnd : L.Nodup)
    (hadd : ∀ i ∈ L, ∃ r a, i = .add r a) : instrKraftSum L ≤ Q.invPow2 4 := by
  have hmap : instrKraftSum L = bitKraftSum (L.map encodeInstr) := by
    simp [instrKraftSum, bitKraftSum, List.map_map, Function.comp_def]
  rw [hmap]
  apply kraft_prefix_free_prefix [true, true, true, false]
  · exact nodup_map_of_inj (fun _ _ => encodeInstr_inj) hnd
  · exact encodeInstr_prefixFree_map L
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    obtain ⟨r, a, rfl⟩ := hadd i hi
    obtain ⟨t, ht⟩ := code1_head r
    exact ⟨t ++ encodeArg a, by simp [encodeInstr, ht]⟩

theorem read_kraft_le_sixteenth {L : List Instr} (hnd : L.Nodup)
    (hread : ∀ i ∈ L, ∃ r, i = .read r) : instrKraftSum L ≤ Q.invPow2 4 := by
  have hmap : instrKraftSum L = bitKraftSum (L.map encodeInstr) := by
    simp [instrKraftSum, bitKraftSum, List.map_map, Function.comp_def]
  rw [hmap]
  apply kraft_prefix_free_prefix [true, true, false, false]
  · exact nodup_map_of_inj (fun _ _ => encodeInstr_inj) hnd
  · exact encodeInstr_prefixFree_map L
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    obtain ⟨r, rfl⟩ := hread i hi
    obtain ⟨t, ht⟩ := code1_head r
    exact ⟨t, by simp [encodeInstr, ht]⟩

theorem jeq_kraft_le_eighth {L : List Instr} (hnd : L.Nodup)
    (hjeq : ∀ i ∈ L, ∃ r a2 a3, i = .jeq r a2 a3) : instrKraftSum L ≤ Q.invPow2 3 := by
  have hmap : instrKraftSum L = bitKraftSum (L.map encodeInstr) := by
    simp [instrKraftSum, bitKraftSum, List.map_map, Function.comp_def]
  rw [hmap]
  apply kraft_prefix_free_prefix [false, false, false]
  · exact nodup_map_of_inj (fun _ _ => encodeInstr_inj) hnd
  · exact encodeInstr_prefixFree_map L
  · intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    obtain ⟨r, a2, a3, rfl⟩ := hjeq i hi
    obtain ⟨t, ht⟩ := code1_head r
    exact ⟨t ++ encodeArg a2 ++ encodeArg a3, by simp [encodeInstr, ht]⟩

theorem nodup_filter {α : Type} (p : α → Bool) : ∀ {xs : List α}, xs.Nodup → (xs.filter p).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      simp only [List.filter_cons]
      split
      · exact List.nodup_cons.mpr ⟨fun hm => hx (List.mem_filter.mp hm).1, nodup_filter p hxs⟩
      · exact nodup_filter p hxs

def isSet : Instr → Bool | .set _ _ => true | _ => false
def isAdd : Instr → Bool | .add _ _ => true | _ => false

theorem sl_instr_kraft_le_quarter {L : List Instr} (hnd : L.Nodup)
    (hsl : ∀ i ∈ L, isJeq i = false) : instrKraftSum L ≤ Q.invPow2 2 := by
  have h1 := Q.sum_filter_split isSet (fun i => Q.invPow2 (encodeInstr i).length) L
  have h2 := Q.sum_filter_split isAdd (fun i => Q.invPow2 (encodeInstr i).length) (L.filter (fun i => !isSet i))
  have hb_set : instrKraftSum (L.filter isSet) ≤ Q.invPow2 3 := by
    apply set_kraft_le_eighth (nodup_filter _ hnd)
    intro i hi
    have hpred := (List.mem_filter.mp hi).2
    cases i <;> simp [isSet] at hpred
    exact ⟨_, _, rfl⟩
  have hb_add : instrKraftSum ((L.filter (fun i => !isSet i)).filter isAdd) ≤ Q.invPow2 4 := by
    apply add_kraft_le_sixteenth (nodup_filter _ (nodup_filter _ hnd))
    intro i hi
    have hpred := (List.mem_filter.mp hi).2
    cases i <;> simp [isAdd] at hpred
    exact ⟨_, _, rfl⟩
  have hb_read : instrKraftSum ((L.filter (fun i => !isSet i)).filter (fun i => !isAdd i)) ≤ Q.invPow2 4 := by
    apply read_kraft_le_sixteenth (nodup_filter _ (nodup_filter _ hnd))
    intro i hi
    have ⟨hi1, hnadd⟩ := List.mem_filter.mp hi
    have ⟨hiL, hnset⟩ := List.mem_filter.mp hi1
    have hnj := hsl i hiL
    cases i <;> simp [isSet, isAdd, isJeq] at hnset hnadd hnj
    exact ⟨_, rfl⟩
  have hcomb : instrKraftSum L ≤ Q.invPow2 3 + (Q.invPow2 4 + Q.invPow2 4) :=
    Q.le_trans (Q.le_of_eqv h1)
      (Q.add_le_add hb_set (Q.le_trans (Q.le_of_eqv h2) (Q.add_le_add hb_add hb_read)))
  have hq : Q.invPow2 3 + (Q.invPow2 4 + Q.invPow2 4) ≤ Q.invPow2 2 := by decide
  exact Q.le_trans hcomb hq

theorem all_instr_kraft_le_three_eighths {L : List Instr} (hnd : L.Nodup) :
    instrKraftSum L ≤ Q.mkPos 3 8 := by
  have h1 := Q.sum_filter_split isJeq (fun i => Q.invPow2 (encodeInstr i).length) L
  have hb_jeq : instrKraftSum (L.filter isJeq) ≤ Q.invPow2 3 := by
    apply jeq_kraft_le_eighth (nodup_filter _ hnd)
    intro i hi
    have hpred := (List.mem_filter.mp hi).2
    cases i <;> simp [isJeq] at hpred
    exact ⟨_, _, _, rfl⟩
  have hb_sl : instrKraftSum (L.filter (fun i => !isJeq i)) ≤ Q.invPow2 2 := by
    apply sl_instr_kraft_le_quarter (nodup_filter _ hnd)
    intro i hi
    have hpred := (List.mem_filter.mp hi).2
    cases h : isJeq i <;> simp [h] at hpred ⊢
  have hcomb : instrKraftSum L ≤ Q.invPow2 3 + Q.invPow2 2 :=
    Q.le_trans (Q.le_of_eqv h1) (Q.add_le_add hb_jeq hb_sl)
  have hq : Q.invPow2 3 + Q.invPow2 2 ≤ Q.mkPos 3 8 := by decide
  exact Q.le_trans hcomb hq

/-! ### Grouping Programs by First Instruction & Master Induction -/

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then dedup xs else x :: dedup xs

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} : ∀ {xs : List α}, x ∈ dedup xs ↔ x ∈ xs
  | [] => by simp [dedup]
  | y :: xs => by
      unfold dedup
      split
      · rename_i hy
        rw [mem_dedup]
        constructor
        · intro hx; exact List.mem_cons_of_mem y hx
        · intro hx; cases List.mem_cons.mp hx with
          | inl heq => subst heq; exact hy
          | inr hm => exact hm
      · simp [mem_dedup]

theorem nodup_dedup {α : Type} [DecidableEq α] : ∀ (xs : List α), (dedup xs).Nodup
  | [] => List.nodup_nil
  | x :: xs => by
      unfold dedup
      split
      · exact nodup_dedup xs
      · rename_i hx
        exact List.nodup_cons.mpr ⟨fun hm => hx (mem_dedup.mp hm), nodup_dedup xs⟩

/-- Grouping a `Nodup` list of pairs `(a, b)` by its first projection `a`. -/
theorem sum_pair_group {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → Q) (g : β → Q)
    (S : List (α × β)) (hnd : S.Nodup) :
    Q.sum (S.map (fun x => f x.1 * g x.2)) ≤
    Q.sum ((dedup (S.map Prod.fst)).map (fun a =>
      f a * Q.sum (((S.filter (fun x => decide (x.1 = a))).map Prod.snd).map g))) := by
  let keys := dedup (S.map Prod.fst)
  -- Build flattened list of pairs grouped by key
  let grouped : List (α × β) := keys.flatMap (fun a => S.filter (fun x => decide (x.1 = a)))
  have hsub : ∀ x ∈ S, x ∈ grouped := by
    intro x hx
    refine List.mem_flatMap.mpr ⟨x.1, ?_, List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩⟩
    exact mem_dedup.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have h1 := Q.sum_sublist_le (fun x : α × β => f x.1 * g x.2) hnd hsub
  have h2 := Q.sum_flatMap (fun a => S.filter (fun x => decide (x.1 = a)))
                           (fun x => f x.1 * g x.2) keys
  have h3 : Q.sum (keys.map (fun a => Q.sum ((S.filter (fun x => decide (x.1 = a))).map (fun x => f x.1 * g x.2)))) ≤
            Q.sum (keys.map (fun a => f a * Q.sum (((S.filter (fun x => decide (x.1 = a))).map Prod.snd).map g))) := by
    apply Q.sum_map_le
    intro a _
    have hmap_eq : (S.filter (fun x => decide (x.1 = a))).map (fun x => f x.1 * g x.2) =
                   ((S.filter (fun x => decide (x.1 = a))).map Prod.snd).map (fun b => f a * g b) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro x hx
      have heq : x.1 = a := of_decide_eq_true (List.mem_filter.mp hx).2
      simp [heq]
    rw [hmap_eq]
    exact Q.le_of_eqv (Q.sum_map_mul_left (f a) g _)
  exact Q.le_trans h1 (Q.le_trans (Q.le_of_eqv h2) h3)

theorem nodup_snd_of_filter_fst {α β : Type} [DecidableEq α] (a : α) :
    ∀ {S : List (α × β)}, S.Nodup → ((S.filter (fun x => decide (x.1 = a))).map Prod.snd).Nodup
  | [], _ => List.nodup_nil
  | (a', b) :: rest, hnd => by
      have ⟨hnot, hrest⟩ := List.nodup_cons.mp hnd
      simp only [List.filter_cons]
      by_cases heq : a' = a
      · subst heq
        simp only [decide_true, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨?_, nodup_snd_of_filter_fst a' hrest⟩
        intro hm
        obtain ⟨x, hx, hxb⟩ := List.mem_map.mp hm
        have ⟨hxrest, hxa⟩ := List.mem_filter.mp hx
        have hxa' : x.1 = a' := of_decide_eq_true hxa
        have hxeq : x = (a', b) := Prod.ext hxa' hxb
        exact hnot (hxeq ▸ hxrest)
      · simp only [decide_eq_false heq]
        exact nodup_snd_of_filter_fst a hrest

/-- Master Grouping Theorem for `inputKraftSum`: grouping by distinct programs `p`,
    if each program's halting data Kraft sum is bounded by `bound p`, then
    `inputKraftSum S ≤ ∑_{p ∈ dedup(progs S)} 2^{-|encodeProg p|} * bound p`. -/
theorem inputKraftSum_le_weighted_progs (S : List (Prog × List Bool)) (hval : ValidHaltSet S)
    (bound : Prog → Q)
    (hb : ∀ p ∈ dedup (S.map Prod.fst),
      bitKraftSum ((S.filter (fun x => decide (x.1 = p))).map Prod.snd) ≤ bound p) :
    inputKraftSum S ≤
    Q.sum ((dedup (S.map Prod.fst)).map (fun p => Q.invPow2 (encodeProg p).length * bound p)) := by
  have hsplit : inputKraftSum S ≤
      Q.sum (S.map (fun x => Q.invPow2 (encodeProg x.1).length * Q.invPow2 x.2.length)) := by
    apply Q.sum_map_le
    intro x _
    exact Q.le_of_eqv (Q.invPow2_add (encodeProg x.1).length x.2.length)
  have hgrp := sum_pair_group (fun p => Q.invPow2 (encodeProg p).length)
                              (fun d : List Bool => Q.invPow2 d.length) S hval.1
  have hbd : Q.sum ((dedup (S.map Prod.fst)).map (fun p =>
                Q.invPow2 (encodeProg p).length *
                Q.sum (((S.filter (fun x => decide (x.1 = p))).map Prod.snd).map (fun d => Q.invPow2 d.length)))) ≤
             Q.sum ((dedup (S.map Prod.fst)).map (fun p => Q.invPow2 (encodeProg p).length * bound p)) := by
    apply Q.sum_map_le
    intro p hp
    exact Q.mul_le_mul (Q.le_refl _) (hb p hp)
  exact Q.le_trans hsplit (Q.le_trans hgrp hbd)

theorem inputKraftSum_le_progKraftSum (S : List (Prog × List Bool)) (hval : ValidHaltSet S) :
    inputKraftSum S ≤ progKraftSum (dedup (S.map Prod.fst)) := by
  have h1 := inputKraftSum_le_weighted_progs S hval (fun _ => 1) (by
    intro p _
    apply kraft_prefix_free_le_one
    · exact nodup_snd_of_filter_fst p hval.1
    · intro d1 hd1 d2 hd2 w hpre
      obtain ⟨x1, hx1, rfl⟩ := List.mem_map.mp hd1
      obtain ⟨x2, hx2, rfl⟩ := List.mem_map.mp hd2
      have ⟨hx1S, hp1⟩ := List.mem_filter.mp hx1
      have ⟨hx2S, hp2⟩ := List.mem_filter.mp hx2
      have h1' : HaltsOn p x1.2 := (of_decide_eq_true hp1) ▸ hval.2 x1 hx1S
      have h2' : HaltsOn p x2.2 := (of_decide_eq_true hp2) ▸ hval.2 x2 hx2S
      exact haltsOn_data_prefix_free h1' h2' hpre)
  have h2 : Q.sum ((dedup (S.map Prod.fst)).map (fun p => Q.invPow2 (encodeProg p).length * 1)) ≤
            progKraftSum (dedup (S.map Prod.fst)) := by
    apply Q.sum_map_le
    intro p _
    exact Q.le_of_eqv (Q.mul_one_eqv _)
  exact Q.le_trans h1 h2

/-! ### Exact Syntactic Kraft Bounds on Programs: `1/5` and `6^{-(k+1)}` -/

def maxProgLen : List Prog → Nat
  | [] => 0
  | p :: ps => max p.length (maxProgLen ps)

theorem mem_le_maxProgLen {p : Prog} {P : List Prog} (h : p ∈ P) :
    p.length ≤ maxProgLen P := by
  induction P with
  | nil => exact absurd h List.not_mem_nil
  | cons x xs ih =>
      simp only [maxProgLen]
      cases List.mem_cons.mp h with
      | inl heq => subst heq; exact Nat.le_max_left _ _
      | inr hm => exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

def splitCons : List Prog → List (Instr × Prog)
  | [] => []
  | [] :: rest => splitCons rest
  | (i :: p) :: rest => (i, p) :: splitCons rest

theorem mem_splitCons {i : Instr} {p : Prog} {P : List Prog} :
    (i, p) ∈ splitCons P ↔ (i :: p) ∈ P := by
  induction P with
  | nil => simp [splitCons]
  | cons x xs ih =>
      cases x with
      | nil => simp [splitCons, ih]
      | cons j q =>
          simp only [splitCons, List.mem_cons, Prod.mk.injEq, List.cons.injEq, ih]

theorem nodup_splitCons {P : List Prog} (hnd : P.Nodup) : (splitCons P).Nodup := by
  induction P with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      cases x with
      | nil => exact ih hxs
      | cons j q =>
          exact List.nodup_cons.mpr ⟨fun hm => hx (mem_splitCons.mp hm), ih hxs⟩

theorem encodeProg_cons_len (i : Instr) (p : Prog) :
    (encodeProg (i :: p)).length = (encodeInstr i).length + (encodeProg p).length := by
  simp [encodeProg, List.flatMap_cons, List.length_append]

theorem progKraftSum_split_head {P : List Prog} (hnd : P.Nodup) :
    progKraftSum P ≤
      (if [] ∈ P then Q.invPow2 3 else 0) +
      Q.sum ((splitCons P).map (fun x => Q.invPow2 (encodeInstr x.1).length * Q.invPow2 (encodeProg x.2).length)) := by
  induction P with
  | nil => simp [progKraftSum, splitCons, Q.sum]; exact Q.le_refl 0
  | cons x xs ih =>
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      have ih' := ih hxs
      cases x with
      | nil =>
          simp only [progKraftSum, splitCons, List.map_cons, Q.sum, List.mem_cons, true_or, ↓reduceIte]
          have hnot : [] ∉ xs := hx
          simp only [hnot, ↓reduceIte] at ih'
          have hnil_len : (encodeProg []).length = 3 := rfl
          rw [hnil_len]
          exact Q.add_le_add (Q.le_refl _) (Q.le_trans ih' (Q.le_of_eqv (Q.zero_add_eqv _)))
      | cons i p =>
          simp only [progKraftSum, splitCons, List.map_cons, Q.sum]
          have hmem_iff : ([] ∈ (i :: p) :: xs) ↔ ([] ∈ xs) := by simp
          have hpow : Q.invPow2 (encodeProg (i :: p)).length ≤
                      Q.invPow2 (encodeInstr i).length * Q.invPow2 (encodeProg p).length := by
            rw [encodeProg_cons_len]
            exact Q.le_of_eqv (Q.invPow2_add _ _)
          by_cases hnil : [] ∈ xs
          · simp only [hmem_iff, hnil, ↓reduceIte] at ih' ⊢
            have hstep := Q.add_le_add hpow ih'
            have hswap : Q.invPow2 (encodeInstr i).length * Q.invPow2 (encodeProg p).length +
                         (Q.invPow2 3 + Q.sum ((splitCons xs).map (fun x => Q.invPow2 (encodeInstr x.1).length * Q.invPow2 (encodeProg x.2).length))) ≤
                         Q.invPow2 3 + (Q.invPow2 (encodeInstr i).length * Q.invPow2 (encodeProg p).length +
                         Q.sum ((splitCons xs).map (fun x => Q.invPow2 (encodeInstr x.1).length * Q.invPow2 (encodeProg x.2).length))) := by
              let tailQ := Q.sum ((splitCons xs).map (fun x => Q.invPow2 (encodeInstr x.1).length * Q.invPow2 (encodeProg x.2).length))
              have s1 := (Q.add_assoc_eqv (Q.invPow2 (encodeInstr i).length * Q.invPow2 (encodeProg p).length) (Q.invPow2 3) tailQ).symm
              have s2 := Q.add_eqv_congr (Q.add_comm_eqv (Q.invPow2 (encodeInstr i).length * Q.invPow2 (encodeProg p).length) (Q.invPow2 3)) (Q.eqv_refl tailQ)
              have s3 := Q.add_assoc_eqv (Q.invPow2 3) (Q.invPow2 (encodeInstr i).length * Q.invPow2 (encodeProg p).length) tailQ
              exact Q.le_of_eqv (Q.eqv_trans s1 (Q.eqv_trans s2 s3))
            exact Q.le_trans hstep hswap
          · simp only [hmem_iff, hnil, ↓reduceIte] at ih' ⊢
            have ih'' := Q.le_trans ih' (Q.le_of_eqv (Q.zero_add_eqv _))
            exact Q.le_trans (Q.add_le_add hpow ih'') (Q.le_of_eqv (Q.zero_add_eqv _).symm)

theorem progKraftSum_le_one_fifth_aux :
    ∀ (M : Nat) (P : List Prog), P.Nodup → maxProgLen P ≤ M → progKraftSum P ≤ Q.mkPos 1 5
  | 0, P, hnd, hM => by
      have hsc : splitCons P = [] := by
        cases h : splitCons P with
        | nil => rfl
        | cons x _ =>
            have hm : (x.1 :: x.2) ∈ P := mem_splitCons.mp (h ▸ List.mem_cons_self)
            have := mem_le_maxProgLen hm
            simp at this; omega
      have h1 := progKraftSum_split_head hnd
      rw [hsc] at h1
      simp only [List.map_nil, Q.sum] at h1
      have h1' := Q.le_trans h1 (Q.le_of_eqv (Q.add_zero_eqv _))
      split at h1'
      · exact Q.le_trans h1' (by decide)
      · exact Q.le_trans h1' (Q.zero_le _)
  | M + 1, P, hnd, hM => by
      have h1 := progKraftSum_split_head hnd
      have hnil_le : (if [] ∈ P then Q.invPow2 3 else 0) ≤ Q.invPow2 3 := by
        split
        · exact Q.le_refl _
        · exact Q.zero_le _
      have hgrp := sum_pair_group (fun i => Q.invPow2 (encodeInstr i).length)
                                  (fun p => Q.invPow2 (encodeProg p).length)
                                  (splitCons P) (nodup_splitCons hnd)
      have htail : Q.sum ((dedup ((splitCons P).map Prod.fst)).map (fun i =>
                      Q.invPow2 (encodeInstr i).length *
                      progKraftSum (((splitCons P).filter (fun x => decide (x.1 = i))).map Prod.snd))) ≤
                   Q.sum ((dedup ((splitCons P).map Prod.fst)).map (fun i =>
                      Q.invPow2 (encodeInstr i).length * Q.mkPos 1 5)) := by
        apply Q.sum_map_le
        intro i _
        apply Q.mul_le_mul (Q.le_refl _)
        apply progKraftSum_le_one_fifth_aux M _ (nodup_snd_of_filter_fst i (nodup_splitCons hnd))
        -- maxProgLen ≤ M
        have hlen_all : ∀ p ∈ ((splitCons P).filter (fun x => decide (x.1 = i))).map Prod.snd, p.length ≤ M := by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
          have ⟨hxsc, _⟩ := List.mem_filter.mp hx
          have hxP : (x.1 :: x.2) ∈ P := mem_splitCons.mp hxsc
          have := mem_le_maxProgLen hxP
          simp at this; omega
        clear h1 hnil_le hgrp
        generalize ((splitCons P).filter (fun x => decide (x.1 = i))).map Prod.snd = Qs at hlen_all
        induction Qs with
        | nil => exact Nat.zero_le M
        | cons q qs ihq =>
            simp only [maxProgLen]
            exact Nat.max_le.mpr ⟨hlen_all q List.mem_cons_self,
                                  ihq (fun r hr => hlen_all r (List.mem_cons_of_mem q hr))⟩
      have hmul_out : Q.sum ((dedup ((splitCons P).map Prod.fst)).map (fun i =>
                          Q.invPow2 (encodeInstr i).length * Q.mkPos 1 5)) ≤
                      Q.mkPos 1 5 * instrKraftSum (dedup ((splitCons P).map Prod.fst)) := by
        have hcomm : Q.sum ((dedup ((splitCons P).map Prod.fst)).map (fun i =>
                        Q.invPow2 (encodeInstr i).length * Q.mkPos 1 5)) ≤
                     Q.sum ((dedup ((splitCons P).map Prod.fst)).map (fun i =>
                        Q.mkPos 1 5 * Q.invPow2 (encodeInstr i).length)) :=
          Q.sum_map_le (fun i _ => Q.le_of_eqv (Q.mul_comm_eqv _ _))
        exact Q.le_trans hcomm (Q.le_of_eqv (Q.sum_map_mul_left (Q.mkPos 1 5) _ _))
      have hinstr := all_instr_kraft_le_three_eighths (nodup_dedup ((splitCons P).map Prod.fst))
      have hcomb : progKraftSum P ≤ Q.invPow2 3 + Q.mkPos 1 5 * Q.mkPos 3 8 :=
        Q.le_trans h1 (Q.add_le_add hnil_le
          (Q.le_trans hgrp (Q.le_trans htail (Q.le_trans hmul_out (Q.mul_le_mul (Q.le_refl _) hinstr)))))
      have hq : Q.invPow2 3 + Q.mkPos 1 5 * Q.mkPos 3 8 ≤ Q.mkPos 1 5 := by decide
      exact Q.le_trans hcomb hq

/-- **Theorem (`omega_le_one_fifth`)**: The halting probability `Ω_U` of Calude & Calude's
    universal register machine `U` satisfies `Ω_U ≤ 1/5` (exact syntactic Kraft sum). -/
theorem omega_le_one_fifth : OmegaLe (Q.mkPos 1 5) := by
  intro S hval
  exact Q.le_trans (inputKraftSum_le_progKraftSum S hval)
                   (progKraftSum_le_one_fifth_aux (maxProgLen _) _ (nodup_dedup _) (Nat.le_refl _))

/-- **Theorem (`omega_ge_one_eighth`)**: The 3-bit halting program `%` (`100`) alone gives `Ω_U ≥ 1/8`. -/
theorem omega_ge_one_eighth : OmegaGe (Q.invPow2 3) := by
  refine ⟨[([], [])], ⟨?_, ?_⟩, ?_⟩
  · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  · intro x hx
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨1, rfl⟩
  · change 1 * (2 ^ 3 * 1) ≤ (1 * 1 + 0 * 2 ^ 3) * 2 ^ 3
    decide

/-- **First 3 Exact Initial Bits of `Ω_U` (`0.001...`)**: `1/8 ≤ Ω_U < 2/8`,
    answering "(if any)" in Dinneen's Open Problem 4 affirmatively in 15 lines! -/
theorem exact_initial_3_bits : ExactInitialBits 3 1 := by
  refine ⟨omega_ge_one_eighth, ⟨Q.mkPos 1 5, by decide, omega_le_one_fifth⟩⟩


/-! ## Section 5A: Exact 6-Bit Upper Bound (`Ω_U < 12/64 = 3/16`) -/

def isZeroAtStart : Arg → Bool
  | .reg _ => true
  | .lit 0 => true
  | .lit (_ + 1) => false

theorem evalArg_init_zero_iff (a : Arg) :
    evalArg Regs.init a = 0 ↔ isZeroAtStart a = true := by
  cases a with
  | reg r => simp [evalArg, Regs.init, isZeroAtStart]
  | lit n => cases n <;> simp [evalArg, isZeroAtStart]

theorem jeq_head_zero_loop (r1 : Nat) (a2 a3 : Arg) (rest : Prog)
    (h2 : isZeroAtStart a2 = true) (h3 : isZeroAtStart a3 = true) :
    ∀ (fuel : Nat) (d : List Bool), runFuel (.jeq r1 a2 a3 :: rest) fuel 0 Regs.init d = false
  | 0, _ => rfl
  | fuel + 1, d => by
      have hv2 : evalArg Regs.init a2 = 0 := (evalArg_init_zero_iff a2).mpr h2
      have hv3 : evalArg Regs.init a3 = 0 := (evalArg_init_zero_iff a3).mpr h3
      simp only [runFuel, step, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
                 List.getElem_cons_zero, Regs.init, hv2, hv3, Nat.zero_le, ↓reduceIte]
      exact jeq_head_zero_loop r1 a2 a3 rest h2 h3 fuel d

theorem not_haltsOn_jeq_head_zero_loop (r1 : Nat) (a2 a3 : Arg) (rest : Prog)
    (h2 : isZeroAtStart a2 = true) (h3 : isZeroAtStart a3 = true) (d : List Bool) :
    ¬ HaltsOn (.jeq r1 a2 a3 :: rest) d := by
  intro ⟨fuel, hf⟩
  rw [jeq_head_zero_loop r1 a2 a3 rest h2 h3 fuel d] at hf
  exact absurd hf (by decide)

theorem not_haltsOn_jeq_head_illegal_branch (r1 : Nat) (a2 : Arg) (t : Nat) (rest : Prog)
    (h2 : isZeroAtStart a2 = true) (ht : rest.length + 1 < t) (d : List Bool) :
    ¬ HaltsOn (.jeq r1 a2 (.lit t) :: rest) d := by
  intro ⟨fuel, hf⟩
  cases fuel with
  | zero => simp [runFuel] at hf
  | succ f =>
      have hv2 : evalArg Regs.init a2 = 0 := (evalArg_init_zero_iff a2).mpr h2
      have hv3 : evalArg Regs.init (.lit t) = t := rfl
      have hnotle : ¬ (t ≤ rest.length + 1) := by omega
      simp only [runFuel, step, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
                 List.getElem_cons_zero, Regs.init, hv2, hv3, hnotle, ↓reduceIte] at hf
      exact absurd hf (by decide)

/-! ### Prefix-Free Bounds on Restricted Argument Lists -/

theorem code2_ge2_head (n : Nat) (hn : 2 ≤ n) : ∃ rest, code2 n = true :: true :: rest := by
  have hk : 2 ≤ payloadLen n := by
    have hspec := payload_spec n
    have hpos := payloadLen_pos n
    cases h : payloadLen n with
    | zero => omega
    | succ k =>
        cases k with
        | zero =>
            rw [h] at hspec
            simp at hspec
            omega
        | succ m => omega
  cases h : payloadLen n with
  | zero => omega
  | succ k =>
      cases k with
      | zero => omega
      | succ m =>
          refine ⟨List.replicate m true ++ [false] ++ toBitsBE (m + 2) (payloadOffset n), ?_⟩
          simp [code2, h, List.replicate]

theorem arg_singleton_kraft_le {a : Arg} {L : List Arg} (hnd : L.Nodup)
    (hall : ∀ x ∈ L, x = a) : argKraftSum L ≤ Q.invPow2 (encodeArg a).length := by
  cases L with
  | nil => exact Q.zero_le _
  | cons x xs =>
      have hx : x = a := hall x List.mem_cons_self
      subst hx
      cases xs with
      | nil =>
          simp only [argKraftSum, List.map_cons, List.map_nil, Q.sum]
          exact Q.le_of_eqv (Q.add_zero_eqv _)
      | cons y ys =>
          have hy : y = x := hall y (List.mem_cons_of_mem x List.mem_cons_self)
          have hnot := (List.nodup_cons.mp hnd).1
          exact absurd (hy ▸ List.mem_cons_self) hnot

theorem arg_isZeroAtStart_kraft_le {L : List Arg} (hnd : L.Nodup)
    (hall : ∀ a ∈ L, isZeroAtStart a = true) : argKraftSum L ≤ Q.mkPos 5 8 := by
  let isReg : Arg → Bool := fun a => match a with | .reg _ => true | .lit _ => false
  have hsplit := Q.sum_filter_split isReg (fun a => Q.invPow2 (encodeArg a).length) L
  have hb_reg : argKraftSum (L.filter isReg) ≤ Q.invPow2 1 := by
    have hmap : argKraftSum (L.filter isReg) = bitKraftSum ((L.filter isReg).map encodeArg) := by
      simp [argKraftSum, bitKraftSum, List.map_map, Function.comp_def]
    rw [hmap]
    apply kraft_prefix_free_prefix [false]
    · exact nodup_map_of_inj (fun _ _ => encodeArg_inj) (nodup_filter _ hnd)
    · intro x hx y hy w hpre
      obtain ⟨a1, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a2, _, rfl⟩ := List.mem_map.mp hy
      have h := encodeArg_prefix_free (a1 := a1) (a2 := a2) (s1 := w) (s2 := []) (by simpa using hpre)
      rw [h.1]
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      have hpred := (List.mem_filter.mp ha).2
      cases a with
      | reg r => obtain ⟨t, ht⟩ := code1_head r; exact ⟨t, ht⟩
      | lit _ => simp [isReg] at hpred
  have hb_lit0 : argKraftSum (L.filter (fun a => !isReg a)) ≤ Q.invPow2 3 := by
    have h := arg_singleton_kraft_le (a := .lit 0) (L := L.filter (fun a => !isReg a)) (nodup_filter _ hnd) (by
      intro a ha
      have ⟨haL, hnr⟩ := List.mem_filter.mp ha
      have hz := hall a haL
      cases a with
      | reg _ => simp [isReg] at hnr
      | lit n => cases n with
        | zero => rfl
        | succ _ => simp [isZeroAtStart] at hz)
    exact Q.le_trans h (by decide)
  exact Q.le_trans (Q.le_of_eqv hsplit) (Q.le_trans (Q.add_le_add hb_reg hb_lit0) (by decide))

theorem arg_notZeroAtStart_kraft_le {L : List Arg} (hnd : L.Nodup)
    (hall : ∀ a ∈ L, isZeroAtStart a = false) : argKraftSum L ≤ Q.mkPos 3 8 := by
  let isLit1 : Arg → Bool := fun a => decide (a = .lit 1)
  have hsplit := Q.sum_filter_split isLit1 (fun a => Q.invPow2 (encodeArg a).length) L
  have hb1 : argKraftSum (L.filter isLit1) ≤ Q.invPow2 3 := by
    have h := arg_singleton_kraft_le (a := .lit 1) (nodup_filter _ hnd) (by
      intro a ha; exact of_decide_eq_true (List.mem_filter.mp ha).2)
    exact Q.le_trans h (by decide)
  have hb2 : argKraftSum (L.filter (fun a => !isLit1 a)) ≤ Q.invPow2 2 := by
    have hmap : argKraftSum (L.filter (fun a => !isLit1 a)) =
                bitKraftSum ((L.filter (fun a => !isLit1 a)).map encodeArg) := by
      simp [argKraftSum, bitKraftSum, List.map_map, Function.comp_def]
    rw [hmap]
    apply kraft_prefix_free_prefix [true, true]
    · exact nodup_map_of_inj (fun _ _ => encodeArg_inj) (nodup_filter _ hnd)
    · intro x hx y hy w hpre
      obtain ⟨a1, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨a2, _, rfl⟩ := List.mem_map.mp hy
      have h := encodeArg_prefix_free (a1 := a1) (a2 := a2) (s1 := w) (s2 := []) (by simpa using hpre)
      rw [h.1]
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
      have ⟨haL, hn1⟩ := List.mem_filter.mp ha
      have hnz := hall a haL
      cases a with
      | reg _ => simp [isZeroAtStart] at hnz
      | lit n =>
          have hn2 : 2 ≤ n := by
            cases n with
            | zero => simp [isZeroAtStart] at hnz
            | succ m =>
                cases m with
                | zero => simp [isLit1] at hn1
                | succ k => omega
          exact code2_ge2_head n hn2
  exact Q.le_trans (Q.le_of_eqv hsplit) (Q.le_trans (Q.add_le_add hb1 hb2) (by decide))

theorem arg_lit1_or_lit2_kraft_le {L : List Arg} (hnd : L.Nodup)
    (hall : ∀ a ∈ L, a = .lit 1 ∨ a = .lit 2) : argKraftSum L ≤ Q.mkPos 5 32 := by
  let isLit1 : Arg → Bool := fun a => decide (a = .lit 1)
  have hsplit := Q.sum_filter_split isLit1 (fun a => Q.invPow2 (encodeArg a).length) L
  have hb1 : argKraftSum (L.filter isLit1) ≤ Q.invPow2 3 := by
    have h := arg_singleton_kraft_le (a := .lit 1) (nodup_filter _ hnd) (by
      intro a ha; exact of_decide_eq_true (List.mem_filter.mp ha).2)
    exact Q.le_trans h (by decide)
  have hb2 : argKraftSum (L.filter (fun a => !isLit1 a)) ≤ Q.invPow2 5 := by
    have h := arg_singleton_kraft_le (a := .lit 2) (L := L.filter (fun a => !isLit1 a)) (nodup_filter _ hnd) (by
      intro a ha
      have ⟨haL, hn1⟩ := List.mem_filter.mp ha
      cases hall a haL with
      | inl h1 => simp [isLit1, h1] at hn1
      | inr h2 => exact h2)
    exact Q.le_trans h (by decide)
  exact Q.le_trans (Q.le_of_eqv hsplit) (Q.le_trans (Q.add_le_add hb1 hb2) (by decide))

theorem nodup_map_on {α β : Type} {f : α → β} :
    ∀ {xs : List α}, xs.Nodup → (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) → (xs.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      refine List.nodup_cons.mpr ⟨?_, nodup_map_on hxs (fun a ha b hb =>
        hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
      intro hm
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
      have hyx := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self heq
      exact hx (hyx ▸ hy)

/-- Generic Kraft bound for `jeq` instruction lists where `isZeroAtStart a2 = true` restricts `a3`
    to have Kraft sum `≤ B3`. Gives `instrKraftSum L ≤ (1/8) * (3/8 + (5/8) * B3)`. -/
theorem jeq_restricted_kraft_le {L : List Instr} (hnd : L.Nodup)
    (hjeq : ∀ i ∈ L, ∃ r1 a2 a3, i = .jeq r1 a2 a3)
    (B3 : Q)
    (hB3 : ∀ (A3 : List Arg), A3.Nodup →
      (∀ a3 ∈ A3, ∃ r1 a2, isZeroAtStart a2 = true ∧ Instr.jeq r1 a2 a3 ∈ L) →
      argKraftSum A3 ≤ B3) :
    instrKraftSum L ≤ Q.invPow2 3 * (Q.mkPos 3 8 + Q.mkPos 5 8 * B3) := by
  let toTriple : Instr → Nat × (Arg × Arg) := fun i =>
    match i with
    | .jeq r1 a2 a3 => (r1, (a2, a3))
    | _ => (0, (.lit 0, .lit 0))
  let T := L.map toTriple
  have hTnd : T.Nodup := by
    apply nodup_map_on hnd
    intro x hx y hy heq
    obtain ⟨r1, a2, a3, rfl⟩ := hjeq x hx
    obtain ⟨r1', a2', a3', rfl⟩ := hjeq y hy
    simp [toTriple] at heq
    rw [heq.1, heq.2.1, heq.2.2]
  -- Rewrite instrKraftSum L via T
  let f1 : Nat → Q := fun r1 => Q.invPow2 2 * Q.invPow2 (code1 r1).length
  let g23 : Arg × Arg → Q := fun p => Q.invPow2 (encodeArg p.1).length * Q.invPow2 (encodeArg p.2).length
  have hL_le_T : instrKraftSum L ≤ Q.sum (T.map (fun t => f1 t.1 * g23 t.2)) := by
    have hmap : T.map (fun t => f1 t.1 * g23 t.2) =
                L.map (fun i => f1 (toTriple i).1 * g23 (toTriple i).2) := by
      simp [T, List.map_map, Function.comp_def]
    rw [hmap]
    apply Q.sum_map_le
    intro i hi
    obtain ⟨r1, a2, a3, rfl⟩ := hjeq i hi
    simp only [encodeInstr, List.length_append, List.length_cons, List.length_nil, toTriple, f1, g23]
    have h1 := Q.invPow2_add (2 + (code1 r1).length) ((encodeArg a2).length + (encodeArg a3).length)
    have h2 := Q.mul_eqv_congr (Q.invPow2_add 2 (code1 r1).length)
                               (Q.invPow2_add (encodeArg a2).length (encodeArg a3).length)
    have hlen : 2 + (code1 r1).length + (encodeArg a2).length + (encodeArg a3).length =
                (2 + (code1 r1).length) + ((encodeArg a2).length + (encodeArg a3).length) := by omega
    rw [hlen]
    exact Q.le_of_eqv (Q.eqv_trans h1 h2)
  have hgrp1 := sum_pair_group f1 g23 T hTnd
  -- For each r1, bound the (a2, a3) pair sum by (3/8 + 5/8 * B3)
  let bound23 : Q := Q.mkPos 3 8 + Q.mkPos 5 8 * B3
  have hinner : ∀ r1 ∈ dedup (T.map Prod.fst),
      Q.sum (((T.filter (fun x => decide (x.1 = r1))).map Prod.snd).map g23) ≤ bound23 := by
    intro r1 _
    let P23 := (T.filter (fun x => decide (x.1 = r1))).map Prod.snd
    have hP23nd : P23.Nodup := nodup_snd_of_filter_fst r1 hTnd
    have hgrp2 := sum_pair_group (fun a2 : Arg => Q.invPow2 (encodeArg a2).length)
                                 (fun a3 : Arg => Q.invPow2 (encodeArg a3).length) P23 hP23nd
    let A2 := dedup (P23.map Prod.fst)
    have hA2nd : A2.Nodup := nodup_dedup _
    have hsplitA2 := Q.sum_filter_split isZeroAtStart
      (fun a2 => Q.invPow2 (encodeArg a2).length *
                 Q.sum (((P23.filter (fun x => decide (x.1 = a2))).map Prod.snd).map (fun a3 => Q.invPow2 (encodeArg a3).length)))
      A2
    -- Branch 1: isZeroAtStart a2 = true -> inner A3 sum ≤ B3
    have hb_zero : Q.sum ((A2.filter isZeroAtStart).map (fun a2 =>
        Q.invPow2 (encodeArg a2).length *
        argKraftSum ((P23.filter (fun x => decide (x.1 = a2))).map Prod.snd))) ≤
        Q.mkPos 5 8 * B3 := by
      have h1 : Q.sum ((A2.filter isZeroAtStart).map (fun a2 =>
          Q.invPow2 (encodeArg a2).length *
          argKraftSum ((P23.filter (fun x => decide (x.1 = a2))).map Prod.snd))) ≤
          Q.sum ((A2.filter isZeroAtStart).map (fun a2 => B3 * Q.invPow2 (encodeArg a2).length)) := by
        apply Q.sum_map_le
        intro a2 ha2
        have hz := (List.mem_filter.mp ha2).2
        have h3nd := nodup_snd_of_filter_fst a2 hP23nd
        have h3le : argKraftSum ((P23.filter (fun x => decide (x.1 = a2))).map Prod.snd) ≤ B3 := by
          apply hB3 _ h3nd
          intro a3 ha3
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha3
          have ⟨hpP23, hpa2⟩ := List.mem_filter.mp hp
          have hp1 : p.1 = a2 := of_decide_eq_true hpa2
          obtain ⟨t, ht, htp⟩ := List.mem_map.mp hpP23
          have ⟨htT, htr1⟩ := List.mem_filter.mp ht
          have ht1 : t.1 = r1 := of_decide_eq_true htr1
          obtain ⟨i, hiL, hit⟩ := List.mem_map.mp htT
          obtain ⟨r1', a2', a3', rfl⟩ := hjeq i hiL
          simp only [toTriple] at hit
          have hr_eq : r1' = r1 := by rw [← ht1, ← hit]
          have ha2_eq : a2' = a2 := by rw [← hp1, ← htp, ← hit]
          have ha3_eq : a3' = p.2 := by rw [← htp, ← hit]
          subst hr_eq; subst ha2_eq; subst ha3_eq
          exact ⟨r1', a2', hz, hiL⟩
        exact Q.le_trans (Q.mul_le_mul (Q.le_refl _) h3le) (Q.le_of_eqv (Q.mul_comm_eqv _ _))
      have h2 := Q.le_of_eqv (Q.sum_map_mul_left B3 (fun a2 => Q.invPow2 (encodeArg a2).length) (A2.filter isZeroAtStart))
      have h3 := arg_isZeroAtStart_kraft_le (nodup_filter _ hA2nd) (fun a ha => (List.mem_filter.mp ha).2)
      exact Q.le_trans h1 (Q.le_trans h2 (Q.le_trans (Q.mul_le_mul (Q.le_refl _) h3) (Q.le_of_eqv (Q.mul_comm_eqv _ _))))
    -- Branch 2: isZeroAtStart a2 = false -> inner A3 sum ≤ 1
    have hb_nz : Q.sum ((A2.filter (fun a2 => !isZeroAtStart a2)).map (fun a2 =>
        Q.invPow2 (encodeArg a2).length *
        argKraftSum ((P23.filter (fun x => decide (x.1 = a2))).map Prod.snd))) ≤
        Q.mkPos 3 8 := by
      have h1 : Q.sum ((A2.filter (fun a2 => !isZeroAtStart a2)).map (fun a2 =>
          Q.invPow2 (encodeArg a2).length *
          argKraftSum ((P23.filter (fun x => decide (x.1 = a2))).map Prod.snd))) ≤
          argKraftSum (A2.filter (fun a2 => !isZeroAtStart a2)) := by
        apply Q.sum_map_le
        intro a2 _
        have h3le := arg_kraft_le_one (nodup_snd_of_filter_fst a2 hP23nd)
        exact Q.le_trans (Q.mul_le_mul (Q.le_refl _) h3le) (Q.le_of_eqv (Q.mul_one_eqv _))
      have h2 := arg_notZeroAtStart_kraft_le (L := A2.filter (fun a2 => !isZeroAtStart a2))
        (nodup_filter (fun a2 => !isZeroAtStart a2) hA2nd) (fun a ha => by
          have h := (List.mem_filter.mp ha).2
          cases hz : isZeroAtStart a with
          | false => rfl
          | true => rw [hz] at h; exact absurd h (by decide))
      exact Q.le_trans h1 h2
    have hcomb := Q.le_trans (Q.le_of_eqv hsplitA2) (Q.add_le_add hb_zero hb_nz)
    exact Q.le_trans hgrp2 (Q.le_trans hcomb (Q.le_of_eqv (Q.add_comm_eqv _ _)))
  -- Now finish outer sum over r1
  have houter1 : Q.sum ((dedup (T.map Prod.fst)).map (fun r1 =>
      f1 r1 * Q.sum (((T.filter (fun x => decide (x.1 = r1))).map Prod.snd).map g23))) ≤
      Q.sum ((dedup (T.map Prod.fst)).map (fun r1 => bound23 * f1 r1)) := by
    apply Q.sum_map_le
    intro r1 hr1
    exact Q.le_trans (Q.mul_le_mul (Q.le_refl _) (hinner r1 hr1)) (Q.le_of_eqv (Q.mul_comm_eqv _ _))
  have houter2 := Q.le_of_eqv (Q.sum_map_mul_left bound23 f1 (dedup (T.map Prod.fst)))
  have hf1_le : Q.sum ((dedup (T.map Prod.fst)).map f1) ≤ Q.invPow2 3 := by
    have h1 := Q.le_of_eqv (Q.sum_map_mul_left (Q.invPow2 2) (fun r1 => Q.invPow2 (code1 r1).length) (dedup (T.map Prod.fst)))
    have h2 := code1_kraft_le_half (nodup_dedup (T.map Prod.fst))
    exact Q.le_trans h1 (Q.le_trans (Q.mul_le_mul (Q.le_refl _) h2) (by decide))
  exact Q.le_trans hL_le_T
    (Q.le_trans hgrp1 (Q.le_trans houter1 (Q.le_trans houter2
      (Q.le_trans (Q.mul_le_mul (Q.le_refl _) hf1_le) (Q.le_of_eqv (Q.mul_comm_eqv _ _))))))

/-! ### Length-stratified `progKraftSum` bounds for `rest` -/

theorem progKraftSum_len0 {P : List Prog} (hnd : P.Nodup) (h0 : ∀ p ∈ P, p.length = 0) :
    progKraftSum P ≤ Q.invPow2 3 := by
  have hsc : splitCons P = [] := by
    cases h : splitCons P with
    | nil => rfl
    | cons x _ =>
        have := h0 (x.1 :: x.2) (mem_splitCons.mp (h ▸ List.mem_cons_self))
        simp at this
  have h1 := progKraftSum_split_head hnd
  rw [hsc] at h1
  simp only [List.map_nil, Q.sum] at h1
  have h1' := Q.le_trans h1 (Q.le_of_eqv (Q.add_zero_eqv _))
  split at h1'
  · exact h1'
  · exact Q.le_trans h1' (Q.zero_le _)

theorem progKraftSum_tail_bound {P : List Prog} (hnd : P.Nodup) (hne : [] ∉ P)
    (B_head B_tail : Q)
    (hhead : instrKraftSum (dedup ((splitCons P).map Prod.fst)) ≤ B_head)
    (htail : ∀ i ∈ dedup ((splitCons P).map Prod.fst),
      progKraftSum (((splitCons P).filter (fun x => decide (x.1 = i))).map Prod.snd) ≤ B_tail) :
    progKraftSum P ≤ B_head * B_tail := by
  have h1 := progKraftSum_split_head hnd
  simp only [hne, ↓reduceIte] at h1
  have h1' := Q.le_trans h1 (Q.le_of_eqv (Q.zero_add_eqv _))
  have hgrp := sum_pair_group (fun i => Q.invPow2 (encodeInstr i).length)
                              (fun p => Q.invPow2 (encodeProg p).length)
                              (splitCons P) (nodup_splitCons hnd)
  have hstep : Q.sum ((dedup ((splitCons P).map Prod.fst)).map (fun i =>
      Q.invPow2 (encodeInstr i).length *
      progKraftSum (((splitCons P).filter (fun x => decide (x.1 = i))).map Prod.snd))) ≤
      Q.sum ((dedup ((splitCons P).map Prod.fst)).map (fun i =>
      B_tail * Q.invPow2 (encodeInstr i).length)) := by
    apply Q.sum_map_le
    intro i hi
    exact Q.le_trans (Q.mul_le_mul (Q.le_refl _) (htail i hi)) (Q.le_of_eqv (Q.mul_comm_eqv _ _))
  have hmul := Q.le_of_eqv (Q.sum_map_mul_left B_tail (fun i => Q.invPow2 (encodeInstr i).length) (dedup ((splitCons P).map Prod.fst)))
  exact Q.le_trans h1' (Q.le_trans hgrp (Q.le_trans hstep (Q.le_trans hmul
    (Q.le_trans (Q.mul_le_mul (Q.le_refl _) hhead) (Q.le_of_eqv (Q.mul_comm_eqv _ _))))))

theorem progKraftSum_len1 {P : List Prog} (hnd : P.Nodup) (h1 : ∀ p ∈ P, p.length = 1) :
    progKraftSum P ≤ Q.mkPos 3 64 := by
  have hne : [] ∉ P := fun hm => by have := h1 [] hm; simp at this
  have h := progKraftSum_tail_bound hnd hne (Q.mkPos 3 8) (Q.invPow2 3)
    (all_instr_kraft_le_three_eighths (nodup_dedup _))
    (by
      intro i _
      apply progKraftSum_len0 (nodup_snd_of_filter_fst i (nodup_splitCons hnd))
      intro p hp
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
      have hlen := h1 (x.1 :: x.2) (mem_splitCons.mp (List.mem_filter.mp hx).1)
      simp at hlen; rw [hlen]; rfl)
  exact Q.le_trans h (by decide)

theorem progKraftSum_len_ge2 {P : List Prog} (hnd : P.Nodup) (h2 : ∀ p ∈ P, 2 ≤ p.length) :
    progKraftSum P ≤ Q.mkPos 9 320 := by
  have hne : [] ∉ P := fun hm => by have := h2 [] hm; simp at this
  have h := progKraftSum_tail_bound hnd hne (Q.mkPos 3 8) (Q.mkPos 3 40)
    (all_instr_kraft_le_three_eighths (nodup_dedup _))
    (by
      intro i _
      have hnd1 := nodup_snd_of_filter_fst i (nodup_splitCons hnd)
      have hne1 : [] ∉ ((splitCons P).filter (fun x => decide (x.1 = i))).map Prod.snd := by
        intro hm
        obtain ⟨x, hx, hnil⟩ := List.mem_map.mp hm
        have hlen := h2 (x.1 :: x.2) (mem_splitCons.mp (List.mem_filter.mp hx).1)
        simp [hnil] at hlen
      have hstep := progKraftSum_tail_bound hnd1 hne1 (Q.mkPos 3 8) (Q.mkPos 1 5)
        (all_instr_kraft_le_three_eighths (nodup_dedup _))
        (fun j _ => progKraftSum_le_one_fifth_aux (maxProgLen _) _
          (nodup_snd_of_filter_fst j (nodup_splitCons hnd1)) (Nat.le_refl _))
      exact Q.le_trans hstep (by decide))
  exact Q.le_trans h (by decide)

/-- **Theorem (`omega_le_six_bit_ub`)**: Every finite halting set for `U` has Kraft sum
    `≤ 612733 / 3276800 ≈ 0.186991 < 12/64 = 3/16 = 0.1875`. -/
theorem omega_le_six_bit_ub : OmegaLe (Q.mkPos 122547 655360) := by
  intro S hval
  let P := dedup (S.map Prod.fst)
  have hPnd : P.Nodup := nodup_dedup _
  -- Every p ∈ P halts on some d
  have hPhalts : ∀ p ∈ P, ∃ d, HaltsOn p d := by
    intro p hp
    obtain ⟨x, hxS, rfl⟩ := List.mem_map.mp (mem_dedup.mp hp)
    exact ⟨x.2, hval.2 x hxS⟩
  have hleP := inputKraftSum_le_progKraftSum S hval
  -- Split P into: (1) [], (2) sl :: rest, (3) jeq :: rest (len=1, len=2, len>=3)
  let isNilP : Prog → Bool := fun p => p.isEmpty
  let isHeadJeq : Prog → Bool := fun p => match p with | i :: _ => isJeq i | [] => false
  have hs1 := Q.sum_filter_split isNilP (fun p => Q.invPow2 (encodeProg p).length) P
  let P_ne := P.filter (fun p => !isNilP p)
  have hPnend : P_ne.Nodup := nodup_filter _ hPnd
  have hs2 := Q.sum_filter_split isHeadJeq (fun p => Q.invPow2 (encodeProg p).length) P_ne
  -- Part 1: [] (≤ 1/8)
  have hb_nil : progKraftSum (P.filter isNilP) ≤ Q.invPow2 3 := by
    apply progKraftSum_len0 (nodup_filter _ hPnd)
    intro p hp
    have h := (List.mem_filter.mp hp).2
    cases p <;> simp [isNilP] at h ⊢
  -- Part 2: sl :: rest (≤ (1/4) * (1/5) = 1/20)
  have hb_sl : progKraftSum (P_ne.filter (fun p => !isHeadJeq p)) ≤ Q.mkPos 1 20 := by
    let Qsl := P_ne.filter (fun p => !isHeadJeq p)
    have hQnd : Qsl.Nodup := nodup_filter _ hPnend
    have hQne : [] ∉ Qsl := by
      intro hm
      have h1 := (List.mem_filter.mp (List.mem_filter.mp hm).1).2
      simp [isNilP] at h1
    have h := progKraftSum_tail_bound hQnd hQne (Q.invPow2 2) (Q.mkPos 1 5)
      (by
        apply sl_instr_kraft_le_quarter (nodup_dedup _)
        intro i hi
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_dedup.mp hi)
        have hxQ := mem_splitCons.mp hx
        have hnj := (List.mem_filter.mp hxQ).2
        simp [isHeadJeq] at hnj
        exact hnj)
      (fun i _ => progKraftSum_le_one_fifth_aux (maxProgLen _) _
        (nodup_snd_of_filter_fst i (nodup_splitCons hQnd)) (Nat.le_refl _))
    exact Q.le_trans h (by decide)
  -- Part 3: jeq :: rest, split by length = 1, length = 2, length ≥ 3
  let Pj := P_ne.filter isHeadJeq
  have hPjnd : Pj.Nodup := nodup_filter _ hPnend
  have hPj_mem : ∀ p ∈ Pj, p ∈ P ∧ ∃ r1 a2 a3 rest, p = .jeq r1 a2 a3 :: rest := by
    intro p hp
    have ⟨hpne, hj⟩ := List.mem_filter.mp hp
    have hpP := (List.mem_filter.mp hpne).1
    cases p with
    | nil => simp [isHeadJeq] at hj
    | cons i rest =>
        cases i <;> simp [isHeadJeq, isJeq] at hj
        exact ⟨hpP, _, _, _, rest, rfl⟩
  let isLen1 : Prog → Bool := fun p => decide (p.length = 1)
  let isLen2 : Prog → Bool := fun p => decide (p.length = 2)
  have hs3 := Q.sum_filter_split isLen1 (fun p => Q.invPow2 (encodeProg p).length) Pj
  let Pj23 := Pj.filter (fun p => !isLen1 p)
  have hs4 := Q.sum_filter_split isLen2 (fun p => Q.invPow2 (encodeProg p).length) Pj23
  -- Sub-part 3a: jeq :: [] (len = 1) -> ≤ (29/512) * (1/8) = 29/4096
  have hb_j1 : progKraftSum (Pj.filter isLen1) ≤ Q.mkPos 29 4096 := by
    let Q1 := Pj.filter isLen1
    have hnd1 : Q1.Nodup := nodup_filter _ hPjnd
    have hne1 : [] ∉ Q1 := fun hm => by
      have := of_decide_eq_true (List.mem_filter.mp hm).2; simp at this
    have h := progKraftSum_tail_bound hnd1 hne1 (Q.mkPos 29 512) (Q.invPow2 3)
      (by
        let L1 := dedup ((splitCons Q1).map Prod.fst)
        have hstep := jeq_restricted_kraft_le (L := L1) (nodup_dedup _)
          (by
            intro i hi
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_dedup.mp hi)
            have ⟨_, r1, a2, a3, rest, heq⟩ := hPj_mem _ (List.mem_filter.mp (mem_splitCons.mp hx)).1
            exact ⟨r1, a2, a3, (List.cons.inj heq).1⟩)
          (Q.invPow2 3)
          (by
            intro A3 hA3nd hA3
            have hsing := arg_singleton_kraft_le (a := .lit 1) (L := A3) hA3nd (by
              intro a3 ha3
              obtain ⟨r1, a2, hz, hiL⟩ := hA3 a3 ha3
              obtain ⟨x, hx, hx1⟩ := List.mem_map.mp (mem_dedup.mp hiL)
              have ⟨hxPj, hlen1⟩ := List.mem_filter.mp (mem_splitCons.mp hx)
              have hlen1' : (x.1 :: x.2).length = 1 := of_decide_eq_true hlen1
              have hx2nil : x.2 = [] := by
                cases h2 : x.2 with
                | nil => rfl
                | cons _ _ => simp [h2] at hlen1'
              rw [hx1, hx2nil] at hxPj
              have ⟨hpP, _⟩ := hPj_mem _ hxPj
              obtain ⟨d, hd⟩ := hPhalts _ hpP
              cases a3 with
              | reg r => exact absurd hd (not_haltsOn_jeq_head_zero_loop r1 a2 (.reg r) [] hz rfl d)
              | lit t =>
                  cases t with
                  | zero => exact absurd hd (not_haltsOn_jeq_head_zero_loop r1 a2 (.lit 0) [] hz rfl d)
                  | succ m =>
                      cases m with
                      | zero => rfl
                      | succ k =>
                          exact absurd hd (not_haltsOn_jeq_head_illegal_branch r1 a2 (k + 2) [] hz (by simp) d))
            exact Q.le_trans hsing (by decide))
        exact Q.le_trans hstep (by decide))
      (by
        intro i _
        apply progKraftSum_len0 (nodup_snd_of_filter_fst i (nodup_splitCons hnd1))
        intro p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        have hlen := of_decide_eq_true (List.mem_filter.mp (mem_splitCons.mp (List.mem_filter.mp hx).1)).2
        simp at hlen; rw [hlen]; rfl)
    exact Q.le_trans h (by decide)
  -- Sub-part 3b: jeq :: [i1] (len = 2) -> ≤ (121/2048) * (3/64) = 363/131072
  have hb_j2 : progKraftSum (Pj23.filter isLen2) ≤ Q.mkPos 363 131072 := by
    let Q2 := Pj23.filter isLen2
    have hnd2 : Q2.Nodup := nodup_filter _ (nodup_filter _ hPjnd)
    have hne2 : [] ∉ Q2 := fun hm => by
      have := of_decide_eq_true (List.mem_filter.mp hm).2; simp at this
    have h := progKraftSum_tail_bound hnd2 hne2 (Q.mkPos 121 2048) (Q.mkPos 3 64)
      (by
        let L2 := dedup ((splitCons Q2).map Prod.fst)
        have hstep := jeq_restricted_kraft_le (L := L2) (nodup_dedup _)
          (by
            intro i hi
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_dedup.mp hi)
            have ⟨_, r1, a2, a3, rest, heq⟩ :=
              hPj_mem _ (List.mem_filter.mp (List.mem_filter.mp (mem_splitCons.mp hx)).1).1
            exact ⟨r1, a2, a3, (List.cons.inj heq).1⟩)
          (Q.mkPos 5 32)
          (by
            intro A3 hA3nd hA3
            apply arg_lit1_or_lit2_kraft_le hA3nd
            intro a3 ha3
            obtain ⟨r1, a2, hz, hiL⟩ := hA3 a3 ha3
            obtain ⟨x, hx, hx1⟩ := List.mem_map.mp (mem_dedup.mp hiL)
            have ⟨hxPj23, hlen2⟩ := List.mem_filter.mp (mem_splitCons.mp hx)
            have hxPj := (List.mem_filter.mp hxPj23).1
            have hlen2' : (x.1 :: x.2).length = 2 := of_decide_eq_true hlen2
            have hx2len : x.2.length = 1 := by simp at hlen2'; exact hlen2'
            rw [hx1] at hxPj
            have ⟨hpP, _⟩ := hPj_mem _ hxPj
            obtain ⟨d, hd⟩ := hPhalts _ hpP
            cases a3 with
            | reg r => exact absurd hd (not_haltsOn_jeq_head_zero_loop r1 a2 (.reg r) x.2 hz rfl d)
            | lit t =>
                cases t with
                | zero => exact absurd hd (not_haltsOn_jeq_head_zero_loop r1 a2 (.lit 0) x.2 hz rfl d)
                | succ m =>
                    cases m with
                    | zero => exact Or.inl rfl
                    | succ k =>
                        cases k with
                        | zero => exact Or.inr rfl
                        | succ j =>
                            exact absurd hd (not_haltsOn_jeq_head_illegal_branch r1 a2 (j + 3) x.2 hz (by omega) d))
        exact Q.le_trans hstep (by decide))
      (by
        intro i _
        apply progKraftSum_len1 (nodup_snd_of_filter_fst i (nodup_splitCons hnd2))
        intro p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        have hlen := of_decide_eq_true (List.mem_filter.mp (mem_splitCons.mp (List.mem_filter.mp hx).1)).2
        simp at hlen; exact hlen)
    exact Q.le_trans h (by decide)
  -- Sub-part 3c: jeq :: rest (len ≥ 3) -> ≤ (39/512) * (9/320) = 351/163840
  have hb_j3 : progKraftSum (Pj23.filter (fun p => !isLen2 p)) ≤ Q.mkPos 351 163840 := by
    let Q3 := Pj23.filter (fun p => !isLen2 p)
    have hnd3 : Q3.Nodup := nodup_filter _ (nodup_filter _ hPjnd)
    have hne3 : [] ∉ Q3 := fun hm => by
      have ⟨_, r1, a2, a3, rest, heq⟩ := hPj_mem [] (List.mem_filter.mp (List.mem_filter.mp hm).1).1
      simp at heq
    have h := progKraftSum_tail_bound hnd3 hne3 (Q.mkPos 39 512) (Q.mkPos 9 320)
      (by
        let L3 := dedup ((splitCons Q3).map Prod.fst)
        have hstep := jeq_restricted_kraft_le (L := L3) (nodup_dedup _)
          (by
            intro i hi
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (mem_dedup.mp hi)
            have ⟨_, r1, a2, a3, rest, heq⟩ :=
              hPj_mem _ (List.mem_filter.mp (List.mem_filter.mp (mem_splitCons.mp hx)).1).1
            exact ⟨r1, a2, a3, (List.cons.inj heq).1⟩)
          (Q.mkPos 3 8)
          (by
            intro A3 hA3nd hA3
            apply arg_notZeroAtStart_kraft_le hA3nd
            intro a3 ha3
            obtain ⟨r1, a2, hz, hiL⟩ := hA3 a3 ha3
            obtain ⟨x, hx, hx1⟩ := List.mem_map.mp (mem_dedup.mp hiL)
            have hxPj := (List.mem_filter.mp (List.mem_filter.mp (mem_splitCons.mp hx)).1).1
            rw [hx1] at hxPj
            have ⟨hpP, _⟩ := hPj_mem _ hxPj
            obtain ⟨d, hd⟩ := hPhalts _ hpP
            cases h3 : isZeroAtStart a3 with
            | false => rfl
            | true => exact absurd hd (not_haltsOn_jeq_head_zero_loop r1 a2 a3 x.2 hz h3 d))
        exact Q.le_trans hstep (by decide))
      (by
        intro i _
        apply progKraftSum_len_ge2 (nodup_snd_of_filter_fst i (nodup_splitCons hnd3))
        intro p hp
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        have ⟨hxPj23, hn2⟩ := List.mem_filter.mp (mem_splitCons.mp (List.mem_filter.mp hx).1)
        have ⟨hxPj, hn1⟩ := List.mem_filter.mp hxPj23
        have hne1 : x.2 ≠ [] := by simp [isLen1] at hn1; exact hn1
        have hne2 : x.2.length ≠ 1 := by simp [isLen2] at hn2; exact hn2
        cases h2 : x.2 with
        | nil => exact absurd h2 hne1
        | cons _ rest =>
            cases h3 : rest with
            | nil => rw [h2, h3] at hne2; exact absurd rfl hne2
            | cons _ _ => simp)
    exact Q.le_trans h (by decide)
  -- Combine all 5 parts!
  have hPj_le : progKraftSum Pj ≤ Q.mkPos 29 4096 + (Q.mkPos 363 131072 + Q.mkPos 351 163840) :=
    Q.le_trans (Q.le_of_eqv hs3) (Q.add_le_add hb_j1 (Q.le_trans (Q.le_of_eqv hs4) (Q.add_le_add hb_j2 hb_j3)))
  have hPne_le : progKraftSum P_ne ≤ (Q.mkPos 29 4096 + (Q.mkPos 363 131072 + Q.mkPos 351 163840)) + Q.mkPos 1 20 :=
    Q.le_trans (Q.le_of_eqv hs2) (Q.add_le_add hPj_le hb_sl)
  have hP_le : progKraftSum P ≤ Q.invPow2 3 + ((Q.mkPos 29 4096 + (Q.mkPos 363 131072 + Q.mkPos 351 163840)) + Q.mkPos 1 20) :=
    Q.le_trans (Q.le_of_eqv hs1) (Q.add_le_add hb_nil hPne_le)
  exact Q.le_trans hleP (Q.le_trans hP_le (by decide))

theorem omega_lt_twelve_sixtyfourths : OmegaLt (Q.mkPos 12 64) :=
  ⟨Q.mkPos 122547 655360, by decide, omega_le_six_bit_ub⟩


/-! ## Section 5B: Exact 6-Bit Lower Bound (`Ω_U ≥ 11/64`) and `exact_initial_6_bits` -/

namespace Q

def pow (a : Q) : Nat → Q
  | 0 => 1
  | n + 1 => a * pow a n

def geomSum (r : Q) : Nat → Q
  | 0 => 1
  | m + 1 => 1 + r * geomSum r m

theorem sum_replicate_const (n : Nat) (c : Q) :
    sum (List.replicate n c) ≈q Q.ofNat n * c := by
  induction n with
  | zero =>
      simp only [List.replicate, sum]
      exact (eqv_trans (mul_comm_eqv 0 c) (mul_zero_eqv c)).symm
  | succ k ih =>
      simp only [List.replicate, sum]
      have h1 : c + sum (List.replicate k c) ≈q c + Q.ofNat k * c :=
        add_eqv_congr (eqv_refl c) ih
      have h2 : c + Q.ofNat k * c ≈q Q.ofNat (k + 1) * c := by
        change (c.num * (1 * c.den) + (k * c.num) * c.den) * (1 * c.den) =
               ((k + 1) * c.num) * (c.den * (1 * c.den))
        rw [Nat.one_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul,
            Nat.add_comm (k * c.num) c.num, Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc]
      exact eqv_trans h1 h2

theorem sum_map_const {α : Type} (xs : List α) (c : Q) :
    sum (xs.map (fun _ => c)) ≈q Q.ofNat xs.length * c := by
  have h : xs.map (fun _ => c) = List.replicate xs.length c := by
    induction xs with
    | nil => rfl
    | cons _ _ ih => simp [List.replicate, ih]
  rw [h]
  exact sum_replicate_const xs.length c

end Q

/-! ### Exact Finite Operand Levels (`levelNums`, `finRegs`, `finArgs`, `finSLInstrs`) -/

def levelNums (k : Nat) : List Nat :=
  (List.range (2 ^ k)).map (fun i => 2 ^ k - 2 + i)

theorem payloadAux_exact (k i : Nat) (hk : 1 ≤ k) (hi : i < 2 ^ k) :
    ∀ (fuel : Nat), 2 ^ k - 2 + i < fuel →
      payloadAux fuel (2 ^ k - 2 + i) 1 = (k, i) := by
  intro fuel hfuel
  have hspec := payloadAux_spec fuel (2 ^ k - 2 + i) 1 hfuel
  have hp1_ge : 1 ≤ (payloadAux fuel (2 ^ k - 2 + i) 1).1 := payloadAux_fst_ge fuel (2 ^ k - 2 + i) 1
  generalize hp : payloadAux fuel (2 ^ k - 2 + i) 1 = p at hspec hp1_ge ⊢
  have h2k_ge : 2 ≤ 2 ^ k := by
    cases k with
    | zero => omega
    | succ m =>
        have hpos : 1 ≤ 2 ^ m := Nat.two_pow_pos m
        rw [Nat.pow_succ]; omega
  have heq : 2 ^ k + i = 2 ^ p.1 + p.2 := by omega
  have hk_eq : p.1 = k := by
    apply Classical.byContradiction
    intro hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : p.1 + 1 ≤ k := hlt
      have hpow : 2 ^ (p.1 + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hle
      have hsucc : 2 ^ (p.1 + 1) = 2 ^ p.1 + 2 ^ p.1 := by rw [Nat.pow_succ, Nat.mul_two]
      omega
    · have hle : k + 1 ≤ p.1 := hgt
      have hpow : 2 ^ (k + 1) ≤ 2 ^ p.1 := Nat.pow_le_pow_right (by decide) hle
      have hsucc : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
      omega
  have hi_eq : p.2 = i := by rw [hk_eq] at heq; omega
  exact Prod.ext hk_eq hi_eq

theorem payloadLen_levelNums {k n : Nat} (hk : 1 ≤ k) (hn : n ∈ levelNums k) :
    payloadLen n = k := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hn
  have hilt : i < 2 ^ k := List.mem_range.mp hi
  unfold payloadLen
  rw [payloadAux_exact k i hk hilt _ (Nat.lt_succ_self _)]

theorem code1_len_eq (r : Nat) : (code1 r).length = 2 * payloadLen r + 1 := by
  unfold code1
  simp [List.length_append, List.length_replicate, toBitsBE_length]
  omega

theorem code2_len_eq (n : Nat) : (code2 n).length = 2 * payloadLen n + 1 := by
  unfold code2
  simp [List.length_append, List.length_replicate, toBitsBE_length]
  omega

theorem levelNums_nodup (k : Nat) : (levelNums k).Nodup := by
  apply nodup_map_of_inj (fun a b h => by omega)
  exact List.nodup_range

theorem levelNums_code1_kraft (k : Nat) (hk : 1 ≤ k) :
    code1KraftSum (levelNums k) ≈q Q.invPow2 (k + 1) := by
  have hmap : (levelNums k).map (fun r => Q.invPow2 (code1 r).length) =
              (levelNums k).map (fun _ => Q.invPow2 (2 * k + 1)) := by
    apply List.map_congr_left
    intro r hr
    rw [code1_len_eq, payloadLen_levelNums hk hr]
  unfold code1KraftSum
  rw [hmap]
  have h1 := Q.sum_map_const (levelNums k) (Q.invPow2 (2 * k + 1))
  have hlen : (levelNums k).length = 2 ^ k := by simp [levelNums]
  rw [hlen] at h1
  refine Q.eqv_trans h1 ?_
  change (2 ^ k * 1) * 2 ^ (k + 1) = 1 * (1 * 2 ^ (2 * k + 1))
  simp only [Nat.mul_one, Nat.one_mul, ← Nat.pow_add]
  congr 1
  omega

theorem levelNums_code2_kraft (k : Nat) (hk : 1 ≤ k) :
    code2KraftSum (levelNums k) ≈q Q.invPow2 (k + 1) := by
  have heq : code2KraftSum (levelNums k) = code1KraftSum (levelNums k) := by
    unfold code2KraftSum code1KraftSum
    congr 1
    apply List.map_congr_left
    intro n _
    rw [code1_len_eq, code2_len_eq]
  rw [heq]
  exact levelNums_code1_kraft k hk

def finRegs : Nat → List Nat
  | 0 => []
  | K + 1 => finRegs K ++ levelNums (K + 1)

theorem mem_finRegs_payloadLen : ∀ {K n : Nat}, n ∈ finRegs K → payloadLen n ≤ K
  | 0, _, h => absurd h List.not_mem_nil
  | K + 1, n, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact Nat.le_trans (mem_finRegs_payloadLen h1) (Nat.le_succ K)
      | inr h2 =>
          rw [payloadLen_levelNums (Nat.succ_le_succ (Nat.zero_le K)) h2]
          exact Nat.le_refl _

theorem nodup_append_disjoint {α : Type} {xs ys : List α}
    (h1 : xs.Nodup) (h2 : ys.Nodup) (hdisj : ∀ x ∈ xs, x ∉ ys) : (xs ++ ys).Nodup := by
  induction xs with
  | nil => exact h2
  | cons x xs ih =>
      have ⟨hx, hxs⟩ := List.nodup_cons.mp h1
      refine List.nodup_cons.mpr ⟨?_, ih hxs (fun y hy => hdisj y (List.mem_cons_of_mem x hy))⟩
      intro hm
      cases List.mem_append.mp hm with
      | inl h => exact hx h
      | inr h => exact hdisj x List.mem_cons_self h

theorem finRegs_nodup : ∀ K : Nat, (finRegs K).Nodup
  | 0 => List.nodup_nil
  | K + 1 => by
      apply nodup_append_disjoint (finRegs_nodup K) (levelNums_nodup (K + 1))
      intro x hx hmem
      have h1 := mem_finRegs_payloadLen hx
      have h2 := payloadLen_levelNums (Nat.succ_le_succ (Nat.zero_le K)) hmem
      omega

def regWeightFin (K : Nat) : Q :=
  ⟨2 ^ K - 1, 2 ^ (K + 1), Nat.two_pow_pos (K + 1)⟩

theorem finRegs_code1_kraft : ∀ K : Nat, code1KraftSum (finRegs K) ≈q regWeightFin K
  | 0 => by decide
  | K + 1 => by
      unfold finRegs code1KraftSum
      rw [List.map_append]
      have h1 := Q.sum_append ((finRegs K).map (fun r => Q.invPow2 (code1 r).length))
                              ((levelNums (K + 1)).map (fun r => Q.invPow2 (code1 r).length))
      have ih := finRegs_code1_kraft K
      have hlv := levelNums_code1_kraft (K + 1) (Nat.succ_le_succ (Nat.zero_le K))
      have h2 := Q.add_eqv_congr ih hlv
      refine Q.eqv_trans (Q.eqv_trans h1 h2) ?_
      change ((2 ^ K - 1) * 2 ^ (K + 2) + 1 * 2 ^ (K + 1)) * 2 ^ (K + 2) =
             (2 ^ (K + 1) - 1) * (2 ^ (K + 1) * 2 ^ (K + 2))
      have hpow1 : 2 ^ (K + 2) = 2 ^ (K + 1) * 2 := Nat.pow_succ 2 (K + 1)
      have hpow0 : 2 ^ (K + 1) = 2 ^ K * 2 := Nat.pow_succ 2 K
      have hpos : 1 ≤ 2 ^ K := Nat.two_pow_pos K
      have hinner : (2 ^ K - 1) * 2 ^ (K + 2) + 1 * 2 ^ (K + 1) = (2 ^ (K + 1) - 1) * 2 ^ (K + 1) := by
        rw [hpow1, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_right_comm (2 ^ K - 1) (2 ^ (K + 1)) 2]
        have hstep : (2 ^ K - 1) * 2 + 1 = 2 ^ (K + 1) - 1 := by omega
        calc (2 ^ K - 1) * 2 * 2 ^ (K + 1) + 2 ^ (K + 1)
            = ((2 ^ K - 1) * 2 + 1) * 2 ^ (K + 1) := by rw [Nat.add_mul, Nat.one_mul]
          _ = (2 ^ (K + 1) - 1) * 2 ^ (K + 1) := by rw [hstep]
      rw [hinner, Nat.mul_assoc]

theorem finRegs_code2_kraft (K : Nat) : code2KraftSum (finRegs K) ≈q regWeightFin K := by
  have heq : code2KraftSum (finRegs K) = code1KraftSum (finRegs K) := by
    unfold code2KraftSum code1KraftSum
    congr 1
    apply List.map_congr_left
    intro n _
    rw [code1_len_eq, code2_len_eq]
  rw [heq]
  exact finRegs_code1_kraft K

def finArgs (K : Nat) : List Arg :=
  (finRegs K).map Arg.reg ++ (finRegs K).map Arg.lit

theorem finArgs_nodup (K : Nat) : (finArgs K).Nodup := by
  apply nodup_append_disjoint
  · exact nodup_map_of_inj (fun _ _ h => Arg.reg.inj h) (finRegs_nodup K)
  · exact nodup_map_of_inj (fun _ _ h => Arg.lit.inj h) (finRegs_nodup K)
  · intro x hx hm
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨n, _, heq⟩ := List.mem_map.mp hm
    exact absurd heq (by intro h; cases h)

def argWeightFin (K : Nat) : Q := regWeightFin K + regWeightFin K

theorem finArgs_kraft (K : Nat) : argKraftSum (finArgs K) ≈q argWeightFin K := by
  unfold finArgs argKraftSum argWeightFin
  rw [List.map_append]
  have h1 := Q.sum_append (((finRegs K).map Arg.reg).map (fun a => Q.invPow2 (encodeArg a).length))
                          (((finRegs K).map Arg.lit).map (fun a => Q.invPow2 (encodeArg a).length))
  have hreg : Q.sum (((finRegs K).map Arg.reg).map (fun a => Q.invPow2 (encodeArg a).length)) =
              code1KraftSum (finRegs K) := by
    simp [code1KraftSum, encodeArg, List.map_map, Function.comp_def]
  have hlit : Q.sum (((finRegs K).map Arg.lit).map (fun a => Q.invPow2 (encodeArg a).length)) =
              code2KraftSum (finRegs K) := by
    simp [code2KraftSum, encodeArg, List.map_map, Function.comp_def]
  rw [hreg, hlit] at h1
  exact Q.eqv_trans h1 (Q.add_eqv_congr (finRegs_code1_kraft K) (finRegs_code2_kraft K))

/-! ### Cartesian Product `Nodup` and Kraft Sum Helpers -/

theorem nodup_flatMap_disjoint {α β : Type} (g : α → List β) :
    ∀ {xs : List α}, xs.Nodup →
      (∀ x ∈ xs, (g x).Nodup) →
      (∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → ∀ b ∈ g x, b ∉ g y) →
      (xs.flatMap g).Nodup
  | [], _, _, _ => List.nodup_nil
  | x :: xs, hnd, hall, hdisj => by
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons]
      apply nodup_append_disjoint (hall x List.mem_cons_self)
      · exact nodup_flatMap_disjoint g hxs
          (fun y hy => hall y (List.mem_cons_of_mem x hy))
          (fun a ha b hb hne => hdisj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hne)
      · intro b hb hm
        obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hm
        have hxy : x ≠ y := fun heq => hx (heq ▸ hy)
        exact hdisj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hxy b hb hby

def finSLInstrs (K : Nat) : List Instr :=
  ((finRegs K).flatMap (fun r => (finArgs K).map (fun a => Instr.set r a))) ++
  ((finRegs K).flatMap (fun r => (finArgs K).map (fun a => Instr.add r a))) ++
  ((finRegs K).map Instr.read)

def slWeightFin (K : Nat) : Q :=
  Q.invPow2 2 * regWeightFin K * argWeightFin K +
  Q.invPow2 3 * regWeightFin K * argWeightFin K +
  Q.invPow2 3 * regWeightFin K

theorem finSLInstrs_nodup (K : Nat) : (finSLInstrs K).Nodup := by
  unfold finSLInstrs
  have hset : ((finRegs K).flatMap (fun r => (finArgs K).map (fun a => Instr.set r a))).Nodup := by
    apply nodup_flatMap_disjoint _ (finRegs_nodup K)
    · intro r _; exact nodup_map_of_inj (fun _ _ h => (Instr.set.inj h).2) (finArgs_nodup K)
    · intro r1 _ r2 _ hne b hb1 hb2
      obtain ⟨a1, _, rfl⟩ := List.mem_map.mp hb1
      obtain ⟨a2, _, heq⟩ := List.mem_map.mp hb2
      exact hne (Instr.set.inj heq).1.symm
  have hadd : ((finRegs K).flatMap (fun r => (finArgs K).map (fun a => Instr.add r a))).Nodup := by
    apply nodup_flatMap_disjoint _ (finRegs_nodup K)
    · intro r _; exact nodup_map_of_inj (fun _ _ h => (Instr.add.inj h).2) (finArgs_nodup K)
    · intro r1 _ r2 _ hne b hb1 hb2
      obtain ⟨a1, _, rfl⟩ := List.mem_map.mp hb1
      obtain ⟨a2, _, heq⟩ := List.mem_map.mp hb2
      exact hne (Instr.add.inj heq).1.symm
  have hread : ((finRegs K).map Instr.read).Nodup :=
    nodup_map_of_inj (fun _ _ h => Instr.read.inj h) (finRegs_nodup K)
  apply nodup_append_disjoint
  · apply nodup_append_disjoint hset hadd
    intro x hx1 hx2
    obtain ⟨r1, _, hm1⟩ := List.mem_flatMap.mp hx1
    obtain ⟨a1, _, rfl⟩ := List.mem_map.mp hm1
    obtain ⟨r2, _, hm2⟩ := List.mem_flatMap.mp hx2
    obtain ⟨a2, _, heq⟩ := List.mem_map.mp hm2
    cases heq
  · exact hread
  · intro x hx1 hx2
    obtain ⟨r2, _, rfl⟩ := List.mem_map.mp hx2
    cases List.mem_append.mp hx1 with
    | inl h =>
        obtain ⟨r1, _, hm1⟩ := List.mem_flatMap.mp h
        obtain ⟨a1, _, heq⟩ := List.mem_map.mp hm1
        cases heq
    | inr h =>
        obtain ⟨r1, _, hm1⟩ := List.mem_flatMap.mp h
        obtain ⟨a1, _, heq⟩ := List.mem_map.mp hm1
        cases heq

theorem finSLInstrs_no_jeq (K : Nat) : ∀ i ∈ finSLInstrs K, isJeq i = false := by
  intro i hi
  unfold finSLInstrs at hi
  cases List.mem_append.mp hi with
  | inl h12 =>
      cases List.mem_append.mp h12 with
      | inl h1 =>
          obtain ⟨r, _, hm⟩ := List.mem_flatMap.mp h1
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
          rfl
      | inr h2 =>
          obtain ⟨r, _, hm⟩ := List.mem_flatMap.mp h2
          obtain ⟨a, _, rfl⟩ := List.mem_map.mp hm
          rfl
  | inr h3 =>
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp h3
      rfl

theorem sum_map_eqv_congr {α : Type} {f g : α → Q} {xs : List α}
    (h : ∀ x ∈ xs, f x ≈q g x) : Q.sum (xs.map f) ≈q Q.sum (xs.map g) :=
  Nat.le_antisymm (Q.sum_map_le (fun x hx => Q.le_of_eqv (h x hx)))
                  (Q.sum_map_le (fun x hx => Q.le_of_eqv (h x hx).symm))

theorem finSLInstrs_kraft (K : Nat) : instrKraftSum (finSLInstrs K) ≈q slWeightFin K := by
  unfold finSLInstrs instrKraftSum slWeightFin
  rw [List.map_append, List.map_append]
  have hs1 := Q.sum_append
    (((finRegs K).flatMap (fun r => (finArgs K).map (fun a => Instr.set r a))).map (fun i => Q.invPow2 (encodeInstr i).length) ++
     ((finRegs K).flatMap (fun r => (finArgs K).map (fun a => Instr.add r a))).map (fun i => Q.invPow2 (encodeInstr i).length))
    (((finRegs K).map Instr.read).map (fun i => Q.invPow2 (encodeInstr i).length))
  have hs2 := Q.sum_append
    (((finRegs K).flatMap (fun r => (finArgs K).map (fun a => Instr.set r a))).map (fun i => Q.invPow2 (encodeInstr i).length))
    (((finRegs K).flatMap (fun r => (finArgs K).map (fun a => Instr.add r a))).map (fun i => Q.invPow2 (encodeInstr i).length))
  -- Set sum
  have hset : Q.sum (((finRegs K).flatMap (fun r => (finArgs K).map (fun a => Instr.set r a))).map
                (fun i => Q.invPow2 (encodeInstr i).length)) ≈q
              Q.invPow2 2 * regWeightFin K * argWeightFin K := by
    have hf := Q.sum_flatMap (fun r => (finArgs K).map (fun a => Instr.set r a))
                             (fun i => Q.invPow2 (encodeInstr i).length) (finRegs K)
    refine Q.eqv_trans hf ?_
    have hinner : Q.sum ((finRegs K).map (fun r =>
        Q.sum (((finArgs K).map (fun a => Instr.set r a)).map (fun i => Q.invPow2 (encodeInstr i).length)))) ≈q
        Q.sum ((finRegs K).map (fun r => (Q.invPow2 2 * argWeightFin K) * Q.invPow2 (code1 r).length)) := by
      apply sum_map_eqv_congr
      intro r _
      rw [List.map_map]
      have h1 : Q.sum ((finArgs K).map ((fun i => Q.invPow2 (encodeInstr i).length) ∘ fun a => Instr.set r a)) ≈q
                Q.sum ((finArgs K).map (fun a => (Q.invPow2 2 * Q.invPow2 (code1 r).length) * Q.invPow2 (encodeArg a).length)) := by
        apply sum_map_eqv_congr
        intro a _
        simp only [Function.comp_def, encodeInstr, List.length_append, List.length_cons, List.length_nil]
        exact Q.eqv_trans (Q.invPow2_add (2 + (code1 r).length) (encodeArg a).length)
                          (Q.mul_eqv_congr (Q.invPow2_add 2 (code1 r).length) (Q.eqv_refl _))
      have h2 := Q.sum_map_mul_left (Q.invPow2 2 * Q.invPow2 (code1 r).length)
                                    (fun a => Q.invPow2 (encodeArg a).length) (finArgs K)
      have h3 := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 2 * Q.invPow2 (code1 r).length)) (finArgs_kraft K)
      have h4 : (Q.invPow2 2 * Q.invPow2 (code1 r).length) * argWeightFin K ≈q
                (Q.invPow2 2 * argWeightFin K) * Q.invPow2 (code1 r).length :=
        Q.eqv_trans (Q.mul_assoc_eqv _ _ _)
          (Q.eqv_trans (Q.mul_eqv_congr (Q.eqv_refl _) (Q.mul_comm_eqv _ _))
                       (Q.mul_assoc_eqv _ _ _).symm)
      exact Q.eqv_trans h1 (Q.eqv_trans h2 (Q.eqv_trans h3 h4))
    have houter := Q.sum_map_mul_left (Q.invPow2 2 * argWeightFin K)
                                      (fun r => Q.invPow2 (code1 r).length) (finRegs K)
    have hr := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 2 * argWeightFin K)) (finRegs_code1_kraft K)
    have hswap : (Q.invPow2 2 * argWeightFin K) * regWeightFin K ≈q
                 Q.invPow2 2 * regWeightFin K * argWeightFin K :=
      Q.eqv_trans (Q.mul_assoc_eqv _ _ _)
        (Q.eqv_trans (Q.mul_eqv_congr (Q.eqv_refl _) (Q.mul_comm_eqv _ _))
                     (Q.mul_assoc_eqv _ _ _).symm)
    exact Q.eqv_trans hinner (Q.eqv_trans houter (Q.eqv_trans hr hswap))
  -- Add sum
  have hadd : Q.sum (((finRegs K).flatMap (fun r => (finArgs K).map (fun a => Instr.add r a))).map
                (fun i => Q.invPow2 (encodeInstr i).length)) ≈q
              Q.invPow2 3 * regWeightFin K * argWeightFin K := by
    have hf := Q.sum_flatMap (fun r => (finArgs K).map (fun a => Instr.add r a))
                             (fun i => Q.invPow2 (encodeInstr i).length) (finRegs K)
    refine Q.eqv_trans hf ?_
    have hinner : Q.sum ((finRegs K).map (fun r =>
        Q.sum (((finArgs K).map (fun a => Instr.add r a)).map (fun i => Q.invPow2 (encodeInstr i).length)))) ≈q
        Q.sum ((finRegs K).map (fun r => (Q.invPow2 3 * argWeightFin K) * Q.invPow2 (code1 r).length)) := by
      apply sum_map_eqv_congr
      intro r _
      rw [List.map_map]
      have h1 : Q.sum ((finArgs K).map ((fun i => Q.invPow2 (encodeInstr i).length) ∘ fun a => Instr.add r a)) ≈q
                Q.sum ((finArgs K).map (fun a => (Q.invPow2 3 * Q.invPow2 (code1 r).length) * Q.invPow2 (encodeArg a).length)) := by
        apply sum_map_eqv_congr
        intro a _
        simp only [Function.comp_def, encodeInstr, List.length_append, List.length_cons, List.length_nil]
        exact Q.eqv_trans (Q.invPow2_add (3 + (code1 r).length) (encodeArg a).length)
                          (Q.mul_eqv_congr (Q.invPow2_add 3 (code1 r).length) (Q.eqv_refl _))
      have h2 := Q.sum_map_mul_left (Q.invPow2 3 * Q.invPow2 (code1 r).length)
                                    (fun a => Q.invPow2 (encodeArg a).length) (finArgs K)
      have h3 := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 3 * Q.invPow2 (code1 r).length)) (finArgs_kraft K)
      have h4 : (Q.invPow2 3 * Q.invPow2 (code1 r).length) * argWeightFin K ≈q
                (Q.invPow2 3 * argWeightFin K) * Q.invPow2 (code1 r).length :=
        Q.eqv_trans (Q.mul_assoc_eqv _ _ _)
          (Q.eqv_trans (Q.mul_eqv_congr (Q.eqv_refl _) (Q.mul_comm_eqv _ _))
                       (Q.mul_assoc_eqv _ _ _).symm)
      exact Q.eqv_trans h1 (Q.eqv_trans h2 (Q.eqv_trans h3 h4))
    have houter := Q.sum_map_mul_left (Q.invPow2 3 * argWeightFin K)
                                      (fun r => Q.invPow2 (code1 r).length) (finRegs K)
    have hr := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 3 * argWeightFin K)) (finRegs_code1_kraft K)
    have hswap : (Q.invPow2 3 * argWeightFin K) * regWeightFin K ≈q
                 Q.invPow2 3 * regWeightFin K * argWeightFin K :=
      Q.eqv_trans (Q.mul_assoc_eqv _ _ _)
        (Q.eqv_trans (Q.mul_eqv_congr (Q.eqv_refl _) (Q.mul_comm_eqv _ _))
                     (Q.mul_assoc_eqv _ _ _).symm)
    exact Q.eqv_trans hinner (Q.eqv_trans houter (Q.eqv_trans hr hswap))
  -- Read sum
  have hread : Q.sum (((finRegs K).map Instr.read).map (fun i => Q.invPow2 (encodeInstr i).length)) ≈q
               Q.invPow2 3 * regWeightFin K := by
    rw [List.map_map]
    have h1 : Q.sum ((finRegs K).map ((fun i => Q.invPow2 (encodeInstr i).length) ∘ Instr.read)) ≈q
              Q.sum ((finRegs K).map (fun r => Q.invPow2 3 * Q.invPow2 (code1 r).length)) := by
      apply sum_map_eqv_congr
      intro r _
      simp only [Function.comp_def, encodeInstr, List.length_append, List.length_cons, List.length_nil]
      exact Q.invPow2_add 3 (code1 r).length
    have h2 := Q.sum_map_mul_left (Q.invPow2 3) (fun r => Q.invPow2 (code1 r).length) (finRegs K)
    exact Q.eqv_trans h1 (Q.eqv_trans h2 (Q.mul_eqv_congr (Q.eqv_refl _) (finRegs_code1_kraft K)))
  exact Q.eqv_trans hs1 (Q.add_eqv_congr (Q.eqv_trans hs2 (Q.add_eqv_congr hset hadd)) hread)

/-! ### Every Zero-Jump Program Halts on All Bitstrings of Length `countRead p` -/

def allBits : Nat → List (List Bool)
  | 0 => [[]]
  | r + 1 => (allBits r).map (false :: ·) ++ (allBits r).map (true :: ·)

theorem allBits_nodup : ∀ r : Nat, (allBits r).Nodup
  | 0 => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | r + 1 => by
      apply nodup_append_disjoint
      · exact nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) (allBits_nodup r)
      · exact nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) (allBits_nodup r)
      · intro x hx hm
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨v, _, heq⟩ := List.mem_map.mp hm
        cases heq

theorem allBits_len : ∀ {r : Nat} {d : List Bool}, d ∈ allBits r → d.length = r
  | 0, d, h => by simp [allBits] at h; rw [h]; rfl
  | r + 1, d, h => by
      cases List.mem_append.mp h with
      | inl h1 =>
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
          simp [allBits_len hu]
      | inr h2 =>
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h2
          simp [allBits_len hu]

theorem allBits_kraft : ∀ r : Nat, bitKraftSum (allBits r) ≈q 1
  | 0 => by decide
  | r + 1 => by
      unfold allBits bitKraftSum
      rw [List.map_append]
      have hs := Q.sum_append (((allBits r).map (false :: ·)).map (fun s => Q.invPow2 s.length))
                              (((allBits r).map (true :: ·)).map (fun s => Q.invPow2 s.length))
      have hbranch : ∀ b : Bool,
          Q.sum (((allBits r).map (b :: ·)).map (fun s => Q.invPow2 s.length)) ≈q Q.invPow2 1 := by
        intro b
        rw [List.map_map]
        have h1 : Q.sum ((allBits r).map ((fun s => Q.invPow2 s.length) ∘ (b :: ·))) ≈q
                  Q.sum ((allBits r).map (fun s => Q.invPow2 1 * Q.invPow2 s.length)) := by
          apply sum_map_eqv_congr
          intro s _
          simp only [Function.comp_def, List.length_cons]
          have := Q.invPow2_add 1 s.length
          rw [Nat.add_comm] at this
          exact this
        have h2 := Q.sum_map_mul_left (Q.invPow2 1) (fun s : List Bool => Q.invPow2 s.length) (allBits r)
        have h3 := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 1)) (allBits_kraft r)
        exact Q.eqv_trans h1 (Q.eqv_trans h2 (Q.eqv_trans h3 (Q.mul_one_eqv _)))
      have htot := Q.eqv_trans hs (Q.add_eqv_congr (hbranch false) (hbranch true))
      exact Q.eqv_trans htot (by decide)

theorem sl_prog_runFuel_aux (pre : Prog) :
    ∀ (suf : Prog) (regs : Regs) (d : List Bool),
      (∀ i ∈ suf, isJeq i = false) →
      d.length = countRead suf →
      runFuel (pre ++ suf) (suf.length + 1) pre.length regs d = true
  | [], regs, d, _, hd => by
      cases d with
      | nil =>
          simp [runFuel, step]
      | cons _ _ => simp [countRead] at hd
  | i :: suf, regs, d, hsl, hd => by
      have hi : isJeq i = false := hsl i List.mem_cons_self
      have hsuf : ∀ j ∈ suf, isJeq j = false := fun j hj => hsl j (List.mem_cons_of_mem i hj)
      have hlt : pre.length < (pre ++ i :: suf).length := by simp
      have hget : (pre ++ i :: suf)[pre.length]'hlt = i := by simp
      have hreassoc : pre ++ i :: suf = (pre ++ [i]) ++ suf := by simp
      have hlen_next : (pre ++ [i]).length = pre.length + 1 := by simp
      cases i with
      | jeq _ _ _ => simp [isJeq] at hi
      | set r1 a2 =>
          simp only [List.length_cons, runFuel, step, hlt, ↓reduceDIte, hget]
          rw [hreassoc, ← hlen_next]
          exact sl_prog_runFuel_aux (pre ++ [.set r1 a2]) suf _ d hsuf hd
      | add r1 a2 =>
          simp only [List.length_cons, runFuel, step, hlt, ↓reduceDIte, hget]
          rw [hreassoc, ← hlen_next]
          exact sl_prog_runFuel_aux (pre ++ [.add r1 a2]) suf _ d hsuf hd
      | read r1 =>
          cases d with
          | nil => simp [countRead] at hd; omega
          | cons b rest =>
              simp only [List.length_cons, runFuel, step, hlt, ↓reduceDIte, hget]
              rw [hreassoc, ← hlen_next]
              have hd' : rest.length = countRead suf := by simp [countRead] at hd; omega
              exact sl_prog_runFuel_aux (pre ++ [.read r1]) suf _ rest hsuf hd'

theorem sl_prog_haltsOn {p : Prog} {d : List Bool}
    (hsl : ∀ i ∈ p, isJeq i = false) (hd : d.length = countRead p) : HaltsOn p d :=
  ⟨p.length + 1, sl_prog_runFuel_aux [] p Regs.init d hsl hd⟩

/-! ### Finite 0-`=` Program Family (`slProgsFin K M`) and 1-`=` Family (`jeq1ProgsFin K`) -/

def slProgsExact (K : Nat) : Nat → List Prog
  | 0 => [[]]
  | m + 1 => (finSLInstrs K).flatMap (fun i => (slProgsExact K m).map (i :: ·))

theorem slProgsExact_nodup (K : Nat) : ∀ m : Nat, (slProgsExact K m).Nodup
  | 0 => List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | m + 1 => by
      apply nodup_flatMap_disjoint _ (finSLInstrs_nodup K)
      · intro i _; exact nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) (slProgsExact_nodup K m)
      · intro i1 _ i2 _ hne p hp1 hp2
        obtain ⟨q1, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨q2, _, heq⟩ := List.mem_map.mp hp2
        exact hne (List.cons.inj heq).1.symm

theorem slProgsExact_len (K : Nat) : ∀ {m : Nat} {p : Prog}, p ∈ slProgsExact K m → p.length = m
  | 0, p, h => by simp [slProgsExact] at h; rw [h]; rfl
  | m + 1, p, h => by
      obtain ⟨i, _, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      simp [slProgsExact_len K hq]

theorem slProgsExact_no_jeq (K : Nat) : ∀ {m : Nat} {p : Prog}, p ∈ slProgsExact K m →
    ∀ i ∈ p, isJeq i = false
  | 0, p, h => by simp [slProgsExact] at h; rw [h]; intro i hi; exact absurd hi List.not_mem_nil
  | m + 1, p, h => by
      obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      intro i hi
      cases List.mem_cons.mp hi with
      | inl heq => subst heq; exact finSLInstrs_no_jeq K i hj
      | inr hmq => exact slProgsExact_no_jeq K hq i hmq

theorem slProgsExact_kraft (K : Nat) : ∀ m : Nat,
    progKraftSum (slProgsExact K m) ≈q Q.invPow2 3 * Q.pow (slWeightFin K) m
  | 0 => by
      simp only [slProgsExact, progKraftSum, List.map_cons, List.map_nil, Q.sum, Q.pow]
      have hlen : (encodeProg []).length = 3 := rfl
      rw [hlen]
      exact Q.eqv_trans (Q.add_zero_eqv _) (Q.mul_one_eqv _).symm
  | m + 1 => by
      unfold slProgsExact progKraftSum
      have hf := Q.sum_flatMap (fun i => (slProgsExact K m).map (i :: ·))
                               (fun p => Q.invPow2 (encodeProg p).length) (finSLInstrs K)
      refine Q.eqv_trans hf ?_
      have hinner : Q.sum ((finSLInstrs K).map (fun i =>
          Q.sum (((slProgsExact K m).map (i :: ·)).map (fun p => Q.invPow2 (encodeProg p).length)))) ≈q
          Q.sum ((finSLInstrs K).map (fun i =>
            (Q.invPow2 3 * Q.pow (slWeightFin K) m) * Q.invPow2 (encodeInstr i).length)) := by
        apply sum_map_eqv_congr
        intro i _
        rw [List.map_map]
        have h1 : Q.sum ((slProgsExact K m).map ((fun p => Q.invPow2 (encodeProg p).length) ∘ (i :: ·))) ≈q
                  Q.sum ((slProgsExact K m).map (fun q => Q.invPow2 (encodeInstr i).length * Q.invPow2 (encodeProg q).length)) := by
          apply sum_map_eqv_congr
          intro q _
          simp only [Function.comp_def, encodeProg_cons_len]
          exact Q.invPow2_add _ _
        have h2 := Q.sum_map_mul_left (Q.invPow2 (encodeInstr i).length)
                                      (fun q => Q.invPow2 (encodeProg q).length) (slProgsExact K m)
        have h3 := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 (encodeInstr i).length)) (slProgsExact_kraft K m)
        exact Q.eqv_trans h1 (Q.eqv_trans h2 (Q.eqv_trans h3 (Q.mul_comm_eqv _ _)))
      have houter := Q.sum_map_mul_left (Q.invPow2 3 * Q.pow (slWeightFin K) m)
                                        (fun i => Q.invPow2 (encodeInstr i).length) (finSLInstrs K)
      have hfi := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 3 * Q.pow (slWeightFin K) m)) (finSLInstrs_kraft K)
      have hreord : (Q.invPow2 3 * Q.pow (slWeightFin K) m) * slWeightFin K ≈q
                    Q.invPow2 3 * Q.pow (slWeightFin K) (m + 1) := by
        simp only [Q.pow]
        exact Q.eqv_trans (Q.mul_assoc_eqv _ _ _)
                          (Q.mul_eqv_congr (Q.eqv_refl _) (Q.mul_comm_eqv _ _))
      exact Q.eqv_trans hinner (Q.eqv_trans houter (Q.eqv_trans hfi hreord))

def slProgsFin (K : Nat) : Nat → List Prog
  | 0 => slProgsExact K 0
  | M + 1 => slProgsFin K M ++ slProgsExact K (M + 1)

theorem slProgsFin_len_le (K : Nat) : ∀ {M : Nat} {p : Prog}, p ∈ slProgsFin K M → p.length ≤ M
  | 0, p, h => by rw [slProgsExact_len K h]; exact Nat.le_refl 0
  | M + 1, p, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact Nat.le_trans (slProgsFin_len_le K h1) (Nat.le_succ M)
      | inr h2 => rw [slProgsExact_len K h2]; exact Nat.le_refl _

theorem slProgsFin_nodup (K : Nat) : ∀ M : Nat, (slProgsFin K M).Nodup
  | 0 => slProgsExact_nodup K 0
  | M + 1 => by
      apply nodup_append_disjoint (slProgsFin_nodup K M) (slProgsExact_nodup K (M + 1))
      intro p hp hm
      have h1 := slProgsFin_len_le K hp
      have h2 := slProgsExact_len K hm
      omega

theorem slProgsFin_no_jeq (K : Nat) : ∀ {M : Nat} {p : Prog}, p ∈ slProgsFin K M →
    ∀ i ∈ p, isJeq i = false
  | 0, _, h => slProgsExact_no_jeq K h
  | M + 1, _, h => by
      cases List.mem_append.mp h with
      | inl h1 => exact slProgsFin_no_jeq K h1
      | inr h2 => exact slProgsExact_no_jeq K h2

def slTotalWeight (K : Nat) : Nat → Q
  | 0 => Q.invPow2 3
  | M + 1 => slTotalWeight K M + Q.invPow2 3 * Q.pow (slWeightFin K) (M + 1)

theorem slProgsFin_kraft (K : Nat) : ∀ M : Nat,
    progKraftSum (slProgsFin K M) ≈q slTotalWeight K M
  | 0 => by
      have h := slProgsExact_kraft K 0
      exact Q.eqv_trans h (Q.mul_one_eqv _)
  | M + 1 => by
      unfold slProgsFin progKraftSum slTotalWeight
      rw [List.map_append]
      exact Q.eqv_trans (Q.sum_append _ _)
                        (Q.add_eqv_congr (slProgsFin_kraft K M) (slProgsExact_kraft K (M + 1)))

/-- Finite 1-`=` halting family: `0: = r1, a2, a3; 1: %` with `r1 ∈ finRegs K`,
    `a2 ∈ (finRegs K).filter (· ≠ 0)` (nonzero literal, falls through to `%` and halts on `[]`!). -/
def finPosLits (K : Nat) : List Arg :=
  ((finRegs K).filter (fun n => decide (0 < n))).map Arg.lit

theorem finPosLits_nodup (K : Nat) : (finPosLits K).Nodup :=
  nodup_map_of_inj (fun _ _ h => Arg.lit.inj h) (nodup_filter _ (finRegs_nodup K))

theorem finPosLits_kraft (K : Nat) (hK : 1 ≤ K) :
    argKraftSum (finPosLits K) + Q.invPow2 3 ≈q regWeightFin K := by
  have h0in : 0 ∈ finRegs K := by
    cases K with
    | zero => omega
    | succ m =>
        clear hK
        induction m with
        | zero =>
            simp [finRegs, levelNums]
        | succ k ih =>
            exact List.mem_append.mpr (Or.inl ih)
  have hsplit := Q.sum_filter_split (fun n => decide (0 < n))
                   (fun n => Q.invPow2 (code2 n).length) (finRegs K)
  have hzero_filt : (finRegs K).filter (fun n => !decide (0 < n)) = [0] := by
    have hnd := nodup_filter (fun n => !decide (0 < n)) (finRegs_nodup K)
    have hmem0 : 0 ∈ (finRegs K).filter (fun n => !decide (0 < n)) :=
      List.mem_filter.mpr ⟨h0in, by decide⟩
    have hall0 : ∀ x ∈ (finRegs K).filter (fun n => !decide (0 < n)), x = 0 := by
      intro x hx
      have h := (List.mem_filter.mp hx).2
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
      omega
    cases h : (finRegs K).filter (fun n => !decide (0 < n)) with
    | nil => rw [h] at hmem0; exact absurd hmem0 List.not_mem_nil
    | cons y ys =>
        have hy : y = 0 := hall0 y (h ▸ List.mem_cons_self)
        subst hy
        cases ys with
        | nil => rfl
        | cons z zs =>
            have hz : z = 0 := hall0 z (h ▸ List.mem_cons_of_mem 0 List.mem_cons_self)
            rw [h] at hnd
            have hnot := (List.nodup_cons.mp hnd).1
            exact absurd (hz ▸ List.mem_cons_self) hnot
  have hpos_eq : argKraftSum (finPosLits K) =
                 Q.sum (((finRegs K).filter (fun n => decide (0 < n))).map (fun n => Q.invPow2 (code2 n).length)) := by
    simp [argKraftSum, finPosLits, encodeArg, List.map_map, Function.comp_def]
  rw [hpos_eq]
  rw [hzero_filt] at hsplit
  simp only [List.map_cons, List.map_nil, Q.sum] at hsplit
  have hlen0 : (code2 0).length = 3 := rfl
  rw [hlen0] at hsplit
  have hstep := Q.eqv_trans (Q.add_eqv_congr (Q.eqv_refl _) (Q.add_zero_eqv (Q.invPow2 3)).symm) hsplit.symm
  exact Q.eqv_trans hstep (finRegs_code2_kraft K)

def jeq1FallthroughProgs (K : Nat) : List Prog :=
  (finRegs K).flatMap (fun r1 =>
    (finPosLits K).flatMap (fun a2 =>
      (finArgs K).map (fun a3 => [Instr.jeq r1 a2 a3])))

theorem jeq1FallthroughProgs_nodup (K : Nat) : (jeq1FallthroughProgs K).Nodup := by
  unfold jeq1FallthroughProgs
  apply nodup_flatMap_disjoint _ (finRegs_nodup K)
  · intro r1 _
    apply nodup_flatMap_disjoint _ (finPosLits_nodup K)
    · intro a2 _
      exact nodup_map_of_inj (fun _ _ h => (Instr.jeq.inj (List.cons.inj h).1).2.2) (finArgs_nodup K)
    · intro a2 _ a2' _ hne p hp1 hp2
      obtain ⟨a3, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨a3', _, heq⟩ := List.mem_map.mp hp2
      exact hne (Instr.jeq.inj (List.cons.inj heq).1).2.1.symm
  · intro r1 _ r1' _ hne p hp1 hp2
    obtain ⟨a2, _, hm1⟩ := List.mem_flatMap.mp hp1
    obtain ⟨a3, _, rfl⟩ := List.mem_map.mp hm1
    obtain ⟨a2', _, hm2⟩ := List.mem_flatMap.mp hp2
    obtain ⟨a3', _, heq⟩ := List.mem_map.mp hm2
    exact hne (Instr.jeq.inj (List.cons.inj heq).1).1.symm

theorem jeq1FallthroughProgs_halts (K : Nat) :
    ∀ p ∈ jeq1FallthroughProgs K, HaltsOn p [] := by
  intro p hp
  obtain ⟨r1, _, hm1⟩ := List.mem_flatMap.mp hp
  obtain ⟨a2, ha2, hm2⟩ := List.mem_flatMap.mp hm1
  obtain ⟨a3, _, rfl⟩ := List.mem_map.mp hm2
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp ha2
  have hpos : 0 < n := of_decide_eq_true (List.mem_filter.mp hn).2
  have hne : ¬ (0 = n) := by omega
  refine ⟨2, ?_⟩
  simp [runFuel, step, Regs.init, evalArg, hne]

theorem jeq1FallthroughProgs_has_jeq (K : Nat) :
    ∀ p ∈ jeq1FallthroughProgs K, ∃ i ∈ p, isJeq i = true := by
  intro p hp
  obtain ⟨r1, _, hm1⟩ := List.mem_flatMap.mp hp
  obtain ⟨a2, _, hm2⟩ := List.mem_flatMap.mp hm1
  obtain ⟨a3, _, rfl⟩ := List.mem_map.mp hm2
  exact ⟨Instr.jeq r1 a2 a3, List.mem_cons_self, rfl⟩

def posLitWeightFin (K : Nat) : Q :=
  ⟨3 * 2 ^ (K - 2) - 1, 2 ^ (K + 1), Nat.two_pow_pos (K + 1)⟩

theorem finPosLits_kraft_exact (K : Nat) (hK : 2 ≤ K) :
    argKraftSum (finPosLits K) ≈q posLitWeightFin K := by
  have h := finPosLits_kraft K (by omega)
  have hsum : posLitWeightFin K + Q.invPow2 3 ≈q regWeightFin K := by
    change ((3 * 2 ^ (K - 2) - 1) * 2 ^ 3 + 1 * 2 ^ (K + 1)) * 2 ^ (K + 1) =
           (2 ^ K - 1) * (2 ^ (K + 1) * 2 ^ 3)
    have hKeq : K = (K - 2) + 2 := by omega
    have hp1 : 2 ^ K = 4 * 2 ^ (K - 2) := by
      conv => lhs; rw [hKeq, Nat.pow_add, Nat.mul_comm]
    have hp2 : 2 ^ (K + 1) = 8 * 2 ^ (K - 2) := by rw [Nat.pow_succ, hp1]; omega
    have hpos : 1 ≤ 2 ^ (K - 2) := Nat.two_pow_pos (K - 2)
    have h1 : (3 * 2 ^ (K - 2) - 1) * 8 + 8 * 2 ^ (K - 2) = (4 * 2 ^ (K - 2) - 1) * 8 := by omega
    rw [← hp2, ← hp1] at h1
    have h8 : 2 ^ 3 = 8 := rfl
    rw [h8, Nat.one_mul, h1, Nat.mul_right_comm, Nat.mul_assoc]
  -- Cancel + Q.invPow2 3 from h and hsum
  have htrans := Q.eqv_trans h hsum.symm
  change (argKraftSum (finPosLits K)).num * (posLitWeightFin K).den =
         (posLitWeightFin K).num * (argKraftSum (finPosLits K)).den
  change ((argKraftSum (finPosLits K)).num * 2 ^ 3 + 1 * (argKraftSum (finPosLits K)).den) *
           ((posLitWeightFin K).den * 2 ^ 3) =
         ((posLitWeightFin K).num * 2 ^ 3 + 1 * (posLitWeightFin K).den) *
           ((argKraftSum (finPosLits K)).den * 2 ^ 3) at htrans
  have hpos8 : 0 < 2 ^ 3 := by decide
  -- Expand both sides and cancel common term
  rw [Nat.add_mul, Nat.add_mul] at htrans
  have hcomm : 1 * (argKraftSum (finPosLits K)).den * ((posLitWeightFin K).den * 2 ^ 3) =
               1 * (posLitWeightFin K).den * ((argKraftSum (finPosLits K)).den * 2 ^ 3) := by ac_rfl
  rw [hcomm] at htrans
  have hcancel := Nat.add_right_cancel htrans
  have hmul : (argKraftSum (finPosLits K)).num * (posLitWeightFin K).den * (2 ^ 3 * 2 ^ 3) =
              (posLitWeightFin K).num * (argKraftSum (finPosLits K)).den * (2 ^ 3 * 2 ^ 3) := by
    calc (argKraftSum (finPosLits K)).num * (posLitWeightFin K).den * (2 ^ 3 * 2 ^ 3)
        = (argKraftSum (finPosLits K)).num * 2 ^ 3 * ((posLitWeightFin K).den * 2 ^ 3) := by ac_rfl
      _ = (posLitWeightFin K).num * 2 ^ 3 * ((argKraftSum (finPosLits K)).den * 2 ^ 3) := hcancel
      _ = (posLitWeightFin K).num * (argKraftSum (finPosLits K)).den * (2 ^ 3 * 2 ^ 3) := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos hpos8 hpos8) hmul

theorem jeq1FallthroughProgs_kraft (K : Nat) (hK : 2 ≤ K) :
    progKraftSum (jeq1FallthroughProgs K) ≈q
      Q.invPow2 5 * regWeightFin K * posLitWeightFin K * argWeightFin K := by
  unfold jeq1FallthroughProgs progKraftSum
  have hf1 := Q.sum_flatMap
    (fun r1 => (finPosLits K).flatMap (fun a2 => (finArgs K).map (fun a3 => [Instr.jeq r1 a2 a3])))
    (fun p => Q.invPow2 (encodeProg p).length) (finRegs K)
  refine Q.eqv_trans hf1 ?_
  have hstep1 : Q.sum ((finRegs K).map (fun r1 =>
      Q.sum (((finPosLits K).flatMap (fun a2 => (finArgs K).map (fun a3 => [Instr.jeq r1 a2 a3]))).map
        (fun p => Q.invPow2 (encodeProg p).length)))) ≈q
      Q.sum ((finRegs K).map (fun r1 =>
        (Q.invPow2 5 * posLitWeightFin K * argWeightFin K) * Q.invPow2 (code1 r1).length)) := by
    apply sum_map_eqv_congr
    intro r1 _
    have hf2 := Q.sum_flatMap (fun a2 => (finArgs K).map (fun a3 => [Instr.jeq r1 a2 a3]))
                              (fun p => Q.invPow2 (encodeProg p).length) (finPosLits K)
    refine Q.eqv_trans hf2 ?_
    have hstep2 : Q.sum ((finPosLits K).map (fun a2 =>
        Q.sum (((finArgs K).map (fun a3 => [Instr.jeq r1 a2 a3])).map
          (fun p => Q.invPow2 (encodeProg p).length)))) ≈q
        Q.sum ((finPosLits K).map (fun a2 =>
          (Q.invPow2 5 * Q.invPow2 (code1 r1).length * argWeightFin K) * Q.invPow2 (encodeArg a2).length)) := by
      apply sum_map_eqv_congr
      intro a2 _
      rw [List.map_map]
      have h3 : Q.sum ((finArgs K).map ((fun p => Q.invPow2 (encodeProg p).length) ∘ fun a3 => [Instr.jeq r1 a2 a3])) ≈q
                Q.sum ((finArgs K).map (fun a3 =>
                  (Q.invPow2 5 * Q.invPow2 (code1 r1).length * Q.invPow2 (encodeArg a2).length) *
                  Q.invPow2 (encodeArg a3).length)) := by
        apply sum_map_eqv_congr
        intro a3 _
        simp only [Function.comp_def, encodeProg, encodeInstr, haltCode, List.flatMap_cons,
                   List.flatMap_nil, List.append_nil, List.length_append, List.length_cons, List.length_nil]
        have hlen : 2 + (code1 r1).length + (encodeArg a2).length + (encodeArg a3).length + 3 =
                    ((5 + (code1 r1).length) + (encodeArg a2).length) + (encodeArg a3).length := by omega
        rw [hlen]
        exact Q.eqv_trans (Q.invPow2_add _ _)
          (Q.mul_eqv_congr
            (Q.eqv_trans (Q.invPow2_add _ _) (Q.mul_eqv_congr (Q.invPow2_add 5 _) (Q.eqv_refl _)))
            (Q.eqv_refl _))
      have h4 := Q.sum_map_mul_left (Q.invPow2 5 * Q.invPow2 (code1 r1).length * Q.invPow2 (encodeArg a2).length)
                                    (fun a3 => Q.invPow2 (encodeArg a3).length) (finArgs K)
      have h5 := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 5 * Q.invPow2 (code1 r1).length * Q.invPow2 (encodeArg a2).length)) (finArgs_kraft K)
      have h6 : (Q.invPow2 5 * Q.invPow2 (code1 r1).length * Q.invPow2 (encodeArg a2).length) * argWeightFin K ≈q
                (Q.invPow2 5 * Q.invPow2 (code1 r1).length * argWeightFin K) * Q.invPow2 (encodeArg a2).length :=
        Q.eqv_trans (Q.mul_assoc_eqv _ _ _)
          (Q.eqv_trans (Q.mul_eqv_congr (Q.eqv_refl _) (Q.mul_comm_eqv _ _))
                       (Q.mul_assoc_eqv _ _ _).symm)
      exact Q.eqv_trans h3 (Q.eqv_trans h4 (Q.eqv_trans h5 h6))
    have houter2 := Q.sum_map_mul_left (Q.invPow2 5 * Q.invPow2 (code1 r1).length * argWeightFin K)
                                       (fun a2 => Q.invPow2 (encodeArg a2).length) (finPosLits K)
    have hp2 := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 5 * Q.invPow2 (code1 r1).length * argWeightFin K)) (finPosLits_kraft_exact K hK)
    have hreord2 : (Q.invPow2 5 * Q.invPow2 (code1 r1).length * argWeightFin K) * posLitWeightFin K ≈q
                   (Q.invPow2 5 * posLitWeightFin K * argWeightFin K) * Q.invPow2 (code1 r1).length := by
      have s1 := Q.mul_assoc_eqv (Q.invPow2 5) (Q.invPow2 (code1 r1).length) (argWeightFin K)
      have s2 := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 5)) (Q.mul_comm_eqv (Q.invPow2 (code1 r1).length) (argWeightFin K))
      have s3 := (Q.mul_assoc_eqv (Q.invPow2 5) (argWeightFin K) (Q.invPow2 (code1 r1).length)).symm
      have sa := Q.mul_eqv_congr (Q.eqv_trans s1 (Q.eqv_trans s2 s3)) (Q.eqv_refl (posLitWeightFin K))
      have sb := Q.mul_assoc_eqv (Q.invPow2 5 * argWeightFin K) (Q.invPow2 (code1 r1).length) (posLitWeightFin K)
      have sc := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 5 * argWeightFin K)) (Q.mul_comm_eqv (Q.invPow2 (code1 r1).length) (posLitWeightFin K))
      have sd := (Q.mul_assoc_eqv (Q.invPow2 5 * argWeightFin K) (posLitWeightFin K) (Q.invPow2 (code1 r1).length)).symm
      have se : (Q.invPow2 5 * argWeightFin K) * posLitWeightFin K ≈q Q.invPow2 5 * posLitWeightFin K * argWeightFin K :=
        Q.eqv_trans (Q.mul_assoc_eqv _ _ _)
          (Q.eqv_trans (Q.mul_eqv_congr (Q.eqv_refl _) (Q.mul_comm_eqv _ _))
                       (Q.mul_assoc_eqv _ _ _).symm)
      exact Q.eqv_trans sa (Q.eqv_trans sb (Q.eqv_trans sc (Q.eqv_trans sd (Q.mul_eqv_congr se (Q.eqv_refl _)))))
    exact Q.eqv_trans hstep2 (Q.eqv_trans houter2 (Q.eqv_trans hp2 hreord2))
  have houter1 := Q.sum_map_mul_left (Q.invPow2 5 * posLitWeightFin K * argWeightFin K)
                                     (fun r1 => Q.invPow2 (code1 r1).length) (finRegs K)
  have hr1 := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 5 * posLitWeightFin K * argWeightFin K)) (finRegs_code1_kraft K)
  have hreord1 : (Q.invPow2 5 * posLitWeightFin K * argWeightFin K) * regWeightFin K ≈q
                 Q.invPow2 5 * regWeightFin K * posLitWeightFin K * argWeightFin K := by
    have a1 := Q.mul_assoc_eqv (Q.invPow2 5 * posLitWeightFin K) (argWeightFin K) (regWeightFin K)
    have a2 := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 5 * posLitWeightFin K)) (Q.mul_comm_eqv (argWeightFin K) (regWeightFin K))
    have a3 := (Q.mul_assoc_eqv (Q.invPow2 5 * posLitWeightFin K) (regWeightFin K) (argWeightFin K)).symm
    have a4 : (Q.invPow2 5 * posLitWeightFin K) * regWeightFin K ≈q Q.invPow2 5 * regWeightFin K * posLitWeightFin K :=
      Q.eqv_trans (Q.mul_assoc_eqv _ _ _)
        (Q.eqv_trans (Q.mul_eqv_congr (Q.eqv_refl _) (Q.mul_comm_eqv _ _))
                     (Q.mul_assoc_eqv _ _ _).symm)
    exact Q.eqv_trans a1 (Q.eqv_trans a2 (Q.eqv_trans a3 (Q.mul_eqv_congr a4 (Q.eqv_refl _))))
  exact Q.eqv_trans hstep1 (Q.eqv_trans houter1 (Q.eqv_trans hr1 hreord1))

/-- **Theorem (`omega_ge_eleven_sixtyfourths`)**: Using the finite disjoint union of
    `slProgsFin 8 6` (0-`=` programs) and `jeq1FallthroughProgs 8` (1-`=` fall-through programs),
    we obtain a finite halting witness with `inputKraftSum S ≥ 11/64 = 0.171875`. -/
theorem omega_ge_eleven_sixtyfourths : OmegaGe (Q.mkPos 11 64) := by
  let K := 8
  let M := 6
  let S0 : List (Prog × List Bool) :=
    (slProgsFin K M).flatMap (fun p => (allBits (countRead p)).map (fun d => (p, d)))
  let S1 : List (Prog × List Bool) :=
    (jeq1FallthroughProgs K).map (fun p => (p, []))
  let S := S0 ++ S1
  have hS0nd : S0.Nodup := by
    apply nodup_flatMap_disjoint _ (slProgsFin_nodup K M)
    · intro p _; exact nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2) (allBits_nodup _)
    · intro p1 _ p2 _ hne x hx1 hx2
      obtain ⟨d1, _, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨d2, _, heq⟩ := List.mem_map.mp hx2
      exact hne (Prod.mk.inj heq).1.symm
  have hS1nd : S1.Nodup :=
    nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).1) (jeq1FallthroughProgs_nodup K)
  have hSnd : S.Nodup := by
    apply nodup_append_disjoint hS0nd hS1nd
    intro x hx0 hx1
    obtain ⟨p0, hp0, hm0⟩ := List.mem_flatMap.mp hx0
    obtain ⟨d0, _, rfl⟩ := List.mem_map.mp hm0
    obtain ⟨p1, hp1, heq⟩ := List.mem_map.mp hx1
    have hp_eq : p0 = p1 := (Prod.mk.inj heq).1.symm
    subst hp_eq
    obtain ⟨i, hi, hjeq⟩ := jeq1FallthroughProgs_has_jeq K p0 hp1
    have hno := slProgsFin_no_jeq K hp0 i hi
    rw [hno] at hjeq
    exact absurd hjeq (by decide)
  have hShalts : ∀ x ∈ S, HaltsOn x.1 x.2 := by
    intro x hx
    cases List.mem_append.mp hx with
    | inl hx0 =>
        obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp hx0
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
        exact sl_prog_haltsOn (slProgsFin_no_jeq K hp) (allBits_len hd)
    | inr hx1 =>
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx1
        exact jeq1FallthroughProgs_halts K p hp
  -- Exact Kraft sum of S0 ≈ slTotalWeight K M
  have hsum0 : inputKraftSum S0 ≈q slTotalWeight K M := by
    unfold S0 inputKraftSum
    have hf := Q.sum_flatMap (fun p => (allBits (countRead p)).map (fun d => (p, d)))
                             (fun x => Q.invPow2 ((encodeProg x.1).length + x.2.length))
                             (slProgsFin K M)
    refine Q.eqv_trans hf ?_
    have hinner : Q.sum ((slProgsFin K M).map (fun p =>
        Q.sum (((allBits (countRead p)).map (fun d => (p, d))).map
          (fun x => Q.invPow2 ((encodeProg x.1).length + x.2.length))))) ≈q
        progKraftSum (slProgsFin K M) := by
      apply sum_map_eqv_congr
      intro p _
      rw [List.map_map]
      have h1 : Q.sum ((allBits (countRead p)).map
                  ((fun x : Prog × List Bool => Q.invPow2 ((encodeProg x.1).length + x.2.length)) ∘ (fun d => (p, d)))) ≈q
                Q.sum ((allBits (countRead p)).map (fun d => Q.invPow2 (encodeProg p).length * Q.invPow2 d.length)) := by
        apply sum_map_eqv_congr
        intro d _
        exact Q.invPow2_add _ _
      have h2 := Q.sum_map_mul_left (Q.invPow2 (encodeProg p).length)
                                    (fun d : List Bool => Q.invPow2 d.length) (allBits (countRead p))
      have h3 := Q.mul_eqv_congr (Q.eqv_refl (Q.invPow2 (encodeProg p).length)) (allBits_kraft (countRead p))
      exact Q.eqv_trans h1 (Q.eqv_trans h2 (Q.eqv_trans h3 (Q.mul_one_eqv _)))
    exact Q.eqv_trans hinner (slProgsFin_kraft K M)
  -- Exact Kraft sum of S1 ≈ jeq1FallthroughProgs_kraft K
  have hsum1 : inputKraftSum S1 ≈q
               Q.invPow2 5 * regWeightFin K * posLitWeightFin K * argWeightFin K := by
    unfold S1 inputKraftSum
    rw [List.map_map]
    have heq : Q.sum ((jeq1FallthroughProgs K).map
                 ((fun x : Prog × List Bool => Q.invPow2 ((encodeProg x.1).length + x.2.length)) ∘ (fun p => (p, [])))) =
               progKraftSum (jeq1FallthroughProgs K) := by
      simp [progKraftSum, Function.comp_def]
    rw [heq]
    exact jeq1FallthroughProgs_kraft K (by decide)
  have hsumS : inputKraftSum S ≈q
               slTotalWeight K M + Q.invPow2 5 * regWeightFin K * posLitWeightFin K * argWeightFin K := by
    unfold S inputKraftSum
    rw [List.map_append]
    exact Q.eqv_trans (Q.sum_append _ _) (Q.add_eqv_congr hsum0 hsum1)
  have hnum : Q.mkPos 11 64 ≤
              slTotalWeight K M + Q.invPow2 5 * regWeightFin K * posLitWeightFin K * argWeightFin K := by
    decide
  exact ⟨S, ⟨hSnd, hShalts⟩, Q.le_trans hnum (Q.le_of_eqv hsumS.symm)⟩

/-- **MAIN THEOREM (`exact_initial_6_bits`)**:
    The halting probability `Ω_U` of Calude & Calude's universal prefix-free binary
    register machine `U` (`CDMTCS-369` / `CDMTCS-410`) satisfies:
      `11 / 64 ≤ Ω_U < 12 / 64`,
    certifying its exact first 6 binary bits as `0.001011...`. -/
theorem exact_initial_6_bits : ExactInitialBits 6 11 :=
  ⟨omega_ge_eleven_sixtyfourths, omega_lt_twelve_sixtyfourths⟩

#print axioms exact_initial_6_bits
#print axioms omega_le_one_fifth
#print axioms domU_prefix_free

end OmegaCaludeU
