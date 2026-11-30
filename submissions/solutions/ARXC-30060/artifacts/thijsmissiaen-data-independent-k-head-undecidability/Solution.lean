import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Mathlib.Computability.DFA
import Mathlib.Computability.TuringMachine.ToPartrec
import Mathlib.Computability.TuringMachine.StackTuringMachine
import Mathlib.Computability.TuringMachine.PostTuringMachine
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Resolution of Open Problem (2) of Holzer, Kutrib, and Malcher (arXiv:0906.3051v1)

## Problem Statement (ARXC-30060, Section 4.2, Open Problem 2)
"Consider decidability and complexity questions such as equivalence, non-emptiness, etc.
for $k$-head data-independent finite automata."

## Main Results
We establish the sharp decidability threshold for $k$-head data-independent (oblivious)
finite automata (`1DiDFA(k)`, `2DiDFA(k)`, `1DiNFA(k)`, `2DiNFA(k)`):

1. **Undecidability and Non-Semi-Decidability for all $k \ge 2$**:
   Even for the weakest model — one-way deterministic data-independent $k$-head finite
   automata (`1DiDFA(k)`, $k \ge 2$) — we construct an effective computable reduction
   from the Halting Problem using a fixed universal finite `TM0` machine and a
   2-head speed-1/2 vs speed-1 exponentially stretched configuration-history encoding.
   Consequently, for every $k \ge 2$ (for `1DiDFA(k)`, and immediately for `2DiDFA(k)`,
   `1DiNFA(k)`, `2DiNFA(k)`):
   - **Non-emptiness** is undecidable (`¬ComputablePred`) and RE-hard (in fact RE-complete).
   - **Emptiness** is undecidable and not semi-decidable (`¬REPred`).
   - **Universality** is undecidable and not semi-decidable (`¬REPred`).
   - **Equivalence** is undecidable and not semi-decidable (`¬REPred`).
   - **Inclusion** is undecidable and not semi-decidable (`¬REPred`).
   - **Finiteness** is undecidable and not semi-decidable (`¬REPred`).
   - **Infiniteness** is undecidable (`¬ComputablePred`).
   - **Regularity** is undecidable and not semi-decidable (`¬REPred`).

2. **Decidability for $k = 1$**:
   Every one-way 1-head deterministic finite automaton (and in particular every `1DiDFA(1)`)
   effectively compiles to an ordinary `DFA`, so its language is regular and its
   emptiness, non-emptiness, universality, equivalence, and inclusion problems are
   decidable (`ComputablePred`).
-/

namespace ARXC30060

open Computability Turing

/-! ## Section 1: Universal Finite TM0 Machine from Mathlib -/

section UniversalTM0

/-- The universal halting function on code indices: evaluates code `ofNat e` on input `0`. -/
def univPartFun (e : ℕ) : Part ℕ :=
  Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) 0

theorem univPartFun_partrec : Nat.Partrec univPartFun := by
  have h : Partrec univPartFun :=
    Nat.Partrec.Code.eval_part.comp (Computable.ofNat Nat.Partrec.Code) (Computable.const 0)
  exact Partrec.nat_iff.mp h

theorem univPartFun_not_computable : ¬ ComputablePred (fun e => (univPartFun e).Dom) := by
  intro h
  apply ComputablePred.halting_problem 0
  have hred : (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c 0).Dom) ≤₀
      (fun e => (univPartFun e).Dom) :=
    ⟨Encodable.encode, Computable.encode, fun c => by simp [univPartFun]⟩
  exact ComputablePred.computable_of_manyOneReducible hred h

theorem univPartFun_compl_not_re : ¬ REPred (fun e => ¬ (univPartFun e).Dom) := by
  intro h
  apply ComputablePred.halting_problem_not_re 0
  have hEq : (fun c : Nat.Partrec.Code => ¬ (Nat.Partrec.Code.eval c 0).Dom) =
      (fun c => ¬ (univPartFun (Encodable.encode c)).Dom) := by
    funext c
    simp [univPartFun]
  rw [hEq]
  exact h.comp Computable.encode

private theorem univPartFun_vec_partrec :
    Nat.Partrec' (fun v : List.Vector ℕ 1 => univPartFun v.head) := by
  have hv : Computable (fun v : List.Vector ℕ 1 => v.head) := by
    have hlen : PrimrecPred (fun l : List ℕ => l.length = 1) :=
      PrimrecRel.comp Primrec.eq Primrec.list_length (Primrec.const 1)
    have h1 : Primrec (fun v : List.Vector ℕ 1 => (v.1[0]?).getD 0) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (@Primrec.subtype_val (List ℕ) _ _ _ hlen) (Primrec.const 0))
        (Primrec.const 0)
    have hEq : (fun v : List.Vector ℕ 1 => v.head) =
        (fun v : List.Vector ℕ 1 => (v.1[0]?).getD 0) := by
      funext ⟨l, hl⟩
      cases l with
      | nil => simp at hl
      | cons a _ => rfl
    rw [hEq]
    exact h1.to_comp
  exact Nat.Partrec'.of_part ((Partrec.nat_iff.mpr univPartFun_partrec).comp hv)

/-- A fixed `ToPartrec.Code` computing `univPartFun`. -/
noncomputable def univToPartrecCode : ToPartrec.Code :=
  Classical.choose <| ToPartrec.Code.exists_code (n := 1)
    (f := fun v : List.Vector ℕ 1 => univPartFun v.head) univPartFun_vec_partrec

theorem univToPartrecCode_eval (e : ℕ) :
    univToPartrecCode.eval [e] = pure <$> univPartFun e :=
  Classical.choose_spec
    (ToPartrec.Code.exists_code (n := 1)
      (f := fun v : List.Vector ℕ 1 => univPartFun v.head) univPartFun_vec_partrec)
    ⟨[e], rfl⟩

/-- `K'` has 4 elements, so it is a `Fintype`. -/
instance : Fintype PartrecToTM2.K' where
  elems := {.main, .rev, .aux, .stack}
  complete x := by cases x <;> simp

/-- The fixed tape alphabet of the universal TM0 machine. -/
abbrev UnivΓ : Type := TM2to1.Γ' PartrecToTM2.K' (fun _ => PartrecToTM2.Γ')

noncomputable instance : DecidableEq UnivΓ := Classical.decEq _

/-- Bundled finite TM0 machine with finite state space and tape alphabet. -/
structure FinTM0 where
  Γ : Type
  Λ : Type
  [ΓFin : Fintype Γ]
  [ΓDec : DecidableEq Γ]
  [ΓInh : Inhabited Γ]
  [ΛFin : Fintype Λ]
  [ΛDec : DecidableEq Λ]
  [ΛInh : Inhabited Λ]
  M : TM0.Machine Γ Λ

/-- The input tape encoding for natural number `e` in `UnivΓ`. -/
def univInput (e : ℕ) : List UnivΓ :=
  TM2to1.trInit (K := PartrecToTM2.K') (Γ := fun _ => PartrecToTM2.Γ')
    PartrecToTM2.K'.main (PartrecToTM2.trList [e])

private noncomputable abbrev univΛ'Inh : Inhabited PartrecToTM2.Λ' :=
  ⟨PartrecToTM2.trNormal univToPartrecCode PartrecToTM2.Cont'.halt⟩

section UnivInh

noncomputable local instance (priority := high) : Inhabited PartrecToTM2.Λ' := univΛ'Inh

/-- Concrete finite state support for the universal `TM0` machine. -/
noncomputable def univTM0Supp : Finset (TM1to0.Λ' (TM2to1.tr PartrecToTM2.tr)) :=
  let S₂ := PartrecToTM2.codeSupp univToPartrecCode PartrecToTM2.Cont'.halt
  let S₁ := TM2to1.trSupp PartrecToTM2.tr S₂
  TM1to0.trStmts (TM2to1.tr PartrecToTM2.tr) S₁

/-- Fixed finite state space of the universal `TM0` machine. -/
abbrev UnivΛ : Type :=
  { q : TM1to0.Λ' (TM2to1.tr PartrecToTM2.tr) // q ∈ univTM0Supp }

noncomputable instance : DecidableEq UnivΛ := Classical.decEq _

noncomputable instance : Fintype UnivΛ := by
  classical exact inferInstance

private theorem univTM0_default_mem :
    (default : TM1to0.Λ' (TM2to1.tr PartrecToTM2.tr)) ∈ univTM0Supp := by
  classical
  let S₂ := PartrecToTM2.codeSupp univToPartrecCode PartrecToTM2.Cont'.halt
  have hSupp₂ : TM2.Supports PartrecToTM2.tr S₂ :=
    PartrecToTM2.tr_supports univToPartrecCode PartrecToTM2.Cont'.halt
  let M₁ := TM2to1.tr PartrecToTM2.tr
  let S₁ := TM2to1.trSupp PartrecToTM2.tr S₂
  have hSupp₁ : TM1.Supports M₁ S₁ := TM2to1.tr_supports PartrecToTM2.tr hSupp₂
  have hSupp₀ : TM0.Supports (TM1to0.tr M₁) (univTM0Supp : Set (TM1to0.Λ' M₁)) :=
    TM1to0.tr_supports M₁ hSupp₁
  exact Finset.mem_coe.mp hSupp₀.1

noncomputable instance : Inhabited UnivΛ := ⟨⟨default, univTM0_default_mem⟩⟩

private noncomputable def univIdΓ : PointedMap UnivΓ UnivΓ := ⟨id, rfl⟩

private noncomputable def univG₁ : PointedMap (TM1to0.Λ' (TM2to1.tr PartrecToTM2.tr)) UnivΛ :=
  letI : DecidableEq (TM1to0.Λ' (TM2to1.tr PartrecToTM2.tr)) := Classical.decEq _
  ⟨fun q => if h : q ∈ univTM0Supp then ⟨q, h⟩ else default, by
    show (if h : (default : TM1to0.Λ' _) ∈ univTM0Supp then (⟨default, h⟩ : UnivΛ) else default) = default
    split_ifs with h
    · rfl
    · exact absurd univTM0_default_mem h⟩

/-- Fixed finite-state universal `TM0` machine over `UnivΓ` and `UnivΛ`. -/
noncomputable def UnivMU : TM0.Machine UnivΓ UnivΛ :=
  let M₀ := TM1to0.tr (TM2to1.tr PartrecToTM2.tr)
  let g₂ : UnivΛ → TM1to0.Λ' (TM2to1.tr PartrecToTM2.tr) := Subtype.val
  M₀.map univIdΓ univIdΓ univG₁ g₂

/-- Halting of `UnivMU` on `univInput e` matches `(univPartFun e).Dom` exactly. -/
theorem univMU_eval_dom_iff (e : ℕ) :
    (TM0.eval UnivMU (univInput e)).Dom ↔ (univPartFun e).Dom := by
  classical
  let cU := univToPartrecCode
  let S₂ : Finset PartrecToTM2.Λ' := PartrecToTM2.codeSupp cU PartrecToTM2.Cont'.halt
  have hSupp₂ : TM2.Supports PartrecToTM2.tr S₂ := PartrecToTM2.tr_supports cU PartrecToTM2.Cont'.halt
  let M₁ := TM2to1.tr PartrecToTM2.tr
  let S₁ := TM2to1.trSupp PartrecToTM2.tr S₂
  have hSupp₁ : TM1.Supports M₁ S₁ := TM2to1.tr_supports PartrecToTM2.tr hSupp₂
  let M₀ := TM1to0.tr M₁
  have hSupp₀ : TM0.Supports M₀ (univTM0Supp : Set (TM1to0.Λ' M₁)) := TM1to0.tr_supports M₁ hSupp₁
  let g₂ : UnivΛ → TM1to0.Λ' M₁ := Subtype.val
  have hmap : (TM0.eval UnivMU (univInput e)).Dom ↔ (TM0.eval M₀ (univInput e)).Dom := by
    have hresp := TM0.Machine.map_respects M₀ univIdΓ univIdΓ univG₁ g₂ hSupp₀
      (fun _ => rfl) (fun q hq => by
        show (univG₁ q).val = q
        dsimp only [univG₁]
        split_ifs with h
        · rfl
        · exact absurd (Finset.mem_coe.mp hq) h)
    have hinit : (TM0.init (univInput e) : TM0.Cfg UnivΓ (TM1to0.Λ' M₁)).q ∈ (univTM0Supp : Set _) ∧
        TM0.Cfg.map univIdΓ univG₁ (TM0.init (univInput e)) =
        (TM0.init (univInput e) : TM0.Cfg UnivΓ UnivΛ) := by
      refine ⟨hSupp₀.1, ?_⟩
      have hmi := TM0.map_init (f₁ := univIdΓ) univG₁ (univInput e)
      simpa [univIdΓ, List.map_id] using hmi
    have hd := StateTransition.tr_eval_dom hresp hinit
    simpa [TM0.eval, UnivMU] using hd
  rw [hmap]
  have h10 : (TM0.eval M₀ (univInput e)).Dom ↔ (TM1.eval M₁ (univInput e)).Dom := by
    rw [TM1to0.tr_eval]
  rw [h10]
  have h21 : (TM1.eval M₁ (univInput e)).Dom ↔
      (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [e])).Dom :=
    TM2to1.tr_eval_dom PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [e])
  rw [h21]
  have hTM2 : (TM2.eval PartrecToTM2.tr PartrecToTM2.K'.main (PartrecToTM2.trList [e])).Dom ↔
      (cU.eval [e]).Dom := by
    have hInitEq : TM2.init (Γ := fun _ : PartrecToTM2.K' => PartrecToTM2.Γ')
        (Λ := PartrecToTM2.Λ') (σ := Option PartrecToTM2.Γ')
        PartrecToTM2.K'.main (PartrecToTM2.trList [e]) = PartrecToTM2.init cU [e] := by
      simp only [TM2.init, PartrecToTM2.init]
      congr 1
      funext k
      cases k <;> rfl
    have hev := PartrecToTM2.tr_eval cU [e]
    unfold TM2.eval
    rw [hInitEq, hev]
    rfl
  rw [hTM2, univToPartrecCode_eval e]
  rfl

end UnivInh

/-- Existence of a fixed finite-state `TM0` over `UnivΓ` whose halting on `univInput e`
    matches `(univPartFun e).Dom`. -/
theorem exists_univFinTM0 :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (_ : Inhabited Λ)
      (M : TM0.Machine UnivΓ Λ),
      ∀ e : ℕ, (TM0.eval M (univInput e)).Dom ↔ (univPartFun e).Dom :=
  ⟨UnivΛ, inferInstance, inferInstance, inferInstance, UnivMU, univMU_eval_dom_iff⟩

end UniversalTM0

/-! ## Section 2: Multi-Head Finite Automata (Definitions 1 & 5 of arXiv:0906.3051v1) -/

section MultiHeadAutomata

/-- Every function out of `Fin n` into a `Primcodable` type is primitive recursive. -/
theorem primrec_of_fin {n : ℕ} {β : Type*} [Primcodable β] (f : Fin n → β) : Primrec f := by
  cases n with
  | zero =>
    show Nat.Primrec (fun k => Encodable.encode ((Encodable.decode (α := Fin 0) k).map fun a => Encodable.encode (f a)))
    have hEq : (fun k : ℕ => Encodable.encode ((Encodable.decode (α := Fin 0) k).map fun a => Encodable.encode (f a))) =
        (fun _ : ℕ => Encodable.encode (none : Option ℕ)) := by
      funext k
      cases h : Encodable.decode (α := Fin 0) k with
      | none => rfl
      | some a => exact Fin.elim0 a
    rw [hEq]
    exact Nat.Primrec.const _
  | succ m =>
    have hEq : f = fun i : Fin (m + 1) => ((List.ofFn f)[i.val]?).getD (f 0) := by
      funext i
      rw [List.getElem?_eq_getElem (by simp), List.getElem_ofFn]
      rfl
    rw [hEq]
    have hval : Primrec (fun i : Fin (m + 1) => i.val) := by
      have : (fun i : Fin (m + 1) => i.val) = Encodable.encode := funext fun _ => rfl
      rw [this]
      exact Primrec.encode
    exact Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.const (List.ofFn f)) hval)
      (Primrec.const (f 0))

/-- Tape symbols: left endmarker `⊳`, input symbol `a ∈ A`, or right endmarker `⊲`. -/
inductive TapeSym (A : Type*) where
  | leftEnd
  | sym (a : A)
  | rightEnd
  deriving DecidableEq, Repr

/-- Equivalence `TapeSym A ≃ Option (Option A)` giving `Fintype` automatically. -/
def TapeSym.equivOption (A : Type*) : TapeSym A ≃ Option (Option A) where
  toFun
    | .leftEnd => none
    | .rightEnd => some none
    | .sym a => some (some a)
  invFun
    | none => .leftEnd
    | some none => .rightEnd
    | some (some a) => .sym a
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | a <;> rfl

instance {A : Type*} [Fintype A] : Fintype (TapeSym A) :=
  Fintype.ofEquiv _ (TapeSym.equivOption A).symm

/-- Head movement directions: `-1` (left), `0` (stay), `+1` (right). -/
inductive MoveDir where
  | left
  | stay
  | right
  deriving DecidableEq, Repr

def MoveDir.equivFin : MoveDir ≃ Fin 3 where
  toFun
    | .left => 0
    | .stay => 1
    | .right => 2
  invFun i := match i.val with
    | 0 => .left
    | 1 => .stay
    | _ => .right
  left_inv x := by cases x <;> rfl
  right_inv i := match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl

instance : Fintype MoveDir := Fintype.ofEquiv _ MoveDir.equivFin.symm
instance : Primcodable MoveDir := Primcodable.ofEquiv (Fin 3) MoveDir.equivFin

/-- Endmarker movement restriction (Definition 1, lines 226–228 of arXiv:0906.3051v1):
    heads cannot move left off `⊳` or right off `⊲`. -/
def MoveDir.validFor {A : Type*} : TapeSym A → MoveDir → Bool
  | .leftEnd, .left => false
  | .rightEnd, .right => false
  | _, _ => true

/-- Apply a movement direction to a tape position in `{0, …, n + 1}`. -/
def MoveDir.stepPos (n : ℕ) (p : Fin (n + 2)) : MoveDir → Fin (n + 2)
  | .left => ⟨p.val - 1, by omega⟩
  | .stay => p
  | .right => if h : p.val + 1 < n + 2 then ⟨p.val + 1, h⟩ else p

/-- Read the tape `⊳ w ⊲` at position `p ∈ {0, …, |w| + 1}` (Definition 1, lines 237–239). -/
def tapeRead {A : Type*} (w : List A) (p : Fin (w.length + 2)) : TapeSym A :=
  if h0 : p.val = 0 then
    .leftEnd
  else if h1 : p.val = w.length + 1 then
    .rightEnd
  else
    .sym (w[p.val - 1]'(by omega))

theorem tapeRead_zero {A : Type*} (w : List A) :
    tapeRead w ⟨0, by omega⟩ = .leftEnd := by
  simp [tapeRead]

theorem tapeRead_end {A : Type*} (w : List A) :
    tapeRead w ⟨w.length + 1, by omega⟩ = .rightEnd := by
  simp [tapeRead]

theorem tapeRead_mid {A : Type*} (w : List A) (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ w.length) :
    tapeRead w ⟨i, by omega⟩ = .sym (w[i - 1]'(by omega)) := by
  have hn0 : i ≠ 0 := by omega
  have hne : i ≠ w.length + 1 := by omega
  simp [tapeRead, hn0, hne]

/-- Concrete finite descriptor for a deterministic two-way `k`-head finite automaton (`2DFA(k)`),
    with state set `{0, …, numStates - 1}`, initial state `init`, accepting mask `accept`,
    and transition table `trans` indexed by state and `Fintype.equivFin (Fin k → TapeSym A)`. -/
structure MHDFA (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) where
  numStates : ℕ
  init : ℕ
  accept : List Bool
  trans : List (List (Option (ℕ × List MoveDir)))

def MHDFA.equivTuple (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) :
    MHDFA A k ≃ ℕ × ℕ × List Bool × List (List (Option (ℕ × List MoveDir))) where
  toFun M := (M.numStates, M.init, M.accept, M.trans)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) : Primcodable (MHDFA A k) :=
  Primcodable.ofEquiv _ (MHDFA.equivTuple A k)

namespace MHDFA

variable {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}

/-- Fixed enumeration of `k`-tuples of tape symbols used to index transition rows. -/
noncomputable def symTupleEquiv (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) :
    (Fin k → TapeSym A) ≃ Fin (Fintype.card (Fin k → TapeSym A)) :=
  Fintype.equivFin (Fin k → TapeSym A)

/-- Transition function `δ(s, (a₁, …, aₖ))` decoded from the table. -/
noncomputable def delta (M : MHDFA A k) (s : ℕ) (syms : Fin k → TapeSym A) :
    Option (ℕ × (Fin k → MoveDir)) :=
  let idx := (symTupleEquiv A k syms).val
  match ((M.trans[s]?).getD [])[idx]?.join with
  | none => none
  | some (s', dlist) => some (s', fun i => dlist.getD i.val .stay)

/-- Accepting predicate `s ∈ F`. -/
def isAccept (M : MHDFA A k) (s : ℕ) : Bool :=
  M.accept.getD s false

/-- Structural validity of a `2DFA(k)` descriptor (Definition 1):
    nonempty state set, valid initial state, target states in range, and endmarker safety. -/
def IsValid (M : MHDFA A k) : Prop :=
  0 < M.numStates ∧
  M.init < M.numStates ∧
  ∀ s syms s' dirs, s < M.numStates → M.delta s syms = some (s', dirs) →
    s' < M.numStates ∧ ∀ i, (dirs i).validFor (syms i) = true

/-- One-way condition (`1DFA(k)`, lines 269–272): heads never move left. -/
def IsOneWay (M : MHDFA A k) : Prop :=
  ∀ s syms s' dirs, M.delta s syms = some (s', dirs) → ∀ i, dirs i ≠ .left

/-- Initial head positions `(1, …, 1)` (line 240). -/
def initPos (n : ℕ) : Fin k → Fin (n + 2) :=
  fun _ => ⟨1, by omega⟩

/-- Single computation step `⊢` (lines 245–248). -/
noncomputable def step (M : MHDFA A k) (w : List A)
    (c : ℕ × (Fin k → Fin (w.length + 2))) : Option (ℕ × (Fin k → Fin (w.length + 2))) :=
  match M.delta c.1 (fun i => tapeRead w (c.2 i)) with
  | none => none
  | some (s', dirs) => some (s', fun i => (dirs i).stepPos w.length (c.2 i))

/-- Configuration at step `t` starting from `(M.init, (1, …, 1))`. -/
noncomputable def run (M : MHDFA A k) (w : List A) :
    ℕ → Option (ℕ × (Fin k → Fin (w.length + 2)))
  | 0 => some (M.init, initPos w.length)
  | t + 1 => (M.run w t).bind (M.step w)

/-- Acceptance (lines 259–263): reaches a halting configuration in an accepting state. -/
def Accepts (M : MHDFA A k) (w : List A) : Prop :=
  ∃ t s p, M.run w t = some (s, p) ∧ M.step w (s, p) = none ∧ M.isAccept s = true

/-- Language `L(M)` accepted by `M`. -/
def language (M : MHDFA A k) : Set (List A) :=
  { w | M.Accepts w }

/-- Data-independence / obliviousness (Definition 5, lines 884–889):
    the position of every input head `i` after step `t` on input `w` (and whether the
    computation is still active at step `t`) depends only on `|w|`, `i`, and `t`. -/
def IsDataIndependent (M : MHDFA A k) : Prop :=
  ∃ f : (n : ℕ) → Fin k → ℕ → Option ℕ,
    ∀ (w : List A) (t : ℕ) (i : Fin k),
      (M.run w t).map (fun c => (c.2 i).val) = f w.length i t

/-- Every automaton that halts on all inputs has a deterministic complement obtained
    by flipping `accept`. -/
def HaltsOnAll (M : MHDFA A k) : Prop :=
  ∀ w : List A, ∃ t s p, M.run w t = some (s, p) ∧ M.step w (s, p) = none

/-- Complement descriptor: flips acceptance on states `0, …, numStates - 1`. -/
def complement (M : MHDFA A k) : MHDFA A k where
  numStates := M.numStates
  init := M.init
  accept := (List.range M.numStates).map (fun s => !(M.accept.getD s false))
  trans := M.trans

theorem complement_computable : Computable (complement (A := A) (k := k)) := by
  have h : Primrec (complement (A := A) (k := k)) := by
    have he : Primrec (MHDFA.equivTuple A k) := @Primrec.of_equiv _ inferInstance _ (MHDFA.equivTuple A k)
    have hs : Primrec (MHDFA.equivTuple A k).symm := @Primrec.of_equiv_symm _ inferInstance _ (MHDFA.equivTuple A k)
    have hnum : Primrec (fun M : MHDFA A k => M.numStates) :=
      Primrec.fst.comp he
    have hinit : Primrec (fun M : MHDFA A k => M.init) :=
      Primrec.fst.comp (Primrec.snd.comp he)
    have hacc : Primrec (fun M : MHDFA A k => M.accept) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp he))
    have htr : Primrec (fun M : MHDFA A k => M.trans) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp he))
    have hacc' : Primrec (fun M : MHDFA A k =>
        (List.range M.numStates).map (fun s => !(M.accept.getD s false))) := by
      refine Primrec.list_map (Primrec.list_range.comp hnum) ?_
      refine Primrec.not.comp ?_
      have hget : Primrec (fun p : MHDFA A k × ℕ => (p.1.accept[p.2]?).getD false) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (hacc.comp Primrec.fst) Primrec.snd)
          (Primrec.const false)
      exact Primrec.of_eq hget (fun p => by simp [List.getD_eq_getElem?_getD])
    exact hs.comp (Primrec.pair hnum (Primrec.pair hinit (Primrec.pair hacc' htr)))
  exact h.to_comp

theorem run_unique_halt (M : MHDFA A k) (w : List A) {t₁ t₂ s₁ s₂ p₁ p₂}
    (h1 : M.run w t₁ = some (s₁, p₁)) (hs1 : M.step w (s₁, p₁) = none)
    (h2 : M.run w t₂ = some (s₂, p₂)) (hs2 : M.step w (s₂, p₂) = none) :
    t₁ = t₂ ∧ s₁ = s₂ ∧ p₁ = p₂ := by
  have hnone : ∀ {t s p d}, M.run w t = some (s, p) → M.step w (s, p) = none →
      M.run w (t + d + 1) = none := by
    intro t s p d hr hs
    induction d with
    | zero => simp [run, hr, hs]
    | succ d ih =>
      show (M.run w (t + d + 1)).bind (M.step w) = none
      rw [ih]; rfl
  by_cases hlt : t₁ < t₂
  · have : M.run w t₂ = none := by
      have heq : t₂ = t₁ + (t₂ - t₁ - 1) + 1 := by omega
      rw [heq]; exact hnone h1 hs1
    rw [this] at h2; cases h2
  · by_cases hgt : t₂ < t₁
    · have : M.run w t₁ = none := by
        have heq : t₁ = t₂ + (t₁ - t₂ - 1) + 1 := by omega
        rw [heq]; exact hnone h2 hs2
      rw [this] at h1; cases h1
    · have ht : t₁ = t₂ := by omega
      subst ht
      rw [h1] at h2
      injection h2 with hpair
      injection hpair with hs hp
      exact ⟨rfl, hs, hp⟩

theorem run_state_lt {M : MHDFA A k} (hV : M.IsValid) (w : List A) :
    ∀ t s p, M.run w t = some (s, p) → s < M.numStates := by
  intro t
  induction t with
  | zero =>
    intro s p hr
    simp only [run, Option.some.injEq, Prod.mk.injEq] at hr
    rw [← hr.1]; exact hV.2.1
  | succ t ih =>
    intro s p hr
    simp only [run, Option.bind_eq_some_iff] at hr
    rcases hr with ⟨⟨s₀, p₀⟩, hr₀, hst⟩
    have hs₀ := ih s₀ p₀ hr₀
    unfold step at hst
    cases hd : M.delta s₀ (fun i => tapeRead w (p₀ i)) with
    | none => simp [hd] at hst
    | some val =>
      rcases val with ⟨s', dirs⟩
      simp only [hd, Option.some.injEq, Prod.mk.injEq] at hst
      rw [← hst.1]
      exact (hV.2.2 s₀ _ s' dirs hs₀ hd).1

theorem complement_valid {M : MHDFA A k} (hV : M.IsValid) : M.complement.IsValid := hV
theorem complement_oneWay {M : MHDFA A k} (hO : M.IsOneWay) : M.complement.IsOneWay := hO
theorem complement_run (M : MHDFA A k) (w : List A) (t : ℕ) :
    M.complement.run w t = M.run w t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    show (M.complement.run w t).bind (M.complement.step w) = (M.run w t).bind (M.step w)
    rw [ih]
    rfl

theorem complement_dataIndependent {M : MHDFA A k} (hD : M.IsDataIndependent) :
    M.complement.IsDataIndependent := by
  rcases hD with ⟨f, hf⟩
  exact ⟨f, fun w t i => by rw [complement_run]; exact hf w t i⟩

theorem complement_language {M : MHDFA A k} (hV : M.IsValid) (hH : M.HaltsOnAll) :
    M.complement.language = M.languageᶜ := by
  ext w
  simp only [Set.mem_compl_iff, language, Set.mem_ofPred_eq, Accepts]
  obtain ⟨t₀, s₀, p₀, hr₀, hs₀⟩ := hH w
  have hlt : s₀ < M.numStates := run_state_lt hV w t₀ s₀ p₀ hr₀
  have hacc : M.complement.isAccept s₀ = !(M.isAccept s₀) := by
    simp [isAccept, complement, List.getD_eq_getElem?_getD, hlt]
  constructor
  · rintro ⟨t, s, p, hr, hs, ha⟩ ⟨t', s', p', hr', hs', ha'⟩
    rw [complement_run] at hr
    have hst : M.step w (s, p) = none := hs
    obtain ⟨_, rfl, _⟩ := run_unique_halt M w hr hst hr₀ hs₀
    obtain ⟨_, rfl, _⟩ := run_unique_halt M w hr' hs' hr₀ hs₀
    rw [hacc] at ha
    rw [ha'] at ha
    simp at ha
  · intro hnot
    refine ⟨t₀, s₀, p₀, ?_, hs₀, ?_⟩
    · rw [complement_run]; exact hr₀
    · rw [hacc]
      cases ha : M.isAccept s₀
      · rfl
      · exfalso; exact hnot ⟨t₀, s₀, p₀, hr₀, hs₀, ha⟩

/-- Empty-language `1DiDFA(k)` that immediately halts and rejects on every input. -/
def emptyAut (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) : MHDFA A k where
  numStates := 1
  init := 0
  accept := [false]
  trans := [[]]

theorem emptyAut_valid : (emptyAut A k).IsValid := by
  refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, ?_⟩
  intro s syms s' dirs _ hd
  unfold delta emptyAut at hd
  cases s <;> simp at hd

theorem emptyAut_oneWay : (emptyAut A k).IsOneWay := by
  intro s syms s' dirs hd
  unfold delta emptyAut at hd
  cases s <;> simp at hd

theorem emptyAut_dataIndependent : (emptyAut A k).IsDataIndependent := by
  refine ⟨fun _ _ t => if t = 0 then some 1 else none, ?_⟩
  intro w t i
  cases t with
  | zero => simp [run, initPos]
  | succ t =>
    have h1 : (emptyAut A k).run w 1 = none := by
      simp [run, step, delta, emptyAut]
    have hge : ∀ m, (emptyAut A k).run w (m + 1) = none := by
      intro m
      induction m with
      | zero => exact h1
      | succ m ih =>
        show ((emptyAut A k).run w (m + 1)).bind ((emptyAut A k).step w) = none
        rw [ih]; rfl
    simp [hge t]

theorem emptyAut_language : (emptyAut A k).language = ∅ := by
  ext w
  simp only [language, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, Accepts, not_exists,
    not_and]
  intro t s p hr _
  have hlt := run_state_lt (emptyAut_valid (A := A) (k := k)) w t s p hr
  have hs : s = 0 := by simp [emptyAut] at hlt; omega
  subst hs
  simp [isAccept, emptyAut]

end MHDFA

/-- Nondeterministic two-way `k`-head finite automaton (`2NFA(k)`, Definition 1):
    each table entry holds a list of successor `(state, directions)` pairs. -/
structure MHNFA (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) where
  numStates : ℕ
  init : ℕ
  accept : List Bool
  trans : List (List (List (ℕ × List MoveDir)))

def MHNFA.equivTuple (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) :
    MHNFA A k ≃ ℕ × ℕ × List Bool × List (List (List (ℕ × List MoveDir))) where
  toFun M := (M.numStates, M.init, M.accept, M.trans)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) : Primcodable (MHNFA A k) :=
  Primcodable.ofEquiv _ (MHNFA.equivTuple A k)

namespace MHNFA

variable {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}

noncomputable def delta (M : MHNFA A k) (s : ℕ) (syms : Fin k → TapeSym A) :
    List (ℕ × (Fin k → MoveDir)) :=
  let idx := (MHDFA.symTupleEquiv A k syms).val
  (((M.trans[s]?).getD [])[idx]?.getD []).map fun p => (p.1, fun i => p.2.getD i.val .stay)

def isAccept (M : MHNFA A k) (s : ℕ) : Bool :=
  M.accept.getD s false

def IsValid (M : MHNFA A k) : Prop :=
  0 < M.numStates ∧
  M.init < M.numStates ∧
  ∀ s syms s' dirs, s < M.numStates → (s', dirs) ∈ M.delta s syms →
    s' < M.numStates ∧ ∀ i, (dirs i).validFor (syms i) = true

def IsOneWay (M : MHNFA A k) : Prop :=
  ∀ s syms s' dirs, (s', dirs) ∈ M.delta s syms → ∀ i, dirs i ≠ .left

def StepRel (M : MHNFA A k) (w : List A)
    (c₁ c₂ : ℕ × (Fin k → Fin (w.length + 2))) : Prop :=
  ∃ dirs, (c₂.1, dirs) ∈ M.delta c₁.1 (fun i => tapeRead w (c₁.2 i)) ∧
    c₂.2 = fun i => (dirs i).stepPos w.length (c₁.2 i)

inductive RunN (M : MHNFA A k) (w : List A) :
    ℕ → ℕ × (Fin k → Fin (w.length + 2)) → Prop
  | zero : RunN M w 0 (M.init, MHDFA.initPos w.length)
  | succ {t c₁ c₂} : RunN M w t c₁ → M.StepRel w c₁ c₂ → RunN M w (t + 1) c₂

def Accepts (M : MHNFA A k) (w : List A) : Prop :=
  ∃ t s p, M.RunN w t (s, p) ∧
    M.delta s (fun i => tapeRead w (p i)) = [] ∧ M.isAccept s = true

def language (M : MHNFA A k) : Set (List A) :=
  { w | M.Accepts w }

/-- Data-independence for nondeterministic `k`-head FA (Definition 5):
    at every step `t` of every computation on `w`, head `i` is at position `f |w| i t`. -/
def IsDataIndependent (M : MHNFA A k) : Prop :=
  ∃ f : (n : ℕ) → Fin k → ℕ → ℕ,
    ∀ (w : List A) (t : ℕ) (s : ℕ) (p : Fin k → Fin (w.length + 2)),
      M.RunN w t (s, p) → ∀ i, (p i).val = f w.length i t

/-- Canonical embedding of deterministic `MHDFA` into nondeterministic `MHNFA`. -/
def ofDFA (M : MHDFA A k) : MHNFA A k where
  numStates := M.numStates
  init := M.init
  accept := M.accept
  trans := M.trans.map fun row => row.map fun opt => opt.toList

theorem ofDFA_computable : Computable (ofDFA (A := A) (k := k)) := by
  have h : Primrec (ofDFA (A := A) (k := k)) := by
    have he : Primrec (MHDFA.equivTuple A k) := @Primrec.of_equiv _ inferInstance _ (MHDFA.equivTuple A k)
    have hs : Primrec (MHNFA.equivTuple A k).symm := @Primrec.of_equiv_symm _ inferInstance _ (MHNFA.equivTuple A k)
    have hnum : Primrec (fun M : MHDFA A k => M.numStates) :=
      Primrec.fst.comp he
    have hinit : Primrec (fun M : MHDFA A k => M.init) :=
      Primrec.fst.comp (Primrec.snd.comp he)
    have hacc : Primrec (fun M : MHDFA A k => M.accept) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp he))
    have htr : Primrec (fun M : MHDFA A k => M.trans) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp he))
    have hopt : Primrec (fun o : Option (ℕ × List MoveDir) => o.toList) := by
      have h1 : Primrec (fun o : Option (ℕ × List MoveDir) =>
          (o.map (fun x => [x])).getD ([] : List (ℕ × List MoveDir))) :=
        Primrec.option_getD.comp
          (Primrec.option_map Primrec.id (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
          (Primrec.const [])
      exact Primrec.of_eq h1 (fun o => by cases o <;> rfl)
    have htr' : Primrec (fun M : MHDFA A k =>
        M.trans.map fun row => row.map fun opt => opt.toList) :=
      Primrec.list_map htr <|
        Primrec.list_map Primrec.snd (hopt.comp Primrec.snd)
    exact hs.comp (Primrec.pair hnum (Primrec.pair hinit (Primrec.pair hacc htr')))
  exact h.to_comp

theorem ofDFA_delta (M : MHDFA A k) (s : ℕ) (syms : Fin k → TapeSym A) :
    (ofDFA M).delta s syms = (M.delta s syms).toList := by
  unfold delta MHDFA.delta ofDFA
  cases hs : M.trans[s]? with
  | none =>
    simp [hs]
  | some row =>
    simp only [List.getElem?_map, hs, Option.map_some, Option.getD_some]
    cases hi : row[(MHDFA.symTupleEquiv A k syms).val]? with
    | none => simp
    | some opt =>
      cases opt <;> simp

theorem ofDFA_valid {M : MHDFA A k} (hV : M.IsValid) : (ofDFA M).IsValid := by
  refine ⟨hV.1, hV.2.1, ?_⟩
  intro s syms s' dirs hs hmem
  rw [ofDFA_delta, Option.mem_toList] at hmem
  exact hV.2.2 s syms s' dirs hs hmem

theorem ofDFA_oneWay {M : MHDFA A k} (hO : M.IsOneWay) : (ofDFA M).IsOneWay := by
  intro s syms s' dirs hmem
  rw [ofDFA_delta, Option.mem_toList] at hmem
  exact hO s syms s' dirs hmem

theorem ofDFA_runN_iff (M : MHDFA A k) (w : List A) (t : ℕ)
    (c : ℕ × (Fin k → Fin (w.length + 2))) :
    (ofDFA M).RunN w t c ↔ M.run w t = some c := by
  induction t generalizing c with
  | zero =>
    constructor
    · intro h; cases h; rfl
    · intro h; simp only [MHDFA.run, Option.some.injEq] at h; subst h; exact RunN.zero
  | succ t ih =>
    constructor
    · intro h
      cases h with
      | succ h1 hst =>
        have hr := (ih _).mp h1
        rcases hst with ⟨dirs, hmem, hp⟩
        rw [ofDFA_delta, Option.mem_toList] at hmem
        simp only [MHDFA.run, hr, Option.bind_some, MHDFA.step, hmem]
        congr 1
        exact Prod.ext rfl hp.symm
    · intro h
      simp only [MHDFA.run, Option.bind_eq_some_iff] at h
      rcases h with ⟨c₁, hr₁, hst⟩
      refine RunN.succ ((ih c₁).mpr hr₁) ?_
      unfold MHDFA.step at hst
      cases hd : M.delta c₁.1 (fun i => tapeRead w (c₁.2 i)) with
      | none => simp [hd] at hst
      | some val =>
        rcases val with ⟨s', dirs⟩
        simp only [hd, Option.some.injEq] at hst
        subst hst
        refine ⟨dirs, ?_, rfl⟩
        rw [ofDFA_delta, hd]
        simp

theorem ofDFA_dataIndependent {M : MHDFA A k} (hD : M.IsDataIndependent) :
    (ofDFA M).IsDataIndependent := by
  rcases hD with ⟨f, hf⟩
  refine ⟨fun n i t => (f n i t).getD 0, ?_⟩
  intro w t s p hr i
  have hrun := (ofDFA_runN_iff M w t (s, p)).mp hr
  have hfi := hf w t i
  rw [hrun] at hfi
  simp only [Option.map_some] at hfi
  dsimp
  rw [← hfi]
  rfl

theorem ofDFA_language (M : MHDFA A k) : (ofDFA M).language = M.language := by
  ext w
  simp only [language, MHDFA.language, Set.mem_ofPred_eq, Accepts, MHDFA.Accepts]
  constructor
  · rintro ⟨t, s, p, hr, hhalt, ha⟩
    refine ⟨t, s, p, (ofDFA_runN_iff M w t (s, p)).mp hr, ?_, ha⟩
    rw [ofDFA_delta] at hhalt
    cases hd : M.delta s (fun i => tapeRead w (p i)) with
    | none => simp [MHDFA.step, hd]
    | some _ => simp [hd] at hhalt
  · rintro ⟨t, s, p, hr, hhalt, ha⟩
    refine ⟨t, s, p, (ofDFA_runN_iff M w t (s, p)).mpr hr, ?_, ha⟩
    rw [ofDFA_delta]
    unfold MHDFA.step at hhalt
    cases hd : M.delta s (fun i => tapeRead w (p i)) with
    | none => rfl
    | some _ => simp [hd] at hhalt

end MHNFA

end MultiHeadAutomata

/-! ## Section 3: Finite-Window Local Simulation of `TM0` -/

section WindowTM0

/-- A single tape cell of a `TM0` configuration: optional head state and tape symbol. -/
abbrev Cell (Γ Λ : Type) := Option Λ × Γ

def optHasHead {Γ Λ : Type} : Option (Cell Γ Λ) → Bool
  | none => false
  | some c => c.1.isSome

/-- State arriving from a left neighbor moving right. -/
def arriveFromLeft {Γ Λ : Type} [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    Option (Cell Γ Λ) → Option Λ
  | some (some qL, aL) =>
    match M qL aL with
    | some (q', .move .right) => some q'
    | _ => none
  | _ => none

/-- State arriving from a right neighbor moving left. -/
def arriveFromRight {Γ Λ : Type} [Inhabited Λ] (M : TM0.Machine Γ Λ) :
    Option (Cell Γ Λ) → Option Λ
  | some (some qR, aR) =>
    match M qR aR with
    | some (q', .move .left) => some q'
    | _ => none
  | _ => none

/-- Local 3-cell transition rule `Δ(L, mid, R)` for `TM0` (stuttering on halting configs,
    returning `none` on boundary overflow or multi-head collision). -/
def localNext {Γ Λ : Type} [Inhabited Λ] (M : TM0.Machine Γ Λ)
    (L : Option (Cell Γ Λ)) (mid : Cell Γ Λ) (R : Option (Cell Γ Λ)) : Option (Cell Γ Λ) :=
  match mid with
  | (some q, a) =>
    if optHasHead L || optHasHead R then none
    else
      match M q a with
      | none => some (some q, a)
      | some (q', .write b) => some (some q', b)
      | some (_, .move .left) =>
        match L with
        | none => none
        | some _ => some (none, a)
      | some (_, .move .right) =>
        match R with
        | none => none
        | some _ => some (none, a)
  | (none, a) =>
    if optHasHead L && optHasHead R then none
    else
      match arriveFromLeft M L, arriveFromRight M R with
      | some q', none => some (some q', a)
      | none, some q' => some (some q', a)
      | none, none => some (none, a)
      | some _, some _ => none

/-- A cell is halting for `M` if the head is at this cell and `M` has no transition. -/
def isHaltingCell {Γ Λ : Type} [Inhabited Λ] (M : TM0.Machine Γ Λ) : Cell Γ Λ → Bool
  | (some q, a) => (M q a).isNone
  | (none, _) => false

/-- Finite tape window of width `L`. -/
abbrev WinCfg (Γ Λ : Type) (L : ℕ) := Fin L → Cell Γ Λ

def leftNeighbor {Γ Λ : Type} {L : ℕ} (c : WinCfg Γ Λ L) (i : Fin L) : Option (Cell Γ Λ) :=
  if h : 0 < i.val then some (c ⟨i.val - 1, by omega⟩) else none

def rightNeighbor {Γ Λ : Type} {L : ℕ} (c : WinCfg Γ Λ L) (i : Fin L) : Option (Cell Γ Λ) :=
  if h : i.val + 1 < L then some (c ⟨i.val + 1, h⟩) else none

/-- One synchronous local transition between finite windows of width `L`. -/
def WinStep {Γ Λ : Type} [Inhabited Λ] (M : TM0.Machine Γ Λ) {L : ℕ} (c₁ c₂ : WinCfg Γ Λ L) : Prop :=
  ∀ i : Fin L, localNext M (leftNeighbor c₁ i) (c₁ i) (rightNeighbor c₁ i) = some (c₂ i)

/-- `Represents pos c cfg` says that finite window `c` faithfully captures the doubly-infinite
    `TM0.Cfg` `cfg` with head at `pos` and all cells outside `[0, L)` blank. -/
def Represents {Γ Λ : Type} [Inhabited Γ] {L : ℕ} (pos : Fin L) (c : WinCfg Γ Λ L)
    (cfg : TM0.Cfg Γ Λ) : Prop :=
  (∀ i : Fin L, (c i).1 = if i = pos then some cfg.q else none) ∧
  (∀ i : Fin L, (c i).2 = cfg.Tape.nth ((i.val : ℤ) - (pos.val : ℤ))) ∧
  (∀ z : ℤ, z < -(pos.val : ℤ) ∨ ((L : ℤ) - (pos.val : ℤ)) ≤ z → cfg.Tape.nth z = default)

theorem tape_write_nth {Γ : Type} [Inhabited Γ] (T : Tape Γ) (b : Γ) (z : ℤ) :
    (T.write b).nth z = if z = 0 then b else T.nth z := by
  cases T with | mk hd l r =>
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      have hne : (n : ℤ) + 1 ≠ 0 := by omega
      simp [Tape.write, Tape.nth, hne]
  | negSucc n =>
    simp [Tape.write, Tape.nth]

theorem tape_move_right_nth {Γ : Type} [Inhabited Γ] (T : Tape Γ) (z : ℤ) :
    (T.move .right).nth z = T.nth (z + 1) := by
  have h := Tape.move_left_nth (T.move .right) (z + 1)
  rw [Tape.move_right_left] at h
  have hsub : z + 1 - 1 = z := by omega
  rw [hsub] at h
  exact h.symm

theorem tape_mk1_nth {Γ : Type} [Inhabited Γ] (inp : List Γ) (z : ℤ) :
    (Tape.mk₁ inp).nth z = if 0 ≤ z then (inp[z.toNat]?).getD default else default := by
  cases z with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    unfold Tape.mk₁ Tape.mk₂
    rw [Tape.mk'_nth_nat, ListBlank.nth_mk, List.getI_eq_getElem?_getD]
  | negSucc n =>
    have hneg : ¬ (0 : ℤ) ≤ Int.negSucc n := by omega
    simp only [hneg, ↓reduceIte]
    change (ListBlank.mk ([] : List Γ)).nth n = default
    rw [ListBlank.nth_mk]
    simp [List.getI_eq_getElem?_getD]

/-- Build the window representing a configuration `cfg` at head position `pos`. -/
def mkWin {Γ Λ : Type} [Inhabited Γ] (L : ℕ) (pos : Fin L) (cfg : TM0.Cfg Γ Λ) : WinCfg Γ Λ L :=
  fun i => (if i = pos then some cfg.q else none, cfg.Tape.nth ((i.val : ℤ) - (pos.val : ℤ)))

theorem represents_mkWin_init {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (inp : List Γ) {L : ℕ}
    (pos : Fin L) (hfit : pos.val + inp.length ≤ L) :
    Represents pos (mkWin L pos (TM0.init inp : TM0.Cfg Γ Λ)) (TM0.init inp) := by
  refine ⟨fun _ => rfl, fun _ => rfl, ?_⟩
  intro z hz
  change (Tape.mk₁ inp).nth z = default
  rw [tape_mk1_nth]
  split_ifs with h0
  · rcases hz with hlt | hge
    · omega
    · have hlen : inp.length ≤ z.toNat := by omega
      rw [List.getElem?_eq_none hlen]; rfl
  · rfl

section Helpers

variable {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]

private theorem represents_head_sym {L : ℕ} {pos : Fin L} {c : WinCfg Γ Λ L} {cfg : TM0.Cfg Γ Λ}
    (hR : Represents pos c cfg) : c pos = (some cfg.q, cfg.Tape.1) := by
  apply Prod.ext
  · have h := hR.1 pos; simpa using h
  · have h := hR.2.1 pos; simpa using h

private theorem represents_other_none {L : ℕ} {pos : Fin L} {c : WinCfg Γ Λ L} {cfg : TM0.Cfg Γ Λ}
    (hR : Represents pos c cfg) {i : Fin L} (hne : i ≠ pos) : (c i).1 = none := by
  have h := hR.1 i; simpa [hne] using h

private theorem optHasHead_left_at_pos {L : ℕ} {pos : Fin L} {c : WinCfg Γ Λ L} {cfg : TM0.Cfg Γ Λ}
    (hR : Represents pos c cfg) : optHasHead (leftNeighbor c pos) = false := by
  unfold leftNeighbor
  split_ifs with h
  · have hne : (⟨pos.val - 1, by omega⟩ : Fin L) ≠ pos := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    have h1 := represents_other_none hR hne
    simp [optHasHead, h1]
  · rfl

private theorem optHasHead_right_at_pos {L : ℕ} {pos : Fin L} {c : WinCfg Γ Λ L} {cfg : TM0.Cfg Γ Λ}
    (hR : Represents pos c cfg) : optHasHead (rightNeighbor c pos) = false := by
  unfold rightNeighbor
  split_ifs with h
  · have hne : (⟨pos.val + 1, h⟩ : Fin L) ≠ pos := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    have h1 := represents_other_none hR hne
    simp [optHasHead, h1]
  · rfl

private theorem optHasHead_not_both {L : ℕ} {pos : Fin L} {c : WinCfg Γ Λ L} {cfg : TM0.Cfg Γ Λ}
    (hR : Represents pos c cfg) (i : Fin L) :
    (optHasHead (leftNeighbor c i) && optHasHead (rightNeighbor c i)) = false := by
  cases h1 : optHasHead (leftNeighbor c i) with
  | false => rfl
  | true =>
    unfold leftNeighbor at h1
    split_ifs at h1 with h
    · have hp : (⟨i.val - 1, by omega⟩ : Fin L) = pos := by
        by_contra hne
        have hnone := represents_other_none hR hne
        simp [optHasHead, hnone] at h1
      have hRn : optHasHead (rightNeighbor c i) = false := by
        unfold rightNeighbor
        split_ifs with hr
        · have hne : (⟨i.val + 1, hr⟩ : Fin L) ≠ pos := by
            rw [← hp]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          have hnone := represents_other_none hR hne
          simp [optHasHead, hnone]
        · rfl
      simp [hRn]
    · simp [optHasHead] at h1

private theorem arriveFromLeft_eq (M : TM0.Machine Γ Λ) {L : ℕ} {pos : Fin L}
    {c : WinCfg Γ Λ L} {cfg : TM0.Cfg Γ Λ} (hR : Represents pos c cfg) (i : Fin L) :
    arriveFromLeft M (leftNeighbor c i) =
      if i.val = pos.val + 1 then
        match M cfg.q cfg.Tape.1 with
        | some (q', .move .right) => some q'
        | _ => none
      else none := by
  unfold leftNeighbor
  split_ifs with h1 h2 h2
  · have hp : (⟨i.val - 1, by omega⟩ : Fin L) = pos := by ext; dsimp; omega
    rw [hp, represents_head_sym hR]; rfl
  · have hne : (⟨i.val - 1, by omega⟩ : Fin L) ≠ pos := by
      intro heq; apply h2; have := congrArg Fin.val heq; dsimp at this; omega
    have hnone := represents_other_none hR hne
    have hpair : c ⟨i.val - 1, by omega⟩ = (none, (c ⟨i.val - 1, by omega⟩).2) := Prod.ext hnone rfl
    rw [hpair]; rfl
  · omega
  · rfl

private theorem arriveFromRight_eq (M : TM0.Machine Γ Λ) {L : ℕ} {pos : Fin L}
    {c : WinCfg Γ Λ L} {cfg : TM0.Cfg Γ Λ} (hR : Represents pos c cfg) (i : Fin L) :
    arriveFromRight M (rightNeighbor c i) =
      if i.val + 1 = pos.val then
        match M cfg.q cfg.Tape.1 with
        | some (q', .move .left) => some q'
        | _ => none
      else none := by
  unfold rightNeighbor
  split_ifs with h1 h2 h2
  · have hp : (⟨i.val + 1, h1⟩ : Fin L) = pos := by ext; dsimp; omega
    rw [hp, represents_head_sym hR]; rfl
  · have hne : (⟨i.val + 1, h1⟩ : Fin L) ≠ pos := by
      intro heq; apply h2; have := congrArg Fin.val heq; dsimp at this; omega
    have hnone := represents_other_none hR hne
    have hpair : c ⟨i.val + 1, h1⟩ = (none, (c ⟨i.val + 1, h1⟩).2) := Prod.ext hnone rfl
    rw [hpair]; rfl
  · omega
  · rfl

/-- Exact evaluation of `localNext` at every cell of a represented configuration! -/
theorem localNext_of_represents_halt (M : TM0.Machine Γ Λ) {L : ℕ} {pos : Fin L}
    {c : WinCfg Γ Λ L} {cfg : TM0.Cfg Γ Λ}
    (hR : Represents pos c cfg) (hhalt : M cfg.q cfg.Tape.1 = none) :
    WinStep M c c := by
  intro i
  by_cases hi : i = pos
  · subst hi
    rw [represents_head_sym hR]
    simp [localNext, optHasHead_left_at_pos hR, optHasHead_right_at_pos hR, hhalt]
  · have hpair : c i = (none, (c i).2) := Prod.ext (represents_other_none hR hi) rfl
    rw [hpair]
    simp [localNext, optHasHead_not_both hR i, arriveFromLeft_eq M hR i,
      arriveFromRight_eq M hR i, hhalt]

theorem winStep_of_write (M : TM0.Machine Γ Λ) {L : ℕ} {pos : Fin L}
    {c : WinCfg Γ Λ L} {cfg : TM0.Cfg Γ Λ} {q' : Λ} {b : Γ}
    (hR : Represents pos c cfg) (hm : M cfg.q cfg.Tape.1 = some (q', .write b)) :
    let cfg' : TM0.Cfg Γ Λ := ⟨q', cfg.Tape.write b⟩
    Represents pos (mkWin L pos cfg') cfg' ∧ WinStep M c (mkWin L pos cfg') := by
  intro cfg'
  refine ⟨⟨fun _ => rfl, fun _ => rfl, ?_⟩, ?_⟩
  · intro z hz
    change (cfg.Tape.write b).nth z = default
    rw [tape_write_nth]
    have hz0 : z ≠ 0 := by rcases hz with hlt | hge <;> omega
    simp [hz0, hR.2.2 z hz]
  · intro i
    by_cases hi : i = pos
    · subst hi
      rw [represents_head_sym hR]
      simp [localNext, optHasHead_left_at_pos hR, optHasHead_right_at_pos hR, hm, mkWin, cfg',
        Tape.write]
    · have hpair : c i = (none, (c i).2) := Prod.ext (represents_other_none hR hi) rfl
      have hsub : (i.val : ℤ) - (pos.val : ℤ) ≠ 0 := by intro heq; apply hi; ext; omega
      rw [hpair]
      simp [localNext, optHasHead_not_both hR i, arriveFromLeft_eq M hR i,
        arriveFromRight_eq M hR i, hm, mkWin, cfg', hi, tape_write_nth, hsub, hR.2.1 i]

theorem winStep_of_move_left (M : TM0.Machine Γ Λ) {L : ℕ} {pos : Fin L}
    {c : WinCfg Γ Λ L} {cfg : TM0.Cfg Γ Λ} {q' : Λ}
    (hR : Represents pos c cfg) (hm : M cfg.q cfg.Tape.1 = some (q', .move .left))
    (hLb : 0 < pos.val) :
    let pos' : Fin L := ⟨pos.val - 1, by omega⟩
    let cfg' : TM0.Cfg Γ Λ := ⟨q', cfg.Tape.move .left⟩
    Represents pos' (mkWin L pos' cfg') cfg' ∧ WinStep M c (mkWin L pos' cfg') := by
  intro pos' cfg'
  have hnth : ∀ j : Fin L, cfg'.Tape.nth ((j.val : ℤ) - (pos'.val : ℤ)) = (c j).2 := by
    intro j; change (cfg.Tape.move .left).nth _ = _; rw [Tape.move_left_nth, hR.2.1 j]
    congr 1; dsimp [pos']; omega
  refine ⟨⟨fun _ => rfl, fun _ => rfl, ?_⟩, ?_⟩
  · intro z hz
    change (cfg.Tape.move .left).nth z = default
    rw [Tape.move_left_nth]
    apply hR.2.2
    rcases hz with hlt | hge
    · left; dsimp [pos'] at hlt; omega
    · right; dsimp [pos'] at hge; omega
  · intro i
    by_cases hi : i = pos
    · subst hi
      have hLn : leftNeighbor c i = some (c pos') := by
        unfold leftNeighbor; simp [hLb, pos']
      have hne : i ≠ pos' := by intro heq; have := congrArg Fin.val heq; dsimp [pos'] at this; omega
      have hnthi := hnth i; rw [represents_head_sym hR] at hnthi ⊢
      unfold localNext
      simp only [optHasHead_left_at_pos hR, optHasHead_right_at_pos hR,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte, hm]
      rw [hLn]
      simp [mkWin, hne, hnthi]
    · have hpair : c i = (none, (c i).2) := Prod.ext (represents_other_none hR hi) rfl
      rw [hpair]
      simp only [localNext, optHasHead_not_both hR i, Bool.false_eq_true, ↓reduceIte,
        arriveFromLeft_eq M hR i, arriveFromRight_eq M hR i, hm]
      by_cases hip : i = pos'
      · subst hip
        have hEq : pos'.val + 1 = pos.val := by dsimp [pos']; omega
        have h0 := hnth pos'
        simp only [sub_self, Tape.nth_zero] at h0
        simp [hEq, mkWin, cfg', h0.symm]
      · have hNe : ¬ (i.val + 1 = pos.val) := by
          intro h; apply hip; ext; dsimp [pos']; omega
        simp [hNe, mkWin, hip, hnth i]

theorem winStep_of_move_right (M : TM0.Machine Γ Λ) {L : ℕ} {pos : Fin L}
    {c : WinCfg Γ Λ L} {cfg : TM0.Cfg Γ Λ} {q' : Λ}
    (hR : Represents pos c cfg) (hm : M cfg.q cfg.Tape.1 = some (q', .move .right))
    (hRb : pos.val + 1 < L) :
    let pos' : Fin L := ⟨pos.val + 1, hRb⟩
    let cfg' : TM0.Cfg Γ Λ := ⟨q', cfg.Tape.move .right⟩
    Represents pos' (mkWin L pos' cfg') cfg' ∧ WinStep M c (mkWin L pos' cfg') := by
  intro pos' cfg'
  have hnth : ∀ j : Fin L, cfg'.Tape.nth ((j.val : ℤ) - (pos'.val : ℤ)) = (c j).2 := by
    intro j; change (cfg.Tape.move .right).nth _ = _; rw [tape_move_right_nth, hR.2.1 j]
    congr 1; dsimp [pos']; omega
  refine ⟨⟨fun _ => rfl, fun _ => rfl, ?_⟩, ?_⟩
  · intro z hz
    change (cfg.Tape.move .right).nth z = default
    rw [tape_move_right_nth]
    apply hR.2.2
    rcases hz with hlt | hge
    · left; dsimp [pos'] at hlt; omega
    · right; dsimp [pos'] at hge; omega
  · intro i
    by_cases hi : i = pos
    · subst hi
      have hRn : rightNeighbor c i = some (c pos') := by
        unfold rightNeighbor; simp [hRb, pos']
      have hne : i ≠ pos' := by intro heq; have := congrArg Fin.val heq; dsimp [pos'] at this; omega
      have hnthi := hnth i; rw [represents_head_sym hR] at hnthi ⊢
      unfold localNext
      simp only [optHasHead_left_at_pos hR, optHasHead_right_at_pos hR,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte, hm]
      rw [hRn]
      simp [mkWin, hne, hnthi]
    · have hpair : c i = (none, (c i).2) := Prod.ext (represents_other_none hR hi) rfl
      rw [hpair]
      simp only [localNext, optHasHead_not_both hR i, Bool.false_eq_true, ↓reduceIte,
        arriveFromLeft_eq M hR i, arriveFromRight_eq M hR i, hm]
      by_cases hip : i = pos'
      · subst hip
        have hEq : pos'.val = pos.val + 1 := rfl
        have h0 := hnth pos'
        simp only [sub_self, Tape.nth_zero] at h0
        simp [hEq, mkWin, cfg', h0.symm]
      · have hNe : ¬ (i.val = pos.val + 1) := by
          intro h; apply hip; ext; dsimp [pos']; omega
        simp [hNe, mkWin, hip, hnth i]

/-- Uniqueness of `WinStep`: `c₂` is uniquely determined by `c₁`. -/
theorem winStep_unique {M : TM0.Machine Γ Λ} {L : ℕ} {c₁ c₂ c₃ : WinCfg Γ Λ L}
    (h12 : WinStep M c₁ c₂) (h13 : WinStep M c₁ c₃) : c₂ = c₃ := by
  funext i
  exact Option.some.inj ((h12 i).symm.trans (h13 i))

/-- Forward window step for `TM0.step M cfg = some cfg'` when strictly inside bounds. -/
theorem winStep_of_step (M : TM0.Machine Γ Λ) {L : ℕ} {pos : Fin L}
    {c : WinCfg Γ Λ L} {cfg cfg' : TM0.Cfg Γ Λ}
    (hR : Represents pos c cfg) (hstep : TM0.step M cfg = some cfg')
    (hLb : 0 < pos.val) (hRb : pos.val + 1 < L) :
    ∃ (pos' : Fin L),
      (pos'.val = pos.val ∨ pos'.val = pos.val - 1 ∨ pos'.val = pos.val + 1) ∧
      Represents pos' (mkWin L pos' cfg') cfg' ∧
      WinStep M c (mkWin L pos' cfg') := by
  unfold TM0.step at hstep
  cases hm : M cfg.q cfg.Tape.1 with
  | none => simp [hm] at hstep
  | some val =>
    rcases val with ⟨q', st⟩
    simp only [hm, Option.map_some, Option.some.injEq] at hstep
    subst hstep
    cases st with
    | write b =>
      obtain ⟨hR', hw'⟩ := winStep_of_write M hR hm
      exact ⟨pos, Or.inl rfl, hR', hw'⟩
    | move d =>
      cases d with
      | left =>
        obtain ⟨hR', hw'⟩ := winStep_of_move_left M hR hm hLb
        exact ⟨⟨pos.val - 1, by omega⟩, Or.inr (Or.inl rfl), hR', hw'⟩
      | right =>
        obtain ⟨hR', hw'⟩ := winStep_of_move_right M hR hm hRb
        exact ⟨⟨pos.val + 1, hRb⟩, Or.inr (Or.inr rfl), hR', hw'⟩

/-- Backward soundness of one `WinStep`. -/
theorem step_of_winStep (M : TM0.Machine Γ Λ) {L : ℕ} {pos : Fin L}
    {c c' : WinCfg Γ Λ L} {cfg : TM0.Cfg Γ Λ}
    (hR : Represents pos c cfg) (hw : WinStep M c c') :
    (TM0.step M cfg = none ∧ c' = c) ∨
    (∃ pos' cfg', TM0.step M cfg = some cfg' ∧ Represents pos' c' cfg') := by
  cases hm : M cfg.q cfg.Tape.1 with
  | none =>
    left
    exact ⟨by simp [TM0.step, hm], winStep_unique hw (localNext_of_represents_halt M hR hm)⟩
  | some val =>
    rcases val with ⟨q', st⟩
    right
    cases st with
    | write b =>
      obtain ⟨hR', hw'⟩ := winStep_of_write M hR hm
      rw [winStep_unique hw hw']
      exact ⟨pos, ⟨q', cfg.Tape.write b⟩, by simp [TM0.step, hm], hR'⟩
    | move d =>
      have hwpos := hw pos
      rw [represents_head_sym hR] at hwpos
      simp only [localNext, optHasHead_left_at_pos hR, optHasHead_right_at_pos hR,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte, hm] at hwpos
      cases d with
      | left =>
        have hLb : 0 < pos.val := by
          by_contra h0
          unfold leftNeighbor at hwpos
          simp [h0] at hwpos
        obtain ⟨hR', hw'⟩ := winStep_of_move_left M hR hm hLb
        rw [winStep_unique hw hw']
        exact ⟨⟨pos.val - 1, by omega⟩, ⟨q', cfg.Tape.move .left⟩, by simp [TM0.step, hm], hR'⟩
      | right =>
        have hRb : pos.val + 1 < L := by
          by_contra h0
          unfold rightNeighbor at hwpos
          simp [h0] at hwpos
        obtain ⟨hR', hw'⟩ := winStep_of_move_right M hR hm hRb
        rw [winStep_unique hw hw']
        exact ⟨⟨pos.val + 1, hRb⟩, ⟨q', cfg.Tape.move .right⟩, by simp [TM0.step, hm], hR'⟩

/-- Helper connecting `TM0.eval` domain with finite step sequences. -/
theorem tm0_eval_dom_iff (M : TM0.Machine Γ Λ) (inp : List Γ) :
    (TM0.eval M inp).Dom ↔
      ∃ (m : ℕ) (seq : Fin (m + 1) → TM0.Cfg Γ Λ),
        seq 0 = TM0.init inp ∧
        (∀ t : Fin m, TM0.step M (seq t.castSucc) = some (seq t.succ)) ∧
        TM0.step M (seq ⟨m, by omega⟩) = none := by
  constructor
  · intro hdom
    have hdom' : (StateTransition.eval (TM0.step M) (TM0.init inp)).Dom := hdom
    obtain ⟨cf, hcf⟩ := Part.dom_iff_mem.mp hdom'
    rw [StateTransition.mem_eval] at hcf
    rcases hcf with ⟨hreach, hhalt⟩
    have hseq : ∀ c₁ c₂, Relation.ReflTransGen (fun a b => b ∈ TM0.step M a) c₁ c₂ →
        ∃ (m : ℕ) (seq : Fin (m + 1) → TM0.Cfg Γ Λ),
          seq 0 = c₁ ∧ seq ⟨m, by omega⟩ = c₂ ∧
          ∀ t : Fin m, TM0.step M (seq t.castSucc) = some (seq t.succ) := by
      intro c₁ c₂ hr
      induction hr with
      | refl =>
        exact ⟨0, fun _ => c₁, rfl, rfl, fun t => Fin.elim0 t⟩
      | @tail b c _ hstep ih =>
        rcases ih with ⟨m, seq, h0, hend, hst⟩
        refine ⟨m + 1, fun i => if h : i.val ≤ m then seq ⟨i.val, by omega⟩ else c, ?_, ?_, ?_⟩
        · simp [h0]
        · simp
        · intro t
          by_cases ht : t.val < m
          · have h1 : t.val ≤ m := by omega
            have h2 : t.val + 1 ≤ m := by omega
            simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
            exact hst ⟨t.val, ht⟩
          · have htm : t.val = m := by omega
            have h1 : t.val ≤ m := by omega
            have h2 : ¬ (t.val + 1 ≤ m) := by omega
            simp only [Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
            have hseqm : seq ⟨t.val, by omega⟩ = b := by
              have : (⟨t.val, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := by ext; exact htm
              rw [this, hend]
            rw [hseqm]
            exact hstep
    obtain ⟨m, seq, h0, hend, hst⟩ := hseq _ _ hreach
    exact ⟨m, seq, h0, hst, by rw [hend]; exact hhalt⟩
  · rintro ⟨m, seq, h0, hst, hhalt⟩
    have hreach : ∀ k (hk : k ≤ m),
        Relation.ReflTransGen (fun a b => b ∈ TM0.step M a) (TM0.init inp) (seq ⟨k, by omega⟩) := by
      intro k hk
      induction k with
      | zero => rw [show (⟨0, by omega⟩ : Fin (m + 1)) = 0 from rfl, h0]
      | succ k ih =>
        refine Relation.ReflTransGen.tail (ih (by omega)) ?_
        exact hst ⟨k, by omega⟩
    have hmem : seq ⟨m, by omega⟩ ∈ StateTransition.eval (TM0.step M) (TM0.init inp) := by
      rw [StateTransition.mem_eval]
      exact ⟨hreach m le_rfl, hhalt⟩
    exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ hmem⟩

/-- **Completeness of finite-window simulation**:
    if `M` halts on `inp`, there exist `L₀ ≥ 2` and `m ≥ 1` such that for EVERY `L ≥ L₀`,
    there is a valid `WinStep` trace of width `L` and length `m + 1 ≥ 2` starting at `mkWin`
    and ending with a halting cell. -/
theorem exists_winTrace_of_tm0_dom (M : TM0.Machine Γ Λ) (inp : List Γ)
    (hdom : (TM0.eval M inp).Dom) :
    ∃ (L₀ m : ℕ), 2 ≤ L₀ ∧ 1 ≤ m ∧
      ∀ L ≥ L₀, ∃ (pos₀ : Fin L) (ws : Fin (m + 1) → WinCfg Γ Λ L),
        pos₀.val + inp.length ≤ L ∧
        ws 0 = mkWin L pos₀ (TM0.init inp) ∧
        (∀ t : Fin m, WinStep M (ws t.castSucc) (ws t.succ)) ∧
        (∃ i : Fin L, isHaltingCell M (ws ⟨m, by omega⟩ i) = true) := by
  obtain ⟨k, seq, h0, hst, hhalt⟩ := (tm0_eval_dom_iff M inp).mp hdom
  refine ⟨k + 1 + inp.length + k + 2, k + 1, by omega, by omega, ?_⟩
  intro L hL
  let pos₀ : Fin L := ⟨k + 1, by omega⟩
  have hfit : pos₀.val + inp.length ≤ L := by dsimp [pos₀]; omega
  have hchain : ∀ n (hn : n ≤ k),
      ∃ (ps : Fin (n + 1) → Fin L) (ws : Fin (n + 1) → WinCfg Γ Λ L),
        ps 0 = pos₀ ∧
        ws 0 = mkWin L pos₀ (TM0.init inp) ∧
        (∀ t : Fin (n + 1), k + 1 - t.val ≤ (ps t).val ∧ (ps t).val ≤ k + 1 + t.val ∧
          Represents (ps t) (ws t) (seq ⟨t.val, by omega⟩)) ∧
        (∀ t : Fin n, WinStep M (ws t.castSucc) (ws t.succ)) := by
    intro n hn
    induction n with
    | zero =>
      refine ⟨fun _ => pos₀, fun _ => mkWin L pos₀ (TM0.init inp), rfl, rfl, ?_, fun t => Fin.elim0 t⟩
      intro t
      have ht0 : t.val = 0 := by omega
      refine ⟨by dsimp [pos₀]; omega, by dsimp [pos₀]; omega, ?_⟩
      have heq : (⟨t.val, by omega⟩ : Fin (k + 1)) = 0 := by ext; exact ht0
      rw [heq, h0]
      exact represents_mkWin_init inp pos₀ hfit
    | succ n ih =>
      obtain ⟨ps, ws, hp0, hw0, hinv, hstep⟩ := ih (by omega)
      let plast := ps ⟨n, by omega⟩
      obtain ⟨hlo, hhi, hR⟩ := hinv ⟨n, by omega⟩
      have hLb : 0 < plast.val := by omega
      have hRb : plast.val + 1 < L := by omega
      obtain ⟨pos', hmv, hR', hwstep⟩ := winStep_of_step M hR (hst ⟨n, by omega⟩) hLb hRb
      let ps' : Fin (n + 2) → Fin L := fun i => if h : i.val ≤ n then ps ⟨i.val, by omega⟩ else pos'
      let ws' : Fin (n + 2) → WinCfg Γ Λ L := fun i =>
        if h : i.val ≤ n then ws ⟨i.val, by omega⟩ else mkWin L pos' (seq ⟨n + 1, by omega⟩)
      refine ⟨ps', ws', ?_, ?_, ?_, ?_⟩
      · simp [ps', hp0]
      · simp [ws', hw0]
      · intro t
        by_cases ht : t.val ≤ n
        · simp only [ps', ws', ht, ↓reduceDIte]
          exact hinv ⟨t.val, by omega⟩
        · have hteq : t.val = n + 1 := by omega
          simp only [ps', ws', ht, ↓reduceDIte]
          have hseqeq : (⟨t.val, by omega⟩ : Fin (k + 1)) = ⟨n + 1, by omega⟩ := by ext; exact hteq
          rw [hseqeq]
          exact ⟨by rcases hmv with h | h | h <;> omega, by rcases hmv with h | h | h <;> omega, hR'⟩
      · intro t
        by_cases ht : t.val < n
        · have h1 : t.val ≤ n := by omega
          have h2 : t.val + 1 ≤ n := by omega
          simp only [ws', Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
          exact hstep ⟨t.val, ht⟩
        · have htn : t.val = n := by omega
          have h1 : t.val ≤ n := by omega
          have h2 : ¬ (t.val + 1 ≤ n) := by omega
          simp only [ws', Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
          have heq : (⟨t.val, by omega⟩ : Fin (n + 1)) = ⟨n, by omega⟩ := by ext; exact htn
          rw [heq]
          exact hwstep
  obtain ⟨ps, ws, _, hw0, hinv, hstep⟩ := hchain k le_rfl
  let wsFull : Fin (k + 2) → WinCfg Γ Λ L := fun i =>
    if h : i.val ≤ k then ws ⟨i.val, by omega⟩ else ws ⟨k, by omega⟩
  have hhaltM : M (seq ⟨k, by omega⟩).q (seq ⟨k, by omega⟩).Tape.1 = none := by
    unfold TM0.step at hhalt
    cases hm : M (seq ⟨k, by omega⟩).q (seq ⟨k, by omega⟩).Tape.1 with
    | none => rfl
    | some _ => simp [hm] at hhalt
  have hRk := (hinv ⟨k, by omega⟩).2.2
  refine ⟨pos₀, wsFull, hfit, ?_, ?_, ?_⟩
  · simp [wsFull, hw0]
  · intro t
    by_cases ht : t.val < k
    · have h1 : t.val ≤ k := by omega
      have h2 : t.val + 1 ≤ k := by omega
      simp only [wsFull, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
      exact hstep ⟨t.val, ht⟩
    · have htk : t.val = k := by omega
      have h1 : t.val ≤ k := by omega
      have h2 : ¬ (t.val + 1 ≤ k) := by omega
      simp only [wsFull, Fin.val_castSucc, Fin.val_succ, h1, h2, ↓reduceDIte]
      have heq : (⟨t.val, by omega⟩ : Fin (k + 1)) = ⟨k, by omega⟩ := by ext; exact htk
      rw [heq]
      exact localNext_of_represents_halt M hRk hhaltM
  · refine ⟨ps ⟨k, by omega⟩, ?_⟩
    simp only [wsFull, show ¬ (k + 1 ≤ k) by omega, ↓reduceDIte]
    rw [represents_head_sym hRk]
    simp [isHaltingCell, hhaltM]

/-- **Soundness of finite-window simulation**:
    any finite `WinStep` trace starting from a representation of `TM0.init inp` and ending
    with a halting cell implies `(TM0.eval M inp).Dom`. -/
theorem tm0_dom_of_winTrace (M : TM0.Machine Γ Λ) (inp : List Γ) {L m : ℕ}
    (pos₀ : Fin L) (ws : Fin (m + 1) → WinCfg Γ Λ L)
    (hinit : Represents pos₀ (ws 0) (TM0.init inp))
    (hstep : ∀ t : Fin m, WinStep M (ws t.castSucc) (ws t.succ))
    (hhalt : ∃ i : Fin L, isHaltingCell M (ws ⟨m, by omega⟩ i) = true) :
    (TM0.eval M inp).Dom := by
  suffices hgen : ∀ (n : ℕ) (pos : Fin L) (cfg : TM0.Cfg Γ Λ)
      (ws : Fin (n + 1) → WinCfg Γ Λ L),
      Represents pos (ws 0) cfg →
      (∀ t : Fin n, WinStep M (ws t.castSucc) (ws t.succ)) →
      (∃ i : Fin L, isHaltingCell M (ws ⟨n, by omega⟩ i) = true) →
      (StateTransition.eval (TM0.step M) cfg).Dom by
    exact hgen m pos₀ (TM0.init inp) ws hinit hstep hhalt
  intro n
  induction n with
  | zero =>
    intro pos cfg ws hR _ hhalt'
    rcases hhalt' with ⟨i, hi⟩
    have hipos : i = pos := by
      by_contra hne
      have h1 := represents_other_none hR hne
      have hce : ws 0 i = (none, (ws 0 i).2) := Prod.ext h1 rfl
      rw [show (⟨0, by omega⟩ : Fin 1) = 0 from rfl, hce] at hi
      simp [isHaltingCell] at hi
    subst hipos
    rw [show (⟨0, by omega⟩ : Fin 1) = 0 from rfl, represents_head_sym hR] at hi
    simp only [isHaltingCell, Option.isNone_iff_eq_none] at hi
    have hst : TM0.step M cfg = none := by simp [TM0.step, hi]
    have hmem : cfg ∈ StateTransition.eval (TM0.step M) cfg := by
      rw [StateTransition.mem_eval]
      exact ⟨Relation.ReflTransGen.refl, hst⟩
    exact Part.dom_iff_mem.mpr ⟨cfg, hmem⟩
  | succ n ih =>
    intro pos cfg ws hR hstep' hhalt'
    have hw0 := hstep' 0
    rcases step_of_winStep M hR hw0 with ⟨hnone, _⟩ | ⟨pos', cfg', hst, hR'⟩
    · have hmem : cfg ∈ StateTransition.eval (TM0.step M) cfg := by
        rw [StateTransition.mem_eval]
        exact ⟨Relation.ReflTransGen.refl, hnone⟩
      exact Part.dom_iff_mem.mpr ⟨cfg, hmem⟩
    · have hdom' : (StateTransition.eval (TM0.step M) cfg').Dom :=
        ih pos' cfg' (fun i => ws i.succ) hR'
          (fun t => hstep' t.succ)
          hhalt'
      obtain ⟨cf, hcf⟩ := Part.dom_iff_mem.mp hdom'
      rw [StateTransition.mem_eval] at hcf
      have hmem : cf ∈ StateTransition.eval (TM0.step M) cfg := by
        rw [StateTransition.mem_eval]
        exact ⟨Relation.ReflTransGen.head hst hcf.1, hcf.2⟩
      exact Part.dom_iff_mem.mpr ⟨cf, hmem⟩

end Helpers

end WindowTM0

/-! ## Section 4: The `1DiDFA(2)` Reduction via Exponentially Stretched Histories -/

section OneWayDiDFA2Reduction

/-- A tape symbol of an encoded TM0 configuration carrying its 3-cell window `(left, mid, right)`
    together with a cell parity bit `cellCol` and a configuration parity bit `cfgCol`. -/
structure ConfigSym (Γ Λ : Type) where
  left    : Option (Cell Γ Λ)
  mid     : Cell Γ Λ
  right   : Option (Cell Γ Λ)
  cellCol : Bool
  cfgCol  : Bool
  deriving DecidableEq

def ConfigSym.equivTuple (Γ Λ : Type) :
    ConfigSym Γ Λ ≃ Option (Cell Γ Λ) × Cell Γ Λ × Option (Cell Γ Λ) × Bool × Bool where
  toFun s := (s.left, s.mid, s.right, s.cellCol, s.cfgCol)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (Γ Λ : Type) [Fintype Γ] [Fintype Λ] : Fintype (ConfigSym Γ Λ) :=
  Fintype.ofEquiv _ (ConfigSym.equivTuple Γ Λ).symm

/-- Fixed finite alphabet for the `1DiDFA(2)` encoding of `TM0` histories. -/
inductive EncSym (Γ Λ : Type) where
  | pad
  | cfg (s : ConfigSym Γ Λ)
  deriving DecidableEq

def EncSym.equivOption (Γ Λ : Type) : EncSym Γ Λ ≃ Option (ConfigSym Γ Λ) where
  toFun
    | .pad => none
    | .cfg s => some s
  invFun
    | none => .pad
    | some s => .cfg s
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance (Γ Λ : Type) [Fintype Γ] [Fintype Λ] : Fintype (EncSym Γ Λ) :=
  Fintype.ofEquiv _ (EncSym.equivOption Γ Λ).symm

/-- Finite-state recognizer step for the initial configuration `TM0.init inp` on a finite window:
    recognizes `(none, default)* (some default, inp[0]) (none, inp[1]) … (none, inp[r-1]) (none, default)*`. -/
def initStep {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (inp : List Γ) (st : ℕ) (c : Cell Γ Λ) : Bool × ℕ :=
  if st = 0 then
    if c = (none, default) then (true, 0)
    else if c = (some default, inp.headD default) then
      (true, if inp.length ≤ 1 then inp.length + 1 else 1)
    else (false, 0)
  else if st < inp.length then
    if c = (none, (inp[st]?).getD default) then
      (true, if st + 1 < inp.length then st + 1 else inp.length + 1)
    else (false, 0)
  else if st = inp.length + 1 then
    if c = (none, default) then (true, inp.length + 1)
    else (false, 0)
  else
    (false, 0)

theorem initStep_snd_lt {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (inp : List Γ) (st : ℕ) (c : Cell Γ Λ) :
    (initStep inp st c).2 < inp.length + 2 := by
  unfold initStep
  split_ifs <;> omega

/-- Run `initStep` across a list of cells starting from `(ok, st)`. -/
def initRun {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (inp : List Γ) : Bool × ℕ → List (Cell Γ Λ) → Bool × ℕ
  | acc, [] => acc
  | (false, _), _ :: _ => (false, 0)
  | (true, st), c :: cs => initRun inp (initStep inp st c) cs

theorem initRun_append {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (inp : List Γ) (acc : Bool × ℕ) (l₁ l₂ : List (Cell Γ Λ)) :
    initRun inp acc (l₁ ++ l₂) = initRun inp (initRun inp acc l₁) l₂ := by
  induction l₁ generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    rcases acc with ⟨ok, st⟩
    cases ok with
    | false =>
      have hfalse : ∀ l : List (Cell Γ Λ), initRun inp (false, 0) l = (false, 0) := by
        intro l; cases l <;> rfl
      simp [initRun, hfalse]
    | true =>
      exact ih (initStep inp st c)

theorem initRun_false {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (inp : List Γ) (st : ℕ) (l : List (Cell Γ Λ)) :
    (initRun inp (false, st) l).1 = false := by
  cases l <;> rfl

/-- Forward correctness of `initStep`: `mkWin L pos₀ (TM0.init inp)` is accepted by `initRun`. -/
theorem initRun_mkWin {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (inp : List Γ) {L : ℕ} (pos₀ : Fin L) (hfit : pos₀.val + inp.length ≤ L) :
    initRun inp (true, 0) (List.ofFn (mkWin L pos₀ (TM0.init inp : TM0.Cfg Γ Λ))) =
      (true, inp.length + 1) := by
  let c : WinCfg Γ Λ L := mkWin L pos₀ (TM0.init inp : TM0.Cfg Γ Λ)
  have hcell : ∀ i (hi : i < L),
      c ⟨i, hi⟩ =
        if i = pos₀.val then (some default, inp.headD default)
        else if pos₀.val < i ∧ i < pos₀.val + inp.length then
          (none, (inp[i - pos₀.val]?).getD default)
        else (none, default) := by
    intro i hi
    apply Prod.ext
    · dsimp [c, mkWin]
      by_cases h1 : i = pos₀.val
      · have hfeq : (⟨i, hi⟩ : Fin L) = pos₀ := by ext; exact h1
        simp [h1, hfeq, TM0.init]
      · have hfne : (⟨i, hi⟩ : Fin L) ≠ pos₀ := by intro heq; apply h1; exact congrArg Fin.val heq
        simp [h1, hfne]
        split_ifs <;> rfl
    · dsimp [c, mkWin, TM0.init]
      rw [tape_mk1_nth]
      by_cases h1 : i = pos₀.val
      · simp only [h1, sub_self, le_refl, ↓reduceIte, Int.toNat_zero]
        cases inp <;> rfl
      · by_cases h2 : pos₀.val < i ∧ i < pos₀.val + inp.length
        · have hge : (0 : ℤ) ≤ (i : ℤ) - (pos₀.val : ℤ) := by omega
          have hto : ((i : ℤ) - (pos₀.val : ℤ)).toNat = i - pos₀.val := by omega
          simp only [h1, h2, and_self, hge, ↓reduceIte, hto]
        · simp only [h1, h2, ↓reduceIte]
          split_ifs with hge
          · have hlen : inp.length ≤ ((i : ℤ) - (pos₀.val : ℤ)).toNat := by omega
            rw [List.getElem?_eq_none hlen]; rfl
          · rfl
  -- Prove invariant for every prefix length `k ≤ L`.
  suffices hpref : ∀ k (hk : k ≤ L),
      initRun inp (true, 0) (List.ofFn fun j : Fin k => c ⟨j.val, by omega⟩) =
        if k ≤ pos₀.val then (true, 0)
        else if k < pos₀.val + inp.length then (true, k - pos₀.val)
        else (true, inp.length + 1) by
    have hL := hpref L le_rfl
    have h1 : ¬ L ≤ pos₀.val := by omega
    have h2 : ¬ L < pos₀.val + inp.length := by omega
    simp only [h1, h2, ↓reduceIte] at hL
    exact hL
  intro k hk
  induction k with
  | zero => simp [initRun]
  | succ k ih =>
    have hsplit : (List.ofFn fun j : Fin (k + 1) => c ⟨j.val, by omega⟩) =
        (List.ofFn fun j : Fin k => c ⟨j.val, by omega⟩) ++ [c ⟨k, by omega⟩] := by
      rw [List.ofFn_succ']
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        by_cases hik : i < k
        · simp [hik]
        · have hieq : i = k := by simp at hi1; omega
          subst hieq
          simp
    rw [hsplit, initRun_append, ih (by omega)]
    rw [hcell k (by omega)]
    by_cases hkp : k < pos₀.val
    · have h1 : k ≤ pos₀.val := by omega
      have h2 : k + 1 ≤ pos₀.val := by omega
      have hne : k ≠ pos₀.val := by omega
      have hnot : ¬ (pos₀.val < k ∧ k < pos₀.val + inp.length) := by omega
      simp [h1, h2, hne, hnot, initRun, initStep]
    · by_cases hkeq : k = pos₀.val
      · subst hkeq
        have h2 : ¬ (pos₀.val + 1 ≤ pos₀.val) := by omega
        simp only [le_refl, h2, ↓reduceIte, initRun, initStep]
        have hne_cell : (some (default : Λ), inp.headD default) ≠ (none, default) := by simp
        simp only [hne_cell, ↓reduceIte]
        by_cases hlen : inp.length ≤ 1
        · have hnot : ¬ (pos₀.val + 1 < pos₀.val + inp.length) := by omega
          simp [hlen, hnot]
        · have hlt : pos₀.val + 1 < pos₀.val + inp.length := by omega
          have hsub : pos₀.val + 1 - pos₀.val = 1 := by omega
          simp [hlen, hlt, hsub]
      · by_cases hklt : k < pos₀.val + inp.length
        · have h1 : ¬ (k ≤ pos₀.val) := by omega
          have h2 : ¬ (k + 1 ≤ pos₀.val) := by omega
          have h3 : pos₀.val < k ∧ k < pos₀.val + inp.length := by omega
          have hst0 : k - pos₀.val ≠ 0 := by omega
          have hstlt : k - pos₀.val < inp.length := by omega
          simp only [h1, h2, hklt, hkeq, h3, and_self, ↓reduceIte, initRun, initStep, hst0, hstlt]
          by_cases hnext : k + 1 < pos₀.val + inp.length
          · have hst1 : k - pos₀.val + 1 < inp.length := by omega
            have hsub : k + 1 - pos₀.val = k - pos₀.val + 1 := by omega
            simp [hnext, hst1, hsub]
          · have hst1 : ¬ (k - pos₀.val + 1 < inp.length) := by omega
            simp [hnext, hst1]
        · have h1 : ¬ (k ≤ pos₀.val) := by omega
          have h2 : ¬ (k + 1 ≤ pos₀.val) := by omega
          have h3 : ¬ (pos₀.val < k ∧ k < pos₀.val + inp.length) := by omega
          have h4 : ¬ (k + 1 < pos₀.val + inp.length) := by omega
          have hst0 : inp.length + 1 ≠ 0 := by omega
          have hstlt : ¬ (inp.length + 1 < inp.length) := by omega
          simp [h1, h2, hklt, hkeq, h3, h4, initRun, initStep, hst0, hstlt]

/-- Backward correctness of `initStep`: if `initRun` ends in `(true, inp.length + 1)`,
    then `c` represents `TM0.init inp` at some head position `pos₀ : Fin L`. -/
theorem represents_of_initRun {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (inp : List Γ) {L : ℕ} (c : WinCfg Γ Λ L)
    (hrun : initRun inp (true, 0) (List.ofFn c) = (true, inp.length + 1)) :
    ∃ pos₀ : Fin L, Represents pos₀ c (TM0.init inp) := by
  -- Prove a general invariant over any prefix `k ≤ L` of `c`.
  have hinv : ∀ k (hk : k ≤ L),
      let r := initRun inp (true, 0) (List.ofFn fun j : Fin k => c ⟨j.val, by omega⟩)
      r.1 = true →
        (r.2 = 0 ∧ ∀ j : Fin k, c ⟨j.val, by omega⟩ = (none, default)) ∨
        (1 ≤ r.2 ∧ r.2 < inp.length ∧
          ∃ pos : ℕ, pos + r.2 = k ∧
            (∀ j : Fin k,
              (j.val < pos → c ⟨j.val, by omega⟩ = (none, default)) ∧
              (j.val = pos → c ⟨j.val, by omega⟩ = (some default, inp.headD default)) ∧
              (pos < j.val → c ⟨j.val, by omega⟩ = (none, (inp[j.val - pos]?).getD default)))) ∨
        (r.2 = inp.length + 1 ∧
          ∃ pos : ℕ, pos < k ∧ pos + inp.length ≤ k ∧
            (∀ j : Fin k,
              (j.val < pos → c ⟨j.val, by omega⟩ = (none, default)) ∧
              (j.val = pos → c ⟨j.val, by omega⟩ = (some default, inp.headD default)) ∧
              (pos < j.val ∧ j.val < pos + inp.length →
                c ⟨j.val, by omega⟩ = (none, (inp[j.val - pos]?).getD default)) ∧
              (pos + inp.length ≤ j.val ∧ j.val ≠ pos → c ⟨j.val, by omega⟩ = (none, default)))) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only
      intro _
      left; exact ⟨rfl, fun j => Fin.elim0 j⟩
    | succ k ih =>
      have hsplit : (List.ofFn fun j : Fin (k + 1) => c ⟨j.val, by omega⟩) =
          (List.ofFn fun j : Fin k => c ⟨j.val, by omega⟩) ++ [c ⟨k, by omega⟩] := by
        apply List.ext_getElem
        · simp
        · intro i hi1 hi2
          rw [List.getElem_ofFn]
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp; exact hik), List.getElem_ofFn]
          · have hieq : i = k := by simp at hi1; omega
            subst hieq
            rw [List.getElem_append_right (by simp)]
            simp
      dsimp only
      intro hok
      rw [hsplit, initRun_append] at hok ⊢
      have hih := ih (by omega)
      dsimp only at hih
      generalize initRun inp (true, 0) (List.ofFn fun j : Fin k => c ⟨j.val, by omega⟩) = r₀ at hok hih ⊢
      rcases r₀ with ⟨ok₀, st₀⟩
      cases ok₀ with
      | false =>
        simp [initRun] at hok
      | true =>
        simp only [initRun] at hok ⊢
        rcases hih rfl with ⟨hr2, hall⟩ | ⟨h1, h2, pos, hsum, hall⟩ | ⟨hr2, pos, hpk, hfit, hall⟩
        · -- `st₀ = 0`
          dsimp only at hr2; subst hr2
          unfold initStep at hok ⊢
          simp only [eq_self_iff_true, ↓reduceIte] at hok ⊢
          by_cases hc1 : c ⟨k, by omega⟩ = (none, default)
          · simp only [hc1, ↓reduceIte, initRun] at hok ⊢
            left
            refine ⟨by simp, fun j => ?_⟩
            by_cases hjk : j.val < k
            · exact hall ⟨j.val, hjk⟩
            · have hjeq : j.val = k := by omega
              have hfeq : (⟨j.val, by omega⟩ : Fin L) = ⟨k, by omega⟩ := by ext; exact hjeq
              rw [hfeq]; exact hc1
          · simp only [hc1, ↓reduceIte] at hok ⊢
            by_cases hc2 : c ⟨k, by omega⟩ = (some default, inp.headD default)
            · simp only [hc2, ↓reduceIte] at hok ⊢
              by_cases hlen : inp.length ≤ 1
              · simp only [hlen, ↓reduceIte, initRun] at hok ⊢
                right; right
                refine ⟨by simp, k, by omega, by omega, fun j => ?_⟩
                by_cases hjk : j.val < k
                · refine ⟨fun _ => hall ⟨j.val, hjk⟩, fun h => by omega, fun h => by omega, fun h => by omega⟩
                · have hjeq : j.val = k := by omega
                  have hfeq : (⟨j.val, by omega⟩ : Fin L) = ⟨k, by omega⟩ := by ext; exact hjeq
                  rw [hfeq]
                  refine ⟨fun h => by omega, fun _ => hc2, fun h => by omega, fun h => by omega⟩
              · simp only [hlen, ↓reduceIte, initRun] at hok ⊢
                right; left
                refine ⟨by simp, by omega, k, by omega, fun j => ?_⟩
                by_cases hjk : j.val < k
                · refine ⟨fun _ => hall ⟨j.val, hjk⟩, fun h => by omega, fun h => by omega⟩
                · have hjeq : j.val = k := by omega
                  have hfeq : (⟨j.val, by omega⟩ : Fin L) = ⟨k, by omega⟩ := by ext; exact hjeq
                  rw [hfeq]
                  refine ⟨fun h => by omega, fun _ => hc2, fun h => by omega⟩
            · simp_all [initRun]
        · -- `1 ≤ st₀ < inp.length`
          dsimp only at h1 h2 hsum
          have hne0 : st₀ ≠ 0 := by omega
          unfold initStep at hok ⊢
          simp only [hne0, h2, ↓reduceIte] at hok ⊢
          by_cases hc : c ⟨k, by omega⟩ = (none, (inp[st₀]?).getD default)
          · simp only [hc, ↓reduceIte] at hok ⊢
            by_cases hnext : st₀ + 1 < inp.length
            · simp only [hnext, ↓reduceIte, initRun] at hok ⊢
              right; left
              refine ⟨by omega, trivial, pos, by omega, fun j => ?_⟩
              by_cases hjk : j.val < k
              · exact hall ⟨j.val, hjk⟩
              · have hjeq : j.val = k := by omega
                have hfeq : (⟨j.val, by omega⟩ : Fin L) = ⟨k, by omega⟩ := by ext; exact hjeq
                have hsub : j.val - pos = st₀ := by omega
                rw [hfeq, hsub]
                refine ⟨fun h => by omega, fun h => by omega, fun _ => hc⟩
            · simp only [hnext, ↓reduceIte, initRun] at hok ⊢
              right; right
              refine ⟨by simp, pos, by omega, by omega, fun j => ?_⟩
              by_cases hjk : j.val < k
              · have hj := hall ⟨j.val, hjk⟩
                refine ⟨hj.1, hj.2.1, fun h => hj.2.2 h.1, fun h => by omega⟩
              · have hjeq : j.val = k := by omega
                have hfeq : (⟨j.val, by omega⟩ : Fin L) = ⟨k, by omega⟩ := by ext; exact hjeq
                have hsub : j.val - pos = st₀ := by omega
                rw [hfeq, hsub]
                refine ⟨fun h => by omega, fun h => by omega, fun _ => hc, fun h => by omega⟩
          · simp [hc, initRun] at hok
        · -- `st₀ = inp.length + 1`
          dsimp only at hr2; subst hr2
          have hne0 : inp.length + 1 ≠ 0 := by omega
          have hnotlt : ¬ (inp.length + 1 < inp.length) := by omega
          unfold initStep at hok ⊢
          simp only [hne0, hnotlt, eq_self_iff_true, ↓reduceIte] at hok ⊢
          by_cases hc : c ⟨k, by omega⟩ = (none, default)
          · simp only [hc, ↓reduceIte, initRun] at hok ⊢
            right; right
            refine ⟨by simp, pos, by omega, by omega, fun j => ?_⟩
            by_cases hjk : j.val < k
            · exact hall ⟨j.val, hjk⟩
            · have hjeq : j.val = k := by omega
              have hfeq : (⟨j.val, by omega⟩ : Fin L) = ⟨k, by omega⟩ := by ext; exact hjeq
              rw [hfeq]
              refine ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => hc⟩
          · simp [hc, initRun] at hok
  have hL := hinv L le_rfl (by rw [hrun])
  rw [hrun] at hL
  rcases hL with ⟨h0, _⟩ | ⟨_, hlt, _⟩ | ⟨_, pos, hpk, hfit, hall⟩
  · omega
  · omega
  · refine ⟨⟨pos, hpk⟩, ?_, ?_, ?_⟩
    · intro i
      have hi := hall i
      by_cases h1 : i.val < pos
      · have hne : i ≠ ⟨pos, hpk⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [hi.1 h1]; simp [hne]
      · by_cases h2 : i.val = pos
        · have heq : i = ⟨pos, hpk⟩ := by ext; exact h2
          rw [hi.2.1 h2]; simp [heq, TM0.init]
        · by_cases h3 : i.val < pos + inp.length
          · have hne : i ≠ ⟨pos, hpk⟩ := by intro h; apply h2; exact congrArg Fin.val h
            rw [hi.2.2.1 ⟨by omega, h3⟩]; simp [hne]
          · have hne : i ≠ ⟨pos, hpk⟩ := by intro h; apply h2; exact congrArg Fin.val h
            rw [hi.2.2.2 ⟨by omega, h2⟩]; simp [hne]
    · intro i
      have hi := hall i
      change (c i).2 = (Tape.mk₁ inp).nth ((i.val : ℤ) - (pos : ℤ))
      rw [tape_mk1_nth]
      by_cases h1 : i.val < pos
      · have hneg : ¬ (0 : ℤ) ≤ (i.val : ℤ) - (pos : ℤ) := by omega
        rw [hi.1 h1]; simp only [hneg, ↓reduceIte]
      · by_cases h2 : i.val = pos
        · rw [hi.2.1 h2]
          simp only [h2, sub_self, le_refl, ↓reduceIte, Int.toNat_zero]
          cases inp <;> rfl
        · by_cases h3 : i.val < pos + inp.length
          · have hge : (0 : ℤ) ≤ (i.val : ℤ) - (pos : ℤ) := by omega
            have hto : ((i.val : ℤ) - (pos : ℤ)).toNat = i.val - pos := by omega
            rw [hi.2.2.1 ⟨by omega, h3⟩]; simp only [hge, ↓reduceIte, hto]
          · rw [hi.2.2.2 ⟨by omega, h2⟩]
            have hge : (0 : ℤ) ≤ (i.val : ℤ) - (pos : ℤ) := by omega
            have hto : ((i.val : ℤ) - (pos : ℤ)).toNat = i.val - pos := by omega
            have hlen : inp.length ≤ i.val - pos := by omega
            simp only [hge, ↓reduceIte, hto]
            rw [List.getElem?_eq_none hlen]; rfl
    · intro z hz
      change (Tape.mk₁ inp).nth z = default
      rw [tape_mk1_nth]
      split_ifs with h0
      · rcases hz with hlt | hge
        · dsimp only at hlt; omega
        · dsimp only at hge
          have hlen : inp.length ≤ z.toNat := by omega
          rw [List.getElem?_eq_none hlen]; rfl
      · rfl

/-- Fixed finite state component of the `1DiDFA(2)` (independent of `inp`). -/
structure BaseState (Γ Λ : Type) where
  phase   : Fin 3
  ok      : Bool
  mode    : Fin 3
  last2   : Option (ConfigSym Γ Λ)
  sawHalt : Bool
  deriving DecidableEq

def BaseState.equivTuple (Γ Λ : Type) :
    BaseState Γ Λ ≃ Fin 3 × Bool × Fin 3 × Option (ConfigSym Γ Λ) × Bool where
  toFun b := (b.phase, b.ok, b.mode, b.last2, b.sawHalt)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (Γ Λ : Type) [Fintype Γ] [Fintype Λ] : Fintype (BaseState Γ Λ) :=
  Fintype.ofEquiv _ (BaseState.equivTuple Γ Λ).symm

/-- Pairwise alignment check between head 1 (`s1` in config `j`) and head 2 (`s2` in config `j+1`). -/
def alignOk {Γ Λ : Type} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (s1 s2 : ConfigSym Γ Λ) : Bool :=
  (s2.cfgCol == !s1.cfgCol) &&
  (s2.cellCol == s1.cellCol) &&
  (s2.left.isNone == s1.left.isNone) &&
  (s2.right.isNone == s1.right.isNone) &&
  (localNext M s1.left s1.mid s1.right == some s2.mid)

/-- Head-2 consistency check between consecutive symbols `prev` and `s2` in `mode = 2`. -/
def head2Step {Γ Λ : Type} [DecidableEq Γ] [DecidableEq Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (sawHalt : Bool) (prev s2 : ConfigSym Γ Λ) : Bool × Bool :=
  if s2.cfgCol == prev.cfgCol then
    if s2.cellCol == prev.cellCol then
      (s2 == prev, sawHalt || isHaltingCell M s2.mid)
    else
      ((prev.right == some s2.mid) && (s2.left == some prev.mid),
       sawHalt || isHaltingCell M s2.mid)
  else
    (prev.right.isNone && s2.left.isNone && !s2.cellCol,
     isHaltingCell M s2.mid)

/-- Data-independent head moves determined purely by `phase`. -/
def phaseDirs : Fin 3 → MoveDir × MoveDir
  | ⟨0, _⟩ => (.stay, .right)
  | ⟨1, _⟩ => (.stay, .right)
  | ⟨2, _⟩ => (.right, .right)

def nextPhase : Fin 3 → Fin 3
  | ⟨0, _⟩ => ⟨1, by omega⟩
  | ⟨1, _⟩ => ⟨2, by omega⟩
  | ⟨2, _⟩ => ⟨1, by omega⟩

/-- State update body (independent of endmarker halting and head movement directions). -/
def stepBody {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (inp : List Γ) (b : BaseState Γ Λ) (st : ℕ)
    (t1 t2 : TapeSym (EncSym Γ Λ)) : BaseState Γ Λ × ℕ :=
  let ph' := nextPhase b.phase
  if !b.ok then
    (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, 0)
  else if b.phase.val = 0 then
    match t1, t2 with
    | .sym .pad, .sym .pad =>
      (⟨ph', true, ⟨0, by omega⟩, none, false⟩, 0)
    | _, _ =>
      (⟨ph', false, ⟨0, by omega⟩, none, false⟩, 0)
  else
    match t1, t2 with
    | .sym .pad, .sym .pad =>
      if b.mode.val = 0 then
        (⟨ph', true, ⟨0, by omega⟩, none, false⟩, 0)
      else
        (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, 0)
    | .sym .pad, .sym (.cfg s2) =>
      if b.mode.val = 0 then
        let r := initStep inp 0 s2.mid
        let ok' := s2.left.isNone && !s2.cellCol && !s2.cfgCol && r.1
        (⟨ph', ok', ⟨1, by omega⟩, some s2, false⟩, if ok' then r.2 else 0)
      else if b.mode.val = 1 then
        match b.last2 with
        | some prev =>
          let r := initStep inp st s2.mid
          let ok' := !s2.cfgCol && (s2.cellCol == !prev.cellCol) &&
            (prev.right == some s2.mid) && (s2.left == some prev.mid) && r.1
          (⟨ph', ok', ⟨1, by omega⟩, some s2, false⟩, if ok' then r.2 else 0)
        | none =>
          (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, 0)
      else
        (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, 0)
    | .sym (.cfg s1), .sym (.cfg s2) =>
      if b.mode.val = 1 then
        match b.last2 with
        | some prev =>
          let ok' := (st == inp.length + 1) && prev.right.isNone && s2.left.isNone &&
            !s2.cellCol && (s2.cfgCol == !prev.cfgCol) && alignOk M s1 s2
          (⟨ph', ok', ⟨2, by omega⟩, some s2, isHaltingCell M s2.mid⟩, 0)
        | none =>
          (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, 0)
      else if b.mode.val = 2 then
        match b.last2 with
        | some prev =>
          let h2 := head2Step M b.sawHalt prev s2
          let ok' := h2.1 && alignOk M s1 s2
          (⟨ph', ok', ⟨2, by omega⟩, some s2, h2.2⟩, 0)
        | none =>
          (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, 0)
      else
        (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, 0)
    | _, _ =>
      (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, 0)

/-- Symbolic state transition of the `1DiDFA(2)` verifier for `(M, inp)`.
    Halts whenever either head scans `⊲`; otherwise moves strictly according to `phaseDirs b.phase`. -/
def stepLogic {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (inp : List Γ) (b : BaseState Γ Λ) (st : ℕ)
    (t1 t2 : TapeSym (EncSym Γ Λ)) : Option (BaseState Γ Λ × ℕ × (MoveDir × MoveDir)) :=
  match t1, t2 with
  | .rightEnd, _ => none
  | _, .rightEnd => none
  | _, _ =>
    let res := stepBody M inp b st t1 t2
    some (res.1, res.2, phaseDirs b.phase)

/-- Accepting predicate on `BaseState`. -/
def baseAccept {Γ Λ : Type} (b : BaseState Γ Λ) : Bool :=
  b.ok && (b.phase.val == 1) && (b.mode.val == 2) &&
    (match b.last2 with | some s => s.right.isNone | none => false) &&
    b.sawHalt

/-- Initial `BaseState`. -/
def initBase (Γ Λ : Type) : BaseState Γ Λ :=
  ⟨⟨0, by omega⟩, true, ⟨0, by omega⟩, none, false⟩

/-- Concrete `MHDFA` table construction for the `1DiDFA(2)` verifier `A(M, inp)`. -/
noncomputable def build1DiDFA2 {Γ Λ : Type}
    [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
    [Fintype Λ] [DecidableEq Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (inp : List Γ) : MHDFA (EncSym Γ Λ) 2 :=
  let eB := Fintype.equivFin (BaseState Γ Λ)
  let B := Fintype.card (BaseState Γ Λ)
  let eT := MHDFA.symTupleEquiv (EncSym Γ Λ) 2
  let T := Fintype.card (Fin 2 → TapeSym (EncSym Γ Λ))
  let N := B * (inp.length + 2)
  { numStates := N
    init := (eB (initBase Γ Λ)).val
    accept := (List.range N).map fun s =>
      if h : s % B < B then baseAccept (eB.symm ⟨s % B, h⟩) else false
    trans := (List.range N).map fun s =>
      (List.range T).map fun tIdx =>
        if hB : s % B < B then
          if hT : tIdx < T then
            let b := eB.symm ⟨s % B, hB⟩
            let st := s / B
            let syms := eT.symm ⟨tIdx, hT⟩
            match stepLogic M inp b st (syms 0) (syms 1) with
            | none => none
            | some (b', st', (d1, d2)) =>
              some ((eB b').val + B * st', [d1, d2])
          else none
        else none }

section BuildProperties

variable {Γ Λ : Type}
  [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
  [Fintype Λ] [DecidableEq Λ] [Inhabited Λ]

/-- State encoding `(b, st) ↦ (eB b).val + B * st`. -/
noncomputable def encSt (Γ Λ : Type) [Fintype Γ] [Fintype Λ]
    (b : BaseState Γ Λ) (st : ℕ) : ℕ :=
  (Fintype.equivFin (BaseState Γ Λ) b).val + Fintype.card (BaseState Γ Λ) * st

theorem card_base_pos : 0 < Fintype.card (BaseState Γ Λ) :=
  Fintype.card_pos_iff.mpr ⟨initBase Γ Λ⟩

theorem encSt_lt (inp : List Γ) (b : BaseState Γ Λ) {st : ℕ} (hst : st < inp.length + 2) :
    encSt Γ Λ b st < Fintype.card (BaseState Γ Λ) * (inp.length + 2) := by
  unfold encSt
  have h1 := (Fintype.equivFin (BaseState Γ Λ) b).isLt
  have h2 : Fintype.card (BaseState Γ Λ) * (st + 1) ≤
      Fintype.card (BaseState Γ Λ) * (inp.length + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_succ] at h2
  omega

theorem stepBody_phase (M : TM0.Machine Γ Λ) (inp : List Γ)
    (b : BaseState Γ Λ) (st : ℕ) (t1 t2 : TapeSym (EncSym Γ Λ)) :
    (stepBody M inp b st t1 t2).1.phase = nextPhase b.phase := by
  unfold stepBody
  cases hok : b.ok with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hph : b.phase.val = 0
    · simp only [hph, ↓reduceIte]
      cases t1 with
      | sym a1 => cases t2 with
        | sym a2 => cases a1 <;> cases a2 <;> rfl
        | _ => cases a1 <;> rfl
      | _ => rfl
    · simp only [hph, ↓reduceIte]
      cases t1 with
      | sym a1 => cases t2 with
        | sym a2 =>
          cases a1 with
          | pad =>
            cases a2 with
            | pad => by_cases hm : b.mode.val = 0 <;> simp [hm]
            | cfg s2 =>
              by_cases hm0 : b.mode.val = 0
              · simp [hm0]
              · by_cases hm1 : b.mode.val = 1
                · simp only [hm0, hm1, ↓reduceIte]; cases b.last2 <;> rfl
                · simp [hm0, hm1]
          | cfg s1 =>
            cases a2 with
            | pad => rfl
            | cfg s2 =>
              by_cases hm1 : b.mode.val = 1
              · simp only [hm1, ↓reduceIte]; cases b.last2 <;> rfl
              · by_cases hm2 : b.mode.val = 2
                · simp only [hm1, hm2, ↓reduceIte]; cases b.last2 <;> rfl
                · simp [hm1, hm2]
        | _ => cases a1 <;> rfl
      | _ => rfl

theorem stepBody_st_lt (M : TM0.Machine Γ Λ) (inp : List Γ)
    (b : BaseState Γ Λ) (st : ℕ) (t1 t2 : TapeSym (EncSym Γ Λ)) :
    (stepBody M inp b st t1 t2).2 < inp.length + 2 := by
  unfold stepBody
  cases hok : b.ok with
  | false => simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hph : b.phase.val = 0
    · simp only [hph, ↓reduceIte]
      cases t1 with
      | sym a1 => cases t2 with
        | sym a2 => cases a1 <;> cases a2 <;> simp
        | _ => cases a1 <;> simp
      | _ => simp
    · simp only [hph, ↓reduceIte]
      cases t1 with
      | sym a1 => cases t2 with
        | sym a2 =>
          cases a1 with
          | pad =>
            cases a2 with
            | pad => by_cases hm : b.mode.val = 0 <;> simp [hm]
            | cfg s2 =>
              by_cases hm0 : b.mode.val = 0
              · simp only [hm0, ↓reduceIte]; split_ifs
                · exact initStep_snd_lt inp 0 s2.mid
                · omega
              · by_cases hm1 : b.mode.val = 1
                · simp only [hm0, hm1, ↓reduceIte]
                  cases b.last2 with
                  | none => simp
                  | some prev =>
                    change (if _ then (initStep inp st s2.mid).2 else 0) < inp.length + 2
                    split_ifs
                    · exact initStep_snd_lt inp st s2.mid
                    · omega
                · simp [hm0, hm1]
          | cfg s1 =>
            cases a2 with
            | pad => simp
            | cfg s2 =>
              by_cases hm1 : b.mode.val = 1
              · simp only [hm1, ↓reduceIte]; cases b.last2 <;> simp
              · by_cases hm2 : b.mode.val = 2
                · simp only [hm1, hm2, ↓reduceIte]; cases b.last2 <;> simp
                · simp [hm1, hm2]
        | _ => cases a1 <;> simp
      | _ => simp

theorem stepLogic_st_lt (M : TM0.Machine Γ Λ) (inp : List Γ)
    (b : BaseState Γ Λ) (st : ℕ) (t1 t2 : TapeSym (EncSym Γ Λ))
    {b' st' d} (h : stepLogic M inp b st t1 t2 = some (b', st', d)) :
    st' < inp.length + 2 := by
  unfold stepLogic at h
  cases t1 <;> cases t2 <;> simp at h
  all_goals (rcases h with ⟨_, rfl, _⟩; exact stepBody_st_lt M inp b st _ _)

theorem stepLogic_props (M : TM0.Machine Γ Λ) (inp : List Γ)
    (b : BaseState Γ Λ) (st : ℕ) (t1 t2 : TapeSym (EncSym Γ Λ))
    {b' st' d1 d2} (h : stepLogic M inp b st t1 t2 = some (b', st', (d1, d2))) :
    t1 ≠ .rightEnd ∧ t2 ≠ .rightEnd ∧ (d1, d2) = phaseDirs b.phase ∧
      (b', st') = stepBody M inp b st t1 t2 := by
  unfold stepLogic at h
  cases t1 with
  | rightEnd => simp at h
  | leftEnd =>
    cases t2 with
    | rightEnd => simp at h
    | _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, h12⟩
      exact ⟨(by intro hc; cases hc), (by intro hc; cases hc), h12.symm, rfl⟩
  | sym a1 =>
    cases t2 with
    | rightEnd => simp at h
    | _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, h12⟩
      exact ⟨(by intro hc; cases hc), (by intro hc; cases hc), h12.symm, rfl⟩

/-- Exact decoding of `delta` on encoded states `(b, st)`. -/
theorem build1DiDFA2_delta (M : TM0.Machine Γ Λ) (inp : List Γ)
    (b : BaseState Γ Λ) {st : ℕ} (hst : st < inp.length + 2)
    (syms : Fin 2 → TapeSym (EncSym Γ Λ)) :
    (build1DiDFA2 M inp).delta (encSt Γ Λ b st) syms =
      match stepLogic M inp b st (syms 0) (syms 1) with
      | none => none
      | some (b', st', (d1, d2)) =>
        some (encSt Γ Λ b' st', fun i => if i.val = 0 then d1 else d2) := by
  have hBpos : 0 < Fintype.card (BaseState Γ Λ) := card_base_pos
  have hbLt : (Fintype.equivFin (BaseState Γ Λ) b).val < Fintype.card (BaseState Γ Λ) :=
    (Fintype.equivFin (BaseState Γ Λ) b).isLt
  have hN : encSt Γ Λ b st < Fintype.card (BaseState Γ Λ) * (inp.length + 2) := encSt_lt inp b hst
  have hmod : encSt Γ Λ b st % Fintype.card (BaseState Γ Λ) =
      (Fintype.equivFin (BaseState Γ Λ) b).val := by
    unfold encSt
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbLt]
  have hdiv : encSt Γ Λ b st / Fintype.card (BaseState Γ Λ) = st := by
    unfold encSt
    rw [Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hbLt, Nat.zero_add]
  have hTlt : (MHDFA.symTupleEquiv (EncSym Γ Λ) 2 syms).val <
      Fintype.card (Fin 2 → TapeSym (EncSym Γ Λ)) :=
    (MHDFA.symTupleEquiv (EncSym Γ Λ) 2 syms).isLt
  unfold MHDFA.delta build1DiDFA2
  simp only [List.getElem?_map, List.getElem?_range hN, Option.map_some, Option.getD_some,
    List.getElem?_range hTlt, Option.join_some]
  simp only [hmod, hbLt, hTlt, ↓reduceDIte, hdiv, Fin.eta, Equiv.symm_apply_apply]
  cases hstep : stepLogic M inp b st (syms 0) (syms 1) with
  | none => rfl
  | some val =>
    rcases val with ⟨b', st', d1, d2⟩
    simp only [Option.some.injEq, Prod.mk.injEq]
    refine ⟨rfl, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

theorem build1DiDFA2_isAccept (M : TM0.Machine Γ Λ) (inp : List Γ)
    (b : BaseState Γ Λ) {st : ℕ} (hst : st < inp.length + 2) :
    (build1DiDFA2 M inp).isAccept (encSt Γ Λ b st) = baseAccept b := by
  have hbLt : (Fintype.equivFin (BaseState Γ Λ) b).val < Fintype.card (BaseState Γ Λ) :=
    (Fintype.equivFin (BaseState Γ Λ) b).isLt
  have hN : encSt Γ Λ b st < Fintype.card (BaseState Γ Λ) * (inp.length + 2) := encSt_lt inp b hst
  have hmod : encSt Γ Λ b st % Fintype.card (BaseState Γ Λ) =
      (Fintype.equivFin (BaseState Γ Λ) b).val := by
    unfold encSt
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hbLt]
  unfold MHDFA.isAccept build1DiDFA2
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hN]
  simp [hmod, hbLt]

/-- `build1DiDFA2 M inp` is ALWAYS a valid `2DFA(2)`. -/
theorem build1DiDFA2_valid (M : TM0.Machine Γ Λ) (inp : List Γ) :
    (build1DiDFA2 M inp).IsValid := by
  set B := Fintype.card (BaseState Γ Λ)
  set eB := Fintype.equivFin (BaseState Γ Λ)
  have hBpos : 0 < B := card_base_pos
  refine ⟨by change 0 < B * (inp.length + 2); positivity,
    by change (eB (initBase Γ Λ)).val < B * (inp.length + 2)
       have := (eB (initBase Γ Λ)).isLt
       have : B * 1 ≤ B * (inp.length + 2) := Nat.mul_le_mul_left B (by omega)
       omega, ?_⟩
  intro s syms s' dirs hs hd
  have hB : s % B < B := Nat.mod_lt s hBpos
  have hst : s / B < inp.length + 2 := by
    change s < B * (inp.length + 2) at hs
    exact Nat.div_lt_of_lt_mul hs
  have hseq : s = encSt Γ Λ (eB.symm ⟨s % B, hB⟩) (s / B) := by
    unfold encSt
    simp only [eB, Equiv.apply_symm_apply]
    exact (Nat.mod_add_div s B).symm
  rw [hseq, build1DiDFA2_delta M inp _ hst] at hd
  cases hstep : stepLogic M inp (eB.symm ⟨s % B, hB⟩) (s / B) (syms 0) (syms 1) with
  | none => simp [hstep] at hd
  | some val =>
    rcases val with ⟨b', st', d1, d2⟩
    simp only [hstep, Option.some.injEq, Prod.mk.injEq] at hd
    rcases hd with ⟨rfl, rfl⟩
    obtain ⟨hn0, hn1, hdirs, _⟩ := stepLogic_props M inp _ _ _ _ hstep
    refine ⟨encSt_lt inp b' (stepLogic_st_lt M inp _ _ _ _ hstep), ?_⟩
    intro i
    rcases hph : (eB.symm ⟨s % B, hB⟩).phase with ⟨v, hv⟩
    rw [hph] at hdirs
    match i with
    | ⟨0, _⟩ =>
      dsimp
      cases h0 : syms 0 with
      | rightEnd => exact absurd h0 hn0
      | leftEnd =>
        match v with
        | 0 => simp only [phaseDirs, Prod.mk.injEq] at hdirs; rw [hdirs.1]; rfl
        | 1 => simp only [phaseDirs, Prod.mk.injEq] at hdirs; rw [hdirs.1]; rfl
        | 2 => simp only [phaseDirs, Prod.mk.injEq] at hdirs; rw [hdirs.1]; rfl
      | sym _ => rfl
    | ⟨1, _⟩ =>
      dsimp
      cases h1 : syms 1 with
      | rightEnd => exact absurd h1 hn1
      | leftEnd =>
        match v with
        | 0 => simp only [phaseDirs, Prod.mk.injEq] at hdirs; rw [hdirs.2]; rfl
        | 1 => simp only [phaseDirs, Prod.mk.injEq] at hdirs; rw [hdirs.2]; rfl
        | 2 => simp only [phaseDirs, Prod.mk.injEq] at hdirs; rw [hdirs.2]; rfl
      | sym _ => rfl

/-- `build1DiDFA2 M inp` is ALWAYS one-way (`1DFA(2)`). -/
theorem build1DiDFA2_oneWay (M : TM0.Machine Γ Λ) (inp : List Γ) :
    (build1DiDFA2 M inp).IsOneWay := by
  set B := Fintype.card (BaseState Γ Λ)
  set eB := Fintype.equivFin (BaseState Γ Λ)
  have hBpos : 0 < B := card_base_pos
  intro s syms s' dirs hd
  by_cases hs : s < B * (inp.length + 2)
  · have hB : s % B < B := Nat.mod_lt s hBpos
    have hst : s / B < inp.length + 2 := Nat.div_lt_of_lt_mul hs
    have hseq : s = encSt Γ Λ (eB.symm ⟨s % B, hB⟩) (s / B) := by
      unfold encSt
      simp only [eB, Equiv.apply_symm_apply]
      exact (Nat.mod_add_div s B).symm
    rw [hseq, build1DiDFA2_delta M inp _ hst] at hd
    cases hstep : stepLogic M inp (eB.symm ⟨s % B, hB⟩) (s / B) (syms 0) (syms 1) with
    | none => simp [hstep] at hd
    | some val =>
      rcases val with ⟨b', st', d1, d2⟩
      simp only [hstep, Option.some.injEq, Prod.mk.injEq] at hd
      rcases hd with ⟨rfl, rfl⟩
      obtain ⟨_, _, hdirs, _⟩ := stepLogic_props M inp _ _ _ _ hstep
      intro i
      rcases hph : (eB.symm ⟨s % B, hB⟩).phase with ⟨v, hv⟩
      rw [hph] at hdirs
      match i, v with
      | ⟨0, _⟩, 0 => simp only [phaseDirs, Prod.mk.injEq] at hdirs; simp [hdirs.1]
      | ⟨0, _⟩, 1 => simp only [phaseDirs, Prod.mk.injEq] at hdirs; simp [hdirs.1]
      | ⟨0, _⟩, 2 => simp only [phaseDirs, Prod.mk.injEq] at hdirs; simp [hdirs.1]
      | ⟨1, _⟩, 0 => simp only [phaseDirs, Prod.mk.injEq] at hdirs; simp [hdirs.2]
      | ⟨1, _⟩, 1 => simp only [phaseDirs, Prod.mk.injEq] at hdirs; simp [hdirs.2]
      | ⟨1, _⟩, 2 => simp only [phaseDirs, Prod.mk.injEq] at hdirs; simp [hdirs.2]
  · unfold MHDFA.delta build1DiDFA2 at hd
    have hge : B * (inp.length + 2) ≤ s := by omega
    have hnone : ((List.range (B * (inp.length + 2))).map fun s =>
      (List.range (Fintype.card (Fin 2 → TapeSym (EncSym Γ Λ)))).map fun tIdx =>
        if hB : s % B < B then
          if hT : tIdx < Fintype.card (Fin 2 → TapeSym (EncSym Γ Λ)) then
            let b := eB.symm ⟨s % B, hB⟩
            let st := s / B
            let syms := MHDFA.symTupleEquiv (EncSym Γ Λ) 2 |>.symm ⟨tIdx, hT⟩
            match stepLogic M inp b st (syms 0) (syms 1) with
            | none => none
            | some (b', st', (d1, d2)) =>
              some ((eB b').val + B * st', [d1, d2])
          else none
        else none)[s]? = none := by
      rw [List.getElem?_eq_none]
      simp [hge]
    rw [hnone] at hd
    simp at hd

/-- Deterministic head trajectory of `build1DiDFA2`:
    head 1 is at `1` (at `t = 0`) and `(t + 1) / 2` (at `t ≥ 1`);
    head 2 is at `t + 1`; phase is `0` at `t = 0`, `1` at odd `t`, `2` at even `t ≥ 2`. -/
def trajPos1 (t : ℕ) : ℕ := if t = 0 then 1 else (t + 1) / 2
def trajPos2 (t : ℕ) : ℕ := t + 1
def trajPhase (t : ℕ) : Fin 3 :=
  if t = 0 then ⟨0, by omega⟩
  else if t % 2 = 1 then ⟨1, by omega⟩
  else ⟨2, by omega⟩

/-- Symbolic state evolution along a word `w` (purely on `(BaseState, ℕ)`). -/
def symRun (M : TM0.Machine Γ Λ) (inp : List Γ) (w : List (EncSym Γ Λ)) :
    ℕ → BaseState Γ Λ × ℕ
  | 0 => (initBase Γ Λ, 0)
  | t + 1 =>
    let prev := symRun M inp w t
    let p1 : Fin (w.length + 2) := ⟨min (trajPos1 t) (w.length + 1), by omega⟩
    let p2 : Fin (w.length + 2) := ⟨min (trajPos2 t) (w.length + 1), by omega⟩
    stepBody M inp prev.1 prev.2 (tapeRead w p1) (tapeRead w p2)

theorem symRun_phase (M : TM0.Machine Γ Λ) (inp : List Γ) (w : List (EncSym Γ Λ)) (t : ℕ) :
    (symRun M inp w t).1.phase = trajPhase t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold symRun
    rw [stepBody_phase, ih]
    unfold trajPhase nextPhase
    by_cases ht0 : t = 0
    · subst ht0; rfl
    · by_cases hmod : t % 2 = 1
      · have hmod' : (t + 1) % 2 ≠ 1 := by omega
        simp [ht0, hmod, hmod']
      · have hmod' : (t + 1) % 2 = 1 := by omega
        simp [ht0, hmod, hmod']

theorem symRun_st_lt (M : TM0.Machine Γ Λ) (inp : List Γ) (w : List (EncSym Γ Λ)) (t : ℕ) :
    (symRun M inp w t).2 < inp.length + 2 := by
  cases t with
  | zero => simp [symRun]
  | succ t => exact stepBody_st_lt M inp _ _ _ _

/-- **Exact trajectory theorem**: for every word `w` and every `t ≤ w.length`,
    `build1DiDFA2` is at encoded state `symRun M inp w t` and exact data-independent
    head positions `(trajPos1 t, trajPos2 t)`; for every `t > w.length`, it has halted (`none`). -/
theorem build1DiDFA2_run_exact (M : TM0.Machine Γ Λ) (inp : List Γ) (w : List (EncSym Γ Λ)) :
    ∀ t : ℕ,
      (ht : t ≤ w.length) →
        (build1DiDFA2 M inp).run w t =
          some (encSt Γ Λ (symRun M inp w t).1 (symRun M inp w t).2,
            fun i => if i.val = 0 then ⟨trajPos1 t, by unfold trajPos1; split_ifs <;> omega⟩
                     else ⟨trajPos2 t, by unfold trajPos2; omega⟩) := by
  intro t
  induction t with
  | zero =>
    intro _
    simp only [MHDFA.run, symRun, encSt, build1DiDFA2, MHDFA.initPos, trajPos1, trajPos2]
    congr 1
    apply Prod.ext
    · simp
    · funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  | succ t ih =>
    intro ht
    have ht' : t ≤ w.length := by omega
    have hprev := ih ht'
    show ((build1DiDFA2 M inp).run w t).bind ((build1DiDFA2 M inp).step w) = _
    rw [hprev, Option.bind_some]
    unfold MHDFA.step
    rw [build1DiDFA2_delta M inp (symRun M inp w t).1 (symRun_st_lt M inp w t)]
    have hp1_le : trajPos1 t ≤ w.length := by unfold trajPos1; split_ifs <;> omega
    have hp1_ge : 1 ≤ trajPos1 t := by unfold trajPos1; split_ifs <;> omega
    have hp2_le : trajPos2 t ≤ w.length := by unfold trajPos2; omega
    have hp2_ge : 1 ≤ trajPos2 t := by unfold trajPos2; omega
    have hread1 : tapeRead w ⟨trajPos1 t, by omega⟩ = .sym (w[trajPos1 t - 1]'(by omega)) :=
      tapeRead_mid w (trajPos1 t) hp1_ge hp1_le
    have hread2 : tapeRead w ⟨trajPos2 t, by omega⟩ = .sym (w[trajPos2 t - 1]'(by omega)) :=
      tapeRead_mid w (trajPos2 t) hp2_ge hp2_le
    have hread1' : tapeRead w ⟨min (trajPos1 t) (w.length + 1), by omega⟩ =
        tapeRead w ⟨trajPos1 t, by omega⟩ := by
      congr 1; ext; dsimp; omega
    have hread2' : tapeRead w ⟨min (trajPos2 t) (w.length + 1), by omega⟩ =
        tapeRead w ⟨trajPos2 t, by omega⟩ := by
      congr 1; ext; dsimp; omega
    simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
    unfold stepLogic
    rw [hread1, hread2]
    dsimp only
    simp only [Option.some.injEq]
    apply Prod.ext
    · conv => rhs; unfold symRun
      dsimp only
      rw [hread1', hread2', hread1, hread2]
    · funext i
      rw [symRun_phase]
      match i with
      | ⟨0, _⟩ =>
        dsimp [trajPhase, trajPos1]
        by_cases ht0 : t = 0
        · subst ht0; rfl
        · by_cases hmod : t % 2 = 1
          · simp only [ht0, hmod, ↓reduceIte, phaseDirs, MoveDir.stepPos]
            ext; dsimp; omega
          · simp only [ht0, hmod, ↓reduceIte, phaseDirs, MoveDir.stepPos]
            have hlt : (t + 1) / 2 + 1 < w.length + 2 := by omega
            simp only [hlt, ↓reduceDIte]
            ext; dsimp; omega
      | ⟨1, _⟩ =>
        dsimp [trajPhase, trajPos2]
        by_cases ht0 : t = 0
        · subst ht0
          simp only [↓reduceIte, phaseDirs, MoveDir.stepPos]
          have hlt : 1 + 1 < w.length + 2 := by omega
          simp [hlt]
        · by_cases hmod : t % 2 = 1
          · simp only [ht0, hmod, ↓reduceIte, phaseDirs, MoveDir.stepPos]
            have hlt : t + 1 + 1 < w.length + 2 := by omega
            simp [hlt]
          · simp only [ht0, hmod, ↓reduceIte, phaseDirs, MoveDir.stepPos]
            have hlt : t + 1 + 1 < w.length + 2 := by omega
            simp [hlt]

/-- At step `t = w.length`, `build1DiDFA2` halts immediately (since head 2 is at `w.length + 1`). -/
theorem build1DiDFA2_halts_at_len (M : TM0.Machine Γ Λ) (inp : List Γ) (w : List (EncSym Γ Λ)) :
    (build1DiDFA2 M inp).step w
      (encSt Γ Λ (symRun M inp w w.length).1 (symRun M inp w w.length).2,
        fun i => if i.val = 0 then ⟨trajPos1 w.length, by unfold trajPos1; split_ifs <;> omega⟩
                 else ⟨trajPos2 w.length, by unfold trajPos2; omega⟩) = none := by
  unfold MHDFA.step
  rw [build1DiDFA2_delta M inp (symRun M inp w w.length).1 (symRun_st_lt M inp w w.length)]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_one, one_ne_zero]
  have hread2 : tapeRead w ⟨trajPos2 w.length, by unfold trajPos2; omega⟩ = .rightEnd := by
    unfold trajPos2; exact tapeRead_end w
  rw [hread2]
  unfold stepLogic
  cases tapeRead w ⟨trajPos1 w.length, by unfold trajPos1; split_ifs <;> omega⟩ <;> rfl

theorem build1DiDFA2_run_gt (M : TM0.Machine Γ Λ) (inp : List Γ) (w : List (EncSym Γ Λ))
    {t : ℕ} (ht : w.length < t) :
    (build1DiDFA2 M inp).run w t = none := by
  obtain ⟨d, rfl⟩ : ∃ d, t = w.length + d + 1 := ⟨t - w.length - 1, by omega⟩
  induction d with
  | zero =>
    show ((build1DiDFA2 M inp).run w w.length).bind ((build1DiDFA2 M inp).step w) = none
    rw [build1DiDFA2_run_exact M inp w w.length le_rfl, Option.bind_some]
    exact build1DiDFA2_halts_at_len M inp w
  | succ d ih =>
    show ((build1DiDFA2 M inp).run w (w.length + d + 1)).bind ((build1DiDFA2 M inp).step w) = none
    rw [ih (by omega)]; rfl

/-- `build1DiDFA2 M inp` is ALWAYS **data-independent** (Definition 5 of arXiv:0906.3051v1)! -/
theorem build1DiDFA2_dataIndependent (M : TM0.Machine Γ Λ) (inp : List Γ) :
    (build1DiDFA2 M inp).IsDataIndependent := by
  refine ⟨fun n i t => if t ≤ n then some (if i.val = 0 then trajPos1 t else trajPos2 t) else none, ?_⟩
  intro w t i
  by_cases ht : t ≤ w.length
  · rw [build1DiDFA2_run_exact M inp w t ht]
    simp only [ht, ↓reduceIte, Option.map_some]
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  · rw [build1DiDFA2_run_gt M inp w (by omega)]
    simp [ht]

/-- `build1DiDFA2 M inp` halts on EVERY input word `w` at step `t = w.length`. -/
theorem build1DiDFA2_haltsOnAll (M : TM0.Machine Γ Λ) (inp : List Γ) :
    (build1DiDFA2 M inp).HaltsOnAll := fun w =>
  ⟨w.length, _, _, build1DiDFA2_run_exact M inp w w.length le_rfl, build1DiDFA2_halts_at_len M inp w⟩

/-- Clean characterization of acceptance: `w ∈ L(build1DiDFA2 M inp) ↔ baseAccept (symRun M inp w w.length).1 = true`. -/
theorem build1DiDFA2_accepts_iff (M : TM0.Machine Γ Λ) (inp : List Γ) (w : List (EncSym Γ Λ)) :
    (build1DiDFA2 M inp).Accepts w ↔ baseAccept (symRun M inp w w.length).1 = true := by
  constructor
  · rintro ⟨t, s, p, hr, hst, ha⟩
    have h0 := build1DiDFA2_run_exact M inp w w.length le_rfl
    have hs0 := build1DiDFA2_halts_at_len M inp w
    obtain ⟨_, rfl, _⟩ := MHDFA.run_unique_halt (build1DiDFA2 M inp) w hr hst h0 hs0
    rwa [build1DiDFA2_isAccept M inp _ (symRun_st_lt M inp w w.length)] at ha
  · intro ha
    refine ⟨w.length, _, _, build1DiDFA2_run_exact M inp w w.length le_rfl,
      build1DiDFA2_halts_at_len M inp w, ?_⟩
    rw [build1DiDFA2_isAccept M inp _ (symRun_st_lt M inp w w.length)]
    exact ha

end BuildProperties

section Correctness

variable {Γ Λ : Type}
  [Fintype Γ] [DecidableEq Γ] [Inhabited Γ]
  [Fintype Λ] [DecidableEq Λ] [Inhabited Λ]

/-- Encoded `ConfigSym` for cell `i` of window `c` with configuration parity `cfgCol`. -/
def symOfWin {L : ℕ} (c : WinCfg Γ Λ L) (cfgCol : Bool) (i : Fin L) : ConfigSym Γ Λ :=
  ⟨leftNeighbor c i, c i, rightNeighbor c i, i.val % 2 == 1, cfgCol⟩

/-- Arithmetic helper: unique block decomposition `L * 2^j ≤ p < L * 2^(j+1)`. -/
theorem block_decomp {L p : ℕ} (hL : 0 < L) (hp : L ≤ p) :
    let j := Nat.log 2 (p / L)
    L * 2 ^ j ≤ p ∧ p < L * 2 ^ (j + 1) ∧ (p - L * 2 ^ j) / 2 ^ j < L := by
  have hdiv : 1 ≤ p / L := (Nat.le_div_iff_mul_le hL).mpr (by omega)
  have h1 : 2 ^ Nat.log 2 (p / L) ≤ p / L := Nat.pow_log_le_self 2 (by omega)
  have h2 : p / L < 2 ^ (Nat.log 2 (p / L) + 1) := Nat.lt_pow_succ_log_self (by decide) (p / L)
  have hlo : L * 2 ^ Nat.log 2 (p / L) ≤ p := by
    have := Nat.mul_le_mul_left L h1
    have hmul := Nat.mul_div_le p L
    omega
  have hhi : p < L * 2 ^ (Nat.log 2 (p / L) + 1) := by
    have hdiv_lt : p / L + 1 ≤ 2 ^ (Nat.log 2 (p / L) + 1) := by omega
    have hmul := Nat.mul_le_mul_left L hdiv_lt
    have hrem := Nat.div_add_mod p L
    have hmod := Nat.mod_lt p hL
    have : L * (p / L + 1) = L * (p / L) + L := Nat.mul_succ L (p / L)
    omega
  refine ⟨hlo, hhi, ?_⟩
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
  have : L * 2 ^ (Nat.log 2 (p / L) + 1) = L * 2 ^ Nat.log 2 (p / L) + L * 2 ^ Nat.log 2 (p / L) := by
    rw [pow_succ]; ring
  omega

theorem log_div_eq {L p j : ℕ} (hL : 0 < L) (hlo : L * 2 ^ j ≤ p) (hhi : p < L * 2 ^ (j + 1)) :
    Nat.log 2 (p / L) = j := by
  have h1 : 2 ^ j ≤ p / L := (Nat.le_div_iff_mul_le hL).mpr (by rw [Nat.mul_comm]; exact hlo)
  have h2 : p / L < 2 ^ (j + 1) := (Nat.div_lt_iff_lt_mul hL).mpr (by rw [Nat.mul_comm]; exact hhi)
  have hge : j ≤ Nat.log 2 (p / L) := Nat.le_log_of_pow_le (by decide) h1
  have hlt : Nat.log 2 (p / L) < j + 1 := Nat.log_lt_of_lt_pow (by
    have := Nat.two_pow_pos j; omega) h2
  omega

/-- 1-indexed symbol at position `p` of the exponentially stretched encoding of trace `ws`. -/
def encWordAt {L m : ℕ} (ws : Fin (m + 1) → WinCfg Γ Λ L) (p : ℕ) : EncSym Γ Λ :=
  if p < L then .pad
  else
    let j := Nat.log 2 (p / L)
    if hj : j ≤ m then
      let i := (p - L * 2 ^ j) / 2 ^ j
      if hi : i < L then
        .cfg (symOfWin (ws ⟨j, by omega⟩) (j % 2 == 1) ⟨i, hi⟩)
      else .pad
    else .pad

/-- Full exponentially stretched word of length `L * 2^(m+1) - 1` for a `WinStep` trace `ws`. -/
def encWord {L m : ℕ} (ws : Fin (m + 1) → WinCfg Γ Λ L) : List (EncSym Γ Λ) :=
  List.ofFn fun idx : Fin (L * 2 ^ (m + 1) - 1) => encWordAt ws (idx.val + 1)

theorem encWordAt_block {L m : ℕ} (hL : 0 < L) (ws : Fin (m + 1) → WinCfg Γ Λ L)
    {p j : ℕ} (hj : j ≤ m) (hlo : L * 2 ^ j ≤ p) (hhi : p < L * 2 ^ (j + 1)) :
    ∃ hi : (p - L * 2 ^ j) / 2 ^ j < L,
      encWordAt ws p = .cfg (symOfWin (ws ⟨j, by omega⟩) (j % 2 == 1) ⟨(p - L * 2 ^ j) / 2 ^ j, hi⟩) := by
  have hge : ¬ (p < L) := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have : L * 1 ≤ L * 2 ^ j := Nat.mul_le_mul_left L this
    omega
  have hlog : Nat.log 2 (p / L) = j := log_div_eq hL hlo hhi
  have hi : (p - L * 2 ^ j) / 2 ^ j < L := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j)]
    have : L * 2 ^ (j + 1) = L * 2 ^ j + L * 2 ^ j := by rw [pow_succ]; ring
    omega
  refine ⟨hi, ?_⟩
  unfold encWordAt
  simp only [hge, ↓reduceIte, hlog, hj, hi, ↓reduceDIte]

theorem encWord_getElem {L m : ℕ} (hL : 0 < L) (ws : Fin (m + 1) → WinCfg Γ Λ L)
    {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ L * 2 ^ (m + 1) - 1) :
    (encWord ws)[p - 1]'(by
      rw [encWord, List.length_ofFn]
      have h2p : 2 ≤ 2 ^ (m + 1) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ m + 1 by omega)
        simpa using this
      have := Nat.mul_le_mul hL h2p
      omega) = encWordAt ws p := by
  unfold encWord
  rw [List.getElem_ofFn]
  dsimp only
  congr 1; omega

/-- Helper: splitting `List.ofFn f` at index `k < L` (cleanly avoiding dependent rewrites). -/
theorem list_ofFn_split {α : Type*} {L k : ℕ} (hk : k < L) (f : Fin L → α) :
    List.ofFn f =
      (List.ofFn fun i : Fin k => f ⟨i.val, by have := i.isLt; omega⟩) ++
      (f ⟨k, hk⟩ :: List.ofFn fun i : Fin (L - (k + 1)) =>
        f ⟨i.val + (k + 1), by have := i.isLt; omega⟩) := by
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    rw [List.getElem_ofFn]
    by_cases ha : idx < k
    · rw [List.getElem_append_left (by simp; exact ha), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn]
      by_cases hb : idx = k
      · subst hb; simp
      · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : idx - k ≠ 0)
        simp only [hd, List.getElem_cons_succ, List.getElem_ofFn]
        congr 1; ext; dsimp; omega

/-- Helper: `alignOk` holds between cell `i` of `ws j` and cell `i` of `ws (j + 1)`. -/
theorem alignOk_of_winStep (M : TM0.Machine Γ Λ) {L : ℕ} {c₁ c₂ : WinCfg Γ Λ L}
    (hw : WinStep M c₁ c₂) (b : Bool) (i : Fin L) :
    alignOk M (symOfWin c₁ b i) (symOfWin c₂ (!b) i) = true := by
  unfold alignOk symOfWin
  have hL : (leftNeighbor c₂ i).isNone = (leftNeighbor c₁ i).isNone := by
    unfold leftNeighbor; split_ifs <;> rfl
  have hR : (rightNeighbor c₂ i).isNone = (rightNeighbor c₁ i).isNone := by
    unfold rightNeighbor; split_ifs <;> rfl
  simp [hL, hR, hw i]

/-- Symbolic run invariant on `encWord ws` for any valid `WinStep` trace `ws`. -/
private theorem symRun_encWord_inv (M : TM0.Machine Γ Λ) (inp : List Γ)
    {L m : ℕ} (hL2 : 2 ≤ L) (hm : 1 ≤ m) (pos₀ : Fin L) (ws : Fin (m + 1) → WinCfg Γ Λ L)
    (hfit : pos₀.val + inp.length ≤ L)
    (hws0 : ws 0 = mkWin L pos₀ (TM0.init inp))
    (hwstep : ∀ j : Fin m, WinStep M (ws j.castSucc) (ws j.succ)) :
    ∀ t (ht : t ≤ (encWord ws).length),
      let res := symRun M inp (encWord ws) t
      res.1.ok = true ∧
      (t < L → res.1.mode.val = 0 ∧ res.1.last2 = none) ∧
      (∀ (hL1 : L ≤ t) (hL2' : t < 2 * L),
        res.1.mode.val = 1 ∧
        res.1.last2 = some (symOfWin (ws 0) false ⟨t - L, by omega⟩) ∧
        (true, res.2) =
          initRun inp (true, 0) (List.ofFn fun idx : Fin (t - L + 1) =>
            ws 0 ⟨idx.val, by have := idx.isLt; omega⟩)) ∧
      (∀ (h2L : 2 * L ≤ t),
        let j := Nat.log 2 (t / L)
        ∃ (hj : j ≤ m) (hi : (t - L * 2 ^ j) / 2 ^ j < L),
          res.1.mode.val = 2 ∧
          res.1.last2 = some (symOfWin (ws ⟨j, by omega⟩) (j % 2 == 1) ⟨(t - L * 2 ^ j) / 2 ^ j, hi⟩) ∧
          (res.1.sawHalt = true ↔
            ∃ (r : ℕ) (hr : r ≤ (t - L * 2 ^ j) / 2 ^ j),
              isHaltingCell M (ws ⟨j, by omega⟩ ⟨r, by omega⟩) = true)) := by
  set w := encWord ws
  have hLpos : 0 < L := by omega
  have hpow2 : 4 ≤ 2 ^ (m + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact this
  have hlen : w.length = L * 2 ^ (m + 1) - 1 := by simp [w, encWord]
  have hlen_ge : 2 * L ≤ w.length := by
    have : L * 4 ≤ L * 2 ^ (m + 1) := Nat.mul_le_mul_left L hpow2
    omega
  intro t ht
  induction t with
  | zero =>
    dsimp only [symRun, initBase]
    refine ⟨rfl, fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega⟩
  | succ t ih =>
      obtain ⟨hok, hpre, hmid, hpost⟩ := ih (by omega)
      have hp1_le : trajPos1 t ≤ w.length := by unfold trajPos1; split_ifs <;> omega
      have hp1_ge : 1 ≤ trajPos1 t := by unfold trajPos1; split_ifs <;> omega
      have hp2_le : trajPos2 t ≤ w.length := by unfold trajPos2; omega
      have hp2_ge : 1 ≤ trajPos2 t := by unfold trajPos2; omega
      have hr1 : tapeRead w ⟨min (trajPos1 t) (w.length + 1), by omega⟩ =
          .sym (encWordAt ws (trajPos1 t)) := by
        have hmin : min (trajPos1 t) (w.length + 1) = trajPos1 t := by omega
        have heq : (⟨min (trajPos1 t) (w.length + 1), by omega⟩ : Fin (w.length + 2)) =
            ⟨trajPos1 t, by omega⟩ := by ext; exact hmin
        rw [heq, tapeRead_mid w (trajPos1 t) hp1_ge hp1_le]
        congr 1
        exact encWord_getElem hLpos ws hp1_ge (by omega)
      have hr2 : tapeRead w ⟨min (trajPos2 t) (w.length + 1), by omega⟩ =
          .sym (encWordAt ws (trajPos2 t)) := by
        have hmin : min (trajPos2 t) (w.length + 1) = trajPos2 t := by omega
        have heq : (⟨min (trajPos2 t) (w.length + 1), by omega⟩ : Fin (w.length + 2)) =
            ⟨trajPos2 t, by omega⟩ := by ext; exact hmin
        rw [heq, tapeRead_mid w (trajPos2 t) hp2_ge hp2_le]
        congr 1
        exact encWord_getElem hLpos ws hp2_ge (by omega)
      have hstep_eq : symRun M inp w (t + 1) =
          stepBody M inp (symRun M inp w t).1 (symRun M inp w t).2
            (.sym (encWordAt ws (trajPos1 t))) (.sym (encWordAt ws (trajPos2 t))) := by
        conv => lhs; unfold symRun
        dsimp only
        rw [hr1, hr2]
      dsimp only
      rw [hstep_eq]
      have hph : (symRun M inp w t).1.phase = trajPhase t := symRun_phase M inp w t
      by_cases ht0 : t = 0
      · -- Step `0 → 1`: reads `(1, 1) = (.pad, .pad)`.
        subst ht0
        have hp1 : encWordAt ws (trajPos1 0) = .pad := by
          unfold encWordAt trajPos1; simp [show 1 < L by omega]
        have hp2 : encWordAt ws (trajPos2 0) = .pad := by
          unfold encWordAt trajPos2; simp [show 1 < L by omega]
        rw [hp1, hp2]
        have hph0 : (symRun M inp w 0).1.phase.val = 0 := by rw [hph]; rfl
        unfold stepBody
        simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph0]
        refine ⟨by simp, fun _ => ⟨by simp, by simp⟩, fun h => by omega, fun h => by omega⟩
      · -- `t ≥ 1`, so `phase ≠ 0`, `trajPos1 t = (t + 1) / 2`, `trajPos2 t = t + 1`.
        have hph_ne0 : (symRun M inp w t).1.phase.val ≠ 0 := by
          rw [hph]; unfold trajPhase; simp only [ht0, ↓reduceIte]; split_ifs <;> decide
        have hp1_val : trajPos1 t = (t + 1) / 2 := by unfold trajPos1; simp [ht0]
        have hp2_val : trajPos2 t = t + 1 := rfl
        by_cases hlt1 : t + 1 < L
        · -- Regime 1: both heads read `.pad`.
          have hp1 : encWordAt ws (trajPos1 t) = .pad := by
            rw [hp1_val]; unfold encWordAt; simp [show (t + 1) / 2 < L by omega]
          have hp2 : encWordAt ws (trajPos2 t) = .pad := by
            rw [hp2_val]; unfold encWordAt; simp [hlt1]
          obtain ⟨hmode, _⟩ := hpre (by omega)
          rw [hp1, hp2]
          unfold stepBody
          simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph_ne0, hmode]
          exact ⟨by simp, fun _ => ⟨by simp, by simp⟩, fun h => by omega, fun h => by omega⟩
        · by_cases heqL : t + 1 = L
          · -- First symbol of `c₁`! Head 1 is at `L / 2 < L` (`.pad`), head 2 is at `L` (`c₁[0]`).
            have hp1 : encWordAt ws (trajPos1 t) = .pad := by
              rw [hp1_val]; unfold encWordAt; simp [show (t + 1) / 2 < L by omega]
            obtain ⟨hi0, hp2⟩ := encWordAt_block hLpos ws (p := trajPos2 t) (j := 0) (by omega)
              (by rw [hp2_val]; simp; omega) (by rw [hp2_val]; simp; omega)
            have hi0_val : (⟨(trajPos2 t - L * 2 ^ 0) / 2 ^ 0, hi0⟩ : Fin L) = ⟨0, hLpos⟩ := by
              ext; dsimp [trajPos2]; omega
            rw [hi0_val] at hp2
            obtain ⟨hmode, _⟩ := hpre (by omega)
            have hinitFull : initRun inp (true, 0) (List.ofFn (ws 0)) = (true, inp.length + 1) := by
              rw [hws0]; exact initRun_mkWin inp pos₀ hfit
            have hinit1 : (initStep inp 0 (ws 0 ⟨0, hLpos⟩)).1 = true := by
              have hsplit : List.ofFn (ws 0) =
                  ws 0 ⟨0, hLpos⟩ :: List.ofFn (fun idx : Fin (L - 1) =>
                    ws 0 ⟨idx.val + 1, by have := idx.isLt; omega⟩) := by
                apply List.ext_getElem
                · simp; omega
                · intro idx h1 h2
                  cases idx with
                  | zero => simp
                  | succ idx => simp
              rw [hsplit] at hinitFull
              simp only [initRun] at hinitFull
              cases hr : (initStep inp 0 (ws 0 ⟨0, hLpos⟩)).1 with
              | true => rfl
              | false =>
                have hpair : initStep inp 0 (ws 0 ⟨0, hLpos⟩) =
                    (false, (initStep inp 0 (ws 0 ⟨0, hLpos⟩)).2) := Prod.ext hr rfl
                rw [hpair] at hinitFull
                have hf := initRun_false inp (initStep inp 0 (ws 0 ⟨0, hLpos⟩)).2
                  (List.ofFn fun idx : Fin (L - 1) =>
                    ws 0 ⟨idx.val + 1, by have := idx.isLt; omega⟩)
                rw [hinitFull] at hf; simp at hf
            rw [hp1, hp2]
            unfold stepBody
            simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph_ne0, hmode]
            have hleft0 : (symOfWin (ws 0) false ⟨0, hLpos⟩).left.isNone = true := by
              simp [symOfWin, leftNeighbor]
            have hcol0 : !(symOfWin (ws 0) false ⟨0, hLpos⟩).cellCol = true := by
              simp [symOfWin]
            have hcfg0 : !(symOfWin (ws 0) false ⟨0, hLpos⟩).cfgCol = true := by
              simp [symOfWin]
            have hok' : ((symOfWin (ws 0) false ⟨0, hLpos⟩).left.isNone &&
                !(symOfWin (ws 0) false ⟨0, hLpos⟩).cellCol &&
                !(symOfWin (ws 0) false ⟨0, hLpos⟩).cfgCol &&
                (initStep inp 0 (symOfWin (ws 0) false ⟨0, hLpos⟩).mid).1) = true := by
              simp only [hleft0, hcol0, hcfg0, Bool.true_and]
              simpa [symOfWin] using hinit1
            have hfin0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
            have h0mod : (0 % 2 == 1) = false := by decide
            simp only [h0mod, hfin0]
            refine ⟨by simp [hok'], fun h => by omega, fun _ _ => ?_, fun h => by omega⟩
            have hsub0 : (⟨t + 1 - L, by omega⟩ : Fin L) = ⟨0, hLpos⟩ := by ext; dsimp; omega
            refine ⟨by simp, by simp [hsub0], ?_⟩
            have h1len : t + 1 - L + 1 = 1 := by omega
            have hlist1 : (List.ofFn fun idx : Fin (t + 1 - L + 1) =>
                ws 0 ⟨idx.val, by have := idx.isLt; omega⟩) = [ws 0 ⟨0, hLpos⟩] := by
              apply List.ext_getElem
              · simp [h1len]
              · intro idx h1 h2
                have hidx0 : idx = 0 := by simp at h2; omega
                subst hidx0
                rw [List.getElem_ofFn]; rfl
            rw [hlist1]
            simp only [hok', ↓reduceIte]
            simp only [initRun, symOfWin]
            exact Prod.ext hinit1.symm rfl
          · by_cases hlt2L : t + 1 < 2 * L
            · -- Subsequent symbol of `c₁`!
              have hp1 : encWordAt ws (trajPos1 t) = .pad := by
                rw [hp1_val]; unfold encWordAt; simp [show (t + 1) / 2 < L by omega]
              obtain ⟨hi2, hp2⟩ := encWordAt_block hLpos ws (p := trajPos2 t) (j := 0) (by omega)
                (by rw [hp2_val]; simp; omega) (by rw [hp2_val]; simp; omega)
              have hi2_val : (⟨(trajPos2 t - L * 2 ^ 0) / 2 ^ 0, hi2⟩ : Fin L) =
                  ⟨t + 1 - L, by omega⟩ := by
                ext; dsimp [trajPos2]; omega
              rw [hi2_val] at hp2
              obtain ⟨hmode, hlast, hinit_prev⟩ := hmid (by omega) (by omega)
              have hprefix_split : List.ofFn (ws 0) =
                  (List.ofFn fun idx : Fin (t - L + 1) => ws 0 ⟨idx.val, by have := idx.isLt; omega⟩) ++
                  (ws 0 ⟨t + 1 - L, by omega⟩ ::
                    (List.ofFn fun idx : Fin (L - (t + 1 - L + 1)) =>
                      ws 0 ⟨idx.val + (t + 1 - L + 1), by have := idx.isLt; omega⟩)) := by
                have hk : t - L + 1 = t + 1 - L := by omega
                have hsp := list_ofFn_split (k := t + 1 - L) (by omega) (ws 0)
                rw [hsp]; congr 1
                apply List.ext_getElem
                · simp [hk]
                · intro idx h1 h2; rw [List.getElem_ofFn, List.getElem_ofFn]
              have hinit_step_ok : (initStep inp (symRun M inp w t).2 (ws 0 ⟨t + 1 - L, by omega⟩)).1 = true := by
                have hinitFull : initRun inp (true, 0) (List.ofFn (ws 0)) = (true, inp.length + 1) := by
                  rw [hws0]; exact initRun_mkWin inp pos₀ hfit
                rw [hprefix_split, initRun_append, ← hinit_prev] at hinitFull
                simp only [initRun] at hinitFull
                cases hr : (initStep inp (symRun M inp w t).2 (ws 0 ⟨t + 1 - L, by omega⟩)).1 with
                | true => rfl
                | false =>
                  have hpair : initStep inp (symRun M inp w t).2 (ws 0 ⟨t + 1 - L, by omega⟩) =
                      (false, (initStep inp (symRun M inp w t).2 (ws 0 ⟨t + 1 - L, by omega⟩)).2) :=
                    Prod.ext hr rfl
                  rw [hpair] at hinitFull
                  have hf := initRun_false inp
                    (initStep inp (symRun M inp w t).2 (ws 0 ⟨t + 1 - L, by omega⟩)).2
                    (List.ofFn fun idx : Fin (L - (t + 1 - L + 1)) =>
                      ws 0 ⟨idx.val + (t + 1 - L + 1), by have := idx.isLt; omega⟩)
                  rw [hinitFull] at hf; simp at hf
              rw [hp1, hp2]
              unfold stepBody
              have hfin0 : (⟨0, by omega⟩ : Fin (m + 1)) = 0 := rfl
              have h0mod : (0 % 2 == 1) = false := by decide
              simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph_ne0, hmode,
                show (1 : ℕ) ≠ 0 by decide, hlast, h0mod, hfin0]
              have hok' : (!(symOfWin (ws 0) false ⟨t + 1 - L, by omega⟩).cfgCol &&
                  ((symOfWin (ws 0) false ⟨t + 1 - L, by omega⟩).cellCol ==
                    !(symOfWin (ws 0) false ⟨t - L, by omega⟩).cellCol) &&
                  ((symOfWin (ws 0) false ⟨t - L, by omega⟩).right ==
                    some (symOfWin (ws 0) false ⟨t + 1 - L, by omega⟩).mid) &&
                  ((symOfWin (ws 0) false ⟨t + 1 - L, by omega⟩).left ==
                    some (symOfWin (ws 0) false ⟨t - L, by omega⟩).mid) &&
                  (initStep inp (symRun M inp w t).2
                    (symOfWin (ws 0) false ⟨t + 1 - L, by omega⟩).mid).1) = true := by
                have hflip : ((t + 1 - L) % 2 == 1) = !((t - L) % 2 == 1) := by
                  have : t + 1 - L = (t - L) + 1 := by omega
                  rw [this]; cases Nat.mod_two_eq_zero_or_one (t - L) with
                  | inl h => simp [Nat.add_mod, h]
                  | inr h => simp [Nat.add_mod, h]
                have hR : rightNeighbor (ws 0) ⟨t - L, by omega⟩ = some (ws 0 ⟨t + 1 - L, by omega⟩) := by
                  unfold rightNeighbor
                  rw [dif_pos (by dsimp; omega)]
                  congr 1; congr 1; ext; dsimp; omega
                have hL' : leftNeighbor (ws 0) ⟨t + 1 - L, by omega⟩ = some (ws 0 ⟨t - L, by omega⟩) := by
                  unfold leftNeighbor
                  rw [dif_pos (by dsimp; omega)]
                  congr 1; congr 1; ext; dsimp; omega
                simp [symOfWin, hflip, hR, hL', hinit_step_ok]
              refine ⟨by simp [hok'], fun h => by omega, fun _ _ => ?_, fun h => by omega⟩
              refine ⟨by simp, by simp, ?_⟩
              have hlist_eq : (List.ofFn fun idx : Fin (t + 1 - L + 1) =>
                  ws 0 ⟨idx.val, by have := idx.isLt; omega⟩) =
                  (List.ofFn fun idx : Fin (t - L + 1) =>
                    ws 0 ⟨idx.val, by have := idx.isLt; omega⟩) ++
                  [ws 0 ⟨t + 1 - L, by omega⟩] := by
                apply List.ext_getElem
                · simp; omega
                · intro idx h1 h2
                  rw [List.getElem_ofFn]
                  by_cases ha : idx < t - L + 1
                  · rw [List.getElem_append_left (by simp; exact ha), List.getElem_ofFn]
                  · have hidx : idx = t + 1 - L := by simp at h1; omega
                    rw [List.getElem_append_right (by simp; omega)]
                    simp [show idx - (t - L + 1) = 0 by omega, hidx]
              rw [hlist_eq, initRun_append, ← hinit_prev]
              simp only [hok', ↓reduceIte]
              simp only [initRun, symOfWin]
              exact Prod.ext hinit_step_ok.symm rfl
            · -- Regime 3: `t + 1 ≥ 2 * L`! Both heads read `cfg`!
              have h2L : 2 * L ≤ t + 1 := by omega
              obtain ⟨hlo2, hhi2, hi2_lt⟩ := block_decomp hLpos (show L ≤ t + 1 by omega)
              set j2 := Nat.log 2 ((t + 1) / L)
              have hj2_pos : 1 ≤ j2 := by
                have h2le : 2 ≤ (t + 1) / L := (Nat.le_div_iff_mul_le hLpos).mpr (by omega)
                exact Nat.le_log_of_pow_le (by decide) (by simpa using h2le)
              have hj2_le : j2 ≤ m := by
                by_contra hgt
                have hge : m + 1 ≤ j2 := by omega
                have hpow : 2 ^ (m + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by decide) hge
                have := Nat.mul_le_mul_left L hpow
                omega
              let j1 := j2 - 1
              have hj1_succ : j1 + 1 = j2 := by omega
              have hj1_lt : j1 < m := by omega
              have hlo1 : L * 2 ^ j1 ≤ trajPos1 t := by
                rw [hp1_val]
                have : L * 2 ^ j2 = 2 * (L * 2 ^ j1) := by rw [← hj1_succ, pow_succ]; ring
                omega
              have hhi1 : trajPos1 t < L * 2 ^ (j1 + 1) := by
                rw [hp1_val, hj1_succ]
                have : L * 2 ^ (j2 + 1) = 2 * (L * 2 ^ j2) := by rw [pow_succ]; ring
                omega
              obtain ⟨hi1, hp1⟩ := encWordAt_block hLpos ws (p := trajPos1 t) (j := j1) (by omega) hlo1 hhi1
              obtain ⟨hi2, hp2⟩ := encWordAt_block hLpos ws (p := trajPos2 t) (j := j2) hj2_le
                (by rw [hp2_val]; exact hlo2) (by rw [hp2_val]; exact hhi2)
              have hcell_eq : (trajPos1 t - L * 2 ^ j1) / 2 ^ j1 =
                  (trajPos2 t - L * 2 ^ j2) / 2 ^ j2 := by
                rw [hp1_val, hp2_val]
                have hpow : 2 ^ j2 = 2 * 2 ^ j1 := by rw [← hj1_succ, pow_succ]; ring
                have hLpow : L * 2 ^ j2 = 2 * (L * 2 ^ j1) := by rw [hpow]; ring
                have hdiv2 : ((t + 1) / 2 - L * 2 ^ j1) = (t + 1 - L * 2 ^ j2) / 2 := by
                  rw [hLpow]; omega
                rw [hdiv2, hpow, Nat.div_div_eq_div_mul]
              have hfin_cell : (⟨(trajPos1 t - L * 2 ^ j1) / 2 ^ j1, hi1⟩ : Fin L) =
                  ⟨(trajPos2 t - L * 2 ^ j2) / 2 ^ j2, hi2⟩ := by ext; exact hcell_eq
              set ci : Fin L := ⟨(trajPos2 t - L * 2 ^ j2) / 2 ^ j2, hi2⟩
              have hpar : (j2 % 2 == 1) = !(j1 % 2 == 1) := by
                rw [← hj1_succ]
                cases Nat.mod_two_eq_zero_or_one j1 with
                | inl h => simp [Nat.add_mod, h]
                | inr h => simp [Nat.add_mod, h]
              have halign : alignOk M
                  (symOfWin (ws ⟨j1, by omega⟩) (j1 % 2 == 1) ⟨(trajPos1 t - L * 2 ^ j1) / 2 ^ j1, hi1⟩)
                  (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci) = true := by
                rw [hfin_cell, hpar]
                have hstepj := hwstep ⟨j1, hj1_lt⟩
                have hsuccj : (⟨j1, hj1_lt⟩ : Fin m).succ = ⟨j2, by omega⟩ := by ext; dsimp; exact hj1_succ
                rw [hsuccj] at hstepj
                exact alignOk_of_winStep M hstepj (j1 % 2 == 1) ci
              rw [hp1, hp2]
              by_cases heq2L : t + 1 = 2 * L
              · -- Exact transition `mode = 1 → 2`!
                obtain ⟨hmode, hlast, hinit_prev⟩ := hmid (by omega) (by omega)
                have hst_full : (symRun M inp w t).2 = inp.length + 1 := by
                  have hfull : initRun inp (true, 0) (List.ofFn (ws 0)) = (true, inp.length + 1) := by
                    rw [hws0]; exact initRun_mkWin inp pos₀ hfit
                  have hlist_eq : (List.ofFn fun idx : Fin (t - L + 1) =>
                      ws 0 ⟨idx.val, by have := idx.isLt; omega⟩) = List.ofFn (ws 0) := by
                    apply List.ext_getElem
                    · simp; omega
                    · intro idx h1 h2
                      rw [List.getElem_ofFn, List.getElem_ofFn]
                  rw [hlist_eq, hfull] at hinit_prev
                  exact (Prod.mk.inj hinit_prev).2
                have hj2_1 : j2 = 1 := by
                  have hlo : L * 2 ^ 1 ≤ t + 1 := by simp; omega
                  have hhi : t + 1 < L * 2 ^ (1 + 1) := by simp; omega
                  exact log_div_eq hLpos hlo hhi
                have hci_0 : ci.val = 0 := by
                  dsimp [ci, trajPos2]; rw [hj2_1]; simp; omega
                have hprev_R : (symOfWin (ws 0) false ⟨t - L, by omega⟩).right.isNone = true := by
                  simp [symOfWin, rightNeighbor, show ¬ (t - L + 1 < L) by omega]
                have hcur_L : (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci).left.isNone = true := by
                  simp [symOfWin, leftNeighbor, hci_0]
                have hcur_col : (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci).cellCol = false := by
                  simp [symOfWin, hci_0]
                have hcur_cfg : ((symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci).cfgCol ==
                    !(symOfWin (ws 0) false ⟨t - L, by omega⟩).cfgCol) = true := by
                  simp [symOfWin, hj2_1]
                unfold stepBody
                simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph_ne0, hmode, hlast,
                  hst_full, beq_self_eq_true, hprev_R, hcur_L, hcur_col, Bool.not_false, hcur_cfg,
                  halign, Bool.and_true]
                have hci_def : (t + 1 - L * 2 ^ Nat.log 2 ((t + 1) / L)) /
                    2 ^ Nat.log 2 ((t + 1) / L) = ci.val := rfl
                refine ⟨by simp, fun h => by omega, fun _ h => by omega, fun _ => ?_⟩
                refine ⟨hj2_le, hi2, by simp, rfl, ?_⟩
                constructor
                · intro hh
                  refine ⟨0, by rw [hci_def]; omega, ?_⟩
                  have heq0 : (⟨0, by omega⟩ : Fin L) = ci := by ext; exact hci_0.symm
                  rw [heq0]; exact hh
                · rintro ⟨r, hr, hh⟩
                  have hr0 : r = 0 := by rw [hci_def, hci_0] at hr; omega
                  subst hr0
                  have heq0 : (⟨0, by omega⟩ : Fin L) = ci := by ext; exact hci_0.symm
                  rw [heq0] at hh; exact hh
              · -- Steady `mode = 2` step (`t ≥ 2 * L`)!
                obtain ⟨hj_prev, hi_prev, hmode, hlast, hsaw_prev⟩ := hpost (by omega)
                obtain ⟨hloP, hhiP, _⟩ := block_decomp hLpos (show L ≤ t by omega)
                set jPrev := Nat.log 2 (t / L)
                set ciPrev : Fin L := ⟨(t - L * 2 ^ jPrev) / 2 ^ jPrev, hi_prev⟩
                have hci_def : (t + 1 - L * 2 ^ Nat.log 2 ((t + 1) / L)) /
                    2 ^ Nat.log 2 ((t + 1) / L) = ci.val := rfl
                have hciPrev_def : (t - L * 2 ^ Nat.log 2 (t / L)) /
                    2 ^ Nat.log 2 (t / L) = ciPrev.val := rfl
                unfold stepBody
                simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph_ne0,
                  hmode, show (2 : ℕ) ≠ 1 by decide, hlast, halign, Bool.and_true]
                by_cases hsameBlock : t + 1 < L * 2 ^ (jPrev + 1)
                · have hjEq : j2 = jPrev := log_div_eq hLpos (by omega) hsameBlock
                  have hdiv_step : (t + 1 - L * 2 ^ jPrev) / 2 ^ jPrev =
                      (t - L * 2 ^ jPrev) / 2 ^ jPrev ∨
                      (t + 1 - L * 2 ^ jPrev) / 2 ^ jPrev =
                      (t - L * 2 ^ jPrev) / 2 ^ jPrev + 1 := by
                    have hpos2 : 0 < 2 ^ jPrev := Nat.two_pow_pos jPrev
                    have hsub : t + 1 - L * 2 ^ jPrev = (t - L * 2 ^ jPrev) + 1 := by omega
                    rw [hsub]
                    have hda := Nat.div_add_mod (t - L * 2 ^ jPrev) (2 ^ jPrev)
                    have hmlt := Nat.mod_lt (t - L * 2 ^ jPrev) hpos2
                    by_cases hwrap : (t - L * 2 ^ jPrev) % 2 ^ jPrev + 1 < 2 ^ jPrev
                    · left
                      have : (t - L * 2 ^ jPrev) + 1 =
                          2 ^ jPrev * ((t - L * 2 ^ jPrev) / 2 ^ jPrev) +
                            ((t - L * 2 ^ jPrev) % 2 ^ jPrev + 1) := by omega
                      rw [this, Nat.mul_add_div hpos2, Nat.div_eq_of_lt hwrap, Nat.add_zero]
                    · right
                      have : (t - L * 2 ^ jPrev) + 1 =
                          2 ^ jPrev * ((t - L * 2 ^ jPrev) / 2 ^ jPrev + 1) + 0 := by
                        rw [Nat.mul_succ]; omega
                      rw [this, Nat.add_zero, Nat.mul_div_right _ hpos2]
                  have hci_step : ci.val = ciPrev.val ∨ ci.val = ciPrev.val + 1 := by
                    dsimp [ci, ciPrev, trajPos2]; rw [hjEq]; exact hdiv_step
                  rcases hci_step with hsameCell | hnextCell
                  · -- Same block, same cell!
                    have hsym_eq : symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci =
                        symOfWin (ws ⟨jPrev, by omega⟩) (jPrev % 2 == 1) ciPrev := by
                      have hfc : ci = ciPrev := by ext; exact hsameCell
                      simp [hjEq, hfc]
                    have hh2 : head2Step M (symRun M inp w t).1.sawHalt
                        (symOfWin (ws ⟨jPrev, by omega⟩) (jPrev % 2 == 1) ciPrev)
                        (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci) =
                        (true, (symRun M inp w t).1.sawHalt ||
                          isHaltingCell M (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci).mid) := by
                      rw [hsym_eq]; simp [head2Step]
                    rw [hh2]
                    refine ⟨by simp, fun h => by omega, fun _ h => by omega, fun _ => ?_⟩
                    refine ⟨hj2_le, hi2, by simp, rfl, ?_⟩
                    dsimp only
                    rw [Bool.or_eq_true, hsaw_prev]
                    have hfj : (⟨Nat.log 2 ((t + 1) / L), by omega⟩ : Fin (m + 1)) =
                        ⟨Nat.log 2 (t / L), by omega⟩ := by ext; exact hjEq
                    constructor
                    · rintro (⟨r, hr, hhr⟩ | hh)
                      · exact ⟨r, by rw [hci_def]; rw [hciPrev_def] at hr; omega,
                          by rw [hfj]; exact hhr⟩
                      · exact ⟨ci.val, by rw [hci_def], hh⟩
                    · rintro ⟨r, hr, hhr⟩
                      left
                      exact ⟨r, by rw [hciPrev_def]; rw [hci_def] at hr; omega,
                        by rw [← hfj]; exact hhr⟩
                  · -- Same block, next cell (`ci = ciPrev + 1`)!
                    have hcfg_eq : (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci).cfgCol =
                        (symOfWin (ws ⟨jPrev, by omega⟩) (jPrev % 2 == 1) ciPrev).cfgCol := by
                      simp [symOfWin, hjEq]
                    have hcol_ne : (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci).cellCol ≠
                        (symOfWin (ws ⟨jPrev, by omega⟩) (jPrev % 2 == 1) ciPrev).cellCol := by
                      simp only [symOfWin, hnextCell]
                      cases Nat.mod_two_eq_zero_or_one ciPrev.val with
                      | inl h => simp [Nat.add_mod, h]
                      | inr h => simp [Nat.add_mod, h]
                    have hfj : (⟨j2, by omega⟩ : Fin (m + 1)) = ⟨jPrev, by omega⟩ := by ext; exact hjEq
                    have hR : rightNeighbor (ws ⟨jPrev, by omega⟩) ciPrev =
                        some (ws ⟨j2, by omega⟩ ci) := by
                      unfold rightNeighbor
                      rw [dif_pos (by have := ci.isLt; omega)]
                      congr 1; rw [hfj]; congr 1; ext; dsimp; exact hnextCell.symm
                    have hL' : leftNeighbor (ws ⟨j2, by omega⟩) ci =
                        some (ws ⟨jPrev, by omega⟩ ciPrev) := by
                      unfold leftNeighbor
                      rw [dif_pos (by omega)]
                      congr 1; rw [hfj]; congr 1; ext; dsimp; omega
                    have hh2 : head2Step M (symRun M inp w t).1.sawHalt
                        (symOfWin (ws ⟨jPrev, by omega⟩) (jPrev % 2 == 1) ciPrev)
                        (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci) =
                        (true, (symRun M inp w t).1.sawHalt ||
                          isHaltingCell M (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci).mid) := by
                      unfold head2Step
                      simp only [hcfg_eq, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hcol_ne]
                      simp [symOfWin, hR, hL']
                    rw [hh2]
                    refine ⟨by simp, fun h => by omega, fun _ h => by omega, fun _ => ?_⟩
                    refine ⟨hj2_le, hi2, by simp, rfl, ?_⟩
                    dsimp only
                    rw [Bool.or_eq_true, hsaw_prev]
                    have hfj' : (⟨Nat.log 2 ((t + 1) / L), by omega⟩ : Fin (m + 1)) =
                        ⟨Nat.log 2 (t / L), by omega⟩ := by ext; exact hjEq
                    constructor
                    · rintro (⟨r, hr, hhr⟩ | hh)
                      · exact ⟨r, by rw [hci_def]; rw [hciPrev_def] at hr; omega,
                          by rw [hfj']; exact hhr⟩
                      · exact ⟨ci.val, by rw [hci_def], hh⟩
                    · rintro ⟨r, hr, hhr⟩
                      by_cases hrc : r = ci.val
                      · right
                        have hfeq : (⟨r, by omega⟩ : Fin L) = ci := by ext; exact hrc
                        rw [hfeq] at hhr; exact hhr
                      · left
                        exact ⟨r, by rw [hciPrev_def]; rw [hci_def] at hr; omega,
                          by rw [← hfj']; exact hhr⟩
                · -- New block!
                  have ht_eq : t + 1 = L * 2 ^ (jPrev + 1) := by omega
                  have hjEq : j2 = jPrev + 1 := by
                    apply log_div_eq hLpos (by omega)
                    rw [ht_eq, pow_succ (2 : ℕ) (jPrev + 1)]
                    have := Nat.two_pow_pos (jPrev + 1)
                    nlinarith
                  have hci_0 : ci.val = 0 := by
                    dsimp [ci, trajPos2]; rw [hjEq, ht_eq]; simp
                  have hciPrev_last : ciPrev.val = L - 1 := by
                    dsimp [ciPrev]
                    have hsub : t - L * 2 ^ jPrev = L * 2 ^ jPrev - 1 := by
                      have : L * 2 ^ (jPrev + 1) = 2 * (L * 2 ^ jPrev) := by rw [pow_succ]; ring
                      omega
                    rw [hsub]
                    have hpos2 := Nat.two_pow_pos jPrev
                    have h1 : (L - 1) * 2 ^ jPrev ≤ L * 2 ^ jPrev - 1 := by
                      have : L * 2 ^ jPrev = (L - 1) * 2 ^ jPrev + 2 ^ jPrev := by
                        cases L with | zero => omega | succ k => simp [Nat.succ_mul]
                      omega
                    have h2 : L * 2 ^ jPrev - 1 < L * 2 ^ jPrev := by
                      have : 1 ≤ L * 2 ^ jPrev := Nat.mul_pos hLpos hpos2
                      omega
                    have hge : L - 1 ≤ (L * 2 ^ jPrev - 1) / 2 ^ jPrev :=
                      (Nat.le_div_iff_mul_le hpos2).mpr h1
                    have hlt : (L * 2 ^ jPrev - 1) / 2 ^ jPrev < L :=
                      (Nat.div_lt_iff_lt_mul hpos2).mpr h2
                    omega
                  have hcfg_ne : (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci).cfgCol ≠
                      (symOfWin (ws ⟨jPrev, by omega⟩) (jPrev % 2 == 1) ciPrev).cfgCol := by
                    simp only [symOfWin, hjEq]
                    cases Nat.mod_two_eq_zero_or_one jPrev with
                    | inl h => simp [Nat.add_mod, h]
                    | inr h => simp [Nat.add_mod, h]
                  have hprev_R : (symOfWin (ws ⟨jPrev, by omega⟩) (jPrev % 2 == 1) ciPrev).right.isNone = true := by
                    simp [symOfWin, rightNeighbor, hciPrev_last, show ¬ (L - 1 + 1 < L) by omega]
                  have hcur_L : (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci).left.isNone = true := by
                    simp [symOfWin, leftNeighbor, hci_0]
                  have hcur_col : (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci).cellCol = false := by
                    simp [symOfWin, hci_0]
                  have hh2 : head2Step M (symRun M inp w t).1.sawHalt
                      (symOfWin (ws ⟨jPrev, by omega⟩) (jPrev % 2 == 1) ciPrev)
                      (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci) =
                      (true, isHaltingCell M (symOfWin (ws ⟨j2, by omega⟩) (j2 % 2 == 1) ci).mid) := by
                    unfold head2Step
                    simp [beq_iff_eq, hcfg_ne, hprev_R, hcur_L, hcur_col]
                  rw [hh2]
                  refine ⟨by simp, fun h => by omega, fun _ h => by omega, fun _ => ?_⟩
                  refine ⟨hj2_le, hi2, by simp, rfl, ?_⟩
                  constructor
                  · intro hh
                    refine ⟨0, by rw [hci_def]; omega, ?_⟩
                    have heq0 : (⟨0, by omega⟩ : Fin L) = ci := by ext; exact hci_0.symm
                    rw [heq0]; exact hh
                  · rintro ⟨r, hr, hh⟩
                    have hr0 : r = 0 := by rw [hci_def, hci_0] at hr; omega
                    subst hr0
                    have heq0 : (⟨0, by omega⟩ : Fin L) = ci := by ext; exact hci_0.symm
                    rw [heq0] at hh; exact hh

/-- **Completeness**: if `(TM0.eval M inp).Dom`, then there exists `L₀ ≥ 2` such that for
    EVERY `L ≥ L₀`, `build1DiDFA2 M inp` accepts a word of the form `pad^{L-1} ++ u`
    where `u` starts with `cfg` and has `u[L]?` carrying `cfgCol = true`. -/
theorem build1DiDFA2_complete (M : TM0.Machine Γ Λ) (inp : List Γ)
    (hdom : (TM0.eval M inp).Dom) :
    ∃ L₀ : ℕ, 2 ≤ L₀ ∧ ∀ L ≥ L₀, ∃ w : List (EncSym Γ Λ),
      (build1DiDFA2 M inp).Accepts w ∧
      w.length ≥ 2 * L ∧
      (∀ p < L - 1, w[p]? = some .pad) ∧
      (∀ i < L, ∃ s : ConfigSym Γ Λ, w[L - 1 + i]? = some (.cfg s) ∧ s.cfgCol = false) ∧
      (∃ s : ConfigSym Γ Λ, w[2 * L - 1]? = some (.cfg s) ∧ s.cfgCol = true) := by
  obtain ⟨L₀, m, hL₀, hm, htrace⟩ := exists_winTrace_of_tm0_dom M inp hdom
  refine ⟨L₀, hL₀, ?_⟩
  intro L hL
  obtain ⟨pos₀, ws, hfit, hws0, hwstep, hhalt⟩ := htrace L hL
  let w := encWord ws
  have hLpos : 0 < L := by omega
  have hpow2 : 4 ≤ 2 ^ (m + 1) := by
    have : 2 ^ 2 ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact this
  have hlen : w.length = L * 2 ^ (m + 1) - 1 := by simp [w, encWord]
  have hlen_ge : 2 * L ≤ w.length := by
    have : L * 4 ≤ L * 2 ^ (m + 1) := Nat.mul_le_mul_left L hpow2
    omega
  have hinv := symRun_encWord_inv M inp (by omega : 2 ≤ L) hm pos₀ ws hfit hws0 hwstep
  -- Evaluate `hinv` at `t = w.length = L * 2^(m + 1) - 1`!
  obtain ⟨hok, _, _, hpost⟩ := hinv w.length le_rfl
  obtain ⟨hj_le, hi_lt, hmode, hlast, hsaw⟩ := hpost hlen_ge
  have hj_eq : Nat.log 2 (w.length / L) = m := by
    apply log_div_eq hLpos
    · have : L * 2 ^ (m + 1) = L * 2 ^ m + L * 2 ^ m := by rw [pow_succ]; ring
      have : 1 ≤ L * 2 ^ m := Nat.mul_pos hLpos (Nat.two_pow_pos m)
      omega
    · omega
  have hi_eq : (w.length - L * 2 ^ Nat.log 2 (w.length / L)) / 2 ^ Nat.log 2 (w.length / L) = L - 1 := by
    rw [hj_eq, hlen]
    have hsub : L * 2 ^ (m + 1) - 1 - L * 2 ^ m = L * 2 ^ m - 1 := by
      have : L * 2 ^ (m + 1) = 2 * (L * 2 ^ m) := by rw [pow_succ]; ring
      omega
    rw [hsub]
    have hpos2 := Nat.two_pow_pos m
    have h1 : (L - 1) * 2 ^ m ≤ L * 2 ^ m - 1 := by
      have : L * 2 ^ m = (L - 1) * 2 ^ m + 2 ^ m := by
        cases L with | zero => omega | succ k => simp [Nat.succ_mul]
      omega
    have h2 : L * 2 ^ m - 1 < L * 2 ^ m := by
      have : 1 ≤ L * 2 ^ m := Nat.mul_pos hLpos hpos2
      omega
    have hge := (Nat.le_div_iff_mul_le hpos2).mpr h1
    have hlt := (Nat.div_lt_iff_lt_mul hpos2).mpr h2
    omega
  have hsaw_true : (symRun M inp w w.length).1.sawHalt = true := by
    rw [hsaw]
    rcases hhalt with ⟨r, hr⟩
    refine ⟨r.val, by rw [hi_eq]; have := r.isLt; omega, ?_⟩
    have hfj : (⟨Nat.log 2 (w.length / L), by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ := by
      ext; exact hj_eq
    simpa [hfj] using hr
  have hphase_1 : (symRun M inp w w.length).1.phase.val = 1 := by
    rw [symRun_phase]; unfold trajPhase
    have hne0 : w.length ≠ 0 := by omega
    have hodd : w.length % 2 = 1 := by
      rw [hlen]
      have heven : 2 ∣ L * 2 ^ (m + 1) := by
        refine dvd_mul_of_dvd_right ?_ L
        rw [pow_succ]; exact dvd_mul_left 2 (2 ^ m)
      rcases heven with ⟨q, hq⟩
      have hqpos : 1 ≤ q := by
        have : 2 ≤ L * 2 ^ (m + 1) := by omega
        omega
      omega
    simp [hne0, hodd]
  have hacc : (build1DiDFA2 M inp).Accepts w := by
    rw [build1DiDFA2_accepts_iff]
    unfold baseAccept
    rw [hok, hphase_1, hmode, hlast, hsaw_true]
    simp [symOfWin, rightNeighbor, hi_eq, show ¬ (L - 1 + 1 < L) by omega]
  refine ⟨w, hacc, hlen_ge, ?_, ?_, ?_⟩
  · intro p hp
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    have hge := encWord_getElem hLpos ws (p := p + 1) (by omega) (by omega)
    have hsub : p + 1 - 1 = p := by omega
    have hlt : p + 1 < L := by omega
    calc w[p]'(by omega) = (encWord ws)[p + 1 - 1]'(by rw [encWord, List.length_ofFn]; omega) := by
          simp only [w, hsub]
      _ = encWordAt ws (p + 1) := hge
      _ = .pad := by unfold encWordAt; simp [hlt]
  · intro i hi
    obtain ⟨hi', hblk⟩ := encWordAt_block hLpos ws (p := L + i) (j := 0) (by omega)
      (by simp) (by simp; omega)
    refine ⟨symOfWin (ws ⟨0, by omega⟩) (0 % 2 == 1) ⟨(L + i - L * 2 ^ 0) / 2 ^ 0, hi'⟩, ?_, by simp [symOfWin]⟩
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    have hge := encWord_getElem hLpos ws (p := L + i) (by omega) (by omega)
    have hsub : L + i - 1 = L - 1 + i := by omega
    calc w[L - 1 + i]'(by omega) = (encWord ws)[L + i - 1]'(by rw [encWord, List.length_ofFn]; omega) := by
          simp only [w, hsub]
      _ = encWordAt ws (L + i) := hge
      _ = _ := hblk
  · obtain ⟨hi', hblk⟩ := encWordAt_block hLpos ws (p := 2 * L) (j := 1) (by omega)
      (by simp; omega) (by simp; omega)
    refine ⟨symOfWin (ws ⟨1, by omega⟩) (1 % 2 == 1) ⟨(2 * L - L * 2 ^ 1) / 2 ^ 1, hi'⟩, ?_, by simp [symOfWin]⟩
    rw [List.getElem?_eq_getElem (by omega)]
    congr 1
    have hge := encWord_getElem hLpos ws (p := 2 * L) (by omega) (by omega)
    calc w[2 * L - 1]'(by omega) = (encWord ws)[2 * L - 1]'(by rw [encWord, List.length_ofFn]; omega) := rfl
      _ = encWordAt ws (2 * L) := hge
      _ = _ := hblk

/-! ### Soundness & Non-Regularity of `build1DiDFA2` -/

private theorem stepBody_ok_false (M : TM0.Machine Γ Λ) (inp : List Γ)
    (b : BaseState Γ Λ) (st : ℕ) (t1 t2 : TapeSym (EncSym Γ Λ))
    (hok : b.ok = false) :
    (stepBody M inp b st t1 t2).1.ok = false := by
  simp [stepBody, hok]

private theorem symRun_ok_le (M : TM0.Machine Γ Λ) (inp : List Γ) (w : List (EncSym Γ Λ)) :
    ∀ {t T : ℕ}, t ≤ T → (symRun M inp w T).1.ok = true → (symRun M inp w t).1.ok = true := by
  intro t T hle hokT
  induction T with
  | zero =>
    have ht0 : t = 0 := by omega
    subst ht0; exact hokT
  | succ T ih =>
    by_cases hlt : t ≤ T
    · apply ih hlt
      by_contra hf
      have hfalse : (symRun M inp w T).1.ok = false := by
        cases h : (symRun M inp w T).1.ok <;> simp_all
      have hnext := stepBody_ok_false M inp (symRun M inp w T).1 (symRun M inp w T).2
        (tapeRead w ⟨min (trajPos1 T) (w.length + 1), by omega⟩)
        (tapeRead w ⟨min (trajPos2 T) (w.length + 1), by omega⟩) hfalse
      change (stepBody M inp _ _ _ _).1.ok = true at hokT
      rw [hnext] at hokT; exact Bool.false_ne_true hokT
    · have hteq : t = T + 1 := by omega
      subst hteq; exact hokT

private theorem stepBody_mode_mono (M : TM0.Machine Γ Λ) (inp : List Γ)
    (b : BaseState Γ Λ) (st : ℕ) (t1 t2 : TapeSym (EncSym Γ Λ))
    (hok : b.ok = true) (hph : b.phase.val ≠ 0) (hok' : (stepBody M inp b st t1 t2).1.ok = true) :
    b.mode.val ≤ (stepBody M inp b st t1 t2).1.mode.val := by
  unfold stepBody at hok' ⊢
  simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph] at hok' ⊢
  cases t1 with
  | sym a1 => cases t2 with
    | sym a2 =>
      cases a1 with
      | pad => cases a2 with
        | pad => by_cases hm : b.mode.val = 0 <;> simp_all
        | cfg s2 =>
          by_cases hm0 : b.mode.val = 0
          · simp [hm0]
          · by_cases hm1 : b.mode.val = 1
            · simp only [hm0, hm1, ↓reduceIte] at hok' ⊢
              cases hlast : b.last2 with
              | none => simp [hlast] at hok'
              | some prev => simp [hlast, hm1]
            · simp [hm0, hm1] at hok'
      | cfg s1 => cases a2 with
        | pad => simp at hok'
        | cfg s2 =>
          by_cases hm1 : b.mode.val = 1
          · simp only [hm1, ↓reduceIte] at hok' ⊢
            cases hlast : b.last2 with
            | none => simp [hlast] at hok'
            | some prev => simp [hlast, hm1]
          · by_cases hm2 : b.mode.val = 2
            · simp only [hm1, hm2, ↓reduceIte] at hok' ⊢
              cases hlast : b.last2 with
              | none => simp [hlast] at hok'
              | some prev => simp [hlast, hm2]
            · simp [hm1, hm2] at hok'
    | _ => simp at hok'
  | _ => simp at hok'

private theorem symRun_mode_mono (M : TM0.Machine Γ Λ) (inp : List Γ) (w : List (EncSym Γ Λ))
    (hokW : (symRun M inp w w.length).1.ok = true) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → t₂ ≤ w.length →
      (symRun M inp w t₁).1.mode.val ≤ (symRun M inp w t₂).1.mode.val := by
  intro t₁ t₂ h12 h2W
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this; exact le_rfl
  | succ t₂ ih =>
    by_cases hlt : t₁ ≤ t₂
    · apply le_trans (ih hlt (by omega))
      by_cases ht0 : t₂ = 0
      · subst ht0; simp [symRun, initBase]
      · have hok1 := symRun_ok_le M inp w (by omega : t₂ ≤ w.length) hokW
        have hok2 := symRun_ok_le M inp w (by omega : t₂ + 1 ≤ w.length) hokW
        have hph : (symRun M inp w t₂).1.phase.val ≠ 0 := by
          rw [symRun_phase]; unfold trajPhase; simp [ht0]; split_ifs <;> omega
        exact stepBody_mode_mono M inp _ _ _ _ hok1 hph hok2
    · have : t₁ = t₂ + 1 := by omega
      subst this; exact le_rfl

private theorem symRun_pred_succ (M : TM0.Machine Γ Λ) (inp : List Γ) (w : List (EncSym Γ Λ))
    {p : ℕ} (hp : 1 ≤ p) :
    symRun M inp w p =
      stepBody M inp (symRun M inp w (p - 1)).1 (symRun M inp w (p - 1)).2
        (tapeRead w ⟨min (trajPos1 (p - 1)) (w.length + 1), by omega⟩)
        (tapeRead w ⟨min (trajPos2 (p - 1)) (w.length + 1), by omega⟩) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  rfl

/-- Extract the exact prefix/block structure of ANY word accepted by `build1DiDFA2 M inp`.
    Uses a total function `symAt : ℕ → ConfigSym Γ Λ` to avoid dependent proof obligations.
    Drives BOTH Soundness (`build1DiDFA2_sound`) and Non-Regularity (`build1DiDFA2_not_regular`)! -/
private theorem accepted_structure (M : TM0.Machine Γ Λ) (inp : List Γ) (w : List (EncSym Γ Λ))
    (hacc : (build1DiDFA2 M inp).Accepts w) :
    ∃ (L : ℕ) (symAt : ℕ → ConfigSym Γ Λ),
      2 ≤ L ∧
      2 * L ≤ w.length ∧
      (∀ p, 1 ≤ p → p < L → w[p - 1]? = some .pad) ∧
      (∀ p, L ≤ p → p ≤ w.length → w[p - 1]? = some (.cfg (symAt p))) ∧
      (∀ (i : Fin L),
        symAt (L + i.val) = symOfWin (fun k : Fin L => (symAt (L + k.val)).mid) false i) ∧
      (initRun inp (true, 0) (List.ofFn fun k : Fin L => (symAt (L + k.val)).mid) =
        (true, inp.length + 1)) ∧
      (∀ p, 2 * L ≤ p → p ≤ w.length → alignOk M (symAt (p / 2)) (symAt p) = true) ∧
      (∀ p, 2 * L < p → p ≤ w.length →
        (head2Step M (symRun M inp w (p - 1)).1.sawHalt (symAt (p - 1)) (symAt p)).1 = true ∧
        (symRun M inp w p).1.sawHalt =
          (head2Step M (symRun M inp w (p - 1)).1.sawHalt (symAt (p - 1)) (symAt p)).2) ∧
      ((symRun M inp w (2 * L)).1.sawHalt = isHaltingCell M (symAt (2 * L)).mid) ∧
      ((symAt w.length).right.isNone = true) ∧
      ((symRun M inp w w.length).1.sawHalt = true) := by
  rw [build1DiDFA2_accepts_iff] at hacc
  unfold baseAccept at hacc
  simp only [Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨⟨⟨⟨hokW, hphW⟩, hmodeW⟩, hlastW⟩, hsawW⟩ := hacc
  have hlen_pos : 1 ≤ w.length := by
    by_contra h0
    have hw0 : w.length = 0 := by omega
    rw [hw0] at hphW
    simp [symRun, initBase] at hphW
  have hread_pos : ∀ {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ w.length),
      tapeRead w ⟨min p (w.length + 1), by omega⟩ = .sym (w[p - 1]'(by omega)) := by
    intro p h1 h2
    have hmin : min p (w.length + 1) = p := by omega
    unfold tapeRead
    simp [hmin, show p ≠ 0 by omega, show p ≠ w.length + 1 by omega,
      List.getElem?_eq_getElem (by omega : p - 1 < w.length)]
  -- Step `t = 0`: `phase = 0` forces `w[0] = .pad` and `mode = 0` at `t = 1`.
  have hstep0 : w[0]'(by omega) = .pad ∧ (symRun M inp w 1).1.mode.val = 0 := by
    have hok1 := symRun_ok_le M inp w hlen_pos hokW
    have hr1 : tapeRead w ⟨min (trajPos1 0) (w.length + 1), by omega⟩ = .sym (w[0]'(by omega)) := by
      simpa [trajPos1] using hread_pos (p := 1) le_rfl hlen_pos
    have hr2 : tapeRead w ⟨min (trajPos2 0) (w.length + 1), by omega⟩ = .sym (w[0]'(by omega)) := by
      simpa [trajPos2] using hread_pos (p := 1) le_rfl hlen_pos
    change (stepBody M inp (initBase Γ Λ) 0 _ _).1.ok = true at hok1
    change w[0]'(by omega) = .pad ∧ (stepBody M inp (initBase Γ Λ) 0 _ _).1.mode.val = 0
    rw [hr1, hr2] at hok1 ⊢
    cases hw0 : w[0]'(by omega) with
    | pad => simp [stepBody, initBase]
    | cfg s => rw [hw0] at hok1; simp [stepBody, initBase] at hok1
  have hex_ge1 : ∃ t, t ≤ w.length ∧ 1 ≤ (symRun M inp w t).1.mode.val :=
    ⟨w.length, le_rfl, by omega⟩
  classical
  let L := Nat.find hex_ge1
  have hL_spec := Nat.find_spec hex_ge1
  have hL_leW : L ≤ w.length := hL_spec.1
  have hL_mode_ge1 : 1 ≤ (symRun M inp w L).1.mode.val := hL_spec.2
  have hltL_mode0 : ∀ t < L, (symRun M inp w t).1.mode.val = 0 := by
    intro t ht
    have hnot := Nat.find_min hex_ge1 ht
    push_neg at hnot
    have := hnot (by omega)
    omega
  have hL2 : 2 ≤ L := by
    by_contra hlt
    have hcases : L = 0 ∨ L = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0] at hL_mode_ge1; simp [symRun, initBase] at hL_mode_ge1
    · rw [h1] at hL_mode_ge1; omega
  -- Helper: `w[p - 1] = .pad` for all `1 ≤ p < L`.
  have hpad : ∀ p (h1 : 1 ≤ p) (hpL : p < L), w[p - 1]'(by omega) = .pad := by
    intro p h1 hpL
    by_cases hp1 : p = 1
    · subst hp1; exact hstep0.1
    · have hok_t := symRun_ok_le M inp w (by omega : p - 1 ≤ w.length) hokW
      have hok_s := symRun_ok_le M inp w (by omega : p ≤ w.length) hokW
      have hm_s := hltL_mode0 p hpL
      have hph : (symRun M inp w (p - 1)).1.phase.val ≠ 0 := by
        rw [symRun_phase]; unfold trajPhase; split_ifs <;> (try omega) <;> decide
      have hsr := symRun_pred_succ M inp w h1
      have hp1_ge : 1 ≤ trajPos1 (p - 1) := by unfold trajPos1; split_ifs <;> omega
      have hp1_le : trajPos1 (p - 1) ≤ w.length := by unfold trajPos1; split_ifs <;> omega
      have hp2_ge : 1 ≤ trajPos2 (p - 1) := by unfold trajPos2; omega
      have hp2_le : trajPos2 (p - 1) ≤ w.length := by unfold trajPos2; omega
      have hr1 := hread_pos hp1_ge hp1_le
      have hr2 := hread_pos hp2_ge hp2_le
      rw [hsr, hr1, hr2] at hok_s hm_s
      have hidx2 : trajPos2 (p - 1) - 1 = p - 1 := by unfold trajPos2; omega
      cases ha2 : w[trajPos2 (p - 1) - 1]'(by omega) with
      | pad => simpa [hidx2] using ha2
      | cfg s2 =>
        rw [ha2] at hok_s hm_s
        unfold stepBody at hok_s hm_s
        simp only [hok_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph] at hok_s hm_s
        cases ha1 : w[trajPos1 (p - 1) - 1]'(by omega) with
        | pad =>
          rw [ha1] at hok_s hm_s
          by_cases hm0 : (symRun M inp w (p - 1)).1.mode.val = 0
          · simp [hm0] at hm_s
          · by_cases hm1 : (symRun M inp w (p - 1)).1.mode.val = 1
            · simp only [hm0, hm1, ↓reduceIte] at hok_s hm_s
              cases hlast : (symRun M inp w (p - 1)).1.last2 <;> simp [hlast] at hok_s hm_s
            · simp [hm0, hm1] at hok_s
        | cfg s1 =>
          rw [ha1] at hok_s hm_s
          by_cases hm1 : (symRun M inp w (p - 1)).1.mode.val = 1
          · simp only [hm1, ↓reduceIte] at hok_s hm_s
            cases hlast : (symRun M inp w (p - 1)).1.last2 <;> simp [hlast] at hok_s hm_s
          · by_cases hm2 : (symRun M inp w (p - 1)).1.mode.val = 2
            · simp only [hm1, hm2, ↓reduceIte] at hok_s hm_s
              cases hlast : (symRun M inp w (p - 1)).1.last2 <;> simp [hlast] at hok_s hm_s
            · simp [hm1, hm2] at hok_s
  -- For EVERY `p` with `L ≤ p ≤ w.length`, `w[p - 1] = .cfg s` and `(symRun M inp w p).1.last2 = some s`.
  have hcfg_exists : ∀ p (h1 : L ≤ p) (h2 : p ≤ w.length),
      ∃ s : ConfigSym Γ Λ, w[p - 1]'(by omega) = .cfg s ∧ (symRun M inp w p).1.last2 = some s := by
    intro p h1 h2
    have hm_ge1 : 1 ≤ (symRun M inp w p).1.mode.val :=
      le_trans hL_mode_ge1 (symRun_mode_mono M inp w hokW h1 h2)
    have hok_t := symRun_ok_le M inp w (by omega : p - 1 ≤ w.length) hokW
    have hok_s := symRun_ok_le M inp w h2 hokW
    have hph : (symRun M inp w (p - 1)).1.phase.val ≠ 0 := by
      rw [symRun_phase]; unfold trajPhase; split_ifs <;> (try omega) <;> decide
    have hsr := symRun_pred_succ M inp w (by omega : 1 ≤ p)
    have hp1_ge : 1 ≤ trajPos1 (p - 1) := by unfold trajPos1; split_ifs <;> omega
    have hp1_le : trajPos1 (p - 1) ≤ w.length := by unfold trajPos1; split_ifs <;> omega
    have hp2_ge : 1 ≤ trajPos2 (p - 1) := by unfold trajPos2; omega
    have hp2_le : trajPos2 (p - 1) ≤ w.length := by unfold trajPos2; omega
    have hr1 := hread_pos hp1_ge hp1_le
    have hr2 := hread_pos hp2_ge hp2_le
    have hidx2 : trajPos2 (p - 1) - 1 = p - 1 := by unfold trajPos2; omega
    rw [hsr, hr1, hr2] at hok_s hm_ge1
    cases ha2 : w[trajPos2 (p - 1) - 1]'(by omega) with
    | pad =>
      rw [ha2] at hok_s hm_ge1
      unfold stepBody at hok_s hm_ge1
      simp only [hok_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph] at hok_s hm_ge1
      cases ha1 : w[trajPos1 (p - 1) - 1]'(by omega) with
      | pad =>
        rw [ha1] at hok_s hm_ge1
        by_cases hm0 : (symRun M inp w (p - 1)).1.mode.val = 0 <;> simp [hm0] at hok_s hm_ge1
      | cfg s1 => rw [ha1] at hok_s; simp at hok_s
    | cfg s2 =>
      refine ⟨s2, by simpa [hidx2] using ha2, ?_⟩
      rw [hsr, hr1, hr2, ha2]
      rw [ha2] at hok_s
      unfold stepBody at hok_s ⊢
      simp only [hok_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph] at hok_s ⊢
      cases ha1 : w[trajPos1 (p - 1) - 1]'(by omega) with
      | pad =>
        rw [ha1] at hok_s
        by_cases hm0 : (symRun M inp w (p - 1)).1.mode.val = 0
        · simp [hm0]
        · by_cases hm1 : (symRun M inp w (p - 1)).1.mode.val = 1
          · simp only [hm0, hm1, ↓reduceIte] at hok_s ⊢
            cases hlast : (symRun M inp w (p - 1)).1.last2 <;> simp [hlast] at hok_s ⊢
          · simp [hm0, hm1] at hok_s
      | cfg s1 =>
        rw [ha1] at hok_s
        by_cases hm1 : (symRun M inp w (p - 1)).1.mode.val = 1
        · simp only [hm1, ↓reduceIte] at hok_s ⊢
          cases hlast : (symRun M inp w (p - 1)).1.last2 <;> simp [hlast] at hok_s ⊢
        · by_cases hm2 : (symRun M inp w (p - 1)).1.mode.val = 2
          · simp only [hm1, hm2, ↓reduceIte] at hok_s ⊢
            cases hlast : (symRun M inp w (p - 1)).1.last2 <;> simp [hlast] at hok_s ⊢
          · simp [hm1, hm2] at hok_s
  -- Define TOTAL `symAt : ℕ → ConfigSym Γ Λ`!
  let defSym : ConfigSym Γ Λ := ⟨none, (none, default), none, false, false⟩
  let symAt : ℕ → ConfigSym Γ Λ := fun p =>
    if h : L ≤ p ∧ p ≤ w.length then Classical.choose (hcfg_exists p h.1 h.2) else defSym
  have hsymAt_w : ∀ p (h1 : L ≤ p) (h2 : p ≤ w.length),
      w[p - 1]'(by omega) = .cfg (symAt p) := by
    intro p h1 h2
    simp only [symAt, h1, h2, and_self, ↓reduceDIte]
    exact (Classical.choose_spec (hcfg_exists p h1 h2)).1
  have hsymAt_last : ∀ p, L ≤ p → p ≤ w.length →
      (symRun M inp w p).1.last2 = some (symAt p) := by
    intro p h1 h2
    simp only [symAt, h1, h2, and_self, ↓reduceDIte]
    exact (Classical.choose_spec (hcfg_exists p h1 h2)).2
  -- Prove the `mode = 1` segment properties on `L ≤ p < min (2 * L) (w.length + 1)`.
  have hmode1_seg : ∀ p, L ≤ p → p ≤ w.length → p < 2 * L →
      (symRun M inp w p).1.mode.val = 1 ∧
      (symAt p).cfgCol = false ∧
      (symAt p).cellCol = ((p - L) % 2 == 1) ∧
      (p = L → (symAt p).left.isNone = true) ∧
      (L < p → (symAt (p - 1)).right = some (symAt p).mid ∧
               (symAt p).left = some (symAt (p - 1)).mid) ∧
      ((true, (symRun M inp w p).2) =
        initRun inp (true, 0) (List.ofFn fun idx : Fin (p - L + 1) =>
          (symAt (L + idx.val)).mid)) := by
    intro p h1 h2 h3
    obtain ⟨k, rfl⟩ : ∃ k, p = L + k := ⟨p - L, by omega⟩
    induction k with
    | zero =>
      have hok_t := symRun_ok_le M inp w (by omega : L - 1 ≤ w.length) hokW
      have hok_s := symRun_ok_le M inp w h2 hokW
      have hm_prev := hltL_mode0 (L - 1) (by omega)
      have hph : (symRun M inp w (L - 1)).1.phase.val ≠ 0 := by
        rw [symRun_phase]; unfold trajPhase; simp [show L - 1 ≠ 0 by omega]; split_ifs <;> omega
      have hp1_lt : trajPos1 (L - 1) < L := by unfold trajPos1; split_ifs <;> omega
      have hp1_ge : 1 ≤ trajPos1 (L - 1) := by unfold trajPos1; split_ifs <;> omega
      have hr1 : tapeRead w ⟨min (trajPos1 (L - 1)) (w.length + 1), by omega⟩ = .sym .pad := by
        rw [hread_pos hp1_ge (by omega), hpad _ hp1_ge hp1_lt]
      have hr2 : tapeRead w ⟨min (trajPos2 (L - 1)) (w.length + 1), by omega⟩ =
          .sym (.cfg (symAt (L + 0))) := by
        rw [hread_pos (by unfold trajPos2; omega) (by unfold trajPos2; omega)]
        have hidx : trajPos2 (L - 1) - 1 = L + 0 - 1 := by unfold trajPos2; omega
        simp only [hidx]; rw [hsymAt_w (L + 0) h1 h2]
      have hrunL : symRun M inp w (L + 0) =
          stepBody M inp (symRun M inp w (L - 1)).1 (symRun M inp w (L - 1)).2
            (.sym .pad) (.sym (.cfg (symAt (L + 0)))) := by
        have hsr := symRun_pred_succ M inp w (p := L + 0) (by omega)
        have hsub : L + 0 - 1 = L - 1 := by omega
        simp only [hsr, hsub, hr1, hr2]
      rw [hrunL] at hok_s ⊢
      unfold stepBody at hok_s ⊢
      simp only [hok_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph, hm_prev] at hok_s ⊢
      have hok_cond := hok_s
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hok_s
      obtain ⟨⟨⟨hLnone, hcol⟩, hcfg⟩, hinit1⟩ := hok_s
      refine ⟨by simp, hcfg, by rw [hcol]; simp, fun _ => hLnone, fun h => by omega, ?_⟩
      simp only [hok_cond, ↓reduceIte]
      have hlist1 : (List.ofFn fun idx : Fin (L + 0 - L + 1) => (symAt (L + idx.val)).mid) =
          [(symAt (L + 0)).mid] := by
        apply List.ext_getElem
        · simp
        · intro idx hi1 hi2
          have hi0 : idx = 0 := by simp at hi2; omega
          subst hi0; rw [List.getElem_ofFn]; rfl
      rw [hlist1]; simp only [initRun]; exact Prod.ext hinit1.symm rfl
    | succ k ih =>
      obtain ⟨hm_prev, _, hcol_prev, _, _, hinit_prev⟩ := ih (by omega) (by omega) (by omega)
      have hok_t := symRun_ok_le M inp w (by omega : L + k ≤ w.length) hokW
      have hok_s := symRun_ok_le M inp w h2 hokW
      have hph : (symRun M inp w (L + k)).1.phase.val ≠ 0 := by
        rw [symRun_phase]; unfold trajPhase; simp [show L + k ≠ 0 by omega]; split_ifs <;> omega
      have hp1_lt : trajPos1 (L + k) < L := by unfold trajPos1; split_ifs <;> omega
      have hp1_ge : 1 ≤ trajPos1 (L + k) := by unfold trajPos1; split_ifs <;> omega
      have hr1 : tapeRead w ⟨min (trajPos1 (L + k)) (w.length + 1), by omega⟩ = .sym .pad := by
        rw [hread_pos hp1_ge (by omega), hpad _ hp1_ge hp1_lt]
      have hr2 : tapeRead w ⟨min (trajPos2 (L + k)) (w.length + 1), by omega⟩ =
          .sym (.cfg (symAt (L + (k + 1)))) := by
        rw [hread_pos (by unfold trajPos2; omega) (by unfold trajPos2; omega)]
        have hidx : trajPos2 (L + k) - 1 = L + (k + 1) - 1 := by unfold trajPos2; omega
        simp only [hidx]; rw [hsymAt_w (L + (k + 1)) h1 h2]
      have hlast_prev := hsymAt_last (L + k) (by omega) (by omega)
      have hrunS : symRun M inp w (L + (k + 1)) =
          stepBody M inp (symRun M inp w (L + k)).1 (symRun M inp w (L + k)).2
            (.sym .pad) (.sym (.cfg (symAt (L + (k + 1))))) := by
        have hsr := symRun_pred_succ M inp w (p := L + (k + 1)) (by omega)
        have hsub : L + (k + 1) - 1 = L + k := by omega
        simp only [hsr, hsub, hr1, hr2]
      rw [hrunS] at hok_s ⊢
      unfold stepBody at hok_s ⊢
      simp only [hok_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph, hm_prev,
        show (1 : ℕ) ≠ 0 by decide, hlast_prev] at hok_s ⊢
      have hok_cond := hok_s
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hok_s
      obtain ⟨⟨⟨⟨hcfg, hcol_flip⟩, hR⟩, hL'⟩, hinit_s⟩ := hok_s
      have hcol_cur : (symAt (L + (k + 1))).cellCol = ((L + (k + 1) - L) % 2 == 1) := by
        rw [hcol_flip, hcol_prev]
        have h1' : L + k - L = k := by omega
        have h2' : L + (k + 1) - L = k + 1 := by omega
        rw [h1', h2']
        cases Nat.mod_two_eq_zero_or_one k with
        | inl h => simp [Nat.add_mod, h]
        | inr h => simp [Nat.add_mod, h]
      refine ⟨by simp, hcfg, hcol_cur, fun h => by omega, ?_, ?_⟩
      · intro _
        have hsub : L + (k + 1) - 1 = L + k := by omega
        rw [hsub]; exact ⟨hR, hL'⟩
      · simp only [hok_cond, ↓reduceIte]
        have hlist_app : (List.ofFn fun idx : Fin (L + (k + 1) - L + 1) =>
            (symAt (L + idx.val)).mid) =
            (List.ofFn fun idx : Fin (L + k - L + 1) =>
              (symAt (L + idx.val)).mid) ++
            [(symAt (L + (k + 1))).mid] := by
          apply List.ext_getElem
          · simp
          · intro idx hi1 hi2
            rw [List.getElem_ofFn]
            by_cases ha : idx < k + 1
            · rw [List.getElem_append_left (by simp; exact ha), List.getElem_ofFn]
            · rw [List.getElem_append_right (by simp; omega)]
              have hidx : idx = k + 1 := by simp at hi1; omega
              simp [hidx]
        rw [hlist_app, initRun_append, ← hinit_prev]
        simp only [initRun]
        exact Prod.ext hinit_s.symm rfl
  have h2L : 2 * L ≤ w.length := by
    by_contra hlt
    have ⟨hm1, _⟩ := hmode1_seg w.length hL_leW le_rfl (by omega)
    omega
  -- Transition `1 → 2` at `p = 2 * L`:
  have htrans12 : (symRun M inp w (2 * L - 1)).2 = inp.length + 1 ∧
      (symAt (2 * L - 1)).right.isNone = true ∧
      alignOk M (symAt L) (symAt (2 * L)) = true ∧
      (symRun M inp w (2 * L)).1.mode.val = 2 ∧
      (symRun M inp w (2 * L)).1.sawHalt = isHaltingCell M (symAt (2 * L)).mid := by
    have ⟨hm_prev, _⟩ := hmode1_seg (2 * L - 1) (by omega) (by omega) (by omega)
    have hok_t := symRun_ok_le M inp w (by omega : 2 * L - 1 ≤ w.length) hokW
    have hok_s := symRun_ok_le M inp w h2L hokW
    have hph : (symRun M inp w (2 * L - 1)).1.phase.val ≠ 0 := by
      rw [symRun_phase]; unfold trajPhase; simp [show 2 * L - 1 ≠ 0 by omega]; split_ifs <;> omega
    have hlast_prev := hsymAt_last (2 * L - 1) (by omega) (by omega)
    have hp1_eq : trajPos1 (2 * L - 1) = L := by unfold trajPos1; split_ifs <;> omega
    have hp2_eq : trajPos2 (2 * L - 1) = 2 * L := by unfold trajPos2; omega
    have hr1 : tapeRead w ⟨min (trajPos1 (2 * L - 1)) (w.length + 1), by omega⟩ =
        .sym (.cfg (symAt L)) := by
      rw [hread_pos (by omega) (by omega)]; simp only [hp1_eq]; rw [hsymAt_w L (by omega) (by omega)]
    have hr2 : tapeRead w ⟨min (trajPos2 (2 * L - 1)) (w.length + 1), by omega⟩ =
        .sym (.cfg (symAt (2 * L))) := by
      rw [hread_pos (by omega) (by omega)]; simp only [hp2_eq]; rw [hsymAt_w (2 * L) (by omega) h2L]
    have hrun2L : symRun M inp w (2 * L) =
        stepBody M inp (symRun M inp w (2 * L - 1)).1 (symRun M inp w (2 * L - 1)).2
          (.sym (.cfg (symAt L))) (.sym (.cfg (symAt (2 * L)))) := by
      rw [symRun_pred_succ M inp w (p := 2 * L) (by omega), hr1, hr2]
    rw [hrun2L] at hok_s ⊢
    unfold stepBody at hok_s ⊢
    simp only [hok_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph, hm_prev, hlast_prev] at hok_s ⊢
    simp only [Bool.and_eq_true, beq_iff_eq] at hok_s
    obtain ⟨⟨⟨⟨⟨hst_eq, hprevR⟩, _⟩, _⟩, _⟩, hal⟩ := hok_s
    exact ⟨hst_eq, hprevR, hal, by simp, by simp⟩
  -- For all `2 * L < p ≤ w.length`, `mode` at `p - 1` is `2`, yielding `alignOk` and `head2Step`!
  have hmode2_step : ∀ p, 2 * L < p → p ≤ w.length →
      alignOk M (symAt (p / 2)) (symAt p) = true ∧
      (head2Step M (symRun M inp w (p - 1)).1.sawHalt (symAt (p - 1)) (symAt p)).1 = true ∧
      (symRun M inp w p).1.sawHalt =
        (head2Step M (symRun M inp w (p - 1)).1.sawHalt (symAt (p - 1)) (symAt p)).2 := by
    intro p h1 h2
    have hm_prev : (symRun M inp w (p - 1)).1.mode.val = 2 := by
      have hge := le_trans (by omega : 2 ≤ (symRun M inp w (2 * L)).1.mode.val)
        (symRun_mode_mono M inp w hokW (by omega : 2 * L ≤ p - 1) (by omega))
      have hlt := (symRun M inp w (p - 1)).1.mode.isLt
      omega
    have hok_t := symRun_ok_le M inp w (by omega : p - 1 ≤ w.length) hokW
    have hok_s := symRun_ok_le M inp w h2 hokW
    have hph : (symRun M inp w (p - 1)).1.phase.val ≠ 0 := by
      rw [symRun_phase]; unfold trajPhase; simp [show p - 1 ≠ 0 by omega]; split_ifs <;> omega
    have hlast_prev := hsymAt_last (p - 1) (by omega) (by omega)
    have hp1_eq : trajPos1 (p - 1) = p / 2 := by unfold trajPos1; split_ifs <;> omega
    have hp2_eq : trajPos2 (p - 1) = p := by unfold trajPos2; omega
    have hr1 : tapeRead w ⟨min (trajPos1 (p - 1)) (w.length + 1), by omega⟩ =
        .sym (.cfg (symAt (p / 2))) := by
      rw [hread_pos (by omega) (by omega)]; simp only [hp1_eq]; rw [hsymAt_w (p / 2) (by omega) (by omega)]
    have hr2 : tapeRead w ⟨min (trajPos2 (p - 1)) (w.length + 1), by omega⟩ =
        .sym (.cfg (symAt p)) := by
      rw [hread_pos (by omega) (by omega)]; simp only [hp2_eq]; rw [hsymAt_w p (by omega) h2]
    have hrunP : symRun M inp w p =
        stepBody M inp (symRun M inp w (p - 1)).1 (symRun M inp w (p - 1)).2
          (.sym (.cfg (symAt (p / 2)))) (.sym (.cfg (symAt p))) := by
      rw [symRun_pred_succ M inp w (p := p) (by omega), hr1, hr2]
    rw [hrunP] at hok_s ⊢
    unfold stepBody at hok_s ⊢
    simp only [hok_t, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hph, hm_prev,
      show (2 : ℕ) ≠ 1 by decide, hlast_prev] at hok_s ⊢
    simp only [Bool.and_eq_true] at hok_s
    exact ⟨hok_s.2, hok_s.1, by simp⟩
  -- Assemble all conclusions!
  refine ⟨L, symAt, hL2, h2L, ?_, ?_, ?_, ?_, ?_, ?_, htrans12.2.2.2.2, ?_, hsawW⟩
  · intro p h1 hpL
    rw [List.getElem?_eq_getElem (by omega), hpad p h1 hpL]
  · intro p h1 h2
    rw [List.getElem?_eq_getElem (by omega), hsymAt_w p h1 h2]
  · intro i
    obtain ⟨_, hcfg, hcol, hL0, hLR, _⟩ := hmode1_seg (L + i.val) (by omega) (by omega) (by omega)
    unfold symOfWin
    cases hs : symAt (L + i.val) with
    | mk l m_ r cc fc =>
      have hm_ : m_ = (symAt (L + i.val)).mid := by rw [hs]
      have hfc : fc = false := by simpa [hs] using hcfg
      have hcc : cc = (i.val % 2 == 1) := by
        have : L + i.val - L = i.val := by omega
        simpa [hs, this] using hcol
      have hl : l = leftNeighbor (fun k : Fin L => (symAt (L + k.val)).mid) i := by
        unfold leftNeighbor
        by_cases hi0 : 0 < i.val
        · rw [dite_eq_left hi0]
          have ⟨_, hleft⟩ := hLR (by omega)
          have hsub_eq : L + i.val - 1 = L + (i.val - 1) := by omega
          rw [hs, hsub_eq] at hleft; exact hleft
        · rw [dite_eq_right hi0]
          have hl0 : l.isNone = true := by simpa [hs] using hL0 (by omega)
          cases l <;> simp at hl0 ⊢
      have hr : r = rightNeighbor (fun k : Fin L => (symAt (L + k.val)).mid) i := by
        unfold rightNeighbor
        by_cases hiL : i.val + 1 < L
        · rw [dite_eq_left hiL]
          obtain ⟨_, _, _, _, hLR_next, _⟩ :=
            hmode1_seg (L + (i.val + 1)) (by omega) (by omega) (by omega)
          have ⟨hright, _⟩ := hLR_next (by omega)
          have hsub_eq : L + (i.val + 1) - 1 = L + i.val := by omega
          rw [hsub_eq, hs] at hright; exact hright
        · rw [dite_eq_right hiL]
          have heq : 2 * L - 1 = L + i.val := by omega
          have hr0 : r.isNone = true := by
            have := htrans12.2.1; rw [heq, hs] at this; exact this
          cases r <;> simp at hr0 ⊢
      simp [hl, hm_, hr, hcc, hfc]
  · obtain ⟨_, _, _, _, _, hinit_end⟩ :=
      hmode1_seg (2 * L - 1) (by omega) (by omega) (by omega)
    rw [htrans12.1] at hinit_end
    have hlist_eq : (List.ofFn fun idx : Fin (2 * L - 1 - L + 1) => (symAt (L + idx.val)).mid) =
        List.ofFn fun k : Fin L => (symAt (L + k.val)).mid := by
      apply List.ext_getElem
      · simp; omega
      · intro idx hi1 hi2
        rw [List.getElem_ofFn, List.getElem_ofFn]
    rw [hlist_eq] at hinit_end
    exact hinit_end.symm
  · intro p h1 h2
    by_cases heq : p = 2 * L
    · subst heq
      rw [show 2 * L / 2 = L by omega]
      exact htrans12.2.2.1
    · exact (hmode2_step p (by omega) h2).1
  · intro p h1 h2
    exact (hmode2_step p h1 h2).2
  · have hlastW' := hsymAt_last w.length (by omega) le_rfl
    rw [hlastW'] at hlastW
    exact hlastW

/-- **Soundness**: if `build1DiDFA2 M inp` accepts ANY word `w`, then `(TM0.eval M inp).Dom`. -/
theorem build1DiDFA2_sound (M : TM0.Machine Γ Λ) (inp : List Γ) (w : List (EncSym Γ Λ))
    (hacc : (build1DiDFA2 M inp).Accepts w) :
    (TM0.eval M inp).Dom := by
  obtain ⟨L, symAt, hL2, h2L, _, _, hblock0, hinitRun, halign, hstep2, hsaw2L, hlastR, hsawW⟩ :=
    accepted_structure M inp w hacc
  have hLpos : 0 < L := by omega
  -- Step 1: By strong induction on `p ∈ [L, w.length]`, extract `cfgCol`, `cellCol`, `left.isNone`, `right.isNone`.
  have htags : ∀ p, L ≤ p → p ≤ w.length →
      let j := Nat.log 2 (p / L)
      let i := (p - L * 2 ^ j) / 2 ^ j
      (symAt p).cfgCol = (j % 2 == 1) ∧
      (symAt p).cellCol = (i % 2 == 1) ∧
      (symAt p).left.isNone = decide (i = 0) ∧
      (symAt p).right.isNone = decide (i = L - 1) := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
      intro h1 h2
      by_cases hlt2L : p < 2 * L
      · have hj0 : Nat.log 2 (p / L) = 0 := log_div_eq hLpos (by simp; omega) (by simp; omega)
        have hi_eq : (p - L * 2 ^ 0) / 2 ^ 0 = p - L := by simp
        have hpeq : p = L + (⟨p - L, by omega⟩ : Fin L).val := by dsimp; omega
        dsimp only
        rw [hj0, hi_eq, hpeq, hblock0 ⟨p - L, by omega⟩]
        unfold symOfWin leftNeighbor rightNeighbor
        refine ⟨by simp, by simp, ?_, ?_⟩
        · by_cases h0 : p - L = 0 <;> simp [h0, show (0 < p - L) ↔ ¬ (p - L = 0) by omega]
        · by_cases hL1 : p - L = L - 1
          · simp [hL1, show ¬ (L - 1 + 1 < L) by omega]
          · simp [hL1, show p - L + 1 < L by omega]
      · have hge2L : 2 * L ≤ p := by omega
        obtain ⟨hloP, hhiP, hiP⟩ := block_decomp hLpos h1
        set j := Nat.log 2 (p / L)
        have hj_pos : 1 ≤ j := by
          have : 2 ≤ p / L := (Nat.le_div_iff_mul_le hLpos).mpr (by omega)
          exact Nat.le_log_of_pow_le (by decide) (by simpa using this)
        have hlo_half : L * 2 ^ (j - 1) ≤ p / 2 := by
          have : L * 2 ^ j = 2 * (L * 2 ^ (j - 1)) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
            ring
          omega
        have hhi_half : p / 2 < L * 2 ^ ((j - 1) + 1) := by
          rw [show j - 1 + 1 = j by omega]
          have : L * 2 ^ (j + 1) = 2 * (L * 2 ^ j) := by rw [pow_succ]; ring
          omega
        have hj_half : Nat.log 2 ((p / 2) / L) = j - 1 := log_div_eq hLpos hlo_half hhi_half
        have hi_half : (p / 2 - L * 2 ^ (j - 1)) / 2 ^ (j - 1) = (p - L * 2 ^ j) / 2 ^ j := by
          have h2eq : 2 ^ j = 2 ^ (j - 1) * 2 := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
          have hsub : p / 2 - L * 2 ^ (j - 1) = (p - L * 2 ^ j) / 2 := by
            have : L * 2 ^ j = 2 * (L * 2 ^ (j - 1)) := by rw [h2eq]; ring
            omega
          rw [hsub, Nat.div_div_eq_div_mul, h2eq, Nat.mul_comm 2]
        obtain ⟨hcfgH, hcellH, hLH, hRH⟩ := ih (p / 2) (by omega) (by omega) (by omega)
        rw [hj_half] at hcfgH hcellH hLH hRH
        rw [hi_half] at hcellH hLH hRH
        have hal := halign p hge2L h2
        unfold alignOk at hal
        simp only [Bool.and_eq_true, beq_iff_eq] at hal
        obtain ⟨⟨⟨⟨hcfgA, hcellA⟩, hLA⟩, hRA⟩, _⟩ := hal
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hcfgA, hcfgH]
          have : j = (j - 1) + 1 := by omega
          conv_rhs => rw [this]
          cases Nat.mod_two_eq_zero_or_one (j - 1) with
          | inl h => simp [Nat.add_mod, h]
          | inr h => simp [Nat.add_mod, h]
        · rw [hcellA, hcellH]
        · rw [hLA, hLH]
        · rw [hRA, hRH]
  -- Step 2: Deduce block `m := Nat.log 2 (w.length / L)` contains ALL `L` cells (`0..L-1`).
  obtain ⟨hloW, hhiW, hiW⟩ := block_decomp hLpos (by omega : L ≤ w.length)
  set m := Nat.log 2 (w.length / L)
  have hm_pos : 1 ≤ m := by
    have : 2 ≤ w.length / L := (Nat.le_div_iff_mul_le hLpos).mpr (by omega)
    exact Nat.le_log_of_pow_le (by decide) (by simpa using this)
  have hiW_last : (w.length - L * 2 ^ m) / 2 ^ m = L - 1 := by
    have hR := (htags w.length (by omega) le_rfl).2.2.2
    rw [hlastR] at hR
    exact of_decide_eq_true hR.symm
  have hcell_leW : ∀ (j : ℕ) (i : Fin L), j ≤ m → L * 2 ^ j + i.val * 2 ^ j ≤ w.length := by
    intro j i hj
    have hpow : 2 ^ j ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hj
    have h1 : (L + i.val) * 2 ^ j ≤ (L + (L - 1)) * 2 ^ m :=
      Nat.mul_le_mul (by have := i.isLt; omega) hpow
    have h2 : (L - 1) * 2 ^ m ≤ w.length - L * 2 ^ m :=
      (Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).mp (by omega : L - 1 ≤ (w.length - L * 2 ^ m) / 2 ^ m)
    have h3 : (L + (L - 1)) * 2 ^ m = L * 2 ^ m + (L - 1) * 2 ^ m := by ring
    have h4 : (L + i.val) * 2 ^ j = L * 2 ^ j + i.val * 2 ^ j := by ring
    omega
  let ws : Fin (m + 1) → WinCfg Γ Λ L := fun j i => (symAt (L * 2 ^ j.val + i.val * 2 ^ j.val)).mid
  -- Step 3: For every `j < m`, block `j` is FULL and matches `symOfWin (ws j)`.
  have hfull_block : ∀ j (hj : j < m),
      (∀ p, L * 2 ^ j ≤ p → p < L * 2 ^ (j + 1) →
        ∃ hi : (p - L * 2 ^ j) / 2 ^ j < L,
          symAt p = symOfWin (ws ⟨j, by omega⟩) (j % 2 == 1) ⟨(p - L * 2 ^ j) / 2 ^ j, hi⟩) ∧
      (0 < j → WinStep M (ws ⟨j - 1, by omega⟩) (ws ⟨j, by omega⟩)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      refine ⟨?_, fun h => by omega⟩
      intro p hlo hhi
      simp only [pow_zero, Nat.mul_one, Nat.div_one] at hlo hhi ⊢
      have hiLt : p - L < L := by omega
      refine ⟨hiLt, ?_⟩
      have hpeq : p = L + (⟨p - L, hiLt⟩ : Fin L).val := by dsimp; omega
      conv_lhs => rw [hpeq]
      rw [hblock0 ⟨p - L, hiLt⟩]
      have hws0_eq : ws ⟨0, by omega⟩ = fun k : Fin L => (symAt (L + k.val)).mid := by
        funext k; dsimp only [ws]; congr 2; simp
      rw [hws0_eq]; rfl
    | succ j ih =>
      intro hj1
      obtain ⟨hblk_prev, _⟩ := ih (by omega)
      have hblk_leW : L * 2 ^ (j + 2) ≤ w.length := by
        have : 2 ^ (j + 2) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
        have : L * 2 ^ (j + 2) ≤ L * 2 ^ m := Nat.mul_le_mul_left L this
        omega
      have h2ge2 : 2 ≤ 2 ^ (j + 1) := by
        have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j + 1 by omega)
        simpa using this
      have hL2ge : 2 * L ≤ L * 2 ^ (j + 1) := by
        have := Nat.mul_le_mul_left L h2ge2; omega
      -- Helper: for any `p` in block `j + 1`, `localNext` from `ws j` gives `some (symAt p).mid`.
      have hmid_eq : ∀ p (hlo : L * 2 ^ (j + 1) ≤ p) (hhi : p < L * 2 ^ (j + 2)),
          ∃ hi : (p - L * 2 ^ (j + 1)) / 2 ^ (j + 1) < L,
            localNext M
              (leftNeighbor (ws ⟨j, by omega⟩) ⟨(p - L * 2 ^ (j + 1)) / 2 ^ (j + 1), hi⟩)
              (ws ⟨j, by omega⟩ ⟨(p - L * 2 ^ (j + 1)) / 2 ^ (j + 1), hi⟩)
              (rightNeighbor (ws ⟨j, by omega⟩) ⟨(p - L * 2 ^ (j + 1)) / 2 ^ (j + 1), hi⟩) =
              some (symAt p).mid := by
        intro p hlo hhi
        have hiLt : (p - L * 2 ^ (j + 1)) / 2 ^ (j + 1) < L := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (j + 1))]
          have : L * 2 ^ (j + 2) = L * 2 ^ (j + 1) + L * 2 ^ (j + 1) := by rw [pow_succ]; ring
          omega
        refine ⟨hiLt, ?_⟩
        have hal := halign p (by omega) (by omega)
        unfold alignOk at hal
        simp only [Bool.and_eq_true, beq_iff_eq] at hal
        have hloH : L * 2 ^ j ≤ p / 2 := by
          have : L * 2 ^ (j + 1) = 2 * (L * 2 ^ j) := by rw [pow_succ]; ring
          omega
        have hhiH : p / 2 < L * 2 ^ (j + 1) := by
          have : L * 2 ^ (j + 2) = 2 * (L * 2 ^ (j + 1)) := by rw [pow_succ]; ring
          omega
        obtain ⟨hiH, hsymH⟩ := hblk_prev (p / 2) hloH hhiH
        have hiH_eq : (p / 2 - L * 2 ^ j) / 2 ^ j = (p - L * 2 ^ (j + 1)) / 2 ^ (j + 1) := by
          have hsub : p / 2 - L * 2 ^ j = (p - L * 2 ^ (j + 1)) / 2 := by
            have : L * 2 ^ (j + 1) = 2 * (L * 2 ^ j) := by rw [pow_succ]; ring
            omega
          rw [hsub, Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 2]
        have hln := hal.2
        rw [hsymH] at hln
        unfold symOfWin at hln
        dsimp only at hln
        have hfin_eq : (⟨(p / 2 - L * 2 ^ j) / 2 ^ j, hiH⟩ : Fin L) =
            ⟨(p - L * 2 ^ (j + 1)) / 2 ^ (j + 1), hiLt⟩ := by ext; exact hiH_eq
        rw [hfin_eq] at hln
        exact hln
      have hwstep_j : WinStep M (ws ⟨j, by omega⟩) (ws ⟨j + 1, by omega⟩) := by
        intro i
        let p₀ := L * 2 ^ (j + 1) + i.val * 2 ^ (j + 1)
        have hhi0 : p₀ < L * 2 ^ (j + 2) := by
          have h2 : L * 2 ^ (j + 2) = L * 2 ^ (j + 1) + L * 2 ^ (j + 1) := by rw [pow_succ]; ring
          have h3 : (i.val + 1) * 2 ^ (j + 1) ≤ L * 2 ^ (j + 1) :=
            Nat.mul_le_mul_right _ (by have := i.isLt; omega)
          have h4 : (i.val + 1) * 2 ^ (j + 1) = i.val * 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
          have hpos := Nat.two_pow_pos (j + 1)
          omega
        obtain ⟨hiLt0, hm0⟩ := hmid_eq p₀ (by omega) hhi0
        have hi0 : (p₀ - L * 2 ^ (j + 1)) / 2 ^ (j + 1) = i.val := by
          have hsub : p₀ - L * 2 ^ (j + 1) = i.val * 2 ^ (j + 1) := by omega
          rw [hsub, Nat.mul_div_cancel _ (Nat.two_pow_pos (j + 1))]
        have hfin0 : (⟨(p₀ - L * 2 ^ (j + 1)) / 2 ^ (j + 1), hiLt0⟩ : Fin L) = i := by ext; exact hi0
        rw [hfin0] at hm0
        exact hm0
      -- Within each cell `i` of block `j + 1`, all `2^(j+1)` copies have equal `symAt`!
      have hcell_const : ∀ (i : Fin L) (k : ℕ), k < 2 ^ (j + 1) →
          symAt (L * 2 ^ (j + 1) + i.val * 2 ^ (j + 1) + k) =
          symAt (L * 2 ^ (j + 1) + i.val * 2 ^ (j + 1)) := by
        intro i k
        induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          let p := L * 2 ^ (j + 1) + i.val * 2 ^ (j + 1) + (k + 1)
          have hp_hi : p < L * 2 ^ (j + 2) := by
            have h1 : (L + (i.val + 1)) * 2 ^ (j + 1) ≤ L * 2 ^ (j + 2) := by
              have : L * 2 ^ (j + 2) = (L + L) * 2 ^ (j + 1) := by rw [pow_succ]; ring
              rw [this]; exact Nat.mul_le_mul_right _ (by have := i.isLt; omega)
            have h2 : (L + (i.val + 1)) * 2 ^ (j + 1) =
                L * 2 ^ (j + 1) + i.val * 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
            omega
          have hlog_p := log_div_eq hLpos (by omega : L * 2 ^ (j + 1) ≤ p) hp_hi
          have hlog_pm := log_div_eq hLpos (by omega : L * 2 ^ (j + 1) ≤ p - 1) (by omega : p - 1 < L * 2 ^ (j + 2))
          have hi_p : (p - L * 2 ^ (j + 1)) / 2 ^ (j + 1) = i.val := by
            have hsub : p - L * 2 ^ (j + 1) = 2 ^ (j + 1) * i.val + (k + 1) := by
              have : i.val * 2 ^ (j + 1) = 2 ^ (j + 1) * i.val := Nat.mul_comm _ _
              dsimp [p]; omega
            rw [hsub, Nat.mul_add_div (Nat.two_pow_pos (j + 1)), Nat.div_eq_of_lt hk, Nat.add_zero]
          have hi_pm : (p - 1 - L * 2 ^ (j + 1)) / 2 ^ (j + 1) = i.val := by
            have hsub : p - 1 - L * 2 ^ (j + 1) = 2 ^ (j + 1) * i.val + k := by
              have : i.val * 2 ^ (j + 1) = 2 ^ (j + 1) * i.val := Nat.mul_comm _ _
              dsimp [p]; omega
            rw [hsub, Nat.mul_add_div (Nat.two_pow_pos (j + 1)), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have htp := htags p (by omega) (by omega)
          have htpm := htags (p - 1) (by omega) (by omega)
          dsimp only at htp htpm
          rw [hlog_p, hi_p] at htp
          rw [hlog_pm, hi_pm] at htpm
          have h2s := (hstep2 p (by omega) (by omega)).1
          unfold head2Step at h2s
          have hcfg_eq : (symAt p).cfgCol = (symAt (p - 1)).cfgCol := by rw [htp.1, htpm.1]
          have hcell_eq : (symAt p).cellCol = (symAt (p - 1)).cellCol := by rw [htp.2.1, htpm.2.1]
          simp only [hcfg_eq, hcell_eq, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h2s
          have hsub_pm : p - 1 = L * 2 ^ (j + 1) + i.val * 2 ^ (j + 1) + k := Nat.add_sub_cancel _ 1
          rw [hsub_pm] at h2s
          exact h2s.trans (ihk (by omega))
      refine ⟨?_, fun _ => hwstep_j⟩
      intro p hlo hhi
      set iVal := (p - L * 2 ^ (j + 1)) / 2 ^ (j + 1)
      have hiLt : iVal < L := by
        dsimp only [iVal]
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (j + 1))]
        have : L * 2 ^ (j + 1 + 1) = L * 2 ^ (j + 1) + L * 2 ^ (j + 1) := by rw [pow_succ]; ring
        omega
      refine ⟨hiLt, ?_⟩
      let i : Fin L := ⟨iVal, hiLt⟩
      let k := (p - L * 2 ^ (j + 1)) % 2 ^ (j + 1)
      have hk : k < 2 ^ (j + 1) := Nat.mod_lt _ (Nat.two_pow_pos (j + 1))
      have hp_decomp : p = L * 2 ^ (j + 1) + i.val * 2 ^ (j + 1) + k := by
        have hda := Nat.div_add_mod (p - L * 2 ^ (j + 1)) (2 ^ (j + 1))
        have hmul : 2 ^ (j + 1) * i.val = i.val * 2 ^ (j + 1) := Nat.mul_comm _ _
        dsimp only [i, iVal, k] at hmul ⊢
        omega
      rw [hp_decomp, hcell_const i k hk]
      let p₀ := L * 2 ^ (j + 1) + i.val * 2 ^ (j + 1)
      have hp0_hi : p₀ < L * 2 ^ (j + 2) := by
        have h1 : (L + (i.val + 1)) * 2 ^ (j + 1) ≤ L * 2 ^ (j + 2) := by
          have : L * 2 ^ (j + 2) = (L + L) * 2 ^ (j + 1) := by rw [pow_succ]; ring
          rw [this]; exact Nat.mul_le_mul_right _ (by have := i.isLt; omega)
        have h2 : (L + (i.val + 1)) * 2 ^ (j + 1) = p₀ + 2 ^ (j + 1) := by dsimp [p₀]; ring
        have hpos := Nat.two_pow_pos (j + 1)
        omega
      have hlog0 := log_div_eq hLpos (by omega : L * 2 ^ (j + 1) ≤ p₀) hp0_hi
      have hi0 : (p₀ - L * 2 ^ (j + 1)) / 2 ^ (j + 1) = i.val := by
        have hsub : p₀ - L * 2 ^ (j + 1) = i.val * 2 ^ (j + 1) := by omega
        rw [hsub, Nat.mul_div_cancel _ (Nat.two_pow_pos (j + 1))]
      have ht0 := htags p₀ (by omega) (by omega)
      dsimp only at ht0
      rw [hlog0, hi0] at ht0
      change symAt p₀ = symOfWin (ws ⟨j + 1, by omega⟩) ((j + 1) % 2 == 1) i
      unfold symOfWin
      cases hs : symAt p₀ with
      | mk l m_ r cc fc =>
        have hfc : fc = ((j + 1) % 2 == 1) := by simpa [hs] using ht0.1
        have hcc : cc = (i.val % 2 == 1) := by simpa [hs] using ht0.2.1
        have hm_eq : m_ = ws ⟨j + 1, by omega⟩ i := by dsimp only [ws]; rw [hs]
        have hl : l = leftNeighbor (ws ⟨j + 1, by omega⟩) i := by
          unfold leftNeighbor
          by_cases hi_pos : 0 < i.val
          · rw [dite_eq_left hi_pos]
            have hpos := Nat.two_pow_pos (j + 1)
            have hp0_gt2L : 2 * L < p₀ := by
              have : 1 * 2 ^ (j + 1) ≤ i.val * 2 ^ (j + 1) := Nat.mul_le_mul_right _ hi_pos
              omega
            have hpm_eq : p₀ - 1 = L * 2 ^ (j + 1) + (i.val - 1) * 2 ^ (j + 1) + (2 ^ (j + 1) - 1) := by
              have : i.val * 2 ^ (j + 1) = (i.val - 1) * 2 ^ (j + 1) + 2 ^ (j + 1) := by
                cases hv : i.val with | zero => omega | succ n => simp [Nat.succ_mul]
              omega
            have hlog_pm := log_div_eq hLpos (by omega : L * 2 ^ (j + 1) ≤ p₀ - 1) (by omega : p₀ - 1 < L * 2 ^ (j + 2))
            have hi_pm : (p₀ - 1 - L * 2 ^ (j + 1)) / 2 ^ (j + 1) = i.val - 1 := by
              have hsub : p₀ - 1 - L * 2 ^ (j + 1) = 2 ^ (j + 1) * (i.val - 1) + (2 ^ (j + 1) - 1) := by
                have : (i.val - 1) * 2 ^ (j + 1) = 2 ^ (j + 1) * (i.val - 1) := Nat.mul_comm _ _
                omega
              rw [hsub, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have htpm := htags (p₀ - 1) (by omega) (by omega)
            dsimp only at htpm
            rw [hlog_pm, hi_pm] at htpm
            have h2s := (hstep2 p₀ hp0_gt2L (by omega)).1
            unfold head2Step at h2s
            have hcfg_eq : (symAt p₀).cfgCol = (symAt (p₀ - 1)).cfgCol := by rw [ht0.1, htpm.1]
            have hcol_ne : (symAt p₀).cellCol ≠ (symAt (p₀ - 1)).cellCol := by
              rw [ht0.2.1, htpm.2.1, show i.val = (i.val - 1) + 1 by omega]
              cases Nat.mod_two_eq_zero_or_one (i.val - 1) with
              | inl h => simp [Nat.add_mod, h]
              | inr h => simp [Nat.add_mod, h]
            simp only [hcfg_eq, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hcol_ne, Bool.and_eq_true] at h2s
            have hleft := h2s.2
            rw [hs, hpm_eq, hcell_const ⟨i.val - 1, by omega⟩ (2 ^ (j + 1) - 1) (by omega)] at hleft
            exact hleft
          · rw [dite_eq_right hi_pos]
            have hl0 : l.isNone = true := by
              have := ht0.2.2.1; rw [hs] at this; simpa [show i.val = 0 by omega] using this
            cases l <;> simp at hl0 ⊢
        have hr : r = rightNeighbor (ws ⟨j + 1, by omega⟩) i := by
          unfold rightNeighbor
          by_cases hi_next : i.val + 1 < L
          · rw [dite_eq_left hi_next]
            let p₁ := L * 2 ^ (j + 1) + (i.val + 1) * 2 ^ (j + 1)
            have hpos := Nat.two_pow_pos (j + 1)
            have hp1_gt2L : 2 * L < p₁ := by
              have : 1 * 2 ^ (j + 1) ≤ (i.val + 1) * 2 ^ (j + 1) := Nat.mul_le_mul_right _ (by omega)
              omega
            have hp1_hi : p₁ < L * 2 ^ (j + 2) := by
              have h1 : (L + (i.val + 2)) * 2 ^ (j + 1) ≤ L * 2 ^ (j + 2) := by
                have : L * 2 ^ (j + 2) = (L + L) * 2 ^ (j + 1) := by rw [pow_succ]; ring
                rw [this]; exact Nat.mul_le_mul_right _ (by omega)
              have h2 : (L + (i.val + 2)) * 2 ^ (j + 1) = p₁ + 2 ^ (j + 1) := by dsimp [p₁]; ring
              omega
            have hpm_eq : p₁ - 1 = L * 2 ^ (j + 1) + i.val * 2 ^ (j + 1) + (2 ^ (j + 1) - 1) := by
              have : (i.val + 1) * 2 ^ (j + 1) = i.val * 2 ^ (j + 1) + 2 ^ (j + 1) := by ring
              omega
            have hlog1 := log_div_eq hLpos (by omega : L * 2 ^ (j + 1) ≤ p₁) hp1_hi
            have hlog1m := log_div_eq hLpos (by omega : L * 2 ^ (j + 1) ≤ p₁ - 1) (by omega : p₁ - 1 < L * 2 ^ (j + 2))
            have hi1 : (p₁ - L * 2 ^ (j + 1)) / 2 ^ (j + 1) = i.val + 1 := by
              have hsub : p₁ - L * 2 ^ (j + 1) = (i.val + 1) * 2 ^ (j + 1) := by omega
              rw [hsub, Nat.mul_div_cancel _ hpos]
            have hi1m : (p₁ - 1 - L * 2 ^ (j + 1)) / 2 ^ (j + 1) = i.val := by
              have hsub : p₁ - 1 - L * 2 ^ (j + 1) = 2 ^ (j + 1) * i.val + (2 ^ (j + 1) - 1) := by
                have : i.val * 2 ^ (j + 1) = 2 ^ (j + 1) * i.val := Nat.mul_comm _ _
                omega
              rw [hsub, Nat.mul_add_div hpos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
            have ht1 := htags p₁ (by omega) (by omega)
            have ht1m := htags (p₁ - 1) (by omega) (by omega)
            dsimp only at ht1 ht1m
            rw [hlog1, hi1] at ht1
            rw [hlog1m, hi1m] at ht1m
            have h2s := (hstep2 p₁ hp1_gt2L (by omega)).1
            unfold head2Step at h2s
            have hcfg_eq : (symAt p₁).cfgCol = (symAt (p₁ - 1)).cfgCol := by rw [ht1.1, ht1m.1]
            have hcol_ne : (symAt p₁).cellCol ≠ (symAt (p₁ - 1)).cellCol := by
              rw [ht1.2.1, ht1m.2.1]
              cases Nat.mod_two_eq_zero_or_one i.val with
              | inl h => simp [Nat.add_mod, h]
              | inr h => simp [Nat.add_mod, h]
            simp only [hcfg_eq, beq_self_eq_true, ↓reduceIte, beq_iff_eq, hcol_ne, Bool.and_eq_true] at h2s
            have hright := h2s.1
            rw [hpm_eq, hcell_const i (2 ^ (j + 1) - 1) (by omega), hs] at hright
            exact hright
          · rw [dite_eq_right hi_next]
            have hr0 : r.isNone = true := by
              have := ht0.2.2.2; rw [hs] at this
              have hiL1 : i.val = L - 1 := by have := i.isLt; omega
              simpa [hiL1] using this
            cases r <;> simp at hr0 ⊢
        simp [hl, hm_eq, hr, hcc, hfc]
  -- Step 4: Final block `m`: prove `WinStep M (ws (m - 1)) (ws m)` AND `localNext = some (symAt p).mid`!
  obtain ⟨hblk_m1, _⟩ := hfull_block (m - 1) (by omega)
  have h2m_ge2 : 2 ≤ 2 ^ m := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm_pos
    simpa using this
  have hL2m_ge : 2 * L ≤ L * 2 ^ m := by
    have := Nat.mul_le_mul_left L h2m_ge2; omega
  have hmid_m : ∀ p, L * 2 ^ m ≤ p → p ≤ w.length →
      ∃ hi : (p - L * 2 ^ m) / 2 ^ m < L,
        localNext M
          (leftNeighbor (ws ⟨m - 1, by omega⟩) ⟨(p - L * 2 ^ m) / 2 ^ m, hi⟩)
          (ws ⟨m - 1, by omega⟩ ⟨(p - L * 2 ^ m) / 2 ^ m, hi⟩)
          (rightNeighbor (ws ⟨m - 1, by omega⟩) ⟨(p - L * 2 ^ m) / 2 ^ m, hi⟩) =
          some (symAt p).mid := by
    intro p hlo hhi
    have hiLt : (p - L * 2 ^ m) / 2 ^ m < L := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)]
      have : L * 2 ^ (m + 1) = L * 2 ^ m + L * 2 ^ m := by rw [pow_succ]; ring
      omega
    refine ⟨hiLt, ?_⟩
    have hal := halign p (by omega) hhi
    unfold alignOk at hal
    simp only [Bool.and_eq_true, beq_iff_eq] at hal
    have hm_succ : (m - 1) + 1 = m := by omega
    have hloH : L * 2 ^ (m - 1) ≤ p / 2 := by
      have : L * 2 ^ m = 2 * (L * 2 ^ (m - 1)) := by
        conv_lhs => rw [← hm_succ, pow_succ]
        ring
      omega
    have hhiH : p / 2 < L * 2 ^ ((m - 1) + 1) := by
      rw [hm_succ]
      have : L * 2 ^ (m + 1) = 2 * (L * 2 ^ m) := by rw [pow_succ]; ring
      omega
    obtain ⟨hiH, hsymH⟩ := hblk_m1 (p / 2) hloH hhiH
    have hiH_eq : (p / 2 - L * 2 ^ (m - 1)) / 2 ^ (m - 1) = (p - L * 2 ^ m) / 2 ^ m := by
      have h2eq : 2 ^ m = 2 ^ (m - 1) * 2 := by
        conv_lhs => rw [← hm_succ, pow_succ]
      have hsub : p / 2 - L * 2 ^ (m - 1) = (p - L * 2 ^ m) / 2 := by
        have : L * 2 ^ m = 2 * (L * 2 ^ (m - 1)) := by rw [h2eq]; ring
        omega
      rw [hsub, Nat.div_div_eq_div_mul, h2eq, Nat.mul_comm 2]
    have hln := hal.2
    rw [hsymH] at hln
    unfold symOfWin at hln
    dsimp only at hln
    have hfin_eq : (⟨(p / 2 - L * 2 ^ (m - 1)) / 2 ^ (m - 1), hiH⟩ : Fin L) =
        ⟨(p - L * 2 ^ m) / 2 ^ m, hiLt⟩ := by ext; exact hiH_eq
    rw [hfin_eq] at hln
    exact hln
  have hwstep_m : WinStep M (ws ⟨m - 1, by omega⟩) (ws ⟨m, by omega⟩) := by
    intro i
    let p₀ := L * 2 ^ m + i.val * 2 ^ m
    obtain ⟨hiLt0, hm0⟩ := hmid_m p₀ (by omega) (hcell_leW m i le_rfl)
    have hi0 : (p₀ - L * 2 ^ m) / 2 ^ m = i.val := by
      have hsub : p₀ - L * 2 ^ m = i.val * 2 ^ m := by omega
      rw [hsub, Nat.mul_div_cancel _ (Nat.two_pow_pos m)]
    have hfin0 : (⟨(p₀ - L * 2 ^ m) / 2 ^ m, hiLt0⟩ : Fin L) = i := by ext; exact hi0
    rw [hfin0] at hm0
    exact hm0
  -- Step 5: Extract a halting cell in block `m` from `sawHalt = true` at `w.length`!
  have hsaw_last : ∀ p, L * 2 ^ m ≤ p → p ≤ w.length →
      (symRun M inp w p).1.sawHalt = true →
      ∃ q, L * 2 ^ m ≤ q ∧ q ≤ p ∧ isHaltingCell M (symAt q).mid = true := by
    intro p hlo hhi
    obtain ⟨d, rfl⟩ : ∃ d, p = L * 2 ^ m + d := ⟨p - L * 2 ^ m, by omega⟩
    induction d with
    | zero =>
      intro hsaw
      refine ⟨L * 2 ^ m, le_rfl, by omega, ?_⟩
      by_cases hm1 : m = 1
      · have hpeq : L * 2 ^ m + 0 = 2 * L := by rw [hm1]; ring
        have hpeq' : L * 2 ^ m = 2 * L := by rw [hm1]; ring
        rw [hpeq, hsaw2L] at hsaw
        rw [hpeq']; exact hsaw
      · have hgt2L : 2 * L < L * 2 ^ m := by
          have : 4 ≤ 2 ^ m := by
            have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
            exact this
          have : L * 4 ≤ L * 2 ^ m := Nat.mul_le_mul_left L this
          omega
        have h2s := (hstep2 (L * 2 ^ m) hgt2L (by omega)).2
        have htCur := (htags (L * 2 ^ m) (by omega) (by omega)).1
        have htPrev := (htags (L * 2 ^ m - 1) (by omega) (by omega)).1
        have hlogCur : Nat.log 2 ((L * 2 ^ m) / L) = m :=
          log_div_eq hLpos le_rfl (by rw [pow_succ]; have := Nat.two_pow_pos m; nlinarith)
        have hlogPrev : Nat.log 2 ((L * 2 ^ m - 1) / L) = m - 1 := by
          apply log_div_eq hLpos
          · have : L * 2 ^ m = 2 * (L * 2 ^ (m - 1)) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
              ring
            have : 1 ≤ L * 2 ^ (m - 1) := Nat.mul_pos hLpos (Nat.two_pow_pos (m - 1))
            omega
          · rw [show m - 1 + 1 = m by omega]; omega
        rw [hlogCur] at htCur
        rw [hlogPrev] at htPrev
        have hcfg_ne : (symAt (L * 2 ^ m)).cfgCol ≠ (symAt (L * 2 ^ m - 1)).cfgCol := by
          rw [htCur, htPrev]
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          cases Nat.mod_two_eq_zero_or_one (m - 1) with
          | inl h => simp [Nat.add_mod, h]
          | inr h => simp [Nat.add_mod, h]
        unfold head2Step at h2s
        simp only [beq_iff_eq, hcfg_ne, ↓reduceIte] at h2s
        simpa [h2s] using hsaw
    | succ d ihd =>
      intro hsaw
      let p' := L * 2 ^ m + (d + 1)
      have h2s := (hstep2 p' (by omega) hhi).2
      have hlogCur := log_div_eq hLpos (by omega : L * 2 ^ m ≤ p') (by omega : p' < L * 2 ^ (m + 1))
      have hlogPrev := log_div_eq hLpos (by omega : L * 2 ^ m ≤ p' - 1) (by omega : p' - 1 < L * 2 ^ (m + 1))
      have hcfg_eq : (symAt p').cfgCol = (symAt (p' - 1)).cfgCol := by
        have h1 := (htags p' (by omega) hhi).1
        have h2 := (htags (p' - 1) (by omega) (by omega)).1
        rw [hlogCur] at h1; rw [hlogPrev] at h2; rw [h1, h2]
      unfold head2Step at h2s
      simp only [hcfg_eq, beq_self_eq_true, ↓reduceIte] at h2s
      have hdisj : (symRun M inp w (p' - 1)).1.sawHalt = true ∨
          isHaltingCell M (symAt p').mid = true := by
        split_ifs at h2s <;> (rw [h2s] at hsaw; exact Bool.or_eq_true _ _ |>.mp hsaw)
      rcases hdisj with hprev | hnow
      · have heq : p' - 1 = L * 2 ^ m + d := Nat.add_sub_cancel _ 1
        rw [heq] at hprev
        obtain ⟨q, hq1, hq2, hqH⟩ := ihd (by omega) (by omega) hprev
        exact ⟨q, hq1, by omega, hqH⟩
      · exact ⟨p', by omega, le_rfl, hnow⟩
  -- Step 6: Apply `tm0_dom_of_winTrace`!
  have hws0_eq : ws 0 = fun k : Fin L => (symAt (L + k.val)).mid := by
    funext k; dsimp only [ws]; congr 2; simp
  obtain ⟨pos₀, hrep0⟩ := represents_of_initRun inp (ws 0) (by rw [hws0_eq]; exact hinitRun)
  have hwstep_all : ∀ j : Fin m, WinStep M (ws j.castSucc) (ws j.succ) := by
    intro j
    by_cases hlast : j.val + 1 < m
    · have := (hfull_block (j.val + 1) hlast).2 (by omega)
      have h1 : (⟨j.val + 1 - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := by ext; dsimp
      have h2 : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) = j.succ := rfl
      rw [h1, h2] at this; exact this
    · have hjm : j.val = m - 1 := by have := j.isLt; omega
      have h1 : (⟨m - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := by ext; dsimp; omega
      have h2 : (⟨m, by omega⟩ : Fin (m + 1)) = j.succ := by ext; dsimp; omega
      rw [h1, h2] at hwstep_m; exact hwstep_m
  obtain ⟨q, hq1, hq2, hqH⟩ := hsaw_last w.length hloW le_rfl hsawW
  obtain ⟨hiq, h1⟩ := hmid_m q hq1 hq2
  let r : Fin L := ⟨(q - L * 2 ^ m) / 2 ^ m, hiq⟩
  have h2 := hwstep_m r
  have heq_mid : (symAt q).mid = ws ⟨m, by omega⟩ r := Option.some.inj (h1.symm.trans h2)
  exact tm0_dom_of_winTrace M inp pos₀ ws hrep0 hwstep_all ⟨r, by rw [← heq_mid]; exact hqH⟩

/-- **Non-Regularity**: if `(TM0.eval M inp).Dom`, then `(build1DiDFA2 M inp).language` is NOT
    regular (no finite-state `DFA` recognizes it). -/
theorem build1DiDFA2_not_regular (M : TM0.Machine Γ Λ) (inp : List Γ)
    (hdom : (TM0.eval M inp).Dom) :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA (EncSym Γ Λ) Q),
        D.accepts = (build1DiDFA2 M inp).language := by
  rintro ⟨Q, hFinQ, D, hLang⟩
  obtain ⟨L₀, hL₀, hcomp⟩ := build1DiDFA2_complete M inp hdom
  let f : Fin (Fintype.card Q + 1) → Q :=
    fun i => D.eval (List.replicate (L₀ + i.val - 1) .pad)
  have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by simp
  obtain ⟨i₁, i₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hlt_pair : ∃ L₁ L₂ : ℕ, L₀ ≤ L₁ ∧ L₁ < L₂ ∧
      D.eval (List.replicate (L₁ - 1) .pad) = D.eval (List.replicate (L₂ - 1) .pad) := by
    by_cases h : i₁.val < i₂.val
    · exact ⟨L₀ + i₁.val, L₀ + i₂.val, by omega, by omega, hfeq⟩
    · have hgt : i₂.val < i₁.val := by
        have : i₁.val ≠ i₂.val := fun heq => hne (Fin.ext heq)
        omega
      exact ⟨L₀ + i₂.val, L₀ + i₁.val, by omega, by omega, hfeq.symm⟩
  obtain ⟨L₁, L₂, hL₁ge, hL12, hDeval⟩ := hlt_pair
  obtain ⟨w₁, hacc₁, hlen₁, hpad₁, hcfg0₁, s₁, hcfg1₁, hcol1₁⟩ := hcomp L₁ hL₁ge
  let u₁ := w₁.drop (L₁ - 1)
  have hw₁_eq : w₁ = List.replicate (L₁ - 1) .pad ++ u₁ := by
    apply List.ext_getElem
    · simp [u₁]; omega
    · intro idx h1 h2
      by_cases ha : idx < L₁ - 1
      · rw [List.getElem_append_left (by simp; exact ha), List.getElem_replicate]
        have hp := hpad₁ idx ha
        rw [List.getElem?_eq_getElem h1] at hp
        exact Option.some.inj hp
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, u₁, List.getElem_drop]
        congr 1; omega
  let w' := List.replicate (L₂ - 1) .pad ++ u₁
  have hacc' : (build1DiDFA2 M inp).Accepts w' := by
    have hmem₁ : w₁ ∈ D.accepts := by rw [hLang]; exact hacc₁
    have hmem' : w' ∈ D.accepts := by
      change D.eval w' ∈ D.accept
      change D.eval w₁ ∈ D.accept at hmem₁
      rw [hw₁_eq] at hmem₁
      have heval_app : ∀ a b, D.eval (a ++ b) = D.evalFrom (D.eval a) b := by
        intro a b; simp [DFA.eval, DFA.evalFrom, List.foldl_append]
      dsimp only [w']
      rw [heval_app, ← hDeval, ← heval_app]
      exact hmem₁
    rw [hLang] at hmem'
    exact hmem'
  obtain ⟨L', symAt', hL'2, h2L', hpad', hcfg', hblk0', _⟩ :=
    accepted_structure M inp w' hacc'
  have hL'_eq : L' = L₂ := by
    by_contra hneL
    by_cases hlt : L' < L₂
    · have h1 := hcfg' L' le_rfl (by omega)
      have h2 : w'[L' - 1]? = some .pad := by
        dsimp only [w']
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
        simp [show L' - 1 < L₂ - 1 by omega]
      rw [h1] at h2; cases h2
    · have hgt : L₂ < L' := by omega
      have h1 := hpad' L₂ (by omega) hgt
      obtain ⟨s0, hs0, _⟩ := hcfg0₁ 0 (by omega)
      have h2 : w'[L₂ - 1]? = some (.cfg s0) := by
        dsimp only [w']
        rw [List.getElem?_append_right (by simp)]
        simp only [List.length_replicate, Nat.sub_self, u₁, List.getElem?_drop]
        simpa using hs0
      rw [h1] at h2; cases h2
  have hidx_cfg := hcfg' (L₂ + L₁) (by omega) (by
    have : w'.length = (L₂ - 1) + u₁.length := by simp [w']
    have : u₁.length = w₁.length - (L₁ - 1) := by simp [u₁]
    omega)
  have hidx_u : w'[L₂ + L₁ - 1]? = some (.cfg s₁) := by
    dsimp only [w']
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate, u₁, List.getElem?_drop]
    have heq : L₁ - 1 + (L₂ + L₁ - 1 - (L₂ - 1)) = 2 * L₁ - 1 := by omega
    rw [heq]; exact hcfg1₁
  rw [hidx_cfg] at hidx_u
  have hs_eq : symAt' (L₂ + L₁) = s₁ := by
    injection hidx_u with h1; injection h1
  have hfalse : (symAt' (L₂ + L₁)).cfgCol = false := by
    have hidx_fin : L₂ + L₁ = L' + (⟨L₁, by omega⟩ : Fin L').val := by dsimp; omega
    rw [hidx_fin, hblk0' ⟨L₁, by omega⟩]
    simp [symOfWin]
  rw [hs_eq, hcol1₁] at hfalse
  cases hfalse

end Correctness

/-! ### Section 4C: Head Padding (`2 → k` for all `k ≥ 2`) & Computability of the Reduction -/

section PaddingAndComputability

/-- Constant lookup table projecting `k`-head tape-symbol tuple indices down to 2-head indices. -/
noncomputable def padProjTable (A : Type) [Fintype A] [DecidableEq A] (k : ℕ) (hk : 2 ≤ k) : List ℕ :=
  (List.range (Fintype.card (Fin k → TapeSym A))).map fun tIdx =>
    if hT : tIdx < Fintype.card (Fin k → TapeSym A) then
      let syms := (MHDFA.symTupleEquiv A k).symm ⟨tIdx, hT⟩
      (MHDFA.symTupleEquiv A 2 (fun i : Fin 2 => syms ⟨i.val, by omega⟩)).val
    else 0

/-- Embed any `2`-head automaton into a `k`-head automaton (`k ≥ 2`) by adding `k - 2` dummy
    stationary heads that ignore their scanned symbols and stay at position `1`. -/
noncomputable def MHDFA.padHeads {A : Type} [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : 2 ≤ k) (M : MHDFA A 2) : MHDFA A k where
  numStates := M.numStates
  init := M.init
  accept := M.accept
  trans := M.trans.map fun row =>
    (padProjTable A k hk).map fun idx2 =>
      ((row[idx2]?).join).map fun p => (p.1, p.2.take 2)

theorem MHDFA.padHeads_computable {A : Type} [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : 2 ≤ k) :
    Computable (MHDFA.padHeads (A := A) k hk) := by
  have hp : Primrec (MHDFA.padHeads (A := A) k hk) := by
    have he : Primrec (MHDFA.equivTuple A 2) :=
      @Primrec.of_equiv _ inferInstance _ (MHDFA.equivTuple A 2)
    have hs : Primrec (MHDFA.equivTuple A k).symm :=
      @Primrec.of_equiv_symm _ inferInstance _ (MHDFA.equivTuple A k)
    have hnum : Primrec (fun M : MHDFA A 2 => M.numStates) := Primrec.fst.comp he
    have hinit : Primrec (fun M : MHDFA A 2 => M.init) := Primrec.fst.comp (Primrec.snd.comp he)
    have hacc : Primrec (fun M : MHDFA A 2 => M.accept) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp he))
    have htr : Primrec (fun M : MHDFA A 2 => M.trans) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp he))
    have hrow : Primrec (fun row : List (Option (ℕ × List MoveDir)) =>
        (padProjTable A k hk).map fun idx2 =>
          ((row[idx2]?).join).map fun p => (p.1, p.2.take 2)) := by
      refine Primrec.list_map (Primrec.const (padProjTable A k hk)) ?_
      have hjoin : Primrec (fun q : List (Option (ℕ × List MoveDir)) × ℕ => (q.1[q.2]?).join) := by
        have hget : Primrec (fun q : List (Option (ℕ × List MoveDir)) × ℕ => q.1[q.2]?) :=
          Primrec.list_getElem?.comp Primrec.fst Primrec.snd
        have hbind : Primrec (fun q : List (Option (ℕ × List MoveDir)) × ℕ =>
            (q.1[q.2]?).bind (fun x => x)) :=
          Primrec.option_bind hget Primrec.snd
        exact Primrec.of_eq hbind (fun q => by cases q.1[q.2]? <;> rfl)
      have hmap : Primrec (fun q : List (Option (ℕ × List MoveDir)) × ℕ =>
          ((q.1[q.2]?).join).map fun p => (p.1, p.2.take 2)) := by
        refine Primrec.option_map hjoin ?_
        have hp1 : Primrec (fun z : (List (Option (ℕ × List MoveDir)) × ℕ) × (ℕ × List MoveDir) => z.2.1) :=
          Primrec.fst.comp Primrec.snd
        have hp2 : Primrec (fun z : (List (Option (ℕ × List MoveDir)) × ℕ) × (ℕ × List MoveDir) =>
            z.2.2.take 2) :=
          Primrec.list_take.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
        exact Primrec.pair hp1 hp2
      exact hmap
    have htr' : Primrec (fun M : MHDFA A 2 => (M.padHeads k hk).trans) :=
      Primrec.list_map htr (hrow.comp Primrec.snd)
    exact hs.comp (Primrec.pair hnum (Primrec.pair hinit (Primrec.pair hacc htr')))
  exact hp.to_comp

theorem MHDFA.padHeads_delta {A : Type} [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : 2 ≤ k) (M : MHDFA A 2) (s : ℕ) (syms : Fin k → TapeSym A) :
    (M.padHeads k hk).delta s syms =
      (M.delta s (fun i : Fin 2 => syms ⟨i.val, by omega⟩)).map fun (s', dirs) =>
        (s', fun i : Fin k => if h : i.val < 2 then dirs ⟨i.val, h⟩ else .stay) := by
  unfold MHDFA.delta MHDFA.padHeads
  dsimp only
  set tIdx := (MHDFA.symTupleEquiv A k syms).val
  have htIdx : tIdx < Fintype.card (Fin k → TapeSym A) := (MHDFA.symTupleEquiv A k syms).isLt
  have hproj_len : (padProjTable A k hk).length = Fintype.card (Fin k → TapeSym A) := by
    simp [padProjTable]
  have hproj_at : (padProjTable A k hk)[tIdx]'(by rw [hproj_len]; exact htIdx) =
      (MHDFA.symTupleEquiv A 2 (fun i : Fin 2 => syms ⟨i.val, by omega⟩)).val := by
    simp [padProjTable, htIdx, tIdx]
  cases hrow : M.trans[s]? with
  | none =>
    simp [List.getElem?_map, hrow]
  | some row =>
    simp only [List.getElem?_map, hrow, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem (show tIdx < ((padProjTable A k hk).map _).length by simp [hproj_len, htIdx]),
      List.getElem_map, hproj_at, Option.join_some]
    cases hcell : (row[(MHDFA.symTupleEquiv A 2 (fun i : Fin 2 => syms ⟨i.val, by omega⟩)).val]?).join with
    | none => simp
    | some val =>
      rcases val with ⟨s', dlist⟩
      simp only [Option.map_some]
      congr 1
      ext i
      · rfl
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_take]
        by_cases hi : i.val < 2
        · simp [hi]
        · simp [hi]

theorem MHDFA.padHeads_valid {A : Type} [Fintype A] [DecidableEq A]
    {k : ℕ} (hk : 2 ≤ k) {M : MHDFA A 2} (hV : M.IsValid) :
    (M.padHeads k hk).IsValid := by
  refine ⟨hV.1, hV.2.1, ?_⟩
  intro s syms s' dirs hs hd
  rw [MHDFA.padHeads_delta] at hd
  cases h0 : M.delta s (fun i : Fin 2 => syms ⟨i.val, by omega⟩) with
  | none => simp [h0] at hd
  | some val =>
    rcases val with ⟨s₀, d₀⟩
    simp only [h0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    rcases hd with ⟨rfl, rfl⟩
    obtain ⟨hs', hdir⟩ := hV.2.2 s _ s₀ d₀ hs h0
    refine ⟨hs', fun i => ?_⟩
    dsimp only
    split_ifs with hi
    · exact hdir ⟨i.val, hi⟩
    · cases syms i <;> rfl

theorem MHDFA.padHeads_oneWay {A : Type} [Fintype A] [DecidableEq A]
    {k : ℕ} (hk : 2 ≤ k) {M : MHDFA A 2} (hO : M.IsOneWay) :
    (M.padHeads k hk).IsOneWay := by
  intro s syms s' dirs hd i
  rw [MHDFA.padHeads_delta] at hd
  cases h0 : M.delta s (fun j : Fin 2 => syms ⟨j.val, by omega⟩) with
  | none => simp [h0] at hd
  | some val =>
    rcases val with ⟨s₀, d₀⟩
    simp only [h0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hd
    rcases hd with ⟨rfl, rfl⟩
    dsimp only
    split_ifs with hi
    · exact hO s _ s₀ d₀ h0 ⟨i.val, hi⟩
    · decide

private def padPos {k n : ℕ} (p : Fin 2 → Fin (n + 2)) : Fin k → Fin (n + 2) :=
  fun i => if h : i.val < 2 then p ⟨i.val, h⟩ else ⟨1, by omega⟩

theorem MHDFA.padHeads_step {A : Type} [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : 2 ≤ k) (M : MHDFA A 2) (w : List A)
    (s : ℕ) (p : Fin 2 → Fin (w.length + 2)) :
    (M.padHeads k hk).step w (s, padPos p) =
      (M.step w (s, p)).map fun c => (c.1, padPos c.2) := by
  unfold MHDFA.step
  rw [MHDFA.padHeads_delta]
  have hread : (fun i : Fin 2 => tapeRead w (padPos (k := k) p ⟨i.val, by omega⟩)) =
      (fun i : Fin 2 => tapeRead w (p i)) := by
    funext i; simp [padPos, i.isLt]
  rw [hread]
  cases hd : M.delta s (fun i : Fin 2 => tapeRead w (p i)) with
  | none => rfl
  | some val =>
    rcases val with ⟨s', dirs⟩
    simp only [Option.map_some]
    congr 1
    ext i
    · rfl
    · simp only [padPos]
      split_ifs with hi
      · rfl
      · rfl

theorem MHDFA.padHeads_run {A : Type} [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : 2 ≤ k) (M : MHDFA A 2) (w : List A) (t : ℕ) :
    (M.padHeads k hk).run w t = (M.run w t).map fun c => (c.1, padPos c.2) := by
  induction t with
  | zero =>
    simp only [MHDFA.run, Option.map_some]
    congr 1
    ext i
    · rfl
    · simp only [MHDFA.initPos, padPos]; split_ifs <;> rfl
  | succ t ih =>
    show ((M.padHeads k hk).run w t).bind ((M.padHeads k hk).step w) =
      ((M.run w t).bind (M.step w)).map fun c => (c.1, padPos c.2)
    rw [ih]
    cases M.run w t with
    | none => rfl
    | some c =>
      simp only [Option.map_some, Option.bind_some]
      exact MHDFA.padHeads_step k hk M w c.1 c.2

theorem MHDFA.padHeads_dataIndependent {A : Type} [Fintype A] [DecidableEq A]
    {k : ℕ} (hk : 2 ≤ k) {M : MHDFA A 2} (hD : M.IsDataIndependent) :
    (M.padHeads k hk).IsDataIndependent := by
  rcases hD with ⟨f, hf⟩
  refine ⟨fun n i t => if h : i.val < 2 then f n ⟨i.val, h⟩ t else
      (f n ⟨0, by decide⟩ t).map (fun _ => 1), ?_⟩
  intro w t i
  rw [MHDFA.padHeads_run, Option.map_map]
  by_cases hi : i.val < 2
  · simp only [hi, ↓reduceDIte]
    rw [← hf w t ⟨i.val, hi⟩]
    cases M.run w t <;> simp [padPos, hi]
  · simp only [hi, ↓reduceDIte]
    rw [← hf w t ⟨0, by decide⟩]
    cases M.run w t <;> simp [padPos, hi]

theorem MHDFA.padHeads_haltsOnAll {A : Type} [Fintype A] [DecidableEq A]
    {k : ℕ} (hk : 2 ≤ k) {M : MHDFA A 2} (hH : M.HaltsOnAll) :
    (M.padHeads k hk).HaltsOnAll := by
  intro w
  obtain ⟨t, s, p, hr, hs⟩ := hH w
  refine ⟨t, s, padPos p, ?_, ?_⟩
  · rw [MHDFA.padHeads_run, hr]; rfl
  · rw [MHDFA.padHeads_step, hs]; rfl

theorem MHDFA.padHeads_language {A : Type} [Fintype A] [DecidableEq A]
    (k : ℕ) (hk : 2 ≤ k) (M : MHDFA A 2) :
    (M.padHeads k hk).language = M.language := by
  ext w
  simp only [MHDFA.language, Set.mem_ofPred_eq, MHDFA.Accepts]
  constructor
  · rintro ⟨t, s, p, hr, hs, ha⟩
    rw [MHDFA.padHeads_run] at hr
    cases hr0 : M.run w t with
    | none => rw [hr0] at hr; cases hr
    | some c =>
      rw [hr0] at hr
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hr
      rcases hr with ⟨rfl, rfl⟩
      rw [MHDFA.padHeads_step] at hs
      cases hs0 : M.step w c with
      | none => exact ⟨t, c.1, c.2, hr0, hs0, ha⟩
      | some c' => rw [hs0] at hs; cases hs
  · rintro ⟨t, s, p, hr, hs, ha⟩
    refine ⟨t, s, padPos p, ?_, ?_, ha⟩
    · rw [MHDFA.padHeads_run, hr]; rfl
    · rw [MHDFA.padHeads_step, hs]; rfl

/-! #### Computability of `univInput` and `build1DiDFA2` -/

noncomputable instance instPrimcodablePartrecΓ' : Primcodable PartrecToTM2.Γ' :=
  Primcodable.ofEquiv (Fin (Fintype.card PartrecToTM2.Γ')) (Fintype.equivFin PartrecToTM2.Γ')

noncomputable instance instPrimcodableUnivΓ : Primcodable UnivΓ :=
  Primcodable.ofEquiv (Fin (Fintype.card UnivΓ)) (Fintype.equivFin UnivΓ)

private theorem trNat_eq_step (n : ℕ) :
    PartrecToTM2.trNat n =
      if n = 0 then []
      else (if n % 2 = 0 then PartrecToTM2.Γ'.bit0 else PartrecToTM2.Γ'.bit1) ::
        PartrecToTM2.trNat (n / 2) := by
  have hgeneral : ∀ p : PosNum,
      PartrecToTM2.trPosNum p =
        (if (p : ℕ) % 2 = 0 then PartrecToTM2.Γ'.bit0 else PartrecToTM2.Γ'.bit1) ::
          PartrecToTM2.trNat ((p : ℕ) / 2) := by
    intro p
    induction p with
    | one => rfl
    | bit0 q _ =>
      have hcast : ((PosNum.bit0 q : PosNum) : ℕ) = 2 * (q : ℕ) := by
        simp [PosNum.cast_bit0, two_mul]
      have hmod : (2 * (q : ℕ)) % 2 = 0 := by omega
      have hdiv : (2 * (q : ℕ)) / 2 = (q : ℕ) := by omega
      rw [hcast, hmod, hdiv]
      simp only [↓reduceIte]
      have hnum : (↑(q : ℕ) : Num) = Num.pos q := by simp
      show PartrecToTM2.Γ'.bit0 :: PartrecToTM2.trPosNum q =
        PartrecToTM2.Γ'.bit0 :: PartrecToTM2.trNum ↑(q : ℕ)
      rw [hnum]; rfl
    | bit1 q _ =>
      have hcast : ((PosNum.bit1 q : PosNum) : ℕ) = 2 * (q : ℕ) + 1 := by
        simp [PosNum.cast_bit1, two_mul]
      have hmod : (2 * (q : ℕ) + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * (q : ℕ) + 1) / 2 = (q : ℕ) := by omega
      rw [hcast, if_neg hmod, hdiv]
      have hnum : (↑(q : ℕ) : Num) = Num.pos q := by simp
      show PartrecToTM2.Γ'.bit1 :: PartrecToTM2.trPosNum q =
        PartrecToTM2.Γ'.bit1 :: PartrecToTM2.trNum ↑(q : ℕ)
      rw [hnum]; rfl
  cases hnum : (n : Num) with
  | zero =>
    have hn0 : n = 0 := by simpa [hnum] using (Num.of_natCast (α := ℕ) n).symm
    subst hn0; rfl
  | pos p =>
    have hpn : (p : ℕ) = n := by simpa [hnum, Num.cast_pos] using (Num.of_natCast (α := ℕ) n)
    have hne : n ≠ 0 := by rw [← hpn]; exact (PosNum.cast_pos p).ne'
    unfold PartrecToTM2.trNat
    rw [hnum]
    change PartrecToTM2.trPosNum p = _
    rw [if_neg hne, ← hpn]
    exact hgeneral p

theorem primrec_trNat : Primrec PartrecToTM2.trNat := by
  let g : Unit → List (List PartrecToTM2.Γ') → Option (List PartrecToTM2.Γ') := fun _ L =>
    let n := L.length
    if n = 0 then some []
    else some ((if n % 2 = 0 then PartrecToTM2.Γ'.bit0 else PartrecToTM2.Γ'.bit1) ::
      (L[n / 2]?).getD [])
  have hg : Primrec₂ g := by
    have hlen : Primrec (fun p : Unit × List (List PartrecToTM2.Γ') => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hzero : PrimrecPred (fun p : Unit × List (List PartrecToTM2.Γ') => p.2.length = 0) :=
      Primrec.eq.comp hlen (Primrec.const 0)
    have hmod : PrimrecPred (fun p : Unit × List (List PartrecToTM2.Γ') => p.2.length % 2 = 0) :=
      Primrec.eq.comp (Primrec.nat_mod.comp hlen (Primrec.const 2)) (Primrec.const 0)
    have hbit : Primrec (fun p : Unit × List (List PartrecToTM2.Γ') =>
        if p.2.length % 2 = 0 then PartrecToTM2.Γ'.bit0 else PartrecToTM2.Γ'.bit1) :=
      Primrec.ite hmod (Primrec.const PartrecToTM2.Γ'.bit0) (Primrec.const PartrecToTM2.Γ'.bit1)
    have hdiv : Primrec (fun p : Unit × List (List PartrecToTM2.Γ') => p.2.length / 2) :=
      Primrec.nat_div.comp hlen (Primrec.const 2)
    have hprev : Primrec (fun p : Unit × List (List PartrecToTM2.Γ') => (p.2[p.2.length / 2]?).getD []) :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hdiv) (Primrec.const [])
    have hcons : Primrec (fun p : Unit × List (List PartrecToTM2.Γ') =>
        some ((if p.2.length % 2 = 0 then PartrecToTM2.Γ'.bit0 else PartrecToTM2.Γ'.bit1) ::
          (p.2[p.2.length / 2]?).getD [])) :=
      Primrec.option_some.comp (Primrec.list_cons.comp hbit hprev)
    exact Primrec.ite hzero (Primrec.const (some [])) hcons
  have hrec := Primrec.nat_strong_rec (fun (_ : Unit) n => PartrecToTM2.trNat n) hg (by
    intro _ n
    dsimp only [g]
    simp only [List.length_map, List.length_range]
    by_cases hn : n = 0
    · subst hn; simp [trNat_eq_step]
    · simp only [hn, ↓reduceIte,
        List.getElem?_eq_getElem (show n / 2 < (List.map PartrecToTM2.trNat (List.range n)).length by
          simp; omega),
        List.getElem_map, List.getElem_range, Option.getD_some]
      rw [trNat_eq_step n]; simp [hn])
  exact hrec.comp (Primrec.const ()) Primrec.id

private def mkUnivMainSym (a : PartrecToTM2.Γ') : UnivΓ :=
  (false, Function.update (fun _ : PartrecToTM2.K' => none) PartrecToTM2.K'.main (some a))

private def markUnivSym (u : UnivΓ) : UnivΓ :=
  (true, u.2)

theorem primrec_univInput : Primrec univInput := by
  have htrList : Primrec (fun e : ℕ => PartrecToTM2.trList [e]) := by
    have hEq : (fun e : ℕ => PartrecToTM2.trList [e]) =
        fun e : ℕ => PartrecToTM2.trNat e ++ [PartrecToTM2.Γ'.cons] := by
      funext e; rfl
    rw [hEq]
    exact Primrec.list_append.comp primrec_trNat (Primrec.const [PartrecToTM2.Γ'.cons])
  have hmapSym : Primrec mkUnivMainSym := by
    have hf := primrec_of_fin (fun i : Fin (Fintype.card PartrecToTM2.Γ') =>
      mkUnivMainSym ((Fintype.equivFin PartrecToTM2.Γ').symm i))
    have he : Primrec (Fintype.equivFin PartrecToTM2.Γ') :=
      @Primrec.of_equiv _ inferInstance _ (Fintype.equivFin PartrecToTM2.Γ')
    exact Primrec.of_eq (hf.comp he) (fun a => by simp)
  have hmark : Primrec markUnivSym := by
    have hf := primrec_of_fin (fun i : Fin (Fintype.card UnivΓ) =>
      markUnivSym ((Fintype.equivFin UnivΓ).symm i))
    have he : Primrec (Fintype.equivFin UnivΓ) :=
      @Primrec.of_equiv _ inferInstance _ (Fintype.equivFin UnivΓ)
    exact Primrec.of_eq (hf.comp he) (fun u => by simp)
  have hL' : Primrec (fun e : ℕ => (PartrecToTM2.trList [e]).reverse.map mkUnivMainSym) :=
    Primrec.list_map (Primrec.list_reverse.comp htrList) (hmapSym.comp Primrec.snd)
  have hhead : Primrec (fun e : ℕ => ((PartrecToTM2.trList [e]).reverse.map mkUnivMainSym).headI) := by
    have hget : Primrec (fun e : ℕ =>
        (((PartrecToTM2.trList [e]).reverse.map mkUnivMainSym).head?).getD default) :=
      Primrec.option_getD.comp (Primrec.list_head?.comp hL') (Primrec.const default)
    exact Primrec.of_eq hget (fun e => by
      cases h : ((PartrecToTM2.trList [e]).reverse.map mkUnivMainSym) <;> rfl)
  have htail : Primrec (fun e : ℕ => ((PartrecToTM2.trList [e]).reverse.map mkUnivMainSym).tail) :=
    Primrec.list_tail.comp hL'
  have hres := Primrec.list_cons.comp (hmark.comp hhead) htail
  exact Primrec.of_eq hres (fun e => by rfl)

/-- Finite key capturing all information needed by `stepLogic M inp b st t1 t2` independently of
    `|inp|` and `st`, enabling a 1-step `primrec_of_fin` computability proof for `build1DiDFA2`. -/
private def stKind (len st : ℕ) : Fin 5 :=
  if st = 0 then ⟨0, by decide⟩
  else if st + 1 < len then ⟨1, by decide⟩
  else if st < len then ⟨2, by decide⟩
  else if st = len + 1 then ⟨3, by decide⟩
  else ⟨4, by decide⟩

private def initStepKey {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (sk : Fin 5) (leOne : Bool) (hd atSt : Γ) (c : Cell Γ Λ) : Bool × Fin 4 :=
  if sk.val = 0 then
    if c = (none, default) then (true, ⟨0, by decide⟩)
    else if c = (some default, hd) then
      (true, if leOne then ⟨3, by decide⟩ else ⟨1, by decide⟩)
    else (false, ⟨0, by decide⟩)
  else if sk.val = 1 then
    if c = (none, atSt) then (true, ⟨2, by decide⟩)
    else (false, ⟨0, by decide⟩)
  else if sk.val = 2 then
    if c = (none, atSt) then (true, ⟨3, by decide⟩)
    else (false, ⟨0, by decide⟩)
  else if sk.val = 3 then
    if c = (none, default) then (true, ⟨3, by decide⟩)
    else (false, ⟨0, by decide⟩)
  else (false, ⟨0, by decide⟩)

private def decodeStKind (len st : ℕ) (k : Fin 4) : ℕ :=
  match k.val with
  | 0 => 0
  | 1 => 1
  | 2 => st + 1
  | _ => len + 1

private theorem initStep_eq_key {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (inp : List Γ) (st : ℕ) (c : Cell Γ Λ) :
    let r := initStepKey (stKind inp.length st) (decide (inp.length ≤ 1))
      (inp.headD default) ((inp[st]?).getD default) c
    initStep inp st c = (r.1, decodeStKind inp.length st r.2) := by
  have hhead : inp.headD default = inp.head?.getD default := by cases inp <;> rfl
  unfold initStep initStepKey stKind decodeStKind
  by_cases h0 : st = 0
  · simp only [h0, ↓reduceIte]
    by_cases hc0 : c = (none, default)
    · simp [hc0]
    · by_cases hc1 : c = (some default, inp.headD default)
      · by_cases hle : inp.length ≤ 1 <;> simp [hc0, hc1, hle]
      · rw [hhead] at hc1; simp [hc0, hc1]
  · by_cases h1 : st + 1 < inp.length
    · have hlt : st < inp.length := by omega
      simp only [h0, h1, hlt, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide]
      by_cases hc : c = (none, (inp[st]?).getD default) <;> simp [hc]
    · by_cases h2 : st < inp.length
      · simp only [h0, h1, h2, ↓reduceIte, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide]
        by_cases hc : c = (none, (inp[st]?).getD default) <;> simp [hc]
      · by_cases h3 : st = inp.length + 1
        · subst h3
          have h0' : inp.length + 1 ≠ 0 := by omega
          have h1' : ¬ (inp.length + 1 + 1 < inp.length) := by omega
          have h2' : ¬ (inp.length + 1 < inp.length) := by omega
          simp only [h0', h1', h2', ↓reduceIte, show (3 : ℕ) ≠ 0 by decide,
            show (3 : ℕ) ≠ 1 by decide, show (3 : ℕ) ≠ 2 by decide]
          by_cases hc : c = (none, default) <;> simp [hc]
        · simp [h0, h1, h2, h3]

private def stepBodyKey {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (b : BaseState Γ Λ) (sk : Fin 5) (leOne : Bool) (hd atSt : Γ)
    (t1 t2 : TapeSym (EncSym Γ Λ)) : BaseState Γ Λ × Fin 4 :=
  let ph' := nextPhase b.phase
  if !b.ok then
    (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, ⟨0, by decide⟩)
  else if b.phase.val = 0 then
    match t1, t2 with
    | .sym .pad, .sym .pad => (⟨ph', true, ⟨0, by omega⟩, none, false⟩, ⟨0, by decide⟩)
    | _, _ => (⟨ph', false, ⟨0, by omega⟩, none, false⟩, ⟨0, by decide⟩)
  else
    match t1, t2 with
    | .sym .pad, .sym .pad =>
      if b.mode.val = 0 then (⟨ph', true, ⟨0, by omega⟩, none, false⟩, ⟨0, by decide⟩)
      else (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, ⟨0, by decide⟩)
    | .sym .pad, .sym (.cfg s2) =>
      if b.mode.val = 0 then
        let r := initStepKey ⟨0, by decide⟩ leOne hd hd s2.mid
        let ok' := s2.left.isNone && !s2.cellCol && !s2.cfgCol && r.1
        (⟨ph', ok', ⟨1, by omega⟩, some s2, false⟩, if ok' then r.2 else ⟨0, by decide⟩)
      else if b.mode.val = 1 then
        match b.last2 with
        | some prev =>
          let r := initStepKey sk leOne hd atSt s2.mid
          let ok' := !s2.cfgCol && (s2.cellCol == !prev.cellCol) &&
            (prev.right == some s2.mid) && (s2.left == some prev.mid) && r.1
          (⟨ph', ok', ⟨1, by omega⟩, some s2, false⟩, if ok' then r.2 else ⟨0, by decide⟩)
        | none => (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, ⟨0, by decide⟩)
      else (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, ⟨0, by decide⟩)
    | .sym (.cfg s1), .sym (.cfg s2) =>
      if b.mode.val = 1 then
        match b.last2 with
        | some prev =>
          let ok' := (sk.val == 3) && prev.right.isNone && s2.left.isNone &&
            !s2.cellCol && (s2.cfgCol == !prev.cfgCol) && alignOk M s1 s2
          (⟨ph', ok', ⟨2, by omega⟩, some s2, isHaltingCell M s2.mid⟩, ⟨0, by decide⟩)
        | none => (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, ⟨0, by decide⟩)
      else if b.mode.val = 2 then
        match b.last2 with
        | some prev =>
          let h2 := head2Step M b.sawHalt prev s2
          let ok' := h2.1 && alignOk M s1 s2
          (⟨ph', ok', ⟨2, by omega⟩, some s2, h2.2⟩, ⟨0, by decide⟩)
        | none => (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, ⟨0, by decide⟩)
      else (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, ⟨0, by decide⟩)
    | _, _ => (⟨ph', false, b.mode, b.last2, b.sawHalt⟩, ⟨0, by decide⟩)

private theorem stepBody_eq_key {Γ Λ : Type} [DecidableEq Γ] [Inhabited Γ] [DecidableEq Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) (inp : List Γ) (b : BaseState Γ Λ) (st : ℕ)
    (t1 t2 : TapeSym (EncSym Γ Λ)) :
    let r := stepBodyKey M b (stKind inp.length st) (decide (inp.length ≤ 1)) (inp.headD default)
      ((inp[st]?).getD default) t1 t2
    stepBody M inp b st t1 t2 = (r.1, decodeStKind inp.length st r.2) := by
  have h0_eq : ∀ c : Cell Γ Λ, initStep inp 0 c =
      ((initStepKey ⟨0, by decide⟩ (decide (inp.length ≤ 1)) (inp.headD default) (inp.headD default) c).1,
       decodeStKind inp.length st
         (initStepKey ⟨0, by decide⟩ (decide (inp.length ≤ 1)) (inp.headD default) (inp.headD default) c).2) := by
    intro c
    have hhead : inp.headD default = inp.head?.getD default := by cases inp <;> rfl
    unfold initStep initStepKey decodeStKind
    simp only [↓reduceIte]
    by_cases hc0 : c = (none, default)
    · simp [hc0]
    · by_cases hc1 : c = (some default, inp.headD default)
      · by_cases hle : inp.length ≤ 1 <;> simp [hc0, hc1, hle]
      · rw [hhead] at hc1; simp [hc0, hc1]
  have hst_eq : ∀ c : Cell Γ Λ, initStep inp st c =
      ((initStepKey (stKind inp.length st) (decide (inp.length ≤ 1)) (inp.headD default)
          ((inp[st]?).getD default) c).1,
       decodeStKind inp.length st
         (initStepKey (stKind inp.length st) (decide (inp.length ≤ 1)) (inp.headD default)
           ((inp[st]?).getD default) c).2) :=
    initStep_eq_key inp st
  have hsk3 : ((stKind inp.length st).val == 3) = (st == inp.length + 1) := by
    unfold stKind
    by_cases h0 : st = 0
    · simp [h0]
    · by_cases h1 : st + 1 < inp.length
      · simp [h0, h1, show st ≠ inp.length + 1 by omega]
      · by_cases h2 : st < inp.length
        · simp [h0, h1, h2, show st ≠ inp.length + 1 by omega]
        · by_cases h3 : st = inp.length + 1
          · subst h3
            simp [show inp.length + 1 ≠ 0 by omega, show ¬(inp.length + 1 + 1 < inp.length) by omega,
              show ¬(inp.length + 1 < inp.length) by omega]
          · simp [h0, h1, h2, h3]
  unfold stepBody stepBodyKey
  dsimp only
  cases hok : b.ok with
  | false => simp [decodeStKind]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hph : b.phase.val = 0
    · simp only [hph, ↓reduceIte]
      cases t1 with
      | sym a1 => cases t2 with
        | sym a2 => cases a1 <;> cases a2 <;> rfl
        | _ => cases a1 <;> rfl
      | _ => rfl
    · simp only [hph, ↓reduceIte]
      cases t1 with
      | sym a1 => cases t2 with
        | sym a2 =>
          cases a1 with
          | pad =>
            cases a2 with
            | pad => by_cases hm : b.mode.val = 0 <;> simp [hm, decodeStKind]
            | cfg s2 =>
              by_cases hm0 : b.mode.val = 0
              · simp only [hm0, ↓reduceIte]
                rw [h0_eq s2.mid]
                dsimp only
                split_ifs <;> simp [decodeStKind]
              · by_cases hm1 : b.mode.val = 1
                · simp only [hm0, ↓reduceIte]
                  simp only [hm1, ↓reduceIte]
                  cases b.last2 with
                  | none => rfl
                  | some prev =>
                    rw [hst_eq s2.mid]
                    dsimp only
                    split_ifs <;> simp [decodeStKind]
                · simp [hm0, hm1, decodeStKind]
          | cfg s1 =>
            cases a2 with
            | pad => rfl
            | cfg s2 =>
              by_cases hm1 : b.mode.val = 1
              · simp only [hm1, ↓reduceIte]
                cases b.last2 with
                | none => rfl
                | some prev => simp [hsk3, decodeStKind]
              · by_cases hm2 : b.mode.val = 2
                · simp only [hm1, ↓reduceIte]
                  simp only [hm2, ↓reduceIte]
                  cases b.last2 <;> rfl
                · simp [hm1, hm2, decodeStKind]
        | _ => cases a1 <;> rfl
      | _ => rfl

/-- `build1DiDFA2 M` is primitive recursive in the input tape `inp : List Γ`! -/
theorem primrec_build1DiDFA2 {Γ Λ : Type}
    [Fintype Γ] [DecidableEq Γ] [Inhabited Γ] [Primcodable Γ]
    [Fintype Λ] [DecidableEq Λ] [Inhabited Λ]
    (M : TM0.Machine Γ Λ) :
    Primrec (build1DiDFA2 M) := by
  let eB := Fintype.equivFin (BaseState Γ Λ)
  let B := Fintype.card (BaseState Γ Λ)
  let eT := MHDFA.symTupleEquiv (EncSym Γ Λ) 2
  let T := Fintype.card (Fin 2 → TapeSym (EncSym Γ Λ))
  let eΓ := Fintype.equivFin Γ
  let G := Fintype.card Γ
  have hBpos : 0 < B := card_base_pos
  have hGpos : 0 < G := Fintype.card_pos_iff.mpr ⟨default⟩
  have hs : Primrec (MHDFA.equivTuple (EncSym Γ Λ) 2).symm :=
    @Primrec.of_equiv_symm _ inferInstance _ (MHDFA.equivTuple (EncSym Γ Λ) 2)
  have hlen : Primrec (fun inp : List Γ => inp.length) := Primrec.list_length
  have hN : Primrec (fun inp : List Γ => B * (inp.length + 2)) :=
    Primrec.nat_mul.comp (Primrec.const B) (Primrec.nat_add.comp hlen (Primrec.const 2))
  -- 1. `accept` table: periodic lookup in a constant `List Bool` of length `B`.
  let accTable : List Bool := (List.range B).map fun i =>
    if h : i < B then baseAccept (eB.symm ⟨i, h⟩) else false
  have hacc : Primrec (fun inp : List Γ => (build1DiDFA2 M inp).accept) := by
    have hp : Primrec (fun inp : List Γ =>
        (List.range (B * (inp.length + 2))).map fun s => (accTable[s % B]?).getD false) := by
      refine Primrec.list_map (Primrec.list_range.comp hN) ?_
      exact Primrec.option_getD.comp
        (Primrec.list_getElem?.comp (Primrec.const accTable)
          (Primrec.nat_mod.comp Primrec.snd (Primrec.const B)))
        (Primrec.const false)
    refine Primrec.of_eq hp (fun inp => ?_)
    unfold build1DiDFA2
    dsimp only
    apply List.map_congr_left
    intro s _
    have hmod : s % B < B := Nat.mod_lt s hBpos
    have hlt : s % B < accTable.length := by simp [accTable, hmod]
    simp [accTable, List.getElem?_eq_getElem hlt, hmod, B, eB]
  -- 2. `trans` table: single finite lookup table over `Fin B × Fin T × Fin 5 × Bool × Fin G × Fin G`!
  let Key := Fin B × Fin T × Fin 5 × Bool × Fin G × Fin G
  let eK := Fintype.equivFin Key
  let tableFun : Fin (Fintype.card Key) → Option (ℕ × Fin 4 × List MoveDir) := fun kIdx =>
    let (bIdx, tIdx, sk, leOne, hdIdx, atIdx) := eK.symm kIdx
    let b := eB.symm bIdx
    let syms := eT.symm tIdx
    match syms 0, syms 1 with
    | .rightEnd, _ => none
    | _, .rightEnd => none
    | t1, t2 =>
      let r := stepBodyKey M b sk leOne (eΓ.symm hdIdx) (eΓ.symm atIdx) t1 t2
      let dirs := phaseDirs b.phase
      some ((eB r.1).val, r.2, [dirs.1, dirs.2])
  let tableList : List (Option (ℕ × Fin 4 × List MoveDir)) := List.ofFn tableFun
  -- Encode a 6-tuple `(bVal, tVal, skVal, leOne, hdVal, atVal)` to `ℕ` index into `tableList`.
  let KCard := Fintype.card Key
  have hkeyIdx : Primrec (fun p : (List Γ × ℕ) × ℕ =>
      let inp := p.1.1
      let s := p.1.2
      let tIdx := p.2
      let bVal := s % B
      let st := s / B
      let skVal := (stKind inp.length st).val
      let leOne := decide (inp.length ≤ 1)
      let hdVal := (eΓ (inp.headD default)).val
      let atVal := (eΓ ((inp[st]?).getD default)).val
      if hB : bVal < B then
        if hT : tIdx < T then
          if hS : skVal < 5 then
            if hH : hdVal < G then
              if hA : atVal < G then
                (eK (⟨bVal, hB⟩, ⟨tIdx, hT⟩, ⟨skVal, hS⟩, leOne, ⟨hdVal, hH⟩, ⟨atVal, hA⟩)).val
              else 0
            else 0
          else 0
        else 0
      else 0) := by
    have heK_prim : Primrec (fun k : Key => (eK k).val) := by
      let Mmax := (Finset.univ.image (Encodable.encode (α := Key))).sup id + 1
      let lut : List ℕ := (List.range Mmax).map fun code =>
        match Encodable.decode (α := Key) code with
        | some k => (eK k).val
        | none => 0
      have hlut : Primrec (fun k : Key => (lut[Encodable.encode k]?).getD 0) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.const lut) Primrec.encode)
          (Primrec.const 0)
      refine Primrec.of_eq hlut (fun k => ?_)
      have hlt : Encodable.encode k < Mmax := by
        have hle : Encodable.encode k ≤ (Finset.univ.image (Encodable.encode (α := Key))).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ k))
        omega
      simp [lut, List.getElem?_eq_getElem (show Encodable.encode k < lut.length by simp [lut, hlt]), hlt]
    have hΓ_val : Primrec (fun g : Γ => (eΓ g).val) := by
      let Mmax := (Finset.univ.image (Encodable.encode (α := Γ))).sup id + 1
      let lut : List ℕ := (List.range Mmax).map fun code =>
        match Encodable.decode (α := Γ) code with
        | some g => (eΓ g).val
        | none => 0
      have hlut : Primrec (fun g : Γ => (lut[Encodable.encode g]?).getD 0) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.const lut) Primrec.encode)
          (Primrec.const 0)
      refine Primrec.of_eq hlut (fun g => ?_)
      have hlt : Encodable.encode g < Mmax := by
        have hle : Encodable.encode g ≤ (Finset.univ.image (Encodable.encode (α := Γ))).sup id :=
          Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ g))
        omega
      simp [lut, List.getElem?_eq_getElem (show Encodable.encode g < lut.length by simp [lut, hlt]), hlt]
    have hmkFin : ∀ {n : ℕ} (hn : 0 < n), Primrec (fun m : ℕ => if h : m < n then (⟨m, h⟩ : Fin n) else ⟨0, hn⟩) := by
      intro n hn
      let finLut : List (Fin n) := List.ofFn (fun i : Fin n => i)
      have hlut : Primrec (fun m : ℕ => (finLut[m]?).getD (⟨0, hn⟩ : Fin n)) :=
        Primrec.option_getD.comp
          (Primrec.list_getElem?.comp (Primrec.const finLut) Primrec.id)
          (Primrec.const (⟨0, hn⟩ : Fin n))
      refine Primrec.of_eq hlut (fun m => ?_)
      by_cases h : m < n
      · have hlt : m < finLut.length := by simpa [finLut] using h
        simp only [h, ↓reduceDIte, List.getElem?_eq_getElem hlt, Option.getD_some, finLut, List.getElem_ofFn]
      · have hle : finLut.length ≤ m := by simpa [finLut] using Nat.le_of_not_lt h
        simp only [h, ↓reduceDIte, List.getElem?_eq_none hle, Option.getD_none]
    have hTpos : 0 < T := Fintype.card_pos_iff.mpr ⟨fun _ => .leftEnd⟩
    have hinp : Primrec (fun p : (List Γ × ℕ) × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
    have hsP : Primrec (fun p : (List Γ × ℕ) × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
    have htP : Primrec (fun p : (List Γ × ℕ) × ℕ => p.2) := Primrec.snd
    have hstP : Primrec (fun p : (List Γ × ℕ) × ℕ => p.1.2 / B) :=
      Primrec.nat_div.comp hsP (Primrec.const B)
    have hlenP : Primrec (fun p : (List Γ × ℕ) × ℕ => p.1.1.length) := hlen.comp hinp
    have hbFin : Primrec (fun p : (List Γ × ℕ) × ℕ =>
        let m := p.1.2 % B; if h : m < B then (⟨m, h⟩ : Fin B) else ⟨0, hBpos⟩) :=
      (hmkFin hBpos).comp (Primrec.nat_mod.comp hsP (Primrec.const B))
    have htFin : Primrec (fun p : (List Γ × ℕ) × ℕ =>
        if h : p.2 < T then (⟨p.2, h⟩ : Fin T) else ⟨0, hTpos⟩) :=
      (hmkFin hTpos).comp htP
    have hskVal : Primrec (fun p : (List Γ × ℕ) × ℕ => (stKind p.1.1.length (p.1.2 / B)).val) := by
      have h0 : PrimrecPred (fun p : (List Γ × ℕ) × ℕ => p.1.2 / B = 0) :=
        Primrec.eq.comp hstP (Primrec.const 0)
      have h1 : PrimrecPred (fun p : (List Γ × ℕ) × ℕ => p.1.2 / B + 1 < p.1.1.length) :=
        Primrec.nat_lt.comp (Primrec.nat_add.comp hstP (Primrec.const 1)) hlenP
      have h2 : PrimrecPred (fun p : (List Γ × ℕ) × ℕ => p.1.2 / B < p.1.1.length) :=
        Primrec.nat_lt.comp hstP hlenP
      have h3 : PrimrecPred (fun p : (List Γ × ℕ) × ℕ => p.1.2 / B = p.1.1.length + 1) :=
        Primrec.eq.comp hstP (Primrec.nat_add.comp hlenP (Primrec.const 1))
      have hp := Primrec.ite h0 (Primrec.const 0)
        (Primrec.ite h1 (Primrec.const 1)
          (Primrec.ite h2 (Primrec.const 2)
            (Primrec.ite h3 (Primrec.const 3) (Primrec.const 4))))
      exact Primrec.of_eq hp (fun p => by unfold stKind; split_ifs <;> rfl)
    have hskFin : Primrec (fun p : (List Γ × ℕ) × ℕ =>
        let m := (stKind p.1.1.length (p.1.2 / B)).val
        if h : m < 5 then (⟨m, h⟩ : Fin 5) else ⟨0, by decide⟩) :=
      (hmkFin (by decide)).comp hskVal
    have hleOne : Primrec (fun p : (List Γ × ℕ) × ℕ => decide (p.1.1.length ≤ 1)) := by
      have hp := Primrec.ite (Primrec.nat_le.comp hlenP (Primrec.const 1))
        (Primrec.const true) (Primrec.const false)
      exact Primrec.of_eq hp (fun p => by
        by_cases h : p.1.1.length ≤ 1 <;> simp [h])
    have hhd : Primrec (fun p : (List Γ × ℕ) × ℕ => p.1.1.headD default) := by
      have hp := Primrec.option_getD.comp (Primrec.list_head?.comp hinp) (Primrec.const default)
      exact Primrec.of_eq hp (fun p => by cases p.1.1 <;> rfl)
    have hhdFin : Primrec (fun p : (List Γ × ℕ) × ℕ =>
        let m := (eΓ (p.1.1.headD default)).val
        if h : m < G then (⟨m, h⟩ : Fin G) else ⟨0, hGpos⟩) :=
      (hmkFin hGpos).comp (hΓ_val.comp hhd)
    have hat : Primrec (fun p : (List Γ × ℕ) × ℕ => (p.1.1[p.1.2 / B]?).getD default) :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp hinp hstP)
        (Primrec.const default)
    have hatFin : Primrec (fun p : (List Γ × ℕ) × ℕ =>
        let m := (eΓ ((p.1.1[p.1.2 / B]?).getD default)).val
        if h : m < G then (⟨m, h⟩ : Fin G) else ⟨0, hGpos⟩) :=
      (hmkFin hGpos).comp (hΓ_val.comp hat)
    have htuple : Primrec (fun p : (List Γ × ℕ) × ℕ =>
        ((let m := p.1.2 % B; if h : m < B then (⟨m, h⟩ : Fin B) else ⟨0, hBpos⟩),
         (if h : p.2 < T then (⟨p.2, h⟩ : Fin T) else ⟨0, hTpos⟩),
         (let m := (stKind p.1.1.length (p.1.2 / B)).val
          if h : m < 5 then (⟨m, h⟩ : Fin 5) else ⟨0, by decide⟩),
         decide (p.1.1.length ≤ 1),
         (let m := (eΓ (p.1.1.headD default)).val
          if h : m < G then (⟨m, h⟩ : Fin G) else ⟨0, hGpos⟩),
         (let m := (eΓ ((p.1.1[p.1.2 / B]?).getD default)).val
          if h : m < G then (⟨m, h⟩ : Fin G) else ⟨0, hGpos⟩))) :=
      Primrec.pair hbFin (Primrec.pair htFin (Primrec.pair hskFin
        (Primrec.pair hleOne (Primrec.pair hhdFin hatFin))))
    have hcomp := Primrec.ite (Primrec.nat_lt.comp htP (Primrec.const T))
      (heK_prim.comp htuple) (Primrec.const 0)
    refine Primrec.of_eq hcomp (fun p => ?_)
    have hB : p.1.2 % B < B := Nat.mod_lt _ hBpos
    have hS : (stKind p.1.1.length (p.1.2 / B)).val < 5 := (stKind _ _).isLt
    have hH : (eΓ (p.1.1.headD default)).val < G := (eΓ _).isLt
    have hA : (eΓ ((p.1.1[p.1.2 / B]?).getD default)).val < G := (eΓ _).isLt
    by_cases hT : p.2 < T
    · simp only [hB, hT, hS, hH, hA, ↓reduceDIte, ↓reduceIte, Fin.eta]
    · simp only [hB, hT, hS, hH, hA, ↓reduceDIte, ↓reduceIte]
  have hcell : Primrec (fun p : (List Γ × ℕ) × ℕ =>
      if p.2 < T then
        ((tableList[
          if hB : p.1.2 % B < B then
            if hT' : p.2 < T then
              if hS : (stKind p.1.1.length (p.1.2 / B)).val < 5 then
                if hH : (eΓ (p.1.1.headD default)).val < G then
                  if hA : (eΓ ((p.1.1[p.1.2 / B]?).getD default)).val < G then
                    (eK (⟨p.1.2 % B, hB⟩, ⟨p.2, hT'⟩,
                      ⟨(stKind p.1.1.length (p.1.2 / B)).val, hS⟩,
                      decide (p.1.1.length ≤ 1),
                      ⟨(eΓ (p.1.1.headD default)).val, hH⟩,
                      ⟨(eΓ ((p.1.1[p.1.2 / B]?).getD default)).val, hA⟩)).val
                  else 0
                else 0
              else 0
            else 0
          else 0]?).join).map fun q =>
            (q.1 + B * decodeStKind p.1.1.length (p.1.2 / B) q.2.1, q.2.2)
      else none) := by
    have hlookup : Primrec (fun p : (List Γ × ℕ) × ℕ => (tableList[
        if hB : p.1.2 % B < B then
          if hT' : p.2 < T then
            if hS : (stKind p.1.1.length (p.1.2 / B)).val < 5 then
              if hH : (eΓ (p.1.1.headD default)).val < G then
                if hA : (eΓ ((p.1.1[p.1.2 / B]?).getD default)).val < G then
                  (eK (⟨p.1.2 % B, hB⟩, ⟨p.2, hT'⟩,
                    ⟨(stKind p.1.1.length (p.1.2 / B)).val, hS⟩,
                    decide (p.1.1.length ≤ 1),
                    ⟨(eΓ (p.1.1.headD default)).val, hH⟩,
                    ⟨(eΓ ((p.1.1[p.1.2 / B]?).getD default)).val, hA⟩)).val
                else 0
              else 0
            else 0
          else 0
        else 0]?).join) := by
      have hget := Primrec.list_getElem?.comp (Primrec.const tableList) hkeyIdx
      have hsnd2 : Primrec₂ (fun (_ : (List Γ × ℕ) × ℕ) (x : Option (ℕ × Fin 4 × List MoveDir)) => x) :=
        Primrec.snd
      have hbind := Primrec.option_bind hget hsnd2
      exact Primrec.of_eq hbind (fun p => by cases (tableList[(_ : ℕ)]?) <;> rfl)
    have hdec : Primrec (fun z : ((List Γ × ℕ) × ℕ) × (ℕ × Fin 4 × List MoveDir) =>
        decodeStKind z.1.1.1.length (z.1.1.2 / B) z.2.2.1) := by
      have hkval : Primrec (fun z : ((List Γ × ℕ) × ℕ) × (ℕ × Fin 4 × List MoveDir) => z.2.2.1.val) := by
        have h1 : Primrec (fun i : Fin 4 => i.val) := by
          have : (fun i : Fin 4 => i.val) = Encodable.encode := funext fun _ => rfl
          rw [this]; exact Primrec.encode
        exact h1.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      have hlenZ : Primrec (fun z : ((List Γ × ℕ) × ℕ) × (ℕ × Fin 4 × List MoveDir) => z.1.1.1.length) :=
        hlen.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      have hstZ : Primrec (fun z : ((List Γ × ℕ) × ℕ) × (ℕ × Fin 4 × List MoveDir) => z.1.1.2 / B) :=
        Primrec.nat_div.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.const B)
      have hp :=
        Primrec.ite (Primrec.eq.comp hkval (Primrec.const 0)) (Primrec.const 0)
        (Primrec.ite (Primrec.eq.comp hkval (Primrec.const 1)) (Primrec.const 1)
        (Primrec.ite (Primrec.eq.comp hkval (Primrec.const 2))
          (Primrec.nat_add.comp hstZ (Primrec.const 1))
          (Primrec.nat_add.comp hlenZ (Primrec.const 1))))
      exact Primrec.of_eq hp (fun z => by
        unfold decodeStKind
        rcases z with ⟨⟨⟨inp, s⟩, t⟩, ⟨a, ⟨k, hk⟩, ds⟩⟩
        rcases k with _ | _ | _ | _ | k
        · rfl
        · rfl
        · rfl
        · rfl
        · omega)
    have hmapFn : Primrec₂ (fun (p : (List Γ × ℕ) × ℕ) (q : ℕ × Fin 4 × List MoveDir) =>
        (q.1 + B * decodeStKind p.1.1.length (p.1.2 / B) q.2.1, q.2.2)) :=
      Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.nat_mul.comp (Primrec.const B) hdec))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hmap := Primrec.option_map hlookup hmapFn
    exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.const T)) hmap (Primrec.const none)
  have htr : Primrec (fun inp : List Γ => (build1DiDFA2 M inp).trans) := by
    have hp : Primrec (fun inp : List Γ =>
        (List.range (B * (inp.length + 2))).map fun s =>
          (List.range T).map fun tIdx =>
            if tIdx < T then
              ((tableList[
                if hB : s % B < B then
                  if hT' : tIdx < T then
                    if hS : (stKind inp.length (s / B)).val < 5 then
                      if hH : (eΓ (inp.headD default)).val < G then
                        if hA : (eΓ ((inp[s / B]?).getD default)).val < G then
                          (eK (⟨s % B, hB⟩, ⟨tIdx, hT'⟩,
                            ⟨(stKind inp.length (s / B)).val, hS⟩,
                            decide (inp.length ≤ 1),
                            ⟨(eΓ (inp.headD default)).val, hH⟩,
                            ⟨(eΓ ((inp[s / B]?).getD default)).val, hA⟩)).val
                        else 0
                      else 0
                    else 0
                  else 0
                else 0]?).join).map fun q =>
                  (q.1 + B * decodeStKind inp.length (s / B) q.2.1, q.2.2)
            else none) :=
      Primrec.list_map (Primrec.list_range.comp hN) (Primrec.list_map (Primrec.const (List.range T)) hcell)
    refine Primrec.of_eq hp (fun inp => ?_)
    unfold build1DiDFA2
    dsimp only
    apply List.map_congr_left
    intro s _
    apply List.map_congr_left
    intro tIdx htIdx
    have hB : s % B < B := Nat.mod_lt s hBpos
    have hT : tIdx < T := List.mem_range.mp htIdx
    have hS : (stKind inp.length (s / B)).val < 5 := (stKind _ _).isLt
    have hH : (eΓ (inp.headD default)).val < G := (eΓ _).isLt
    have hA : (eΓ ((inp[s / B]?).getD default)).val < G := (eΓ _).isLt
    simp only [hB, hT, hS, hH, hA, ↓reduceDIte]
    let k : Key := (⟨s % B, hB⟩, ⟨tIdx, hT⟩, ⟨(stKind inp.length (s / B)).val, hS⟩,
      decide (inp.length ≤ 1), ⟨(eΓ (inp.headD default)).val, hH⟩, ⟨(eΓ ((inp[s / B]?).getD default)).val, hA⟩)
    have hltK : (eK k).val < tableList.length := by simp [tableList]
    rw [List.getElem?_eq_getElem hltK, Option.join_some]
    simp only [tableList, List.getElem_ofFn, tableFun, Fin.eta, Equiv.symm_apply_apply, k, ↓reduceIte]
    unfold stepLogic
    cases h0 : (eT.symm ⟨tIdx, hT⟩) 0 <;> cases h1 : (eT.symm ⟨tIdx, hT⟩) 1 <;> try rfl
    all_goals
      have hsb := stepBody_eq_key M inp (eB.symm ⟨s % B, hB⟩) (s / B)
        ((eT.symm ⟨tIdx, hT⟩) 0) ((eT.symm ⟨tIdx, hT⟩) 1)
      simp only [h0, h1] at hsb
      simp only [hT, ↓reduceIte, B, T, hB, ↓reduceDIte, h0, h1, hsb, eB, eT]
      rfl
  exact hs.comp (Primrec.pair hN (Primrec.pair (Primrec.const (eB (initBase Γ Λ)).val) (Primrec.pair hacc htr)))

end PaddingAndComputability

end OneWayDiDFA2Reduction

/-! ## Section 5: Main Undecidability & Non-Semi-Decidability Theorems for `k ≥ 2` -/

section MainUndecidability

/-- The fixed finite input alphabet for all `k ≥ 2` undecidability reductions. -/
abbrev UnivEncSym : Type := EncSym UnivΓ UnivΛ

/-- Regularity of a language `L ⊆ A*`: recognized by some finite-state `DFA`. -/
def RegularLang {A : Type*} (L : Set (List A)) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (D : DFA A Q), D.accepts = L

theorem regularLang_empty {A : Type*} : RegularLang (∅ : Set (List A)) := by
  refine ⟨Unit, inferInstance, ⟨fun _ _ => (), (), ∅⟩, ?_⟩
  ext w; simp [DFA.accepts, DFA.acceptsFrom, DFA.evalFrom]

/-- Computable reduction `e ↦ A_k(e) ∈ 1DiDFA(k)` for every `k ≥ 2`. -/
noncomputable def red1DiDFA (k : ℕ) (hk : 2 ≤ k) (e : ℕ) : MHDFA UnivEncSym k :=
  (build1DiDFA2 UnivMU (univInput e)).padHeads k hk

theorem red1DiDFA_computable (k : ℕ) (hk : 2 ≤ k) : Computable (red1DiDFA k hk) :=
  (MHDFA.padHeads_computable k hk).comp ((primrec_build1DiDFA2 UnivMU).comp primrec_univInput).to_comp

theorem red1DiDFA_valid (k : ℕ) (hk : 2 ≤ k) (e : ℕ) : (red1DiDFA k hk e).IsValid :=
  MHDFA.padHeads_valid hk (build1DiDFA2_valid UnivMU (univInput e))

theorem red1DiDFA_oneWay (k : ℕ) (hk : 2 ≤ k) (e : ℕ) : (red1DiDFA k hk e).IsOneWay :=
  MHDFA.padHeads_oneWay hk (build1DiDFA2_oneWay UnivMU (univInput e))

theorem red1DiDFA_dataIndependent (k : ℕ) (hk : 2 ≤ k) (e : ℕ) :
    (red1DiDFA k hk e).IsDataIndependent :=
  MHDFA.padHeads_dataIndependent hk (build1DiDFA2_dataIndependent UnivMU (univInput e))

theorem red1DiDFA_haltsOnAll (k : ℕ) (hk : 2 ≤ k) (e : ℕ) :
    (red1DiDFA k hk e).HaltsOnAll :=
  MHDFA.padHeads_haltsOnAll hk (build1DiDFA2_haltsOnAll UnivMU (univInput e))

theorem red1DiDFA_nonempty_iff (k : ℕ) (hk : 2 ≤ k) (e : ℕ) :
    (red1DiDFA k hk e).language.Nonempty ↔ (univPartFun e).Dom := by
  rw [red1DiDFA, MHDFA.padHeads_language, ← univMU_eval_dom_iff e]
  constructor
  · rintro ⟨w, hw⟩
    exact build1DiDFA2_sound UnivMU (univInput e) w hw
  · intro hdom
    obtain ⟨L₀, _, hcomp⟩ := build1DiDFA2_complete UnivMU (univInput e) hdom
    obtain ⟨w, hw, _⟩ := hcomp L₀ le_rfl
    exact ⟨w, hw⟩

theorem red1DiDFA_empty_iff (k : ℕ) (hk : 2 ≤ k) (e : ℕ) :
    (red1DiDFA k hk e).language = ∅ ↔ ¬ (univPartFun e).Dom := by
  rw [← Set.not_nonempty_iff_eq_empty, red1DiDFA_nonempty_iff]

theorem red1DiDFA_infinite_iff (k : ℕ) (hk : 2 ≤ k) (e : ℕ) :
    (red1DiDFA k hk e).language.Infinite ↔ (univPartFun e).Dom := by
  rw [red1DiDFA, MHDFA.padHeads_language, ← univMU_eval_dom_iff e]
  constructor
  · intro hinf
    obtain ⟨w, hw⟩ := hinf.nonempty
    exact build1DiDFA2_sound UnivMU (univInput e) w hw
  · intro hdom
    obtain ⟨L₀, _, hcomp⟩ := build1DiDFA2_complete UnivMU (univInput e) hdom
    intro hfin
    let B := hfin.toFinset.sup List.length
    obtain ⟨w, hw, hlen, _⟩ := hcomp (max L₀ (B + 1)) (le_max_left _ _)
    have hmem : w ∈ hfin.toFinset := hfin.mem_toFinset.mpr hw
    have hle : w.length ≤ B := Finset.le_sup (f := List.length) hmem
    have : B + 1 ≤ max L₀ (B + 1) := le_max_right _ _
    omega

theorem red1DiDFA_finite_iff (k : ℕ) (hk : 2 ≤ k) (e : ℕ) :
    (red1DiDFA k hk e).language.Finite ↔ ¬ (univPartFun e).Dom := by
  rw [← Set.not_infinite, red1DiDFA_infinite_iff]

theorem red1DiDFA_regular_iff (k : ℕ) (hk : 2 ≤ k) (e : ℕ) :
    RegularLang (red1DiDFA k hk e).language ↔ ¬ (univPartFun e).Dom := by
  constructor
  · intro hreg hdom
    rw [red1DiDFA, MHDFA.padHeads_language] at hreg
    exact build1DiDFA2_not_regular UnivMU (univInput e) ((univMU_eval_dom_iff e).mpr hdom) hreg
  · intro hndom
    have hemp : (red1DiDFA k hk e).language = ∅ := (red1DiDFA_empty_iff k hk e).mpr hndom
    rw [hemp]
    exact regularLang_empty

/-- Helper: transporting `ComputablePred` backwards along a computable reduction. -/
private theorem computablePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} {Q : α → Prop} {f : α → β}
    (hP : ComputablePred P) (hf : Computable f) (hiff : ∀ a, P (f a) ↔ Q a) :
    ComputablePred Q := by
  rcases hP with ⟨inst, hc⟩
  refine ⟨fun a => decidable_of_iff (P (f a)) (hiff a), ?_⟩
  refine Computable.of_eq (hc.comp hf) (fun a => ?_)
  by_cases h : P (f a)
  · simp [h, (hiff a).mp h]
  · simp [h, ← hiff a]

/-- Helper: transporting `REPred` backwards along a computable reduction. -/
private theorem rePred_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {P : β → Prop} {Q : α → Prop} {f : α → β}
    (hP : REPred P) (hf : Computable f) (hiff : ∀ a, P (f a) ↔ Q a) :
    REPred Q := by
  have hcomp : Partrec (fun a => Part.assert (P (f a)) fun _ => Part.some ()) :=
    Partrec.comp hP hf
  refine Partrec.of_eq hcomp (fun a => ?_)
  ext x
  simp [hiff a]

/-! ### Undecidability & Non-Semi-Decidability for `1DiDFA(k)` and `2DiDFA(k)` (`k ≥ 2`) -/

/-- **Theorem (Non-Emptiness is Undecidable for `1DiDFA(k)` and `2DiDFA(k)`, `k ≥ 2`)**:
    No computable predicate agrees with non-emptiness even on the restricted class of
    valid one-way data-independent `k`-head DFAs (`1DiDFA(k)`). -/
theorem diDFA_nonemptiness_undecidable (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language.Nonempty)) :
    ¬ ComputablePred P := by
  intro hComp
  apply univPartFun_not_computable
  exact computablePred_comp hComp (red1DiDFA_computable k hk) (fun e => by
    rw [hP _ (red1DiDFA_valid k hk e) (red1DiDFA_oneWay k hk e) (red1DiDFA_dataIndependent k hk e)]
    exact red1DiDFA_nonempty_iff k hk e)

/-- **Theorem (Emptiness is Not Semi-Decidable for `1DiDFA(k)` and `2DiDFA(k)`, `k ≥ 2`)**:
    Emptiness is not even recursively enumerable (`¬ REPred`, hence undecidable) on `1DiDFA(k)`. -/
theorem diDFA_emptiness_not_re (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language = ∅)) :
    ¬ REPred P := by
  intro hRE
  apply univPartFun_compl_not_re
  exact rePred_comp hRE (red1DiDFA_computable k hk) (fun e => by
    rw [hP _ (red1DiDFA_valid k hk e) (red1DiDFA_oneWay k hk e) (red1DiDFA_dataIndependent k hk e)]
    exact red1DiDFA_empty_iff k hk e)

theorem diDFA_emptiness_undecidable (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language = ∅)) :
    ¬ ComputablePred P :=
  fun h => diDFA_emptiness_not_re k hk P hP h.to_re

/-- **Theorem (Universality is Not Semi-Decidable for `1DiDFA(k)` and `2DiDFA(k)`, `k ≥ 2`)**:
    Because our `1DiDFA(k)` reduction halts on every input, flipping accept states yields a
    computable complement `1DiDFA(k)` whose language is `Σ*` iff the universal TM diverges. -/
theorem diDFA_universality_not_re (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language = Set.univ)) :
    ¬ REPred P := by
  intro hRE
  apply univPartFun_compl_not_re
  have hf : Computable (fun e => (red1DiDFA k hk e).complement) :=
    MHDFA.complement_computable.comp (red1DiDFA_computable k hk)
  exact rePred_comp hRE hf (fun e => by
    have hV := red1DiDFA_valid k hk e
    have hO := red1DiDFA_oneWay k hk e
    have hD := red1DiDFA_dataIndependent k hk e
    have hH := red1DiDFA_haltsOnAll k hk e
    rw [hP _ (MHDFA.complement_valid hV) (MHDFA.complement_oneWay hO) (MHDFA.complement_dataIndependent hD)]
    rw [MHDFA.complement_language hV hH,
      show (red1DiDFA k hk e).languageᶜ = Set.univ ↔ (red1DiDFA k hk e).language = ∅ from by
        simp [Set.ext_iff]]
    exact red1DiDFA_empty_iff k hk e)

theorem diDFA_universality_undecidable (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language = Set.univ)) :
    ¬ ComputablePred P :=
  fun h => diDFA_universality_not_re k hk P hP h.to_re

/-- **Theorem (Equivalence is Not Semi-Decidable for `1DiDFA(k)` and `2DiDFA(k)`, `k ≥ 2`)**. -/
theorem diDFA_equivalence_not_re (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k × MHDFA UnivEncSym k → Prop)
    (hP : ∀ M₁ M₂, M₁.IsValid → M₁.IsOneWay → M₁.IsDataIndependent →
      M₂.IsValid → M₂.IsOneWay → M₂.IsDataIndependent →
      (P (M₁, M₂) ↔ M₁.language = M₂.language)) :
    ¬ REPred P := by
  intro hRE
  apply univPartFun_compl_not_re
  have hf : Computable (fun e => (red1DiDFA k hk e, MHDFA.emptyAut UnivEncSym k)) :=
    Computable.pair (red1DiDFA_computable k hk) (Computable.const _)
  exact rePred_comp hRE hf (fun e => by
    rw [hP _ _ (red1DiDFA_valid k hk e) (red1DiDFA_oneWay k hk e) (red1DiDFA_dataIndependent k hk e)
      MHDFA.emptyAut_valid MHDFA.emptyAut_oneWay MHDFA.emptyAut_dataIndependent,
      MHDFA.emptyAut_language]
    exact red1DiDFA_empty_iff k hk e)

theorem diDFA_equivalence_undecidable (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k × MHDFA UnivEncSym k → Prop)
    (hP : ∀ M₁ M₂, M₁.IsValid → M₁.IsOneWay → M₁.IsDataIndependent →
      M₂.IsValid → M₂.IsOneWay → M₂.IsDataIndependent →
      (P (M₁, M₂) ↔ M₁.language = M₂.language)) :
    ¬ ComputablePred P :=
  fun h => diDFA_equivalence_not_re k hk P hP h.to_re

/-- **Theorem (Inclusion is Not Semi-Decidable for `1DiDFA(k)` and `2DiDFA(k)`, `k ≥ 2`)**. -/
theorem diDFA_inclusion_not_re (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k × MHDFA UnivEncSym k → Prop)
    (hP : ∀ M₁ M₂, M₁.IsValid → M₁.IsOneWay → M₁.IsDataIndependent →
      M₂.IsValid → M₂.IsOneWay → M₂.IsDataIndependent →
      (P (M₁, M₂) ↔ M₁.language ⊆ M₂.language)) :
    ¬ REPred P := by
  intro hRE
  apply univPartFun_compl_not_re
  have hf : Computable (fun e => (red1DiDFA k hk e, MHDFA.emptyAut UnivEncSym k)) :=
    Computable.pair (red1DiDFA_computable k hk) (Computable.const _)
  exact rePred_comp hRE hf (fun e => by
    rw [hP _ _ (red1DiDFA_valid k hk e) (red1DiDFA_oneWay k hk e) (red1DiDFA_dataIndependent k hk e)
      MHDFA.emptyAut_valid MHDFA.emptyAut_oneWay MHDFA.emptyAut_dataIndependent,
      MHDFA.emptyAut_language, Set.subset_empty_iff]
    exact red1DiDFA_empty_iff k hk e)

theorem diDFA_inclusion_undecidable (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k × MHDFA UnivEncSym k → Prop)
    (hP : ∀ M₁ M₂, M₁.IsValid → M₁.IsOneWay → M₁.IsDataIndependent →
      M₂.IsValid → M₂.IsOneWay → M₂.IsDataIndependent →
      (P (M₁, M₂) ↔ M₁.language ⊆ M₂.language)) :
    ¬ ComputablePred P :=
  fun h => diDFA_inclusion_not_re k hk P hP h.to_re

/-- **Theorem (Finiteness is Not Semi-Decidable for `1DiDFA(k)` and `2DiDFA(k)`, `k ≥ 2`)**. -/
theorem diDFA_finiteness_not_re (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language.Finite)) :
    ¬ REPred P := by
  intro hRE
  apply univPartFun_compl_not_re
  exact rePred_comp hRE (red1DiDFA_computable k hk) (fun e => by
    rw [hP _ (red1DiDFA_valid k hk e) (red1DiDFA_oneWay k hk e) (red1DiDFA_dataIndependent k hk e)]
    exact red1DiDFA_finite_iff k hk e)

theorem diDFA_finiteness_undecidable (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language.Finite)) :
    ¬ ComputablePred P :=
  fun h => diDFA_finiteness_not_re k hk P hP h.to_re

/-- **Theorem (Infiniteness is Undecidable for `1DiDFA(k)` and `2DiDFA(k)`, `k ≥ 2`)**. -/
theorem diDFA_infiniteness_undecidable (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language.Infinite)) :
    ¬ ComputablePred P := by
  intro hComp
  apply univPartFun_not_computable
  exact computablePred_comp hComp (red1DiDFA_computable k hk) (fun e => by
    rw [hP _ (red1DiDFA_valid k hk e) (red1DiDFA_oneWay k hk e) (red1DiDFA_dataIndependent k hk e)]
    exact red1DiDFA_infinite_iff k hk e)

/-- **Theorem (Regularity is Not Semi-Decidable for `1DiDFA(k)` and `2DiDFA(k)`, `k ≥ 2`)**. -/
theorem diDFA_regularity_not_re (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ RegularLang M.language)) :
    ¬ REPred P := by
  intro hRE
  apply univPartFun_compl_not_re
  exact rePred_comp hRE (red1DiDFA_computable k hk) (fun e => by
    rw [hP _ (red1DiDFA_valid k hk e) (red1DiDFA_oneWay k hk e) (red1DiDFA_dataIndependent k hk e)]
    exact red1DiDFA_regular_iff k hk e)

theorem diDFA_regularity_undecidable (k : ℕ) (hk : 2 ≤ k)
    (P : MHDFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ RegularLang M.language)) :
    ¬ ComputablePred P :=
  fun h => diDFA_regularity_not_re k hk P hP h.to_re

/-! ### Undecidability & Non-Semi-Decidability for `1DiNFA(k)` and `2DiNFA(k)` (`k ≥ 2`) -/

/-- Computable reduction `e ↦ MHNFA.ofDFA (red1DiDFA k hk e) ∈ 1DiNFA(k)` for every `k ≥ 2`. -/
noncomputable def red1DiNFA (k : ℕ) (hk : 2 ≤ k) (e : ℕ) : MHNFA UnivEncSym k :=
  MHNFA.ofDFA (red1DiDFA k hk e)

theorem red1DiNFA_computable (k : ℕ) (hk : 2 ≤ k) : Computable (red1DiNFA k hk) :=
  MHNFA.ofDFA_computable.comp (red1DiDFA_computable k hk)

theorem diNFA_nonemptiness_undecidable (k : ℕ) (hk : 2 ≤ k)
    (P : MHNFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language.Nonempty)) :
    ¬ ComputablePred P := by
  intro hComp
  apply univPartFun_not_computable
  exact computablePred_comp hComp (red1DiNFA_computable k hk) (fun e => by
    dsimp only [red1DiNFA]
    rw [hP _ (MHNFA.ofDFA_valid (red1DiDFA_valid k hk e))
      (MHNFA.ofDFA_oneWay (red1DiDFA_oneWay k hk e))
      (MHNFA.ofDFA_dataIndependent (red1DiDFA_dataIndependent k hk e)),
      MHNFA.ofDFA_language]
    exact red1DiDFA_nonempty_iff k hk e)

theorem diNFA_emptiness_not_re (k : ℕ) (hk : 2 ≤ k)
    (P : MHNFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language = ∅)) :
    ¬ REPred P := by
  intro hRE
  apply univPartFun_compl_not_re
  exact rePred_comp hRE (red1DiNFA_computable k hk) (fun e => by
    dsimp only [red1DiNFA]
    rw [hP _ (MHNFA.ofDFA_valid (red1DiDFA_valid k hk e))
      (MHNFA.ofDFA_oneWay (red1DiDFA_oneWay k hk e))
      (MHNFA.ofDFA_dataIndependent (red1DiDFA_dataIndependent k hk e)),
      MHNFA.ofDFA_language]
    exact red1DiDFA_empty_iff k hk e)

theorem diNFA_universality_not_re (k : ℕ) (hk : 2 ≤ k)
    (P : MHNFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language = Set.univ)) :
    ¬ REPred P := by
  intro hRE
  apply univPartFun_compl_not_re
  have hf : Computable (fun e => MHNFA.ofDFA (red1DiDFA k hk e).complement) :=
    MHNFA.ofDFA_computable.comp (MHDFA.complement_computable.comp (red1DiDFA_computable k hk))
  exact rePred_comp hRE hf (fun e => by
    have hV := red1DiDFA_valid k hk e
    have hO := red1DiDFA_oneWay k hk e
    have hD := red1DiDFA_dataIndependent k hk e
    have hH := red1DiDFA_haltsOnAll k hk e
    rw [hP _ (MHNFA.ofDFA_valid (MHDFA.complement_valid hV))
      (MHNFA.ofDFA_oneWay (MHDFA.complement_oneWay hO))
      (MHNFA.ofDFA_dataIndependent (MHDFA.complement_dataIndependent hD)),
      MHNFA.ofDFA_language, MHDFA.complement_language hV hH,
      show (red1DiDFA k hk e).languageᶜ = Set.univ ↔ (red1DiDFA k hk e).language = ∅ from by
        simp [Set.ext_iff]]
    exact red1DiDFA_empty_iff k hk e)

theorem diNFA_equivalence_not_re (k : ℕ) (hk : 2 ≤ k)
    (P : MHNFA UnivEncSym k × MHNFA UnivEncSym k → Prop)
    (hP : ∀ M₁ M₂, M₁.IsValid → M₁.IsOneWay → M₁.IsDataIndependent →
      M₂.IsValid → M₂.IsOneWay → M₂.IsDataIndependent →
      (P (M₁, M₂) ↔ M₁.language = M₂.language)) :
    ¬ REPred P := by
  intro hRE
  apply univPartFun_compl_not_re
  have hf : Computable (fun e => (red1DiNFA k hk e, MHNFA.ofDFA (MHDFA.emptyAut UnivEncSym k))) :=
    Computable.pair (red1DiNFA_computable k hk) (Computable.const _)
  exact rePred_comp hRE hf (fun e => by
    dsimp only [red1DiNFA]
    rw [hP _ _
      (MHNFA.ofDFA_valid (red1DiDFA_valid k hk e))
      (MHNFA.ofDFA_oneWay (red1DiDFA_oneWay k hk e))
      (MHNFA.ofDFA_dataIndependent (red1DiDFA_dataIndependent k hk e))
      (MHNFA.ofDFA_valid MHDFA.emptyAut_valid)
      (MHNFA.ofDFA_oneWay MHDFA.emptyAut_oneWay)
      (MHNFA.ofDFA_dataIndependent MHDFA.emptyAut_dataIndependent),
      MHNFA.ofDFA_language, MHNFA.ofDFA_language, MHDFA.emptyAut_language]
    exact red1DiDFA_empty_iff k hk e)

theorem diNFA_inclusion_not_re (k : ℕ) (hk : 2 ≤ k)
    (P : MHNFA UnivEncSym k × MHNFA UnivEncSym k → Prop)
    (hP : ∀ M₁ M₂, M₁.IsValid → M₁.IsOneWay → M₁.IsDataIndependent →
      M₂.IsValid → M₂.IsOneWay → M₂.IsDataIndependent →
      (P (M₁, M₂) ↔ M₁.language ⊆ M₂.language)) :
    ¬ REPred P := by
  intro hRE
  apply univPartFun_compl_not_re
  have hf : Computable (fun e => (red1DiNFA k hk e, MHNFA.ofDFA (MHDFA.emptyAut UnivEncSym k))) :=
    Computable.pair (red1DiNFA_computable k hk) (Computable.const _)
  exact rePred_comp hRE hf (fun e => by
    dsimp only [red1DiNFA]
    rw [hP _ _
      (MHNFA.ofDFA_valid (red1DiDFA_valid k hk e))
      (MHNFA.ofDFA_oneWay (red1DiDFA_oneWay k hk e))
      (MHNFA.ofDFA_dataIndependent (red1DiDFA_dataIndependent k hk e))
      (MHNFA.ofDFA_valid MHDFA.emptyAut_valid)
      (MHNFA.ofDFA_oneWay MHDFA.emptyAut_oneWay)
      (MHNFA.ofDFA_dataIndependent MHDFA.emptyAut_dataIndependent),
      MHNFA.ofDFA_language, MHNFA.ofDFA_language, MHDFA.emptyAut_language,
      Set.subset_empty_iff]
    exact red1DiDFA_empty_iff k hk e)

theorem diNFA_finiteness_not_re (k : ℕ) (hk : 2 ≤ k)
    (P : MHNFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language.Finite)) :
    ¬ REPred P := by
  intro hRE
  apply univPartFun_compl_not_re
  exact rePred_comp hRE (red1DiNFA_computable k hk) (fun e => by
    dsimp only [red1DiNFA]
    rw [hP _ (MHNFA.ofDFA_valid (red1DiDFA_valid k hk e))
      (MHNFA.ofDFA_oneWay (red1DiDFA_oneWay k hk e))
      (MHNFA.ofDFA_dataIndependent (red1DiDFA_dataIndependent k hk e)),
      MHNFA.ofDFA_language]
    exact red1DiDFA_finite_iff k hk e)

theorem diNFA_infiniteness_undecidable (k : ℕ) (hk : 2 ≤ k)
    (P : MHNFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ M.language.Infinite)) :
    ¬ ComputablePred P := by
  intro hComp
  apply univPartFun_not_computable
  exact computablePred_comp hComp (red1DiNFA_computable k hk) (fun e => by
    dsimp only [red1DiNFA]
    rw [hP _ (MHNFA.ofDFA_valid (red1DiDFA_valid k hk e))
      (MHNFA.ofDFA_oneWay (red1DiDFA_oneWay k hk e))
      (MHNFA.ofDFA_dataIndependent (red1DiDFA_dataIndependent k hk e)),
      MHNFA.ofDFA_language]
    exact red1DiDFA_infinite_iff k hk e)

theorem diNFA_regularity_not_re (k : ℕ) (hk : 2 ≤ k)
    (P : MHNFA UnivEncSym k → Prop)
    (hP : ∀ M, M.IsValid → M.IsOneWay → M.IsDataIndependent → (P M ↔ RegularLang M.language)) :
    ¬ REPred P := by
  intro hRE
  apply univPartFun_compl_not_re
  exact rePred_comp hRE (red1DiNFA_computable k hk) (fun e => by
    dsimp only [red1DiNFA]
    rw [hP _ (MHNFA.ofDFA_valid (red1DiDFA_valid k hk e))
      (MHNFA.ofDFA_oneWay (red1DiDFA_oneWay k hk e))
      (MHNFA.ofDFA_dataIndependent (red1DiDFA_dataIndependent k hk e)),
      MHNFA.ofDFA_language]
    exact red1DiDFA_regular_iff k hk e)

end MainUndecidability

end ARXC30060
