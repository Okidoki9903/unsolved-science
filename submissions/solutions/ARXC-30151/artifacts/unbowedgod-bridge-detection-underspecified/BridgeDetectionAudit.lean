import Mathlib.Computability.Halting
import Mathlib.Tactic

/-!
# ARXC-30151: the bridge-attack detection question is unsatisfiable or trivial as worded

Source: M. Zhang, X. Zhang, J. Barbee, Y. Zhang, Z. Lin, *SoK: Security of Cross-chain Bridges:
Attack Surfaces, Defenses, and Open Problems* (arXiv:2312.12573), Sect. VIII, Q5: "there are urgent needs to propose a
framework that can detect bridge attacks from transactions or smart contracts."  No input format,
attack class, error measure or baseline is fixed.  The theorems below formalize the two channels the
question names.  They are elementary and settle no open problem.
-/

namespace BridgeAudit

/-! ### 1. "From transactions": leaked-key attacks (type V5 of the paper, 8 of its 31 attacks) -/

/-- Who submitted the transaction. -/
inductive Actor
  | owner
  | thief

/-- What the chain records: a message and its signature. -/
structure Tx (Msg Sig : Type*) where
  msg : Msg
  sig : Sig

/-- An execution: an actor holding the signing key submits messages. -/
structure Run (Key Msg : Type*) where
  actor : Actor
  key : Key
  msgs : List Msg

variable {Key Msg Sig : Type*}

/-- The recorded trace depends on the key and the messages, not on who holds the key. -/
def trace (sign : Key → Msg → Sig) (r : Run Key Msg) : List (Tx Msg Sig) :=
  r.msgs.map fun m => ⟨m, sign r.key m⟩

/-- The run is an attack if the thief submitted at least one transaction. -/
def IsAttack (r : Run Key Msg) : Prop := r.actor = .thief ∧ r.msgs ≠ []

/-- **No detector that reads transactions is exact on leaked-key attacks.** -/
theorem no_exact_transaction_detector [Nonempty Key] [Nonempty Msg] (sign : Key → Msg → Sig)
    (D : List (Tx Msg Sig) → Bool) :
    ¬ ∀ r : Run Key Msg, D (trace sign r) = true ↔ IsAttack r := by
  intro h
  obtain ⟨k⟩ := ‹Nonempty Key›
  obtain ⟨m⟩ := ‹Nonempty Msg›
  have h1 := h ⟨.thief, k, [m]⟩
  have h2 := h ⟨.owner, k, [m]⟩
  have ht : trace sign (⟨.thief, k, [m]⟩ : Run Key Msg) = trace sign ⟨.owner, k, [m]⟩ := rfl
  have hd := h1.mpr ⟨rfl, by simp⟩
  rw [ht] at hd
  exact Actor.noConfusion (h2.mp hd).1

/-- Randomized and scored detectors do not help: on any messages, the score of the stolen-key run
equals the score of the legitimate run, so the true and false positive rates coincide. -/
theorem same_score (sign : Key → Msg → Sig) (score : List (Tx Msg Sig) → ℚ) (k : Key)
    (ms : List Msg) :
    score (trace sign ⟨.thief, k, ms⟩) = score (trace sign ⟨.owner, k, ms⟩) := rfl

/-! ### 2. "From smart contracts": the exact property is undecidable -/

open Nat.Partrec Nat.Partrec.Code

/-- A contract `c` is lock-mint safe if, under every gas limit, a run that completes on a lock of
`n` units mints exactly `n` units.  Reverting or running out of gas is allowed. -/
def Safe (c : Code) : Prop := ∀ gas n y, y ∈ evaln gas c n → y = n

/-- The safe partial functions. -/
def SafeFun : Set (ℕ →. ℕ) := {f | ∀ n, ∀ y ∈ f n, y = n}

lemma safe_iff (c : Code) : Safe c ↔ eval c ∈ SafeFun := by
  constructor
  · intro h n y hy
    obtain ⟨k, hk⟩ := evaln_complete.mp hy
    exact h k n y hk
  · intro h gas n y hy
    exact h n y (evaln_sound hy)

/-- **No algorithm decides lock-mint safety of contracts**, even though each run is gas-bounded. -/
theorem safe_undecidable : ¬ ComputablePred Safe := by
  intro h
  have h' : ComputablePred fun c => eval c ∈ SafeFun := by
    have : Safe = fun c => eval c ∈ SafeFun := funext fun c => propext (safe_iff c)
    rwa [this] at h
  have hid : Nat.Partrec ((fun n : ℕ => n : ℕ → ℕ) : ℕ →. ℕ) :=
    Nat.Partrec.of_primrec Nat.Primrec.id
  have hs : Nat.Partrec ((fun n : ℕ => n + 1 : ℕ → ℕ) : ℕ →. ℕ) :=
    Nat.Partrec.of_primrec Nat.Primrec.succ
  have hmem : ((fun n : ℕ => n : ℕ → ℕ) : ℕ →. ℕ) ∈ SafeFun := by
    intro n y hy
    simpa using hy
  have hbad := ComputablePred.rice SafeFun h' hid hs hmem
  have := hbad 0 1 (by simp)
  omega

/-- The same for the attack side: no algorithm decides whether a contract admits an unbacked mint. -/
theorem unbacked_mint_undecidable : ¬ ComputablePred fun c : Code => ¬ Safe c := by
  intro h
  apply safe_undecidable
  have := h.not
  simpa using this

/-! ### 3. The relaxed wording is trivial -/

/-- On any corpus of attacks, such as the paper's 31 incidents, the detector that always raises an
alarm has full recall.  A recall figure with no false-positive bound certifies nothing. -/
theorem constant_alarm_full_recall {Trace : Type*} (attacks : List Trace) :
    (attacks.filter fun _ => true).length = attacks.length := by simp

end BridgeAudit
