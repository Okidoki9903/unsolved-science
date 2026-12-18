import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# FORM-21790: the source paper's "always incentivised" question has three opposite answers

Source: A. Dhillon, G. Kotsialou, P. McBurney, L. Riley, *Introduction to Voting and the Blockchain:
some open questions for economists* (CAGE working paper 416, June 2019; read in the August 2020
revision, retitled *Voting over a distributed ledger*), Sect. 5: "an interesting open
question is to design energy efficient consensus protocols for permissionless blockchain voting
system where nodes (are always incentivised to) create and validate blocks that contain only the
valid votes cast."  The paper fixes neither the equilibrium notion nor the outside value of a
changed election.  We model that sentence and show that the answer depends only on those choices.
The theorems are elementary; the value bound is the one the paper cites from Budish.

Model: `n` nodes each record only valid votes (`false`) or tamper (`true`).  If at least `k` nodes
tamper, the result changes and every tampering node gains the outside value `V`.  The protocol is an
arbitrary transfer rule `T`, which may depend on the whole profile.
-/

namespace VotingAudit
open Finset

variable {n : ℕ}

/-- Number of tampering nodes. -/
def tampering (a : Fin n → Bool) : ℕ := #{i | a i = true}

/-- Payoff of node `i`: protocol transfer, plus the outside value if the attack succeeds. -/
noncomputable def payoff (T : (Fin n → Bool) → Fin n → ℝ) (k : ℕ) (V : ℝ) (a : Fin n → Bool)
    (i : Fin n) : ℝ :=
  T a i + if a i = true ∧ k ≤ tampering a then V else 0

/-- Everybody records only valid votes. -/
def honest : Fin n → Bool := fun _ => false

/-- The profile in which exactly the members of `C` tamper. -/
def deviate (C : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ C)

/-- No single node gains by tampering. -/
def NashHonest (T : (Fin n → Bool) → Fin n → ℝ) (k : ℕ) (V : ℝ) : Prop :=
  ∀ i, payoff T k V (deviate {i}) i ≤ payoff T k V honest i

/-- No nonempty coalition has a joint deviation in which every member strictly gains. -/
def CoalitionProofHonest (T : (Fin n → Bool) → Fin n → ℝ) (k : ℕ) (V : ℝ) : Prop :=
  ∀ C : Finset (Fin n), C.Nonempty →
    ¬ ∀ i ∈ C, payoff T k V honest i < payoff T k V (deviate C) i

lemma tampering_deviate (C : Finset (Fin n)) : tampering (deviate C) = #C := by
  simp [tampering, deviate]

/-- **Reading 1 (unilateral incentives): trivially yes, at zero cost.** If a successful attack needs
at least two nodes, then the protocol that pays nothing to anybody makes honesty a Nash equilibrium
for every outside value `V`. -/
theorem reading1_trivial (k : ℕ) (hk : 2 ≤ k) (V : ℝ) :
    NashHonest (fun (_ : Fin n → Bool) _ => 0) k V := by
  intro i
  have : ¬ k ≤ tampering (deviate ({i} : Finset (Fin n))) := by
    rw [tampering_deviate, card_singleton]; omega
  simp [payoff, honest, this]

/-- **Reading 2 (coalitions, every outside value): impossible.** For every protocol there is an
election valuable enough that some coalition strictly prefers to tamper.  Nothing about the protocol,
its energy use or its openness matters. -/
theorem reading2_impossible (T : (Fin n → Bool) → Fin n → ℝ) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∃ V₀ : ℝ, ∀ V > V₀, ¬ CoalitionProofHonest T k V := by
  obtain ⟨C, hC⟩ : ∃ C : Finset (Fin n), #C = k := by
    obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n))) (by simpa using hkn)
    exact ⟨C, hC⟩
  have hne : C.Nonempty := card_pos.mp (by omega)
  refine ⟨∑ i, |T honest i - T (deviate C) i|, fun V hV h => h C hne fun i hi => ?_⟩
  have h1 : T honest i - T (deviate C) i ≤ ∑ j, |T honest j - T (deviate C) j| :=
    (le_abs_self _).trans
      (single_le_sum (f := fun j => |T honest j - T (deviate C) j|)
        (fun j _ => abs_nonneg _) (mem_univ i))
  have hd : deviate C i = true ∧ k ≤ tampering (deviate C) := by
    rw [tampering_deviate]; exact ⟨by simp [deviate, hi], hC.ge⟩
  have hh : payoff T k V honest i = T honest i := by simp [payoff, honest]
  have hdv : payoff T k V (deviate C) i = T (deviate C) i + V := by
    rw [payoff, ite_eq_left hd]
  rw [hh, hdv]; linarith

/-- A deposit rule: a node that records an invalid vote loses its deposit `D`. -/
def deposit (D : ℝ) : (Fin n → Bool) → Fin n → ℝ := fun a i => if a i = true then -D else 0

/-- **Reading 3 (coalitions, outside value bounded in advance): trivially yes.** A forfeitable
deposit at least as large as the bound defeats every coalition, with no energy spent.  The paper
itself notes that honest nodes can publicly announce malicious acts. -/
theorem reading3_trivial (k : ℕ) (V D : ℝ) (hVD : V ≤ D) (hD : 0 ≤ D) :
    CoalitionProofHonest (n := n) (deposit D) k V := by
  rintro C ⟨i, hi⟩ h
  have := h i hi
  have hh : payoff (deposit D) k V (honest : Fin n → Bool) i = 0 := by
    simp [payoff, deposit, honest]
  have hd : deviate C i = true := by simp [deviate, hi]
  rw [hh, payoff, deposit, ite_eq_left hd] at this
  split_ifs at this <;> linarith

/-- The three readings really differ: with two nodes and `k = 2`, the zero protocol satisfies reading
1 for every `V`, violates reading 2 for every `V > 0`, and the deposit protocol with `D = V`
satisfies reading 3. -/
theorem readings_disagree (V : ℝ) (hV : 0 < V) :
    NashHonest (fun (_ : Fin 2 → Bool) _ => 0) 2 V ∧
    ¬ CoalitionProofHonest (fun (_ : Fin 2 → Bool) _ => 0) 2 V ∧
    CoalitionProofHonest (n := 2) (deposit V) 2 V := by
  refine ⟨reading1_trivial 2 le_rfl V, fun h => ?_, reading3_trivial 2 V V le_rfl hV.le⟩
  refine h univ ⟨0, mem_univ _⟩ fun i _ => ?_
  simp [payoff, honest, tampering_deviate, deviate, hV]

/-! ### The decentralisation question (Sect. 5: "How many different stakeholders are required before
an acceptable level of decentralisation is reached?") -/

/-- With `n` stakeholders, threshold `k`, and a cost `c` to corrupt each, tampering costs `k·c`. The
smallest `k` that deters value `V` is `⌈V/c⌉`: the answer is a division once `V`, `c` and the
acceptance criterion are given, and undefined before that. -/
theorem stakeholders_needed (V c : ℝ) (hc : 0 < c) (k : ℕ) : V ≤ k * c ↔ ⌈V / c⌉₊ ≤ k := by
  rw [Nat.ceil_le, div_le_iff₀ hc]

end VotingAudit
