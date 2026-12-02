import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# FORM-21748: the requirements of the source paper, read literally, are unsatisfiable or empty

Source: Q. Tang, *Privacy-Preserving Contact Tracing: current solutions and open questions*
(arXiv:2004.06818), Sect. 2.2 (utility, authenticity, privacy) and Sect. 4 ("How to balance
authenticity and privacy seems to be the biggest challenge").  The paper fixes no formal system
model, so a verifiable problem needs quantitative definitions.  The theorems below show what
happens without them.  They are elementary and settle no open problem.

Probabilities are finite distributions: weights `p : Ω → ℝ`, nonnegative, of sum one.
-/

namespace ContactTracingAudit
open Finset

/-- A probability distribution on a finite set of outcomes. -/
structure Dist (Ω : Type*) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ o, 0 ≤ w o
  total : ∑ o, w o = 1

variable {Ω : Type*} [Fintype Ω]

/-- Probability of an event. -/
def Dist.pr (p : Dist Ω) (E : Finset Ω) : ℝ := ∑ o ∈ E, p.w o

/-- `δ` bounds the statistical distance: no event has probabilities more than `δ` apart. -/
def Close (p q : Dist Ω) (δ : ℝ) : Prop := ∀ E : Finset Ω, |p.pr E - q.pr E| ≤ δ

/-- `ε`-differential privacy for one changed health status, with `r = e^ε`. -/
def DP (p q : Dist Ω) (r : ℝ) : Prop := ∀ E : Finset Ω, p.pr E ≤ r * q.pr E ∧ q.pr E ≤ r * p.pr E

/-! ### 1. Privacy of infected users versus useful alerts

A user whose only contact is Alice sees an output with distribution `pos` if Alice is diagnosed and
`neg` if she is not.  `alert` is the set of outputs on which the app warns the user. -/

/-- Missed-alert rate `fn` and false-alert rate `fp` bound privacy from below: the single contact
learns Alice's status with advantage at least `1 - fn - fp`, whatever the cryptography. -/
theorem privacy_ge_utility (pos neg : Dist Ω) (alert : Finset Ω) {fn fp δ : ℝ}
    (h1 : 1 - fn ≤ pos.pr alert) (h2 : neg.pr alert ≤ fp) (hδ : Close pos neg δ) :
    1 - fn - fp ≤ δ := by
  have := (abs_le.mp (hδ alert)).2
  linarith

/-- The same for differential privacy: `1 - fn ≤ e^ε · fp`. -/
theorem dp_ge_utility (pos neg : Dist Ω) (alert : Finset Ω) {fn fp r : ℝ} (hr : 0 ≤ r)
    (h1 : 1 - fn ≤ pos.pr alert) (h2 : neg.pr alert ≤ fp) (h : DP pos neg r) :
    1 - fn ≤ r * fp :=
  h1.trans ((h alert).1.trans (mul_le_mul_of_nonneg_left h2 hr))

/-- **Reading 1: full privacy.** Perfect privacy together with alerts that are always right is
impossible. -/
theorem perfect_privacy_impossible (pos neg : Dist Ω) (alert : Finset Ω)
    (h1 : pos.pr alert = 1) (h2 : neg.pr alert = 0) : ¬ Close pos neg 0 := fun h => by
  have := privacy_ge_utility pos neg alert (fn := 0) (fp := 0) (by rw [h1]; norm_num) h2.le h
  linarith

/-- **Reading 2: privacy with no utility floor.** The app that never warns anybody is perfectly
private, so a claim that fixes no utility floor is met by an empty scheme. -/
theorem silent_app_private : ∃ pos neg : Dist Bool, Close pos neg 0 ∧ DP pos neg 1 ∧
    pos.pr {true} = 0 ∧ neg.pr {true} = 0 := by
  let d : Dist Bool := ⟨fun b => if b then 0 else 1, fun b => by cases b <;> simp, by simp⟩
  exact ⟨d, d, fun E => by simp, fun E => by simp, by simp [Dist.pr, d], by simp [Dist.pr, d]⟩

/-! ### 2. Authenticity "by anybody including the user herself" -/

/-- If a report is computed by the user's own device from the user's secrets and claimed trail, and
every honest report is accepted, then every user can have every false trail accepted. -/
theorem no_self_authenticity {Secret Trail Report : Type*} (report : Secret → Trail → Report)
    (accept : Report → Trail → Prop) (complete : ∀ s t, accept (report s t) t)
    (s : Secret) (trueTrail falseTrail : Trail) (_ : trueTrail ≠ falseTrail) :
    ∃ rep, accept rep falseTrail := ⟨report s falseTrail, complete s falseTrail⟩

/-- If a receiver's decision depends only on the beacons it hears, then a relay that rebroadcasts
Alice's beacons elsewhere produces the same decision as a real meeting. -/
theorem relay_indistinguishable {Place Beacon : Type*} (beaconOf : Place → Beacon)
    (decide : Beacon → Bool) (heard : Place → Place → Beacon)
    (relay : ∀ alice bob, heard alice bob = beaconOf alice) (alice bob₁ bob₂ : Place) :
    decide (heard alice bob₁) = decide (heard alice bob₂) := by rw [relay, relay]

/-! ### 3. Authenticity of evidence versus deniability -/

/-- A judge accepts genuine contact evidence with probability at least `c`, and accepts whatever a
user can produce alone with probability at most `s`.  Then the evidence cannot be simulated by the
user alone with error below `c - s`: authenticity costs at least that much deniability. -/
theorem authenticity_vs_deniability (real : Dist Ω) (alone : Set (Dist Ω)) (accept : Finset Ω)
    {c s δ : ℝ} (hc : c ≤ real.pr accept) (hs : ∀ d ∈ alone, d.pr accept ≤ s)
    (sim : Dist Ω) (hsim : sim ∈ alone) (hδ : Close real sim δ) : c - s ≤ δ := by
  have := (abs_le.mp (hδ accept)).2
  have := hs sim hsim
  linarith

/-- The bound is attained: for all `0 ≤ s ≤ c ≤ 1` some system meets it with equality, so the
tradeoff alone is not an open question. -/
theorem tradeoff_tight {c s : ℝ} (hs : 0 ≤ s) (hsc : s ≤ c) (hc : c ≤ 1) :
    ∃ real sim : Dist Bool, real.pr {true} = c ∧ sim.pr {true} = s ∧ Close real sim (c - s) := by
  let b : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → Dist Bool := fun p h0 h1 =>
    ⟨fun o => if o then p else 1 - p, fun o => by cases o <;> simp [h0, h1], by simp⟩
  refine ⟨b c (hs.trans hsc) hc, b s hs (hsc.trans hc), by simp [Dist.pr, b], by simp [Dist.pr, b],
    fun E => ?_⟩
  have hE : E = ∅ ∨ E = {true} ∨ E = {false} ∨ E = univ := by
    revert E; decide
  rcases hE with rfl | rfl | rfl | rfl
  · simp [Dist.pr, hsc]
  · simp [Dist.pr, b, abs_of_nonneg (sub_nonneg.mpr hsc)]
  · simp only [Dist.pr, b, sum_singleton, Bool.false_eq_true, ite_false]
    rw [abs_le]; constructor <;> linarith
  · simp [Dist.pr, b, hsc]

end ContactTracingAudit
