import Mathlib

/-!
# Audit of ARXC-30001: the voting security properties of Section 2.4

Source: "Open Problems in DAOs", arXiv:2310.19201v2, Section 2.4. It calls "a practical realization of the
full set of four voting security properties" an open problem. Two of the four read:

* Privacy: "No entity [...] should learn anything about an election other than the outcome."
* Coercion-resistance: "Voters should be unable to prove to anyone how they voted. As a result, coercion,
  which encompasses voter bribery [...], should be infeasible."

Taken literally, the last property is (a) impossible for token-weighted votes with a decisive holder, for
every implementation, and (b) not sufficient for its stated purpose: bribes that are conditioned on the
public outcome need no proof of anybody's vote.
-/

namespace CoercionAudit

variable {ι Ω T C : Type*}

/-! ### (a) The outcome itself can be a proof of the vote -/

/-- A voting scheme with public transcript `tr v c`, where `v` are the ballots and `c` all secrets and
coins. Integrity and public verifiability: the outcome can be read off the transcript. -/
structure Scheme (ι Ω T C : Type*) (rule : (ι → Bool) → Ω) where
  tr : (ι → Bool) → C → T
  read : T → Ω
  correct : ∀ v c, read (tr v c) = rule v

/-- The transcript `t` proves that voter `i` cast the ballot `b`: no execution in which `i` voted
differently produces `t`. -/
def Proves {rule : (ι → Bool) → Ω} (S : Scheme ι Ω T C rule) (t : T) (i : ι) (b : Bool) : Prop :=
  ∀ v c, S.tr v c = t → v i = b

/-- If some outcome can only arise when `i` votes as in `v`, then every execution of every scheme with
that outcome proves the vote of `i`. -/
theorem proves_of_outcome {rule : (ι → Bool) → Ω} (S : Scheme ι Ω T C rule) {v : ι → Bool} {i : ι}
    (h : ∀ w, rule w = rule v → w i = v i) (c : C) : Proves S (S.tr v c) i (v i) := by
  intro w c' hw
  refine h w ?_
  rw [← S.correct w c', hw, S.correct]

/-- Token-weighted voting: the proposal passes iff the weight of the yes-votes exceeds the quota. -/
def passes [Fintype ι] (wt : ι → ℕ) (q : ℕ) (v : ι → Bool) : Bool :=
  decide (q < ∑ i, if v i then wt i else 0)

/-- A holder without whom the quota cannot be reached is exposed by every passed proposal. -/
theorem veto_exposed [Fintype ι] [DecidableEq ι] (wt : ι → ℕ) (q : ℕ) (i : ι)
    (hveto : ∑ j ∈ Finset.univ.erase i, wt j ≤ q) {v : ι → Bool} (hv : passes wt q v = true)
    (S : Scheme ι Bool T C (passes wt q)) (c : C) : Proves S (S.tr v c) i true := by
  have key : ∀ w, passes wt q w = true → w i = true := by
    intro w hw
    by_contra hcon
    have hw' : q < ∑ j, if w j then wt j else 0 := by simpa [passes] using hw
    have h1 : (∑ j, if w j then wt j else 0) ≤ ∑ j ∈ Finset.univ.erase i, wt j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have h2 : (if w i then wt i else 0) = 0 := by simp [Bool.eq_false_of_not_eq_true hcon]
      rw [h2, zero_add]
      refine Finset.sum_le_sum fun j _ => ?_
      split_ifs <;> omega
    omega
  have h := proves_of_outcome S (v := v) (i := i) (fun w hw => by
    rw [key w (hw.trans hv), key v hv]) c
  rwa [key v hv] at h

/-- A holder of more than the quota is exposed by every rejected proposal. -/
theorem decisive_exposed [Fintype ι] [DecidableEq ι] (wt : ι → ℕ) (q : ℕ) (i : ι) (hbig : q < wt i)
    {v : ι → Bool} (hv : passes wt q v = false) (S : Scheme ι Bool T C (passes wt q)) (c : C) :
    Proves S (S.tr v c) i false := by
  have key : ∀ w, passes wt q w = false → w i = false := by
    intro w hw
    by_contra hcon
    have hwi : w i = true := by simpa using hcon
    have hw' : (∑ j, if w j then wt j else 0) ≤ q := by simpa [passes] using hw
    have h1 : (if w i then wt i else 0) ≤ ∑ j, if w j then wt j else 0 :=
      Finset.single_le_sum (f := fun j => if w j then wt j else 0) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hwi] at h1
    simp only [ite_true] at h1
    omega
  have h := proves_of_outcome S (v := v) (i := i) (fun w hw => by
    rw [key w (hw.trans hv), key v hv]) c
  rwa [key v hv] at h

/-- **Impossibility of the literal property.** Majority holder: with total weight `W`, quota `W / 2` and a
holder of more than `W / 2` tokens, every execution of every correct and publicly verifiable scheme
proves how that holder voted, whatever the cryptography. -/
theorem majority_holder_exposed [Fintype ι] [DecidableEq ι] (wt : ι → ℕ) (i : ι)
    (hbig : (∑ j, wt j) / 2 < wt i) (v : ι → Bool)
    (S : Scheme ι Bool T C (passes wt ((∑ j, wt j) / 2))) (c : C) :
    ∃ b, Proves S (S.tr v c) i b := by
  cases hv : passes wt ((∑ j, wt j) / 2) v with
  | false => exact ⟨false, decisive_exposed wt _ i hbig hv S c⟩
  | true =>
    refine ⟨true, veto_exposed wt _ i ?_ hv S c⟩
    have := Finset.add_sum_erase Finset.univ wt (Finset.mem_univ i)
    omega

/-! ### (b) Bribery needs no proof of the vote -/

/-- Payoff of a voter with value `a` for "yes" (relative to "no") who is promised `b` if the public
outcome is "yes". The promise refers to the outcome only. -/
def payoff (a b : ℝ) (outcome : Bool) : ℝ := if outcome then a + b else 0

/-- The rule is monotone: more yes-votes never turn a "yes" into a "no". -/
def MonotoneRule (rule : (ι → Bool) → Bool) : Prop :=
  ∀ v w : ι → Bool, (∀ i, v i = true → w i = true) → rule v = true → rule w = true

/-- Without a promise, voting "no" is weakly dominant for an opponent of the proposal. -/
theorem no_dominant [DecidableEq ι] {rule : (ι → Bool) → Bool} (hrule : MonotoneRule rule) {a : ℝ}
    (ha : a ≤ 0) (i : ι) (v : ι → Bool) :
    payoff a 0 (rule (Function.update v i true)) ≤ payoff a 0 (rule (Function.update v i false)) := by
  have hmono : rule (Function.update v i false) = true → rule (Function.update v i true) = true := by
    refine hrule _ _ fun j hj => ?_
    by_cases h : j = i
    · subst h; simp
    · simpa [Function.update_of_ne h] using hj
  cases h0 : rule (Function.update v i false) <;> cases h1 : rule (Function.update v i true)
  · simp [payoff]
  · simpa [payoff] using ha
  · rw [hmono h0] at h1; exact absurd h1 (by simp)
  · simp [payoff]

/-- **Outcome-contingent bribery.** For every monotone voting rule, a promise `b ≥ -a` that is paid iff
the public outcome is "yes" makes voting "yes" weakly dominant, strictly better whenever the vote is
pivotal and `b > -a`. -/
theorem bribe_dominant [DecidableEq ι] {rule : (ι → Bool) → Bool} (hrule : MonotoneRule rule)
    {a b : ℝ} (hb : -a ≤ b) (i : ι) (v : ι → Bool) :
    payoff a b (rule (Function.update v i false)) ≤ payoff a b (rule (Function.update v i true)) := by
  have hmono : rule (Function.update v i false) = true → rule (Function.update v i true) = true := by
    refine hrule _ _ fun j hj => ?_
    by_cases h : j = i
    · subst h; simp
    · simpa [Function.update_of_ne h] using hj
  cases h0 : rule (Function.update v i false) <;> cases h1 : rule (Function.update v i true)
  · simp [payoff]
  · simp only [payoff, Bool.false_eq_true, ite_false, ite_true]; linarith
  · rw [hmono h0] at h1; exact absurd h1 (by simp)
  · simp [payoff]

theorem bribe_strict [DecidableEq ι] {rule : (ι → Bool) → Bool} {a b : ℝ} (hb : -a < b) {i : ι}
    {v : ι → Bool} (h0 : rule (Function.update v i false) = false)
    (h1 : rule (Function.update v i true) = true) :
    payoff a b (rule (Function.update v i false)) < payoff a b (rule (Function.update v i true)) := by
  rw [h0, h1]
  simp only [payoff, Bool.false_eq_true, ite_false, ite_true]; linarith

/-- The perfectly private scheme, which publishes the outcome and nothing else. -/
def ideal (rule : (ι → Bool) → Bool) : Scheme ι Bool Bool Unit rule where
  tr v _ := rule v
  read t := t
  correct _ _ := rfl

/-- One person, one vote, strict majority. -/
def majority (n : ℕ) (v : Fin n → Bool) : Bool := decide (n < 2 * (Finset.univ.filter fun i => v i).card)

theorem majority_monotone (n : ℕ) : MonotoneRule (majority n) := by
  intro v w h hv
  have hv' : n < 2 * (Finset.univ.filter fun i => v i).card := by simpa [majority] using hv
  have hle : (Finset.univ.filter fun i => v i).card ≤ (Finset.univ.filter fun i => w i).card := by
    refine Finset.card_le_card fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact h i hi
  have : n < 2 * (Finset.univ.filter fun i => w i).card := by omega
  simpa [majority] using this

/-- With at least three voters, the ideal scheme for majority voting satisfies the literal definition of
coercion-resistance: no transcript proves anybody's vote. -/
theorem ideal_unprovable {n : ℕ} (hn : 3 ≤ n) (v : Fin n → Bool) (i : Fin n) (b : Bool) :
    ¬ Proves (ideal (majority n)) ((ideal (majority n)).tr v ()) i b := by
  intro h
  -- the profile in which everybody but `i` votes according to the outcome and `i` votes against `b`
  set o := majority n v with ho
  have hval : majority n (Function.update (fun _ => o) i (!b)) = o := by
    have hcard : ∀ u : Fin n → Bool, (Finset.univ.filter fun j => u j).card ≤ n := fun u =>
      (Finset.card_le_univ _).trans (by simp)
    cases ho' : o with
    | true =>
      have hle : n - 1 ≤ (Finset.univ.filter fun j =>
          Function.update (fun _ : Fin n => true) i (!b) j = true).card := by
        have : Finset.univ.erase i ⊆ Finset.univ.filter fun j =>
            Function.update (fun _ : Fin n => true) i (!b) j = true := by
          intro j hj
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        have := Finset.card_le_card this
        simpa using this
      simp only [majority, decide_eq_true_eq]
      omega
    | false =>
      have hle : (Finset.univ.filter fun j =>
          Function.update (fun _ : Fin n => false) i (!b) j = true).card ≤ 1 := by
        have : (Finset.univ.filter fun j =>
            Function.update (fun _ : Fin n => false) i (!b) j = true) ⊆ {i} := by
          intro j hj
          by_contra hne
          have hne' : j ≠ i := by simpa using hne
          simp [Function.update_of_ne hne'] at hj
        simpa using Finset.card_le_card this
      simp only [majority, decide_eq_false_iff_not]
      omega
  have h1 := h (Function.update (fun _ => o) i (!b)) () hval
  simp at h1

/-- **The inference "as a result, bribery is infeasible" fails.** Under majority voting with at least
three opponents of a proposal, the ideal scheme hides every vote; without bribes "no" is weakly dominant
for everybody and the proposal fails; with a promise of `b > -a`, conditioned on the public outcome only,
"yes" is weakly dominant for everybody, strictly better when pivotal, and the proposal passes. -/
theorem unprovable_but_bribable {n : ℕ} (hn : 3 ≤ n) {a b : ℝ} (ha : a < 0) (hb : -a < b) :
    (∀ v i o, ¬ Proves (ideal (majority n)) ((ideal (majority n)).tr v ()) i o) ∧
    (∀ i v, payoff a 0 (majority n (Function.update v i true))
      ≤ payoff a 0 (majority n (Function.update v i false))) ∧
    majority n (fun _ => false) = false ∧
    (∀ i v, payoff a b (majority n (Function.update v i false))
      ≤ payoff a b (majority n (Function.update v i true))) ∧
    (∀ i v, majority n (Function.update v i false) = false →
      majority n (Function.update v i true) = true →
      payoff a b (majority n (Function.update v i false))
        < payoff a b (majority n (Function.update v i true))) ∧
    majority n (fun _ => true) = true := by
  refine ⟨fun v i o => ideal_unprovable hn v i o, fun i v => no_dominant (majority_monotone n) ha.le i v,
    by simp [majority], fun i v => bribe_dominant (majority_monotone n) hb.le i v,
    fun i v h0 h1 => bribe_strict hb h0 h1, ?_⟩
  simp only [majority, decide_eq_true_eq]
  simp
  omega

end CoercionAudit
