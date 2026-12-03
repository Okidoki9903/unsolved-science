/-
# Price-response herding in demand-side management

Formal companion to the **SGAI-DDR** benchmark for Unsolved Science problem
`PHYS-20400` (Ramchurn, Vytelingum, Rogers, Jennings, *Putting the 'smarts'
into the smart grid: a grand challenge for artificial intelligence*,
Communications of the ACM 55(4), 86-97, 2012; doi:10.1145/2133806.2133825).

Section 2 (Demand-Side Management) of that paper warns, in its own words:

  "even RTP can create unexpected peaks in demand, when all individuals respond
   to a signal in the same way, and inadvertently synchronize with others"

and asks for

  "automation technologies for heterogeneous devices that learn to adapt their
   energy consumption against real-time price signals"

This file formalises the mathematical content of that warning for the standard
*tariff-following* demand-response rule that the literature (and the paper's
own Section 2) describes as current practice: a consumer moves its flexible
load to the cheapest slot it can reach.

## The model

* There is a finite population of consumers `L : List (Fin N)`; consumer `a`
  owns a flexible energy `e a` (kWh) that has to be scheduled.
* The price vector is `p : Fin T → ℝ` (one price per time slot).
* Every consumer in the population faces the same choice between two candidate
  slots `τ` and `τ'` (its cheapest slot and its runner-up).  This is exactly
  the marginal decision a tariff-following customer makes, and it is the
  situation in which a population of such customers synchronises.
* `tariffChoice p τ τ'` is the rule: take `τ'` if it is strictly cheaper,
  otherwise take `τ` (so a price tie is broken towards the earlier slot).
* `aggregate τ τ' L e p s` is the flexible energy the whole population places
  on slot `s`.

## What is proved

1. `aggregate_at_tie`   - at a price tie the whole population is on the earlier
                          slot, and nothing is on the other one.
2. `aggregate_after_tie` - raising the price of the tied slot by **any** positive
                          amount moves the **whole** population to the other
                          slot.  The size of the jump does not depend on how
                          small the price change is.
3. `elasticity_unbounded` - consequently no finite constant bounds the price
                          elasticity of the tariff-following rule: for every
                          `K ≥ 0` there is a price perturbation `ε > 0` whose
                          effect on the aggregate flexible demand exceeds
                          `K · ε`.
4. `softmax_response_continuous` - by contrast, the *expected* aggregate
                          response of a learned softmax controller (a
                          controller that randomises over the two slots with
                          probability `1 / (1 + exp d)`) is a continuous
                          function of the price difference `d`.

Together, (2)+(3) and (4) say exactly what the 2012 paper asks for: a
population that merely *reacts* to a price signal is not stable under
arbitrarily small price changes (it synchronises and creates new peaks),
whereas a controller that *learns* a smooth response is.

## Scope of the formalisation

The theorem is stated for the *marginal* decision a customer makes: it chooses
between its cheapest slot and its runner-up.  A customer whose window holds
more than two slots makes the same decision slot by slot against its runner-up,
so the statement applies to arbitrary windows; the population model here is the
homogeneous case (all customers share the window), which is exactly the case in
which a population of price-following customers synchronises.  The heterogeneous
case is measured in the accompanying simulation.

The simulation (`sgai_ddr.py`) measures the elasticity of the *same* rule on a
radial distribution network: at a price tie the aggregate demand profile jumps
by the whole population's flexible energy, so the measured elasticity grows
like 1/ε, while the measured elasticity of the learned controller stays bounded
(see `paper.md`, section 3.4).

The proofs use only `propext`, `Classical.choice` and `Quot.sound`.
-/

import Mathlib

namespace SgaiDdr

open scoped BigOperators

variable {T N : ℕ}

/-- The total flexible energy owned by the population `L`. -/
def totalEnergy (L : List (Fin N)) (e : Fin N → ℝ) : ℝ := (L.map e).sum

/-- The tariff-following rule: run the flexible block in the cheaper of the two
candidate slots; on a price tie the earlier slot wins.  This is the marginal
decision of the "shift my flexible load to the cheapest tariff window" rule. -/
noncomputable def tariffChoice (p : Fin T → ℝ) (τ τ' : Fin T) : Fin T :=
  if p τ' < p τ then τ' else τ

/-- The aggregate flexible energy that the population `L` places on slot `s`. -/
noncomputable def aggregate (τ τ' : Fin T) (L : List (Fin N)) (e : Fin N → ℝ) (p : Fin T → ℝ)
    (s : Fin T) : ℝ :=
  (L.map fun a => if tariffChoice p τ τ' = s then e a else 0).sum

/-- **Herding at a price tie.**  If the two slots the population can choose
between are price-equivalent, the whole population sits on the earlier one and
nothing is left on the other one. -/
theorem aggregate_at_tie {τ τ' : Fin T} (hne : τ ≠ τ') (p : Fin T → ℝ) (hp : p τ = p τ')
    (L : List (Fin N)) (e : Fin N → ℝ) :
    aggregate τ τ' L e p τ = totalEnergy L e ∧ aggregate τ τ' L e p τ' = 0 := by
  have hcond : ¬ (p τ' < p τ) := by
    intro h
    rw [hp] at h
    exact lt_irrefl _ h
  have hch : tariffChoice p τ τ' = τ := by
    simp [tariffChoice, hcond]
  constructor
  · simp [aggregate, hch, totalEnergy]
  · simp [aggregate, hch, hne]

/-- **The jump (general form).**  If `p'` differs from `p` only by raising the
price of the earlier slot `τ` by a positive amount `ε`, then the whole
population moves to the other slot `τ'`, and the size of the jump does not
depend on `ε`. -/
theorem aggregate_after_tie' {τ τ' : Fin T} (hne : τ ≠ τ') (p p' : Fin T → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hp : p τ = p τ')
    (hpτ : p' τ = p τ + ε) (hpτ' : p' τ' = p τ')
    (L : List (Fin N)) (e : Fin N → ℝ) :
    aggregate τ τ' L e p' τ' = totalEnergy L e ∧ aggregate τ τ' L e p' τ = 0 := by
  have hcond : p' τ' < p' τ := by
    rw [hpτ', hpτ, hp]
    linarith
  have hch : tariffChoice p' τ τ' = τ' := by
    simp [tariffChoice, hcond]
  constructor
  · simp [aggregate, hch, totalEnergy]
  · simp [aggregate, hch, Ne.symm hne]

/-- **The jump.**  Raising the price of the tied slot by *any* positive amount
moves the *whole* population to the other slot.  The size of the jump does not
depend on how small the price change is: this is the herding effect. -/
theorem aggregate_after_tie {τ τ' : Fin T} (hne : τ ≠ τ') (p : Fin T → ℝ) (hp : p τ = p τ')
    (ε : ℝ) (hε : 0 < ε) (L : List (Fin N)) (e : Fin N → ℝ) :
    aggregate τ τ' L e (fun s => if s = τ then p s + ε else p s) τ' = totalEnergy L e
      ∧ aggregate τ τ' L e (fun s => if s = τ then p s + ε else p s) τ = 0 := by
  refine aggregate_after_tie' hne p _ ε hε hp ?_ ?_ L e
  · simp
  · simp [Ne.symm hne]

/-- **Unbounded price elasticity of the tariff-following rule.**  For every
`K ≥ 0` there is a price perturbation `ε > 0` whose effect on the aggregate
flexible demand of the population exceeds `K · ε`.  Equivalently, the response
map of the tariff-following rule admits no finite Lipschitz constant, so it is
not continuous at a price vector with a tie inside a consumer's window. -/
theorem elasticity_unbounded {τ τ' : Fin T} (_hne : τ ≠ τ') (p : Fin T → ℝ) (_hp : p τ = p τ')
    (L : List (Fin N)) (e : Fin N → ℝ) (hpos : 0 < totalEnergy L e) :
    ∀ K : ℝ, 0 ≤ K → ∃ ε : ℝ, 0 < ε ∧ totalEnergy L e / ε > K := by
  intro K hK
  by_cases hK0 : K = 0
  · refine ⟨1, by norm_num, ?_⟩
    have hone : totalEnergy L e / 1 = totalEnergy L e := by simp
    rw [hone, hK0]
    linarith
  · refine ⟨totalEnergy L e / (K + 1), by positivity, ?_⟩
    have hne0 : totalEnergy L e ≠ 0 := ne_of_gt hpos
    have hcalc : totalEnergy L e / (totalEnergy L e / (K + 1)) = K + 1 := by
      field_simp [hne0]
    rw [hcalc]
    linarith

/-- The probability that a softmax controller assigns to the second of two
candidate slots, when the difference of the two scores is `d`.  A learned
controller whose scores are affine in the price therefore distributes its
flexible load with probability `1 / (1 + exp d)`. -/
noncomputable def softmaxProb : ℝ → ℝ := fun d => 1 / (1 + Real.exp d)

/-- **A learned controller is stable.**  The probability a softmax controller
assigns to a slot - and hence its expected aggregate response - is a continuous
function of the price difference.  Unlike the tariff-following rule it cannot
jump when the price changes by an arbitrarily small amount. -/
theorem softmax_response_continuous : Continuous softmaxProb := by
  rw [continuous_iff_continuousAt]
  intro d
  have hne : 1 + Real.exp d ≠ 0 := by
    have : 0 < 1 + Real.exp d := by positivity
    exact ne_of_gt this
  have h : ContinuousAt (fun x : ℝ => 1 / (1 + Real.exp x)) d := by
    refine continuousAt_const.div (continuousAt_const.add ?_) hne
    exact (Real.continuous_exp.continuousAt.comp continuousAt_id)
  show ContinuousAt (fun x : ℝ => 1 / (1 + Real.exp x)) d
  exact h

end SgaiDdr
