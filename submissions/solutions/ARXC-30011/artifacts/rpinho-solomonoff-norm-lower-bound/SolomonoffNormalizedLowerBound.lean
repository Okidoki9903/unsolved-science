import Mathlib.Computability.RE
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Affirmative Solution to Hutter's Open Problem 4k (`\PLCBDM`, `ARXC-30011`)
## Lower Convergence Bounds for Solomonoff's Normalized Universal Measure `M_norm`

Primary source: Marcus Hutter, *Open Problems in Universal Induction & Intelligence*,
`arXiv:0907.0746v1` (June 2009), Section 4 (*Open Problems in Universal Induction*), Item `k)`
(`\label{PLCBDM}`, `main.tex`, lines 1026–1036; also Problem 2.7 in Hutter, *Universal Artificial
Intelligence*, Springer 2005):

> **k) Lower convergence bounds and defect of $M$.**
> "One can show that $M(\bar x_t|x_{<t})\geq 2^{-K(t)}$, i.e.\ the probability of making a wrong
> prediction $\bar x_t$ converges to zero slower than any computable summable function. This shows
> that, although $M$ converges rapidly to $\mu$ in a cumulative sense, occasionally, namely for
> simply describable $t$, the prediction quality is poor. An easy way to show the lower bound is to
> exploit the semimeasure defect of $M$. Do similar lower bounds hold for a proper (Solomonoff)
> normalized measure $M_{norm}$? I conjecture the answer is yes, i.e.\ the lower bound is not a
> semimeasure artifact, but ``real''."

We **prove Hutter's conjecture affirmatively in full generality** in Lean 4 + Mathlib (`v4.36.0`,
standard axioms only, zero `sorry`), grounded directly in Mathlib's partial recursive Gödel
numbering (`Mathlib.Computability.PartrecCode` / `Mathlib.Computability.RE`):

1. **Universal Prefix-Free Machine & Prefix Kolmogorov Complexity (`Section 1` & `Section 2`):**
   We construct an explicit prefix-free universal partial recursive machine
   `univPrefixMachine : BinStr →. ℕ`, prove its optimality (invariance theorem) among all
   prefix-free partial recursive machines (`univPrefixMachine_optimal`), define prefix Kolmogorov
   complexity `K : ℕ → ℕ`, and prove Kraft's inequality `∑' t : ℕ, (1 / 2 : ℝ) ^ K t ≤ 1`
   (`tsum_two_neg_K_le_one`).

2. **Lower Semicomputable Semimeasures, Universal Solomonoff Prior `M`, and Proper Normalized
   Measure `M_norm` (`Section 3`):**
   We formalize lower semicomputability via monotone computable rational approximations
   (Li & Vitányi 2008, Definition 4.3.1), construct an effective enumeration of all lower
   semicomputable semimeasures via bottom-up tree maximization with root-clamping freeze, build the
   universal Solomonoff semimeasure `solomonoffPrior` (`M`), prove its universality and strict
   positivity, and construct Solomonoff's multiplicatively normalized measure
   `solomonoffNorm M` (`M_norm`), proving `IsProperMeasure (solomonoffNorm M)` and
   `semimeasureDefect (solomonoffNorm M) z = 0` for every binary history `z`.

3. **Defect-Free Coin-Flip Continuation & Universal `2^{-K(t)}` Lower Bound (`Section 4`):**
   Using the defect-free coin-flip continuation family `coinFlipCont M t` (which follows `M` up to
   depth `t - 1` and transitions to fair coin flips with **zero semimeasure defect** at step `t`
   and beyond), we prove (`hutter_problem_4k_solomonoff_norm_two_neg_K` and
   `universal_solomonoff_norm_wrong_pred_lower_bound`) that there exists a universal constant
   `c > 0` such that for **every** infinite binary sequence `x : ℕ → Bool` and **every** time step
   `t ≥ 1`:
   `condPred (solomonoffNorm solomonoffPrior) (wrongBitAt x t) (prefixBefore x t) ≥ c * (1 / 2 : ℝ) ^ K t`.

4. **Kraft–Chaitin Theorem (via Explicit Buddy Allocator) & Slower-Than-Any-Computable-Summable
   Dominance (`Section 5` & `Section 6`):**
   We prove the online Kraft–Chaitin theorem (`kraft_chaitin`) via an explicit primitive recursive
   dyadic buddy allocator, deduce that `(1 / 2 : ℝ) ^ K t` multiplicatively dominates **every**
   lower semicomputable (and hence every computable) nonnegative summable function `s : ℕ → ℝ`
   (`two_neg_K_dominates_lsc_summable` / `two_neg_K_dominates_computable_summable`), and establish
   that `M_norm(x̄_t | x_{<t})` converges to zero **slower than every computable summable function**
   (`hutter_problem_4k_slower_than_computable_summable`). Finally, we also prove the analogous
   `Ω_x(2^{-K(t)})` bound for universal mixtures over **strictly proper computable probability
   measures** (`proper_measure_mixture_wrong_pred_lower_bound`), confirming under every
   formalization that the lower bound is genuine and not a semimeasure artifact.
-/

namespace ARXC30011

open scoped BigOperators

/-! ## Section 1: Binary Strings, Sequence Prediction Indexing, and Kraft's Inequality -/

/-- Finite binary strings `{0, 1}^*`. -/
abbrev BinStr := List Bool

/-- Infinite binary sequences `{0, 1}^∞`. -/
abbrev InfSeq := ℕ → Bool

/-- 1-indexed history prefix `x_{<t} = x_{1:t-1}` of length `t - 1` (`t ≥ 1`). -/
def prefixBefore (x : InfSeq) (t : ℕ) : BinStr :=
  (List.range (t - 1)).map x

/-- True `t`-th bit `x_t` (`1`-indexed: `x (t - 1)`). -/
def bitAt (x : InfSeq) (t : ℕ) : Bool :=
  x (t - 1)

/-- Wrong prediction `x̄_t = ¬ x_t` at step `t` (`1`-indexed). -/
def wrongBitAt (x : InfSeq) (t : ℕ) : Bool :=
  !(x (t - 1))

private lemma ite_pos {α : Type*} {P : Prop} [Decidable P] (h : P) {a b : α} :
    (if P then a else b) = a := by
  simp [h]

private lemma ite_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) {a b : α} :
    (if P then a else b) = b := by
  simp [h]

@[simp]
lemma length_prefixBefore (x : InfSeq) (t : ℕ) :
    (prefixBefore x t).length = t - 1 := by
  simp [prefixBefore]

/-- A set of binary strings is prefix-free if no two distinct members satisfy `p₁ <+: p₂`. -/
def IsPrefixFreeSet (S : Set BinStr) : Prop :=
  ∀ ⦃p₁⦄, p₁ ∈ S → ∀ ⦃p₂⦄, p₂ ∈ S → p₁ <+: p₂ → p₁ = p₂

/-- Computable boolean prefix test `p₁ <+: p₂`. -/
def isPrefixBool (p₁ p₂ : BinStr) : Bool :=
  decide (p₁.length ≤ p₂.length) && decide (p₂.take p₁.length = p₁)

lemma isPrefixBool_eq_true_iff (p₁ p₂ : BinStr) :
    isPrefixBool p₁ p₂ = true ↔ p₁ <+: p₂ := by
  unfold isPrefixBool
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, htake⟩
    refine ⟨p₂.drop p₁.length, ?_⟩
    calc p₁ ++ p₂.drop p₁.length
        = p₂.take p₁.length ++ p₂.drop p₁.length := by rw [htake]
      _ = p₂ := List.take_append_drop p₁.length p₂
  · rintro ⟨t, rfl⟩
    simp

lemma primrec_isPrefixBool : Primrec₂ isPrefixBool := by
  unfold isPrefixBool
  have hp1 : Primrec fun p : BinStr × BinStr => p.1 := Primrec.fst
  have hp2 : Primrec fun p : BinStr × BinStr => p.2 := Primrec.snd
  refine Primrec.and.comp ?_ ?_
  · exact Primrec.nat_le.decide.comp
      (Primrec.list_length.comp hp1)
      (Primrec.list_length.comp hp2)
  · exact Primrec.eq.decide.comp
      (Primrec.list_take.comp (Primrec.list_length.comp hp1) hp2)
      hp1

/-- **Kraft's Inequality for Finite Prefix-Free Sets:**
For every finite prefix-free `A : Finset BinStr`, `∑ p ∈ A, (1 / 2 : ℝ) ^ p.length ≤ 1`. -/
theorem kraft_finset_le_one (A : Finset BinStr)
    (hpf : ∀ p₁ ∈ A, ∀ p₂ ∈ A, p₁ <+: p₂ → p₁ = p₂) :
    (∑ p ∈ A, ((1 / 2 : ℝ) ^ p.length)) ≤ 1 := by
  suffices hD : ∀ D : ℕ, ∀ B : Finset BinStr,
      (∀ p ∈ B, p.length ≤ D) →
      (∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ <+: p₂ → p₁ = p₂) →
      (∑ p ∈ B, ((1 / 2 : ℝ) ^ p.length)) ≤ 1 by
    exact hD (A.sup List.length) A (fun p hp => Finset.le_sup hp) hpf
  intro D
  induction D with
  | zero =>
    intro B hlen _
    by_cases hemp : B = ∅
    · subst hemp; simp
    · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.2 hemp
      have hsub : B = {[]} := by
        ext p
        simp only [Finset.mem_singleton]
        constructor
        · intro hp
          exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlen p hp))
        · rintro rfl
          have hp₀_nil : p₀ = [] :=
            List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlen p₀ hp₀))
          rwa [← hp₀_nil]
      rw [hsub]
      simp
  | succ D ih =>
    intro B hlen hBpf
    by_cases hnil : ([] : BinStr) ∈ B
    · have hsub : B = {[]} := by
        ext p
        simp only [Finset.mem_singleton]
        exact ⟨fun hp => (hBpf [] hnil p hp (List.nil_prefix)).symm, fun hp => hp ▸ hnil⟩
      rw [hsub]
      simp
    · -- Split `B` into strings starting with `false` vs `true`
      let B0 : Finset BinStr := (B.filter (fun p => p.head? == some false)).image List.tail
      let B1 : Finset BinStr := (B.filter (fun p => p.head? == some true)).image List.tail
      have hsplit_mem : ∀ p ∈ B, p = false :: p.tail ∨ p = true :: p.tail := by
        intro p hp
        rcases p with _ | ⟨b, q⟩
        · exact False.elim (hnil hp)
        · cases b
          · exact Or.inl rfl
          · exact Or.inr rfl
      have hB0_len : ∀ q ∈ B0, q.length ≤ D := by
        intro q hq
        rcases Finset.mem_image.1 hq with ⟨p, hp_filt, rfl⟩
        have hpB := (Finset.mem_filter.1 hp_filt).1
        rcases p with _ | ⟨b, t⟩
        · exact False.elim (hnil hpB)
        · have := hlen (b :: t) hpB
          simp at this ⊢; omega
      have hB1_len : ∀ q ∈ B1, q.length ≤ D := by
        intro q hq
        rcases Finset.mem_image.1 hq with ⟨p, hp_filt, rfl⟩
        have hpB := (Finset.mem_filter.1 hp_filt).1
        rcases p with _ | ⟨b, t⟩
        · exact False.elim (hnil hpB)
        · have := hlen (b :: t) hpB
          simp at this ⊢; omega
      have hB0_pf : ∀ q₁ ∈ B0, ∀ q₂ ∈ B0, q₁ <+: q₂ → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ hpre
        rcases Finset.mem_image.1 hq₁ with ⟨p₁, hp₁f, rfl⟩
        rcases Finset.mem_image.1 hq₂ with ⟨p₂, hp₂f, rfl⟩
        rcases Finset.mem_filter.1 hp₁f with ⟨hp₁B, hh₁⟩
        rcases Finset.mem_filter.1 hp₂f with ⟨hp₂B, hh₂⟩
        rcases p₁ with _ | ⟨b₁, t₁⟩; · simp at hh₁
        rcases p₂ with _ | ⟨b₂, t₂⟩; · simp at hh₂
        simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at hh₁ hh₂
        subst hh₁; subst hh₂
        have heq := hBpf _ hp₁B _ hp₂B (List.cons_prefix_cons.2 ⟨rfl, hpre⟩)
        simpa using heq
      have hB1_pf : ∀ q₁ ∈ B1, ∀ q₂ ∈ B1, q₁ <+: q₂ → q₁ = q₂ := by
        intro q₁ hq₁ q₂ hq₂ hpre
        rcases Finset.mem_image.1 hq₁ with ⟨p₁, hp₁f, rfl⟩
        rcases Finset.mem_image.1 hq₂ with ⟨p₂, hp₂f, rfl⟩
        rcases Finset.mem_filter.1 hp₁f with ⟨hp₁B, hh₁⟩
        rcases Finset.mem_filter.1 hp₂f with ⟨hp₂B, hh₂⟩
        rcases p₁ with _ | ⟨b₁, t₁⟩; · simp at hh₁
        rcases p₂ with _ | ⟨b₂, t₂⟩; · simp at hh₂
        simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at hh₁ hh₂
        subst hh₁; subst hh₂
        have heq := hBpf _ hp₁B _ hp₂B (List.cons_prefix_cons.2 ⟨rfl, hpre⟩)
        simpa using heq
      have hsum0 : (∑ p ∈ B.filter (fun p => p.head? == some false), ((1 / 2 : ℝ) ^ p.length)) =
          (1 / 2 : ℝ) * ∑ q ∈ B0, ((1 / 2 : ℝ) ^ q.length) := by
        dsimp only [B0]
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpB := (Finset.mem_filter.1 hp).1
          rcases p with _ | ⟨b, t⟩
          · exact False.elim (hnil hpB)
          · simp [pow_succ, mul_comm]
        · intro p₁ hp₁ p₂ hp₂ htail
          rcases Finset.mem_filter.1 hp₁ with ⟨_, hh₁⟩
          rcases Finset.mem_filter.1 hp₂ with ⟨_, hh₂⟩
          rcases p₁ with _ | ⟨b₁, t₁⟩; · simp at hh₁
          rcases p₂ with _ | ⟨b₂, t₂⟩; · simp at hh₂
          simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at hh₁ hh₂
          simp only [List.tail_cons] at htail
          rw [hh₁, hh₂, htail]
      have hsum1 : (∑ p ∈ B.filter (fun p => p.head? == some true), ((1 / 2 : ℝ) ^ p.length)) =
          (1 / 2 : ℝ) * ∑ q ∈ B1, ((1 / 2 : ℝ) ^ q.length) := by
        dsimp only [B1]
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hp => ?_
          have hpB := (Finset.mem_filter.1 hp).1
          rcases p with _ | ⟨b, t⟩
          · exact False.elim (hnil hpB)
          · simp [pow_succ, mul_comm]
        · intro p₁ hp₁ p₂ hp₂ htail
          rcases Finset.mem_filter.1 hp₁ with ⟨_, hh₁⟩
          rcases Finset.mem_filter.1 hp₂ with ⟨_, hh₂⟩
          rcases p₁ with _ | ⟨b₁, t₁⟩; · simp at hh₁
          rcases p₂ with _ | ⟨b₂, t₂⟩; · simp at hh₂
          simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at hh₁ hh₂
          simp only [List.tail_cons] at htail
          rw [hh₁, hh₂, htail]
      have hpart : B = B.filter (fun p => p.head? == some false) ∪
          B.filter (fun p => p.head? == some true) := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, beq_iff_eq]
        constructor
        · intro hp
          rcases hsplit_mem p hp with h0 | h1
          · left; refine ⟨hp, ?_⟩; rw [h0]; rfl
          · right; refine ⟨hp, ?_⟩; rw [h1]; rfl
        · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      have hdisj : Disjoint (B.filter (fun p => p.head? == some false))
          (B.filter (fun p => p.head? == some true)) := by
        refine Finset.disjoint_left.2 fun p h0 h1 => ?_
        have e0 := (Finset.mem_filter.1 h0).2
        have e1 := (Finset.mem_filter.1 h1).2
        simp only [beq_iff_eq] at e0 e1
        rw [e0] at e1
        cases e1
      have ih0 := ih B0 hB0_len hB0_pf
      have ih1 := ih B1 hB1_len hB1_pf
      calc (∑ p ∈ B, ((1 / 2 : ℝ) ^ p.length))
          = (∑ p ∈ B.filter (fun p => p.head? == some false), ((1 / 2 : ℝ) ^ p.length)) +
            (∑ p ∈ B.filter (fun p => p.head? == some true), ((1 / 2 : ℝ) ^ p.length)) := by
            conv_lhs => rw [hpart]
            exact Finset.sum_union hdisj
        _ = (1 / 2 : ℝ) * (∑ q ∈ B0, ((1 / 2 : ℝ) ^ q.length)) +
            (1 / 2 : ℝ) * (∑ q ∈ B1, ((1 / 2 : ℝ) ^ q.length)) := by
            rw [hsum0, hsum1]
        _ ≤ (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 := by linarith
        _ = 1 := by ring

/-! ## Section 2: Prefix-Free Universal Machine & Prefix Kolmogorov Complexity `K(t)` -/

/-- A partial recursive binary-program machine `U : BinStr →. ℕ` whose halting domain is prefix-free. -/
def IsPrefixFreeMachine (U : BinStr →. ℕ) : Prop :=
  Partrec U ∧ IsPrefixFreeSet { p : BinStr | (U p).Dom }

/-- Helper: `replicateTrue e` (`1^e`) and `replicateFalse e` (`0^e`) via `List.range` for trivial `Primrec`. -/
def replicateTrue (e : ℕ) : BinStr := (List.range e).map (fun _ => true)
def replicateFalse (e : ℕ) : BinStr := (List.range e).map (fun _ => false)

@[simp] lemma length_replicateTrue (e : ℕ) : (replicateTrue e).length = e := by simp [replicateTrue]
@[simp] lemma length_replicateFalse (e : ℕ) : (replicateFalse e).length = e := by simp [replicateFalse]

lemma replicateTrue_zero : replicateTrue 0 = [] := rfl
lemma replicateFalse_zero : replicateFalse 0 = [] := rfl

lemma replicateTrue_succ_eq_cons (e : ℕ) : replicateTrue (e + 1) = true :: replicateTrue e := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rcases i with _ | i <;> simp [replicateTrue]

lemma replicateFalse_succ_eq_cons (e : ℕ) : replicateFalse (e + 1) = false :: replicateFalse e := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rcases i with _ | i <;> simp [replicateFalse]

lemma primrec_replicateTrue : Primrec replicateTrue :=
  Primrec.list_map Primrec.list_range (Primrec.const true).to₂

lemma primrec_replicateFalse : Primrec replicateFalse :=
  Primrec.list_map Primrec.list_range (Primrec.const false).to₂

/-- Self-delimiting unary-prefix code `1^e 0 p` for `(e, p) : ℕ × BinStr`. -/
def selfDelimPair (e : ℕ) (p : BinStr) : BinStr :=
  replicateTrue e ++ (false :: p)

@[simp]
lemma length_selfDelimPair (e : ℕ) (p : BinStr) :
    (selfDelimPair e p).length = e + 1 + p.length := by
  simp [selfDelimPair]; omega

/-- Decoder for `selfDelimPair`: counts leading `true`s, expects a `false` separator, returns rest. -/
def decodeSelfDelim (w : BinStr) : Option (ℕ × BinStr) :=
  let lead := w.takeWhile (fun b => b)
  match w.dropWhile (fun b => b) with
  | false :: p => some (lead.length, p)
  | _ => none

lemma primrec_decodeSelfDelim : Primrec decodeSelfDelim := by
  have hlead : Primrec (fun w : BinStr => (w.takeWhile (fun b => b)).length) :=
    Primrec.list_length.comp (Primrec.list_takeWhile Primrec.id)
  have hdrop : Primrec (fun w : BinStr => w.dropWhile (fun b => b)) :=
    Primrec.list_dropWhile Primrec.id
  have h := Primrec.list_casesOn hdrop (Primrec.const (none : Option (ℕ × BinStr)))
    (Primrec.to₂ (Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.const (none : Option (ℕ × BinStr)))
      (Primrec.option_some.comp (Primrec₂.pair.comp (hlead.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))))
  refine h.of_eq fun w => ?_
  unfold decodeSelfDelim
  dsimp only
  rcases w.dropWhile (fun b => b) with _ | ⟨b, p⟩
  · rfl
  · cases b <;> rfl

lemma decodeSelfDelim_selfDelimPair (e : ℕ) (p : BinStr) :
    decodeSelfDelim (selfDelimPair e p) = some (e, p) := by
  have hall : ∀ k : ℕ, ∀ r : BinStr,
      (replicateTrue k ++ (false :: r)).takeWhile (fun b => b) = replicateTrue k ∧
      (replicateTrue k ++ (false :: r)).dropWhile (fun b => b) = false :: r := by
    intro k
    induction k with
    | zero =>
      intro r
      simp [replicateTrue_zero]
    | succ k ih =>
      intro r
      rw [replicateTrue_succ_eq_cons, List.cons_append]
      simp [List.takeWhile, List.dropWhile, (ih r).1, (ih r).2]
  unfold decodeSelfDelim selfDelimPair
  dsimp only
  rw [(hall e p).1, (hall e p).2]
  dsimp only
  rw [length_replicateTrue]

lemma eq_selfDelimPair_of_decodeSelfDelim {w : BinStr} {e : ℕ} {p : BinStr}
    (h : decodeSelfDelim w = some (e, p)) : w = selfDelimPair e p := by
  unfold decodeSelfDelim at h
  generalize hd : w.dropWhile (fun b => b) = rest at h
  rcases rest with _ | ⟨b, q⟩
  · simp at h
  · cases b
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hsplit : w.takeWhile (fun b => b) ++ w.dropWhile (fun b => b) = w :=
        List.takeWhile_append_dropWhile
      rw [hd] at hsplit
      have hlead_eq : ∀ l : BinStr, (∀ b ∈ l, b = true) → l = replicateTrue l.length := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons x xs ih =>
          intro hall
          have hx : x = true := hall x List.mem_cons_self
          subst hx
          simp only [List.length_cons, replicateTrue_succ_eq_cons, List.cons.injEq, true_and]
          exact ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
      have hall_true_aux : ∀ l : BinStr, ∀ b ∈ l.takeWhile (fun x => x), b = true := by
        intro l
        induction l with
        | nil => simp [List.takeWhile]
        | cons x xs ih =>
          cases x
          · simp [List.takeWhile]
          · simp only [List.takeWhile, List.mem_cons]
            rintro b (rfl | hb)
            · rfl
            · exact ih b hb
      have hall_true : ∀ b ∈ w.takeWhile (fun b => b), b = true := hall_true_aux w
      unfold selfDelimPair
      rw [← hlead_eq _ hall_true]
      exact hsplit.symm
    · simp at h

lemma selfDelimPair_prefix_iff {e₁ e₂ : ℕ} {p₁ p₂ : BinStr} :
    selfDelimPair e₁ p₁ <+: selfDelimPair e₂ p₂ ↔ e₁ = e₂ ∧ p₁ <+: p₂ := by
  constructor
  · induction e₁ generalizing e₂ with
    | zero =>
      rcases e₂ with _ | e₂
      · simp [selfDelimPair, replicateTrue_zero]
      · simp [selfDelimPair, replicateTrue_zero, replicateTrue_succ_eq_cons]
    | succ e₁ ih =>
      rcases e₂ with _ | e₂
      · simp [selfDelimPair, replicateTrue_zero, replicateTrue_succ_eq_cons]
      · intro hpre
        simp only [selfDelimPair, replicateTrue_succ_eq_cons, List.cons_append,
          List.cons_prefix_cons, true_and] at hpre
        rcases ih hpre with ⟨rfl, hp⟩
        exact ⟨rfl, hp⟩
  · rintro ⟨rfl, hp⟩
    rcases hp with ⟨t, rfl⟩
    exact ⟨t, by simp [selfDelimPair, List.append_assoc]⟩

/-- Stage-`n` prefix-free filter for an arbitrary `c : Nat.Partrec.Code`:
decodes `m < n` as `(k, p) : ℕ × BinStr`; if `c.evaln k (encode p) = some y` and `decode y = some out`,
accepts `(p, out)` provided `p` is incomparable with all previously accepted programs. -/
def prefixTrimStep (c : Nat.Partrec.Code) (m : ℕ) (acc : List (BinStr × ℕ)) : List (BinStr × ℕ) :=
  match Encodable.decode (α := ℕ × BinStr) m with
  | none => acc
  | some (k, p) =>
    match Nat.Partrec.Code.evaln k c (Encodable.encode p) with
    | none => acc
    | some y =>
      match Encodable.decode (α := ℕ) y with
      | none => acc
      | some out =>
        if acc.all (fun py => !isPrefixBool py.1 p && !isPrefixBool p py.1) then
          acc ++ [(p, out)]
        else acc

def prefixTrimAccepted (c : Nat.Partrec.Code) : ℕ → List (BinStr × ℕ)
  | 0 => []
  | n + 1 => prefixTrimStep c n (prefixTrimAccepted c n)

lemma primrec_prefixTrimStep :
    Primrec fun x : Nat.Partrec.Code × (ℕ × List (BinStr × ℕ)) =>
      prefixTrimStep x.1 x.2.1 x.2.2 := by
  have hc : Primrec fun x : Nat.Partrec.Code × (ℕ × List (BinStr × ℕ)) => x.1 := Primrec.fst
  have hm : Primrec fun x : Nat.Partrec.Code × (ℕ × List (BinStr × ℕ)) => x.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hacc : Primrec fun x : Nat.Partrec.Code × (ℕ × List (BinStr × ℕ)) => x.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hc' := hc.comp (Primrec.fst : Primrec (Prod.fst : (Nat.Partrec.Code × (ℕ × List (BinStr × ℕ))) × (ℕ × BinStr) → _))
  have hacc' := hacc.comp (Primrec.fst : Primrec (Prod.fst : (Nat.Partrec.Code × (ℕ × List (BinStr × ℕ))) × (ℕ × BinStr) → _))
  have hk : Primrec fun z : (Nat.Partrec.Code × (ℕ × List (BinStr × ℕ))) × (ℕ × BinStr) => z.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hp : Primrec fun z : (Nat.Partrec.Code × (ℕ × List (BinStr × ℕ))) × (ℕ × BinStr) => z.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hevaln : Primrec fun z : (Nat.Partrec.Code × (ℕ × List (BinStr × ℕ))) × (ℕ × BinStr) =>
      Nat.Partrec.Code.evaln z.2.1 z.1.1 (Encodable.encode z.2.2) :=
    Nat.Partrec.Code.primrec_evaln.comp
      (Primrec₂.pair.comp (Primrec₂.pair.comp hk hc') (Primrec.encode.comp hp))
  have hacc'' := hacc'.comp (Primrec.fst : Primrec (Prod.fst : ((Nat.Partrec.Code × (ℕ × List (BinStr × ℕ))) × (ℕ × BinStr)) × ℕ → _))
  have hp'' := hp.comp (Primrec.fst : Primrec (Prod.fst : ((Nat.Partrec.Code × (ℕ × List (BinStr × ℕ))) × (ℕ × BinStr)) × ℕ → _))
  have hy : Primrec fun w : ((Nat.Partrec.Code × (ℕ × List (BinStr × ℕ))) × (ℕ × BinStr)) × ℕ => w.2 := Primrec.snd
  have hacc3 := hacc''.comp (Primrec.fst : Primrec (Prod.fst : (((Nat.Partrec.Code × (ℕ × List (BinStr × ℕ))) × (ℕ × BinStr)) × ℕ) × ℕ → _))
  have hp3 := hp''.comp (Primrec.fst : Primrec (Prod.fst : (((Nat.Partrec.Code × (ℕ × List (BinStr × ℕ))) × (ℕ × BinStr)) × ℕ) × ℕ → _))
  have hout : Primrec fun w : (((Nat.Partrec.Code × (ℕ × List (BinStr × ℕ))) × (ℕ × BinStr)) × ℕ) × ℕ => w.2 := Primrec.snd
  have hpred : Primrec fun z : (List (BinStr × ℕ) × BinStr) × (BinStr × ℕ) =>
      !isPrefixBool z.2.1 z.1.2 && !isPrefixBool z.1.2 z.2.1 := by
    have hpy1 : Primrec fun z : (List (BinStr × ℕ) × BinStr) × (BinStr × ℕ) => z.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hpw : Primrec fun z : (List (BinStr × ℕ) × BinStr) × (BinStr × ℕ) => z.1.2 :=
      Primrec.snd.comp Primrec.fst
    exact Primrec.and.comp
      (Primrec.not.comp (primrec_isPrefixBool.comp hpy1 hpw))
      (Primrec.not.comp (primrec_isPrefixBool.comp hpw hpy1))
  have hall_pair : Primrec fun ap : List (BinStr × ℕ) × BinStr =>
      ap.1.all (fun py => !isPrefixBool py.1 ap.2 && !isPrefixBool ap.2 py.1) :=
    Primrec.list_all Primrec.fst hpred.to₂
  have hall := hall_pair.comp (Primrec₂.pair.comp hacc3 hp3)
  have hbody := Primrec.option_casesOn ((Primrec.decode (α := ℕ × BinStr)).comp hm) hacc
    (Primrec.to₂ (Primrec.option_casesOn hevaln hacc'
      (Primrec.to₂ (Primrec.option_casesOn ((Primrec.decode (α := ℕ)).comp hy) hacc''
        (Primrec.to₂ (Primrec.cond hall
          (Primrec.list_concat.comp hacc3 (Primrec₂.pair.comp hp3 hout))
          hacc3))))))
  refine hbody.of_eq fun x => ?_
  unfold prefixTrimStep
  dsimp only
  rcases Encodable.decode (α := ℕ × BinStr) x.2.1 with _ | ⟨k, p⟩
  · rfl
  dsimp only
  rcases Nat.Partrec.Code.evaln k x.1 (Encodable.encode p) with _ | y
  · rfl
  dsimp only
  rcases Encodable.decode (α := ℕ) y with _ | out
  · rfl
  dsimp only
  cases x.2.2.all (fun py => !isPrefixBool py.1 p && !isPrefixBool p py.1) <;> rfl

lemma primrec_prefixTrimAccepted : Primrec₂ prefixTrimAccepted := by
  have h := Primrec.nat_rec'
    (Primrec.snd : Primrec (Prod.snd : Nat.Partrec.Code × ℕ → ℕ))
    (Primrec.const ([] : List (BinStr × ℕ)))
    (Primrec.to₂ (primrec_prefixTrimStep.comp
      (Primrec₂.pair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))
  refine h.of_eq ?_
  rintro ⟨c, n⟩
  dsimp only
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixTrimAccepted, ih]

/-- Incomparability and nodup-keys invariant for `prefixTrimAccepted c n`. -/
lemma prefixTrimAccepted_inv (c : Nat.Partrec.Code) (n : ℕ) :
    (∀ py₁ ∈ prefixTrimAccepted c n, ∀ py₂ ∈ prefixTrimAccepted c n,
      py₁.1 <+: py₂.1 → py₁ = py₂) ∧
    (∀ py ∈ prefixTrimAccepted c n, ∃ k, Encodable.encode py.2 ∈ c.evaln k (Encodable.encode py.1)) := by
  induction n with
  | zero => simp [prefixTrimAccepted]
  | succ n ih =>
    rcases ih with ⟨hpf, hev⟩
    simp only [prefixTrimAccepted, prefixTrimStep]
    rcases hd : Encodable.decode (α := ℕ × BinStr) n with _ | ⟨k, p⟩
    · dsimp only; exact ⟨hpf, hev⟩
    dsimp only
    rcases he : Nat.Partrec.Code.evaln k c (Encodable.encode p) with _ | y
    · dsimp only; exact ⟨hpf, hev⟩
    dsimp only
    rcases hy : Encodable.decode (α := ℕ) y with _ | out
    · dsimp only; exact ⟨hpf, hev⟩
    dsimp only
    by_cases hall : (prefixTrimAccepted c n).all
        (fun py => !isPrefixBool py.1 p && !isPrefixBool p py.1) = true
    · rw [ite_pos hall]
      have hall_mem : ∀ py ∈ prefixTrimAccepted c n, ¬ (py.1 <+: p) ∧ ¬ (p <+: py.1) := by
        intro py hpy
        have h1 := List.all_eq_true.1 hall py hpy
        simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          isPrefixBool_eq_true_iff] at h1
        exact h1
      refine ⟨?_, ?_⟩
      · intro py₁ h₁ py₂ h₂ hpre
        simp only [List.mem_append, List.mem_singleton] at h₁ h₂
        rcases h₁ with h₁ | rfl <;> rcases h₂ with h₂ | rfl
        · exact hpf py₁ h₁ py₂ h₂ hpre
        · exact False.elim ((hall_mem py₁ h₁).1 hpre)
        · exact False.elim ((hall_mem py₂ h₂).2 hpre)
        · rfl
      · intro py hpy
        simp only [List.mem_append, List.mem_singleton] at hpy
        rcases hpy with hpy | rfl
        · exact hev py hpy
        · have hy_enc : Encodable.encode out = y := by
            simpa [Encodable.decode_nat] using Option.some.inj hy.symm
          exact ⟨k, hy_enc ▸ he⟩
    · rw [ite_neg hall]
      exact ⟨hpf, hev⟩

lemma prefixTrimAccepted_sublist {c : Nat.Partrec.Code} {n₁ n₂ : ℕ} (hle : n₁ ≤ n₂) :
    ∃ tail, prefixTrimAccepted c n₂ = prefixTrimAccepted c n₁ ++ tail := by
  induction hle with
  | refl => exact ⟨[], by simp⟩
  | step _ ih =>
    rcases ih with ⟨tail, htail⟩
    simp only [prefixTrimAccepted, prefixTrimStep]
    rcases Encodable.decode (α := ℕ × BinStr) _ with _ | ⟨k, p⟩
    · dsimp only; exact ⟨tail, htail⟩
    dsimp only
    rcases Nat.Partrec.Code.evaln k c (Encodable.encode p) with _ | y
    · dsimp only; exact ⟨tail, htail⟩
    dsimp only
    rcases Encodable.decode (α := ℕ) y with _ | out
    · dsimp only; exact ⟨tail, htail⟩
    dsimp only
    split_ifs
    · exact ⟨tail ++ [(p, out)], by rw [htail, List.append_assoc]⟩
    · exact ⟨tail, htail⟩

lemma lookup_append_of_mem {α β : Type*} [BEq α] [LawfulBEq α]
    {l tail : List (α × β)} {a : α} {b : β}
    (hl : List.lookup a l = some b) :
    List.lookup a (l ++ tail) = some b := by
  induction l with
  | nil => simp at hl
  | cons hd tl ih =>
    simp only [List.cons_append, List.lookup] at hl ⊢
    cases h : a == hd.1
    · rw [h] at hl; exact ih hl
    · rw [h] at hl; exact hl

lemma mem_of_lookup_eq_some {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {a : α} {b : β} (h : List.lookup a l = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.lookup] at h
    cases heq : a == hd.1
    · rw [heq] at h
      exact List.mem_cons_of_mem _ (ih h)
    · rw [heq] at h
      simp only [Option.some.injEq] at h
      have ha : a = hd.1 := beq_iff_eq.1 heq
      rcases hd with ⟨x, y⟩
      dsimp only at ha h
      subst ha; subst h
      exact List.mem_cons_self

lemma lookup_eq_some_of_mem_unique {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {a : α} {b : β}
    (hmem : (a, b) ∈ l)
    (huniq : ∀ py₁ ∈ l, ∀ py₂ ∈ l, py₁.1 = py₂.1 → py₁ = py₂) :
    List.lookup a l = some b := by
  induction l with
  | nil => simp at hmem
  | cons hd tl ih =>
    simp only [List.lookup]
    by_cases ha : a = hd.1
    · have heq := huniq (a, b) hmem hd List.mem_cons_self ha
      rcases hd with ⟨x, y⟩
      injection heq with _ hb
      subst ha; subst hb
      simp
    · have hbeq : (a == hd.1) = false := beq_eq_false_iff_ne.2 ha
      rw [hbeq]
      rcases List.mem_cons.1 hmem with rfl | htl
      · exact False.elim (ha rfl)
      · exact ih htl (fun p₁ hp₁ p₂ hp₂ =>
          huniq p₁ (List.mem_cons_of_mem _ hp₁) p₂ (List.mem_cons_of_mem _ hp₂))

lemma lookup_instBEq_eq {α β : Type*} [DecidableEq α] [BEq α] [LawfulBEq α]
    (a : α) (l : List (α × β)) :
    @List.lookup α β _ a l = @List.lookup α β instBEqOfDecidableEq a l := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.lookup]
    by_cases h : a = hd.1
    · have h1 : (a == hd.1) = true := beq_iff_eq.2 h
      have h2 : (@BEq.beq α instBEqOfDecidableEq a hd.1) = true := decide_eq_true h
      rw [h1, h2]
    · have h1 : (a == hd.1) = false := beq_eq_false_iff_ne.2 h
      have h2 : (@BEq.beq α instBEqOfDecidableEq a hd.1) = false := decide_eq_false h
      rw [h1, h2, ih]

/-- Prefix-free partial recursive machine induced by `c : Nat.Partrec.Code`. -/
def trimmedMachine (c : Nat.Partrec.Code) (p : BinStr) : Part ℕ :=
  Nat.rfindOpt (fun n => List.lookup p (prefixTrimAccepted c n))

lemma trimmedMachine_lookup_mono (c : Nat.Partrec.Code) (p : BinStr)
    {n₁ n₂ : ℕ} {out : ℕ} (hle : n₁ ≤ n₂)
    (h : List.lookup p (prefixTrimAccepted c n₁) = some out) :
    List.lookup p (prefixTrimAccepted c n₂) = some out := by
  rcases prefixTrimAccepted_sublist (c := c) hle with ⟨tail, htail⟩
  rw [htail]
  exact lookup_append_of_mem h

lemma mem_trimmedMachine_iff (c : Nat.Partrec.Code) (p : BinStr) (out : ℕ) :
    out ∈ trimmedMachine c p ↔ ∃ n, List.lookup p (prefixTrimAccepted c n) = some out := by
  unfold trimmedMachine
  exact Nat.rfindOpt_mono (fun hle h => trimmedMachine_lookup_mono c p hle h)

lemma isPrefixFreeMachine_trimmedMachine (c : Nat.Partrec.Code) :
    IsPrefixFreeMachine (trimmedMachine c) := by
  refine ⟨?_, ?_⟩
  · -- `Partrec (trimmedMachine c)` via `Partrec.rfindOpt`
    unfold trimmedMachine
    refine Partrec.rfindOpt (Computable₂.mk ?_)
    refine Primrec.to_comp ?_
    exact (Primrec.listLookup.comp
      (Primrec.fst : Primrec (Prod.fst : BinStr × ℕ → BinStr))
      (primrec_prefixTrimAccepted.comp (Primrec.const c) Primrec.snd)).of_eq
      fun pn => (lookup_instBEq_eq _ _).symm
  · intro p₁ hp₁ p₂ hp₂ hpre
    rcases Part.dom_iff_mem.1 hp₁ with ⟨y₁, hy₁⟩
    rcases Part.dom_iff_mem.1 hp₂ with ⟨y₂, hy₂⟩
    rcases (mem_trimmedMachine_iff c p₁ y₁).1 hy₁ with ⟨n₁, hn₁⟩
    rcases (mem_trimmedMachine_iff c p₂ y₂).1 hy₂ with ⟨n₂, hn₂⟩
    let N := max n₁ n₂
    have hN₁ := trimmedMachine_lookup_mono c p₁ (le_max_left n₁ n₂) hn₁
    have hN₂ := trimmedMachine_lookup_mono c p₂ (le_max_right n₁ n₂) hn₂
    have hm₁ := mem_of_lookup_eq_some hN₁
    have hm₂ := mem_of_lookup_eq_some hN₂
    have heq := (prefixTrimAccepted_inv c N).1 (p₁, y₁) hm₁ (p₂, y₂) hm₂ hpre
    exact congrArg Prod.fst heq

/-- Every prefix-free partial recursive machine `U : BinStr →. ℕ` equals `trimmedMachine c`
for some `c : Nat.Partrec.Code`. -/
lemma exists_code_trimmedMachine_eq {U : BinStr →. ℕ} (hU : IsPrefixFreeMachine U) :
    ∃ c : Nat.Partrec.Code, trimmedMachine c = U := by
  rcases hU with ⟨hpart, hpf⟩
  have hnat : Nat.Partrec (fun n => Part.bind (Encodable.decode₂ BinStr n) fun p => (U p).map Encodable.encode) :=
    Partrec.bind_decode₂_iff.1 hpart
  rcases Nat.Partrec.Code.exists_code.1 hnat with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  funext p
  apply Part.ext
  intro out
  rw [mem_trimmedMachine_iff]
  have hc_eval : ∀ q : BinStr, c.eval (Encodable.encode q) = (U q).map Encodable.encode := by
    intro q
    rw [congrFun hc (Encodable.encode q), Encodable.decode₂_encode]
    simp
  constructor
  · rintro ⟨n, hlook⟩
    have hmem := mem_of_lookup_eq_some hlook
    rcases (prefixTrimAccepted_inv c n).2 (p, out) hmem with ⟨k, hk⟩
    have hev := Nat.Partrec.Code.evaln_sound hk
    rw [hc_eval p, Part.mem_map_iff] at hev
    rcases hev with ⟨out', hout', henc⟩
    have : out' = out := Encodable.encode_injective henc
    rwa [← this]
  · intro hout
    have hev : Encodable.encode out ∈ c.eval (Encodable.encode p) := by
      rw [hc_eval p, Part.mem_map_iff]
      exact ⟨out, hout, rfl⟩
    rcases (Nat.Partrec.Code.evaln_complete.1 hev) with ⟨k, hk⟩
    let m := Encodable.encode (k, p)
    -- Check stage `m + 1`: either `p` was already in `prefixTrimAccepted c m` or gets added at `m + 1`!
    by_cases halready : ∃ py ∈ prefixTrimAccepted c m, py.1 = p
    · rcases halready with ⟨⟨p', out'⟩, hmem', rfl⟩
      rcases (prefixTrimAccepted_inv c m).2 (p', out') hmem' with ⟨k', hk'⟩
      have hev' := Nat.Partrec.Code.evaln_sound hk'
      rw [hc_eval p', Part.mem_map_iff] at hev'
      rcases hev' with ⟨out₂, hout₂, henc₂⟩
      have hout_eq1 : out₂ = out' := Encodable.encode_injective henc₂
      have hout_eq2 : out' = out := Part.mem_unique (hout_eq1 ▸ hout₂) hout
      subst hout_eq2
      refine ⟨m, lookup_eq_some_of_mem_unique hmem' fun py₁ h₁ py₂ h₂ heq1 => ?_⟩
      exact (prefixTrimAccepted_inv c m).1 py₁ h₁ py₂ h₂ (heq1 ▸ List.prefix_refl _)
    · refine ⟨m + 1, ?_⟩
      have hall_incomp : (prefixTrimAccepted c m).all
          (fun py => !isPrefixBool py.1 p && !isPrefixBool p py.1) = true := by
        rw [List.all_eq_true]
        intro py hpy
        rcases (prefixTrimAccepted_inv c m).2 py hpy with ⟨k', hk'⟩
        have hev' := Nat.Partrec.Code.evaln_sound hk'
        rw [hc_eval py.1, Part.mem_map_iff] at hev'
        rcases hev' with ⟨y', hy', _⟩
        have hdom_py : (U py.1).Dom := Part.dom_iff_mem.2 ⟨_, hy'⟩
        have hdom_p : (U p).Dom := Part.dom_iff_mem.2 ⟨_, hout⟩
        have hne : py.1 ≠ p := fun heq => halready ⟨py, hpy, heq⟩
        have hnp1 : ¬ (py.1 <+: p) := fun h1 => hne (hpf hdom_py hdom_p h1)
        have hnp2 : ¬ (p <+: py.1) := fun h2 => hne (hpf hdom_p hdom_py h2).symm
        have hb1 : isPrefixBool py.1 p = false :=
          Bool.eq_false_iff.2 (fun h => hnp1 ((isPrefixBool_eq_true_iff _ _).1 h))
        have hb2 : isPrefixBool p py.1 = false :=
          Bool.eq_false_iff.2 (fun h => hnp2 ((isPrefixBool_eq_true_iff _ _).1 h))
        simp [hb1, hb2]
      have hstep : prefixTrimAccepted c (m + 1) = prefixTrimAccepted c m ++ [(p, out)] := by
        have hdec_m : Encodable.decode (α := ℕ × BinStr) m = some (k, p) :=
          Encodable.encodek (k, p)
        have hk_opt : Nat.Partrec.Code.evaln k c (Encodable.encode p) = some (Encodable.encode out) := hk
        have hdec_out : Encodable.decode (α := ℕ) (Encodable.encode out) = some out :=
          Encodable.encodek out
        simp only [prefixTrimAccepted, prefixTrimStep, hdec_m, hk_opt, hdec_out]
        exact ite_pos hall_incomp
      have hmem_m1 : (p, out) ∈ prefixTrimAccepted c (m + 1) := by
        rw [hstep]; simp
      refine lookup_eq_some_of_mem_unique hmem_m1 fun py₁ h₁ py₂ h₂ heq1 => ?_
      exact (prefixTrimAccepted_inv c (m + 1)).1 py₁ h₁ py₂ h₂ (heq1 ▸ List.prefix_refl _)

/-- **Universal Prefix-Free Partial Recursive Machine `univPrefixMachine`:**
`univPrefixMachine (1^e 0 p) = trimmedMachine (ofNatCode e) p`. -/
def univPrefixMachine (w : BinStr) : Part ℕ :=
  match decodeSelfDelim w with
  | none => Part.none
  | some (e, p) => trimmedMachine (Nat.Partrec.Code.ofNatCode e) p

theorem isPrefixFreeMachine_univPrefixMachine : IsPrefixFreeMachine univPrefixMachine := by
  refine ⟨?_, ?_⟩
  · -- `Partrec univPrefixMachine` via `Partrec.rfindOpt`
    have heq : univPrefixMachine = fun w : BinStr =>
        Nat.rfindOpt (fun n =>
          match decodeSelfDelim w with
          | none => none
          | some (e, p) => List.lookup p (prefixTrimAccepted (Nat.Partrec.Code.ofNatCode e) n)) := by
      funext w
      unfold univPrefixMachine
      cases h : decodeSelfDelim w with
      | none =>
        apply Part.ext; intro y
        constructor
        · rintro ⟨hdom, _⟩; exact False.elim hdom
        · intro hy
          rcases Nat.rfindOpt_spec hy with ⟨n, hn⟩
          cases hn
      | some ep =>
        rfl
    rw [heq]
    refine Partrec.rfindOpt (Computable₂.mk (Primrec.to_comp ?_))
    have hn : Primrec fun x : (BinStr × ℕ) × (ℕ × BinStr) => x.1.2 :=
      Primrec.snd.comp Primrec.fst
    have he : Primrec fun x : (BinStr × ℕ) × (ℕ × BinStr) => x.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hp : Primrec fun x : (BinStr × ℕ) × (ℕ × BinStr) => x.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hcode : Primrec (fun x : (BinStr × ℕ) × (ℕ × BinStr) =>
        Nat.Partrec.Code.ofNatCode x.2.1) :=
      (Primrec.ofNat Nat.Partrec.Code).comp he
    have hprim := Primrec.option_casesOn
      (primrec_decodeSelfDelim.comp (Primrec.fst : Primrec (Prod.fst : BinStr × ℕ → BinStr)))
      (Primrec.const (none : Option ℕ))
      (Primrec.to₂ (Primrec.listLookup.comp hp (primrec_prefixTrimAccepted.comp hcode hn)))
    refine hprim.of_eq fun wn => ?_
    dsimp only
    rcases decodeSelfDelim wn.1 with _ | ⟨e, p⟩
    · rfl
    · exact (lookup_instBEq_eq _ _).symm
  · intro w₁ hw₁ w₂ hw₂ hpre
    change (univPrefixMachine w₁).Dom at hw₁
    change (univPrefixMachine w₂).Dom at hw₂
    unfold univPrefixMachine at hw₁ hw₂
    rcases hd₁ : decodeSelfDelim w₁ with _ | ⟨e₁, p₁⟩
    · rw [hd₁] at hw₁; exact False.elim hw₁
    rcases hd₂ : decodeSelfDelim w₂ with _ | ⟨e₂, p₂⟩
    · rw [hd₂] at hw₂; exact False.elim hw₂
    rw [hd₁] at hw₁; rw [hd₂] at hw₂
    dsimp only at hw₁ hw₂
    have hw₁_eq := eq_selfDelimPair_of_decodeSelfDelim hd₁
    have hw₂_eq := eq_selfDelimPair_of_decodeSelfDelim hd₂
    rw [hw₁_eq, hw₂_eq] at hpre ⊢
    rcases selfDelimPair_prefix_iff.1 hpre with ⟨rfl, hp_pre⟩
    have hp_eq := (isPrefixFreeMachine_trimmedMachine (Nat.Partrec.Code.ofNatCode e₁)).2 hw₁ hw₂ hp_pre
    rw [hp_eq]

/-- Simple prefix-free unary decoder `1^t 0 ↦ t` showing `univPrefixMachine` halts on every `t : ℕ`. -/
def unaryPrefixMachine (w : BinStr) : Part ℕ :=
  match decodeSelfDelim w with
  | some (t, []) => Part.some t
  | _ => Part.none

lemma isPrefixFreeMachine_unaryPrefixMachine : IsPrefixFreeMachine unaryPrefixMachine := by
  refine ⟨?_, ?_⟩
  · have heq : unaryPrefixMachine = fun w =>
        Part.ofOption (match decodeSelfDelim w with | some (t, []) => some t | _ => none) := by
      funext w
      unfold unaryPrefixMachine
      rcases decodeSelfDelim w with _ | ⟨t, p⟩
      · rfl
      · rcases p with _ | _ <;> rfl
    rw [heq]
    refine Computable.ofOption (Primrec.to_comp ?_)
    have hprim := Primrec.option_casesOn primrec_decodeSelfDelim (Primrec.const (none : Option ℕ))
      (Primrec.to₂ (Primrec.list_casesOn
        ((Primrec.snd : Primrec (Prod.snd : ℕ × BinStr → BinStr)).comp Primrec.snd)
        (Primrec.option_some.comp ((Primrec.fst : Primrec (Prod.fst : ℕ × BinStr → ℕ)).comp Primrec.snd))
        (Primrec.to₂ (Primrec.const (none : Option ℕ)))))
    refine hprim.of_eq fun w => ?_
    dsimp only
    rcases decodeSelfDelim w with _ | ⟨t, p⟩
    · rfl
    · rcases p with _ | _ <;> rfl
  · intro w₁ hw₁ w₂ hw₂ hpre
    change (unaryPrefixMachine w₁).Dom at hw₁
    change (unaryPrefixMachine w₂).Dom at hw₂
    unfold unaryPrefixMachine at hw₁ hw₂
    rcases hd₁ : decodeSelfDelim w₁ with _ | ⟨t₁, p₁⟩; · rw [hd₁] at hw₁; exact False.elim hw₁
    rcases p₁ with _ | _; swap; · rw [hd₁] at hw₁; exact False.elim hw₁
    rcases hd₂ : decodeSelfDelim w₂ with _ | ⟨t₂, p₂⟩; · rw [hd₂] at hw₂; exact False.elim hw₂
    rcases p₂ with _ | _; swap; · rw [hd₂] at hw₂; exact False.elim hw₂
    have hw₁_eq := eq_selfDelimPair_of_decodeSelfDelim hd₁
    have hw₂_eq := eq_selfDelimPair_of_decodeSelfDelim hd₂
    rw [hw₁_eq, hw₂_eq] at hpre ⊢
    rcases selfDelimPair_prefix_iff.1 hpre with ⟨rfl, _⟩
    rfl

lemma univPrefixMachine_surjective (t : ℕ) : ∃ w : BinStr, t ∈ univPrefixMachine w := by
  rcases exists_code_trimmedMachine_eq isPrefixFreeMachine_unaryPrefixMachine with ⟨c, hc⟩
  refine ⟨selfDelimPair (Encodable.encode c) (selfDelimPair t []), ?_⟩
  unfold univPrefixMachine
  rw [decodeSelfDelim_selfDelimPair]
  dsimp only
  have hof : Nat.Partrec.Code.ofNatCode (Encodable.encode c) = c := by
    change Denumerable.ofNat Nat.Partrec.Code (Encodable.encode c) = c
    exact Denumerable.ofNat_encode c
  rw [hof, hc]
  unfold unaryPrefixMachine
  rw [decodeSelfDelim_selfDelimPair]
  exact Part.mem_some t

/-- Prefix complexity with respect to a machine `U : BinStr →. ℕ`. -/
noncomputable def prefixComplexityOf (U : BinStr →. ℕ) (t : ℕ) : ℕ :=
  sInf { ℓ : ℕ | ∃ p : BinStr, t ∈ U p ∧ p.length = ℓ }

/-- **Prefix Kolmogorov Complexity `K(t)`** relative to `univPrefixMachine`. -/
noncomputable def K (t : ℕ) : ℕ :=
  prefixComplexityOf univPrefixMachine t

lemma K_spec_exists_prog (t : ℕ) :
    ∃ p : BinStr, t ∈ univPrefixMachine p ∧ p.length = K t := by
  rcases univPrefixMachine_surjective t with ⟨w, hw⟩
  have hne : ({ ℓ : ℕ | ∃ p : BinStr, t ∈ univPrefixMachine p ∧ p.length = ℓ }).Nonempty :=
    ⟨w.length, w, hw, rfl⟩
  exact Nat.sInf_mem hne

lemma K_le_of_mem_univPrefixMachine {t : ℕ} {p : BinStr} (hp : t ∈ univPrefixMachine p) :
    K t ≤ p.length :=
  Nat.sInf_le ⟨p, hp, rfl⟩

/-- **Invariance / Optimality Theorem for `K`:**
`univPrefixMachine` is additively optimal over all prefix-free partial recursive machines. -/
theorem univPrefixMachine_optimal {U : BinStr →. ℕ} (hU : IsPrefixFreeMachine U) :
    ∃ c_U : ℕ, ∀ t : ℕ, ∀ p : BinStr, t ∈ U p → K t ≤ p.length + c_U := by
  rcases exists_code_trimmedMachine_eq hU with ⟨c, hc⟩
  refine ⟨Encodable.encode c + 1, fun t p hp => ?_⟩
  have hmem : t ∈ univPrefixMachine (selfDelimPair (Encodable.encode c) p) := by
    unfold univPrefixMachine
    rw [decodeSelfDelim_selfDelimPair]
    dsimp only
    have hof : Nat.Partrec.Code.ofNatCode (Encodable.encode c) = c :=
      Denumerable.ofNat_encode c
    rw [hof, hc]
    exact hp
  calc K t ≤ (selfDelimPair (Encodable.encode c) p).length := K_le_of_mem_univPrefixMachine hmem
    _ = p.length + (Encodable.encode c + 1) := by rw [length_selfDelimPair]; ring

/-- **Kraft's Inequality for Prefix Kolmogorov Complexity `K(t)`:**
`∑' t : ℕ, (1 / 2 : ℝ) ^ K t ≤ 1`, and the series is summable. -/
theorem summable_two_neg_K_and_tsum_le_one :
    Summable (fun t : ℕ => ((1 / 2 : ℝ) ^ K t)) ∧
    (∑' t : ℕ, ((1 / 2 : ℝ) ^ K t)) ≤ 1 := by
  let prog : ℕ → BinStr := fun t => Classical.choose (K_spec_exists_prog t)
  have hprog_mem : ∀ t, t ∈ univPrefixMachine (prog t) :=
    fun t => (Classical.choose_spec (K_spec_exists_prog t)).1
  have hprog_len : ∀ t, (prog t).length = K t :=
    fun t => (Classical.choose_spec (K_spec_exists_prog t)).2
  have hprog_inj : Function.Injective prog := by
    intro t₁ t₂ heq
    have hm₁ := hprog_mem t₁
    have hm₂ := hprog_mem t₂
    rw [heq] at hm₁
    exact Part.mem_unique hm₁ hm₂
  have hfin : ∀ F : Finset ℕ, (∑ t ∈ F, ((1 / 2 : ℝ) ^ K t)) ≤ 1 := by
    intro F
    have hrew : (∑ t ∈ F, ((1 / 2 : ℝ) ^ K t)) =
        ∑ p ∈ F.image prog, ((1 / 2 : ℝ) ^ p.length) := by
      rw [Finset.sum_image (fun _ _ _ _ h => hprog_inj h)]
      refine Finset.sum_congr rfl fun t _ => by rw [hprog_len t]
    rw [hrew]
    refine kraft_finset_le_one (F.image prog) ?_
    intro p₁ hp₁ p₂ hp₂ hpre
    rcases Finset.mem_image.1 hp₁ with ⟨t₁, _, rfl⟩
    rcases Finset.mem_image.1 hp₂ with ⟨t₂, _, rfl⟩
    exact isPrefixFreeMachine_univPrefixMachine.2
      (Part.dom_iff_mem.2 ⟨_, hprog_mem t₁⟩)
      (Part.dom_iff_mem.2 ⟨_, hprog_mem t₂⟩) hpre
  have hnonneg : ∀ t : ℕ, 0 ≤ ((1 / 2 : ℝ) ^ K t) := fun _ => by positivity
  have hsum : Summable (fun t : ℕ => ((1 / 2 : ℝ) ^ K t)) :=
    summable_of_sum_le hnonneg hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-! ## Section 3: Lower Semicomputable Semimeasures, Universal Solomonoff Prior `M`, and `M_norm` -/

/-- Nonnegative rational representation `(num, denMinusOne)` encoding `num / (denMinusOne + 1)`. -/
abbrev RatCode := ℕ × ℕ

/-- Real evaluation of `q : RatCode`. -/
noncomputable def evalRat (q : RatCode) : ℝ :=
  (q.1 : ℝ) / ((q.2 + 1 : ℕ) : ℝ)

lemma evalRat_nonneg (q : RatCode) : 0 ≤ evalRat q := by
  unfold evalRat
  positivity

def ratZero : RatCode := (0, 0)
def ratOne : RatCode := (1, 0)

@[simp] lemma evalRat_ratZero : evalRat ratZero = 0 := by simp [evalRat, ratZero]
@[simp] lemma evalRat_ratOne : evalRat ratOne = 1 := by simp [evalRat, ratOne]

def ratAdd (p q : RatCode) : RatCode :=
  (p.1 * (q.2 + 1) + q.1 * (p.2 + 1), (p.2 + 1) * (q.2 + 1) - 1)

def ratMul (p q : RatCode) : RatCode :=
  (p.1 * q.1, (p.2 + 1) * (q.2 + 1) - 1)

def ratLeBool (p q : RatCode) : Bool :=
  decide (p.1 * (q.2 + 1) ≤ q.1 * (p.2 + 1))

def ratMax (p q : RatCode) : RatCode :=
  cond (ratLeBool p q) q p

def powTwoNat : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 * powTwoNat k

lemma powTwoNat_eq (k : ℕ) : powTwoNat k = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [powTwoNat, ih, pow_succ']

lemma primrec_powTwoNat : Primrec powTwoNat := by
  have h := Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.to₂ (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))
  refine h.of_eq fun k => ?_
  dsimp only [id]
  induction k with
  | zero => rfl
  | succ k ih => rw [powTwoNat, ← ih]

def ratHalfPow (k : ℕ) : RatCode := (1, powTwoNat k - 1)

lemma primrec_ratHalfPow : Primrec ratHalfPow :=
  Primrec₂.pair.comp (Primrec.const 1)
    (Primrec.nat_sub.comp primrec_powTwoNat (Primrec.const 1))

lemma evalRat_ratHalfPow (k : ℕ) : evalRat (ratHalfPow k) = ((1 / 2 : ℝ) ^ k) := by
  unfold evalRat ratHalfPow
  rw [powTwoNat_eq]
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
  have hsub : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel hpos
  rw [hsub]
  simp [one_div, inv_pow]

lemma evalRat_ratAdd (p q : RatCode) : evalRat (ratAdd p q) = evalRat p + evalRat q := by
  unfold evalRat ratAdd
  have hpos : 1 ≤ (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hsub : (p.2 + 1) * (q.2 + 1) - 1 + 1 = (p.2 + 1) * (q.2 + 1) := Nat.sub_add_cancel hpos
  rw [hsub]
  have hp : ((p.2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hq : ((q.2 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma evalRat_ratMul (p q : RatCode) : evalRat (ratMul p q) = evalRat p * evalRat q := by
  unfold evalRat ratMul
  have hpos : 1 ≤ (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hsub : (p.2 + 1) * (q.2 + 1) - 1 + 1 = (p.2 + 1) * (q.2 + 1) := Nat.sub_add_cancel hpos
  rw [hsub]
  push_cast
  rw [div_mul_div_comm]

lemma ratLeBool_eq_true_iff (p q : RatCode) :
    ratLeBool p q = true ↔ evalRat p ≤ evalRat q := by
  unfold ratLeBool evalRat
  rw [decide_eq_true_eq]
  have hp : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := by positivity
  have hq : (0 : ℝ) < ((q.2 + 1 : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hp hq]
  exact_mod_cast Iff.rfl

lemma evalRat_ratMax (p q : RatCode) : evalRat (ratMax p q) = max (evalRat p) (evalRat q) := by
  unfold ratMax
  cases h : ratLeBool p q
  · simp only [Bool.cond_false]
    have hnot : ¬ evalRat p ≤ evalRat q := fun hle => by
      rw [(ratLeBool_eq_true_iff p q).2 hle] at h; cases h
    exact (max_eq_left (le_of_not_ge hnot)).symm
  · simp only [Bool.cond_true]
    exact (max_eq_right ((ratLeBool_eq_true_iff p q).1 h)).symm

lemma primrec_ratAdd : Primrec₂ ratAdd := by
  unfold ratAdd
  have p1 : Primrec fun pq : RatCode × RatCode => pq.1.1 := Primrec.fst.comp Primrec.fst
  have p2 : Primrec fun pq : RatCode × RatCode => pq.1.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have q1 : Primrec fun pq : RatCode × RatCode => pq.2.1 := Primrec.fst.comp Primrec.snd
  have q2 : Primrec fun pq : RatCode × RatCode => pq.2.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec₂.pair.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp p1 q2) (Primrec.nat_mul.comp q1 p2))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp p2 q2) (Primrec.const 1))

lemma primrec_ratMul : Primrec₂ ratMul := by
  unfold ratMul
  have p1 : Primrec fun pq : RatCode × RatCode => pq.1.1 := Primrec.fst.comp Primrec.fst
  have p2 : Primrec fun pq : RatCode × RatCode => pq.1.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have q1 : Primrec fun pq : RatCode × RatCode => pq.2.1 := Primrec.fst.comp Primrec.snd
  have q2 : Primrec fun pq : RatCode × RatCode => pq.2.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec₂.pair.comp
    (Primrec.nat_mul.comp p1 q1)
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp p2 q2) (Primrec.const 1))

lemma primrec_ratLeBool : Primrec₂ ratLeBool := by
  unfold ratLeBool
  have p1 : Primrec fun pq : RatCode × RatCode => pq.1.1 := Primrec.fst.comp Primrec.fst
  have p2 : Primrec fun pq : RatCode × RatCode => pq.1.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have q1 : Primrec fun pq : RatCode × RatCode => pq.2.1 := Primrec.fst.comp Primrec.snd
  have q2 : Primrec fun pq : RatCode × RatCode => pq.2.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_le.decide.comp (Primrec.nat_mul.comp p1 q2) (Primrec.nat_mul.comp q1 p2)

lemma primrec_ratMax : Primrec₂ ratMax := by
  unfold ratMax
  exact Primrec.cond primrec_ratLeBool Primrec.snd Primrec.fst

def ratSumList (L : List RatCode) : RatCode :=
  L.foldr ratAdd ratZero

lemma primrec_ratSumList : Primrec ratSumList :=
  Primrec.list_foldr Primrec.id (Primrec.const ratZero)
    (Primrec.to₂ (primrec_ratAdd.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

lemma evalRat_ratSumList (L : List RatCode) :
    evalRat (ratSumList L) = (L.map evalRat).sum := by
  induction L with
  | nil => simp [ratSumList]
  | cons hd tl ih =>
    rw [ratSumList, List.foldr_cons, ← ratSumList, evalRat_ratAdd, List.map_cons, List.sum_cons, ih]

def ratMaxList (L : List RatCode) : RatCode :=
  L.foldr ratMax ratZero

lemma primrec_ratMaxList : Primrec ratMaxList :=
  Primrec.list_foldr Primrec.id (Primrec.const ratZero)
    (Primrec.to₂ (primrec_ratMax.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

lemma evalRat_le_ratMaxList {L : List RatCode} {q : RatCode} (hq : q ∈ L) :
    evalRat q ≤ evalRat (ratMaxList L) := by
  induction L with
  | nil => simp at hq
  | cons hd tl ih =>
    simp only [ratMaxList, List.foldr_cons, evalRat_ratMax]
    rcases List.mem_cons.1 hq with rfl | htl
    · exact le_max_left _ _
    · exact le_trans (ih htl) (le_max_right _ _)

lemma evalRat_ratMaxList_le {L : List RatCode} {B : ℝ} (h0 : 0 ≤ B)
    (hall : ∀ q ∈ L, evalRat q ≤ B) :
    evalRat (ratMaxList L) ≤ B := by
  induction L with
  | nil => simpa [ratMaxList] using h0
  | cons hd tl ih =>
    simp only [ratMaxList, List.foldr_cons, evalRat_ratMax]
    exact max_le (hall hd List.mem_cons_self)
      (ih fun q hq => hall q (List.mem_cons_of_mem _ hq))

/-- **Lower Semicomputable Function (Li & Vitányi 2008, Definition 4.3.1):**
A nonnegative real function `f : α → ℝ` is lower semicomputable if there exists a computable
rational approximation `φ : α × ℕ → RatCode` monotone in `s : ℕ` converging pointwise to `f`. -/
def LowerSemicomputable {α : Type*} [Primcodable α] (f : α → ℝ) : Prop :=
  (∀ x, 0 ≤ f x) ∧
  ∃ φ : α × ℕ → RatCode,
    Computable φ ∧
    (∀ x, Monotone (fun s => evalRat (φ (x, s)))) ∧
    (∀ x, Filter.Tendsto (fun s => evalRat (φ (x, s))) Filter.atTop (nhds (f x)))

lemma monotone_le_limit {g : ℕ → ℝ} {L : ℝ} (hmono : Monotone g)
    (htend : Filter.Tendsto g Filter.atTop (nhds L)) (s : ℕ) :
    g s ≤ L := by
  by_contra hgt
  have hlt : L < g s := lt_of_not_ge hgt
  have hev : ∀ᶠ k in Filter.atTop, g k < (L + g s) / 2 :=
    htend.eventually (gt_mem_nhds (by linarith))
  rcases Filter.eventually_atTop.1 hev with ⟨N, hN⟩
  have hge : g s ≤ g (max s N) := hmono (le_max_left s N)
  have hlt' : g (max s N) < (L + g s) / 2 := hN (max s N) (le_max_right s N)
  linarith

/-- `t ↦ (1 / 2 : ℝ) ^ K t` is lower semicomputable. -/
theorem lowerSemicomputable_two_neg_K :
    LowerSemicomputable (fun t : ℕ => ((1 / 2 : ℝ) ^ K t)) := by
  refine ⟨fun _ => by positivity, ?_⟩
  rcases exists_code_trimmedMachine_eq isPrefixFreeMachine_univPrefixMachine with ⟨cU, hcU⟩
  let stepItem (t s m : ℕ) : RatCode :=
    match Encodable.decode (α := BinStr) m with
    | none => ratZero
    | some p =>
      match List.lookup p (prefixTrimAccepted cU s) with
      | none => ratZero
      | some out => if decide (out = t) then ratHalfPow p.length else ratZero
  let φ : ℕ × ℕ → RatCode := fun ts =>
    ratMaxList ((List.range ts.2).map (fun m => stepItem ts.1 ts.2 m))
  have hstep_prim : Primrec fun x : (ℕ × ℕ) × ℕ => stepItem x.1.1 x.1.2 x.2 := by
    have ht : Primrec fun y : ((ℕ × ℕ) × ℕ) × BinStr => y.1.1.1 :=
      (Primrec.fst.comp Primrec.fst).comp Primrec.fst
    have hs : Primrec fun y : ((ℕ × ℕ) × ℕ) × BinStr => y.1.1.2 :=
      (Primrec.snd.comp Primrec.fst).comp Primrec.fst
    have hp : Primrec fun y : ((ℕ × ℕ) × ℕ) × BinStr => y.2 := Primrec.snd
    have hlook := (Primrec.listLookup.comp hp
      (primrec_prefixTrimAccepted.comp (Primrec.const cU) hs)).of_eq
      fun y => (lookup_instBEq_eq _ _).symm
    have ht' : Primrec fun z : (((ℕ × ℕ) × ℕ) × BinStr) × ℕ => z.1.1.1.1 := ht.comp Primrec.fst
    have hp' : Primrec fun z : (((ℕ × ℕ) × ℕ) × BinStr) × ℕ => z.1.2 := hp.comp Primrec.fst
    have hout : Primrec fun z : (((ℕ × ℕ) × ℕ) × BinStr) × ℕ => z.2 := Primrec.snd
    have hprim := Primrec.option_casesOn
      ((Primrec.decode (α := BinStr)).comp (Primrec.snd : Primrec (Prod.snd : (ℕ × ℕ) × ℕ → ℕ)))
      (Primrec.const ratZero)
      (Primrec.to₂ (Primrec.option_casesOn hlook (Primrec.const ratZero)
        (Primrec.to₂ (Primrec.cond (Primrec.eq.decide.comp hout ht')
          (primrec_ratHalfPow.comp (Primrec.list_length.comp hp'))
          (Primrec.const ratZero)))))
    refine hprim.of_eq fun x => ?_
    dsimp only [stepItem]
    rcases Encodable.decode (α := BinStr) x.2 with _ | p
    · rfl
    dsimp only
    rcases List.lookup p (prefixTrimAccepted cU x.1.2) with _ | out
    · rfl
    dsimp only
    cases decide (out = x.1.1) <;> rfl
  have hφ_comp : Computable φ := by
    refine Primrec.to_comp ?_
    exact primrec_ratMaxList.comp
      (Primrec.list_map (Primrec.list_range.comp Primrec.snd) (Primrec.to₂ hstep_prim))
  have hφ_le : ∀ t s, evalRat (φ (t, s)) ≤ (1 / 2 : ℝ) ^ K t := by
    intro t s
    refine evalRat_ratMaxList_le (by positivity) ?_
    intro q hq
    rcases List.mem_map.1 hq with ⟨m, _, rfl⟩
    dsimp only [stepItem]
    rcases hp : Encodable.decode (α := BinStr) m with _ | p
    · rw [evalRat_ratZero]; positivity
    dsimp only
    rcases hl : List.lookup p (prefixTrimAccepted cU s) with _ | out
    · dsimp only; rw [evalRat_ratZero]; positivity
    dsimp only
    by_cases heq : out = t
    · simp only [heq, decide_true, ↓reduceIte, evalRat_ratHalfPow]
      have hmem : t ∈ trimmedMachine cU p :=
        (mem_trimmedMachine_iff cU p t).2 ⟨s, heq ▸ hl⟩
      rw [hcU] at hmem
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (K_le_of_mem_univPrefixMachine hmem)
    · simp only [heq, decide_false, Bool.false_eq_true, ↓reduceIte, evalRat_ratZero]
      positivity
  refine ⟨φ, hφ_comp, ?_, ?_⟩
  · -- Monotonicity in `s`
    intro t s₁ s₂ hle
    refine evalRat_ratMaxList_le (evalRat_nonneg _) ?_
    intro q hq
    rcases List.mem_map.1 hq with ⟨m, hm, rfl⟩
    have hm₂ : m < s₂ := lt_of_lt_of_le (List.mem_range.1 hm) hle
    have hmem₂ : stepItem t s₂ m ∈ (List.range s₂).map (fun m => stepItem t s₂ m) :=
      List.mem_map.2 ⟨m, List.mem_range.2 hm₂, rfl⟩
    refine le_trans ?_ (evalRat_le_ratMaxList hmem₂)
    dsimp only [stepItem]
    rcases Encodable.decode (α := BinStr) m with _ | p
    · exact le_rfl
    dsimp only
    rcases hl₁ : List.lookup p (prefixTrimAccepted cU s₁) with _ | out
    · dsimp only; rw [evalRat_ratZero]; exact evalRat_nonneg _
    · dsimp only; rw [trimmedMachine_lookup_mono cU p hle hl₁]
  · -- Eventually constant at `(1 / 2) ^ K t`!
    intro t
    rcases K_spec_exists_prog t with ⟨p₀, hp₀, hlen₀⟩
    rw [← hcU, mem_trimmedMachine_iff] at hp₀
    rcases hp₀ with ⟨s₀, hs₀⟩
    let S := max (s₀ + 1) (Encodable.encode p₀ + 1)
    refine tendsto_atTop_of_eventually_const (i₀ := S) fun s hs => ?_
    apply le_antisymm (hφ_le t s)
    have hm_lt : Encodable.encode p₀ < s := by omega
    have hs_ge : s₀ ≤ s := by omega
    have hlook_s := trimmedMachine_lookup_mono cU p₀ hs_ge hs₀
    have hmem_map : stepItem t s (Encodable.encode p₀) ∈
        (List.range s).map (fun m => stepItem t s m) :=
      List.mem_map.2 ⟨Encodable.encode p₀, List.mem_range.2 hm_lt, rfl⟩
    have hval : evalRat (stepItem t s (Encodable.encode p₀)) = (1 / 2 : ℝ) ^ K t := by
      simp [stepItem, Encodable.encodek, hlook_s, evalRat_ratHalfPow, hlen₀]
    rw [← hval]
    exact evalRat_le_ratMaxList hmem_map

/-- **Cylinder Semimeasure on `{0, 1}^*`:**
`ν([]) ≤ 1`, `ν(z) ≥ 0`, and `ν(z0) + ν(z1) ≤ ν(z)`. -/
def IsSemimeasure (ν : BinStr → ℝ) : Prop :=
  (∀ z, 0 ≤ ν z) ∧ ν [] ≤ 1 ∧ ∀ z, ν (z ++ [false]) + ν (z ++ [true]) ≤ ν z

/-- **Proper Probability Measure on `{0, 1}^*`:**
`μ([]) = 1`, `μ(z) ≥ 0`, and `μ(z0) + μ(z1) = μ(z)` (zero semimeasure defect everywhere). -/
def IsProperMeasure (μ : BinStr → ℝ) : Prop :=
  (∀ z, 0 ≤ μ z) ∧ μ [] = 1 ∧ ∀ z, μ (z ++ [false]) + μ (z ++ [true]) = μ z

/-- Semimeasure defect `ν(z) - (ν(z0) + ν(z1))` at history `z`. -/
def semimeasureDefect (ν : BinStr → ℝ) (z : BinStr) : ℝ :=
  ν z - (ν (z ++ [false]) + ν (z ++ [true]))

lemma isSemimeasure_of_isProperMeasure {μ : BinStr → ℝ} (hμ : IsProperMeasure μ) :
    IsSemimeasure μ :=
  ⟨hμ.1, le_of_eq hμ.2.1, fun z => le_of_eq (hμ.2.2 z)⟩

lemma semimeasureDefect_eq_zero_of_isProperMeasure {μ : BinStr → ℝ}
    (hμ : IsProperMeasure μ) (z : BinStr) :
    semimeasureDefect μ z = 0 := by
  unfold semimeasureDefect
  linarith [hμ.2.2 z]

lemma semimeasure_le_one {ν : BinStr → ℝ} (hν : IsSemimeasure ν) (z : BinStr) :
    ν z ≤ 1 := by
  induction z using List.reverseRecOn with
  | nil => exact hν.2.1
  | append_singleton z b ih =>
    have h0 := hν.1 (z ++ [false])
    have h1 := hν.1 (z ++ [true])
    have hsum := hν.2.2 z
    cases b <;> linarith

/-! ### Effective Enumeration of All Lower Semicomputable Semimeasures -/

/-- Single item `(z, j)` at stage `s` from `c : Nat.Partrec.Code`. -/
def rawCodeItem (c : Nat.Partrec.Code) (s : ℕ) (z : BinStr) (j : ℕ) : RatCode :=
  match Nat.Partrec.Code.evaln s c (Encodable.encode (z, j)) with
  | none => ratZero
  | some y => (Encodable.decode (α := RatCode) y).getD ratZero

/-- Raw stage-`s` lookup from `c : Nat.Partrec.Code` on `(z, j)` for `j ≤ s`. -/
def rawCodeVal (c : Nat.Partrec.Code) (s : ℕ) (z : BinStr) : RatCode :=
  ratMaxList ((List.range (s + 1)).map (rawCodeItem c s z))

lemma primrec_rawCodeVal :
    Primrec fun x : (Nat.Partrec.Code × ℕ) × BinStr => rawCodeVal x.1.1 x.1.2 x.2 := by
  unfold rawCodeVal
  have hs : Primrec fun x : (Nat.Partrec.Code × ℕ) × BinStr => x.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hitem : Primrec fun xj : ((Nat.Partrec.Code × ℕ) × BinStr) × ℕ =>
      rawCodeItem xj.1.1.1 xj.1.1.2 xj.1.2 xj.2 := by
    have hc' : Primrec fun xj : ((Nat.Partrec.Code × ℕ) × BinStr) × ℕ => xj.1.1.1 :=
      (Primrec.fst.comp Primrec.fst).comp Primrec.fst
    have hs' : Primrec fun xj : ((Nat.Partrec.Code × ℕ) × BinStr) × ℕ => xj.1.1.2 :=
      (Primrec.snd.comp Primrec.fst).comp Primrec.fst
    have hz' : Primrec fun xj : ((Nat.Partrec.Code × ℕ) × BinStr) × ℕ => xj.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hj : Primrec fun xj : ((Nat.Partrec.Code × ℕ) × BinStr) × ℕ => xj.2 := Primrec.snd
    have hevn := Nat.Partrec.Code.primrec_evaln.comp
      (Primrec₂.pair.comp (Primrec₂.pair.comp hs' hc')
        (Primrec.encode.comp (Primrec₂.pair.comp hz' hj)))
    have hp := Primrec.option_casesOn hevn (Primrec.const ratZero)
      (Primrec.to₂ (Primrec.option_getD.comp
        ((Primrec.decode (α := RatCode)).comp Primrec.snd) (Primrec.const ratZero)))
    refine hp.of_eq fun xj => ?_
    unfold rawCodeItem
    dsimp only
    rcases Nat.Partrec.Code.evaln xj.1.1.2 xj.1.1.1 (Encodable.encode (xj.1.2, xj.2)) with _ | y <;> rfl
  exact primrec_ratMaxList.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp hs)) (Primrec.to₂ hitem))

lemma rawCodeVal_mono (c : Nat.Partrec.Code) (z : BinStr) :
    Monotone (fun s => evalRat (rawCodeVal c s z)) := by
  intro s₁ s₂ hle
  refine evalRat_ratMaxList_le (evalRat_nonneg _) ?_
  intro q hq
  rcases List.mem_map.1 hq with ⟨j, hj, rfl⟩
  have hj₂ : j < s₂ + 1 := lt_of_lt_of_le (List.mem_range.1 hj) (Nat.add_le_add_right hle 1)
  have hmem₂ : rawCodeItem c s₂ z j ∈ (List.range (s₂ + 1)).map (rawCodeItem c s₂ z) :=
    List.mem_map.2 ⟨j, List.mem_range.2 hj₂, rfl⟩
  refine le_trans ?_ (evalRat_le_ratMaxList hmem₂)
  unfold rawCodeItem
  rcases he₁ : Nat.Partrec.Code.evaln s₁ c (Encodable.encode (z, j)) with _ | y
  · dsimp only; rw [evalRat_ratZero]; exact evalRat_nonneg _
  · dsimp only; rw [Nat.Partrec.Code.evaln_mono hle he₁]

/-- Bottom-up depth-`s` semimeasure tree maximization (`uTree (c, s) z`):
`0` for `|z| > s`, `rawCodeVal c s z` at depth `s`, and `max(raw, child0 + child1)` for `|z| < s`. -/
def uTreeAux (c : Nat.Partrec.Code) (s : ℕ) : ℕ → BinStr → RatCode
  | 0, z => if z.length ≤ s then rawCodeVal c s z else ratZero
  | rem + 1, z =>
    if z.length < s then
      ratMax (rawCodeVal c s z)
        (ratAdd (uTreeAux c s rem (z ++ [false])) (uTreeAux c s rem (z ++ [true])))
    else if z.length = s then rawCodeVal c s z
    else ratZero

def uTree (cs : Nat.Partrec.Code × ℕ) (z : BinStr) : RatCode :=
  uTreeAux cs.1 cs.2 (cs.2 - z.length) z

lemma uTreeAux_indep (c : Nat.Partrec.Code) (s : ℕ) :
    ∀ rem₁ rem₂ z, s - z.length ≤ rem₁ → s - z.length ≤ rem₂ →
      uTreeAux c s rem₁ z = uTreeAux c s rem₂ z := by
  intro rem₁
  induction rem₁ with
  | zero =>
    intro rem₂ z h1 _
    rcases rem₂ with _ | rem₂
    · rfl
    · simp only [uTreeAux]
      by_cases hlt : z.length < s
      · omega
      · rw [ite_neg hlt]
        by_cases heq : z.length = s
        · simp [heq]
        · have hgt : ¬ z.length ≤ s := by omega
          simp [heq, hgt]
  | succ rem₁ ih =>
    intro rem₂ z h1 h2
    rcases rem₂ with _ | rem₂
    · simp only [uTreeAux]
      by_cases hlt : z.length < s
      · omega
      · rw [ite_neg hlt]
        by_cases heq : z.length = s
        · simp [heq]
        · have hgt : ¬ z.length ≤ s := by omega
          simp [heq, hgt]
    · simp only [uTreeAux]
      by_cases hlt : z.length < s
      · rw [ite_pos hlt, ite_pos hlt]
        have hlen0 : (z ++ [false]).length = z.length + 1 := by simp
        have hlen1 : (z ++ [true]).length = z.length + 1 := by simp
        rw [ih rem₂ (z ++ [false]) (by omega) (by omega),
            ih rem₂ (z ++ [true]) (by omega) (by omega)]
      · rw [ite_neg hlt, ite_neg hlt]

lemma uTree_gt {c : Nat.Partrec.Code} {s : ℕ} {z : BinStr} (hgt : s < z.length) :
    uTree (c, s) z = ratZero := by
  unfold uTree
  have hsub : s - z.length = 0 := Nat.sub_eq_zero_of_le (le_of_lt hgt)
  rw [hsub, uTreeAux]
  simp [not_le_of_gt hgt]

lemma uTree_eq_depth {c : Nat.Partrec.Code} {s : ℕ} {z : BinStr} (heq : z.length = s) :
    uTree (c, s) z = rawCodeVal c s z := by
  unfold uTree
  simp [heq, uTreeAux]

lemma uTree_lt {c : Nat.Partrec.Code} {s : ℕ} {z : BinStr} (hlt : z.length < s) :
    uTree (c, s) z =
      ratMax (rawCodeVal c s z)
        (ratAdd (uTree (c, s) (z ++ [false])) (uTree (c, s) (z ++ [true]))) := by
  unfold uTree
  dsimp only
  have hrem : s - z.length = (s - (z.length + 1)) + 1 := by omega
  rw [hrem, uTreeAux, ite_pos hlt]
  have h0 : (z ++ [false]).length = z.length + 1 := by simp
  have h1 : (z ++ [true]).length = z.length + 1 := by simp
  rw [h0, h1]

lemma primrec_uTree : Primrec₂ uTree := by
  -- Apply `Primrec.nat_omega_rec` with measure `cs.2 + 1 - z.length`!
  let m : (Nat.Partrec.Code × ℕ) → BinStr → ℕ := fun cs z => cs.2 + 1 - z.length
  let children : (Nat.Partrec.Code × ℕ) → BinStr → List BinStr := fun cs z =>
    if z.length < cs.2 then [z ++ [false], z ++ [true]] else []
  let combine : (Nat.Partrec.Code × ℕ) → BinStr × List RatCode → Option RatCode :=
    fun cs zv =>
      some (if cs.2 < zv.1.length then ratZero
            else match zv.2 with
            | v0 :: v1 :: _ => ratMax (rawCodeVal cs.1 cs.2 zv.1) (ratAdd v0 v1)
            | _ => rawCodeVal cs.1 cs.2 zv.1)
  have hm : Primrec₂ m :=
    Primrec.nat_sub.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_length.comp Primrec.snd)
  have hchildren : Primrec₂ children := by
    have hz_snd : Primrec fun x : (Nat.Partrec.Code × ℕ) × BinStr => x.2 := Primrec.snd
    refine Primrec.ite
      (Primrec.nat_lt.comp (Primrec.list_length.comp hz_snd) (Primrec.snd.comp Primrec.fst))
      ?_ (Primrec.const ([] : List BinStr))
    have ch0 := Primrec.list_concat.comp hz_snd (Primrec.const false)
    have ch1 := Primrec.list_concat.comp hz_snd (Primrec.const true)
    exact Primrec.list_cons.comp ch0 (Primrec.list_cons.comp ch1 (Primrec.const ([] : List BinStr)))
  have hcombine : Primrec₂ combine := by
    have hcs : Primrec fun x : (Nat.Partrec.Code × ℕ) × (BinStr × List RatCode) => x.1 := Primrec.fst
    have hz : Primrec fun x : (Nat.Partrec.Code × ℕ) × (BinStr × List RatCode) => x.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hvs : Primrec fun x : (Nat.Partrec.Code × ℕ) × (BinStr × List RatCode) => x.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hraw := primrec_rawCodeVal.comp (Primrec₂.pair.comp hcs hz)
    have hraw1 := hraw.comp (Primrec.fst : Primrec (Prod.fst : ((Nat.Partrec.Code × ℕ) × (BinStr × List RatCode)) × (RatCode × List RatCode) → _))
    have hv0 : Primrec fun y : ((Nat.Partrec.Code × ℕ) × (BinStr × List RatCode)) × (RatCode × List RatCode) => y.2.1 :=
      Primrec.fst.comp Primrec.snd
    have htl : Primrec fun y : ((Nat.Partrec.Code × ℕ) × (BinStr × List RatCode)) × (RatCode × List RatCode) => y.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hraw2 := hraw1.comp (Primrec.fst : Primrec (Prod.fst : (((Nat.Partrec.Code × ℕ) × (BinStr × List RatCode)) × (RatCode × List RatCode)) × (RatCode × List RatCode) → _))
    have hv0' := hv0.comp (Primrec.fst : Primrec (Prod.fst : (((Nat.Partrec.Code × ℕ) × (BinStr × List RatCode)) × (RatCode × List RatCode)) × (RatCode × List RatCode) → _))
    have hv1 : Primrec fun z : (((Nat.Partrec.Code × ℕ) × (BinStr × List RatCode)) × (RatCode × List RatCode)) × (RatCode × List RatCode) => z.2.1 :=
      Primrec.fst.comp Primrec.snd
    have hinner := Primrec.option_some.comp (Primrec.ite
      (Primrec.nat_lt.comp (Primrec.snd.comp hcs) (Primrec.list_length.comp hz))
      (Primrec.const ratZero)
      (Primrec.list_casesOn hvs hraw (Primrec.to₂
        (Primrec.list_casesOn htl hraw1 (Primrec.to₂
          (primrec_ratMax.comp hraw2 (primrec_ratAdd.comp hv0' hv1)))))))
    refine hinner.of_eq fun x => ?_
    dsimp only [combine]
    by_cases hlt : x.1.2 < x.2.1.length
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      rcases x.2.2 with _ | ⟨v0, tl⟩
      · rfl
      · rcases tl with _ | ⟨v1, tl'⟩ <;> rfl
  refine Primrec.nat_omega_rec uTree hm hchildren hcombine ?_ ?_
  · intro cs z z' hz'
    dsimp only [children] at hz'
    split_ifs at hz' with hlt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz'
      rcases hz' with rfl | rfl <;> (dsimp only [m]; simp; omega)
    · simp at hz'
  · intro ⟨c, s⟩ z
    dsimp only [children, combine]
    by_cases hgt : s < z.length
    · simp [hgt, uTree_gt hgt]
    · rw [ite_neg hgt]
      by_cases hlt : z.length < s
      · simp [hlt, uTree_lt hlt]
      · have heq : z.length = s := by omega
        simp [hlt, uTree_eq_depth heq]

lemma uTree_semimeasure_step (c : Nat.Partrec.Code) (s : ℕ) (z : BinStr) :
    evalRat (uTree (c, s) (z ++ [false])) + evalRat (uTree (c, s) (z ++ [true])) ≤
      evalRat (uTree (c, s) z) := by
  by_cases hlt : z.length < s
  · rw [uTree_lt hlt, evalRat_ratMax, evalRat_ratAdd]
    exact le_max_right _ _
  · have hgt0 : s < (z ++ [false]).length := by simp; omega
    have hgt1 : s < (z ++ [true]).length := by simp; omega
    rw [uTree_gt hgt0, uTree_gt hgt1]
    simp [evalRat_nonneg]

lemma rawCodeVal_le_uTree {c : Nat.Partrec.Code} {s : ℕ} {z : BinStr} (hle : z.length ≤ s) :
    evalRat (rawCodeVal c s z) ≤ evalRat (uTree (c, s) z) := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · rw [uTree_lt hlt, evalRat_ratMax]
    exact le_max_left _ _
  · rw [uTree_eq_depth heq]

lemma uTree_mono (c : Nat.Partrec.Code) (z : BinStr) :
    Monotone (fun s => evalRat (uTree (c, s) z)) := by
  intro s₁ s₂ hle
  suffices hD : ∀ rem : ℕ, ∀ w : BinStr, s₁ - w.length ≤ rem →
      evalRat (uTree (c, s₁) w) ≤ evalRat (uTree (c, s₂) w) by
    exact hD (s₁ - z.length) z le_rfl
  intro rem
  induction rem with
  | zero =>
    intro w hrem
    by_cases hw₁ : w.length ≤ s₁
    · have heq₁ : w.length = s₁ := by omega
      rw [uTree_eq_depth heq₁]
      exact le_trans (rawCodeVal_mono c w hle) (rawCodeVal_le_uTree (by omega))
    · rw [uTree_gt (by omega)]
      simp [evalRat_nonneg]
  | succ rem ih =>
    intro w hrem
    by_cases hlt₁ : w.length < s₁
    · have hlt₂ : w.length < s₂ := lt_of_lt_of_le hlt₁ hle
      rw [uTree_lt hlt₁, uTree_lt hlt₂, evalRat_ratMax, evalRat_ratMax,
          evalRat_ratAdd, evalRat_ratAdd]
      refine max_le_max (rawCodeVal_mono c w hle) ?_
      have ih0 := ih (w ++ [false]) (by simp; omega)
      have ih1 := ih (w ++ [true]) (by simp; omega)
      linarith
    · by_cases heq₁ : w.length = s₁
      · rw [uTree_eq_depth heq₁]
        exact le_trans (rawCodeVal_mono c w hle) (rawCodeVal_le_uTree (by omega))
      · rw [uTree_gt (by omega)]
        simp [evalRat_nonneg]

lemma uTree_le_semimeasure {c : Nat.Partrec.Code} {s : ℕ} {ν : BinStr → ℝ}
    (hν : IsSemimeasure ν)
    (hraw : ∀ z, evalRat (rawCodeVal c s z) ≤ ν z) :
    ∀ z, evalRat (uTree (c, s) z) ≤ ν z := by
  suffices hD : ∀ rem : ℕ, ∀ z : BinStr, s - z.length ≤ rem → evalRat (uTree (c, s) z) ≤ ν z by
    exact fun z => hD (s - z.length) z le_rfl
  intro rem
  induction rem with
  | zero =>
    intro z hrem
    by_cases hz : z.length ≤ s
    · have heq : z.length = s := by omega
      rw [uTree_eq_depth heq]
      exact hraw z
    · rw [uTree_gt (by omega)]
      simpa using hν.1 z
  | succ rem ih =>
    intro z hrem
    by_cases hlt : z.length < s
    · rw [uTree_lt hlt, evalRat_ratMax, evalRat_ratAdd]
      refine max_le (hraw z) ?_
      have ih0 := ih (z ++ [false]) (by simp; omega)
      have ih1 := ih (z ++ [true]) (by simp; omega)
      linarith [hν.2.2 z]
    · by_cases heq : z.length = s
      · rw [uTree_eq_depth heq]
        exact hraw z
      · rw [uTree_gt (by omega)]
        simpa using hν.1 z

/-- Root-clamped freeze stage `vTree c s z`:
if `uTree (c, s) [] ≤ 1`, use `uTree (c, s) z`; otherwise freeze at the largest valid stage `< s`. -/
def validStage (c : Nat.Partrec.Code) : ℕ → ℕ
  | 0 => 0
  | s + 1 => if ratLeBool (uTree (c, s + 1) []) ratOne then s + 1 else validStage c s

def vTree (c : Nat.Partrec.Code) (s : ℕ) (z : BinStr) : RatCode :=
  if ratLeBool (uTree (c, validStage c s) []) ratOne then
    uTree (c, validStage c s) z
  else ratZero

lemma primrec_validStage : Primrec₂ validStage := by
  have hstep : Primrec fun x : Nat.Partrec.Code × (ℕ × ℕ) =>
      if ratLeBool (uTree (x.1, x.2.1 + 1) []) ratOne then x.2.1 + 1 else x.2.2 := by
    have hc : Primrec fun x : Nat.Partrec.Code × (ℕ × ℕ) => x.1 := Primrec.fst
    have hs : Primrec fun x : Nat.Partrec.Code × (ℕ × ℕ) => x.2.1 + 1 :=
      Primrec.succ.comp (Primrec.fst.comp Primrec.snd)
    have hprev : Primrec fun x : Nat.Partrec.Code × (ℕ × ℕ) => x.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hcond := primrec_ratLeBool.comp
      (primrec_uTree.comp (Primrec₂.pair.comp hc hs) (Primrec.const ([] : BinStr)))
      (Primrec.const ratOne)
    exact (Primrec.cond hcond hs hprev).of_eq fun x => by
      cases ratLeBool (uTree (x.1, x.2.1 + 1) []) ratOne <;> rfl
  have h := Primrec.nat_rec'
    (Primrec.snd : Primrec (Prod.snd : Nat.Partrec.Code × ℕ → ℕ))
    (Primrec.const 0)
    (Primrec.to₂ (hstep.comp (Primrec₂.pair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)))
  refine h.of_eq ?_
  rintro ⟨c, s⟩
  dsimp only
  induction s with
  | zero => rfl
  | succ s ih => simp [validStage, ih]

lemma primrec_vTree : Primrec fun x : (Nat.Partrec.Code × ℕ) × BinStr => vTree x.1.1 x.1.2 x.2 := by
  unfold vTree
  have hc : Primrec fun x : (Nat.Partrec.Code × ℕ) × BinStr => x.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hs : Primrec fun x : (Nat.Partrec.Code × ℕ) × BinStr => x.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hz : Primrec fun x : (Nat.Partrec.Code × ℕ) × BinStr => x.2 := Primrec.snd
  have hvs := primrec_validStage.comp hc hs
  have hcs_valid := Primrec₂.pair.comp hc hvs
  have hcond := primrec_ratLeBool.comp
    (primrec_uTree.comp hcs_valid (Primrec.const ([] : BinStr)))
    (Primrec.const ratOne)
  exact (Primrec.cond hcond (primrec_uTree.comp hcs_valid hz) (Primrec.const ratZero)).of_eq
    fun x => by
      cases ratLeBool (uTree (x.1.1, validStage x.1.1 x.1.2) []) ratOne <;> rfl

lemma validStage_mono (c : Nat.Partrec.Code) : Monotone (validStage c) := by
  have hle_all : ∀ k : ℕ, validStage c k ≤ k := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      simp only [validStage]
      split_ifs <;> omega
  refine monotone_nat_of_le_succ fun s => ?_
  simp only [validStage]
  split_ifs with h
  · have := hle_all s
    omega
  · exact le_rfl

lemma vTree_semimeasure_props (c : Nat.Partrec.Code) (s : ℕ) :
    evalRat (vTree c s []) ≤ 1 ∧
    (∀ z, evalRat (vTree c s (z ++ [false])) + evalRat (vTree c s (z ++ [true])) ≤
      evalRat (vTree c s z)) ∧
    (∀ z, evalRat (vTree c s z) ≤ evalRat (vTree c (s + 1) z)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold vTree
    by_cases h : ratLeBool (uTree (c, validStage c s) []) ratOne = true
    · rw [ite_pos h]
      simpa using (ratLeBool_eq_true_iff _ _).1 h
    · rw [ite_neg h]; simp
  · intro z
    unfold vTree
    by_cases h : ratLeBool (uTree (c, validStage c s) []) ratOne = true
    · rw [ite_pos h, ite_pos h, ite_pos h]
      exact uTree_semimeasure_step c (validStage c s) z
    · rw [ite_neg h, ite_neg h, ite_neg h]
      simp
  · intro z
    unfold vTree
    by_cases h1 : ratLeBool (uTree (c, validStage c (s + 1)) []) ratOne = true
    · rw [ite_pos h1]
      by_cases h0 : ratLeBool (uTree (c, validStage c s) []) ratOne = true
      · rw [ite_pos h0]
        exact uTree_mono c z (validStage_mono c (Nat.le_succ s))
      · rw [ite_neg h0]
        simp [evalRat_nonneg]
    · have hs1_false : ¬ ratLeBool (uTree (c, s + 1) []) ratOne = true := by
        intro hs1
        exact h1 (by simp [validStage, hs1])
      have hvs_eq : validStage c (s + 1) = validStage c s := by
        simp [validStage, hs1_false]
      rw [hvs_eq]

lemma vTree_le_one (c : Nat.Partrec.Code) (s : ℕ) (z : BinStr) :
    evalRat (vTree c s z) ≤ 1 := by
  induction z using List.reverseRecOn with
  | nil => exact (vTree_semimeasure_props c s).1
  | append_singleton w b ih =>
    have hstep := (vTree_semimeasure_props c s).2.1 w
    have h0 := evalRat_nonneg (vTree c s (w ++ [false]))
    have h1 := evalRat_nonneg (vTree c s (w ++ [true]))
    cases b <;> linarith

/-- The `e`-th enumerated lower semicomputable semimeasure `enumSemimeasure e`. -/
noncomputable def enumSemimeasure (e : ℕ) (z : BinStr) : ℝ :=
  ⨆ s : ℕ, evalRat (vTree (Nat.Partrec.Code.ofNatCode e) s z)

lemma enumSemimeasure_tendsto (e : ℕ) (z : BinStr) :
    Filter.Tendsto (fun s => evalRat (vTree (Nat.Partrec.Code.ofNatCode e) s z))
      Filter.atTop (nhds (enumSemimeasure e z)) := by
  have hmono : Monotone (fun s => evalRat (vTree (Nat.Partrec.Code.ofNatCode e) s z)) :=
    monotone_nat_of_le_succ fun s => (vTree_semimeasure_props _ s).2.2 z
  have hbdd : BddAbove (Set.range (fun s => evalRat (vTree (Nat.Partrec.Code.ofNatCode e) s z))) :=
    ⟨1, by rintro _ ⟨s, rfl⟩; exact vTree_le_one _ s z⟩
  exact tendsto_atTop_ciSup hmono hbdd

lemma isSemimeasure_enumSemimeasure (e : ℕ) : IsSemimeasure (enumSemimeasure e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    have hbdd : BddAbove (Set.range (fun s => evalRat (vTree (Nat.Partrec.Code.ofNatCode e) s z))) :=
      ⟨1, by rintro _ ⟨s, rfl⟩; exact vTree_le_one _ s z⟩
    exact le_trans (evalRat_nonneg _) (le_ciSup hbdd 0)
  · exact ciSup_le fun s => (vTree_semimeasure_props _ s).1
  · intro z
    have ht0 := enumSemimeasure_tendsto e (z ++ [false])
    have ht1 := enumSemimeasure_tendsto e (z ++ [true])
    have htz := enumSemimeasure_tendsto e z
    exact le_of_tendsto_of_tendsto (ht0.add ht1) htz
      (Filter.Eventually.of_forall fun s => (vTree_semimeasure_props _ s).2.1 z)

/-- Every lower semicomputable semimeasure `ν` appears in `enumSemimeasure`. -/
theorem exists_index_enumSemimeasure_eq {ν : BinStr → ℝ}
    (hν_semi : IsSemimeasure ν) (hν_lsc : LowerSemicomputable ν) :
    ∃ e : ℕ, enumSemimeasure e = ν := by
  rcases hν_lsc with ⟨_, φ, hφ_comp, hφ_mono, hφ_tend⟩
  have hnat : Nat.Partrec (fun n =>
      Part.bind (Encodable.decode₂ (BinStr × ℕ) n) fun p => Part.some (Encodable.encode (φ p))) :=
    Partrec.bind_decode₂_iff.1 hφ_comp
  rcases Nat.Partrec.Code.exists_code.1 hnat with ⟨c, hc⟩
  refine ⟨Encodable.encode c, ?_⟩
  have hof : Nat.Partrec.Code.ofNatCode (Encodable.encode c) = c :=
    Denumerable.ofNat_encode c
  funext z
  have hc_eval : ∀ w j, Encodable.encode (φ (w, j)) ∈ c.eval (Encodable.encode (w, j)) := by
    intro w j
    rw [congrFun hc (Encodable.encode (w, j)), Encodable.decode₂_encode]
    simp
  -- Every `rawCodeVal c s w ≤ ν w`
  have hraw_le : ∀ s w, evalRat (rawCodeVal c s w) ≤ ν w := by
    intro s w
    refine evalRat_ratMaxList_le (hν_semi.1 w) ?_
    intro q hq
    rcases List.mem_map.1 hq with ⟨j, _, rfl⟩
    unfold rawCodeItem
    rcases he : Nat.Partrec.Code.evaln s c (Encodable.encode (w, j)) with _ | y
    · dsimp only; rw [evalRat_ratZero]; exact hν_semi.1 w
    · dsimp only
      have hsound := Nat.Partrec.Code.evaln_sound he
      have huniq := Part.mem_unique hsound (hc_eval w j)
      subst huniq
      simp only [Encodable.encodek, Option.getD_some]
      exact monotone_le_limit (hφ_mono w) (hφ_tend w) j
  -- Hence `uTree (c, s) w ≤ ν w` for all `s, w`, so `uTree (c, s) [] ≤ ν [] ≤ 1` for all `s`!
  have hu_le : ∀ s w, evalRat (uTree (c, s) w) ≤ ν w :=
    fun s => uTree_le_semimeasure hν_semi (hraw_le s)
  have hu_root : ∀ s, ratLeBool (uTree (c, s) []) ratOne = true := by
    intro s
    rw [ratLeBool_eq_true_iff, evalRat_ratOne]
    exact le_trans (hu_le s []) hν_semi.2.1
  have hvalid_id : ∀ s, validStage c s = s := by
    intro s
    induction s with
    | zero => rfl
    | succ s _ => simp [validStage, hu_root (s + 1)]
  have hv_eq_u : ∀ s w, vTree c s w = uTree (c, s) w := by
    intro s w
    simp [vTree, hvalid_id s, hu_root s]
  -- Show `enumSemimeasure (encode c) z = ν z` via `le_antisymm`
  have hv_tend := enumSemimeasure_tendsto (Encodable.encode c) z
  rw [hof] at hv_tend
  apply le_antisymm
  · exact le_of_tendsto' hv_tend fun s => by rw [hv_eq_u]; exact hu_le s z
  · -- For every `j : ℕ`, eventually `s ≥ max j (max k (z.length))` so `vTree c s z ≥ φ (z, j)`!
    refine le_of_tendsto' (hφ_tend z) fun j => ?_
    rcases (Nat.Partrec.Code.evaln_complete.1 (hc_eval z j)) with ⟨k, hk⟩
    let S := max j (max k z.length)
    have hmem_raw : φ (z, j) ∈ (List.range (S + 1)).map (rawCodeItem c S z) := by
      refine List.mem_map.2 ⟨j, List.mem_range.2 (by omega), ?_⟩
      have hkS := Nat.Partrec.Code.evaln_mono (le_trans (le_max_left k z.length) (le_max_right j _)) hk
      have hk_eq : Nat.Partrec.Code.evaln S c (Encodable.encode (z, j)) =
          some (Encodable.encode (φ (z, j))) := hkS
      unfold rawCodeItem
      rw [hk_eq]
      dsimp only
      rw [Encodable.encodek]
      rfl
    have hle_raw : evalRat (φ (z, j)) ≤ evalRat (rawCodeVal c S z) :=
      evalRat_le_ratMaxList hmem_raw
    have hle_u : evalRat (rawCodeVal c S z) ≤ evalRat (uTree (c, S) z) :=
      rawCodeVal_le_uTree (le_trans (le_max_right k z.length) (le_max_right j _))
    have hle_v : evalRat (uTree (c, S) z) = evalRat (vTree c S z) := by rw [hv_eq_u]
    have hmono_v : Monotone (fun s => evalRat (vTree c s z)) :=
      monotone_nat_of_le_succ fun s => (vTree_semimeasure_props c s).2.2 z
    exact le_trans (le_trans hle_raw (hle_u.trans_eq hle_v))
      (monotone_le_limit hmono_v hv_tend S)

private def weightedPartialRat {α : Type*} (ψ : ℕ × ℕ → RatCode) (φ : (ℕ × α) × ℕ → RatCode)
    (x : α) (s : ℕ) : ℕ → RatCode
  | 0 => ratZero
  | n + 1 => ratAdd (weightedPartialRat ψ φ x s n) (ratMul (ψ (n, s)) (φ ((n, x), s)))

/-- General closure lemma: countable weighted mixture `∑' t, w t * F t x` of uniformly lower
semicomputable bounded functions is lower semicomputable. -/
theorem lowerSemicomputable_tsum_weighted {α : Type*} [Primcodable α]
    {w : ℕ → ℝ} {F : ℕ → α → ℝ}
    (hw_lsc : LowerSemicomputable w)
    (hw_sum : Summable w)
    (hF_nonneg : ∀ t x, 0 ≤ F t x)
    (hF_le_one : ∀ t x, F t x ≤ 1)
    (hF_unif : ∃ φ : (ℕ × α) × ℕ → RatCode,
      Computable φ ∧
      (∀ t x, Monotone (fun s => evalRat (φ ((t, x), s)))) ∧
      (∀ t x, Filter.Tendsto (fun s => evalRat (φ ((t, x), s))) Filter.atTop (nhds (F t x)))) :
    LowerSemicomputable (fun x => ∑' t : ℕ, w t * F t x) := by
  rcases hw_lsc with ⟨hw_nonneg, ψ, hψ_comp, hψ_mono, hψ_tend⟩
  rcases hF_unif with ⟨φ, hφ_comp, hφ_mono, hφ_tend⟩
  have hterm_sum : ∀ x, Summable (fun t => w t * F t x) := by
    intro x
    refine Summable.of_nonneg_of_le (fun t => mul_nonneg (hw_nonneg t) (hF_nonneg t x)) ?_ hw_sum
    intro t
    calc w t * F t x ≤ w t * 1 := mul_le_mul_of_nonneg_left (hF_le_one t x) (hw_nonneg t)
      _ = w t := mul_one _
  refine ⟨fun x => tsum_nonneg fun t => mul_nonneg (hw_nonneg t) (hF_nonneg t x), ?_⟩
  let χ : α × ℕ → RatCode := fun xs => weightedPartialRat ψ φ xs.1 xs.2 xs.2
  have hχ_comp : Computable χ := by
    have hstep : Computable₂ (fun (xs : α × ℕ) (ni : ℕ × RatCode) =>
        ratAdd ni.2 (ratMul (ψ (ni.1, xs.2)) (φ ((ni.1, xs.1), xs.2)))) := by
      refine Computable₂.mk ?_
      have hx : Computable fun z : (α × ℕ) × (ℕ × RatCode) => z.1.1 :=
        Computable.fst.comp Computable.fst
      have hs : Computable fun z : (α × ℕ) × (ℕ × RatCode) => z.1.2 :=
        Computable.snd.comp Computable.fst
      have hn : Computable fun z : (α × ℕ) × (ℕ × RatCode) => z.2.1 :=
        Computable.fst.comp Computable.snd
      have hacc : Computable fun z : (α × ℕ) × (ℕ × RatCode) => z.2.2 :=
        Computable.snd.comp Computable.snd
      have hψ_arg := hψ_comp.comp (hn.pair hs)
      have hφ_arg := hφ_comp.comp ((hn.pair hx).pair hs)
      exact primrec_ratAdd.to_comp.comp hacc (primrec_ratMul.to_comp.comp hψ_arg hφ_arg)
    have hrec := Computable.nat_rec Computable.snd (Computable.const ratZero) hstep
    refine hrec.of_eq fun xs => ?_
    dsimp only [χ]
    suffices ∀ n, Nat.rec ratZero
        (fun y IH => ratAdd IH (ratMul (ψ (y, xs.2)) (φ ((y, xs.1), xs.2)))) n =
        weightedPartialRat ψ φ xs.1 xs.2 n from this xs.2
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change ratAdd
          (Nat.rec ratZero (fun y IH => ratAdd IH (ratMul (ψ (y, xs.2)) (φ ((y, xs.1), xs.2)))) n)
          (ratMul (ψ (n, xs.2)) (φ ((n, xs.1), xs.2))) =
        weightedPartialRat ψ φ xs.1 xs.2 (n + 1)
      rw [ih, weightedPartialRat]
  have hχ_eval : ∀ x s, evalRat (χ (x, s)) =
      ∑ t ∈ Finset.range s, evalRat (ψ (t, s)) * evalRat (φ ((t, x), s)) := by
    intro x s
    suffices ∀ n, evalRat (weightedPartialRat ψ φ x s n) =
        ∑ t ∈ Finset.range n, evalRat (ψ (t, s)) * evalRat (φ ((t, x), s)) from this s
    intro n
    induction n with
    | zero => simp [weightedPartialRat]
    | succ n ih =>
      rw [weightedPartialRat, evalRat_ratAdd, evalRat_ratMul, Finset.sum_range_succ, ih]
  refine ⟨χ, hχ_comp, ?_, ?_⟩
  · intro x s₁ s₂ hle
    dsimp only
    rw [hχ_eval, hχ_eval]
    calc ∑ t ∈ Finset.range s₁, evalRat (ψ (t, s₁)) * evalRat (φ ((t, x), s₁))
        ≤ ∑ t ∈ Finset.range s₁, evalRat (ψ (t, s₂)) * evalRat (φ ((t, x), s₂)) := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact mul_le_mul (hψ_mono t hle) (hφ_mono t x hle)
            (evalRat_nonneg _) (evalRat_nonneg _)
      _ ≤ ∑ t ∈ Finset.range s₂, evalRat (ψ (t, s₂)) * evalRat (φ ((t, x), s₂)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun t _ _ =>
            mul_nonneg (evalRat_nonneg _) (evalRat_nonneg _)
  · intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hsum_tend := (hterm_sum x).hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at hsum_tend
    rcases hsum_tend (ε / 2) (by linarith) with ⟨T, hT⟩
    have hT_close : |(∑ t ∈ Finset.range T, w t * F t x) - (∑' t, w t * F t x)| < ε / 2 := by
      simpa [Real.dist_eq] using hT T le_rfl
    have hfin_tend_all : ∀ K : ℕ, Filter.Tendsto
        (fun s => ∑ t ∈ Finset.range K, evalRat (ψ (t, s)) * evalRat (φ ((t, x), s)))
        Filter.atTop (nhds (∑ t ∈ Finset.range K, w t * F t x)) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        simp only [Finset.sum_range_succ]
        exact ih.add ((hψ_tend K).mul (hφ_tend K x))
    have hfin_tend := hfin_tend_all T
    rw [Metric.tendsto_atTop] at hfin_tend
    rcases hfin_tend (ε / 2) (by linarith) with ⟨N, hN⟩
    refine ⟨max T N, fun s hs => ?_⟩
    have hsT : T ≤ s := le_trans (le_max_left T N) hs
    have hsN : N ≤ s := le_trans (le_max_right T N) hs
    have hN_close :
        |(∑ t ∈ Finset.range T, evalRat (ψ (t, s)) * evalRat (φ ((t, x), s))) -
          (∑ t ∈ Finset.range T, w t * F t x)| < ε / 2 := by
      simpa [Real.dist_eq] using hN s hsN
    have hle_tsum : evalRat (χ (x, s)) ≤ ∑' t, w t * F t x := by
      rw [hχ_eval]
      calc ∑ t ∈ Finset.range s, evalRat (ψ (t, s)) * evalRat (φ ((t, x), s))
          ≤ ∑ t ∈ Finset.range s, w t * F t x := by
            refine Finset.sum_le_sum fun t _ => mul_le_mul
              (monotone_le_limit (hψ_mono t) (hψ_tend t) s)
              (monotone_le_limit (hφ_mono t x) (hφ_tend t x) s)
              (evalRat_nonneg _) (hw_nonneg t)
        _ ≤ ∑' t, w t * F t x :=
            (hterm_sum x).sum_le_tsum (Finset.range s)
              (fun t _ => mul_nonneg (hw_nonneg t) (hF_nonneg t x))
    have hge_T : ∑ t ∈ Finset.range T, evalRat (ψ (t, s)) * evalRat (φ ((t, x), s)) ≤
        evalRat (χ (x, s)) := by
      rw [hχ_eval]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hsT) fun t _ _ =>
        mul_nonneg (evalRat_nonneg _) (evalRat_nonneg _)
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at hT_close hN_close
    constructor <;> linarith

/-! ### The Universal Solomonoff Semimeasure `solomonoffPrior` (`M`) and Normalized `solomonoffNorm` (`M_norm`) -/

/-- Prior weight `w₀(e) = 2^{-(e + 1)}`. -/
noncomputable def priorWeight (e : ℕ) : ℝ := (1 / 2 : ℝ) ^ (e + 1)

lemma summable_priorWeight_and_tsum :
    Summable priorWeight ∧ (∑' e : ℕ, priorWeight e) = 1 := by
  have hgeom : HasSum (fun e : ℕ => (1 / 2 : ℝ) ^ e) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    norm_num at h
    exact h
  have hmul : HasSum (fun e : ℕ => (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ e)) ((1 / 2 : ℝ) * 2) :=
    hgeom.mul_left (1 / 2 : ℝ)
  have heq : (fun e : ℕ => (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ e)) = priorWeight := by
    funext e; unfold priorWeight; ring
  rw [heq] at hmul
  norm_num at hmul
  exact ⟨hmul.summable, hmul.tsum_eq⟩

lemma lowerSemicomputable_priorWeight : LowerSemicomputable priorWeight := by
  refine ⟨fun _ => by unfold priorWeight; positivity, ?_⟩
  refine ⟨fun es => ratHalfPow (es.1 + 1), ?_, ?_, ?_⟩
  · exact (primrec_ratHalfPow.comp (Primrec.succ.comp Primrec.fst)).to_comp
  · intro e _ _ _
    simp [evalRat_ratHalfPow]
  · intro e
    simp only [evalRat_ratHalfPow]
    exact tendsto_const_nhds

/-- **Universal Solomonoff Semimeasure `solomonoffPrior` (`M`):**
`M(z) = ∑_{e=0}^∞ 2^{-(e + 1)} ν_e(z)`. -/
noncomputable def solomonoffPrior (z : BinStr) : ℝ :=
  ∑' e : ℕ, priorWeight e * enumSemimeasure e z

/-- Predicate characterizing any universal lower semicomputable semimeasure `M`. -/
def IsUniversalLSCSM (M : BinStr → ℝ) : Prop :=
  IsSemimeasure M ∧
  LowerSemicomputable M ∧
  ∀ ν : BinStr → ℝ, IsSemimeasure ν → LowerSemicomputable ν →
    ∃ c : ℝ, 0 < c ∧ ∀ z : BinStr, c * ν z ≤ M z

theorem isUniversalLSCSM_solomonoffPrior : IsUniversalLSCSM solomonoffPrior := by
  have hw := summable_priorWeight_and_tsum
  have hterm_sum : ∀ z, Summable (fun e : ℕ => priorWeight e * enumSemimeasure e z) := by
    intro z
    refine Summable.of_nonneg_of_le
      (fun e => mul_nonneg (by unfold priorWeight; positivity) ((isSemimeasure_enumSemimeasure e).1 z))
      (fun e => ?_) hw.1
    calc priorWeight e * enumSemimeasure e z
        ≤ priorWeight e * 1 :=
          mul_le_mul_of_nonneg_left (semimeasure_le_one (isSemimeasure_enumSemimeasure e) z)
            (by unfold priorWeight; positivity)
      _ = priorWeight e := mul_one _
  refine ⟨?_, ?_, ?_⟩
  · -- `IsSemimeasure solomonoffPrior`
    refine ⟨fun z => tsum_nonneg fun e => mul_nonneg (by unfold priorWeight; positivity)
        ((isSemimeasure_enumSemimeasure e).1 z), ?_, ?_⟩
    · calc solomonoffPrior []
          ≤ ∑' e : ℕ, priorWeight e := by
            refine (hterm_sum []).tsum_le_tsum (fun e => ?_) hw.1
            calc priorWeight e * enumSemimeasure e []
                ≤ priorWeight e * 1 :=
                  mul_le_mul_of_nonneg_left (isSemimeasure_enumSemimeasure e).2.1
                    (by unfold priorWeight; positivity)
              _ = priorWeight e := mul_one _
        _ = 1 := hw.2
    · intro z
      unfold solomonoffPrior
      rw [← (hterm_sum (z ++ [false])).tsum_add (hterm_sum (z ++ [true]))]
      refine ((hterm_sum (z ++ [false])).add (hterm_sum (z ++ [true]))).tsum_le_tsum
        (fun e => ?_) (hterm_sum z)
      have hsemi := (isSemimeasure_enumSemimeasure e).2.2 z
      have hw0 : 0 ≤ priorWeight e := by unfold priorWeight; positivity
      nlinarith
  · -- `LowerSemicomputable solomonoffPrior`
    refine lowerSemicomputable_tsum_weighted lowerSemicomputable_priorWeight hw.1
      (fun e z => (isSemimeasure_enumSemimeasure e).1 z)
      (fun e z => semimeasure_le_one (isSemimeasure_enumSemimeasure e) z) ?_
    refine ⟨fun ezs => vTree (Nat.Partrec.Code.ofNatCode ezs.1.1) ezs.2 ezs.1.2, ?_, ?_, ?_⟩
    · refine Primrec.to_comp ?_
      have he : Primrec fun ezs : (ℕ × BinStr) × ℕ => ezs.1.1 :=
        Primrec.fst.comp Primrec.fst
      have hz : Primrec fun ezs : (ℕ × BinStr) × ℕ => ezs.1.2 :=
        Primrec.snd.comp Primrec.fst
      have hs : Primrec fun ezs : (ℕ × BinStr) × ℕ => ezs.2 := Primrec.snd
      have hc := (Primrec.ofNat Nat.Partrec.Code).comp he
      exact primrec_vTree.comp (Primrec₂.pair.comp (Primrec₂.pair.comp hc hs) hz)
    · intro e z
      exact monotone_nat_of_le_succ fun s => (vTree_semimeasure_props _ s).2.2 z
    · intro e z
      exact enumSemimeasure_tendsto e z
  · -- Dominance over every lower semicomputable semimeasure `ν`
    intro ν hν_semi hν_lsc
    rcases exists_index_enumSemimeasure_eq hν_semi hν_lsc with ⟨e, he⟩
    refine ⟨priorWeight e, by unfold priorWeight; positivity, fun z => ?_⟩
    rw [← he]
    exact (hterm_sum z).le_tsum e fun i _ =>
      mul_nonneg (by unfold priorWeight; positivity) ((isSemimeasure_enumSemimeasure i).1 z)

/-- The computable fair-coin proper probability measure `λ(z) = 2^{-|z|}`. -/
noncomputable def fairCoinMeasure (z : BinStr) : ℝ :=
  (1 / 2 : ℝ) ^ z.length

lemma isProperMeasure_fairCoinMeasure : IsProperMeasure fairCoinMeasure := by
  refine ⟨fun _ => by unfold fairCoinMeasure; positivity, by simp [fairCoinMeasure], fun z => ?_⟩
  simp only [fairCoinMeasure, List.length_append, List.length_singleton, pow_add, pow_one]
  ring

lemma lowerSemicomputable_fairCoinMeasure : LowerSemicomputable fairCoinMeasure := by
  refine ⟨fun _ => by unfold fairCoinMeasure; positivity, ?_⟩
  refine ⟨fun zs => ratHalfPow zs.1.length, ?_, ?_, ?_⟩
  · exact (primrec_ratHalfPow.comp (Primrec.list_length.comp Primrec.fst)).to_comp
  · intro z _ _ _
    simp [evalRat_ratHalfPow]
  · intro z
    simp only [evalRat_ratHalfPow, fairCoinMeasure]
    exact tendsto_const_nhds

/-- Every universal lower semicomputable semimeasure `M` is strictly positive on every history `z`,
and satisfies `0 < M(z0) + M(z1)`. -/
lemma universalLSCSM_pos {M : BinStr → ℝ} (hM : IsUniversalLSCSM M) (z : BinStr) :
    0 < M z ∧ 0 < M (z ++ [false]) + M (z ++ [true]) := by
  rcases hM.2.2 fairCoinMeasure
    (isSemimeasure_of_isProperMeasure isProperMeasure_fairCoinMeasure)
    lowerSemicomputable_fairCoinMeasure with ⟨c, hc_pos, hc_le⟩
  have hpos : ∀ w : BinStr, 0 < M w := by
    intro w
    have hfair_pos : 0 < fairCoinMeasure w := by unfold fairCoinMeasure; positivity
    exact lt_of_lt_of_le (mul_pos hc_pos hfair_pos) (hc_le w)
  exact ⟨hpos z, add_pos (hpos (z ++ [false])) (hpos (z ++ [true]))⟩

/-- Conditional prediction probability `ξ(b | z) := ξ(z ++ [b]) / ξ(z)` (`Hutter main.tex` L471). -/
noncomputable def condPred (ξ : BinStr → ℝ) (b : Bool) (z : BinStr) : ℝ :=
  ξ (z ++ [b]) / ξ z

/-- Solomonoff normalized conditional probability `M_norm(b | z) := M(z ++ [b]) / (M(z0) + M(z1))`. -/
noncomputable def solomonoffNormCond (M : BinStr → ℝ) (b : Bool) (z : BinStr) : ℝ :=
  M (z ++ [b]) / (M (z ++ [false]) + M (z ++ [true]))

/-- Step function for multiplicative Solomonoff normalization (`Solomonoff 1978`, `Hutter 2005` Eq. 2.23). -/
noncomputable def solomonoffStep (M : BinStr → ℝ) (acc : BinStr × ℝ) (b : Bool) : BinStr × ℝ :=
  (acc.1 ++ [b], acc.2 * solomonoffNormCond M b acc.1)

/-- **Solomonoff's Normalized Proper Probability Measure `solomonoffNorm M` (`M_norm`):**
`M_norm([]) = 1` and `M_norm(z ++ [b]) = M_norm(z) * M(z ++ [b]) / (M(z0) + M(z1))`. -/
noncomputable def solomonoffNorm (M : BinStr → ℝ) (z : BinStr) : ℝ :=
  (z.foldl (solomonoffStep M) ([], 1)).2

lemma solomonoffStep_foldl_fst (M : BinStr → ℝ) (z pref : BinStr) (v : ℝ) :
    (z.foldl (solomonoffStep M) (pref, v)).1 = pref ++ z := by
  induction z generalizing pref v with
  | nil => simp
  | cons b tl ih =>
    simp only [List.foldl_cons, solomonoffStep]
    rw [ih, List.append_assoc]
    simp

@[simp]
lemma solomonoffNorm_nil (M : BinStr → ℝ) : solomonoffNorm M [] = 1 := rfl

lemma solomonoffNorm_snoc (M : BinStr → ℝ) (z : BinStr) (b : Bool) :
    solomonoffNorm M (z ++ [b]) = solomonoffNorm M z * solomonoffNormCond M b z := by
  unfold solomonoffNorm
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hfst := solomonoffStep_foldl_fst M z [] 1
  simp only [List.nil_append] at hfst
  dsimp only [solomonoffStep]
  rw [hfst]

/-- **Properness & Zero-Defect Theorem for `solomonoffNorm M` (`M_norm`):**
Whenever `M` is a universal lower semicomputable semimeasure, `solomonoffNorm M` is a strictly
positive **proper probability measure** (`semimeasureDefect (solomonoffNorm M) z = 0` for all `z`),
and its conditional predictor `condPred (solomonoffNorm M)` coincides with `solomonoffNormCond M`. -/
theorem solomonoffNorm_proper_and_cond {M : BinStr → ℝ} (hM : IsUniversalLSCSM M) :
    IsProperMeasure (solomonoffNorm M) ∧
    (∀ z : BinStr, 0 < solomonoffNorm M z) ∧
    (∀ z : BinStr, semimeasureDefect (solomonoffNorm M) z = 0) ∧
    (∀ (b : Bool) (z : BinStr), condPred (solomonoffNorm M) b z = solomonoffNormCond M b z) := by
  have hpos : ∀ z : BinStr, 0 < solomonoffNorm M z := by
    intro z
    induction z using List.reverseRecOn with
    | nil => simp
    | append_singleton w b ih =>
      rw [solomonoffNorm_snoc]
      unfold solomonoffNormCond
      have hw_pos := (universalLSCSM_pos hM (w ++ [b])).1
      have hsum_pos := (universalLSCSM_pos hM w).2
      exact mul_pos ih (div_pos hw_pos hsum_pos)
  have hproper : IsProperMeasure (solomonoffNorm M) := by
    refine ⟨fun z => le_of_lt (hpos z), solomonoffNorm_nil M, fun z => ?_⟩
    rw [solomonoffNorm_snoc, solomonoffNorm_snoc]
    unfold solomonoffNormCond
    have hsum_ne : M (z ++ [false]) + M (z ++ [true]) ≠ 0 :=
      ne_of_gt (universalLSCSM_pos hM z).2
    calc solomonoffNorm M z * (M (z ++ [false]) / (M (z ++ [false]) + M (z ++ [true]))) +
          solomonoffNorm M z * (M (z ++ [true]) / (M (z ++ [false]) + M (z ++ [true])))
        = solomonoffNorm M z *
            ((M (z ++ [false]) + M (z ++ [true])) / (M (z ++ [false]) + M (z ++ [true]))) := by
          rw [← mul_add, add_div]
      _ = solomonoffNorm M z := by rw [div_self hsum_ne, mul_one]
  refine ⟨hproper, hpos, semimeasureDefect_eq_zero_of_isProperMeasure hproper, ?_⟩
  intro b z
  unfold condPred
  rw [solomonoffNorm_snoc, mul_div_cancel_left₀ _ (ne_of_gt (hpos z))]

/-! ## Section 4: Defect-Free Coin-Flip Continuation & Affirmative Resolution of Hutter's Conjecture -/

/-- **Defect-Free Coin-Flip Continuation `coinFlipCont M t` (`ν^{(t)}`):**
Follows `M` up to history length `t - 1`, then switches to exact fair-coin transitions (`1/2, 1/2`)
from step `t` onward (zero semimeasure defect for all `|z| ≥ t - 1`). -/
noncomputable def coinFlipCont (M : BinStr → ℝ) (t : ℕ) (z : BinStr) : ℝ :=
  if t = 0 then 0
  else if z.length ≤ t - 1 then M z
  else ((1 / 2 : ℝ) ^ (z.length - (t - 1))) * M (z.take (t - 1))

lemma isSemimeasure_coinFlipCont {M : BinStr → ℝ} (hM : IsSemimeasure M) (t : ℕ) :
    IsSemimeasure (coinFlipCont M t) := by
  by_cases ht0 : t = 0
  · subst ht0
    refine ⟨fun _ => by simp [coinFlipCont], by simp [coinFlipCont], fun _ => by simp [coinFlipCont]⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro z
      unfold coinFlipCont
      rw [ite_neg ht0]
      split_ifs
      · exact hM.1 z
      · exact mul_nonneg (by positivity) (hM.1 _)
    · unfold coinFlipCont
      simp [ht0, hM.2.1]
    · intro z
      unfold coinFlipCont
      rw [ite_neg ht0, ite_neg ht0, ite_neg ht0]
      have hlen0 : (z ++ [false]).length = z.length + 1 := by simp
      have hlen1 : (z ++ [true]).length = z.length + 1 := by simp
      by_cases hlt : z.length + 1 ≤ t - 1
      · have hz_le : z.length ≤ t - 1 := by omega
        rw [ite_pos (hlen0 ▸ hlt), ite_pos (hlen1 ▸ hlt), ite_pos hz_le]
        exact hM.2.2 z
      · by_cases heq : z.length = t - 1
        · have hnot0 : ¬ (z ++ [false]).length ≤ t - 1 := by rw [hlen0]; omega
          have hnot1 : ¬ (z ++ [true]).length ≤ t - 1 := by rw [hlen1]; omega
          rw [ite_neg hnot0, ite_neg hnot1, ite_pos (le_of_eq heq)]
          have hsub0 : (z ++ [false]).length - (t - 1) = 1 := by rw [hlen0]; omega
          have hsub1 : (z ++ [true]).length - (t - 1) = 1 := by rw [hlen1]; omega
          have htake0 : (z ++ [false]).take (t - 1) = z := by
            rw [← heq, List.take_left]
          have htake1 : (z ++ [true]).take (t - 1) = z := by
            rw [← heq, List.take_left]
          rw [hsub0, hsub1, htake0, htake1]
          linarith
        · have hz_gt : ¬ z.length ≤ t - 1 := by omega
          have hnot0 : ¬ (z ++ [false]).length ≤ t - 1 := by rw [hlen0]; omega
          have hnot1 : ¬ (z ++ [true]).length ≤ t - 1 := by rw [hlen1]; omega
          rw [ite_neg hnot0, ite_neg hnot1, ite_neg hz_gt]
          have hsub0 : (z ++ [false]).length - (t - 1) = (z.length - (t - 1)) + 1 := by
            rw [hlen0]; omega
          have hsub1 : (z ++ [true]).length - (t - 1) = (z.length - (t - 1)) + 1 := by
            rw [hlen1]; omega
          have htake0 : (z ++ [false]).take (t - 1) = z.take (t - 1) :=
            List.take_append_of_le_length (by omega)
          have htake1 : (z ++ [true]).take (t - 1) = z.take (t - 1) :=
            List.take_append_of_le_length (by omega)
          rw [hsub0, hsub1, htake0, htake1, pow_succ]
          linarith

/-- At depth `≥ t - 1` (`t ≥ 1`), `coinFlipCont M t` has **zero semimeasure defect**. -/
lemma semimeasureDefect_coinFlipCont_eq_zero (M : BinStr → ℝ) {t : ℕ} (ht : 1 ≤ t)
    {z : BinStr} (hz : t - 1 ≤ z.length) :
    semimeasureDefect (coinFlipCont M t) z = 0 := by
  unfold semimeasureDefect coinFlipCont
  have ht0 : t ≠ 0 := by omega
  rw [ite_neg ht0, ite_neg ht0, ite_neg ht0]
  have hlen0 : (z ++ [false]).length = z.length + 1 := by simp
  have hlen1 : (z ++ [true]).length = z.length + 1 := by simp
  have hnot0 : ¬ (z ++ [false]).length ≤ t - 1 := by rw [hlen0]; omega
  have hnot1 : ¬ (z ++ [true]).length ≤ t - 1 := by rw [hlen1]; omega
  rw [ite_neg hnot0, ite_neg hnot1]
  rcases eq_or_lt_of_le hz with heq | hgt
  · rw [ite_pos (le_of_eq heq.symm)]
    have hsub0 : (z ++ [false]).length - (t - 1) = 1 := by rw [hlen0]; omega
    have hsub1 : (z ++ [true]).length - (t - 1) = 1 := by rw [hlen1]; omega
    have htake0 : (z ++ [false]).take (t - 1) = z := by rw [heq, List.take_left]
    have htake1 : (z ++ [true]).take (t - 1) = z := by rw [heq, List.take_left]
    rw [hsub0, hsub1, htake0, htake1]
    ring
  · rw [ite_neg (not_le_of_gt hgt)]
    have hsub0 : (z ++ [false]).length - (t - 1) = (z.length - (t - 1)) + 1 := by rw [hlen0]; omega
    have hsub1 : (z ++ [true]).length - (t - 1) = (z.length - (t - 1)) + 1 := by rw [hlen1]; omega
    have htake0 : (z ++ [false]).take (t - 1) = z.take (t - 1) :=
      List.take_append_of_le_length (by omega)
    have htake1 : (z ++ [true]).take (t - 1) = z.take (t - 1) :=
      List.take_append_of_le_length (by omega)
    rw [hsub0, hsub1, htake0, htake1, pow_succ]
    ring

/-- **Master Weighted Lower-Bound Theorem for `solomonoffNorm M` and `M`:**
For **every** universal lower semicomputable semimeasure `M` and **every** lower semicomputable
weight sequence `w : ℕ → ℝ` with `Summable w` and `(∑' t, w t) ≤ 1`, there exists `c > 0` such that
for **every** infinite sequence `x : InfSeq` and **every** `t ≥ 1`:
`c * w t ≤ condPred (solomonoffNorm M) (wrongBitAt x t) (prefixBefore x t)`
and `c * w t ≤ condPred M (wrongBitAt x t) (prefixBefore x t)`. -/
theorem universal_wrongPred_lower_bound_of_weight {M : BinStr → ℝ} (hM : IsUniversalLSCSM M)
    {w : ℕ → ℝ} (hw_lsc : LowerSemicomputable w) (hw_sum : Summable w)
    (hw_le1 : (∑' t : ℕ, w t) ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (x : InfSeq) (t : ℕ), 1 ≤ t →
      c * w t ≤ condPred (solomonoffNorm M) (wrongBitAt x t) (prefixBefore x t) ∧
      c * w t ≤ condPred M (wrongBitAt x t) (prefixBefore x t) := by
  rcases hM.2.1 with ⟨_, φM, hφM_comp, hφM_mono, hφM_tend⟩
  -- Build the mixture `ν_w z := ∑' t, w t * coinFlipCont M t z`
  let νw : BinStr → ℝ := fun z => ∑' t : ℕ, w t * coinFlipCont M t z
  have hcont_semi : ∀ t, IsSemimeasure (coinFlipCont M t) :=
    fun t => isSemimeasure_coinFlipCont hM.1 t
  have hterm_sum : ∀ z, Summable (fun t => w t * coinFlipCont M t z) := by
    intro z
    refine Summable.of_nonneg_of_le
      (fun t => mul_nonneg (hw_lsc.1 t) ((hcont_semi t).1 z))
      (fun t => ?_) hw_sum
    calc w t * coinFlipCont M t z
        ≤ w t * 1 := mul_le_mul_of_nonneg_left (semimeasure_le_one (hcont_semi t) z) (hw_lsc.1 t)
      _ = w t := mul_one _
  have hνw_semi : IsSemimeasure νw := by
    refine ⟨fun z => tsum_nonneg fun t => mul_nonneg (hw_lsc.1 t) ((hcont_semi t).1 z), ?_, ?_⟩
    · calc νw []
          ≤ ∑' t : ℕ, w t := by
            refine (hterm_sum []).tsum_le_tsum (fun t => ?_) hw_sum
            calc w t * coinFlipCont M t []
                ≤ w t * 1 := mul_le_mul_of_nonneg_left (hcont_semi t).2.1 (hw_lsc.1 t)
              _ = w t := mul_one _
        _ ≤ 1 := hw_le1
    · intro z
      dsimp only [νw]
      rw [← (hterm_sum (z ++ [false])).tsum_add (hterm_sum (z ++ [true]))]
      refine ((hterm_sum (z ++ [false])).add (hterm_sum (z ++ [true]))).tsum_le_tsum
        (fun t => ?_) (hterm_sum z)
      have hst := (hcont_semi t).2.2 z
      have hw0 := hw_lsc.1 t
      nlinarith
  have hνw_lsc : LowerSemicomputable νw := by
    refine lowerSemicomputable_tsum_weighted hw_lsc hw_sum
      (fun t z => (hcont_semi t).1 z)
      (fun t z => semimeasure_le_one (hcont_semi t) z) ?_
    let φCont : (ℕ × BinStr) × ℕ → RatCode := fun tzs =>
      let t := tzs.1.1
      let z := tzs.1.2
      let s := tzs.2
      if t == 0 then ratZero
      else if decide (z.length ≤ t - 1) then φM (z, s)
      else ratMul (ratHalfPow (z.length - (t - 1))) (φM (z.take (t - 1), s))
    have hφCont_comp : Computable φCont := by
      have ht : Primrec fun tzs : (ℕ × BinStr) × ℕ => tzs.1.1 := Primrec.fst.comp Primrec.fst
      have hz : Primrec fun tzs : (ℕ × BinStr) × ℕ => tzs.1.2 := Primrec.snd.comp Primrec.fst
      have hs : Primrec fun tzs : (ℕ × BinStr) × ℕ => tzs.2 := Primrec.snd
      have ht_zero : Computable fun tzs : (ℕ × BinStr) × ℕ => tzs.1.1 == 0 :=
        (Primrec.beq.comp ht (Primrec.const 0)).to_comp
      have hlen_le : Computable fun tzs : (ℕ × BinStr) × ℕ => decide (tzs.1.2.length ≤ tzs.1.1 - 1) :=
        (Primrec.nat_le.decide.comp (Primrec.list_length.comp hz)
          (Primrec.nat_sub.comp ht (Primrec.const 1))).to_comp
      have hbranch1 : Computable fun tzs : (ℕ × BinStr) × ℕ => φM (tzs.1.2, tzs.2) :=
        hφM_comp.comp (hz.to_comp.pair hs.to_comp)
      have hhalf : Computable fun tzs : (ℕ × BinStr) × ℕ =>
          ratHalfPow (tzs.1.2.length - (tzs.1.1 - 1)) :=
        (primrec_ratHalfPow.comp (Primrec.nat_sub.comp (Primrec.list_length.comp hz)
          (Primrec.nat_sub.comp ht (Primrec.const 1)))).to_comp
      have htake : Computable fun tzs : (ℕ × BinStr) × ℕ =>
          φM (tzs.1.2.take (tzs.1.1 - 1), tzs.2) :=
        hφM_comp.comp ((Primrec.list_take.comp (Primrec.nat_sub.comp ht (Primrec.const 1)) hz).to_comp.pair
          hs.to_comp)
      have hbranch2 : Computable fun tzs : (ℕ × BinStr) × ℕ =>
          ratMul (ratHalfPow (tzs.1.2.length - (tzs.1.1 - 1)))
            (φM (tzs.1.2.take (tzs.1.1 - 1), tzs.2)) :=
        primrec_ratMul.to_comp.comp hhalf htake
      refine (Computable.cond ht_zero (Computable.const ratZero)
        (Computable.cond hlen_le hbranch1 hbranch2)).of_eq fun tzs => ?_
      dsimp only [φCont]
      cases tzs.1.1 == 0 <;> cases decide (tzs.1.2.length ≤ tzs.1.1 - 1) <;> rfl
    refine ⟨φCont, hφCont_comp, ?_, ?_⟩
    · intro t z s₁ s₂ hle
      dsimp only [φCont]
      by_cases ht0 : t = 0
      · simp [ht0]
      · have hne : (t == 0) = false := beq_eq_false_iff_ne.2 ht0
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases hlen : z.length ≤ t - 1
        · simp [hlen, hφM_mono z hle]
        · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte, evalRat_ratMul]
          exact mul_le_mul_of_nonneg_left (hφM_mono _ hle) (evalRat_nonneg _)
    · intro t z
      dsimp only [φCont]
      by_cases ht0 : t = 0
      · subst ht0
        simp [coinFlipCont]
      · have hne : (t == 0) = false := beq_eq_false_iff_ne.2 ht0
        simp only [hne, Bool.false_eq_true, ↓reduceIte, coinFlipCont, ht0]
        by_cases hlen : z.length ≤ t - 1
        · simp [hlen, hφM_tend z]
        · simp only [hlen, decide_false, Bool.false_eq_true, ↓reduceIte,
            evalRat_ratMul, evalRat_ratHalfPow]
          exact (hφM_tend (z.take (t - 1))).const_mul _
  -- Apply universality of `M` to `νw`!
  rcases hM.2.2 νw hνw_semi hνw_lsc with ⟨c₀, hc₀_pos, hc₀_dom⟩
  refine ⟨c₀ / 2, by positivity, fun x t ht1 => ?_⟩
  let z := prefixBefore x t
  let b := wrongBitAt x t
  have hz_len : z.length = t - 1 := length_prefixBefore x t
  have hzb_len : (z ++ [b]).length = t := by
    rw [List.length_append, hz_len, List.length_singleton]; omega
  have hcont_val : coinFlipCont M t (z ++ [b]) = (1 / 2 : ℝ) * M z := by
    unfold coinFlipCont
    have ht0 : t ≠ 0 := by omega
    have hnot_le : ¬ (z ++ [b]).length ≤ t - 1 := by rw [hzb_len]; omega
    rw [ite_neg ht0, ite_neg hnot_le]
    have hsub : (z ++ [b]).length - (t - 1) = 1 := by rw [hzb_len]; omega
    have htake : (z ++ [b]).take (t - 1) = z := by rw [← hz_len, List.take_left]
    rw [hsub, htake, pow_one]
  have hνw_ge : w t * ((1 / 2 : ℝ) * M z) ≤ νw (z ++ [b]) := by
    rw [← hcont_val]
    exact (hterm_sum (z ++ [b])).le_tsum t fun i _ =>
      mul_nonneg (hw_lsc.1 i) ((hcont_semi i).1 (z ++ [b]))
  have hM_zb_ge : (c₀ / 2) * w t * M z ≤ M (z ++ [b]) := by
    have hdom := hc₀_dom (z ++ [b])
    nlinarith
  have hMz_pos : 0 < M z := (universalLSCSM_pos hM z).1
  have hMsum_pos : 0 < M (z ++ [false]) + M (z ++ [true]) := (universalLSCSM_pos hM z).2
  have hMsum_le : M (z ++ [false]) + M (z ++ [true]) ≤ M z := hM.1.2.2 z
  have hcond_M : (c₀ / 2) * w t ≤ condPred M b z := by
    unfold condPred
    exact (le_div_iff₀ hMz_pos).2 hM_zb_ge
  have hcond_norm : condPred M b z ≤ condPred (solomonoffNorm M) b z := by
    rw [(solomonoffNorm_proper_and_cond hM).2.2.2 b z]
    unfold condPred solomonoffNormCond
    exact div_le_div_of_nonneg_left (hM.1.1 (z ++ [b])) hMsum_pos hMsum_le
  exact ⟨le_trans hcond_M hcond_norm, hcond_M⟩

/-- **Main Theorem 1 (Affirmative Resolution of Hutter's Conjecture `4k` `\PLCBDM` — `2^{-K(t)}` Bound):**
For **every** universal lower semicomputable semimeasure `M` (and specifically for `solomonoffPrior`),
its proper normalized Solomonoff measure `M_norm = solomonoffNorm M` satisfies:
1. `IsProperMeasure M_norm` and `∀ z, semimeasureDefect M_norm z = 0` (zero semimeasure defect);
2. There exists a universal constant `c > 0` such that for **every** infinite binary sequence
   `x : ℕ → Bool` and **every** time step `t ≥ 1`,
   `c * (1 / 2 : ℝ) ^ K t ≤ condPred M_norm (wrongBitAt x t) (prefixBefore x t)`. -/
theorem hutter_problem_4k_solomonoff_norm_two_neg_K {M : BinStr → ℝ} (hM : IsUniversalLSCSM M) :
    IsProperMeasure (solomonoffNorm M) ∧
    (∀ z : BinStr, semimeasureDefect (solomonoffNorm M) z = 0) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (x : InfSeq) (t : ℕ), 1 ≤ t →
      c * ((1 / 2 : ℝ) ^ K t) ≤
        condPred (solomonoffNorm M) (wrongBitAt x t) (prefixBefore x t) ∧
      c * ((1 / 2 : ℝ) ^ K t) ≤
        condPred M (wrongBitAt x t) (prefixBefore x t) := by
  have hprop := solomonoffNorm_proper_and_cond hM
  have hK := summable_two_neg_K_and_tsum_le_one
  exact ⟨hprop.1, hprop.2.2.1,
    universal_wrongPred_lower_bound_of_weight hM lowerSemicomputable_two_neg_K hK.1 hK.2⟩

/-- Concrete instantiation of Main Theorem 1 for `solomonoffPrior`. -/
theorem hutter_problem_4k_concrete :
    IsProperMeasure (solomonoffNorm solomonoffPrior) ∧
    (∀ z : BinStr, semimeasureDefect (solomonoffNorm solomonoffPrior) z = 0) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ (x : InfSeq) (t : ℕ), 1 ≤ t →
      c * ((1 / 2 : ℝ) ^ K t) ≤
        condPred (solomonoffNorm solomonoffPrior) (wrongBitAt x t) (prefixBefore x t) := by
  rcases hutter_problem_4k_solomonoff_norm_two_neg_K isUniversalLSCSM_solomonoffPrior with
    ⟨hprop, hdef, c, hc, hbound⟩
  exact ⟨hprop, hdef, c, hc, fun x t ht => (hbound x t ht).1⟩

/-! ## Section 5: Online Kraft–Chaitin Theorem (via Explicit Buddy Allocator) & Computable Summable Dominance -/

/-- Pick the entry `(j, q) ∈ cands` maximizing depth `j` (`none` if empty). -/
def pickMaxDepth : List (ℕ × BinStr) → Option (ℕ × BinStr)
  | [] => none
  | hd :: tl =>
    match pickMaxDepth tl with
    | none => some hd
    | some best => if decide (best.1 ≤ hd.1) then some hd else some best

lemma primrec_pickMaxDepth : Primrec pickMaxDepth := by
  have h := Primrec.list_foldr Primrec.id (Primrec.const (none : Option (ℕ × BinStr)))
    (Primrec.to₂ (Primrec.option_casesOn (Primrec.snd.comp Primrec.snd)
      (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.to₂ (Primrec.cond
        (Primrec.nat_le.decide.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))))
        (Primrec.option_some.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
        (Primrec.option_some.comp Primrec.snd)))))
  refine h.of_eq fun L => ?_
  dsimp only [id]
  induction L with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.foldr_cons, ih]
    dsimp only [pickMaxDepth]
    cases pickMaxDepth tl with
    | none => rfl
    | some best =>
      dsimp only
      cases decide (best.1 ≤ hd.1) <;> rfl

lemma pickMaxDepth_eq_none_iff {L : List (ℕ × BinStr)} :
    pickMaxDepth L = none ↔ L = [] := by
  induction L with
  | nil => simp [pickMaxDepth]
  | cons hd tl _ =>
    simp only [pickMaxDepth, reduceCtorEq, iff_false]
    cases pickMaxDepth tl <;> simp; split_ifs <;> simp

lemma pickMaxDepth_spec {L : List (ℕ × BinStr)} {jq : ℕ × BinStr}
    (h : pickMaxDepth L = some jq) :
    jq ∈ L ∧ ∀ x ∈ L, x.1 ≤ jq.1 := by
  induction L generalizing jq with
  | nil => simp [pickMaxDepth] at h
  | cons hd tl ih =>
    simp only [pickMaxDepth] at h
    cases htl : pickMaxDepth tl with
    | none =>
      rw [htl] at h
      simp only [Option.some.injEq] at h
      subst h
      have htl_nil := pickMaxDepth_eq_none_iff.1 htl
      subst htl_nil
      simp
    | some best =>
      rw [htl] at h
      rcases ih htl with ⟨hmem_tl, hmax_tl⟩
      by_cases hle : best.1 ≤ hd.1
      · simp only [hle, decide_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hxtl
        · exact le_rfl
        · exact le_trans (hmax_tl x hxtl) hle
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_of_mem _ hmem_tl, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hxtl
        · omega
        · exact hmax_tl x hxtl

/-- Single allocation step of the Explicit Dyadic Buddy Allocator:
given `pool : List (ℕ × BinStr)` and requested codeword length `ℓ : ℕ`, finds the deepest free node
`(j, q)` in `pool` with `j ≤ ℓ`, removes it, inserts right-siblings `(j + 1 + k, q ++ 0^k ++ [1])`
for `0 ≤ k < ℓ - j`, and returns the allocated codeword `q ++ 0^(ℓ - j)` of length `ℓ`. -/
def buddyAllocOne (pool : List (ℕ × BinStr)) (ℓ : ℕ) : Option (List (ℕ × BinStr) × BinStr) :=
  match pickMaxDepth (pool.filter (fun jq => decide (jq.1 ≤ ℓ))) with
  | none => none
  | some (j, q) =>
    let rest := pool.filter (fun jq => decide (jq.1 ≠ j))
    let splitNodes := (List.range (ℓ - j)).map (fun k =>
      (j + 1 + k, q ++ replicateFalse k ++ [true]))
    some (rest ++ splitNodes, q ++ replicateFalse (ℓ - j))

lemma primrec_buddyAllocOne : Primrec₂ buddyAllocOne := by
  have hfilt1 : Primrec fun x : List (ℕ × BinStr) × ℕ =>
      x.1.filter (fun jq => decide (jq.1 ≤ x.2)) := by
    have hrel : PrimrecRel (fun (jq : ℕ × BinStr) (ℓ : ℕ) => jq.1 ≤ ℓ) :=
      Primrec.nat_le.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    exact (hrel.listFilter.comp Primrec.fst Primrec.snd).of_eq fun x => by simp
  have hpool : Primrec fun z : (List (ℕ × BinStr) × ℕ) × (ℕ × BinStr) => z.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hℓ : Primrec fun z : (List (ℕ × BinStr) × ℕ) × (ℕ × BinStr) => z.1.2 :=
    Primrec.snd.comp Primrec.fst
  have hj : Primrec fun z : (List (ℕ × BinStr) × ℕ) × (ℕ × BinStr) => z.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hq : Primrec fun z : (List (ℕ × BinStr) × ℕ) × (ℕ × BinStr) => z.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hrest : Primrec fun z : (List (ℕ × BinStr) × ℕ) × (ℕ × BinStr) =>
      z.1.1.filter (fun jq => decide (jq.1 ≠ z.2.1)) := by
    have hrel : PrimrecRel (fun (jq : ℕ × BinStr) (j : ℕ) => jq.1 ≠ j) :=
      PrimrecPred.not (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    exact (hrel.listFilter.comp hpool hj).of_eq fun z => by simp
  have hsplit : Primrec fun z : (List (ℕ × BinStr) × ℕ) × (ℕ × BinStr) =>
      (List.range (z.1.2 - z.2.1)).map (fun k =>
        (z.2.1 + 1 + k, z.2.2 ++ replicateFalse k ++ [true])) := by
    have hitem : Primrec fun zk : ((List (ℕ × BinStr) × ℕ) × (ℕ × BinStr)) × ℕ =>
        (zk.1.2.1 + 1 + zk.2, zk.1.2.2 ++ replicateFalse zk.2 ++ [true]) := by
      have hj' : Primrec fun zk : ((List (ℕ × BinStr) × ℕ) × (ℕ × BinStr)) × ℕ => zk.1.2.1 :=
        hj.comp Primrec.fst
      have hq' : Primrec fun zk : ((List (ℕ × BinStr) × ℕ) × (ℕ × BinStr)) × ℕ => zk.1.2.2 :=
        hq.comp Primrec.fst
      have hk : Primrec fun zk : ((List (ℕ × BinStr) × ℕ) × (ℕ × BinStr)) × ℕ => zk.2 :=
        Primrec.snd
      have hdepth := Primrec.nat_add.comp (Primrec.succ.comp hj') hk
      have hstr := Primrec.list_concat.comp
        (Primrec.list_append.comp hq' (primrec_replicateFalse.comp hk))
        (Primrec.const true)
      exact Primrec₂.pair.comp hdepth hstr
    exact Primrec.list_map (Primrec.list_range.comp (Primrec.nat_sub.comp hℓ hj)) hitem.to₂
  have hcode := Primrec.list_append.comp hq (primrec_replicateFalse.comp (Primrec.nat_sub.comp hℓ hj))
  have hprim := Primrec.option_casesOn (primrec_pickMaxDepth.comp hfilt1)
    (Primrec.const (none : Option (List (ℕ × BinStr) × BinStr)))
    (Primrec.to₂ (Primrec.option_some.comp
      (Primrec₂.pair.comp (Primrec.list_append.comp hrest hsplit) hcode)))
  refine hprim.of_eq fun x => ?_
  unfold buddyAllocOne
  dsimp only
  rcases pickMaxDepth (x.1.filter (fun jq => decide (jq.1 ≤ x.2))) with _ | ⟨j, q⟩ <;> rfl

/-- Weight of a request `Option (ℕ × ℕ)`: `0` for `none`, `(1 / 2) ^ ℓ` for `some (t, ℓ)`. -/
noncomputable def reqWeight : Option (ℕ × ℕ) → ℝ
  | none => 0
  | some (_, ℓ) => (1 / 2 : ℝ) ^ ℓ

/-- Geometric identity: `(1 / 2) ^ j = (∑ k ∈ range d, (1 / 2) ^ (j + 1 + k)) + (1 / 2) ^ (j + d)`. -/
lemma half_pow_split_sum (j d : ℕ) :
    ((1 / 2 : ℝ) ^ j) =
      (∑ k ∈ Finset.range d, ((1 / 2 : ℝ) ^ (j + 1 + k))) + ((1 / 2 : ℝ) ^ (j + d)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : j + 1 + d = j + d + 1 := by omega
    have h2 : j + (d + 1) = j + d + 1 := by omega
    rw [h1, h2, pow_succ]
    ring

/-- Upper bound on a `Nodup` list of depths all `≥ ℓ + 1`: their dyadic weights sum to `< (1 / 2) ^ ℓ`. -/
lemma sum_nodup_depths_gt_lt {depths : List ℕ} {ℓ : ℕ}
    (hnodup : depths.Nodup) (hgt : ∀ i ∈ depths, ℓ + 1 ≤ i) :
    (depths.map (fun i => ((1 / 2 : ℝ) ^ i))).sum < (1 / 2 : ℝ) ^ ℓ := by
  let S : Finset ℕ := depths.toFinset
  have hsum_eq : (depths.map (fun i => ((1 / 2 : ℝ) ^ i))).sum =
      ∑ i ∈ S, ((1 / 2 : ℝ) ^ i) := by
    dsimp only [S]
    rw [List.sum_toFinset _ hnodup]
  rw [hsum_eq]
  let D := S.sup id
  have hsub : S ⊆ (Finset.range (D + 1 - (ℓ + 1))).map
      ⟨fun k => ℓ + 1 + k, fun k₁ k₂ h => by dsimp at h; omega⟩ := by
    intro i hi
    have hi_lo : ℓ + 1 ≤ i := hgt i (List.mem_toFinset.1 hi)
    have hi_hi : i ≤ D := Finset.le_sup (f := id) hi
    simp only [Finset.mem_map, Finset.mem_range]
    refine ⟨i - (ℓ + 1), by omega, ?_⟩
    change ℓ + 1 + (i - (ℓ + 1)) = i
    omega
  calc ∑ i ∈ S, ((1 / 2 : ℝ) ^ i)
      ≤ ∑ i ∈ (Finset.range (D + 1 - (ℓ + 1))).map
          ⟨fun k => ℓ + 1 + k, fun k₁ k₂ h => by dsimp at h; omega⟩, ((1 / 2 : ℝ) ^ i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ k ∈ Finset.range (D + 1 - (ℓ + 1)), ((1 / 2 : ℝ) ^ (ℓ + 1 + k)) := by
        rw [Finset.sum_map]; rfl
    _ < ((1 / 2 : ℝ) ^ ℓ) := by
        have hsplit := half_pow_split_sum ℓ (D + 1 - (ℓ + 1))
        have hrem_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ (ℓ + (D + 1 - (ℓ + 1))) := by positivity
        linarith

lemma replicateFalse_true_incomparable_lt {k₁ k₂ : ℕ} (hlt : k₁ < k₂) :
    ¬ (replicateFalse k₁ ++ [true] <+: replicateFalse k₂ ++ [true]) ∧
    ¬ (replicateFalse k₂ ++ [true] <+: replicateFalse k₁ ++ [true]) := by
  refine ⟨?_, ?_⟩
  · induction k₁ generalizing k₂ with
    | zero =>
      rcases k₂ with _ | k₂; · omega
      simp [replicateFalse_zero, replicateFalse_succ_eq_cons]
    | succ k₁ ih =>
      rcases k₂ with _ | k₂; · omega
      simp only [replicateFalse_succ_eq_cons, List.cons_append, List.cons_prefix_cons, true_and]
      exact ih (by omega)
  · intro hpre
    have hlen := List.IsPrefix.length_le hpre
    simp only [List.length_append, length_replicateFalse, List.length_singleton] at hlen
    omega

lemma replicateFalse_true_incomparable_all_false {k d : ℕ} (hlt : k < d) :
    ¬ (replicateFalse k ++ [true] <+: replicateFalse d) ∧
    ¬ (replicateFalse d <+: replicateFalse k ++ [true]) := by
  induction k generalizing d with
  | zero =>
    rcases d with _ | d; · omega
    simp [replicateFalse_zero, replicateFalse_succ_eq_cons]
  | succ k ih =>
    rcases d with _ | d; · omega
    simp only [replicateFalse_succ_eq_cons, List.cons_append, List.cons_prefix_cons, true_and]
    exact ih (by omega)

/-- Prefix-incomparability of two extensions `q ++ u₁`, `q ++ u₂` against an external string `r`
incomparable with `q`. -/
lemma incomparable_of_incomparable_prefix {q u r : BinStr}
    (hn1 : ¬ (q <+: r)) (hn2 : ¬ (r <+: q)) :
    ¬ (q ++ u <+: r) ∧ ¬ (r <+: q ++ u) := by
  refine ⟨?_, ?_⟩
  · intro hpre
    exact hn1 ((List.prefix_append q u).trans hpre)
  · intro hpre
    rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append q u) with h1 | h2
    · exact hn2 h1
    · exact hn1 h2

/-- Core correctness theorem for `buddyAllocOne`: preserves all four Buddy invariants! -/
lemma buddyAllocOne_correct {pool : List (ℕ × BinStr)} {alloc : List (BinStr × ℕ)}
    {ℓ out : ℕ}
    (hinv_len : ∀ jq ∈ pool, jq.2.length = jq.1)
    (hinv_nodup : (pool.map Prod.fst).Nodup)
    (hinv_incomp_pool : ∀ jq₁ ∈ pool, ∀ jq₂ ∈ pool, jq₁.2 <+: jq₂.2 → jq₁ = jq₂)
    (hinv_incomp_cross : ∀ jq ∈ pool, ∀ py ∈ alloc, ¬ (jq.2 <+: py.1) ∧ ¬ (py.1 <+: jq.2))
    (hinv_incomp_alloc : ∀ py₁ ∈ alloc, ∀ py₂ ∈ alloc, py₁.1 <+: py₂.1 → py₁ = py₂)
    (hinv_sum : (pool.map (fun jq => ((1 / 2 : ℝ) ^ jq.1))).sum +
        (alloc.map (fun py => ((1 / 2 : ℝ) ^ py.1.length))).sum = 1)
    (hbudget : (alloc.map (fun py => ((1 / 2 : ℝ) ^ py.1.length))).sum + ((1 / 2 : ℝ) ^ ℓ) ≤ 1) :
    ∃ pool' p,
      buddyAllocOne pool ℓ = some (pool', p) ∧
      p.length = ℓ ∧
      (∀ jq ∈ pool', jq.2.length = jq.1) ∧
      (pool'.map Prod.fst).Nodup ∧
      (∀ jq₁ ∈ pool', ∀ jq₂ ∈ pool', jq₁.2 <+: jq₂.2 → jq₁ = jq₂) ∧
      (∀ jq ∈ pool', ∀ py ∈ (alloc ++ [(p, out)]), ¬ (jq.2 <+: py.1) ∧ ¬ (py.1 <+: jq.2)) ∧
      (∀ py₁ ∈ (alloc ++ [(p, out)]), ∀ py₂ ∈ (alloc ++ [(p, out)]), py₁.1 <+: py₂.1 → py₁ = py₂) ∧
      (pool'.map (fun jq => ((1 / 2 : ℝ) ^ jq.1))).sum +
        ((alloc ++ [(p, out)]).map (fun py => ((1 / 2 : ℝ) ^ py.1.length))).sum = 1 := by
  -- Step 1: Show `cands := pool.filter (fun jq => decide (jq.1 ≤ ℓ))` is nonempty!
  let cands := pool.filter (fun jq => decide (jq.1 ≤ ℓ))
  have hcands_ne : cands ≠ [] := by
    intro hemp
    have hall_gt : ∀ i ∈ pool.map Prod.fst, ℓ + 1 ≤ i := by
      intro i hi
      rcases List.mem_map.1 hi with ⟨jq, hjq, rfl⟩
      have hnot : jq ∉ cands := by rw [hemp]; simp
      have hfilt : ¬ jq.1 ≤ ℓ := by
        intro hle
        exact hnot (List.mem_filter.2 ⟨hjq, decide_eq_true hle⟩)
      omega
    have hlt := sum_nodup_depths_gt_lt hinv_nodup hall_gt
    have hmap_eq : (pool.map Prod.fst).map (fun i => ((1 / 2 : ℝ) ^ i)) =
        pool.map (fun jq => ((1 / 2 : ℝ) ^ jq.1)) := by
      rw [List.map_map]; rfl
    rw [hmap_eq] at hlt
    linarith
  rcases hpick : pickMaxDepth cands with _ | ⟨j, q⟩
  · exact False.elim (hcands_ne (pickMaxDepth_eq_none_iff.1 hpick))
  rcases pickMaxDepth_spec hpick with ⟨hjq_cands, hjq_max⟩
  rcases List.mem_filter.1 hjq_cands with ⟨hjq_pool, hj_le_dec⟩
  have hj_le : j ≤ ℓ := of_decide_eq_true hj_le_dec
  have hq_len : q.length = j := hinv_len (j, q) hjq_pool
  -- Notice NO `(i, r) ∈ pool` has `j < i ≤ ℓ`!
  have hno_between : ∀ ir ∈ pool, ¬ (j < ir.1 ∧ ir.1 ≤ ℓ) := by
    intro ir hir ⟨hgt, hle⟩
    have hmem_c : ir ∈ cands := List.mem_filter.2 ⟨hir, decide_eq_true hle⟩
    have := hjq_max ir hmem_c
    omega
  -- Also `(j, q)` is the UNIQUE element in `pool` with `.1 = j`!
  have huniq_j : ∀ ir ∈ pool, ir.1 = j → ir = (j, q) := by
    intro ir hir heq
    have hnodup_perm := hinv_nodup
    have : ∀ L : List (ℕ × BinStr), (L.map Prod.fst).Nodup →
        ∀ a ∈ L, ∀ b ∈ L, a.1 = b.1 → a = b := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.map_cons, List.nodup_cons]
        rintro ⟨hx_not, hxs_nd⟩ a ha b hb hab
        rcases List.mem_cons.1 ha with rfl | haxs <;> rcases List.mem_cons.1 hb with rfl | hbxs
        · rfl
        · exfalso; apply hx_not; rw [hab]; exact List.mem_map_of_mem hbxs
        · exfalso; apply hx_not; rw [← hab]; exact List.mem_map_of_mem haxs
        · exact ih hxs_nd a haxs b hbxs hab
    exact this pool hnodup_perm ir hir (j, q) hjq_pool heq
  let rest := pool.filter (fun ir => decide (ir.1 ≠ j))
  let splitNodes := (List.range (ℓ - j)).map (fun k =>
    (j + 1 + k, q ++ replicateFalse k ++ [true]))
  let pool' := rest ++ splitNodes
  let p := q ++ replicateFalse (ℓ - j)
  have hbuddy_eq : buddyAllocOne pool ℓ = some (pool', p) := by
    unfold buddyAllocOne
    change (match pickMaxDepth cands with
      | none => none
      | some (j, q) => _) = some (pool', p)
    rw [hpick]
  have hp_len : p.length = ℓ := by
    dsimp only [p]
    rw [List.length_append, hq_len, length_replicateFalse]
    omega
  -- Helper: every `ir ∈ rest` is in `pool` and `ir ≠ (j, q)`, hence incomparable with `q`!
  have hrest_incomp_q : ∀ ir ∈ rest, ¬ (q <+: ir.2) ∧ ¬ (ir.2 <+: q) := by
    intro ir hir
    rcases List.mem_filter.1 hir with ⟨hir_pool, hne_dec⟩
    have hne_j : ir.1 ≠ j := of_decide_eq_true hne_dec
    have hne : ir ≠ (j, q) := fun h => hne_j (congrArg Prod.fst h)
    exact ⟨fun hp1 => hne (hinv_incomp_pool (j, q) hjq_pool ir hir_pool hp1).symm,
           fun hp2 => hne (hinv_incomp_pool ir hir_pool (j, q) hjq_pool hp2)⟩
  refine ⟨pool', p, hbuddy_eq, hp_len, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Inv 1: lengths in `pool'`
    intro jq hjq
    rcases List.mem_append.1 hjq with hrest | hsplit
    · exact hinv_len jq (List.mem_filter.1 hrest).1
    · rcases List.mem_map.1 hsplit with ⟨k, _, rfl⟩
      simp [hq_len]; omega
  · -- Inv 2: `(pool'.map Prod.fst).Nodup`
    dsimp only [pool']
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact ((List.filter_sublist (l := pool)).map Prod.fst).nodup hinv_nodup
    · have hmap_split : splitNodes.map Prod.fst = (List.range (ℓ - j)).map (fun k => j + 1 + k) := by
        dsimp only [splitNodes]
        rw [List.map_map]; rfl
      rw [hmap_split]
      exact List.Nodup.map (fun k₁ k₂ h => by omega) List.nodup_range
    · intro d₁ hd₁ d₂ hd₂ heq
      rcases List.mem_map.1 hd₁ with ⟨ir, hir, rfl⟩
      rcases List.mem_map.1 hd₂ with ⟨sn, hsn, rfl⟩
      rcases List.mem_filter.1 hir with ⟨hir_pool, _⟩
      rcases List.mem_map.1 hsn with ⟨k, hk, rfl⟩
      have hk_lt : k < ℓ - j := List.mem_range.1 hk
      exact hno_between ir hir_pool ⟨by omega, by omega⟩
  · -- Inv 3: pairwise incomparability inside `pool'`
    intro jq₁ h₁ jq₂ h₂ hpre
    rcases List.mem_append.1 h₁ with hr₁ | hs₁ <;> rcases List.mem_append.1 h₂ with hr₂ | hs₂
    · exact hinv_incomp_pool jq₁ (List.mem_filter.1 hr₁).1 jq₂ (List.mem_filter.1 hr₂).1 hpre
    · rcases List.mem_map.1 hs₂ with ⟨k, _, rfl⟩
      have hin := hrest_incomp_q jq₁ hr₁
      have hext := incomparable_of_incomparable_prefix (u := replicateFalse k ++ [true]) hin.1 hin.2
      rw [List.append_assoc] at hpre
      exact False.elim (hext.2 hpre)
    · rcases List.mem_map.1 hs₁ with ⟨k, _, rfl⟩
      have hin := hrest_incomp_q jq₂ hr₂
      have hext := incomparable_of_incomparable_prefix (u := replicateFalse k ++ [true]) hin.1 hin.2
      rw [List.append_assoc] at hpre
      exact False.elim (hext.1 hpre)
    · rcases List.mem_map.1 hs₁ with ⟨k₁, _, rfl⟩
      rcases List.mem_map.1 hs₂ with ⟨k₂, _, rfl⟩
      simp only [List.append_assoc, List.prefix_append_right_inj] at hpre
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · exact False.elim ((replicateFalse_true_incomparable_lt hlt).1 hpre)
      · rfl
      · exact False.elim ((replicateFalse_true_incomparable_lt hgt).2 hpre)
  · -- Inv 4: cross-incomparability between `pool'` and `alloc ++ [(p, out)]`
    intro jq hjq py hpy
    rcases List.mem_append.1 hjq with hr | hs <;>
      rcases List.mem_append.1 hpy with ha | hp_single
    · exact hinv_incomp_cross jq (List.mem_filter.1 hr).1 py ha
    · simp only [List.mem_singleton] at hp_single; subst hp_single
      have hin := hrest_incomp_q jq hr
      have hext := incomparable_of_incomparable_prefix (u := replicateFalse (ℓ - j)) hin.1 hin.2
      exact ⟨hext.2, hext.1⟩
    · rcases List.mem_map.1 hs with ⟨k, _, rfl⟩
      have hin := hinv_incomp_cross (j, q) hjq_pool py ha
      have hext := incomparable_of_incomparable_prefix (u := replicateFalse k ++ [true]) hin.1 hin.2
      rw [List.append_assoc]
      exact hext
    · simp only [List.mem_singleton] at hp_single; subst hp_single
      rcases List.mem_map.1 hs with ⟨k, hk, rfl⟩
      have hk_lt : k < ℓ - j := List.mem_range.1 hk
      dsimp only [p]
      rw [List.append_assoc, List.prefix_append_right_inj, List.prefix_append_right_inj]
      exact replicateFalse_true_incomparable_all_false hk_lt
  · -- Inv 5: pairwise incomparability inside `alloc ++ [(p, out)]`
    intro py₁ h₁ py₂ h₂ hpre
    rcases List.mem_append.1 h₁ with ha₁ | hp₁ <;> rcases List.mem_append.1 h₂ with ha₂ | hp₂
    · exact hinv_incomp_alloc py₁ ha₁ py₂ ha₂ hpre
    · simp only [List.mem_singleton] at hp₂; subst hp₂
      have hin := hinv_incomp_cross (j, q) hjq_pool py₁ ha₁
      have hext := incomparable_of_incomparable_prefix (u := replicateFalse (ℓ - j)) hin.1 hin.2
      exact False.elim (hext.2 hpre)
    · simp only [List.mem_singleton] at hp₁; subst hp₁
      have hin := hinv_incomp_cross (j, q) hjq_pool py₂ ha₂
      have hext := incomparable_of_incomparable_prefix (u := replicateFalse (ℓ - j)) hin.1 hin.2
      exact False.elim (hext.1 hpre)
    · simp only [List.mem_singleton] at hp₁ hp₂
      rw [hp₁, hp₂]
  · -- Inv 6: exact weight conservation!
    have hpool_perm : (pool.map (fun ir => ((1 / 2 : ℝ) ^ ir.1))).sum =
        (rest.map (fun ir => ((1 / 2 : ℝ) ^ ir.1))).sum + ((1 / 2 : ℝ) ^ j) := by
      have hpart : ∀ L : List (ℕ × BinStr),
          (∀ ir ∈ L, ir.1 = j → ir = (j, q)) →
          (L.map Prod.fst).Nodup →
          ((j, q) ∈ L →
            (L.map (fun ir => ((1 / 2 : ℝ) ^ ir.1))).sum =
              ((L.filter (fun ir => decide (ir.1 ≠ j))).map (fun ir => ((1 / 2 : ℝ) ^ ir.1))).sum +
                ((1 / 2 : ℝ) ^ j)) ∧
          ((j, q) ∉ L →
            (L.map (fun ir => ((1 / 2 : ℝ) ^ ir.1))).sum =
              ((L.filter (fun ir => decide (ir.1 ≠ j))).map (fun ir => ((1 / 2 : ℝ) ^ ir.1))).sum) := by
        intro L
        induction L with
        | nil => simp
        | cons x xs ih =>
          intro huniq hnd
          rw [List.map_cons, List.nodup_cons] at hnd
          rcases ih (fun ir hir => huniq ir (List.mem_cons_of_mem _ hir)) hnd.2 with ⟨ih_in, ih_out⟩
          refine ⟨?_, ?_⟩
          · intro hmem
            rcases List.mem_cons.1 hmem with rfl | hxs
            · have hnot_xs : (j, q) ∉ xs := fun hm => hnd.1 (List.mem_map_of_mem hm)
              simp only [List.map_cons, List.sum_cons, List.filter_cons, ne_eq, not_true_eq_false,
                decide_false, Bool.false_eq_true, ↓reduceIte]
              rw [ih_out hnot_xs, add_comm]
            · have hx_ne : x.1 ≠ j := fun heq => by
                have hx_eq := huniq x List.mem_cons_self heq
                subst hx_eq
                exact hnd.1 (List.mem_map_of_mem hxs)
              have hdec : decide (x.1 ≠ j) = true := decide_eq_true hx_ne
              simp only [List.filter_cons, hdec, ↓reduceIte, List.map_cons, List.sum_cons]
              rw [ih_in hxs]; ring
          · intro hnot
            have hx_ne : x.1 ≠ j := fun heq =>
              hnot (List.mem_cons.2 (Or.inl (huniq x List.mem_cons_self heq).symm))
            have hnot_xs : (j, q) ∉ xs := fun hm => hnot (List.mem_cons_of_mem _ hm)
            have hdec : decide (x.1 ≠ j) = true := decide_eq_true hx_ne
            simp only [List.filter_cons, hdec, ↓reduceIte, List.map_cons, List.sum_cons]
            rw [ih_out hnot_xs]
      exact (hpart pool huniq_j hinv_nodup).1 hjq_pool
    have hsplit_sum : (splitNodes.map (fun ir => ((1 / 2 : ℝ) ^ ir.1))).sum =
        ∑ k ∈ Finset.range (ℓ - j), ((1 / 2 : ℝ) ^ (j + 1 + k)) := by
      have haux : ∀ m a, ((List.range m).map (fun k => ((1 / 2 : ℝ) ^ (a + k)))).sum =
          ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ (a + k)) := by
        intro m a
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
          simp
      dsimp only [splitNodes]
      rw [List.map_map]
      exact haux (ℓ - j) (j + 1)
    have hgeom := half_pow_split_sum j (ℓ - j)
    have hjd : j + (ℓ - j) = ℓ := by omega
    rw [hjd] at hgeom
    dsimp only [pool']
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton, hp_len]
    linarith

/-- Running the Buddy Allocator over a computable request stream `req : ℕ → Option (ℕ × ℕ)`. -/
def buddyRun (req : ℕ → Option (ℕ × ℕ)) : ℕ → List (ℕ × BinStr) × List (BinStr × ℕ)
  | 0 => ([(0, [])], [])
  | n + 1 =>
    let state := buddyRun req n
    match req n with
    | none => state
    | some (out, ℓ) =>
      match buddyAllocOne state.1 ℓ with
      | none => state
      | some (pool', p) => (pool', state.2 ++ [(p, out)])

/-- **The Online Kraft–Chaitin Theorem (`kraft_chaitin`):**
Given any computable sequence of requests `req : ℕ → Option (ℕ × ℕ)` (`n ↦ some (t_n, ℓ_n)` or `none`)
satisfying `∀ N, ∑ n ∈ Finset.range N, reqWeight (req n) ≤ 1`, there exists a prefix-free partial
recursive machine `U : BinStr →. ℕ` (`IsPrefixFreeMachine U`) and an additive constant `C : ℕ`
such that whenever `req n = some (t, ℓ)`, there exists `p` with `t ∈ U p ∧ p.length = ℓ`, and
consequently **`K t ≤ ℓ + C`**. -/
theorem kraft_chaitin {req : ℕ → Option (ℕ × ℕ)}
    (hreq_comp : Computable req)
    (hreq_kraft : ∀ N : ℕ, (∑ n ∈ Finset.range N, reqWeight (req n)) ≤ 1) :
    ∃ (U : BinStr →. ℕ), IsPrefixFreeMachine U ∧
      (∀ n t ℓ, req n = some (t, ℓ) → ∃ p : BinStr, t ∈ U p ∧ p.length = ℓ) ∧
      ∃ C : ℕ, ∀ n t ℓ, req n = some (t, ℓ) → K t ≤ ℓ + C := by
  -- Prove by induction on `N` all invariants of `buddyRun req N`!
  have hrun_inv : ∀ N : ℕ,
      let st := buddyRun req N
      (∀ jq ∈ st.1, jq.2.length = jq.1) ∧
      (st.1.map Prod.fst).Nodup ∧
      (∀ jq₁ ∈ st.1, ∀ jq₂ ∈ st.1, jq₁.2 <+: jq₂.2 → jq₁ = jq₂) ∧
      (∀ jq ∈ st.1, ∀ py ∈ st.2, ¬ (jq.2 <+: py.1) ∧ ¬ (py.1 <+: jq.2)) ∧
      (∀ py₁ ∈ st.2, ∀ py₂ ∈ st.2, py₁.1 <+: py₂.1 → py₁ = py₂) ∧
      (st.2.map (fun py => ((1 / 2 : ℝ) ^ py.1.length))).sum =
        (∑ n ∈ Finset.range N, reqWeight (req n)) ∧
      (st.1.map (fun jq => ((1 / 2 : ℝ) ^ jq.1))).sum +
        (st.2.map (fun py => ((1 / 2 : ℝ) ^ py.1.length))).sum = 1 := by
    intro N
    induction N with
    | zero =>
      simp [buddyRun]
    | succ N ih =>
      rcases ih with ⟨h1, h2, h3, h4, h5, hsum_alloc, h6⟩
      dsimp only [buddyRun]
      cases hreqN : req N with
      | none =>
        dsimp only
        refine ⟨h1, h2, h3, h4, h5, ?_, h6⟩
        rw [Finset.sum_range_succ, hreqN, reqWeight, add_zero, hsum_alloc]
      | some tℓ =>
        rcases tℓ with ⟨t, ℓ⟩
        dsimp only
        have hbudg_N1 := hreq_kraft (N + 1)
        rw [Finset.sum_range_succ, hreqN, reqWeight, ← hsum_alloc] at hbudg_N1
        rcases buddyAllocOne_correct (out := t) h1 h2 h3 h4 h5 h6 hbudg_N1 with
          ⟨pool', p, halloc_eq, hp_len, h1', h2', h3', h4', h5', h6'⟩
        rw [halloc_eq]
        dsimp only
        refine ⟨h1', h2', h3', h4', h5', ?_, h6'⟩
        rw [List.map_append, List.sum_append, Finset.sum_range_succ, hreqN, reqWeight, hsum_alloc]
        simp [hp_len]
  have hrun_sublist : ∀ {n₁ n₂ : ℕ}, n₁ ≤ n₂ →
      ∃ tail, (buddyRun req n₂).2 = (buddyRun req n₁).2 ++ tail := by
    intro n₁ n₂ hle
    induction hle with
    | refl => exact ⟨[], by simp⟩
    | step _ ih =>
      rcases ih with ⟨tail, htail⟩
      dsimp only [buddyRun]
      rcases req _ with _ | ⟨t, ℓ⟩
      · dsimp only; exact ⟨tail, htail⟩
      · dsimp only
        rcases buddyAllocOne _ ℓ with _ | ⟨pool', p⟩
        · dsimp only; exact ⟨tail, htail⟩
        · dsimp only; exact ⟨tail ++ [(p, t)], by rw [htail, List.append_assoc]⟩
  -- Computability of `n ↦ buddyRun req n`
  have hrun_comp : Computable (buddyRun req) := by
    let stepAux : (List (ℕ × BinStr) × List (BinStr × ℕ)) → (ℕ × ℕ) →
        List (ℕ × BinStr) × List (BinStr × ℕ) := fun st outℓ =>
      match buddyAllocOne st.1 outℓ.2 with
      | none => st
      | some (pool', p) => (pool', st.2 ++ [(p, outℓ.1)])
    have hstepAux_prim : Primrec₂ stepAux := by
      have hst0 : Primrec fun x : (List (ℕ × BinStr) × List (BinStr × ℕ)) × (ℕ × ℕ) => x.1 :=
        Primrec.fst
      have hout0 : Primrec fun x : (List (ℕ × BinStr) × List (BinStr × ℕ)) × (ℕ × ℕ) => x.2.1 :=
        Primrec.fst.comp Primrec.snd
      have hℓ0 : Primrec fun x : (List (ℕ × BinStr) × List (BinStr × ℕ)) × (ℕ × ℕ) => x.2.2 :=
        Primrec.snd.comp Primrec.snd
      have halloc0 := primrec_buddyAllocOne.comp (Primrec.fst.comp hst0) hℓ0
      have hst1 : Primrec fun z : ((List (ℕ × BinStr) × List (BinStr × ℕ)) × (ℕ × ℕ)) ×
          (List (ℕ × BinStr) × BinStr) => z.1.1 := hst0.comp Primrec.fst
      have hout1 : Primrec fun z : ((List (ℕ × BinStr) × List (BinStr × ℕ)) × (ℕ × ℕ)) ×
          (List (ℕ × BinStr) × BinStr) => z.1.2.1 := hout0.comp Primrec.fst
      have hpool1 : Primrec fun z : ((List (ℕ × BinStr) × List (BinStr × ℕ)) × (ℕ × ℕ)) ×
          (List (ℕ × BinStr) × BinStr) => z.2.1 := Primrec.fst.comp Primrec.snd
      have hp1 : Primrec fun z : ((List (ℕ × BinStr) × List (BinStr × ℕ)) × (ℕ × ℕ)) ×
          (List (ℕ × BinStr) × BinStr) => z.2.2 := Primrec.snd.comp Primrec.snd
      have hconcat := Primrec.list_concat.comp
        (Primrec.snd.comp hst1) (Primrec₂.pair.comp hp1 hout1)
      have hp := Primrec.option_casesOn halloc0 hst0
        (Primrec.to₂ (Primrec₂.pair.comp hpool1 hconcat))
      refine hp.of_eq fun x => ?_
      dsimp only [stepAux]
      rcases buddyAllocOne x.1.1 x.2.2 with _ | ⟨pool', p⟩ <;> rfl
    let stepFn : ℕ → ℕ × (List (ℕ × BinStr) × List (BinStr × ℕ)) →
        List (ℕ × BinStr) × List (BinStr × ℕ) := fun _ nst =>
      match req nst.1 with
      | none => nst.2
      | some outℓ => stepAux nst.2 outℓ
    have hstep_comp : Computable₂ stepFn := by
      refine Computable₂.mk ?_
      have hn : Computable fun x : ℕ × (ℕ × (List (ℕ × BinStr) × List (BinStr × ℕ))) => x.2.1 :=
        Computable.fst.comp Computable.snd
      have hst : Computable fun x : ℕ × (ℕ × (List (ℕ × BinStr) × List (BinStr × ℕ))) => x.2.2 :=
        Computable.snd.comp Computable.snd
      have hbranch : Computable fun y : (ℕ × (ℕ × (List (ℕ × BinStr) × List (BinStr × ℕ)))) × (ℕ × ℕ) =>
          stepAux y.1.2.2 y.2 :=
        hstepAux_prim.to_comp.comp (hst.comp Computable.fst) Computable.snd
      refine (Computable.option_casesOn (hreq_comp.comp hn) hst hbranch.to₂).of_eq
        fun x => by dsimp only [stepFn]; cases req x.2.1 <;> rfl
    have hrec := Computable.nat_rec Computable.id
      (Computable.const ([(0, ([] : BinStr))], ([] : List (BinStr × ℕ))))
      hstep_comp
    refine hrec.of_eq fun n => ?_
    suffices ∀ m, Nat.rec (motive := fun _ => List (ℕ × BinStr) × List (BinStr × ℕ))
        ([(0, ([] : BinStr))], ([] : List (BinStr × ℕ)))
        (fun y IH => stepFn n (y, IH)) m = buddyRun req m from this n
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change stepFn n (m, Nat.rec (motive := fun _ => List (ℕ × BinStr) × List (BinStr × ℕ))
          ([(0, ([] : BinStr))], ([] : List (BinStr × ℕ)))
          (fun y IH => stepFn n (y, IH)) m) = buddyRun req (m + 1)
      rw [ih]
      dsimp only [stepFn, stepAux, buddyRun]
      cases req m with
      | none => rfl
      | some tℓ =>
        rcases tℓ with ⟨t, ℓ⟩
        cases buddyAllocOne (buddyRun req m).1 ℓ <;> rfl
  let U : BinStr →. ℕ := fun p => Nat.rfindOpt (fun n => List.lookup p (buddyRun req n).2)
  have hU_lookup_mono : ∀ p {n₁ n₂ out}, n₁ ≤ n₂ →
      List.lookup p (buddyRun req n₁).2 = some out →
      List.lookup p (buddyRun req n₂).2 = some out := by
    intro p n₁ n₂ out hle hl
    rcases hrun_sublist hle with ⟨tail, htail⟩
    rw [htail]
    exact lookup_append_of_mem hl
  have hmem_U : ∀ p out, out ∈ U p ↔ ∃ n, List.lookup p (buddyRun req n).2 = some out :=
    fun p out => Nat.rfindOpt_mono (fun hle hl => hU_lookup_mono p hle hl)
  have hU_pf : IsPrefixFreeMachine U := by
    refine ⟨?_, ?_⟩
    · refine Partrec.rfindOpt (Computable₂.mk ?_)
      exact (Primrec.listLookup.to_comp.comp
        (Computable.fst : Computable (Prod.fst : BinStr × ℕ → BinStr))
        (Computable.snd.comp (hrun_comp.comp
          (Computable.snd : Computable (Prod.snd : BinStr × ℕ → ℕ))))).of_eq
        fun pn => (lookup_instBEq_eq _ _).symm
    · intro p₁ hp₁ p₂ hp₂ hpre
      rcases Part.dom_iff_mem.1 hp₁ with ⟨y₁, hy₁⟩
      rcases Part.dom_iff_mem.1 hp₂ with ⟨y₂, hy₂⟩
      rcases (hmem_U p₁ y₁).1 hy₁ with ⟨n₁, hn₁⟩
      rcases (hmem_U p₂ y₂).1 hy₂ with ⟨n₂, hn₂⟩
      let M := max n₁ n₂
      have hm₁ := mem_of_lookup_eq_some (hU_lookup_mono p₁ (le_max_left n₁ n₂) hn₁)
      have hm₂ := mem_of_lookup_eq_some (hU_lookup_mono p₂ (le_max_right n₁ n₂) hn₂)
      have heq := (hrun_inv M).2.2.2.2.1 (p₁, y₁) hm₁ (p₂, y₂) hm₂ hpre
      exact congrArg Prod.fst heq
  have hU_alloc : ∀ n t ℓ, req n = some (t, ℓ) → ∃ p : BinStr, t ∈ U p ∧ p.length = ℓ := by
    intro n t ℓ hreqn
    rcases hrun_inv n with ⟨h1, h2, h3, h4, h5, hsum_alloc, h6⟩
    have hbudg := hreq_kraft (n + 1)
    rw [Finset.sum_range_succ, hreqn, reqWeight, ← hsum_alloc] at hbudg
    rcases buddyAllocOne_correct (out := t) h1 h2 h3 h4 h5 h6 hbudg with
      ⟨pool', p, halloc_eq, hp_len, _⟩
    refine ⟨p, ?_, hp_len⟩
    rw [hmem_U]
    refine ⟨n + 1, ?_⟩
    have hstep_eq : (buddyRun req (n + 1)).2 = (buddyRun req n).2 ++ [(p, t)] := by
      simp [buddyRun, hreqn, halloc_eq]
    have hmem_n1 : (p, t) ∈ (buddyRun req (n + 1)).2 := by rw [hstep_eq]; simp
    refine lookup_eq_some_of_mem_unique hmem_n1 fun py₁ h₁ py₂ h₂ heq1 => ?_
    exact (hrun_inv (n + 1)).2.2.2.2.1 py₁ h₁ py₂ h₂ (heq1 ▸ List.prefix_refl _)
  rcases univPrefixMachine_optimal hU_pf with ⟨C, hC⟩
  refine ⟨U, hU_pf, hU_alloc, C, fun n t ℓ hreqn => ?_⟩
  rcases hU_alloc n t ℓ hreqn with ⟨p, hpU, hp_len⟩
  rw [← hp_len]
  exact hC t p hpU

/-- **Levin–Chaitin Dominance Theorem for Prefix Kolmogorov Complexity (`2^{-K(t)}`):**
Every lower semicomputable nonnegative summable function `s : ℕ → ℝ` is multiplicatively
dominated by `(1 / 2 : ℝ) ^ K t`:
`∃ c_s > 0, ∀ t : ℕ, c_s * s t ≤ (1 / 2 : ℝ) ^ K t`. -/
theorem two_neg_K_dominates_lsc_summable {s : ℕ → ℝ}
    (hs_lsc : LowerSemicomputable s) (hs_sum : Summable s) :
    ∃ c_s : ℝ, 0 < c_s ∧ ∀ t : ℕ, c_s * s t ≤ (1 / 2 : ℝ) ^ K t := by
  rcases hs_lsc with ⟨hs_nonneg, φ, hφ_comp, hφ_mono, hφ_tend⟩
  -- Pick `B : ℕ` so that `∑' t, s t ≤ (2 : ℝ) ^ B / 4`, i.e., `2^{-(B + 2)} * ∑' t, s t ≤ 1 / 4`!
  obtain ⟨B, hB⟩ : ∃ B : ℕ, (∑' t : ℕ, s t) ≤ (2 : ℝ) ^ B := by
    obtain ⟨M, hM⟩ := exists_nat_gt (∑' t : ℕ, s t)
    refine ⟨M, le_of_lt (lt_of_lt_of_le hM ?_)⟩
    have : M ≤ 2 ^ M := Nat.lt_pow_self (by norm_num : 1 < 2) |>.le
    exact_mod_cast this
  -- Scaled approximation `φScaled (t, k) := ratMul (ratHalfPow (B + 2)) (φ (t, k))`
  let sScaled : ℕ → ℝ := fun t => ((1 / 2 : ℝ) ^ (B + 2)) * s t
  let φScaled : ℕ × ℕ → RatCode := fun tk => ratMul (ratHalfPow (B + 2)) (φ tk)
  have hφS_comp : Computable φScaled :=
    primrec_ratMul.to_comp.comp (Computable.const (ratHalfPow (B + 2))) hφ_comp
  have hφS_eval : ∀ t k, evalRat (φScaled (t, k)) = ((1 / 2 : ℝ) ^ (B + 2)) * evalRat (φ (t, k)) := by
    intro t k; simp [φScaled, evalRat_ratMul, evalRat_ratHalfPow]
  have hφS_mono : ∀ t, Monotone (fun k => evalRat (φScaled (t, k))) := by
    intro t k₁ k₂ hle
    dsimp only
    rw [hφS_eval, hφS_eval]
    exact mul_le_mul_of_nonneg_left (hφ_mono t hle) (by positivity)
  have hφS_tend : ∀ t, Filter.Tendsto (fun k => evalRat (φScaled (t, k))) Filter.atTop (nhds (sScaled t)) := by
    intro t
    simp_rw [hφS_eval]
    exact (hφ_tend t).const_mul _
  have hsS_sum : Summable sScaled := hs_sum.mul_left _
  have hsS_tsum_le : (∑' t : ℕ, sScaled t) ≤ 1 / 4 := by
    dsimp only [sScaled]
    rw [tsum_mul_left]
    have hpow : ((1 / 2 : ℝ) ^ (B + 2)) * ((2 : ℝ) ^ B) = 1 / 4 := by
      rw [pow_add, show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num, mul_right_comm, ← mul_pow]
      norm_num
    calc ((1 / 2 : ℝ) ^ (B + 2)) * (∑' t : ℕ, s t)
        ≤ ((1 / 2 : ℝ) ^ (B + 2)) * ((2 : ℝ) ^ B) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = 1 / 4 := hpow
  have hsS_le_quarter : ∀ t, sScaled t ≤ 1 / 4 := by
    intro t
    exact le_trans (hsS_sum.le_tsum t fun i _ => mul_nonneg (by positivity) (hs_nonneg i)) hsS_tsum_le
  -- Emit request `(t, m)` (`m ≥ 2`) at the UNIQUE crossing stage `k` where `φScaled (t, k)` first reaches `(1/2)^m`!
  let crosses (t m k : ℕ) : Bool :=
    decide (2 ≤ m) && ratLeBool (ratHalfPow m) (φScaled (t, k)) &&
      match k with
      | 0 => true
      | k' + 1 => !ratLeBool (ratHalfPow m) (φScaled (t, k'))
  let req : ℕ → Option (ℕ × ℕ) := fun n =>
    let tmk := Denumerable.ofNat ((ℕ × ℕ) × ℕ) n
    if crosses tmk.1.1 tmk.1.2 tmk.2 then some tmk.1 else none
  have hreq_comp : Computable req := by
    have hcross_comp : Computable fun tmk : (ℕ × ℕ) × ℕ => crosses tmk.1.1 tmk.1.2 tmk.2 := by
      have ht : Primrec fun tmk : (ℕ × ℕ) × ℕ => tmk.1.1 := Primrec.fst.comp Primrec.fst
      have hm : Primrec fun tmk : (ℕ × ℕ) × ℕ => tmk.1.2 := Primrec.snd.comp Primrec.fst
      have hk : Primrec fun tmk : (ℕ × ℕ) × ℕ => tmk.2 := Primrec.snd
      have hm2 := (Primrec.nat_le.decide.comp (Primrec.const 2) hm).to_comp
      have hcur := primrec_ratLeBool.to_comp.comp
        (primrec_ratHalfPow.comp hm).to_comp (hφS_comp.comp (ht.to_comp.pair hk.to_comp))
      have hprev : Computable fun tmk : (ℕ × ℕ) × ℕ =>
          match tmk.2 with
          | 0 => true
          | k' + 1 => !ratLeBool (ratHalfPow tmk.1.2) (φScaled (tmk.1.1, k')) := by
        have hprev_succ : Computable fun x : ((ℕ × ℕ) × ℕ) × ℕ =>
            !ratLeBool (ratHalfPow x.1.1.2) (φScaled (x.1.1.1, x.2)) := by
          have ht' : Computable fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.1.1 :=
            (ht.comp Primrec.fst).to_comp
          have hm' : Primrec fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.1.1.2 :=
            hm.comp Primrec.fst
          have hk' : Computable fun x : ((ℕ × ℕ) × ℕ) × ℕ => x.2 := Computable.snd
          exact Primrec.not.to_comp.comp (primrec_ratLeBool.to_comp.comp
            (primrec_ratHalfPow.comp hm').to_comp
            (hφS_comp.comp (ht'.pair hk')))
        exact (Computable.nat_casesOn hk.to_comp (Computable.const true)
          hprev_succ.to₂).of_eq
          fun tmk => by rcases tmk.2 with _ | k' <;> rfl
      exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hm2 hcur) hprev
    have hof := Computable.ofNat ((ℕ × ℕ) × ℕ)
    refine (Computable.cond (hcross_comp.comp hof)
      (Computable.option_some.comp (Primrec.fst.to_comp.comp hof))
      (Computable.const (none : Option (ℕ × ℕ)))).of_eq fun n => by
      dsimp only [req]
      cases crosses (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n).1.1
        (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n).1.2
        (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n).2 <;> rfl
  have hreach_of_cross : ∀ t m k, crosses t m k = true →
      2 ≤ m ∧ (1 / 2 : ℝ) ^ m ≤ evalRat (φScaled (t, k)) := by
    intro t m k hc
    dsimp only [crosses] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨hc.1.1, by simpa [evalRat_ratHalfPow] using (ratLeBool_eq_true_iff _ _).1 hc.1.2⟩
  -- Prove uniqueness of crossing `k` for each `(t, m)`
  have hcross_uniq : ∀ t m k₁ k₂, crosses t m k₁ = true → crosses t m k₂ = true → k₁ = k₂ := by
    intro t m k₁ k₂ hc₁ hc₂
    have hnot_prev : ∀ k', crosses t m (k' + 1) = true →
        ¬ ((1 / 2 : ℝ) ^ m ≤ evalRat (φScaled (t, k'))) := by
      intro k' hc
      dsimp only [crosses] at hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq] at hc
      intro hle
      exact hc.2 ((ratLeBool_eq_true_iff _ _).2 (by simpa [evalRat_ratHalfPow] using hle))
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · rcases k₂ with _ | k₂'; · omega
      exact False.elim (hnot_prev k₂' hc₂
        (le_trans (hreach_of_cross t m k₁ hc₁).2 (hφS_mono t (by omega))))
    · rfl
    · rcases k₁ with _ | k₁'; · omega
      exact False.elim (hnot_prev k₁' hc₁
        (le_trans (hreach_of_cross t m k₂ hc₂).2 (hφS_mono t (by omega))))
  -- Bound `∀ N, ∑ n ∈ Finset.range N, reqWeight (req n) ≤ 1`!
  have hreq_kraft : ∀ N : ℕ, (∑ n ∈ Finset.range N, reqWeight (req n)) ≤ 1 := by
    intro N
    let activeN := (Finset.range N).filter (fun n => (req n).isSome)
    have hactive_iff : ∀ n, n ∈ activeN ↔ n < N ∧
        crosses (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n).1.1
          (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n).1.2
          (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n).2 = true := by
      intro n
      simp only [activeN, Finset.mem_filter, Finset.mem_range, req]
      cases crosses (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n).1.1
        (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n).1.2
        (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n).2 <;> simp
    have hsum_act : (∑ n ∈ Finset.range N, reqWeight (req n)) =
        ∑ n ∈ activeN, reqWeight (req n) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
      simp only [activeN, Finset.mem_filter] at hnot
      cases hr : req n with
      | none => rfl
      | some val => exact False.elim (hnot ⟨hn, by simp [hr]⟩)
    rw [hsum_act]
    let toTM : ℕ → ℕ × ℕ := fun n => (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n).1
    have htoTM_inj : Set.InjOn toTM activeN := by
      intro n₁ hn₁ n₂ hn₂ heq
      have hc₁ := (hactive_iff n₁).1 hn₁ |>.2
      have hc₂ := (hactive_iff n₂).1 hn₂ |>.2
      dsimp only [toTM] at heq
      have ht_eq : (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n₁).1.1 =
          (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n₂).1.1 := congrArg Prod.fst heq
      have hm_eq : (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n₁).1.2 =
          (Denumerable.ofNat ((ℕ × ℕ) × ℕ) n₂).1.2 := congrArg Prod.snd heq
      rw [ht_eq, hm_eq] at hc₁
      have hk_eq := hcross_uniq _ _ _ _ hc₁ hc₂
      have hpair_eq : Denumerable.ofNat ((ℕ × ℕ) × ℕ) n₁ = Denumerable.ofNat ((ℕ × ℕ) × ℕ) n₂ :=
        Prod.ext heq hk_eq
      have henc := congrArg Encodable.encode hpair_eq
      rwa [Denumerable.encode_ofNat, Denumerable.encode_ofNat] at henc
    have hreq_wt_eq : ∀ n ∈ activeN, reqWeight (req n) = (1 / 2 : ℝ) ^ (toTM n).2 := by
      intro n hn
      have hc := (hactive_iff n).1 hn |>.2
      dsimp only [req, toTM]
      rw [ite_pos hc]
      rfl
    have htm_bound : ∀ tm ∈ activeN.image toTM, (1 / 2 : ℝ) ^ tm.2 ≤ sScaled tm.1 := by
      intro tm htm
      rcases Finset.mem_image.1 htm with ⟨n, hn, rfl⟩
      have hc := (hactive_iff n).1 hn |>.2
      exact le_trans (hreach_of_cross _ _ _ hc).2
        (monotone_le_limit (hφS_mono _) (hφS_tend _) _)
    let S_TM := activeN.image toTM
    have hsum_img : (∑ n ∈ activeN, reqWeight (req n)) = ∑ tm ∈ S_TM, ((1 / 2 : ℝ) ^ tm.2) := by
      dsimp only [S_TM]
      rw [Finset.sum_image htoTM_inj]
      exact Finset.sum_congr rfl hreq_wt_eq
    rw [hsum_img]
    let T_set := S_TM.image Prod.fst
    let M_max := S_TM.sup Prod.snd
    -- Fiber decomposition of `S_TM` over `t ∈ T_set`
    have hpart_T : S_TM = T_set.biUnion (fun t => S_TM.filter (fun tm => tm.1 = t)) := by
      ext ⟨t, m⟩
      simp only [Finset.mem_biUnion, Finset.mem_filter, T_set, Finset.mem_image]
      constructor
      · intro hmem
        exact ⟨t, ⟨(t, m), hmem, rfl⟩, hmem, rfl⟩
      · rintro ⟨_, _, hmem, _⟩
        exact hmem
    have hdisj_T : (T_set : Set ℕ).PairwiseDisjoint (fun t => S_TM.filter (fun tm => tm.1 = t)) := by
      intro t₁ _ t₂ _ hne
      exact Finset.disjoint_left.2 fun tm h1 h2 =>
        hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
    have hsum_T : (∑ tm ∈ S_TM, ((1 / 2 : ℝ) ^ tm.2)) =
        ∑ t ∈ T_set, ∑ tm ∈ S_TM.filter (fun tm => tm.1 = t), ((1 / 2 : ℝ) ^ tm.2) := by
      conv_lhs => rw [hpart_T]
      exact Finset.sum_biUnion hdisj_T
    rw [hsum_T]
    have hfiber_le : ∀ t ∈ T_set,
        (∑ tm ∈ S_TM.filter (fun tm => tm.1 = t), ((1 / 2 : ℝ) ^ tm.2)) ≤ 2 * sScaled t := by
      intro t _
      let Mt := (S_TM.filter (fun tm => tm.1 = t)).image Prod.snd
      have hinj_snd : Set.InjOn Prod.snd (S_TM.filter (fun tm => tm.1 = t) : Set (ℕ × ℕ)) := by
        intro tm₁ h1 tm₂ h2 hsnd
        have hf1 := (Finset.mem_filter.1 h1).2
        have hf2 := (Finset.mem_filter.1 h2).2
        exact Prod.ext (hf1.trans hf2.symm) hsnd
      have hrew_Mt : (∑ tm ∈ S_TM.filter (fun tm => tm.1 = t), ((1 / 2 : ℝ) ^ tm.2)) =
          ∑ m ∈ Mt, ((1 / 2 : ℝ) ^ m) := by
        dsimp only [Mt]
        rw [Finset.sum_image hinj_snd]
      rw [hrew_Mt]
      by_cases hemp : Mt = ∅
      · rw [hemp]; simp; linarith [hs_nonneg t, show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (B + 2) by positivity,
          mul_nonneg (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (B + 2) by positivity) (hs_nonneg t)]
      · have hne_Mt := Finset.nonempty_iff_ne_empty.2 hemp
        let m₀ := Mt.min' hne_Mt
        have hm₀_mem : m₀ ∈ Mt := Finset.min'_mem Mt hne_Mt
        rcases Finset.mem_image.1 hm₀_mem with ⟨tm₀, htm₀_filt, hm₀_eq⟩
        rcases Finset.mem_filter.1 htm₀_filt with ⟨htm₀_S, htm₀_fst⟩
        have hm₀_bound : (1 / 2 : ℝ) ^ m₀ ≤ sScaled t := by
          rw [← hm₀_eq, ← htm₀_fst]
          exact htm_bound tm₀ htm₀_S
        have hsub_Mt : Mt ⊆ (Finset.range (M_max + 1 - m₀)).map
            ⟨fun j => m₀ + j, fun j₁ j₂ h => by dsimp at h; omega⟩ := by
          intro m hm
          have hlo : m₀ ≤ m := Finset.min'_le Mt m hm
          rcases Finset.mem_image.1 hm with ⟨tm, htm_f, rfl⟩
          have hhi : tm.2 ≤ M_max := Finset.le_sup (f := Prod.snd) (Finset.mem_filter.1 htm_f).1
          simp only [Finset.mem_map, Finset.mem_range]
          refine ⟨tm.2 - m₀, by omega, ?_⟩
          change m₀ + (tm.2 - m₀) = tm.2
          omega
        have hgeom_2 : ∀ L : ℕ, (∑ j ∈ Finset.range L, ((1 / 2 : ℝ) ^ j)) ≤ 2 := by
          intro L
          have h := half_pow_split_sum 0 L
          simp only [pow_zero, zero_add] at h
          -- Wait: `half_pow_split_sum 0 L` has `(1/2)^(1 + j)` = `(1/2) * ∑ (1/2)^j`!
          have hmul : (∑ j ∈ Finset.range L, ((1 / 2 : ℝ) ^ (1 + j))) =
              (1 / 2 : ℝ) * ∑ j ∈ Finset.range L, ((1 / 2 : ℝ) ^ j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [pow_add, pow_one]
          rw [hmul] at h
          have hposL : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L := by positivity
          linarith
        calc ∑ m ∈ Mt, ((1 / 2 : ℝ) ^ m)
            ≤ ∑ m ∈ (Finset.range (M_max + 1 - m₀)).map
                ⟨fun j => m₀ + j, fun j₁ j₂ h => by dsimp at h; omega⟩, ((1 / 2 : ℝ) ^ m) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_Mt (fun _ _ _ => by positivity)
          _ = ∑ j ∈ Finset.range (M_max + 1 - m₀), ((1 / 2 : ℝ) ^ (m₀ + j)) := by
              rw [Finset.sum_map]; rfl
          _ = ((1 / 2 : ℝ) ^ m₀) * ∑ j ∈ Finset.range (M_max + 1 - m₀), ((1 / 2 : ℝ) ^ j) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => pow_add _ m₀ j
          _ ≤ ((1 / 2 : ℝ) ^ m₀) * 2 :=
              mul_le_mul_of_nonneg_left (hgeom_2 _) (by positivity)
          _ ≤ 2 * sScaled t := by linarith
    calc ∑ t ∈ T_set, ∑ tm ∈ S_TM.filter (fun tm => tm.1 = t), ((1 / 2 : ℝ) ^ tm.2)
        ≤ ∑ t ∈ T_set, (2 * sScaled t) := Finset.sum_le_sum hfiber_le
      _ = 2 * ∑ t ∈ T_set, sScaled t := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (∑' t : ℕ, sScaled t) :=
          mul_le_mul_of_nonneg_left
            (hsS_sum.sum_le_tsum T_set fun t _ => mul_nonneg (by positivity) (hs_nonneg t))
            (by norm_num)
      _ ≤ 2 * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hsS_tsum_le (by norm_num)
      _ ≤ 1 := by norm_num
  -- Apply `kraft_chaitin` to `req`!
  rcases kraft_chaitin hreq_comp hreq_kraft with ⟨U, _, _, C, hK_bound⟩
  refine ⟨((1 / 2 : ℝ) ^ (B + C + 3)), by positivity, fun t => ?_⟩
  by_cases hst0 : s t = 0
  · rw [hst0, mul_zero]; positivity
  · have hst_pos : 0 < s t := lt_of_le_of_ne (hs_nonneg t) (Ne.symm hst0)
    have hsS_pos : 0 < sScaled t := mul_pos (by positivity) hst_pos
    -- Find the smallest `m : ℕ` with `(1 / 2 : ℝ) ^ m < sScaled t`!
    have hex_m : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < sScaled t := by
      have htend0 : Filter.Tendsto (fun m : ℕ => ((1 / 2 : ℝ) ^ m)) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      rcases Filter.eventually_atTop.1 (htend0.eventually (gt_mem_nhds hsS_pos)) with ⟨m, hm⟩
      exact ⟨m, hm m le_rfl⟩
    classical
    let m := Nat.find hex_m
    have hm_lt : (1 / 2 : ℝ) ^ m < sScaled t := Nat.find_spec hex_m
    have hquarter : sScaled t ≤ 1 / 4 := hsS_le_quarter t
    have hm_ge3 : 3 ≤ m := by
      by_contra hlt3
      interval_cases m <;> norm_num at hm_lt <;> linarith
    have hm_prev_ge : sScaled t ≤ (1 / 2 : ℝ) ^ (m - 1) := by
      by_contra hgt
      exact Nat.find_min hex_m (by omega : m - 1 < m) (lt_of_not_ge hgt)
    -- Since `φScaled (t, k) → sScaled t > (1 / 2) ^ m`, find the FIRST `k` reaching `(1 / 2) ^ m`!
    have hex_k : ∃ k : ℕ, (1 / 2 : ℝ) ^ m ≤ evalRat (φScaled (t, k)) := by
      have hev := (hφS_tend t).eventually (lt_mem_nhds hm_lt)
      rcases Filter.eventually_atTop.1 hev with ⟨k, hk⟩
      exact ⟨k, le_of_lt (hk k le_rfl)⟩
    let k₀ := Nat.find hex_k
    have hk₀_spec : (1 / 2 : ℝ) ^ m ≤ evalRat (φScaled (t, k₀)) := Nat.find_spec hex_k
    have hcross_k₀ : crosses t m k₀ = true := by
      dsimp only [crosses]
      have hm2 : decide (2 ≤ m) = true := decide_eq_true (by omega)
      have hcur : ratLeBool (ratHalfPow m) (φScaled (t, k₀)) = true :=
        (ratLeBool_eq_true_iff _ _).2 (by simpa [evalRat_ratHalfPow] using hk₀_spec)
      rw [hm2, hcur]
      rcases hk₀_eq : k₀ with _ | k'
      · rfl
      · have hmin : ¬ ((1 / 2 : ℝ) ^ m ≤ evalRat (φScaled (t, k'))) :=
          Nat.find_min hex_k (by omega : k' < k₀)
        have hprev_false : ratLeBool (ratHalfPow m) (φScaled (t, k')) = false := by
          cases hb : ratLeBool (ratHalfPow m) (φScaled (t, k'))
          · rfl
          · exact False.elim (hmin (by simpa [evalRat_ratHalfPow] using (ratLeBool_eq_true_iff _ _).1 hb))
        simp [hprev_false]
    let n₀ := Encodable.encode (((t, m), k₀))
    have hreq_n₀ : req n₀ = some (t, m) := by
      dsimp only [req, n₀]
      rw [Denumerable.ofNat_encode, hcross_k₀]
      rfl
    have hKt : K t ≤ m + C := hK_bound n₀ t m hreq_n₀
    have hpow_Kt : ((1 / 2 : ℝ) ^ (m + C)) ≤ ((1 / 2 : ℝ) ^ K t) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hKt
    have hm_split : m + C = (m - 1) + (C + 1) := by omega
    calc ((1 / 2 : ℝ) ^ (B + C + 3)) * s t
        = ((1 / 2 : ℝ) ^ (C + 1)) * sScaled t := by
          dsimp only [sScaled]
          have hexp : B + C + 3 = (C + 1) + (B + 2) := by omega
          rw [hexp, pow_add]; ring
      _ ≤ ((1 / 2 : ℝ) ^ (C + 1)) * ((1 / 2 : ℝ) ^ (m - 1)) :=
          mul_le_mul_of_nonneg_left hm_prev_ge (by positivity)
      _ = ((1 / 2 : ℝ) ^ (m + C)) := by rw [hm_split, pow_add]; ring
      _ ≤ ((1 / 2 : ℝ) ^ K t) := hpow_Kt

/-! ## Section 6: Computable Summable Functions, Proper-Measure Mixtures, and Complete Answers to `ARXC-30011` -/

/-- Standard Computable Analysis definition of a computable nonnegative real sequence `s : ℕ → ℝ`:
there exists a computable rational approximation `φ : ℕ × ℕ → RatCode` within `2^{-k}` of `s t`. -/
def IsComputableNonnegSeq (s : ℕ → ℝ) : Prop :=
  (∀ t, 0 ≤ s t) ∧
  ∃ φ : ℕ × ℕ → RatCode,
    Computable φ ∧
    ∀ t k : ℕ, |evalRat (φ (t, k)) - s t| ≤ (1 / 2 : ℝ) ^ k

/-- Truncated rational subtraction `max(0, p - q)` on `RatCode`. -/
def ratSubTrunc (p q : RatCode) : RatCode :=
  (p.1 * (q.2 + 1) - q.1 * (p.2 + 1), (p.2 + 1) * (q.2 + 1) - 1)

lemma primrec_ratSubTrunc : Primrec₂ ratSubTrunc := by
  unfold ratSubTrunc
  have p1 : Primrec fun pq : RatCode × RatCode => pq.1.1 := Primrec.fst.comp Primrec.fst
  have p2 : Primrec fun pq : RatCode × RatCode => pq.1.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
  have q1 : Primrec fun pq : RatCode × RatCode => pq.2.1 := Primrec.fst.comp Primrec.snd
  have q2 : Primrec fun pq : RatCode × RatCode => pq.2.2 + 1 :=
    Primrec.succ.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec₂.pair.comp
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp p1 q2) (Primrec.nat_mul.comp q1 p2))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp p2 q2) (Primrec.const 1))

lemma evalRat_ratSubTrunc (p q : RatCode) :
    evalRat (ratSubTrunc p q) = max 0 (evalRat p - evalRat q) := by
  unfold evalRat ratSubTrunc
  have hpos : 1 ≤ (p.2 + 1) * (q.2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hsub : (p.2 + 1) * (q.2 + 1) - 1 + 1 = (p.2 + 1) * (q.2 + 1) := Nat.sub_add_cancel hpos
  rw [hsub]
  have hp : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := by positivity
  have hq : (0 : ℝ) < ((q.2 + 1 : ℕ) : ℝ) := by positivity
  by_cases hle : q.1 * (p.2 + 1) ≤ p.1 * (q.2 + 1)
  · have hge0 : 0 ≤ (p.1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ) - (q.1 : ℝ) / ((q.2 + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg, div_le_div_iff₀ hq hp]
      exact_mod_cast hle
    rw [max_eq_right hge0, Nat.cast_sub hle]
    push_cast
    field_simp
  · have hlt : p.1 * (q.2 + 1) < q.1 * (p.2 + 1) := lt_of_not_ge hle
    have hzero : p.1 * (q.2 + 1) - q.1 * (p.2 + 1) = 0 := Nat.sub_eq_zero_of_le (le_of_lt hlt)
    rw [hzero]
    simp only [Nat.cast_zero, zero_div]
    symm
    refine max_eq_left ?_
    rw [sub_nonpos, div_le_div_iff₀ hp hq]
    exact_mod_cast le_of_lt hlt

private def lowerApproxRat (φ : ℕ × ℕ → RatCode) (t : ℕ) : ℕ → RatCode
  | 0 => ratZero
  | k + 1 => ratMax (lowerApproxRat φ t k) (ratSubTrunc (φ (t, k)) (ratHalfPow k))

/-- Every computable nonnegative real sequence `s : ℕ → ℝ` is lower semicomputable! -/
theorem lowerSemicomputable_of_computableNonnegSeq {s : ℕ → ℝ}
    (hs : IsComputableNonnegSeq s) : LowerSemicomputable s := by
  rcases hs with ⟨hs_nonneg, φ, hφ_comp, hφ_err⟩
  refine ⟨hs_nonneg, ?_⟩
  let stepLower (t j : ℕ) : RatCode := ratSubTrunc (φ (t, j)) (ratHalfPow j)
  let ψ : ℕ × ℕ → RatCode := fun tk => lowerApproxRat φ tk.1 tk.2
  have hψ_comp : Computable ψ := by
    have hstep : Computable₂ (fun (tk : ℕ × ℕ) (ja : ℕ × RatCode) =>
        ratMax ja.2 (stepLower tk.1 ja.1)) := by
      refine Computable₂.mk ?_
      have ht : Computable fun z : (ℕ × ℕ) × (ℕ × RatCode) => z.1.1 :=
        Computable.fst.comp Computable.fst
      have hj : Computable fun z : (ℕ × ℕ) × (ℕ × RatCode) => z.2.1 :=
        Computable.fst.comp Computable.snd
      have hacc : Computable fun z : (ℕ × ℕ) × (ℕ × RatCode) => z.2.2 :=
        Computable.snd.comp Computable.snd
      have hφ_tj := hφ_comp.comp (ht.pair hj)
      have hhalf_j := primrec_ratHalfPow.to_comp.comp hj
      exact primrec_ratMax.to_comp.comp hacc (primrec_ratSubTrunc.to_comp.comp hφ_tj hhalf_j)
    have hrec := Computable.nat_rec Computable.snd (Computable.const ratZero) hstep
    refine hrec.of_eq fun tk => ?_
    dsimp only [ψ]
    suffices ∀ m, Nat.rec ratZero (fun y IH => ratMax IH (stepLower tk.1 y)) m =
        lowerApproxRat φ tk.1 m from this tk.2
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change ratMax
          (Nat.rec ratZero (fun y IH => ratMax IH (stepLower tk.1 y)) m)
          (stepLower tk.1 m) =
        lowerApproxRat φ tk.1 (m + 1)
      rw [ih, lowerApproxRat]
  have hψ_le : ∀ t k, evalRat (ψ (t, k)) ≤ s t := by
    intro t k
    dsimp only [ψ]
    induction k with
    | zero => simpa [lowerApproxRat] using hs_nonneg t
    | succ k ih =>
      rw [lowerApproxRat, evalRat_ratMax]
      refine max_le ih ?_
      rw [evalRat_ratSubTrunc, evalRat_ratHalfPow]
      have herr := (abs_le.1 (hφ_err t k)).2
      exact max_le (hs_nonneg t) (by linarith)
  have hψ_ge : ∀ t k, s t - 2 * ((1 / 2 : ℝ) ^ k) ≤ evalRat (ψ (t, k + 1)) := by
    intro t k
    dsimp only [ψ]
    rw [lowerApproxRat, evalRat_ratMax]
    refine le_trans ?_ (le_max_right _ _)
    rw [evalRat_ratSubTrunc, evalRat_ratHalfPow]
    have herr := (abs_le.1 (hφ_err t k)).1
    exact le_trans (by linarith) (le_max_right _ _)
  refine ⟨ψ, hψ_comp, ?_, ?_⟩
  · intro t
    refine monotone_nat_of_le_succ fun k => ?_
    dsimp only [ψ]
    rw [lowerApproxRat, evalRat_ratMax]
    exact le_max_left _ _
  · intro t
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend0 : Filter.Tendsto (fun k : ℕ => 2 * ((1 / 2 : ℝ) ^ k)) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul 2
    rcases Filter.eventually_atTop.1 (htend0.eventually (gt_mem_nhds hε)) with ⟨K0, hK0⟩
    refine ⟨K0 + 1, fun k hk => ?_⟩
    rcases k with _ | k'
    · omega
    · have hk' : K0 ≤ k' := by omega
      have hsmall : 2 * ((1 / 2 : ℝ) ^ k') < ε := hK0 k' hk'
      have hlo := hψ_ge t k'
      have hhi := hψ_le t (k' + 1)
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith

/-- **Corollary (`2^{-K(t)}` Dominates Every Computable Summable Function):**
For every computable nonnegative summable sequence `s : ℕ → ℝ`, there exists `c_s > 0` such that
`∀ t : ℕ, c_s * s t ≤ (1 / 2 : ℝ) ^ K t`. -/
theorem two_neg_K_dominates_computable_summable {s : ℕ → ℝ}
    (hs_comp : IsComputableNonnegSeq s) (hs_sum : Summable s) :
    ∃ c_s : ℝ, 0 < c_s ∧ ∀ t : ℕ, c_s * s t ≤ (1 / 2 : ℝ) ^ K t :=
  two_neg_K_dominates_lsc_summable (lowerSemicomputable_of_computableNonnegSeq hs_comp) hs_sum

/-- **Main Theorem 2 (Affirmative Resolution of Hutter's Conjecture `4k` `\PLCBDM` —
Slower-Than-Any-Computable-Summable-Function Dominance):**
For **every** universal lower semicomputable semimeasure `M` (including `solomonoffPrior`) and
**every** computable nonnegative summable function `s : ℕ → ℝ`:
1. There exists `C_s > 0` such that for **every** infinite binary sequence `x : InfSeq` and
   **every** `t ≥ 1`,
   `C_s * s t ≤ condPred (solomonoffNorm M) (wrongBitAt x t) (prefixBefore x t)`;
2. Consequently, if `s` is strictly positive infinitely often (`∃ᶠ t in Filter.atTop, 0 < s t`),
   the wrong-prediction probability of the proper normalized Solomonoff measure `solomonoffNorm M`
   **cannot** decay `o(s t)` (`¬ Filter.Tendsto (fun t => condPred (solomonoffNorm M) ... / s t) atTop (nhds 0)`). -/
theorem hutter_problem_4k_slower_than_computable_summable {M : BinStr → ℝ} (hM : IsUniversalLSCSM M)
    {s : ℕ → ℝ} (hs_comp : IsComputableNonnegSeq s) (hs_sum : Summable s) :
    ∃ C_s : ℝ, 0 < C_s ∧
      (∀ (x : InfSeq) (t : ℕ), 1 ≤ t →
        C_s * s t ≤ condPred (solomonoffNorm M) (wrongBitAt x t) (prefixBefore x t)) ∧
      (∀ x : InfSeq, (∃ᶠ t in Filter.atTop, 0 < s t) →
        ¬ Filter.Tendsto
          (fun t => condPred (solomonoffNorm M) (wrongBitAt x t) (prefixBefore x t) / s t)
          Filter.atTop (nhds 0)) := by
  rcases hutter_problem_4k_solomonoff_norm_two_neg_K hM with ⟨_, _, c_M, hc_M, hM_bound⟩
  rcases two_neg_K_dominates_computable_summable hs_comp hs_sum with ⟨c_s, hc_s, hs_bound⟩
  refine ⟨c_M * c_s, mul_pos hc_M hc_s, ?_, ?_⟩
  · intro x t ht1
    calc (c_M * c_s) * s t
        = c_M * (c_s * s t) := by ring
      _ ≤ c_M * ((1 / 2 : ℝ) ^ K t) := mul_le_mul_of_nonneg_left (hs_bound t) (le_of_lt hc_M)
      _ ≤ condPred (solomonoffNorm M) (wrongBitAt x t) (prefixBefore x t) := (hM_bound x t ht1).1
  · intro x hfreq htend0
    have hpos_Cs : 0 < c_M * c_s := mul_pos hc_M hc_s
    have hev_lt : ∀ᶠ t in Filter.atTop,
        condPred (solomonoffNorm M) (wrongBitAt x t) (prefixBefore x t) / s t < c_M * c_s :=
      htend0.eventually (gt_mem_nhds hpos_Cs)
    have hev_ge1 : ∀ᶠ t in Filter.atTop, 1 ≤ t := Filter.eventually_ge_atTop 1
    have hfreq' := hfreq.and_eventually (hev_lt.and hev_ge1)
    rcases hfreq'.exists with ⟨t, hst_pos, hlt, ht1⟩
    have hge : c_M * c_s ≤
        condPred (solomonoffNorm M) (wrongBitAt x t) (prefixBefore x t) / s t := by
      rw [le_div_iff₀ hst_pos]
      calc (c_M * c_s) * s t
          = c_M * (c_s * s t) := by ring
        _ ≤ c_M * ((1 / 2 : ℝ) ^ K t) := mul_le_mul_of_nonneg_left (hs_bound t) (le_of_lt hc_M)
        _ ≤ condPred (solomonoffNorm M) (wrongBitAt x t) (prefixBefore x t) := (hM_bound x t ht1).1
    linarith

/-- Complexity functoriality: for any computable `idx : ℕ → ℕ`, `K (idx t) ≤ K t + C_idx`. -/
lemma K_comp_computable_le {idx : ℕ → ℕ} (hidx : Computable idx) :
    ∃ C_idx : ℕ, ∀ t : ℕ, K (idx t) ≤ K t + C_idx := by
  let U_idx : BinStr →. ℕ := fun p => (univPrefixMachine p).map idx
  have hU_pf : IsPrefixFreeMachine U_idx := by
    refine ⟨?_, ?_⟩
    · exact isPrefixFreeMachine_univPrefixMachine.1.map (hidx.comp Computable.snd).to₂
    · intro p₁ hp₁ p₂ hp₂ hpre
      rcases Part.dom_iff_mem.1 hp₁ with ⟨y₁, hy₁⟩
      rcases (Part.mem_map_iff idx).1 hy₁ with ⟨x₁, hx₁, _⟩
      rcases Part.dom_iff_mem.1 hp₂ with ⟨y₂, hy₂⟩
      rcases (Part.mem_map_iff idx).1 hy₂ with ⟨x₂, hx₂, _⟩
      exact isPrefixFreeMachine_univPrefixMachine.2
        (Part.dom_iff_mem.2 ⟨x₁, hx₁⟩) (Part.dom_iff_mem.2 ⟨x₂, hx₂⟩) hpre
  rcases univPrefixMachine_optimal hU_pf with ⟨C_idx, hC⟩
  refine ⟨C_idx, fun t => ?_⟩
  rcases K_spec_exists_prog t with ⟨p, hp, hp_len⟩
  have hmem : idx t ∈ U_idx p := (Part.mem_map_iff idx).2 ⟨t, hp, rfl⟩
  rw [← hp_len]
  exact hC (idx t) p hmem

/-- **Bonus Theorem 3 (Normalized `2^{-K(e)}`-Mixture Over Strictly Proper Probability Measures):**
Even if semimeasures are excluded from the hypothesis class completely and one forms the normalized
Bayesian mixture `ξ(z) = (∑' e, 2^{-K(e)} μ_e(z)) / (∑' e, 2^{-K(e)})` over a countable class
`(μ_e)_{e ∈ ℕ}` consisting **solely of proper probability measures** (`∀ e, IsProperMeasure (μ_e)`),
`ξ` is a proper probability measure (`semimeasureDefect ξ z = 0` everywhere), and for any sequence
`x : InfSeq` whose coin-flip continuations `coinFlipCont δ_x t` (`t ≥ 1`, each itself a proper
probability measure!) are computably indexed in `μ_e`, there exists `c_x > 0` such that for all `t ≥ 1`,
`c_x * (1 / 2 : ℝ) ^ K t ≤ condPred ξ (wrongBitAt x t) (prefixBefore x t)`. -/
theorem proper_measure_mixture_wrong_pred_lower_bound
    {μFam : ℕ → BinStr → ℝ} (hμ_prop : ∀ e, IsProperMeasure (μFam e))
    {x : InfSeq} {idx : ℕ → ℕ} (hidx_comp : Computable idx)
    (hidx_spec : ∀ t : ℕ, 1 ≤ t →
      μFam (idx t) = coinFlipCont (fun z => if z = (List.range z.length).map x then 1 else 0) t) :
    let Z := ∑' e : ℕ, ((1 / 2 : ℝ) ^ K e)
    let ξ : BinStr → ℝ := fun z => (∑' e : ℕ, ((1 / 2 : ℝ) ^ K e) * μFam e z) / Z
    IsProperMeasure ξ ∧
    (∀ z : BinStr, semimeasureDefect ξ z = 0) ∧
    ∃ c_x : ℝ, 0 < c_x ∧ ∀ t : ℕ, 1 ≤ t →
      c_x * ((1 / 2 : ℝ) ^ K t) ≤ condPred ξ (wrongBitAt x t) (prefixBefore x t) := by
  have hK := summable_two_neg_K_and_tsum_le_one
  let Z := ∑' e : ℕ, ((1 / 2 : ℝ) ^ K e)
  let ξ : BinStr → ℝ := fun z => (∑' e : ℕ, ((1 / 2 : ℝ) ^ K e) * μFam e z) / Z
  have hZ_pos : 0 < Z := by
    have h0 : ((1 / 2 : ℝ) ^ K 0) ≤ Z := hK.1.le_tsum 0 fun _ _ => by positivity
    exact lt_of_lt_of_le (by positivity) h0
  have hZ_le1 : Z ≤ 1 := hK.2
  have hterm_sum : ∀ z, Summable (fun e : ℕ => ((1 / 2 : ℝ) ^ K e) * μFam e z) := by
    intro z
    refine Summable.of_nonneg_of_le
      (fun e => mul_nonneg (by positivity) ((hμ_prop e).1 z))
      (fun e => ?_) hK.1
    calc ((1 / 2 : ℝ) ^ K e) * μFam e z
        ≤ ((1 / 2 : ℝ) ^ K e) * 1 :=
          mul_le_mul_of_nonneg_left
            (semimeasure_le_one (isSemimeasure_of_isProperMeasure (hμ_prop e)) z) (by positivity)
      _ = ((1 / 2 : ℝ) ^ K e) := mul_one _
  have hξ_prop : IsProperMeasure ξ := by
    refine ⟨?_, ?_, ?_⟩
    · intro z
      exact div_nonneg (tsum_nonneg fun e => mul_nonneg (by positivity) ((hμ_prop e).1 z))
        (le_of_lt hZ_pos)
    · dsimp only [ξ]
      have hroot : (∑' e : ℕ, ((1 / 2 : ℝ) ^ K e) * μFam e []) = Z := by
        dsimp only [Z]
        congr 1; funext e; rw [(hμ_prop e).2.1, mul_one]
      rw [hroot, div_self (ne_of_gt hZ_pos)]
    · intro z
      dsimp only [ξ]
      rw [← add_div, ← (hterm_sum (z ++ [false])).tsum_add (hterm_sum (z ++ [true]))]
      congr 1
      congr 1
      funext e
      rw [← mul_add, (hμ_prop e).2.2 z]
  rcases K_comp_computable_le hidx_comp with ⟨C_idx, hC_idx⟩
  refine ⟨hξ_prop, semimeasureDefect_eq_zero_of_isProperMeasure hξ_prop,
    ((1 / 2 : ℝ) ^ (C_idx + 1)) / Z, div_pos (by positivity) hZ_pos, fun t ht1 => ?_⟩
  let zb := prefixBefore x t ++ [wrongBitAt x t]
  have hξ_le1 : ξ (prefixBefore x t) ≤ 1 :=
    semimeasure_le_one (isSemimeasure_of_isProperMeasure hξ_prop) (prefixBefore x t)
  have hμ_zb : μFam (idx t) zb = 1 / 2 := by
    rw [hidx_spec t ht1]
    unfold coinFlipCont
    have ht0 : t ≠ 0 := by omega
    have hzb_len : zb.length = t := by simp [zb, length_prefixBefore]; omega
    have hnot : ¬ zb.length ≤ t - 1 := by rw [hzb_len]; omega
    rw [ite_neg ht0, ite_neg hnot]
    have hsub : zb.length - (t - 1) = 1 := by rw [hzb_len]; omega
    have htake : zb.take (t - 1) = prefixBefore x t := by
      dsimp only [zb]
      rw [← length_prefixBefore x t, List.take_left]
    rw [hsub, htake, pow_one]
    dsimp only
    rw [length_prefixBefore, prefixBefore, ite_pos rfl, mul_one]
  have hnum_ge : ((1 / 2 : ℝ) ^ K (idx t)) * (1 / 2 : ℝ) ≤
      ∑' e : ℕ, ((1 / 2 : ℝ) ^ K e) * μFam e zb := by
    calc ((1 / 2 : ℝ) ^ K (idx t)) * (1 / 2 : ℝ)
        = ((1 / 2 : ℝ) ^ K (idx t)) * μFam (idx t) zb := by rw [hμ_zb]
      _ ≤ ∑' e : ℕ, ((1 / 2 : ℝ) ^ K e) * μFam e zb :=
          (hterm_sum zb).le_tsum (idx t) fun e _ => mul_nonneg (by positivity) ((hμ_prop e).1 zb)
  have hK_le_pow : ((1 / 2 : ℝ) ^ (K t + C_idx)) ≤ ((1 / 2 : ℝ) ^ K (idx t)) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hC_idx t)
  have hξ_zb_ge : (((1 / 2 : ℝ) ^ (C_idx + 1)) / Z) * ((1 / 2 : ℝ) ^ K t) ≤ ξ zb := by
    dsimp only [ξ]
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hZ_pos)
    calc ((1 / 2 : ℝ) ^ (C_idx + 1)) * ((1 / 2 : ℝ) ^ K t)
        = ((1 / 2 : ℝ) ^ (K t + C_idx)) * (1 / 2 : ℝ) := by rw [pow_add, pow_add, pow_one]; ring
      _ ≤ ((1 / 2 : ℝ) ^ K (idx t)) * (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hK_le_pow (by positivity)
      _ ≤ ∑' e : ℕ, ((1 / 2 : ℝ) ^ K e) * μFam e zb := hnum_ge
  by_cases hξ_prev0 : ξ (prefixBefore x t) = 0
  · -- Impossible! Because `μFam (idx t) (prefixBefore x t) = 1`, so `ξ (prefixBefore x t) > 0`!
    have hμ_prev : μFam (idx t) (prefixBefore x t) = 1 := by
      rw [hidx_spec t ht1]
      unfold coinFlipCont
      have ht0 : t ≠ 0 := by omega
      rw [ite_neg ht0, ite_pos (le_of_eq (length_prefixBefore x t))]
      simp [prefixBefore]
    have hpos_num : 0 < ∑' e : ℕ, ((1 / 2 : ℝ) ^ K e) * μFam e (prefixBefore x t) := by
      have hge := (hterm_sum (prefixBefore x t)).le_tsum (idx t)
        (fun e _ => mul_nonneg (by positivity) ((hμ_prop e).1 _))
      rw [hμ_prev, mul_one] at hge
      exact lt_of_lt_of_le (by positivity) hge
    have hpos_ξ : 0 < ξ (prefixBefore x t) := div_pos hpos_num hZ_pos
    linarith
  · have hpos_ξ : 0 < ξ (prefixBefore x t) :=
      lt_of_le_of_ne (hξ_prop.1 (prefixBefore x t)) (Ne.symm hξ_prev0)
    unfold condPred
    calc (((1 / 2 : ℝ) ^ (C_idx + 1)) / Z) * ((1 / 2 : ℝ) ^ K t)
        ≤ ξ zb := hξ_zb_ge
      _ = ξ zb / 1 := (div_one _).symm
      _ ≤ ξ zb / ξ (prefixBefore x t) :=
          div_le_div_of_nonneg_left (hξ_prop.1 zb) hpos_ξ hξ_le1

end ARXC30011



