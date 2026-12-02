import Mathlib

/-!
# Convergence in ratio on all Martin-Löf random sequences

ARXC-30011: M. Hutter, *Open Problems in Universal Induction & Intelligence*, arXiv:0907.0746,
problem 4i: "It is also unknown whether convergence in ratio holds" for the non-universal mixtures
`D` and `W` of M. Hutter and An. Muchnik, *On semimeasures predicting Martin-Löf random sequences*,
TCS 382 (2007), arXiv:0708.2319 ("We do not know whether on-sequence convergence of the ratio
holds", after Proposition 14; "We do not know whether `D/μ → 1` holds", Section 7).

Answer: yes. For every computable measure `μ` and every `μ`-Martin-Löf random sequence `ω`,

  `D(ω_t | ω_{<t}) / μ(ω_t | ω_{<t}) → 1` and `W(ω_t | ω_{<t}) / μ(ω_t | ω_{<t}) → 1`

(`D_ratio`, `Dhat_ratio`, `W_ratio`). `nonvacuous` proves that all objects in the hypotheses exist.

Conventions.
* Strings over a finite alphabet `α` are lists with the **last symbol first**: `a :: x` is the string
  that the paper writes `xa`, and `pre ω n` is `ω_{1:n}`.
* `val (p, q) = p / (q + 1)` codes the nonnegative rationals. `Enumerable f` says that the set of
  `(x, r)` with `val r < f x` is recursively enumerable (Section 2 of the paper).
* A measure with `ν(ε) = 1` that is enumerable is computable (Section 5 of the paper), so "computable
  measure" is `IsMeasure μ ∧ Enumerable μ`.
* `IsRandom M μ ω` is Definition 5 of the paper (Levin): `M(ω_{1:n}) ≤ c μ(ω_{1:n})` for all `n`.

Proof. Put `σ = μ + ν` for a computable measure `ν`. The function
`σ(x) ∑_t (Δ_t (μ/σ))² + μ(x) ν(x) / σ(x)` is an enumerable semimeasure (`test_semimeasure`,
`test_lsc`), so on a random sequence it is `O(μ)`, hence the increments of `ν/μ` tend to zero
(`increments`). The likelihood ratios `ν_k/μ` are bounded by `c (k+1)(k+2)` along `ω` because `M`
dominates `∑_k ν_k / ((k+1)(k+2))`, and the weights `ε_k` are summable against this bound. By dominated
convergence the increments of `D/μ` and `W/μ` tend to zero, and `D/μ`, `W/μ` are bounded below by the
weight of `μ` (`ratio_of_mixture`).
-/

open Filter Topology
open scoped ENNReal

namespace MLRatio

/-! ### Rational codes -/

/-- The nonnegative rational coded by a pair of naturals. -/
noncomputable def val (r : ℕ × ℕ) : ℝ≥0∞ := (r.1 : ℝ≥0∞) / ((r.2 : ℝ≥0∞) + 1)

lemma den_ne_zero (n : ℕ) : ((n : ℝ≥0∞) + 1) ≠ 0 := by positivity
lemma den_ne_top (n : ℕ) : ((n : ℝ≥0∞) + 1) ≠ ∞ := by
  exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩

lemma val_ne_top (r : ℕ × ℕ) : val r ≠ ∞ :=
  ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (den_ne_zero _)

lemma val_eq_ofReal (r : ℕ × ℕ) : val r = ENNReal.ofReal ((r.1 : ℝ) / ((r.2 : ℝ) + 1)) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  unfold val
  congr 1
  · simp
  · rw [ENNReal.ofReal_add (by positivity) (by norm_num)]; simp

def addQ (r s : ℕ × ℕ) : ℕ × ℕ := (r.1 * (s.2 + 1) + s.1 * (r.2 + 1), r.2 * s.2 + r.2 + s.2)
def mulQ (r s : ℕ × ℕ) : ℕ × ℕ := (r.1 * s.1, r.2 * s.2 + r.2 + s.2)
def subQ (r s : ℕ × ℕ) : ℕ × ℕ := (r.1 * (s.2 + 1) - s.1 * (r.2 + 1), r.2 * s.2 + r.2 + s.2)
/-- code of the inverse of `val r + 1/(j+1)` -/
def invQ (r : ℕ × ℕ) (j : ℕ) : ℕ × ℕ := ((r.2 + 1) * (j + 1), r.1 * (j + 1) + r.2)

lemma val_addQ (r s : ℕ × ℕ) : val (addQ r s) = val r + val s := by
  rw [val_eq_ofReal, val_eq_ofReal r, val_eq_ofReal s, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [addQ]; push_cast
  have h1 : (r.2 : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (s.2 : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (r.2 : ℝ) * s.2 + r.2 + s.2 + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma val_mulQ (r s : ℕ × ℕ) : val (mulQ r s) = val r * val s := by
  rw [val_eq_ofReal, val_eq_ofReal r, val_eq_ofReal s, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [mulQ]; push_cast
  have h1 : (r.2 : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (s.2 : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (r.2 : ℝ) * s.2 + r.2 + s.2 + 1 ≠ 0 := by positivity
  field_simp
  ring

lemma val_subQ (r s : ℕ × ℕ) : val (subQ r s) = val r - val s := by
  rw [val_eq_ofReal, val_eq_ofReal r, val_eq_ofReal s, ← ENNReal.ofReal_sub _ (by positivity)]
  have h1 : (0 : ℝ) < (r.2 : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (s.2 : ℝ) + 1 := by positivity
  have h3 : (0 : ℝ) < (r.2 : ℝ) * s.2 + r.2 + s.2 + 1 := by positivity
  have hkey : (r.1 : ℝ) / ((r.2 : ℝ) + 1) - (s.1 : ℝ) / ((s.2 : ℝ) + 1)
      = ((r.1 : ℝ) * (s.2 + 1) - s.1 * (r.2 + 1)) / ((r.2 : ℝ) * s.2 + r.2 + s.2 + 1) := by
    field_simp; ring
  rw [hkey]
  simp only [subQ]
  rcases le_total (s.1 * (r.2 + 1)) (r.1 * (s.2 + 1)) with h | h
  · congr 1
    push_cast [Nat.cast_sub h]
    ring_nf
  · rw [Nat.sub_eq_zero_of_le h]
    have : ((r.1 : ℝ) * (s.2 + 1) - s.1 * (r.2 + 1)) / ((r.2 : ℝ) * s.2 + r.2 + s.2 + 1) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ h3.le
      have : ((r.1 * (s.2 + 1) : ℕ) : ℝ) ≤ ((s.1 * (r.2 + 1) : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
    rw [ENNReal.ofReal_of_nonpos this]; simp

lemma val_invQ (r : ℕ × ℕ) (j : ℕ) : val (invQ r j) = (val r + val (1, j))⁻¹ := by
  have h1 : (0 : ℝ) < (r.2 : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [val_eq_ofReal, val_eq_ofReal r, val_eq_ofReal (1, j),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  simp only [invQ]; push_cast
  have h3 : (r.1 : ℝ) * (j + 1) + r.2 + 1 ≠ 0 := by positivity
  have h4 : (r.1 : ℝ) / (r.2 + 1) + 1 / (j + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma primrec_addQ : Primrec₂ addQ := by
  refine Primrec.pair ?_ ?_
  · exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
  · exact Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd)

lemma primrec_mulQ : Primrec₂ mulQ := by
  refine Primrec.pair ?_ ?_
  · exact Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  · exact Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd)

lemma primrec_subQ : Primrec₂ subQ := by
  refine Primrec.pair ?_ ?_
  · exact Primrec.nat_sub.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
  · exact Primrec.nat_add.comp (Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd)

lemma primrec_invQ : Primrec₂ invQ := by
  refine Primrec.pair ?_ ?_
  · exact Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)) (Primrec.succ.comp Primrec.snd)
  · exact Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)

/-! ### Enumerable functions -/

variable {β γ : Type} [Primcodable β] [Primcodable γ]

/-- `f` is enumerable (lower semicomputable): the set of `(x, p, q)` with `p / (q + 1) < f x` is
recursively enumerable. -/
def Enumerable (f : β → ℝ≥0∞) : Prop := REPred fun t : β × (ℕ × ℕ) => val t.2 < f t.1

/-- Supremum of a computable sequence of rationals. -/
def LSC (f : β → ℝ≥0∞) : Prop :=
  ∃ r : β → ℕ → ℕ × ℕ, Computable₂ r ∧ ∀ x, f x = ⨆ n, val (r x n)

/-- Infimum of a computable sequence of rationals. -/
def USC (f : β → ℝ≥0∞) : Prop :=
  ∃ r : β → ℕ → ℕ × ℕ, Computable₂ r ∧ ∀ x, f x = ⨅ n, val (r x n)

lemma exists_val_between {a b : ℝ≥0∞} (h : a < b) : ∃ r : ℕ × ℕ, a < val r ∧ val r < b := by
  obtain ⟨q, hq0, h1, h2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 h
  refine ⟨(q.num.toNat, q.den - 1), ?_⟩
  have hd : ((q.den - 1 : ℕ) : ℝ) + 1 = q.den := by
    have := q.den_pos
    rw [Nat.cast_sub (by omega)]; simp
  have hn : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    have : ((q.num.toNat : ℤ)) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hq0)
    exact_mod_cast this
  have : val (q.num.toNat, q.den - 1) = (Real.toNNReal q : ℝ≥0∞) := by
    rw [val_eq_ofReal]
    simp only
    rw [hd, hn, ← Rat.cast_def q]; rfl
  rw [this]; exact ⟨h1, h2⟩

lemma LSC.enumerable {f : β → ℝ≥0∞} (h : LSC f) : Enumerable f := by
  obtain ⟨r, hr, hf⟩ := h
  let P : β × (ℕ × ℕ) → ℕ → Bool := fun t n =>
    decide (t.2.1 * ((r t.1 n).2 + 1) < (r t.1 n).1 * (t.2.2 + 1))
  have hP : Computable₂ P := by
    have hr' : Computable fun p : (β × (ℕ × ℕ)) × ℕ => r p.1.1 p.2 :=
      hr.comp (Computable.fst.comp Computable.fst) Computable.snd
    have h1 : Computable fun p : (β × (ℕ × ℕ)) × ℕ => p.1.2.1 * ((r p.1.1 p.2).2 + 1) :=
      Primrec.nat_mul.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
        (Computable.succ.comp (Computable.snd.comp hr'))
    have h2 : Computable fun p : (β × (ℕ × ℕ)) × ℕ => (r p.1.1 p.2).1 * (p.1.2.2 + 1) :=
      Primrec.nat_mul.to_comp.comp (Computable.fst.comp hr')
        (Computable.succ.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)))
    exact (Primrec.nat_lt.decide.to_comp.comp h1 h2)
  have hd : REPred fun t : β × (ℕ × ℕ) => (Nat.rfind fun n => (Part.some (P t n) : Part Bool)).Dom :=
    (Partrec.rfind hP.partrec₂).dom_re
  refine hd.of_eq ?_
  intro t
  have key : ∀ n, P t n = true ↔ val t.2 < val (r t.1 n) := by
    intro n
    simp only [P, decide_eq_true_eq]
    rw [val_eq_ofReal, val_eq_ofReal]
    have h1 : (0 : ℝ) < (t.2.2 : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < ((r t.1 n).2 : ℝ) + 1 := by positivity
    rw [ENNReal.ofReal_lt_ofReal_iff']
    constructor
    · intro h
      have h' : ((t.2.1 * ((r t.1 n).2 + 1) : ℕ) : ℝ) < (((r t.1 n).1 * (t.2.2 + 1) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at h'
      have h3 : (t.2.1 : ℝ) / (t.2.2 + 1) < ((r t.1 n).1 : ℝ) / ((r t.1 n).2 + 1) := by
        rw [div_lt_div_iff₀ h1 h2]; exact h'
      exact ⟨h3, lt_of_le_of_lt (by positivity) h3⟩
    · rintro ⟨h3, _⟩
      rw [div_lt_div_iff₀ h1 h2] at h3
      exact_mod_cast h3
  rw [hf t.1, lt_iSup_iff]
  simp only [← key]
  refine Nat.rfind_dom'.trans ?_
  constructor
  · rintro ⟨n, hn, -⟩; exact ⟨n, (Part.mem_some_iff.1 hn).symm⟩
  · rintro ⟨n, hn⟩; exact ⟨n, Part.mem_some_iff.2 hn.symm, fun {m} _ => trivial⟩

lemma Enumerable.lsc {f : β → ℝ≥0∞} (h : Enumerable f) : LSC f := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.1 h
  let D : β × ℕ → Option ℕ := fun p =>
    Nat.Partrec.Code.evaln p.2.unpair.1 c (Encodable.encode (p.1, p.2.unpair.2.unpair))
  have hD : Computable D := by
    have : Primrec D := by
      refine Nat.Partrec.Code.primrec_evaln.comp (Primrec.pair (Primrec.pair ?_ (Primrec.const c)) ?_)
      · exact Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
      · exact Primrec.encode.comp (Primrec.pair Primrec.fst
          (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))))
    exact this.to_comp
  let r : β → ℕ → ℕ × ℕ := fun x n => bif (D (x, n)).isSome then n.unpair.2.unpair else (0, 0)
  have hr : Computable₂ r := by
    refine Computable.cond (Primrec.option_isSome.to_comp.comp hD) ?_ (Computable.const _)
    exact (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))).to_comp
  refine ⟨r, hr, fun x => ?_⟩
  have hdom : ∀ q : ℕ × ℕ, (∃ s, (Nat.Partrec.Code.evaln s c (Encodable.encode (x, q))).isSome) ↔ val q < f x := by
    intro q
    have h1 : (c.eval (Encodable.encode (x, q))).Dom ↔ val q < f x := by
      rw [hc]
      simp only [Encodable.encodek, Part.coe_some, Part.bind_some]
      exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
    rw [← h1, Part.dom_iff_mem]
    constructor
    · rintro ⟨s, hs⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
      exact ⟨y, Nat.Partrec.Code.evaln_complete.2 ⟨s, hy⟩⟩
    · rintro ⟨y, hy⟩
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.1 hy
      exact ⟨s, Option.isSome_iff_exists.2 ⟨y, hs⟩⟩
  apply le_antisymm
  · refine le_of_forall_lt fun a ha => ?_
    obtain ⟨q, hq1, hq2⟩ := exists_val_between ha
    obtain ⟨s, hs⟩ := (hdom q).2 hq2
    rw [lt_iSup_iff]
    refine ⟨Nat.pair s (Nat.pair q.1 q.2), ?_⟩
    have : r x (Nat.pair s (Nat.pair q.1 q.2)) = q := by
      simp only [r, D, Nat.unpair_pair]
      rw [hs]; rfl
    rw [this]; exact hq1
  · refine iSup_le fun n => ?_
    simp only [r]
    cases hs : (D (x, n)).isSome with
    | false => simp [val]
    | true => exact ((hdom _).1 ⟨_, hs⟩).le

lemma enumerable_iff_lsc {f : β → ℝ≥0∞} : Enumerable f ↔ LSC f := ⟨Enumerable.lsc, LSC.enumerable⟩


namespace LSC

lemma comp {f : β → ℝ≥0∞} (h : LSC f) {g : γ → β} (hg : Computable g) : LSC fun x => f (g x) := by
  obtain ⟨r, hr, hf⟩ := h
  exact ⟨fun x n => r (g x) n, hr.comp (hg.comp Computable.fst) Computable.snd, fun x => hf (g x)⟩

lemma of_val {r : β → ℕ × ℕ} (hr : Computable r) : LSC fun x => val (r x) :=
  ⟨fun x _ => r x, (hr.comp Computable.fst).to₂, fun x => by simp⟩

lemma zero : LSC fun _ : β => (0 : ℝ≥0∞) := by
  have := of_val (β := β) (r := fun _ => (0, 0)) (Computable.const _)
  simpa [val] using this

lemma binary {f g : β → ℝ≥0∞} (hf : LSC f) (hg : LSC g) (op : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ)
    (hop : Primrec₂ op) : LSC fun x =>
      ⨆ i, ⨆ j, val (op (hf.choose x i) (hg.choose x j)) := by
  refine ⟨fun x n => op (hf.choose x n.unpair.1) (hg.choose x n.unpair.2), ?_, fun x => ?_⟩
  · have hu : Computable fun p : β × ℕ => p.2.unpair := (Primrec.unpair.comp Primrec.snd).to_comp
    exact hop.to_comp.comp
      (hf.choose_spec.1.comp Computable.fst (Computable.fst.comp hu))
      (hg.choose_spec.1.comp Computable.fst (Computable.snd.comp hu))
  · exact (iSup_unpair fun i j => val (op (hf.choose x i) (hg.choose x j))).symm

lemma add {f g : β → ℝ≥0∞} (hf : LSC f) (hg : LSC g) : LSC fun x => f x + g x := by
  have h := binary hf hg addQ primrec_addQ
  convert h using 2 with x
  rw [hf.choose_spec.2 x, hg.choose_spec.2 x, ENNReal.iSup_add]
  refine iSup_congr fun i => ?_
  rw [ENNReal.add_iSup]
  exact iSup_congr fun j => (val_addQ _ _).symm

lemma mul {f g : β → ℝ≥0∞} (hf : LSC f) (hg : LSC g) : LSC fun x => f x * g x := by
  have h := binary hf hg mulQ primrec_mulQ
  convert h using 2 with x
  rw [hf.choose_spec.2 x, hg.choose_spec.2 x, ENNReal.iSup_mul]
  refine iSup_congr fun i => ?_
  rw [ENNReal.mul_iSup]
  exact iSup_congr fun j => (val_mulQ _ _).symm

lemma finsetSum {ι : Type} (s : Finset ι) {f : ι → β → ℝ≥0∞} (hf : ∀ i, LSC (f i)) :
    LSC fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (β := β))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

lemma ite {p : β → Bool} (hp : Computable p) {f : β → ℝ≥0∞} (hf : LSC f) :
    LSC fun x => if p x = true then 0 else f x := by
  obtain ⟨r, hr, h⟩ := hf
  refine ⟨fun x n => bif p x then (0, 0) else r x n,
    Computable.cond (hp.comp Computable.fst) (Computable.const _) hr, fun x => ?_⟩
  rcases hx : p x with _ | _
  · simp only [hx, Bool.false_eq_true, ite_false, Bool.cond_false]; exact h x
  · simp only [hx, ite_true, Bool.cond_true]; simp [val]

lemma iSup_nat {f : β × ℕ → ℝ≥0∞} (hf : LSC f) : LSC fun x => ⨆ n, f (x, n) := by
  obtain ⟨r, hr, h⟩ := hf
  refine ⟨fun x n => r (x, n.unpair.1) n.unpair.2, ?_, fun x => ?_⟩
  · have hu : Computable fun p : β × ℕ => p.2.unpair := (Primrec.unpair.comp Primrec.snd).to_comp
    exact hr.comp (Computable.pair Computable.fst (Computable.fst.comp hu)) (Computable.snd.comp hu)
  · rw [iSup_unpair fun i j => val (r (x, i) j)]
    exact iSup_congr fun i => h (x, i)

/-- larger of two rational codes -/
def maxQ (r s : ℕ × ℕ) : ℕ × ℕ := bif decide (r.1 * (s.2 + 1) ≤ s.1 * (r.2 + 1)) then s else r

lemma primrec_maxQ : Primrec₂ maxQ := by
  refine Primrec.cond (Primrec.nat_le.decide.comp ?_ ?_) Primrec.snd Primrec.fst
  · exact Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.succ.comp (Primrec.snd.comp Primrec.snd))
  · exact Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))

lemma val_le_val (r s : ℕ × ℕ) : val r ≤ val s ↔ r.1 * (s.2 + 1) ≤ s.1 * (r.2 + 1) := by
  rw [val_eq_ofReal, val_eq_ofReal, ENNReal.ofReal_le_ofReal_iff (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

lemma val_maxQ (r s : ℕ × ℕ) : val (maxQ r s) = max (val r) (val s) := by
  unfold maxQ
  by_cases h : r.1 * (s.2 + 1) ≤ s.1 * (r.2 + 1)
  · rw [decide_eq_true h, Bool.cond_true, max_eq_right ((val_le_val r s).2 h)]
  · rw [decide_eq_false h, Bool.cond_false, max_eq_left]
    exact (not_le.1 fun h' => h ((val_le_val r s).1 h')).le

/-- monotone approximations -/
lemma exists_mono {f : β → ℝ≥0∞} (hf : LSC f) :
    ∃ r : β → ℕ → ℕ × ℕ, Computable₂ r ∧ (∀ x, Monotone fun n => val (r x n)) ∧
      ∀ x, f x = ⨆ n, val (r x n) := by
  obtain ⟨r, hr, h⟩ := hf
  let a : β → ℕ → ℕ × ℕ := fun x n => Nat.rec (r x 0) (fun j acc => maxQ acc (r x (j + 1))) n
  have ha : Computable₂ a := by
    have hstep : Computable₂ fun (p : β × ℕ) (q : ℕ × (ℕ × ℕ)) => maxQ q.2 (r p.1 (q.1 + 1)) :=
      primrec_maxQ.to_comp.comp (Computable.snd.comp Computable.snd)
        (hr.comp (Computable.fst.comp Computable.fst)
          (Computable.succ.comp (Computable.fst.comp Computable.snd)))
    exact Computable.nat_rec Computable.snd (hr.comp Computable.fst (Computable.const 0)) hstep
  have hsucc : ∀ x n, val (a x (n + 1)) = max (val (a x n)) (val (r x (n + 1))) :=
    fun x n => val_maxQ _ _
  have hmono : ∀ x, Monotone fun n => val (a x n) := fun x =>
    monotone_nat_of_le_succ fun n => by rw [hsucc]; exact le_max_left _ _
  refine ⟨a, ha, hmono, fun x => ?_⟩
  rw [h x]
  apply le_antisymm
  · refine iSup_le fun n => le_iSup_of_le n ?_
    cases n with
    | zero => exact le_rfl
    | succ n => rw [hsucc]; exact le_max_right _ _
  · refine iSup_le fun n => ?_
    induction n with
    | zero => exact le_iSup (fun n => val (r x n)) 0
    | succ n ih => rw [hsucc]; exact max_le ih (le_iSup (fun n => val (r x n)) (n + 1))

lemma sum_range {f : β × ℕ → ℝ≥0∞} (hf : LSC f) {N : β → ℕ} (hN : Computable N) :
    LSC fun x => ∑ t ∈ Finset.range (N x), f (x, t) := by
  obtain ⟨r, hr, hmono, h⟩ := hf.exists_mono
  let a : β → ℕ → ℕ → ℕ × ℕ := fun x n m => Nat.rec (0, 0) (fun t acc => addQ acc (r (x, t) n)) m
  have hstep : Computable₂ fun (p : β × ℕ) (q : ℕ × (ℕ × ℕ)) => addQ q.2 (r (p.1, q.1) p.2) :=
    primrec_addQ.to_comp.comp (Computable.snd.comp Computable.snd)
      (hr.comp (Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
        (Computable.snd.comp Computable.fst))
  have hval : ∀ x n m, val (a x n m) = ∑ t ∈ Finset.range m, val (r (x, t) n) := by
    intro x n m
    induction m with
    | zero => simp [a, val]
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact val_addQ _ _
  refine ⟨fun x n => a x n (N x),
    Computable.nat_rec (hN.comp Computable.fst) (Computable.const _) hstep, fun x => ?_⟩
  simp only [hval, h]
  exact ENNReal.finsetSum_iSup_of_monotone fun t => hmono (x, t)

lemma tsum {f : β × ℕ → ℝ≥0∞} (hf : LSC f) : LSC fun x => ∑' k, f (x, k) := by
  have h1 : LSC fun p : β × ℕ => ∑ t ∈ Finset.range p.2, f (p.1, t) :=
    sum_range (f := fun q : (β × ℕ) × ℕ => f (q.1.1, q.2))
      (hf.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)) Computable.snd
  have h2 := h1.iSup_nat
  simp only [← ENNReal.tsum_eq_iSup_nat] at h2
  exact h2

end LSC

namespace USC

lemma comp {f : β → ℝ≥0∞} (h : USC f) {g : γ → β} (hg : Computable g) : USC fun x => f (g x) := by
  obtain ⟨r, hr, hf⟩ := h
  exact ⟨fun x n => r (g x) n, hr.comp (hg.comp Computable.fst) Computable.snd, fun x => hf (g x)⟩

lemma ne_top {f : β → ℝ≥0∞} (h : USC f) (x : β) : f x ≠ ∞ := by
  obtain ⟨r, -, hf⟩ := h
  rw [hf x]
  exact ne_top_of_le_ne_top (val_ne_top (r x 0)) (iInf_le _ 0)

lemma binary {f g : β → ℝ≥0∞} (hf : USC f) (hg : USC g) (op : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ)
    (hop : Primrec₂ op) : USC fun x =>
      ⨅ i, ⨅ j, val (op (hf.choose x i) (hg.choose x j)) := by
  refine ⟨fun x n => op (hf.choose x n.unpair.1) (hg.choose x n.unpair.2), ?_, fun x => ?_⟩
  · have hu : Computable fun p : β × ℕ => p.2.unpair := (Primrec.unpair.comp Primrec.snd).to_comp
    exact hop.to_comp.comp
      (hf.choose_spec.1.comp Computable.fst (Computable.fst.comp hu))
      (hg.choose_spec.1.comp Computable.fst (Computable.snd.comp hu))
  · exact (iInf_unpair fun i j => val (op (hf.choose x i) (hg.choose x j))).symm

lemma add {f g : β → ℝ≥0∞} (hf : USC f) (hg : USC g) : USC fun x => f x + g x := by
  have h := binary hf hg addQ primrec_addQ
  convert h using 2 with x
  rw [hf.choose_spec.2 x, hg.choose_spec.2 x, ENNReal.iInf_add]
  refine iInf_congr fun i => ?_
  rw [ENNReal.add_iInf]
  exact iInf_congr fun j => (val_addQ _ _).symm

lemma mul {f g : β → ℝ≥0∞} (hf : USC f) (hg : USC g) : USC fun x => f x * g x := by
  have h := binary hf hg mulQ primrec_mulQ
  convert h using 2 with x
  have hgt : (⨅ n, val (hg.choose x n)) ≠ ∞ := by
    rw [← hg.choose_spec.2 x]; exact hg.ne_top x
  rw [hf.choose_spec.2 x, hg.choose_spec.2 x, ENNReal.iInf_mul fun h0 => absurd h0 hgt]
  refine iInf_congr fun i => ?_
  rw [ENNReal.mul_iInf fun h0 => absurd h0 (val_ne_top _)]
  exact iInf_congr fun j => (val_mulQ _ _).symm

lemma inv {f : β → ℝ≥0∞} (hf : USC f) : LSC fun x => (f x)⁻¹ := by
  obtain ⟨r, hr, h⟩ := hf
  refine ⟨fun x n => invQ (r x n.unpair.1) n.unpair.2, ?_, fun x => ?_⟩
  · have hu : Computable fun p : β × ℕ => p.2.unpair := (Primrec.unpair.comp Primrec.snd).to_comp
    exact primrec_invQ.to_comp.comp
      (hr.comp Computable.fst (Computable.fst.comp hu)) (Computable.snd.comp hu)
  · beta_reduce
    rw [iSup_unpair fun i j => val (invQ (r x i) j), h x, ENNReal.inv_iInf]
    refine iSup_congr fun i => ?_
    simp only [val_invQ]
    rw [← ENNReal.inv_iInf, ← ENNReal.add_iInf]
    congr 1
    have : (⨅ j : ℕ, val (1, j)) = 0 := by
      refine le_antisymm (le_of_forall_gt fun e he => ?_) zero_le
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt he.ne'
      refine lt_of_le_of_lt (iInf_le _ n) (lt_of_le_of_lt ?_ hn)
      simp only [val, Nat.cast_one, one_div]
      exact ENNReal.inv_le_inv.2 le_self_add
    rw [this, add_zero]

lemma sub {f g : β → ℝ≥0∞} (hf : LSC f) (hg : USC g) : LSC fun x => f x - g x := by
  obtain ⟨r, hr, h⟩ := hf
  obtain ⟨s, hs, h'⟩ := hg
  refine ⟨fun x n => subQ (r x n.unpair.1) (s x n.unpair.2), ?_, fun x => ?_⟩
  · have hu : Computable fun p : β × ℕ => p.2.unpair := (Primrec.unpair.comp Primrec.snd).to_comp
    exact primrec_subQ.to_comp.comp
      (hr.comp Computable.fst (Computable.fst.comp hu)) (hs.comp Computable.fst (Computable.snd.comp hu))
  · beta_reduce
    rw [iSup_unpair fun i j => val (subQ (r x i) (s x j)), h x, h' x, ENNReal.iSup_sub]
    refine iSup_congr fun i => ?_
    rw [ENNReal.sub_iInf]
    exact iSup_congr fun j => (val_subQ _ _).symm

/-- The complement `1 - f` of an l.s.c. function is upper semicomputable. -/
lemma one_sub {f : β → ℝ≥0∞} (hf : LSC f) : USC fun x => 1 - f x := by
  obtain ⟨r, hr, h⟩ := hf
  refine ⟨fun x n => subQ (1, 0) (r x n),
    primrec_subQ.to_comp.comp (Computable.const _) hr, fun x => ?_⟩
  beta_reduce
  rw [h x, ENNReal.sub_iSup ENNReal.one_ne_top]
  refine iInf_congr fun n => ?_
  rw [val_subQ]; simp [val]

end USC

/-! ### Semimeasures on strings -/

section Semimeasure

variable {α : Type} [Fintype α]

/-- Semimeasure: `ν(ε) ≤ 1` and `∑_a ν(xa) ≤ ν(x)`. -/
structure IsSemimeasure (ν : List α → ℝ≥0∞) : Prop where
  root : ν [] ≤ 1
  step : ∀ x, ∑ a, ν (a :: x) ≤ ν x

/-- Probability measure: `ν(ε) = 1` and `∑_a ν(xa) = ν(x)`. -/
structure IsMeasure (ν : List α → ℝ≥0∞) : Prop where
  root : ν [] = 1
  step : ∀ x, ∑ a, ν (a :: x) = ν x

lemma IsMeasure.semimeasure {ν : List α → ℝ≥0∞} (h : IsMeasure ν) : IsSemimeasure ν :=
  ⟨h.root.le, fun x => (h.step x).le⟩

lemma IsSemimeasure.cons_le {ν : List α → ℝ≥0∞} (h : IsSemimeasure ν) (a : α) (x : List α) :
    ν (a :: x) ≤ ν x :=
  (Finset.single_le_sum (f := fun a => ν (a :: x)) (fun _ _ => zero_le) (Finset.mem_univ a)).trans
    (h.step x)

lemma IsSemimeasure.le_one {ν : List α → ℝ≥0∞} (h : IsSemimeasure ν) (x : List α) : ν x ≤ 1 := by
  induction x with
  | nil => exact h.root
  | cons a x ih => exact (h.cons_le a x).trans ih

lemma IsSemimeasure.ne_top {ν : List α → ℝ≥0∞} (h : IsSemimeasure ν) (x : List α) : ν x ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (h.le_one x)

variable [DecidableEq α] [Primcodable α]

/-- A lower semicomputable measure is upper semicomputable. -/
lemma IsMeasure.usc {μ : List α → ℝ≥0∞} (hμ : IsMeasure μ) (h : LSC μ) : USC μ := by
  let f : List α × ℕ → ℝ≥0∞ := fun p =>
    ∑ a, if decide ((p.1.drop p.2).head? = some a) = true then 0 else μ (a :: p.1.drop (p.2 + 1))
  have hf : LSC f := by
    refine LSC.finsetSum _ fun a => LSC.ite ?_ ?_
    · exact (Primrec.eq.decide.comp (Primrec.list_head?.comp (Primrec.list_drop.comp Primrec.snd Primrec.fst))
        (Primrec.const (some a))).to_comp
    · exact h.comp (Primrec.list_cons.comp (Primrec.const a)
        (Primrec.list_drop.comp (Primrec.succ.comp Primrec.snd) Primrec.fst)).to_comp
  have hsum : ∀ x, μ x + ∑ t ∈ Finset.range x.length, f (x, t) = 1 := by
    intro x
    induction x with
    | nil => simp [hμ.root]
    | cons a x ih =>
      rw [List.length_cons, Finset.sum_range_succ']
      have h0 : f (a :: x, 0) + μ (a :: x) = μ x := by
        rw [← hμ.step x, ← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
        congr 1
        simp only [f, List.drop_zero, List.head?_cons, Option.some.injEq, decide_eq_true_eq]
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
        simp only [ite_true, add_zero]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hb).symm]
        rfl
      have h1 : ∀ t, f (a :: x, t + 1) = f (x, t) := fun t => by simp [f]
      simp only [h1]
      rw [← ih, ← h0]
      ring
  have hS : LSC fun x : List α => ∑ t ∈ Finset.range x.length, f (x, t) :=
    LSC.sum_range hf Primrec.list_length.to_comp
  have := USC.one_sub hS
  refine (funext fun x => ?_ : (fun x => 1 - ∑ t ∈ Finset.range x.length, f (x, t)) = μ) ▸ this
  refine (ENNReal.eq_sub_of_add_eq ?_ (hsum x)).symm
  exact ne_top_of_le_ne_top ENNReal.one_ne_top (by rw [← hsum x]; exact le_add_self)

/-! ### The test semimeasure -/

/-- Squared increment of `μ / (μ + ν)` from string `z` to string `y`. -/
noncomputable def gap (μ ν : List α → ℝ≥0∞) (y z : List α) : ℝ≥0∞ :=
  ((μ y * ν z - μ z * ν y) + (μ z * ν y - μ y * ν z)) *
  ((μ y * ν z - μ z * ν y) + (μ z * ν y - μ y * ν z)) *
  (((μ y + ν y) * (μ z + ν z))⁻¹ * ((μ y + ν y) * (μ z + ν z))⁻¹)

noncomputable def gapSum (μ ν : List α → ℝ≥0∞) (x : List α) : ℝ≥0∞ :=
  ∑ t ∈ Finset.range x.length, gap μ ν (x.drop t) (x.drop (t + 1))

noncomputable def test (μ ν : List α → ℝ≥0∞) (x : List α) : ℝ≥0∞ :=
  (μ x + ν x) * gapSum μ ν x + μ x * ν x * (μ x + ν x)⁻¹

omit [Fintype α] [DecidableEq α] [Primcodable α] in
lemma gapSum_cons (μ ν : List α → ℝ≥0∞) (a : α) (x : List α) :
    gapSum μ ν (a :: x) = gapSum μ ν x + gap μ ν (a :: x) x := by
  unfold gapSum
  rw [List.length_cons, Finset.sum_range_succ']
  simp

lemma test_lsc {μ ν : List α → ℝ≥0∞} (hμ : IsMeasure μ) (hν : IsMeasure ν) (lμ : LSC μ) (lν : LSC ν) :
    LSC (test μ ν) := by
  have uμ := hμ.usc lμ
  have uν := hν.usc lν
  have hy : Computable fun p : List α × ℕ => p.1.drop p.2 :=
    (Primrec.list_drop.comp Primrec.snd Primrec.fst).to_comp
  have hz : Computable fun p : List α × ℕ => p.1.drop (p.2 + 1) :=
    (Primrec.list_drop.comp (Primrec.succ.comp Primrec.snd) Primrec.fst).to_comp
  have hD : LSC fun p : List α × ℕ =>
      (μ (p.1.drop p.2) * ν (p.1.drop (p.2 + 1)) - μ (p.1.drop (p.2 + 1)) * ν (p.1.drop p.2)) +
      (μ (p.1.drop (p.2 + 1)) * ν (p.1.drop p.2) - μ (p.1.drop p.2) * ν (p.1.drop (p.2 + 1))) :=
    (USC.sub ((lμ.comp hy).mul (lν.comp hz)) ((uμ.comp hz).mul (uν.comp hy))).add
      (USC.sub ((lμ.comp hz).mul (lν.comp hy)) ((uμ.comp hy).mul (uν.comp hz)))
  have hI : LSC fun p : List α × ℕ =>
      ((μ (p.1.drop p.2) + ν (p.1.drop p.2)) * (μ (p.1.drop (p.2 + 1)) + ν (p.1.drop (p.2 + 1))))⁻¹ :=
    (((uμ.comp hy).add (uν.comp hy)).mul ((uμ.comp hz).add (uν.comp hz))).inv
  have hgap : LSC fun p : List α × ℕ => gap μ ν (p.1.drop p.2) (p.1.drop (p.2 + 1)) :=
    (hD.mul hD).mul (hI.mul hI)
  have hS : LSC (gapSum μ ν) := LSC.sum_range hgap Primrec.list_length.to_comp
  exact ((lμ.add lν).mul hS).add ((lμ.mul lν).mul (uμ.add uν).inv)

lemma test_identity {p q m n : ℝ≥0∞} (hp : p ≤ m) (hq : q ≤ n) (hm : m ≠ ∞) (hn : n ≠ ∞) :
    (p + q) * (((p * n - m * q) + (m * q - p * n)) * ((p * n - m * q) + (m * q - p * n)) *
      (((p + q) * (m + n))⁻¹ * ((p + q) * (m + n))⁻¹)) + p * q * (p + q)⁻¹
      = (p * n * n + q * m * m) * ((m + n)⁻¹ * (m + n)⁻¹) := by
  have hpt : p ≠ ∞ := ne_top_of_le_ne_top hm hp
  have hqt : q ≠ ∞ := ne_top_of_le_ne_top hn hq
  by_cases hpq : p + q = 0
  · obtain ⟨rfl, rfl⟩ := add_eq_zero.1 hpq
    simp
  have hmn : m + n ≠ 0 := fun h => hpq (le_antisymm (h ▸ add_le_add hp hq) zero_le)
  lift p to NNReal using hpt
  lift q to NNReal using hqt
  lift m to NNReal using hm
  lift n to NNReal using hn
  have hpq' : p + q ≠ 0 := by exact_mod_cast hpq
  have hmn' : m + n ≠ 0 := by exact_mod_cast hmn
  have hpqmn : (p + q) * (m + n) ≠ 0 := mul_ne_zero hpq' hmn'
  have key : (p + q) * (((p * n - m * q) + (m * q - p * n)) * ((p * n - m * q) + (m * q - p * n)) *
      (((p + q) * (m + n))⁻¹ * ((p + q) * (m + n))⁻¹)) + p * q * (p + q)⁻¹
      = (p * n * n + q * m * m) * ((m + n)⁻¹ * (m + n)⁻¹) := by
    have h1 : (p : ℝ) + q ≠ 0 := by exact_mod_cast hpq'
    have h2 : (m : ℝ) + n ≠ 0 := by exact_mod_cast hmn'
    have hD : (((p * n - m * q) + (m * q - p * n) : NNReal) : ℝ) = |(p : ℝ) * n - m * q| := by
      rcases le_total (p * n) (m * q) with h | h
      · rw [tsub_eq_zero_of_le h, zero_add, NNReal.coe_sub h, abs_of_nonpos]
        · push_cast; ring
        · have : ((p * n : NNReal) : ℝ) ≤ ((m * q : NNReal) : ℝ) := by exact_mod_cast h
          push_cast at this; linarith
      · rw [tsub_eq_zero_of_le h, add_zero, NNReal.coe_sub h, abs_of_nonneg]
        · push_cast; ring
        · have : ((m * q : NNReal) : ℝ) ≤ ((p * n : NNReal) : ℝ) := by exact_mod_cast h
          push_cast at this; linarith
    rw [← NNReal.coe_inj]
    generalize hd : (p * n - m * q) + (m * q - p * n) = d at hD
    push_cast
    have hd2 : (d : ℝ) * d = ((p : ℝ) * n - m * q) * (p * n - m * q) := by
      rw [hD, abs_mul_abs_self]
    rw [hd2]
    field_simp
    ring
  have := congrArg (fun z : NNReal => (z : ℝ≥0∞)) key
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_sub, ENNReal.coe_inv hpqmn,
    ENNReal.coe_inv hpq', ENNReal.coe_inv hmn'] at this
  exact this

omit [DecidableEq α] [Primcodable α] in
lemma test_semimeasure {μ ν : List α → ℝ≥0∞} (hμ : IsMeasure μ) (hν : IsMeasure ν) :
    IsSemimeasure (test μ ν) := by
  have sμ := hμ.semimeasure
  have sν := hν.semimeasure
  refine ⟨?_, fun x => ?_⟩
  · simp only [test, gapSum, hμ.root, hν.root, List.length_nil, Finset.range_zero, Finset.sum_empty,
      mul_zero, zero_add, one_mul]
    rw [ENNReal.inv_le_one]
    exact le_self_add
  · have h1 : ∀ a, test μ ν (a :: x) = (μ (a :: x) + ν (a :: x)) * gapSum μ ν x +
        (μ (a :: x) * ν x * ν x + ν (a :: x) * μ x * μ x) * ((μ x + ν x)⁻¹ * (μ x + ν x)⁻¹) := by
      intro a
      have := test_identity (sμ.cons_le a x) (sν.cons_le a x) (sμ.ne_top x) (sν.ne_top x)
      rw [← this]
      unfold test
      rw [gapSum_cons, mul_add, add_assoc]
      rfl
    simp only [h1]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hμ.step, hν.step]
    simp only [mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hμ.step, hν.step]
    refine add_le_add le_rfl ?_
    by_cases h0 : μ x + ν x = 0
    · obtain ⟨h2, h3⟩ := add_eq_zero.1 h0
      simp [h2, h3]
    · have ht : μ x + ν x ≠ ∞ := ENNReal.add_ne_top.2 ⟨sμ.ne_top x, sν.ne_top x⟩
      have : μ x * (ν x * ν x) + ν x * (μ x * μ x) = μ x * ν x * (μ x + ν x) := by ring
      rw [this, mul_assoc, ← mul_assoc (μ x + ν x), ENNReal.mul_inv_cancel h0 ht, one_mul, mul_assoc]

end Semimeasure

/-! ### Universal semimeasures and random sequences -/

section Random

variable {α : Type} [Fintype α] [DecidableEq α] [Primcodable α]

/-- Universal enumerable semimeasure: an enumerable semimeasure that multiplicatively dominates every
enumerable semimeasure. -/
structure IsUniversal (M : List α → ℝ≥0∞) : Prop where
  semimeasure : IsSemimeasure M
  enumerable : Enumerable M
  dominates : ∀ ν : List α → ℝ≥0∞, IsSemimeasure ν → Enumerable ν →
    ∃ w : ℝ≥0∞, w ≠ 0 ∧ ∀ x, w * ν x ≤ M x

/-- The prefix `ω 0 … ω (n-1)`, last symbol first. -/
def pre (ω : ℕ → α) : ℕ → List α
  | 0 => []
  | n + 1 => ω n :: pre ω n

/-- `ω` is Martin-Löf random with respect to `μ` (Levin's characterization, Definition 5 of
Hutter and Muchnik). -/
def IsRandom (M μ : List α → ℝ≥0∞) (ω : ℕ → α) : Prop :=
  ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ n, M (pre ω n) ≤ c * μ (pre ω n)

omit [Fintype α] [DecidableEq α] [Primcodable α] in
lemma gapSum_pre (μ ν : List α → ℝ≥0∞) (ω : ℕ → α) (n : ℕ) :
    gapSum μ ν (pre ω n) = ∑ i ∈ Finset.range n, gap μ ν (pre ω (i + 1)) (pre ω i) := by
  induction n with
  | zero => simp [pre, gapSum]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; exact gapSum_cons μ ν (ω n) (pre ω n)

variable {M μ : List α → ℝ≥0∞} {ω : ℕ → α}

omit [DecidableEq α] in
lemma IsUniversal.bound (hM : IsUniversal M) (hω : IsRandom M μ ω) {ν : List α → ℝ≥0∞}
    (hν : IsSemimeasure ν) (eν : Enumerable ν) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ n, ν (pre ω n) ≤ c * μ (pre ω n) := by
  obtain ⟨w, hw, hd⟩ := hM.dominates ν hν eν
  obtain ⟨c, hc, hb⟩ := hω
  refine ⟨w⁻¹ * c, ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hw) hc, fun n => ?_⟩
  have h1 : w * ν (pre ω n) ≤ c * μ (pre ω n) := (hd _).trans (hb n)
  by_cases hwt : w = ∞
  · subst hwt
    have : ν (pre ω n) = 0 := by
      by_contra h0
      rw [ENNReal.top_mul h0, top_le_iff] at h1
      have h2 := hb n
      have h3 := hd (pre ω n)
      rw [ENNReal.top_mul h0, top_le_iff] at h3
      exact hM.semimeasure.ne_top _ h3
    rw [this]; exact zero_le
  · rw [mul_assoc, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (Or.inl hw) (Or.inl hwt), mul_comm]
    exact h1

omit [DecidableEq α] in
lemma IsUniversal.pre_ne_zero (hM : IsUniversal M)
    (hω : IsRandom M μ ω) (n : ℕ) : μ (pre ω n) ≠ 0 := by
  -- the uniform semimeasure is computable and nowhere zero
  intro h0
  let k : ℕ := Fintype.card α
  let lam : List α → ℝ≥0∞ := fun x => val (1, (k + 1) ^ x.length - 1)
  have hval : ∀ x : List α, lam x = ((k + 1 : ℝ≥0∞) ^ x.length)⁻¹ := by
    intro x
    simp only [lam, val, Nat.cast_one, one_div]
    congr 1
    have : (1 : ℕ) ≤ (k + 1) ^ x.length := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel this]
    push_cast; rfl
  have hlam : IsSemimeasure lam := by
    refine ⟨by rw [hval]; simp, fun x => ?_⟩
    simp only [hval, List.length_cons, pow_succ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hk0 : ((k : ℝ≥0∞) + 1) ≠ 0 := den_ne_zero k
    have hkt : ((k : ℝ≥0∞) + 1) ≠ ∞ := den_ne_top k
    rw [ENNReal.mul_inv (Or.inr hkt) (Or.inr hk0), mul_comm, mul_assoc]
    refine mul_le_of_le_one_right zero_le ?_
    rw [mul_comm, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
  have elam : Enumerable lam := by
    refine LSC.enumerable (LSC.of_val ?_)
    have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
    exact (Primrec.pair (Primrec.const 1) (Primrec.pred.comp
      (hpow.comp (Primrec.const (k + 1)) Primrec.list_length))).to_comp
  obtain ⟨c, hc, hb⟩ := hM.bound hω hlam elam
  have := hb n
  rw [h0, mul_zero, hval] at this
  have h1 : ((k + 1 : ℝ≥0∞) ^ (pre ω n).length)⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.2 (ENNReal.pow_ne_top (den_ne_top k))
  exact h1 (le_antisymm this zero_le)

/-- Along a random sequence, the likelihood ratio against any enumerable measure has increments
tending to zero. -/
lemma increments (hM : IsUniversal M) (hμ : IsMeasure μ) (eμ : Enumerable μ) (hω : IsRandom M μ ω)
    {ν : List α → ℝ≥0∞} (hν : IsMeasure ν) (eν : Enumerable ν) :
    Tendsto (fun i => (ν (pre ω (i + 1)) / μ (pre ω (i + 1))).toReal - (ν (pre ω i) / μ (pre ω i)).toReal)
      atTop (𝓝 0) := by
  have sμ := hμ.semimeasure
  have sν := hν.semimeasure
  have hμ0 := hM.pre_ne_zero hω
  -- the gaps are summable
  obtain ⟨c, hc, hb⟩ := hM.bound hω (test_semimeasure hμ hν) (test_lsc hμ hν eμ.lsc eν.lsc).enumerable
  have hsum : ∀ n, ∑ i ∈ Finset.range n, gap μ ν (pre ω (i + 1)) (pre ω i) ≤ c := by
    intro n
    rw [← gapSum_pre]
    have h1 : μ (pre ω n) * gapSum μ ν (pre ω n) ≤ c * μ (pre ω n) :=
      ((mul_le_mul_left (le_self_add) _).trans le_self_add).trans (hb n)
    rw [mul_comm] at h1
    exact (ENNReal.mul_le_mul_iff_left (hμ0 n) (sμ.ne_top _)).1 h1
  have hT : ∑' i, gap μ ν (pre ω (i + 1)) (pre ω i) ≠ ∞ := by
    refine ne_top_of_le_ne_top hc ?_
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le hsum
  have hgap : Tendsto (fun i => (gap μ ν (pre ω (i + 1)) (pre ω i)).toReal) atTop (𝓝 0) := by
    have := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hT)
    simpa [Function.comp_def] using this
  -- the ratio is bounded
  obtain ⟨C, hC, hbC⟩ := hM.bound hω sν eν
  set m : ℕ → ℝ := fun i => (μ (pre ω i)).toReal with hm
  set n : ℕ → ℝ := fun i => (ν (pre ω i)).toReal with hn
  have hmpos : ∀ i, 0 < m i := fun i => ENNReal.toReal_pos (hμ0 i) (sμ.ne_top _)
  have hnnn : ∀ i, 0 ≤ n i := fun i => ENNReal.toReal_nonneg
  have hr : ∀ i, (ν (pre ω i) / μ (pre ω i)).toReal = n i / m i := fun i => ENNReal.toReal_div _ _
  have hrC : ∀ i, n i / m i ≤ C.toReal := by
    intro i
    rw [div_le_iff₀ (hmpos i), ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC (sμ.ne_top _)) (hbC i)
  have hg : ∀ i, (gap μ ν (pre ω (i + 1)) (pre ω i)).toReal =
      ((m (i + 1) * n i - m i * n (i + 1)) / ((m (i + 1) + n (i + 1)) * (m i + n i))) ^ 2 := by
    intro i
    have habs : (((μ (pre ω (i + 1)) * ν (pre ω i) - μ (pre ω i) * ν (pre ω (i + 1))) +
        (μ (pre ω i) * ν (pre ω (i + 1)) - μ (pre ω (i + 1)) * ν (pre ω i)))).toReal
        = |m (i + 1) * n i - m i * n (i + 1)| := by
      have ht1 : μ (pre ω (i + 1)) * ν (pre ω i) ≠ ∞ := ENNReal.mul_ne_top (sμ.ne_top _) (sν.ne_top _)
      have ht2 : μ (pre ω i) * ν (pre ω (i + 1)) ≠ ∞ := ENNReal.mul_ne_top (sμ.ne_top _) (sν.ne_top _)
      rcases le_total (μ (pre ω (i + 1)) * ν (pre ω i)) (μ (pre ω i) * ν (pre ω (i + 1))) with h | h
      · rw [tsub_eq_zero_of_le h, zero_add, ENNReal.toReal_sub_of_le h ht2, abs_of_nonpos]
        · simp only [ENNReal.toReal_mul, hm, hn]; ring
        · have := ENNReal.toReal_mono ht2 h
          simp only [ENNReal.toReal_mul] at this
          simp only [hm, hn]; linarith
      · rw [tsub_eq_zero_of_le h, add_zero, ENNReal.toReal_sub_of_le h ht1, abs_of_nonneg]
        · simp only [ENNReal.toReal_mul, hm, hn]
        · have := ENNReal.toReal_mono ht1 h
          simp only [ENNReal.toReal_mul] at this
          simp only [hm, hn]; linarith
    unfold gap
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, habs,
      abs_mul_abs_self, ENNReal.toReal_mul, ENNReal.toReal_add (sμ.ne_top _) (sν.ne_top _),
      ENNReal.toReal_add (sμ.ne_top _) (sν.ne_top _)]
    rw [div_pow, sq, sq, div_eq_mul_inv]
    simp only [hm, hn, mul_inv]
  have hsq : ∀ i, ((ν (pre ω (i + 1)) / μ (pre ω (i + 1))).toReal - (ν (pre ω i) / μ (pre ω i)).toReal) ^ 2
      ≤ (gap μ ν (pre ω (i + 1)) (pre ω i)).toReal * (1 + C.toReal) ^ 4 := by
    intro i
    rw [hr, hr, hg]
    have h1 := hmpos i
    have h2 := hmpos (i + 1)
    have h3 := hnnn i
    have h4 := hnnn (i + 1)
    have e : n (i + 1) / m (i + 1) - n i / m i =
        -((m (i + 1) * n i - m i * n (i + 1)) / ((m (i + 1) + n (i + 1)) * (m i + n i))) *
          ((1 + n (i + 1) / m (i + 1)) * (1 + n i / m i)) := by
      have h5 : m (i + 1) + n (i + 1) ≠ 0 := by positivity
      have h6 : m i + n i ≠ 0 := by positivity
      field_simp
      ring
    rw [e, mul_pow, neg_sq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h7 : 0 ≤ n i / m i := by positivity
    have h8 : 0 ≤ n (i + 1) / m (i + 1) := by positivity
    have h9 : (1 + n (i + 1) / m (i + 1)) * (1 + n i / m i) ≤ (1 + C.toReal) ^ 2 := by
      rw [sq]
      exact mul_le_mul (by linarith [hrC (i + 1)]) (by linarith [hrC i]) (by positivity)
        (by positivity)
    calc ((1 + n (i + 1) / m (i + 1)) * (1 + n i / m i)) ^ 2 ≤ ((1 + C.toReal) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h9 2
      _ = (1 + C.toReal) ^ 4 := by ring
  have hz : Tendsto (fun i => ((ν (pre ω (i + 1)) / μ (pre ω (i + 1))).toReal -
      (ν (pre ω i) / μ (pre ω i)).toReal) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun i => sq_nonneg _) hsq ?_
    simpa using hgap.mul_const ((1 + C.toReal) ^ 4)
  have := (Real.continuous_sqrt.tendsto 0).comp hz
  simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at this
  exact (tendsto_zero_iff_abs_tendsto_zero _).2 this

/-! ### Mixtures -/

/-- An effective enumeration of all enumerable semimeasures. -/
structure IsEnumeration (ν : ℕ → List α → ℝ≥0∞) : Prop where
  semimeasure : ∀ k, IsSemimeasure (ν k)
  enumerable : Enumerable fun p : ℕ × List α => ν p.1 p.2
  complete : ∀ ρ : List α → ℝ≥0∞, IsSemimeasure ρ → Enumerable ρ → ∃ k, ν k = ρ

/-- quadratically decreasing weights of total mass one -/
noncomputable def wt (k : ℕ) : ℝ≥0∞ := val (1, (k + 1) * (k + 2) - 1)

lemma wt_eq (k : ℕ) : wt k = (((k : ℝ≥0∞) + 1) * ((k : ℝ≥0∞) + 2))⁻¹ := by
  unfold wt val
  simp only [Nat.cast_one, one_div]
  congr 1
  have : 1 ≤ (k + 1) * (k + 2) := Nat.succ_le_of_lt (by positivity)
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel this]
  push_cast; ring

lemma wt_toReal (k : ℕ) : wt k = ENNReal.ofReal (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) := by
  rw [wt, val_eq_ofReal]
  congr 1
  have : 1 ≤ (k + 1) * (k + 2) := Nat.succ_le_of_lt (by positivity)
  rw [Nat.cast_sub this]
  push_cast
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  have h3 : ((k : ℝ) + 1) * (k + 2) - 1 + 1 ≠ 0 := by
    have : ((k : ℝ) + 1) * (k + 2) - 1 + 1 = ((k : ℝ) + 1) * (k + 2) := by ring
    rw [this]; positivity
  field_simp
  ring

lemma tsum_wt : ∑' k, wt k ≤ 1 := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun n => ?_
  have hnn : ∀ k : ℕ, 0 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := fun k => by
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  simp only [wt_toReal]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => hnn k]
  have : ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2)) = 1 - 1 / ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [this, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith)

omit [DecidableEq α] in
lemma mixture_enumerable {ν : ℕ → List α → ℝ≥0∞}
    (hs : ∀ k, IsSemimeasure (ν k)) (he : Enumerable fun p : ℕ × List α => ν p.1 p.2) :
    IsSemimeasure (fun x => ∑' k, wt k * ν k x) ∧ Enumerable fun x => ∑' k, wt k * ν k x := by
  have hmix : IsSemimeasure fun x => ∑' k, wt k * ν k x := by
    refine ⟨?_, fun x => ?_⟩
    · refine le_trans (tsum_le_tsum fun k => ?_) tsum_wt
      exact mul_le_of_le_one_right zero_le (hs k).root
    · rw [← Summable.tsum_finsetSum (fun a _ => CompleteLattice.summable)]
      refine tsum_le_tsum fun k => ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_right ((hs k).step x) _
  have emix : Enumerable fun x => ∑' k, wt k * ν k x := by
    refine LSC.enumerable (LSC.tsum (f := fun p : List α × ℕ => wt p.2 * ν p.2 p.1) ?_)
    refine LSC.mul ?_ (he.lsc.comp (Computable.pair Computable.snd Computable.fst))
    refine LSC.comp (f := wt) (LSC.of_val (Primrec.to_comp ?_)) Computable.snd
    exact Primrec.pair (Primrec.const 1) (Primrec.pred.comp
      (Primrec.nat_mul.comp Primrec.succ (Primrec.succ.comp Primrec.succ)))
  exact ⟨hmix, emix⟩

omit [DecidableEq α] in
lemma IsEnumeration.bound (hM : IsUniversal M) (hω : IsRandom M μ ω) {ν : ℕ → List α → ℝ≥0∞}
    (hs : ∀ k, IsSemimeasure (ν k)) (he : Enumerable fun p : ℕ × List α => ν p.1 p.2) :
    ∃ c : ℝ≥0∞, c ≠ ∞ ∧ ∀ k n, ν k (pre ω n) ≤ c * (wt k)⁻¹ * μ (pre ω n) := by
  obtain ⟨hmix, emix⟩ := mixture_enumerable hs he
  obtain ⟨c, hc, hb⟩ := hM.bound hω hmix emix
  refine ⟨c, hc, fun k n => ?_⟩
  have h1 : wt k * ν k (pre ω n) ≤ c * μ (pre ω n) := (le_tsum (fun k => wt k * ν k (pre ω n)) k).trans (hb n)
  have hw0 : wt k ≠ 0 := by
    rw [wt_eq]
    refine ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top (den_ne_top k) ?_)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, by norm_num⟩
  have hwt : wt k ≠ ∞ := val_ne_top _
  rw [mul_right_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hw0) (Or.inl hwt), mul_comm]
  exact h1

end Random

/-! ### Convergence in ratio -/

section Main

variable {α : Type} [Fintype α] [DecidableEq α] [Primcodable α]
variable {M μ : List α → ℝ≥0∞} {ω : ℕ → α}

/-- Predictive probability of the next symbol of `ω` after `n` symbols. -/
noncomputable def pred (ρ : List α → ℝ≥0∞) (ω : ℕ → α) (n : ℕ) : ℝ≥0∞ :=
  ρ (pre ω (n + 1)) / ρ (pre ω n)

/-- General form. `η k ≤ ν k`, and each `η k` is either an enumerable measure or zero on long strings. -/
theorem ratio_of_mixture (hM : IsUniversal M) (hμ : IsMeasure μ) (eμ : Enumerable μ)
    (hω : IsRandom M μ ω) {ν η : ℕ → List α → ℝ≥0∞} {ε : ℕ → ℝ≥0∞}
    (hs : ∀ k, IsSemimeasure (ν k)) (he : Enumerable fun p : ℕ × List α => ν p.1 p.2)
    (hle : ∀ k x, η k x ≤ ν k x)
    (hη : ∀ k, (IsMeasure (η k) ∧ Enumerable (η k)) ∨ ∃ n, ∀ x : List α, n ≤ x.length → η k x = 0)
    (hε : ∑' k, ε k * (wt k)⁻¹ ≠ ∞) {k₀ : ℕ} (hk₀ : η k₀ = μ) (hε₀ : ε k₀ ≠ 0) :
    Tendsto (fun n => pred (fun x => ∑' k, ε k * η k x) ω n / pred μ ω n) atTop (𝓝 1) := by
  have sμ := hμ.semimeasure
  have hμ0 := hM.pre_ne_zero hω
  have hμt : ∀ n, μ (pre ω n) ≠ ∞ := fun n => sμ.ne_top _
  obtain ⟨c, hc, hb⟩ := IsEnumeration.bound hM hω hs he
  have hw0 : ∀ k, wt k ≠ 0 := fun k => by
    rw [wt_eq]
    refine ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top (den_ne_top k) ?_)
    exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, by norm_num⟩
  have hw1 : ∀ k, 1 ≤ (wt k)⁻¹ := fun k => by
    rw [ENNReal.one_le_inv]
    exact (le_tsum wt k).trans tsum_wt
  have hwit : ∀ k, (wt k)⁻¹ ≠ ∞ := fun k => ENNReal.inv_ne_top.2 (hw0 k)
  have hεt : ∀ k, ε k ≠ ∞ := fun k h => by
    have h1 := ne_top_of_tsum_ne_top hε k
    rw [h, ENNReal.top_mul (by simp [val_ne_top, wt])] at h1
    exact h1 rfl
  -- likelihood ratios
  let r : ℕ → ℕ → ℝ := fun k n => (η k (pre ω n) / μ (pre ω n)).toReal
  have hrt : ∀ k n, η k (pre ω n) / μ (pre ω n) ≤ c * (wt k)⁻¹ := by
    intro k n
    rw [ENNReal.div_le_iff (hμ0 n) (hμt n)]
    exact (hle k _).trans (hb k n)
  have hcw : ∀ k, c * (wt k)⁻¹ ≠ ∞ := fun k => ENNReal.mul_ne_top hc (hwit k)
  have hr0 : ∀ k n, 0 ≤ r k n := fun k n => ENNReal.toReal_nonneg
  have hrb : ∀ k n, r k n ≤ c.toReal * ((wt k)⁻¹).toReal := by
    intro k n
    rw [← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (hcw k) (hrt k n)
  have hinc : ∀ k, Tendsto (fun n => r k (n + 1) - r k n) atTop (𝓝 0) := by
    intro k
    rcases hη k with ⟨h1, h2⟩ | ⟨N, hN⟩
    · exact increments hM hμ eμ hω h1 h2
    · have hlen : ∀ n, (pre ω n).length = n := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih => simp [pre, ih]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [r]
      rw [hN _ (by rw [hlen]; omega), hN _ (by rw [hlen]; omega)]
      simp
  -- the bound is summable
  have hsumm : Summable fun k => (ε k).toReal * (c.toReal * ((wt k)⁻¹).toReal) := by
    have h1 : Summable fun k => (ε k * (wt k)⁻¹).toReal := ENNReal.summable_toReal hε
    refine (h1.mul_left c.toReal).congr fun k => ?_
    rw [ENNReal.toReal_mul]; ring
  have hsr : ∀ n, Summable fun k => (ε k).toReal * r k n := fun n =>
    Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (hr0 k n))
      (fun k => mul_le_mul_of_nonneg_left (hrb k n) ENNReal.toReal_nonneg) hsumm
  let X : List α → ℝ≥0∞ := fun x => ∑' k, ε k * η k x
  let R : ℕ → ℝ := fun n => ∑' k, (ε k).toReal * r k n
  have hXR : ∀ n, X (pre ω n) / μ (pre ω n) = ENNReal.ofReal (R n) := by
    intro n
    simp only [X, R]
    rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg ENNReal.toReal_nonneg (hr0 k n)) (hsr n),
      div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hεt k),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (hcw k) (hrt k n)), div_eq_mul_inv, mul_assoc]
  have hRpos : ∀ n, (ε k₀).toReal ≤ R n := by
    intro n
    have h1 : (ε k₀).toReal * r k₀ n = (ε k₀).toReal := by
      simp only [r, hk₀]
      rw [ENNReal.div_self (hμ0 n) (hμt n)]; simp
    rw [← h1]
    exact (hsr n).le_tsum k₀ fun k _ => mul_nonneg ENNReal.toReal_nonneg (hr0 k n)
  have hε0 : 0 < (ε k₀).toReal := ENNReal.toReal_pos hε₀ (hεt k₀)
  have hRinc : Tendsto (fun n => R (n + 1) - R n) atTop (𝓝 0) := by
    have h1 : ∀ n, R (n + 1) - R n = ∑' k, (ε k).toReal * (r k (n + 1) - r k n) := by
      intro n
      simp only [R]
      rw [← (hsr (n + 1)).tsum_sub (hsr n)]
      exact tsum_congr fun k => by ring
    simp only [h1]
    have h2 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun n k => (ε k).toReal * (r k (n + 1) - r k n)) (g := fun _ => (0 : ℝ)) hsumm
      (fun k => by simpa using (hinc k).const_mul (ε k).toReal)
      (Eventually.of_forall fun n k => ?_)
    · simpa using h2
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      refine mul_le_mul_of_nonneg_left (abs_sub_le_iff.2 ⟨?_, ?_⟩) ENNReal.toReal_nonneg
      · linarith [hrb k (n + 1), hr0 k n]
      · linarith [hrb k n, hr0 k (n + 1)]
  have hquot : Tendsto (fun n => R (n + 1) / R n) atTop (𝓝 1) := by
    have h1 : ∀ n, R (n + 1) / R n = 1 + (R (n + 1) - R n) / R n := by
      intro n
      have : R n ≠ 0 := (hε0.trans_le (hRpos n)).ne'
      field_simp
      ring
    simp only [h1]
    have h2 : Tendsto (fun n => (R (n + 1) - R n) / R n) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => |R (n + 1) - R n| * (1 / (ε k₀).toReal)) (fun n => ?_) ?_
      · rw [Real.norm_eq_abs, abs_div, abs_of_pos (hε0.trans_le (hRpos n)), div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hε0 (hRpos n)) (abs_nonneg _)
      · simpa using ((tendsto_zero_iff_abs_tendsto_zero _).1 hRinc).mul_const (1 / (ε k₀).toReal)
    simpa using h2.const_add 1
  have hfin : ∀ n, pred X ω n / pred μ ω n = ENNReal.ofReal (R (n + 1) / R n) := by
    intro n
    rw [ENNReal.ofReal_div_of_pos (hε0.trans_le (hRpos n)), ← hXR, ← hXR]
    unfold pred
    have hX0 : X (pre ω n) ≠ 0 := by
      intro h0
      have := hXR n
      rw [h0, ENNReal.zero_div] at this
      exact (ENNReal.ofReal_pos.2 (hε0.trans_le (hRpos n))).ne this
    have hXt : X (pre ω n) ≠ ∞ := by
      intro h0
      have := hXR n
      rw [h0, ENNReal.top_div_of_ne_top (hμt n)] at this
      exact ENNReal.ofReal_ne_top this.symm
    simp only [div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 (hμ0 n))) (Or.inr (ENNReal.inv_ne_zero.2 (hμt n))),
      ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.2 (hμ0 n))) (Or.inr (ENNReal.inv_ne_zero.2 (hμt n))),
      inv_inv]
    ring
  have := (ENNReal.continuous_ofReal.tendsto 1).comp hquot
  rw [ENNReal.ofReal_one] at this
  exact this.congr fun n => (hfin n).symm

end Main

/-! ### The hypotheses are satisfiable -/

section Existence

open Nat.Partrec (Code)

variable {α : Type} [Fintype α] [DecidableEq α] [Primcodable α]

/-- The rational enumerated at step `n` for the string `x` by the program with index `k`. -/
def item (k : ℕ) (x : List α) (n : ℕ) : ℕ × ℕ :=
  bif (Code.evaln n.unpair.1 (Denumerable.ofNat Code k)
    (Encodable.encode (x, n.unpair.2.unpair))).isSome then n.unpair.2.unpair else (0, 0)

/-- Largest rational enumerated for `x` before step `s`. -/
def base (k s : ℕ) (x : List α) : ℕ × ℕ :=
  Nat.rec (0, 0) (fun n acc => LSC.maxQ acc (item k x n)) s

/-- Least semimeasure-like function above `base k s`, computed with the given fuel. -/
noncomputable def fuel (k s : ℕ) : ℕ → List α → ℕ × ℕ
  | 0, _ => (0, 0)
  | n + 1, x => LSC.maxQ (base k s x)
      (((Finset.univ : Finset α).toList.map fun a => fuel k s n (a :: x)).foldr addQ (0, 0))

noncomputable def hull (p : ℕ × ℕ) (x : List α) : ℕ × ℕ := fuel p.1 p.2 (p.2 + 1 - x.length) x

omit [Fintype α] [DecidableEq α] in
lemma primrec_item : Primrec fun t : (ℕ × List α) × ℕ => item t.1.1 t.1.2 t.2 := by
  have hu : Primrec fun t : (ℕ × List α) × ℕ => t.2.unpair := Primrec.unpair.comp Primrec.snd
  have hq : Primrec fun t : (ℕ × List α) × ℕ => t.2.unpair.2.unpair :=
    Primrec.unpair.comp (Primrec.snd.comp hu)
  refine Primrec.cond (Primrec.option_isSome.comp (Code.primrec_evaln.comp
    (Primrec.pair (Primrec.pair (Primrec.fst.comp hu)
      ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.encode.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) hq))))) hq (Primrec.const _)

omit [Fintype α] [DecidableEq α] in
lemma primrec_base : Primrec fun t : (ℕ × ℕ) × List α => base t.1.1 t.1.2 t.2 := by
  have hstep : Primrec₂ fun (t : (ℕ × ℕ) × List α) (q : ℕ × (ℕ × ℕ)) =>
      LSC.maxQ q.2 (item t.1.1 t.2 q.1) :=
    LSC.primrec_maxQ.comp (Primrec.snd.comp Primrec.snd)
      (primrec_item.comp (Primrec.pair (Primrec.pair
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp Primrec.snd)))
  exact Primrec.nat_rec' (Primrec.snd.comp Primrec.fst) (Primrec.const _) hstep

omit [Fintype α] [DecidableEq α] in
lemma base_zero (k : ℕ) (x : List α) : base k 0 x = (0, 0) := rfl

omit [Fintype α] [DecidableEq α] in
lemma base_succ (k s : ℕ) (x : List α) :
    base k (s + 1) x = LSC.maxQ (base k s x) (item k x s) := rfl

attribute [local irreducible] base item

/-- recursive calls of `hull` -/
noncomputable def hullArgs (p : ℕ × ℕ) (x : List α) : List (List α) :=
  bif decide (p.2 < x.length) then [] else (Finset.univ : Finset α).toList.map fun a => a :: x

/-- recursion step of `hull` -/
def hullStep (p : ℕ × ℕ) (t : List α × List (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  some (bif decide (p.2 < t.1.length) then (0, 0) else
    LSC.maxQ (base p.1 p.2 t.1) (t.2.foldr addQ (0, 0)))

omit [Fintype α] [DecidableEq α] in
lemma primrec_short : Primrec fun t : (ℕ × ℕ) × List α => decide (t.1.2 < t.2.length) := by
  have h1 : Primrec fun t : (ℕ × ℕ) × List α => t.1.2 := Primrec.snd.comp Primrec.fst
  have h2 : Primrec fun t : (ℕ × ℕ) × List α => t.2.length := Primrec.list_length.comp Primrec.snd
  exact Primrec.nat_lt.decide.comp h1 h2

omit [DecidableEq α] in
lemma primrec_hullArgs : Primrec₂ (hullArgs (α := α)) := by
  have h1 : Primrec fun t : (ℕ × ℕ) × List α =>
      (Finset.univ : Finset α).toList.map fun a => a :: t.2 := by
    refine Primrec.list_map (Primrec.const _) ?_
    have : Primrec fun q : ((ℕ × ℕ) × List α) × α => q.2 :: q.1.2 :=
      Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
    exact this
  have h2 : Primrec fun t : (ℕ × ℕ) × List α => bif decide (t.1.2 < t.2.length) then
      ([] : List (List α)) else (Finset.univ : Finset α).toList.map fun a => a :: t.2 :=
    Primrec.cond primrec_short (Primrec.const _) h1
  exact h2

omit [Fintype α] [DecidableEq α] in
lemma primrec_hullStep : Primrec₂ (hullStep (α := α)) := by
  have h0 : Primrec fun t : (ℕ × ℕ) × (List α × List (ℕ × ℕ)) => (t.1, t.2.1) :=
    Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)
  have h1 : Primrec fun t : (ℕ × ℕ) × (List α × List (ℕ × ℕ)) => decide (t.1.2 < t.2.1.length) :=
    primrec_short.comp h0
  have h2 : Primrec fun t : (ℕ × ℕ) × (List α × List (ℕ × ℕ)) => base t.1.1 t.1.2 t.2.1 :=
    primrec_base.comp h0
  have h3 : Primrec fun t : (ℕ × ℕ) × (List α × List (ℕ × ℕ)) => t.2.2.foldr addQ (0, 0) := by
    refine Primrec.list_foldr (h := fun _ q => addQ q.1 q.2) (Primrec.snd.comp Primrec.snd)
      (Primrec.const _) ?_
    have : Primrec fun q : ((ℕ × ℕ) × (List α × List (ℕ × ℕ))) × ((ℕ × ℕ) × (ℕ × ℕ)) =>
        addQ q.2.1 q.2.2 :=
      primrec_addQ.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    exact this
  have h4 : Primrec fun t : (ℕ × ℕ) × (List α × List (ℕ × ℕ)) =>
      LSC.maxQ (base t.1.1 t.1.2 t.2.1) (t.2.2.foldr addQ (0, 0)) := LSC.primrec_maxQ.comp h2 h3
  have h5 : Primrec fun t : (ℕ × ℕ) × (List α × List (ℕ × ℕ)) =>
      some (bif decide (t.1.2 < t.2.1.length) then (0, 0) else
        LSC.maxQ (base t.1.1 t.1.2 t.2.1) (t.2.2.foldr addQ (0, 0))) :=
    Primrec.option_some.comp (Primrec.cond h1 (Primrec.const _) h4)
  exact h5

omit [DecidableEq α] in
lemma primrec_hull : Primrec₂ (hull (α := α)) := by
  have hm : Primrec₂ fun (p : ℕ × ℕ) (x : List α) => p.2 + 1 - x.length := by
    have h1 : Primrec fun t : (ℕ × ℕ) × List α => t.1.2 + 1 :=
      Primrec.succ.comp (Primrec.snd.comp Primrec.fst)
    have h2 : Primrec fun t : (ℕ × ℕ) × List α => t.2.length := Primrec.list_length.comp Primrec.snd
    have h3 : Primrec fun t : (ℕ × ℕ) × List α => t.1.2 + 1 - t.2.length := Primrec.nat_sub.comp h1 h2
    exact h3
  refine Primrec.nat_omega_rec (hull (α := α)) hm primrec_hullArgs primrec_hullStep ?_ ?_
  · rintro ⟨k, s⟩ x y hy
    unfold hullArgs at hy
    by_cases h : s < x.length
    · simp [h] at hy
    · simp only [h, decide_false, Bool.cond_false, List.mem_map] at hy
      obtain ⟨a, -, rfl⟩ := hy
      simp only [List.length_cons]
      omega
  · rintro ⟨k, s⟩ x
    unfold hullArgs hullStep
    by_cases h : s < x.length
    · have h0 : s + 1 - x.length = 0 := by omega
      simp only [h, decide_true, Bool.cond_true, hull, h0, fuel]
    · have h1 : s + 1 - x.length = (s - x.length) + 1 := by omega
      have h2 : ∀ a : α, hull (k, s) (a :: x) = fuel k s (s - x.length) (a :: x) := fun a => by
        simp only [hull, List.length_cons]; congr 1; omega
      have h3 : hull (k, s) x = fuel k s ((s - x.length) + 1) x := by rw [hull, h1]
      simp only [h, decide_false, Bool.cond_false, List.map_map]
      rw [h3, fuel]
      simp only [Function.comp_def, h2]

omit [DecidableEq α] [Primcodable α] in
lemma val_foldr (f : List α → ℕ × ℕ) (x : List α) :
    val ((((Finset.univ : Finset α).toList.map fun a => f (a :: x))).foldr addQ (0, 0)) =
      ∑ a, val (f (a :: x)) := by
  rw [← Finset.sum_map_toList]
  induction (Finset.univ : Finset α).toList with
  | nil => simp [val]
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, val_addQ, List.sum_cons, ih]

omit [DecidableEq α] in
lemma val_fuel_succ (k s n : ℕ) (x : List α) : val (fuel k s (n + 1) x) =
    max (val (base k s x)) (∑ a : α, val (fuel k s n (a :: x))) := by
  rw [fuel, LSC.val_maxQ, val_foldr]

omit [Fintype α] [DecidableEq α] in
lemma base_mono (k : ℕ) (x : List α) : Monotone fun s => val (base k s x) :=
  monotone_nat_of_le_succ fun s => by
    rw [base_succ, LSC.val_maxQ]; exact le_max_left _ _

omit [DecidableEq α] in
lemma fuel_mono {k s s' : ℕ} (hs : s ≤ s') : ∀ {n n' : ℕ}, n ≤ n' → ∀ x : List α,
    val (fuel k s n x) ≤ val (fuel k s' n' x) := by
  intro n
  induction n with
  | zero => intro n' _ x; simp [fuel, val]
  | succ n ih =>
    intro n' hn x
    obtain ⟨m, rfl⟩ : ∃ m, n' = m + 1 := ⟨n' - 1, by omega⟩
    rw [val_fuel_succ, val_fuel_succ]
    exact max_le_max (base_mono k x hs) (Finset.sum_le_sum fun a _ => ih (by omega) _)

omit [DecidableEq α] in
lemma hull_mono {k s s' : ℕ} (hs : s ≤ s') (x : List α) :
    val (hull (k, s) x) ≤ val (hull (k, s') x) :=
  fuel_mono hs (by simp only; omega) x

omit [DecidableEq α] in
lemma hull_step (k s : ℕ) (x : List α) : ∑ a : α, val (hull (k, s) (a :: x)) ≤ val (hull (k, s) x) := by
  by_cases h : s < x.length
  · have h0 : ∀ a : α, val (hull (k, s) (a :: x)) = 0 := fun a => by
      have : s + 1 - (a :: x).length = 0 := by simp only [List.length_cons]; omega
      simp only [hull, this, fuel]; simp [val]
    simp [h0]
  · have h1 : s + 1 - x.length = (s - x.length) + 1 := by omega
    have h2 : ∀ a : α, hull (k, s) (a :: x) = fuel k s (s - x.length) (a :: x) := fun a => by
      simp only [hull, List.length_cons]; congr 1; omega
    simp only [h2]
    rw [hull, h1, val_fuel_succ]
    exact le_max_right _ _

omit [DecidableEq α] in
lemma base_le_hull {k s : ℕ} {x : List α} (h : x.length ≤ s) :
    val (base k s x) ≤ val (hull (k, s) x) := by
  have h1 : s + 1 - x.length = (s - x.length) + 1 := by omega
  rw [hull, h1, val_fuel_succ]
  exact le_max_left _ _

omit [DecidableEq α] in
lemma hull_le {k : ℕ} {ρ : List α → ℝ≥0∞} (hρ : IsSemimeasure ρ)
    (h : ∀ s x, val (base k s x) ≤ ρ x) (s : ℕ) (x : List α) : val (hull (k, s) x) ≤ ρ x := by
  have : ∀ n (x : List α), val (fuel k s n x) ≤ ρ x := by
    intro n
    induction n with
    | zero => intro x; simp [fuel, val]
    | succ n ih =>
      intro x
      rw [val_fuel_succ]
      exact max_le (h s x) ((Finset.sum_le_sum fun a _ => ih _).trans (hρ.step x))
  exact this _ x

/-- The semimeasure with index `k`: the hulls of mass at most one. -/
noncomputable def levin (k : ℕ) (x : List α) : ℝ≥0∞ :=
  ⨆ s, val (bif decide ((hull (k, s) ([] : List α)).1 ≤ (hull (k, s) ([] : List α)).2 + 1) then
    hull (k, s) x else (0, 0))

lemma val_le_one (r : ℕ × ℕ) : val r ≤ 1 ↔ r.1 ≤ r.2 + 1 := by
  have h : (1 : ℝ≥0∞) = val (1, 0) := by simp [val]
  rw [h, LSC.val_le_val]; simp

omit [DecidableEq α] in
/-- **Levin.** The enumerable semimeasures can be effectively enumerated. -/
theorem exists_enumeration : IsEnumeration (levin (α := α)) := by
  have hok : ∀ k s, (decide ((hull (k, s) ([] : List α)).1 ≤ (hull (k, s) ([] : List α)).2 + 1) = true)
      ↔ val (hull (k, s) ([] : List α)) ≤ 1 := fun k s => by rw [decide_eq_true_eq, val_le_one]
  refine ⟨fun k => ⟨?_, fun x => ?_⟩, ?_, fun ρ hρ eρ => ?_⟩
  · refine iSup_le fun s => ?_
    cases h : decide ((hull (k, s) ([] : List α)).1 ≤ (hull (k, s) ([] : List α)).2 + 1) with
    | false => simp [val]
    | true => exact (hok k s).1 h
  · unfold levin
    rw [ENNReal.finsetSum_iSup]
    · refine iSup_le fun s => le_iSup_of_le s ?_
      cases h : decide ((hull (k, s) ([] : List α)).1 ≤ (hull (k, s) ([] : List α)).2 + 1) with
      | false => simp [val]
      | true => exact hull_step k s x
    · intro i j
      cases hi : decide ((hull (k, i) ([] : List α)).1 ≤ (hull (k, i) ([] : List α)).2 + 1) with
      | false => exact ⟨j, fun a => ⟨by simp [val], le_rfl⟩⟩
      | true =>
        cases hj : decide ((hull (k, j) ([] : List α)).1 ≤ (hull (k, j) ([] : List α)).2 + 1) with
        | false => exact ⟨i, fun a => ⟨by rw [hi], by simp [val]⟩⟩
        | true =>
          rcases le_total i j with hij | hij
          · exact ⟨j, fun a => ⟨by rw [hj]; exact hull_mono hij _, by rw [hj]⟩⟩
          · exact ⟨i, fun a => ⟨by rw [hi], by rw [hi]; exact hull_mono hij _⟩⟩
  · refine LSC.enumerable ⟨fun p s => bif decide ((hull (p.1, s) ([] : List α)).1 ≤
      (hull (p.1, s) ([] : List α)).2 + 1) then hull (p.1, s) p.2 else (0, 0), ?_, fun p => rfl⟩
    have hks : Primrec fun t : (ℕ × List α) × ℕ => (t.1.1, t.2) :=
      Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd
    have h0 : Primrec fun t : (ℕ × List α) × ℕ => hull (t.1.1, t.2) ([] : List α) :=
      primrec_hull.comp hks (Primrec.const [])
    have h1 : Primrec fun t : (ℕ × List α) × ℕ => hull (t.1.1, t.2) t.1.2 :=
      primrec_hull.comp hks (Primrec.snd.comp Primrec.fst)
    exact (Primrec.cond (Primrec.nat_le.decide.comp (Primrec.fst.comp h0)
      (Primrec.succ.comp (Primrec.snd.comp h0))) h1 (Primrec.const (0, 0))).to_comp
  · obtain ⟨c, hc⟩ := Code.exists_code.1 eρ
    refine ⟨Encodable.encode c, ?_⟩
    have hcode : Denumerable.ofNat Code (Encodable.encode c) = c := Denumerable.ofNat_encode c
    have hdom : ∀ (x : List α) (q : ℕ × ℕ),
        (∃ s, (Code.evaln s c (Encodable.encode (x, q))).isSome) ↔ val q < ρ x := by
      intro x q
      have h1 : (c.eval (Encodable.encode (x, q))).Dom ↔ val q < ρ x := by
        rw [hc]
        simp only [Encodable.encodek, Part.coe_some, Part.bind_some]
        exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
      rw [← h1, Part.dom_iff_mem]
      constructor
      · rintro ⟨s, hs⟩
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hs
        exact ⟨y, Code.evaln_complete.2 ⟨s, hy⟩⟩
      · rintro ⟨y, hy⟩
        obtain ⟨s, hs⟩ := Code.evaln_complete.1 hy
        exact ⟨s, Option.isSome_iff_exists.2 ⟨y, hs⟩⟩
    have hitem : ∀ n (x : List α), val (item (Encodable.encode c) x n) ≤ ρ x := by
      intro n x
      simp only [item, hcode]
      cases hs : (Code.evaln n.unpair.1 c (Encodable.encode (x, n.unpair.2.unpair))).isSome with
      | false => simp [val]
      | true => exact ((hdom _ _).1 ⟨_, hs⟩).le
    have hbase : ∀ s (x : List α), val (base (Encodable.encode c) s x) ≤ ρ x := by
      intro s x
      induction s with
      | zero => rw [base_zero]; simp [val]
      | succ s ih =>
        rw [base_succ, LSC.val_maxQ]
        exact max_le ih (hitem s x)
    have hh := hull_le hρ hbase
    have hokc : ∀ s, decide ((hull (Encodable.encode c, s) ([] : List α)).1 ≤
        (hull (Encodable.encode c, s) ([] : List α)).2 + 1) = true :=
      fun s => (hok _ s).2 ((hh s []).trans hρ.root)
    funext x
    simp only [levin, hokc, Bool.cond_true]
    refine le_antisymm (iSup_le fun s => hh s x) (le_of_forall_lt fun a ha => ?_)
    obtain ⟨q, hq1, hq2⟩ := exists_val_between ha
    obtain ⟨t, ht⟩ := (hdom x q).2 hq2
    let n := Nat.pair t (Nat.pair q.1 q.2)
    have hn : item (Encodable.encode c) x n = q := by
      simp only [item, n, hcode, Nat.unpair_pair]
      rw [ht]; rfl
    rw [lt_iSup_iff]
    refine ⟨max (n + 1) x.length, hq1.trans_le ?_⟩
    refine le_trans ?_ (base_le_hull (le_max_right _ _))
    refine le_trans ?_ (base_mono _ x (le_max_left (n + 1) x.length))
    beta_reduce
    rw [base_succ, LSC.val_maxQ, hn]
    exact le_max_right _ _

lemma wt_ne_zero (k : ℕ) : wt k ≠ 0 := by
  rw [wt_eq]
  refine ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top (den_ne_top k) ?_)
  exact ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top k, by norm_num⟩

omit [DecidableEq α] in
/-- A universal enumerable semimeasure exists. -/
theorem exists_universal : ∃ M : List α → ℝ≥0∞, IsUniversal M := by
  have h := exists_enumeration (α := α)
  obtain ⟨h1, h2⟩ := mixture_enumerable h.semimeasure h.enumerable
  refine ⟨_, h1, h2, fun ν hν eν => ?_⟩
  obtain ⟨k, rfl⟩ := h.complete ν hν eν
  exact ⟨wt k, wt_ne_zero k, fun x => le_tsum (fun k => wt k * levin k x) k⟩

/-- Every measure has a random sequence. -/
theorem exists_random {M μ : List α → ℝ≥0∞} (hM : IsUniversal M) (hμ : IsMeasure μ) :
    ∃ ω : ℕ → α, IsRandom M μ ω := by
  have sμ := hμ.semimeasure
  have step : ∀ x : List α, M x ≤ μ x → μ x ≠ 0 → ∃ a, M (a :: x) ≤ μ (a :: x) ∧ μ (a :: x) ≠ 0 := by
    intro x hx h0
    by_contra hcon
    push Not at hcon
    have hle : ∀ a, μ (a :: x) ≤ M (a :: x) := by
      intro a
      by_cases h : M (a :: x) ≤ μ (a :: x)
      · rw [hcon a h]; exact zero_le
      · exact (not_le.1 h).le
    have hlt : ∃ a, μ (a :: x) < M (a :: x) := by
      by_contra hno
      push Not at hno
      have : ∀ a, μ (a :: x) = 0 := fun a => hcon a (hno a)
      exact h0 (by rw [← hμ.step x]; simp [this])
    obtain ⟨a, ha⟩ := hlt
    have h1 : ∑ a, μ (a :: x) < ∑ a, M (a :: x) := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
        ← Finset.sum_erase_add Finset.univ (fun a => M (a :: x)) (Finset.mem_univ a)]
      refine ENNReal.add_lt_add_of_le_of_lt ?_ (Finset.sum_le_sum fun b _ => hle b) ha
      exact ne_top_of_le_ne_top (sμ.ne_top x)
        ((Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)).trans (hμ.step x).le)
    rw [hμ.step x] at h1
    exact absurd (h1.trans_le ((hM.semimeasure.step x).trans hx)) (lt_irrefl _)
  have : Nonempty α := by
    obtain ⟨a, -⟩ := step [] (hM.semimeasure.root.trans hμ.root.ge) (hμ.root.symm ▸ one_ne_zero)
    exact ⟨a⟩
  choose! next hn1 hn2 using step
  let st : ℕ → List α := fun n => Nat.rec [] (fun _ x => next x :: x) n
  have hst : ∀ n, M (st n) ≤ μ (st n) ∧ μ (st n) ≠ 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_⟩
      · exact hM.semimeasure.root.trans hμ.root.ge
      · exact hμ.root.symm ▸ one_ne_zero
    | succ n ih => exact ⟨hn1 _ ih.1 ih.2, hn2 _ ih.1 ih.2⟩
  let ω : ℕ → α := fun n => next (st n)
  have hpre : ∀ n, pre ω n = st n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [pre, ih]
  exact ⟨ω, 1, ENNReal.one_ne_top, fun n => by rw [hpre, one_mul]; exact (hst n).1⟩

end Existence

/-! ### Answer to the question of Hutter and Muchnik -/

section Answer

variable {α : Type} [Fintype α] [DecidableEq α] [Primcodable α]

/-- The weights `ε_i = i⁻⁶ 2⁻ⁱ` of Hutter and Muchnik (`i = k + 1`). -/
noncomputable def eps (k : ℕ) : ℝ≥0∞ := (((k : ℝ≥0∞) + 1) ^ 6 * 2 ^ (k + 1))⁻¹

open Classical in
/-- `D`, the mixture over all enumerable (equivalently: computable) measures. -/
noncomputable def D (ν : ℕ → List α → ℝ≥0∞) (x : List α) : ℝ≥0∞ :=
  ∑' k, if IsMeasure (ν k) then eps k * ν k x else 0

/-- `D̂ = D / D(ε)`, the normalized mixture. -/
noncomputable def Dhat (ν : ℕ → List α → ℝ≥0∞) (x : List α) : ℝ≥0∞ := D ν x / D ν []

/-- `η k` is the quasimeasure below `ν k`: it equals `ν k` if `ν k` is a measure and vanishes on
long strings otherwise (Lemma 16 of Hutter and Muchnik). -/
structure IsQuasi (ν η : ℕ → List α → ℝ≥0∞) : Prop where
  le : ∀ k x, η k x ≤ ν k x
  eq_of_measure : ∀ k, IsMeasure (ν k) → η k = ν k
  zero_on_long : ∀ k, ¬ IsMeasure (ν k) → ∃ n, ∀ x : List α, n ≤ x.length → η k x = 0

/-- `W`, the mixture over the quasimeasures. -/
noncomputable def W (η : ℕ → List α → ℝ≥0∞) (x : List α) : ℝ≥0∞ := ∑' k, eps k * η k x

lemma eps_ne_zero (k : ℕ) : eps k ≠ 0 := by
  refine ENNReal.inv_ne_zero.2 (ENNReal.mul_ne_top (ENNReal.pow_ne_top (den_ne_top k)) ?_)
  exact ENNReal.pow_ne_top (by norm_num)

lemma eps_summable : ∑' k, eps k * (wt k)⁻¹ ≠ ∞ := by
  have hle : ∀ k, eps k * (wt k)⁻¹ ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    rw [wt_eq, inv_inv, eps]
    have h1 : ((k : ℝ≥0∞) + 1) ≠ 0 := den_ne_zero k
    have h2 : ((k : ℝ≥0∞) + 1) ≠ ∞ := den_ne_top k
    have h3 : ((k : ℝ≥0∞) + 1) * ((k : ℝ≥0∞) + 2) ≤ ((k : ℝ≥0∞) + 1) ^ 6 * 2 := by
      have : (k + 1) * (k + 2) ≤ (k + 1) ^ 6 * 2 := by
        have h4 : (k + 1) * (k + 2) ≤ (k + 1) ^ 2 * 2 := by nlinarith
        exact h4.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num)))
      exact_mod_cast this
    have h5 : ((k : ℝ≥0∞) + 1) ^ 6 * 2 ^ (k + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ (by norm_num))
    have h6 : ((k : ℝ≥0∞) + 1) ^ 6 * 2 ^ (k + 1) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top h2) (ENNReal.pow_ne_top (by norm_num))
    rw [mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff h5 h6]
    calc ((k : ℝ≥0∞) + 1) * ((k : ℝ≥0∞) + 2) ≤ ((k : ℝ≥0∞) + 1) ^ 6 * 2 := h3
      _ = (2⁻¹ : ℝ≥0∞) ^ k * (((k : ℝ≥0∞) + 1) ^ 6 * 2 ^ (k + 1)) := by
        have : (2⁻¹ : ℝ≥0∞) ^ k * 2 ^ k = 1 := by
          rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]
        rw [pow_succ]
        calc ((k : ℝ≥0∞) + 1) ^ 6 * 2 = 1 * (((k : ℝ≥0∞) + 1) ^ 6 * 2) := (one_mul _).symm
          _ = _ := by rw [← this]; ring
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [ENNReal.tsum_geometric]
  norm_num

variable {M μ : List α → ℝ≥0∞} {ω : ℕ → α} {ν η : ℕ → List α → ℝ≥0∞}

/-- **Convergence in ratio for `W`.** For every computable measure `μ` and every `μ`-Martin-Löf
random sequence `ω`, `W(ω_t | ω_{<t}) / μ(ω_t | ω_{<t}) → 1`. -/
theorem W_ratio (hM : IsUniversal M) (hν : IsEnumeration ν) (hη : IsQuasi ν η)
    (hμ : IsMeasure μ) (eμ : Enumerable μ) (hω : IsRandom M μ ω) :
    Tendsto (fun t => pred (W η) ω t / pred μ ω t) atTop (𝓝 1) := by
  obtain ⟨k₀, hk₀⟩ := hν.complete μ hμ.semimeasure eμ
  refine ratio_of_mixture hM hμ eμ hω hν.semimeasure hν.enumerable hη.le (fun k => ?_)
    eps_summable (k₀ := k₀) ?_ (eps_ne_zero k₀)
  · by_cases h : IsMeasure (ν k)
    · left
      rw [hη.eq_of_measure k h]
      exact ⟨h, (hν.enumerable.lsc.comp (Computable.pair (Computable.const k) Computable.id)).enumerable⟩
    · exact Or.inr (hη.zero_on_long k h)
  · rw [hη.eq_of_measure k₀ (hk₀ ▸ hμ), hk₀]

open Classical in
omit [DecidableEq α] [Primcodable α] in
lemma D_eq_W (ν : ℕ → List α → ℝ≥0∞) :
    D ν = W fun k x => if IsMeasure (ν k) then ν k x else 0 := by
  funext x
  refine tsum_congr fun k => ?_
  by_cases h : IsMeasure (ν k) <;> simp [h]

/-- **Convergence in ratio for `D`.** For every computable measure `μ` and every `μ`-Martin-Löf
random sequence `ω`, `D(ω_t | ω_{<t}) / μ(ω_t | ω_{<t}) → 1`. -/
theorem D_ratio (hM : IsUniversal M) (hν : IsEnumeration ν)
    (hμ : IsMeasure μ) (eμ : Enumerable μ) (hω : IsRandom M μ ω) :
    Tendsto (fun t => pred (D ν) ω t / pred μ ω t) atTop (𝓝 1) := by
  classical
  rw [D_eq_W]
  refine W_ratio hM hν ⟨fun k x => ?_, fun k h => ?_, fun k h => ?_⟩ hμ eμ hω
  · by_cases h : IsMeasure (ν k) <;> simp [h]
  · funext x; simp [h]
  · exact ⟨0, fun x _ => by simp [h]⟩

/-- **Convergence in ratio for `D̂`.** -/
theorem Dhat_ratio (hM : IsUniversal M) (hν : IsEnumeration ν)
    (hμ : IsMeasure μ) (eμ : Enumerable μ) (hω : IsRandom M μ ω) :
    Tendsto (fun t => pred (Dhat ν) ω t / pred μ ω t) atTop (𝓝 1) := by
  obtain ⟨k₀, hk₀⟩ := hν.complete μ hμ.semimeasure eμ
  have h0 : D ν [] ≠ 0 := by
    intro h
    have h1 : eps k₀ * ν k₀ [] ≤ D ν [] := by
      refine le_trans (le_of_eq ?_) (le_tsum _ k₀)
      rw [ite_eq_left (hk₀ ▸ hμ : IsMeasure (ν k₀))]
    rw [h, hk₀, hμ.root, mul_one] at h1
    exact eps_ne_zero k₀ (le_antisymm h1 zero_le)
  have ht : D ν [] ≠ ∞ := by
    refine ne_top_of_le_ne_top eps_summable (tsum_le_tsum fun k => ?_)
    by_cases h : IsMeasure (ν k)
    · simp only [h, ite_true, h.root, mul_one]
      refine le_mul_of_one_le_right zero_le ?_
      rw [ENNReal.one_le_inv]
      exact (le_tsum wt k).trans tsum_wt
    · simp [h]
  have : pred (Dhat ν) ω = pred (D ν) ω := by
    funext t
    unfold pred Dhat
    simp only [div_eq_mul_inv]
    exact ENNReal.mul_div_mul_right _ _ (ENNReal.inv_ne_zero.2 ht) (ENNReal.inv_ne_top.2 h0)
  rw [this]
  exact D_ratio hM hν hμ eμ hω

/-- The hypotheses are satisfiable: an effective enumeration of all enumerable semimeasures, a
universal enumerable semimeasure and, for every measure, a random sequence exist. -/
theorem nonvacuous : IsEnumeration (levin (α := α)) ∧ ∃ M : List α → ℝ≥0∞, IsUniversal M ∧
    ∀ μ : List α → ℝ≥0∞, IsMeasure μ → ∃ ω : ℕ → α, IsRandom M μ ω := by
  obtain ⟨M, hM⟩ := exists_universal (α := α)
  exact ⟨exists_enumeration, M, hM, fun μ hμ => exists_random hM hμ⟩

end Answer

end MLRatio
