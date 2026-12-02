import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# FORM-21131: three open problems from Q. Huang, "Two open problems of Day and Wong on left thick subsets
and left amenability", J. Math. Anal. Appl. 452 (2017) 1291-1297, Section 4

* `question1` : TLL and TLT subsets can be distinguished, already in a commutative monoid (hence TLA).
* `question2` : property (α) and TLA do not imply U-TLA, already for a cancellative commutative semigroup.
* `question3` : a nonzero `μ` with `s ↦ δ_s * μ` norm continuous does not force `L_n(S) ≠ {0}`.

Here `S` is always second countable, so `P(S)` is the set of all Borel probability measures and the
multiplication is even jointly continuous (the paper asks about separately continuous multiplication).
-/

namespace Huang
open Finset

open Classical in
/-- The inductive heart of the difference cover: pairs `x_g = -λ(g) g`, `x_g + g` over `ZMod p` such that
every sum of `n ≤ k < p` elements, built from at most `s` different `g`, vanishes at some coordinate. -/
theorem pair_core (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p) (s : ℕ) :
    ∃ (T : Type) (_ : Fintype T) (lam : (T → ZMod p) → T → ZMod p),
      ∀ (n : ℕ), 0 < n → n ≤ k → ∀ (g : Fin n → T → ZMod p) (σ : Fin n → ZMod p),
        (univ.image g).card ≤ s → ∃ τ, ∑ i, (σ i - lam (g i) τ) * g i τ = 0 := by
  induction s with
  | zero =>
    refine ⟨PEmpty, inferInstance, fun _ _ => 0, fun n hn _ g _ h => ?_⟩
    have : g ⟨0, hn⟩ ∈ univ.image g := mem_image_of_mem _ (mem_univ _)
    rw [Nat.le_zero, card_eq_zero] at h
    simp [h] at this
  | succ s ih =>
    obtain ⟨T, _, lam, h⟩ := ih
    refine ⟨T ⊕ ((T → ZMod p) → ZMod p), inferInstance,
      fun g => Sum.elim (lam (g ∘ Sum.inl)) (fun φ => φ (g ∘ Sum.inl)), fun n hn hnk g σ hg => ?_⟩
    by_cases hc : (univ.image (fun i => g i ∘ Sum.inl)).card ≤ s
    · obtain ⟨τ, hτ⟩ := h n hn hnk (fun i => g i ∘ Sum.inl) σ hc
      exact ⟨.inl τ, hτ⟩
    have hinj : ∀ i j, g i ∘ Sum.inl = g j ∘ Sum.inl → g i = g j := by
      have e : univ.image (fun i => g i ∘ (Sum.inl : T → T ⊕ ((T → ZMod p) → ZMod p)))
          = (univ.image g).image (fun f => f ∘ Sum.inl) := by rw [image_image]; rfl
      have hcard : ((univ.image g).image (fun f => f ∘ Sum.inl)).card = (univ.image g).card :=
        le_antisymm card_image_le (by rw [← e]; omega)
      have hi := card_image_iff.1 hcard
      intro i j hij
      exact hi (by simp) (by simp) hij
    let φ : (T → ZMod p) → ZMod p := fun m =>
      (∑ i with g i ∘ Sum.inl = m, σ i) / ((univ.filter fun i => g i ∘ Sum.inl = m).card : ZMod p)
    refine ⟨.inr φ, ?_⟩
    change ∑ i, (σ i - φ (g i ∘ Sum.inl)) * g i (.inr φ) = 0
    rw [← Finset.sum_fiberwise univ (fun i => g i ∘ Sum.inl)]
    refine sum_eq_zero fun m _ => ?_
    rcases (univ.filter fun i => g i ∘ Sum.inl = m).eq_empty_or_nonempty with he | ⟨i0, hi0⟩
    · rw [he, sum_empty]
    have hi0' : g i0 ∘ Sum.inl = m := (mem_filter.1 hi0).2
    have key : ∀ i ∈ univ.filter (fun i => g i ∘ Sum.inl = m),
        (σ i - φ (g i ∘ Sum.inl)) * g i (.inr φ) = (σ i - φ m) * g i0 (.inr φ) := by
      intro i hi
      have hi' : g i ∘ Sum.inl = m := (mem_filter.1 hi).2
      rw [hi', hinj i i0 (hi'.trans hi0'.symm)]
    rw [sum_congr rfl key, ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul]
    have hne : ((univ.filter fun i => g i ∘ Sum.inl = m).card : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have h1 := Nat.le_of_dvd (card_pos.2 ⟨i0, hi0⟩) hd
      have h2 : (univ.filter fun i => g i ∘ Sum.inl = m).card ≤ n := by
        simpa using card_le_univ (univ.filter fun i => g i ∘ Sum.inl = m)
      omega
    have : ((univ.filter fun i => g i ∘ Sum.inl = m).card : ZMod p) * φ m
        = ∑ i with g i ∘ Sum.inl = m, σ i := mul_div_cancel₀ _ hne
    rw [this, sub_self, zero_mul]

/-- `nA`: sums of exactly `n` elements of `A`. -/
def Sums {Q : Type*} [AddCommMonoid Q] (A : Set Q) (n : ℕ) : Set Q :=
  {q | ∃ m : Multiset Q, Multiset.card m = n ∧ (∀ a ∈ m, a ∈ A) ∧ m.sum = q}

theorem pow_gap (M d : ℕ) : M ^ (d + 1) + (d + 1) * M ^ d ≤ (M + 1) ^ (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    calc M ^ (d + 1 + 1) + (d + 1 + 1) * M ^ (d + 1)
        ≤ (M ^ (d + 1) + (d + 1) * M ^ d) * (M + 1) := by
          have : 0 ≤ (d + 1) * M ^ d := Nat.zero_le _
          ring_nf; nlinarith [Nat.zero_le (d * M ^ d), Nat.zero_le (M ^ d)]
      _ ≤ (M + 1) ^ (d + 1) * (M + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

/-- A finite abelian group with a difference cover `A` (`A - A` is everything) such that the union of
the `n`-fold sumsets `nA`, `1 ≤ n ≤ k`, fills at most one eighth of the group. Haight (Mathematika 20,
1973) proved such a statement for cyclic groups, see Ruzsa, arXiv:1601.04146; the lemma is not claimed
as new, the proof here is self-contained. -/
theorem exists_diff_cover (k : ℕ) : ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Fintype Q) (A : Set Q),
    (∀ q, ∃ a ∈ A, ∃ b ∈ A, a - b = q) ∧
    8 * Set.ncard {q | ∃ n, 1 ≤ n ∧ n ≤ k ∧ q ∈ Sums A n} ≤ Fintype.card Q := by
  classical
  obtain ⟨p, hkp, hp⟩ := Nat.exists_infinite_primes (k + 1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨T, _, lam, h⟩ := pair_core p k (by omega) k
  let A0 : Set (T → ZMod p) := {a | ∃ (g : T → ZMod p) (σ : ZMod p), (σ = 0 ∨ σ = 1) ∧
    a = fun τ => (σ - lam g τ) * g τ}
  have hdiff : ∀ q, ∃ a ∈ A0, ∃ b ∈ A0, a - b = q := fun q =>
    ⟨_, ⟨q, 1, .inr rfl, rfl⟩, _, ⟨q, 0, .inl rfl, rfl⟩, by
      funext τ; simp only [Pi.sub_apply]; ring⟩
  have hmiss : ∀ n, 1 ≤ n → n ≤ k → (1 : T → ZMod p) ∉ Sums A0 n := by
    rintro n h1 hnk ⟨m, hm, hmA, hsum⟩
    induction m using Quotient.inductionOn with | h l =>
    simp only [Multiset.quot_mk_to_coe, Multiset.coe_card, Multiset.mem_coe, Multiset.sum_coe] at hm hmA hsum
    subst hm
    have hc : ∀ i : Fin l.length, ∃ (g : T → ZMod p) (σ : ZMod p),
        l[i.1] = fun τ => (σ - lam g τ) * g τ := fun i => by
      obtain ⟨g, σ, _, e⟩ := hmA _ (List.getElem_mem i.2)
      exact ⟨g, σ, e⟩
    choose g σ hgσ using hc
    obtain ⟨τ, hτ⟩ := h l.length h1 hnk g σ
      ((card_image_le).trans (by simpa using hnk))
    have e1 : (∑ i : Fin l.length, l[i.1]) τ = 1 := by
      rw [Fin.sum_univ_getElem, hsum]; rfl
    rw [Finset.sum_apply] at e1
    have e2 : ∑ i : Fin l.length, l[i.1] τ = 0 := by
      rw [← hτ]; exact Finset.sum_congr rfl fun i _ => by rw [hgσ i]
    exact zero_ne_one (e2.symm.trans e1)
  set N := Fintype.card (T → ZMod p) with hN
  have hNpos : 0 < N := Fintype.card_pos
  let d := 7 * (N - 1) + 1
  refine ⟨Fin d → T → ZMod p, inferInstance, inferInstance, {a | ∀ j, a j ∈ A0}, fun q => ?_, ?_⟩
  · choose a ha b hb hab using fun j => hdiff (q j)
    exact ⟨a, ha, b, hb, funext hab⟩
  · have hsub : {q : Fin d → T → ZMod p | ∃ n, 1 ≤ n ∧ n ≤ k ∧ q ∈ Sums {a | ∀ j, a j ∈ A0} n}
        ⊆ ((Fintype.piFinset fun _ : Fin d => univ.erase (1 : T → ZMod p) :
            Finset (Fin d → T → ZMod p)) : Set (Fin d → T → ZMod p)) := by
      rintro q ⟨n, h1, hnk, m, hm, hmA, rfl⟩
      rw [mem_coe, Fintype.mem_piFinset]
      intro j
      refine mem_erase.2 ⟨fun e => hmiss n h1 hnk ⟨m.map (fun a => a j), by simpa using hm, ?_, ?_⟩,
        mem_univ _⟩
      · intro a ha
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
        exact hmA b hb j
      · rw [← e]
        exact (map_multiset_sum (Pi.evalAddMonoidHom (fun _ : Fin d => T → ZMod p) j) m).symm
    have hle := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Fintype.card_piFinset_const, card_erase_of_mem (mem_univ _),
      card_univ, ← hN] at hle
    have hg := pow_gap (N - 1) (7 * (N - 1))
    rw [Nat.sub_add_cancel hNpos] at hg
    have hcard : Fintype.card (Fin d → T → ZMod p) = N ^ d := by
      rw [Fintype.card_fun, Fintype.card_fin]
    rw [hcard]
    calc 8 * _ ≤ 8 * (N - 1) ^ d := Nat.mul_le_mul_left _ hle
      _ ≤ (N - 1) ^ d + d * (N - 1) ^ (7 * (N - 1)) := by
          have e : (N - 1) ^ d = (N - 1) ^ (7 * (N - 1)) * (N - 1) := pow_succ _ _
          have e2 : d * (N - 1) ^ (7 * (N - 1)) = 7 * ((N - 1) ^ (7 * (N - 1)) * (N - 1))
              + (N - 1) ^ (7 * (N - 1)) := by simp only [d]; ring
          rw [e2, e]; omega
      _ ≤ _ := hg


open MeasureTheory Filter Topology Set
open scoped ENNReal

section Defs
variable {S : Type} [MeasurableSpace S]

/-- Convolution: `∬ f d(ν * μ) = ∬ f(st) dν(s) dμ(t)`. -/
noncomputable def conv [Mul S] (ν μ : Measure S) : Measure S :=
  (ν.prod μ).map fun p => p.1 * p.2

instance [Mul S] (ν μ : Measure S) [IsFiniteMeasure ν] [IsFiniteMeasure μ] :
    IsFiniteMeasure (conv ν μ) := by unfold conv; infer_instance

/-- The total variation norm `‖σ‖ = |σ|(S)` of a signed measure. -/
noncomputable def tvNorm (σ : SignedMeasure S) : ℝ := (σ.totalVariation univ).toReal

/-- `‖μ - ν‖` for finite measures. -/
noncomputable def normDiff (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : ℝ :=
  tvNorm (μ.toSignedMeasure - ν.toSignedMeasure)

variable [TopologicalSpace S]

variable (S) in
/-- `P(S)`: the regular Borel probability measures on `S`. -/
def PS : Type := {μ : Measure S // IsProbabilityMeasure μ ∧ μ.Regular}

instance (μ : PS S) : IsProbabilityMeasure μ.1 := μ.2.1

variable [Mul S]

/-- Topological left lumpy (TLL). -/
def IsTLL (T : Set S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ ν : PS S, ∃ μ : PS S, 1 - ε < (conv ν.1 μ.1).real T

/-- Topological left thick (TLT). -/
def IsTLT (T : Set S) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ K : Set S, IsCompact K →
    ∃ μ : PS S, ∀ ν : PS S, ν.1 Kᶜ = 0 → 1 - ε < (conv ν.1 μ.1).real T

variable (S) in
/-- Topological left amenability, in the form "there is an (LSP) net". -/
def IsTLA : Prop :=
  ∃ (ι : Type) (l : Filter ι) (_ : l.NeBot) (m : ι → PS S),
    ∀ ν : PS S, Tendsto (fun i => normDiff (conv ν.1 (m i).1) (m i).1) l (𝓝 0)

variable (S) in
/-- Uniform topological left amenability: "there is an (LSU) net" (form b₂). -/
def IsUTLA : Prop :=
  ∃ (ι : Type) (l : Filter ι) (_ : l.NeBot) (m : ι → PS S),
    ∀ K : Set S, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ s ∈ K, normDiff (conv (Measure.dirac s) (m i).1) (m i).1 < ε

variable (S) in
/-- The other form (b₁) of "there is an (LSU) net". -/
def IsUTLA₁ : Prop :=
  ∃ (ι : Type) (l : Filter ι) (_ : l.NeBot) (m : ι → PS S),
    ∀ K : Set S, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in l, ∀ ν : PS S, ν.1 Kᶜ = 0 → normDiff (conv ν.1 (m i).1) (m i).1 < ε

variable (S) in
/-- Sleijpen's property (α): `(sV)V⁻¹ = {x | xv ∈ sV for some v ∈ V}` is a neighbourhood of `s`
for every `s` and every nonempty open `V`. -/
def PropAlpha : Prop :=
  ∀ (s : S) (V : Set S), IsOpen V → V.Nonempty → {x | ∃ v ∈ V, x * v ∈ (s * ·) '' V} ∈ 𝓝 s

end Defs

section TV
variable {S : Type} [MeasurableSpace S]

/-- Setwise closeness. -/
def Close (ε : ℝ) (μ ν : Measure S) : Prop :=
  ∀ E, MeasurableSet E → |μ.real E - ν.real E| ≤ ε

theorem tvNorm_eq (σ : SignedMeasure S) :
    tvNorm σ = σ.toJordanDecomposition.posPart.real univ
      + σ.toJordanDecomposition.negPart.real univ := by
  rw [tvNorm, SignedMeasure.totalVariation, add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]; rfl

theorem abs_apply_le_tvNorm (σ : SignedMeasure S) {E : Set S} (hE : MeasurableSet E) :
    |σ E| ≤ tvNorm σ := by
  rw [tvNorm_eq, σ.apply_eq_posPart_real_sub_negPart_real hE]
  have a := measureReal_mono (μ := σ.toJordanDecomposition.posPart) (subset_univ E)
  have b := measureReal_mono (μ := σ.toJordanDecomposition.negPart) (subset_univ E)
  have c := measureReal_nonneg (μ := σ.toJordanDecomposition.posPart) (s := E)
  have d := measureReal_nonneg (μ := σ.toJordanDecomposition.negPart) (s := E)
  rw [abs_le]; constructor <;> linarith

theorem tvNorm_le (σ : SignedMeasure S) {ε : ℝ} (h : ∀ E, MeasurableSet E → |σ E| ≤ ε) :
    tvNorm σ ≤ 2 * ε := by
  obtain ⟨i, hi, h1, h2, hp, hn⟩ := σ.toJordanDecomposition_spec
  rw [tvNorm_eq, hp, hn, SignedMeasure.toMeasureOfZeroLE_real_apply _ h1 hi MeasurableSet.univ,
    SignedMeasure.toMeasureOfLEZero_real_apply _ h2 hi.compl MeasurableSet.univ]
  have a := (abs_le.1 (h (i ∩ univ) (hi.inter .univ))).2
  have b := (abs_le.1 (h (iᶜ ∩ univ) (hi.compl.inter .univ))).1
  linarith

theorem normDiff_le {μ ν : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ}
    (h : Close ε μ ν) : normDiff μ ν ≤ 2 * ε :=
  tvNorm_le _ fun E hE => by
    rw [Measure.toSignedMeasure_sub_apply hE]; exact h E hE

theorem close_normDiff (μ ν : Measure S) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Close (normDiff μ ν) μ ν := fun E hE => by
  have := abs_apply_le_tvNorm (μ.toSignedMeasure - ν.toSignedMeasure) hE
  rwa [Measure.toSignedMeasure_sub_apply hE] at this

theorem tvNorm_nonneg (σ : SignedMeasure S) : 0 ≤ tvNorm σ := ENNReal.toReal_nonneg

end TV

section Conv
variable {S : Type} [MeasurableSpace S]

theorem conv_apply [Mul S] [MeasurableMul₂ S] (ν μ : Measure S) [SFinite μ] {E : Set S}
    (hE : MeasurableSet E) : conv ν μ E = ∫⁻ s, μ {t | s * t ∈ E} ∂ν := by
  rw [conv, Measure.map_apply measurable_mul hE, Measure.prod_apply (measurable_mul hE)]; rfl

theorem measurable_slice [Mul S] [MeasurableMul₂ S] (μ : Measure S) [SFinite μ] {E : Set S}
    (hE : MeasurableSet E) : Measurable fun s => μ {t | s * t ∈ E} :=
  measurable_measure_prodMk_left (measurable_mul hE)

theorem conv_dirac [Mul S] [MeasurableMul₂ S] (s : S) (μ : Measure S) [SFinite μ] {E : Set S}
    (hE : MeasurableSet E) : conv (Measure.dirac s) μ E = μ {t | s * t ∈ E} := by
  rw [conv_apply _ _ hE, lintegral_dirac' _ (measurable_slice μ hE)]

instance [Mul S] [MeasurableMul₂ S] (ν μ : Measure S) [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (conv ν μ) := by
  unfold conv; infer_instance

theorem conv_real [Mul S] [MeasurableMul₂ S] (ν μ : Measure S) [IsFiniteMeasure μ] {E : Set S}
    (hE : MeasurableSet E) : (conv ν μ).real E = ∫ s, μ.real {t | s * t ∈ E} ∂ν := by
  rw [measureReal_def, conv_apply _ _ hE]
  exact (integral_toReal (measurable_slice μ hE).aemeasurable
    (ae_of_all _ fun s => measure_lt_top _ _)).symm

theorem integrable_slice [Mul S] [MeasurableMul₂ S] (ν μ : Measure S) [IsFiniteMeasure ν]
    [IsFiniteMeasure μ] {E : Set S} (hE : MeasurableSet E) :
    Integrable (fun s => μ.real {t | s * t ∈ E}) ν :=
  Integrable.of_bound (measurable_slice μ hE).ennreal_toReal.aestronglyMeasurable (μ.real univ)
    (ae_of_all _ fun s => by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_mono (subset_univ _))

theorem Close.conv [Mul S] [MeasurableMul₂ S] (ν : Measure S) [IsProbabilityMeasure ν]
    {μ μ' : Measure S} [IsFiniteMeasure μ] [IsFiniteMeasure μ'] {ε : ℝ} (h : Close ε μ μ') :
    Close ε (Huang.conv ν μ) (Huang.conv ν μ') := fun E hE => by
  rw [conv_real _ _ hE, conv_real _ _ hE,
    ← integral_sub (integrable_slice ν μ hE) (integrable_slice ν μ' hE)]
  have := norm_integral_le_of_norm_le_const (μ := ν) (C := ε)
    (f := fun s => μ.real {t | s * t ∈ E} - μ'.real {t | s * t ∈ E})
    (ae_of_all _ fun s => h _ (measurable_const_mul s hE))
  simpa using this

theorem conv_left_comm [CommSemigroup S] [MeasurableMul₂ S] (a b c : Measure S)
    [IsFiniteMeasure a] [IsFiniteMeasure b] [IsFiniteMeasure c] :
    conv a (conv b c) = conv b (conv a c) := by
  have key : ∀ (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] (E : Set S),
      MeasurableSet E → conv a (conv b c) E = ∫⁻ s, ∫⁻ r, c {t | s * (r * t) ∈ E} ∂b ∂a := by
    intro a b _ _ E hE
    rw [conv_apply _ _ hE]
    exact lintegral_congr fun s => conv_apply b c (measurable_const_mul s hE)
  refine Measure.ext fun E hE => ?_
  have hm : Measurable (Function.uncurry fun s r => c {t | s * (r * t) ∈ E}) :=
    measurable_measure_prodMk_left
      (((measurable_fst.fst).mul ((measurable_snd.comp measurable_fst).mul measurable_snd)) hE)
  rw [key a b E hE, key b a E hE, lintegral_lintegral_swap hm.aemeasurable]
  simp only [mul_left_comm]

/-- Averages of `μ, ν*μ, …, ν^(n-1)*μ`. -/
noncomputable def avg [Mul S] (ν μ : Measure S) (n : ℕ) : Measure S :=
  (n : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range n, (conv ν)^[i] μ

variable [CommSemigroup S] [MeasurableMul₂ S] (ν μ : Measure S) [IsProbabilityMeasure ν]
  [IsProbabilityMeasure μ]

theorem iter_prob (i : ℕ) : IsProbabilityMeasure ((conv ν)^[i] μ) := by
  induction i with
  | zero => simpa
  | succ i ih => rw [Function.iterate_succ_apply']; infer_instance

theorem avg_real (n : ℕ) (E : Set S) :
    (avg ν μ n).real E = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, ((conv ν)^[i] μ).real E := by
  have := iter_prob ν μ
  rw [avg, measureReal_def, smul_apply, sum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_sum fun i _ => measure_ne_top _ _]
  rfl

theorem avg_prob (n : ℕ) (hn : 0 < n) : IsProbabilityMeasure (avg ν μ n) := by
  have := iter_prob ν μ
  constructor
  rw [avg, smul_apply, sum_apply, smul_eq_mul]
  simp only [measure_univ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact ENNReal.inv_mul_cancel (by simpa using hn.ne') (ENNReal.natCast_ne_top n)

theorem conv_avg_real (ρ : Measure S) [IsProbabilityMeasure ρ] (n : ℕ) (hn : 0 < n) {E : Set S}
    (hE : MeasurableSet E) : (conv ρ (avg ν μ n)).real E
      = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (conv ρ ((conv ν)^[i] μ)).real E := by
  have h1 := iter_prob ν μ
  have h2 := avg_prob ν μ n hn
  rw [conv_real _ _ hE]
  simp only [avg_real]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_slice ρ _ hE]
  simp only [conv_real _ _ hE]

theorem close_avg_self (n : ℕ) (hn : 0 < n) : Close (n : ℝ)⁻¹ (conv ν (avg ν μ n)) (avg ν μ n) := by
  intro E hE
  have h1 := iter_prob ν μ
  rw [conv_avg_real ν μ ν n hn hE, avg_real, ← mul_sub, ← Finset.sum_sub_distrib]
  have : ∀ i, conv ν ((conv ν)^[i] μ) = (conv ν)^[i + 1] μ := fun i =>
    (Function.iterate_succ_apply' _ _ _).symm
  simp only [this]
  rw [Finset.sum_range_sub (fun i => ((conv ν)^[i] μ).real E), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  refine mul_le_of_le_one_right (by positivity) ?_
  have a := measureReal_nonneg (μ := (conv ν)^[n] μ) (s := E)
  have b := measureReal_nonneg (μ := (conv ν)^[0] μ) (s := E)
  have c := measureReal_le_one (μ := (conv ν)^[n] μ) (s := E)
  have d := measureReal_le_one (μ := (conv ν)^[0] μ) (s := E)
  rw [abs_le]; constructor <;> linarith

theorem close_avg_other (ρ : Measure S) [IsProbabilityMeasure ρ] {ε : ℝ}
    (h : Close ε (conv ρ μ) μ) (n : ℕ) (hn : 0 < n) :
    Close ε (conv ρ (avg ν μ n)) (avg ν μ n) := by
  have h1 := iter_prob ν μ
  have h2 : ∀ i, Close ε (conv ρ ((conv ν)^[i] μ)) ((conv ν)^[i] μ) := by
    intro i
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [Function.iterate_succ_apply', conv_left_comm]
      exact Close.conv ν ih
  intro E hE
  rw [conv_avg_real ν μ ρ n hn hE, avg_real, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)]
  have h3 : |∑ i ∈ Finset.range n,
      ((conv ρ ((conv ν)^[i] μ)).real E - ((conv ν)^[i] μ).real E)| ≤ n * ε := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => h2 i E hE).trans ?_
    simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (n * ε) := by gcongr
    _ = ε := by field_simp

end Conv

section TLA
variable {S : Type} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- On these spaces every Borel probability measure is in `P(S)`. -/
def toPS (μ : Measure S) [h : IsProbabilityMeasure μ] : PS S := ⟨μ, h, inferInstance⟩

/-- `δ_s`. -/
noncomputable def dir (s : S) : PS S := toPS (Measure.dirac s)

theorem isUTLA_of_b₁ [Mul S] (h : IsUTLA₁ S) : IsUTLA S := by
  obtain ⟨ι, l, hl, m, hm⟩ := h
  refine ⟨ι, l, hl, m, fun K hK ε hε => (hm K hK ε hε).mono fun i hi s hs => hi (dir s) ?_⟩
  change Measure.dirac s Kᶜ = 0
  rw [Measure.dirac_apply' _ hK.isClosed.measurableSet.compl]
  exact indicator_of_notMem (fun h : s ∈ Kᶜ => h hs) _

theorem exists_close [CommSemigroup S] [ContinuousMul S] [Nonempty S] (F : Finset (PS S)) {ε : ℝ}
    (hε : 0 < ε) : ∃ μ : PS S, ∀ ν ∈ F, Close ε (conv ν.1 μ.1) μ.1 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨dir (Classical.arbitrary S), by simp⟩
  | insert ν F _ ih =>
    obtain ⟨μ, hμ⟩ := ih
    obtain ⟨n, hn⟩ := exists_nat_gt ε⁻¹
    have hn0 : (0 : ℝ) < n := (inv_pos.2 hε).trans hn
    have hn1 : 0 < n := by exact_mod_cast hn0
    have := avg_prob ν.1 μ.1 n hn1
    refine ⟨toPS (avg ν.1 μ.1 n), fun ρ hρ => ?_⟩
    rcases Finset.mem_insert.1 hρ with rfl | hρ
    · exact fun E hE => (close_avg_self ρ.1 μ.1 n hn1 E hE).trans (inv_le_of_inv_le₀ hε hn.le)
    · exact close_avg_other ν.1 μ.1 ρ.1 (hμ ρ hρ) n hn1

/-- Every commutative locally compact (second countable) topological semigroup is TLA. -/
theorem isTLA_of_comm [CommSemigroup S] [ContinuousMul S] [Nonempty S] : IsTLA S := by
  classical
  have h : ∀ i : Finset (PS S) × ℕ, ∃ μ : PS S, ∀ ν ∈ i.1,
      Close ((1 : ℝ) / (i.2 + 1)) (conv ν.1 μ.1) μ.1 := fun i => exists_close i.1 (by positivity)
  choose m hm using h
  refine ⟨Finset (PS S) × ℕ, atTop, inferInstance, m, fun ν => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨({ν}, N), fun i hi => ?_⟩
  have h1 : ν ∈ i.1 := hi.1 (Finset.mem_singleton_self ν)
  have h2 : (1 : ℝ) / (i.2 + 1) ≤ 1 / (N + 1) := by
    have : (N : ℝ) ≤ i.2 := by exact_mod_cast hi.2
    gcongr
  have h3 := normDiff_le (hm i ν h1)
  have h4 : 0 ≤ normDiff (conv ν.1 (m i).1) (m i).1 := tvNorm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h4]
  linarith

end TLA

/-! ## Common tools for the examples -/
section Tools
variable {S : Type} [MeasurableSpace S]

theorem exists_large (ν : Measure S) [IsProbabilityMeasure ν] (E : ℕ → Set S) (hmono : Monotone E)
    (hU : ⋃ n, E n = univ) {ε : ℝ} (hε : 0 < ε) : ∃ n, 1 - ε < ν.real (E n) := by
  have h := tendsto_measure_iUnion_atTop (μ := ν) hmono
  rw [hU, measure_univ] at h
  have h2 := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  rw [ENNReal.toReal_one] at h2
  exact (h2.eventually (lt_mem_nhds (by linarith : 1 - ε < (1 : ℝ)))).exists

theorem conv_dirac_real [Mul S] [MeasurableMul₂ S] (s : S) (μ : Measure S) [SFinite μ] {E : Set S}
    (hE : MeasurableSet E) : (conv (Measure.dirac s) μ).real E = μ.real {t | s * t ∈ E} := by
  rw [measureReal_def, conv_dirac s μ hE]; rfl

theorem isOpen_pred {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology Y]
    {f : X → Y} (hf : Continuous f) (P : Y → Prop) : IsOpen {x | P (f x)} :=
  IsOpen.preimage hf (isOpen_discrete {y : Y | P y})

theorem isClosed_pred {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [DiscreteTopology Y]
    {f : X → Y} (hf : Continuous f) (P : Y → Prop) : IsClosed {x | P (f x)} :=
  IsClosed.preimage hf (isClosed_discrete {y : Y | P y})

end Tools

section Ln
variable {S : Type} [TopologicalSpace S] [MeasurableSpace S] [Mul S]

/-- `s ↦ δ_s * ρ` is continuous from `S` to `M(S)` with the norm topology. -/
def NormCont (ρ : Measure S) [IsFiniteMeasure ρ] : Prop :=
  ∀ s₀, Tendsto (fun s => normDiff (conv (Measure.dirac s) ρ) (conv (Measure.dirac s₀) ρ))
    (𝓝 s₀) (𝓝 0)

variable (S) in
/-- `L_n(S) = {0}`, where `L_n(S) = {μ ∈ M(S) | s ↦ δ_s * |μ| is norm continuous}`: no nonzero
finite positive measure (in particular no `|μ|` with `0 ≠ μ ∈ M(S)`) translates continuously. -/
def LnTrivial : Prop := ∀ (ρ : Measure S) [IsFiniteMeasure ρ], NormCont ρ → ρ = 0

end Ln

theorem Close.symm {S : Type} [MeasurableSpace S] {ε : ℝ} {μ ν : Measure S} (h : Close ε μ ν) :
    Close ε ν μ := fun E hE => by rw [abs_sub_comm]; exact h E hE

theorem Close.trans {S : Type} [MeasurableSpace S] {ε δ : ℝ} {μ ν ρ : Measure S}
    (h : Close ε μ ν) (h' : Close δ ν ρ) : Close (ε + δ) μ ρ := fun E hE =>
  (abs_sub_le _ _ _).trans (add_le_add (h E hE) (h' E hE))

theorem conv_comm {S : Type} [MeasurableSpace S] [CommSemigroup S] [MeasurableMul₂ S]
    (a b : Measure S) [IsFiniteMeasure a] [IsFiniteMeasure b] : conv a b = conv b a := by
  rw [conv, conv, ← Measure.prod_swap, Measure.map_map measurable_mul measurable_swap]
  congr 1
  funext p
  exact mul_comm _ _

/-- A nonzero measure with norm continuous translates gives almost invariant measures, uniformly
on compact sets (Day 1982, for commutative `S`). -/
theorem exists_unif_of_normCont {S : Type} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S] [CommSemigroup S]
    [ContinuousMul S] [Nonempty S] (ρ : Measure S) [IsFiniteMeasure ρ] (hρ : ρ ≠ 0)
    (hc : NormCont ρ) {K : Set S} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : PS S, ∀ s ∈ K, Close (ε + ε + ε) (conv (Measure.dirac s) μ.1) μ.1 := by
  classical
  have hne : NeZero ρ := ⟨hρ⟩
  have hpos : 0 < ρ.real univ := measureReal_univ_pos
  let ρ' : Measure S := (ρ univ)⁻¹ • ρ
  have hρ' : IsProbabilityMeasure ρ' := isProbabilityMeasureSMul
  have hcl : ∀ s x, normDiff (conv (Measure.dirac s) ρ) (conv (Measure.dirac x) ρ) < ε * ρ.real univ →
      Close ε (conv (Measure.dirac s) ρ') (conv (Measure.dirac x) ρ') := by
    intro s x h E hE
    have h1 := (close_normDiff (conv (Measure.dirac s) ρ) (conv (Measure.dirac x) ρ) E hE).trans h.le
    rw [conv_dirac_real _ _ hE, conv_dirac_real _ _ hE] at h1 ⊢
    rw [measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply, ← mul_sub, abs_mul,
      ENNReal.toReal_inv, abs_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)]
    change (ρ.real univ)⁻¹ * _ ≤ ε
    rw [inv_mul_le_iff₀ hpos, mul_comm]
    exact h1
  have hU : ∀ x ∈ K, {s | normDiff (conv (Measure.dirac s) ρ) (conv (Measure.dirac x) ρ)
      < ε * ρ.real univ} ∈ 𝓝 x := fun x _ =>
    (hc x).eventually (gt_mem_nhds (mul_pos hε hpos))
  obtain ⟨t, _, htK⟩ := hK.elim_nhds_subcover _ hU
  obtain ⟨μ, hμ⟩ := exists_close
    (insert (toPS ρ') (t.image fun x => toPS (conv (Measure.dirac x) ρ'))) hε
  refine ⟨toPS (conv ρ' μ.1), fun s hs => ?_⟩
  obtain ⟨x, hx, hsx⟩ := mem_iUnion₂.1 (htK hs)
  have h1 : Close ε (conv ρ' μ.1) μ.1 := hμ (toPS ρ') (Finset.mem_insert_self _ _)
  have h2 : Close ε (conv (conv (Measure.dirac x) ρ') μ.1) μ.1 :=
    hμ (toPS (conv (Measure.dirac x) ρ')) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  have h3 := Close.conv μ.1 (hcl s x hsx)
  rw [conv_comm μ.1 (conv (Measure.dirac x) ρ')] at h3
  have e : conv (Measure.dirac s) (conv ρ' μ.1) = conv μ.1 (conv (Measure.dirac s) ρ') := by
    rw [conv_comm ρ' μ.1, conv_left_comm]
  change Close _ (conv (Measure.dirac s) (conv ρ' μ.1)) (conv ρ' μ.1)
  rw [e]
  exact (h3.trans h2).trans h1.symm

/-! ## Question 1: a commutative (hence TLA) monoid with a TLL set that is not TLT -/
section Q1

/-- Pairs `(F, n)` where `F ⊆ ℕ` has at most `n` elements; `F` is given by its indicator. -/
def Small : Type :=
  {p : (ℕ → Bool) × ℕ // ∀ E : Finset ℕ, (∀ i ∈ E, p.1 i = true) → E.card ≤ p.2}

namespace Small

instance : TopologicalSpace Small := instTopologicalSpaceSubtype

theorem isClosed_range :
    IsClosed {p : (ℕ → Bool) × ℕ | ∀ E : Finset ℕ, (∀ i ∈ E, p.1 i = true) → E.card ≤ p.2} := by
  simp only [ofPred_forall]
  refine isClosed_iInter fun E => isClosed_imp ?_ ?_
  · simp only [ofPred_forall]
    exact isOpen_biInter_finset fun i _ =>
      isOpen_pred (f := fun p : (ℕ → Bool) × ℕ => p.1 i)
        ((continuous_apply i).comp continuous_fst) (fun b => b = true)
  · exact isClosed_pred continuous_snd (fun n => E.card ≤ n)

theorem isClosedEmbedding_val :
    IsClosedEmbedding (Subtype.val : Small → (ℕ → Bool) × ℕ) :=
  isClosed_range.isClosedEmbedding_subtypeVal

instance : T2Space Small := inferInstanceAs (T2Space {p : (ℕ → Bool) × ℕ // _})
instance : SecondCountableTopology Small :=
  isClosedEmbedding_val.isInducing.secondCountableTopology
instance : LocallyCompactSpace Small := isClosedEmbedding_val.locallyCompactSpace
instance : MeasurableSpace Small := borel _
instance : BorelSpace Small := ⟨rfl⟩

/-- `(F, n)(G, m) = (F ∪ G, n + m)`. -/
instance : Mul Small := ⟨fun p q => ⟨(fun i => p.1.1 i || q.1.1 i, p.1.2 + q.1.2), by
  intro E hE
  classical
  have hsub : E ⊆ E.filter (fun i => p.1.1 i = true) ∪ E.filter (fun i => q.1.1 i = true) := by
    intro i hi
    have := hE i hi
    simp only [Bool.or_eq_true] at this
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  have h1 := p.2 (E.filter fun i => p.1.1 i = true) fun i hi => (Finset.mem_filter.1 hi).2
  have h2 := q.2 (E.filter fun i => q.1.1 i = true) fun i hi => (Finset.mem_filter.1 hi).2
  have h3 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  change E.card ≤ p.1.2 + q.1.2
  omega⟩⟩

instance : One Small := ⟨⟨(fun _ => false, 0), by
  intro E hE
  have h0 : E = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by simpa using hE i hi
  rw [h0]; simp⟩⟩

theorem mul_fst (p q : Small) (i : ℕ) : (p * q).1.1 i = (p.1.1 i || q.1.1 i) := rfl
theorem mul_snd (p q : Small) : (p * q).1.2 = p.1.2 + q.1.2 := rfl

instance : CommMonoid Small where
  mul_assoc a b c := Subtype.ext (Prod.ext (funext fun i => Bool.or_assoc _ _ _) (add_assoc _ _ _))
  one_mul a := Subtype.ext (Prod.ext (funext fun i => Bool.false_or _) (zero_add _))
  mul_one a := Subtype.ext (Prod.ext (funext fun i => Bool.or_false _) (add_zero _))
  mul_comm a b := Subtype.ext (Prod.ext (funext fun i => Bool.or_comm _ _) (add_comm _ _))

instance : ContinuousMul Small := ⟨by
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_) ?_) _
  · exact (continuous_of_discreteTopology (f := fun b : Bool × Bool => b.1 || b.2)).comp
      (Continuous.prodMk
        ((continuous_apply i).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
        ((continuous_apply i).comp (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))))
  · exact (continuous_of_discreteTopology (f := fun b : ℕ × ℕ => b.1 + b.2)).comp
      (Continuous.prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
        (continuous_snd.comp (continuous_subtype_val.comp continuous_snd)))⟩

/-- The separating set: `(F, n)` with `F ⊆ {0, …, n}`. -/
def T : Set Small := {p | ∀ i, p.1.1 i = true → i ≤ p.1.2}

theorem isClosed_le (f : Small → ℕ) (hf : Continuous f) :
    IsClosed {p : Small | ∀ i, p.1.1 i = true → i ≤ f p} := by
  simp only [ofPred_forall]
  refine isClosed_iInter fun i => isClosed_imp ?_ ?_
  · exact isOpen_pred (f := fun p : Small => p.1.1 i)
      ((continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)) (fun b => b = true)
  · exact isClosed_pred hf (fun n => i ≤ n)

theorem continuous_size : Continuous fun p : Small => p.1.2 :=
  continuous_snd.comp continuous_subtype_val

theorem isClosed_T : IsClosed T := isClosed_le _ continuous_size

theorem exists_bound (p : Small) : ∃ R, ∀ i, p.1.1 i = true → i ≤ R := by
  by_cases h : {i | p.1.1 i = true}.Infinite
  · obtain ⟨E, hE, hc⟩ := h.exists_subset_card_eq (p.1.2 + 1)
    have := p.2 E fun i hi => hE hi
    omega
  · obtain ⟨R, hR⟩ := (not_infinite.1 h).bddAbove
    exact ⟨R, fun i hi => hR hi⟩

theorem tll_T : IsTLL T := by
  intro ε hε ν
  let E : ℕ → Set Small := fun R => {p | ∀ i, p.1.1 i = true → i ≤ R}
  have hE : ∀ R, MeasurableSet (E R) := fun R => (isClosed_le _ continuous_const).measurableSet
  obtain ⟨R, hR⟩ := exists_large ν.1 E (fun a b hab p hp i hi => (hp i hi).trans hab)
    (eq_univ_of_forall fun p => mem_iUnion.2 (exists_bound p)) hε
  let t : Small := ⟨(fun _ => false, R), fun F hF => by
    have h0 : F = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by simpa using hF i hi
    rw [h0]; simp⟩
  refine ⟨dir t, hR.trans_le ?_⟩
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  rw [conv_apply _ _ isClosed_T.measurableSet, ← lintegral_indicator_one (hE R)]
  refine lintegral_mono fun s => ?_
  by_cases hs : s ∈ E R
  · have hmem : t ∈ {t' | s * t' ∈ T} := by
      intro i hi
      rw [mul_fst] at hi
      rw [mul_snd]
      have : i ≤ R := hs i (by simpa [t] using hi)
      exact this.trans (Nat.le_add_left _ _)
    rw [indicator_of_mem hs]
    change _ ≤ Measure.dirac t {t' | s * t' ∈ T}
    rw [Measure.dirac_apply_of_mem hmem]; rfl
  · rw [indicator_of_notMem hs]; exact bot_le

theorem not_tlt_T : ¬ IsTLT T := by
  intro h
  let K : Set Small := {p | p.1.2 = 1}
  have hKc : IsCompact K := by
    have : IsCompact ((univ : Set (ℕ → Bool)) ×ˢ ({1} : Set ℕ)) :=
      isCompact_univ.prod isCompact_singleton
    have h2 := Small.isClosedEmbedding_val.isCompact_preimage this
    have e : K = (Subtype.val : Small → (ℕ → Bool) × ℕ) ⁻¹' (univ ×ˢ {1}) :=
      Set.ext fun p => ⟨fun h => ⟨mem_univ _, h⟩, fun h => h.2⟩
    rw [e]; exact h2
  obtain ⟨μ, hμ⟩ := h (1 / 2) (by norm_num) K hKc
  let M : ℕ → Set Small := fun N => {p | p.1.2 ≤ N}
  have hM : ∀ N, MeasurableSet (M N) := fun N =>
    (isClosed_pred continuous_size (fun n => n ≤ N)).measurableSet
  obtain ⟨N, hN⟩ := exists_large μ.1 M (fun a b hab p hp => le_trans hp hab)
    (eq_univ_of_forall fun p => mem_iUnion.2 ⟨p.1.2, show p.1.2 ≤ p.1.2 from le_rfl⟩) (ε := 1 / 2) (by norm_num)
  let s : Small := ⟨(fun i => decide (i = N + 2), 1), fun E hE => by
    have : E ⊆ {N + 2} := fun i hi => Finset.mem_singleton.2 (by simpa using hE i hi)
    simpa using Finset.card_le_card this⟩
  have hs : (dir s).1 Kᶜ = 0 := by
    change Measure.dirac s Kᶜ = 0
    rw [Measure.dirac_apply' _ hKc.isClosed.measurableSet.compl]
    have hsK : s ∈ K := (rfl : s.1.2 = 1)
    exact indicator_of_notMem (fun h : s ∈ Kᶜ => h hsK) _
  have h1 := hμ (dir s) hs
  change _ < (conv (Measure.dirac s) μ.1).real T at h1
  rw [conv_dirac_real _ _ isClosed_T.measurableSet] at h1
  have hsub : {t | s * t ∈ T} ⊆ (M N)ᶜ := by
    intro t ht htM
    have h2 := ht (N + 2) (by rw [mul_fst]; simp [s])
    rw [mul_snd] at h2
    have h3 : t.1.2 ≤ N := htM
    have h4 : s.1.2 = 1 := rfl
    omega
  have h2 := measureReal_mono (μ := μ.1) hsub
  rw [probReal_compl_eq_one_sub (hM N)] at h2
  linarith

end Small

/-- **Answer to Question 1** (Huang 2017, Section 4; Huang 2019, Chapter 5; asked by Day 1982, Section 8).
There is a locally compact, second countable, Hausdorff commutative topological monoid, topologically
left amenable, with a closed set that is topological left lumpy but not topological left thick. -/
theorem question1 : ∃ (S : Type) (_ : TopologicalSpace S) (_ : MeasurableSpace S) (_ : CommMonoid S),
    BorelSpace S ∧ T2Space S ∧ LocallyCompactSpace S ∧ SecondCountableTopology S ∧ ContinuousMul S ∧
    IsTLA S ∧ ∃ T : Set S, IsClosed T ∧ IsTLL T ∧ ¬ IsTLT T :=
  ⟨Small, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, isTLA_of_comm, Small.T, Small.isClosed_T, Small.tll_T,
    Small.not_tlt_T⟩

end Q1

/-! ## Question 2: property (α) and TLA do not imply U-TLA -/
section Q2

variable (Q : ℕ → Type) [∀ i, AddCommGroup (Q i)] [∀ i, Fintype (Q i)]
  [∀ i, TopologicalSpace (Q i)] [∀ i, DiscreteTopology (Q i)] (A : ∀ i, Set (Q i))

theorem sums_add {R : Type*} [AddCommMonoid R] {A : Set R} {n m : ℕ} {x y : R} (hx : x ∈ Sums A n)
    (hy : y ∈ Sums A m) : x + y ∈ Sums A (n + m) := by
  obtain ⟨s, hs, hsA, rfl⟩ := hx
  obtain ⟨t, ht, htA, rfl⟩ := hy
  refine ⟨s + t, by rw [Multiset.card_add, hs, ht], fun a ha => ?_, Multiset.sum_add _ _⟩
  exact (Multiset.mem_add.1 ha).elim (hsA a) (htA a)

theorem mem_sums_one {R : Type*} [AddCommMonoid R] {A : Set R} {a : R} (ha : a ∈ A) :
    a ∈ Sums A 1 := ⟨{a}, by simp, by simpa using ha, by simp⟩

theorem sums_nonempty {R : Type*} [AddCommMonoid R] {A : Set R} {a : R} (ha : a ∈ A) (n : ℕ) :
    n • a ∈ Sums A n := ⟨Multiset.replicate n a, by simp,
      fun b hb => by rw [Multiset.eq_of_mem_replicate hb]; exact ha, by simp⟩

/-- `S = {(n, x) : n ≥ 1, x ∈ nC}` where `C = ∏ A i` sits in the compact group `∏ Q i`. -/
def Haight : Type := {p : ℕ × (∀ i, Q i) // 1 ≤ p.1 ∧ ∀ i, p.2 i ∈ Sums (A i) p.1}

namespace Haight
variable {Q A}

instance : TopologicalSpace (Haight Q A) := instTopologicalSpaceSubtype

theorem isClosed_range :
    IsClosed {p : ℕ × (∀ i, Q i) | 1 ≤ p.1 ∧ ∀ i, p.2 i ∈ Sums (A i) p.1} := by
  refine IsClosed.and (isClosed_pred continuous_fst (fun n => 1 ≤ n)) ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_pred
    (Continuous.prodMk continuous_fst ((continuous_apply i).comp continuous_snd) :
      Continuous fun p : ℕ × (∀ i, Q i) => (p.1, p.2 i)) (fun r => r.2 ∈ Sums (A i) r.1)

theorem isClosedEmbedding_val :
    IsClosedEmbedding (Subtype.val : Haight Q A → ℕ × (∀ i, Q i)) :=
  isClosed_range.isClosedEmbedding_subtypeVal

instance : T2Space (Haight Q A) := inferInstanceAs (T2Space {p : ℕ × (∀ i, Q i) // _})
instance : SecondCountableTopology (Haight Q A) :=
  (isClosedEmbedding_val (Q := Q) (A := A)).isInducing.secondCountableTopology
instance : LocallyCompactSpace (Haight Q A) := isClosedEmbedding_val.locallyCompactSpace
instance : MeasurableSpace (Haight Q A) := borel _
instance : BorelSpace (Haight Q A) := ⟨rfl⟩

instance : Mul (Haight Q A) := ⟨fun p q => ⟨(p.1.1 + q.1.1, p.1.2 + q.1.2),
  p.2.1.trans (Nat.le_add_right _ _), fun i => sums_add (p.2.2 i) (q.2.2 i)⟩⟩

theorem mul_fst (p q : Haight Q A) : (p * q).1.1 = p.1.1 + q.1.1 := rfl
theorem mul_snd (p q : Haight Q A) (i : ℕ) : (p * q).1.2 i = p.1.2 i + q.1.2 i := rfl

instance : CommSemigroup (Haight Q A) where
  mul_assoc a b c := Subtype.ext (Prod.ext (add_assoc _ _ _) (add_assoc _ _ _))
  mul_comm a b := Subtype.ext (Prod.ext (add_comm _ _) (add_comm _ _))

theorem mul_left_inj' (a b c : Haight Q A) (h : a * b = a * c) : b = c := by
  have h1 := congrArg (fun p => p.1.1) h
  have h2 := congrArg (fun p => p.1.2) h
  exact Subtype.ext (Prod.ext (add_left_cancel h1) (add_left_cancel h2))

instance : ContinuousMul (Haight Q A) := ⟨by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ (continuous_pi fun i => ?_)) _
  · exact (continuous_of_discreteTopology (f := fun b : ℕ × ℕ => b.1 + b.2)).comp
      (Continuous.prodMk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  · exact (continuous_of_discreteTopology (f := fun b : Q i × Q i => b.1 + b.2)).comp
      (Continuous.prodMk
        ((continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
        ((continuous_apply i).comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))⟩

theorem continuous_grade : Continuous fun p : Haight Q A => p.1.1 :=
  continuous_fst.comp continuous_subtype_val

theorem continuous_coord (i : ℕ) : Continuous fun p : Haight Q A => p.1.2 i :=
  (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)

variable (hcov : ∀ i q, ∃ a ∈ A i, ∃ b ∈ A i, a - b = q)
include hcov

theorem exists_mem (i : ℕ) : ∃ a, a ∈ A i := let ⟨a, ha, _⟩ := hcov i 0; ⟨a, ha⟩

theorem nonempty : Nonempty (Haight Q A) := by
  choose a ha using exists_mem hcov
  exact ⟨⟨(1, a), le_rfl, fun i => mem_sums_one (ha i)⟩⟩

theorem propAlpha : PropAlpha (Haight Q A) := by
  classical
  intro s V hV ⟨v, hv⟩
  -- a basic neighbourhood of `v` inside `V`
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
  have hW' : IsOpen {y : ∀ i, Q i | (v.1.1, y) ∈ W} := hW.preimage (Continuous.prodMk_right v.1.1)
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hW' v.1.2 hv
  -- the neighbourhood of `s`
  have hU : {x : Haight Q A | x.1.1 = s.1.1 ∧ ∀ i ∈ I, x.1.2 i = s.1.2 i} ∈ 𝓝 s := by
    refine IsOpen.mem_nhds (IsOpen.and ?_ ?_) ⟨rfl, fun _ _ => rfl⟩
    · exact isOpen_pred continuous_grade (fun n => n = s.1.1)
    · simp only [ofPred_forall]
      exact isOpen_biInter_finset fun i _ => isOpen_pred (continuous_coord i) (fun a => a = s.1.2 i)
  refine mem_of_superset hU ?_
  rintro x ⟨hx1, hx2⟩
  -- choose, coordinate by coordinate, `w i, w' i ∈ mA i` with `x i + w i = s i + w' i`
  have hc : ∀ i, ∃ w w' : Q i, w ∈ Sums (A i) v.1.1 ∧ w' ∈ Sums (A i) v.1.1 ∧
      x.1.2 i + w = s.1.2 i + w' ∧ (i ∈ I → w = v.1.2 i ∧ w' = v.1.2 i) := by
    intro i
    by_cases hi : i ∈ I
    · exact ⟨v.1.2 i, v.1.2 i, v.2.2 i, v.2.2 i, by rw [hx2 i hi], fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := hcov i (x.1.2 i - s.1.2 i)
      have hm : 1 + (v.1.1 - 1) = v.1.1 := Nat.add_sub_cancel' v.2.1
      have key : ∀ c ∈ A i, c + (v.1.1 - 1) • a ∈ Sums (A i) v.1.1 := fun c hc => by
        have := sums_add (mem_sums_one hc) (sums_nonempty ha (v.1.1 - 1))
        rwa [hm] at this
      refine ⟨b + (v.1.1 - 1) • a, a + (v.1.1 - 1) • a, key b hb, key a ha, ?_, fun h => absurd h hi⟩
      rw [eq_add_of_sub_eq hab]
      have : x.1.2 i = s.1.2 i + (a - b) := by rw [hab]; abel
      rw [this]; abel
  choose w w' hw hw' hww hI using hc
  have hmem : ∀ z : ∀ i, Q i, (∀ i ∈ I, z i = v.1.2 i) → (v.1.1, z) ∈ W := fun z hz =>
    hsub fun i hi => by rw [hz i hi]; exact (hu i hi).2
  refine ⟨⟨(v.1.1, w), v.2.1, hw⟩, hmem w fun i hi => (hI i hi).1,
    ⟨(v.1.1, w'), v.2.1, hw'⟩, hmem w' fun i hi => (hI i hi).2, ?_⟩
  refine Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
  · change s.1.1 + v.1.1 = x.1.1 + v.1.1
    rw [hx1]
  · exact (hww i).symm

omit hcov in
/-- The compact set `K = C` of elements of grade one. -/
theorem isCompact_gradeOne : IsCompact {p : Haight Q A | p.1.1 = 1} := by
  have : IsCompact (({1} : Set ℕ) ×ˢ (univ : Set (∀ i, Q i))) :=
    isCompact_singleton.prod isCompact_univ
  have h2 := (isClosedEmbedding_val (Q := Q) (A := A)).isCompact_preimage this
  have e : {p : Haight Q A | p.1.1 = 1}
      = (Subtype.val : Haight Q A → ℕ × (∀ i, Q i)) ⁻¹' ({1} ×ˢ Set.univ) :=
    Set.ext fun p => ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  rw [e]; exact h2

/-- No probability measure on `S` is 1/8-invariant under all of `K = C`. -/
theorem not_close (hsmall : ∀ i, 8 * Set.ncard {q | ∃ n, 1 ≤ n ∧ n ≤ i ∧ q ∈ Sums (A i) n}
      ≤ Fintype.card (Q i)) (μ : PS (Haight Q A)) :
    ∃ s : Haight Q A, s.1.1 = 1 ∧ ¬ Close (1 / 8) (conv (Measure.dirac s) μ.1) μ.1 := by
  classical
  by_contra hcon
  push Not at hcon
  choose a0 ha0 using exists_mem hcov
  let M : ℕ → Set (Haight Q A) := fun N => {p | p.1.1 ≤ N}
  obtain ⟨N, hN⟩ := exists_large μ.1 M (fun a b hab p hp => le_trans hp hab)
    (eq_univ_of_forall fun p => mem_iUnion.2 ⟨p.1.1, show p.1.1 ≤ p.1.1 from le_rfl⟩) (ε := 1 / 8) (by norm_num)
  set B : Set (Q N) := {q | ∃ n, 1 ≤ n ∧ n ≤ N ∧ q ∈ Sums (A N) n} with hB
  let E : Set (Q N) → Set (Haight Q A) := fun D => {p | p.1.2 N ∈ D}
  have hE : ∀ D, MeasurableSet (E D) := fun D =>
    (isClosed_pred (continuous_coord N) (fun q => q ∈ D)).measurableSet
  -- invariance of the `N`-th marginal
  have hinv : ∀ a ∈ A N, ∀ D : Set (Q N),
      |μ.1.real (E {q | a + q ∈ D}) - μ.1.real (E D)| ≤ 1 / 8 := by
    intro a ha D
    have hup : ∀ i, Function.update a0 N a i ∈ A i := by
      intro i
      by_cases h : i = N
      · subst h; simpa using ha
      · rw [Function.update_of_ne h]; exact ha0 i
    let s : Haight Q A := ⟨(1, Function.update a0 N a), le_rfl, fun i => mem_sums_one (hup i)⟩
    have h := hcon s rfl (E D) (hE D)
    rw [conv_dirac_real _ _ (hE D)] at h
    have e : {t : Haight Q A | s * t ∈ E D} = E {q | a + q ∈ D} := by
      ext t
      change (s * t).1.2 N ∈ D ↔ a + t.1.2 N ∈ D
      rw [mul_snd]
      simp [s]
    rwa [e] at h
  have hB1 : 7 / 8 < μ.1.real (E B) := by
    refine lt_of_lt_of_le (by linarith) (measureReal_mono (μ := μ.1) (s₁ := M N) ?_)
    exact fun p hp => ⟨p.1.1, p.2.1, hp, p.2.2 N⟩
  have hr : ∀ r : Q N, 5 / 8 ≤ μ.1.real (E {q | q + r ∈ B}) := by
    intro r
    obtain ⟨a, ha, b, hb, rfl⟩ := hcov N r
    have h1 := hinv a ha {q | q - b ∈ B}
    have h2 := hinv b hb {q | q - b ∈ B}
    have e1 : {q | a + q ∈ {q | q - b ∈ B}} = {q | q + (a - b) ∈ B} := by
      ext q; simp only [mem_setOf_eq]; rw [show a + q - b = q + (a - b) by abel]
    have e2 : {q | b + q ∈ {q | q - b ∈ B}} = B := by
      ext q; simp only [mem_setOf_eq]; rw [add_sub_cancel_left]
    rw [e1] at h1
    rw [e2] at h2
    rw [abs_le] at h1 h2
    linarith [h1.1, h1.2, h2.1, h2.2]
  -- averaging over all translates
  have hsum : ∑ r : Q N, μ.1 (E {q | q + r ∈ B}) = (B.ncard : ℝ≥0∞) := by
    have h1 : ∀ r : Q N, μ.1 (E {q | q + r ∈ B})
        = ∫⁻ p, B.indicator (1 : Q N → ℝ≥0∞) (p.1.2 N + r) ∂μ.1 := by
      intro r
      rw [← lintegral_indicator_one (hE _)]
      rfl
    have hmeas : ∀ r : Q N, Measurable fun p : Haight Q A =>
        B.indicator (1 : Q N → ℝ≥0∞) (p.1.2 N + r) := fun r =>
      ((continuous_of_discreteTopology
        (f := fun q : Q N => B.indicator (1 : Q N → ℝ≥0∞) (q + r))).comp
          (continuous_coord N)).measurable
    have h2 : ∀ p : Haight Q A, ∑ r : Q N, B.indicator (1 : Q N → ℝ≥0∞) (p.1.2 N + r)
        = (B.ncard : ℝ≥0∞) := by
      intro p
      refine (Equiv.sum_comp (Equiv.addLeft (p.1.2 N)) (B.indicator (1 : Q N → ℝ≥0∞))).trans ?_
      simp only [indicator_apply, Pi.one_apply, Finset.sum_boole]
      rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
      simp [Fintype.card_subtype]
    rw [Finset.sum_congr rfl fun r _ => h1 r, ← lintegral_finsetSum _ fun r _ => hmeas r]
    simp only [h2, lintegral_const, measure_univ, mul_one]
  have hsum' : ∑ r : Q N, μ.1.real (E {q | q + r ∈ B}) = (B.ncard : ℝ) := by
    have := congrArg ENNReal.toReal hsum
    rwa [ENNReal.toReal_sum fun r _ => measure_ne_top _ _, ENNReal.toReal_natCast] at this
  have h3 : (Fintype.card (Q N) : ℝ) * (5 / 8) ≤ B.ncard := by
    rw [← hsum']
    simpa using Finset.card_nsmul_le_sum Finset.univ
      (fun r => μ.1.real (E {q | q + r ∈ B})) (5 / 8) fun r _ => hr r
  have h4 : (8 : ℝ) * B.ncard ≤ Fintype.card (Q N) := by exact_mod_cast hsmall N
  have h5 : (0 : ℝ) < Fintype.card (Q N) := by exact_mod_cast Fintype.card_pos
  linarith

theorem not_utla (hsmall : ∀ i, 8 * Set.ncard {q | ∃ n, 1 ≤ n ∧ n ≤ i ∧ q ∈ Sums (A i) n}
      ≤ Fintype.card (Q i)) : ¬ IsUTLA (Haight Q A) := by
  rintro ⟨ι, l, _, m, h⟩
  obtain ⟨i, hi⟩ := (h _ isCompact_gradeOne (1 / 8) (by norm_num)).exists
  obtain ⟨s, hs, hn⟩ := not_close hcov hsmall (m i)
  exact hn fun E hE => (close_normDiff _ _ E hE).trans (hi s hs).le

theorem lnTrivial (hsmall : ∀ i, 8 * Set.ncard {q | ∃ n, 1 ≤ n ∧ n ≤ i ∧ q ∈ Sums (A i) n}
      ≤ Fintype.card (Q i)) : LnTrivial (Haight Q A) := by
  intro ρ _ hc
  by_contra hρ
  have hne : Nonempty (Haight Q A) := nonempty hcov
  obtain ⟨μ, hμ⟩ := exists_unif_of_normCont ρ hρ hc isCompact_gradeOne
    (show (0 : ℝ) < 1 / 24 by norm_num)
  obtain ⟨s, hs, hn⟩ := not_close hcov hsmall μ
  exact hn fun E hE => (hμ s hs E hE).trans (by norm_num)

end Haight

/-- **Answer to Question 2** (Huang 2017, Section 4): no. There is a locally compact, second countable,
Hausdorff, cancellative commutative topological semigroup with property (α) which is topologically
left amenable but not uniformly topologically left amenable. Moreover `L_n(S) = {0}`. -/
theorem question2 : ∃ (S : Type) (_ : TopologicalSpace S) (_ : MeasurableSpace S)
    (_ : CommSemigroup S), BorelSpace S ∧ T2Space S ∧ LocallyCompactSpace S ∧
    SecondCountableTopology S ∧ ContinuousMul S ∧ (∀ a b c : S, a * b = a * c → b = c) ∧
    PropAlpha S ∧ IsTLA S ∧ ¬ IsUTLA S ∧ ¬ IsUTLA₁ S ∧
    LnTrivial S := by
  choose Q hgrp hfin A hcov hsmall using exists_diff_cover
  let top : ∀ i, TopologicalSpace (Q i) := fun i => ⊥
  have disc : ∀ i, DiscreteTopology (Q i) := fun i => ⟨rfl⟩
  have hne : Nonempty (Haight Q A) := Haight.nonempty hcov
  exact ⟨Haight Q A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, Haight.mul_left_inj', Haight.propAlpha hcov,
    isTLA_of_comm, Haight.not_utla hcov hsmall,
    fun h => Haight.not_utla hcov hsmall (isUTLA_of_b₁ h), Haight.lnTrivial hcov hsmall⟩

end Q2

/-! ## Question 3: a nonzero `μ` with `s ↦ δ_s * μ` continuous does not force `L_n(S) ≠ {0}` -/
section Q3

/-- The translate `δ_s * σ` of a signed measure: `(δ_s * σ)(E) = σ(s⁻¹E)`. -/
noncomputable def transl {S : Type} [MeasurableSpace S] [Mul S] (s : S) (σ : SignedMeasure S) :
    SignedMeasure S := σ.map (s * ·)

/-- Addition on `{0,1,2}` cut off at `2`. -/
def add3 (a b : Fin 3) : Fin 3 := ⟨min (a.1 + b.1) 2, by omega⟩

theorem add3_assoc : ∀ a b c, add3 (add3 a b) c = add3 a (add3 b c) := by decide
theorem add3_comm : ∀ a b, add3 a b = add3 b a := by decide
theorem add3_zero : ∀ a, add3 0 a = a := by decide
theorem add3_eq_zero : ∀ a b, add3 a b = 0 → a = 0 ∧ b = 0 := by decide
theorem add3_one_two : ∀ a, a ≠ 0 → add3 a 1 = add3 a 2 := by decide
theorem add3_two : ∀ a, add3 2 a = 2 := by decide

/-- Two copies (second coordinate `1`, `2`) of `[0,∞)` and an isolated identity `(0, 0)`. -/
def Dbl : Type := {p : NNReal × Fin 3 // p.2 = 0 → p.1 = 0}

namespace Dbl

instance : TopologicalSpace Dbl := instTopologicalSpaceSubtype

theorem isClosedEmbedding_val : IsClosedEmbedding (Subtype.val : Dbl → NNReal × Fin 3) := by
  have h : IsClosed {p : NNReal × Fin 3 | p.2 = 0 → p.1 = 0} :=
    isClosed_imp (isOpen_pred continuous_snd (fun k => k = 0))
      (isClosed_eq continuous_fst continuous_const)
  exact h.isClosedEmbedding_subtypeVal

instance : T2Space Dbl := inferInstanceAs (T2Space {p : NNReal × Fin 3 // _})
instance : SecondCountableTopology Dbl := isClosedEmbedding_val.isInducing.secondCountableTopology
instance : LocallyCompactSpace Dbl := isClosedEmbedding_val.locallyCompactSpace
instance : MeasurableSpace Dbl := borel _
instance : BorelSpace Dbl := ⟨rfl⟩

/-- `(x, a)(y, b) = (max x y, min (a + b) 2)`. -/
instance : Mul Dbl := ⟨fun p q => ⟨(max p.1.1 q.1.1, add3 p.1.2 q.1.2), fun h => by
  have h2 := add3_eq_zero _ _ h
  change max p.1.1 q.1.1 = 0
  rw [p.2 h2.1, q.2 h2.2, max_self]⟩⟩

instance : One Dbl := ⟨⟨(0, 0), fun _ => rfl⟩⟩

instance : CommMonoid Dbl where
  mul_assoc _ _ _ := Subtype.ext (Prod.ext (max_assoc _ _ _) (add3_assoc _ _ _))
  one_mul _ := Subtype.ext (Prod.ext (max_eq_right bot_le) (add3_zero _))
  mul_one _ := Subtype.ext (Prod.ext (max_eq_left bot_le) ((add3_comm _ _).trans (add3_zero _)))
  mul_comm _ _ := Subtype.ext (Prod.ext (max_comm _ _) (add3_comm _ _))

theorem continuous_re : Continuous fun p : Dbl => p.1.1 := continuous_fst.comp continuous_subtype_val
theorem continuous_kind : Continuous fun p : Dbl => p.1.2 :=
  continuous_snd.comp continuous_subtype_val

instance : ContinuousMul Dbl := ⟨by
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact (continuous_re.comp continuous_fst).max (continuous_re.comp continuous_snd)
  · exact (continuous_of_discreteTopology (f := fun b : Fin 3 × Fin 3 => add3 b.1 b.2)).comp
      (Continuous.prodMk (continuous_kind.comp continuous_fst) (continuous_kind.comp continuous_snd))⟩

/-- The point `(x, 2)`. -/
def pt (x : NNReal) : Dbl := ⟨(x, 2), fun h => absurd (show (2 : Fin 3) = 0 from h) (by decide)⟩

theorem continuous_pt : Continuous pt :=
  Continuous.subtype_mk (Continuous.prodMk continuous_id continuous_const) _

theorem lnTrivial : LnTrivial Dbl := by
  intro ρ _ hc
  let B : ℕ → Set Dbl := fun n => {t | t.1.1 ≤ n}
  have hB : ∀ n, ρ (B n) = 0 := by
    intro n
    have hsing : MeasurableSet ({pt n} : Set Dbl) := (isClosed_singleton).measurableSet
    have hlim : Tendsto (fun k : ℕ => pt ((n : NNReal) + 1 / ((k : NNReal) + 1))) atTop (𝓝 (pt n)) := by
      refine (continuous_pt.tendsto _).comp ?_
      have := tendsto_const_nhds (x := (n : NNReal)) (f := (atTop : Filter ℕ))
      simpa using this.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := NNReal))
    have h0 := (hc (pt n)).comp hlim
    have hle : ∀ k : ℕ, ρ.real (B n) ≤ normDiff
        (conv (Measure.dirac (pt ((n : NNReal) + 1 / ((k : NNReal) + 1)))) ρ)
        (conv (Measure.dirac (pt n)) ρ) := by
      intro k
      have h1 := close_normDiff (conv (Measure.dirac (pt ((n : NNReal) + 1 / ((k : NNReal) + 1)))) ρ)
        (conv (Measure.dirac (pt n)) ρ) {pt n} hsing
      rw [conv_dirac_real _ _ hsing, conv_dirac_real _ _ hsing] at h1
      have e1 : {t : Dbl | pt ((n : NNReal) + 1 / ((k : NNReal) + 1)) * t ∈ ({pt n} : Set Dbl)} = ∅ := by
        refine eq_empty_of_forall_notMem fun t ht => ?_
        have h2 : max ((n : NNReal) + 1 / ((k : NNReal) + 1)) t.1.1 = n :=
          congrArg (fun p : Dbl => p.1.1) (mem_singleton_iff.1 ht)
        have h3 : (n : NNReal) + 1 / ((k : NNReal) + 1) ≤ n := (le_max_left _ _).trans h2.le
        have h4 : (0 : NNReal) < 1 / ((k : NNReal) + 1) := by positivity
        exact absurd h3 (not_le.2 (lt_add_of_pos_right _ h4))
      have e2 : {t : Dbl | pt n * t ∈ ({pt n} : Set Dbl)} = B n := by
        refine Set.ext fun t => ⟨fun ht => ?_, fun ht => ?_⟩
        · have h2 : max (n : NNReal) t.1.1 = n :=
            congrArg (fun p : Dbl => p.1.1) (mem_singleton_iff.1 ht)
          exact (le_max_right _ _).trans h2.le
        · refine mem_singleton_iff.2 (Subtype.ext (Prod.ext ?_ (add3_two _)))
          exact max_eq_left ht
      rw [e1, e2, measureReal_empty, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg] at h1
      exact h1
    have h5 : ρ.real (B n) ≤ 0 := ge_of_tendsto' h0 hle
    have h6 : ρ.real (B n) = 0 := le_antisymm h5 measureReal_nonneg
    exact (measureReal_eq_zero_iff).1 h6
  have hU : (⋃ n, B n) = univ := eq_univ_of_forall fun t => by
    obtain ⟨n, hn⟩ := exists_nat_ge t.1.1
    exact mem_iUnion.2 ⟨n, hn⟩
  rw [← Measure.measure_univ_eq_zero, ← hU]
  exact measure_iUnion_null hB

/-- The two copies of the point `0`. -/
def a : Dbl := ⟨(0, 1), fun h => absurd h (by decide)⟩
def b : Dbl := ⟨(0, 2), fun h => absurd h (by decide)⟩

/-- `σ = δ_a - δ_b`. -/
noncomputable def σ : SignedMeasure Dbl :=
  (Measure.dirac a).toSignedMeasure - (Measure.dirac b).toSignedMeasure

theorem σ_ne : σ ≠ 0 := by
  intro h
  have hm : MeasurableSet ({a} : Set Dbl) := (isClosed_singleton).measurableSet
  have h1 : σ {a} = 0 := by rw [h]; rfl
  have hba : b ∉ ({a} : Set Dbl) := fun hb => by
    have : (2 : Fin 3) = 1 := congrArg (fun p : Dbl => p.1.2) (mem_singleton_iff.1 hb)
    exact absurd this (by decide)
  rw [σ, Measure.toSignedMeasure_sub_apply hm, measureReal_def, measureReal_def,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm, indicator_of_mem (mem_singleton a),
    indicator_of_notMem hba] at h1
  norm_num at h1

theorem transl_σ (s : Dbl) (hs : s.1.2 ≠ 0) : transl s σ = 0 := by
  have hab : s * a = s * b := Subtype.ext (Prod.ext rfl (add3_one_two _ hs))
  refine VectorMeasure.ext fun E hE => ?_
  have hP : MeasurableSet ((s * ·) ⁻¹' E) := measurable_const_mul s hE
  have hiff : a ∈ (s * ·) ⁻¹' E ↔ b ∈ (s * ·) ⁻¹' E := by
    change s * a ∈ E ↔ s * b ∈ E
    rw [hab]
  rw [transl, VectorMeasure.map_apply _ (measurable_const_mul s) hE, σ,
    Measure.toSignedMeasure_sub_apply hP, measureReal_def, measureReal_def,
    Measure.dirac_apply' _ hP, Measure.dirac_apply' _ hP]
  by_cases h : a ∈ (s * ·) ⁻¹' E
  · rw [indicator_of_mem h, indicator_of_mem (hiff.1 h)]; exact sub_self _
  · rw [indicator_of_notMem h, indicator_of_notMem fun hb => h (hiff.2 hb)]; exact sub_self _

theorem tvNorm_zero : tvNorm (0 : SignedMeasure Dbl) = 0 := by
  rw [tvNorm, SignedMeasure.totalVariation_zero]; rfl

theorem σ_cont (s₀ : Dbl) :
    Tendsto (fun s => tvNorm (transl s σ - transl s₀ σ)) (𝓝 s₀) (𝓝 0) := by
  refine Tendsto.congr' ?_ tendsto_const_nhds
  by_cases h : s₀.1.2 = 0
  · have hU : {s : Dbl | s.1.2 = 0} ∈ 𝓝 s₀ :=
      (isOpen_pred continuous_kind (fun k => k = 0)).mem_nhds h
    filter_upwards [hU] with s hs
    have hs' : s.1.2 = 0 := hs
    have e : s = s₀ := Subtype.ext (Prod.ext ((s.2 hs').trans (s₀.2 h).symm) (hs'.trans h.symm))
    rw [e, sub_self, tvNorm_zero]
  · have hU : {s : Dbl | s.1.2 ≠ 0} ∈ 𝓝 s₀ :=
      (isOpen_pred continuous_kind (fun k => k ≠ 0)).mem_nhds h
    filter_upwards [hU] with s hs
    rw [transl_σ s hs, transl_σ s₀ h, sub_self, tvNorm_zero]

end Dbl

/-- **Answer to Question 3** (Huang 2017, Section 4): no. There is a locally compact, second countable,
Hausdorff commutative topological monoid `S` with `L_n(S) = {0}` and a nonzero `σ ∈ M(S)` such that
`s ↦ δ_s * σ` is norm continuous. -/
theorem question3 : ∃ (S : Type) (_ : TopologicalSpace S) (_ : MeasurableSpace S) (_ : CommMonoid S),
    BorelSpace S ∧ T2Space S ∧ LocallyCompactSpace S ∧ SecondCountableTopology S ∧ ContinuousMul S ∧
    LnTrivial S ∧ ∃ σ : SignedMeasure S, σ ≠ 0 ∧
      ∀ s₀, Tendsto (fun s => tvNorm (transl s σ - transl s₀ σ)) (𝓝 s₀) (𝓝 0) :=
  ⟨Dbl, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Dbl.lnTrivial, Dbl.σ, Dbl.σ_ne, Dbl.σ_cont⟩

end Q3

/-! ## Sanity checks: none of the definitions is vacuous or always false -/
section Sanity
variable {S : Type} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]

/-- The whole space is TLT. -/
theorem isTLT_univ [Mul S] [ContinuousMul S] [Nonempty S] : IsTLT (univ : Set S) := by
  intro ε hε K _
  refine ⟨dir (Classical.arbitrary S), fun ν _ => ?_⟩
  rw [probReal_univ]
  linarith

/-- The empty set is not TLL. -/
theorem not_isTLL_empty [Mul S] [Nonempty S] : ¬ IsTLL (∅ : Set S) := by
  intro h
  obtain ⟨μ, hμ⟩ := h 1 one_pos (dir (Classical.arbitrary S))
  rw [measureReal_empty] at hμ
  norm_num at hμ

/-- A semigroup with a zero is U-TLA (so `IsUTLA` is not always false). -/
theorem isUTLA_of_zero [Mul S] [ContinuousMul S] (z : S) (hz : ∀ s, s * z = z) : IsUTLA S := by
  refine ⟨Unit, ⊤, inferInstance, fun _ => dir z, fun K _ ε hε => Eventually.of_forall fun _ s _ => ?_⟩
  have h : Close 0 (conv (Measure.dirac s) (dir z).1) (dir z).1 := by
    intro E hE
    rw [conv_dirac_real _ _ hE]
    have hP : MeasurableSet {t | s * t ∈ E} := measurable_const_mul s hE
    change |(Measure.dirac z).real {t | s * t ∈ E} - (Measure.dirac z).real E| ≤ 0
    have e : (Measure.dirac z).real {t | s * t ∈ E} = (Measure.dirac z).real E := by
      rw [measureReal_def, measureReal_def, Measure.dirac_apply' _ hP, Measure.dirac_apply' _ hE]
      by_cases h : z ∈ E
      · have h' : z ∈ {t | s * t ∈ E} := by change s * z ∈ E; rwa [hz s]
        rw [indicator_of_mem h, indicator_of_mem h']
      · have h' : z ∉ {t | s * t ∈ E} := by change s * z ∉ E; rwa [hz s]
        rw [indicator_of_notMem h, indicator_of_notMem h']
    rw [e, sub_self, abs_zero]
  have := normDiff_le h
  linarith

/-- Every topological group has property (α). -/
theorem propAlpha_of_group {G : Type} [TopologicalSpace G] [Group G] [ContinuousMul G] :
    PropAlpha G := by
  intro s V hV ⟨v, hv⟩
  have hc : Continuous fun x : G => s⁻¹ * (x * v) :=
    continuous_const.mul (continuous_id.mul continuous_const)
  have h : (fun x : G => s⁻¹ * (x * v)) ⁻¹' V ∈ 𝓝 s :=
    (hV.preimage hc).mem_nhds (by change s⁻¹ * (s * v) ∈ V; rwa [inv_mul_cancel_left])
  refine mem_of_superset h fun x hx => ⟨v, hv, s⁻¹ * (x * v), hx, ?_⟩
  change s * (s⁻¹ * (x * v)) = x * v
  rw [mul_inv_cancel_left]

/-- On a nonempty discrete semigroup `L_n(S) ≠ {0}`. -/
theorem not_lnTrivial_of_discrete [Mul S] [DiscreteTopology S] [Nonempty S] : ¬ LnTrivial S := by
  intro h
  have hc : NormCont (Measure.dirac (Classical.arbitrary S)) := by
    intro s₀
    rw [nhds_discrete, tendsto_pure_left]
    intro U hU
    have e : normDiff (conv (Measure.dirac s₀) (Measure.dirac (Classical.arbitrary S)))
        (conv (Measure.dirac s₀) (Measure.dirac (Classical.arbitrary S))) = 0 := by
      rw [normDiff, sub_self, tvNorm, SignedMeasure.totalVariation_zero]; rfl
    rw [e]
    exact mem_of_mem_nhds hU
  have h0 := h _ hc
  have h1 : Measure.dirac (Classical.arbitrary S) univ = 0 := by rw [h0]; simp
  rw [measure_univ] at h1
  exact one_ne_zero h1

end Sanity
end Huang
