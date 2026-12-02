import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Criterion 1 of Heidel and Zhang is false in every dimension N > 3

Source: J. Heidel, F. Zhang, "Some open problems in chaos theory and dynamics" (April 7, 2010),
Second Open Problem, Criterion 1 and the sentence after it ("For N > 3 it still needs
verification").

The main theorems are `counterexample` and `criterion1_false`. For `N = n + 4` the system `field n`
is `C^∞`, has the origin as its only fixed point, every solution has `N - 2` components that are
periodic or behave like a multiple of `exp (-t)`, and its time-`2π` map on a compact set of
bounded solutions is conjugate to the full shift on two symbols.
-/

open Set Filter Topology Function

namespace HeidelZhang

/-! ## The definitions of the conjecture -/

/-- Phase space `ℝ^N`. -/
abbrev Pt (N : ℕ) := Fin N → ℝ

variable {N : ℕ}

/-- `x` solves the autonomous system `x' = f x` on the set `I` of times. -/
def IsSol (f : Pt N → Pt N) (I : Set ℝ) (x : ℝ → Pt N) : Prop :=
  ∀ t ∈ I, HasDerivAt x (f (x t)) t

/-- `x` is a solution on the open interval `I` that cannot be continued to a larger one. -/
structure IsMaximalSol (f : Pt N → Pt N) (I : Set ℝ) (x : ℝ → Pt N) : Prop where
  isOpen : IsOpen I
  ordConnected : I.OrdConnected
  nonempty : I.Nonempty
  sol : IsSol f I x
  maximal : ∀ (J : Set ℝ) (y : ℝ → Pt N), IsOpen J → J.OrdConnected → I ⊆ J → IsSol f J y →
    EqOn x y I → J ⊆ I

/-- Cases (i)-(vi) of the criterion for one component `u` of a solution living on `I`, at the
right end of `I`. -/
def ForwardCase (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  (¬ BddAbove I ∧
    ((∃ L, Tendsto u atTop (𝓝 L)) ∨
     (∃ p : ℝ → ℝ, Continuous p ∧ (∃ T, 0 < T ∧ Function.Periodic p T) ∧
        Tendsto (fun t => u t - p t) atTop (𝓝 0)) ∨
     (¬ ∃ C, ∀ᶠ t in atTop, |u t| ≤ C))) ∨
  (∃ ω, IsLUB I ω ∧
    ((¬ ∃ C, ∀ᶠ t in 𝓝[<] ω, |u t| ≤ C) ∨
     ((∃ C, ∀ᶠ t in 𝓝[<] ω, |u t| ≤ C) ∧ ¬ ∃ L, Tendsto u (𝓝[<] ω) (𝓝 L)) ∨
     ((∃ C, ∀ᶠ t in 𝓝[<] ω, |u t| ≤ C) ∧ (∃ L, Tendsto u (𝓝[<] ω) (𝓝 L)) ∧ ω ∉ I)))

/-- The same six cases at the left end ("similarly as `t → -∞`"): time is reversed. -/
def BackwardCase (I : Set ℝ) (u : ℝ → ℝ) : Prop :=
  ForwardCase (Neg.neg ⁻¹' I) (fun t => u (-t))

/-- The hypothesis of the criterion: every solution has `N - 2` components each of which falls
under one of the cases (i)-(vi), in both time directions. -/
def AllSolutionsTame (f : Pt N → Pt N) : Prop :=
  ∀ I x, IsMaximalSol f I x → ∃ S : Finset (Fin N), S.card = N - 2 ∧
    ∀ i ∈ S, ForwardCase I (fun t => x t i) ∧ BackwardCase I (fun t => x t i)

/-- The set of isolated fixed points of the system. -/
def isolatedFixedPoints (f : Pt N → Pt N) : Set (Pt N) :=
  {p | f p = 0 ∧ ∃ U ∈ 𝓝 p, ∀ q ∈ U, f q = 0 → q = p}

/-- "no cluster points in the set of isolated fixed points". -/
def NoClusterPoints (f : Pt N → Pt N) : Prop :=
  ∀ p, ¬ AccPt p (𝓟 (isolatedFixedPoints f))

/-- Criterion 1, for a given meaning `Chaotic` of "the system has bounded chaos". -/
def Criterion1 (N : ℕ) (Chaotic : (Pt N → Pt N) → Prop) : Prop :=
  ∀ f : Pt N → Pt N, Continuous f → NoClusterPoints f → AllSolutionsTame f → ¬ Chaotic f

/-- `Λ` is compact, every solution starting in `Λ` exists for all time, is unique and stays in one
ball, and `P : Λ → Λ` is the time-`T` map of the system on `Λ`. -/
structure IsBoundedReturnMap (f : Pt N → Pt N) (Λ : Set (Pt N)) (T : ℝ) (P : Λ → Λ) : Prop where
  compact : IsCompact Λ
  pos : 0 < T
  flow : ∃ C, ∀ p : Λ, ∃ x : ℝ → Pt N, IsSol f univ x ∧ x 0 = p ∧ x T = P p ∧
    (∀ t, ‖x t‖ ≤ C) ∧ ∀ y, IsSol f univ y → y 0 = p → y = x

/-- The shift on bi-infinite sequences of two symbols. -/
def shift (s : ℤ → Bool) : ℤ → Bool := fun k => s (k + 1)

/-- Definition 1 of the paper's list, "It has a horseshoe map": a bounded return map is
topologically conjugate to the full shift on two symbols. -/
def HasHorseshoe (f : Pt N → Pt N) : Prop :=
  ∃ (Λ : Set (Pt N)) (T : ℝ) (P : Λ → Λ), IsBoundedReturnMap f Λ T P ∧
    ∃ e : Λ ≃ₜ (ℤ → Bool), ∀ p, e (P p) = shift (e p)

/-- Definition 6 of the paper's list (Devaney), for a bounded return map: dense periodic orbits,
topological transitivity and sensitive dependence on initial conditions. -/
def IsDevaneyChaotic (f : Pt N → Pt N) : Prop :=
  ∃ (Λ : Set (Pt N)) (T : ℝ) (P : Λ → Λ), IsBoundedReturnMap f Λ T P ∧ Λ.Infinite ∧ Continuous P ∧
    Dense {p : Λ | ∃ n, 0 < n ∧ P^[n] p = p} ∧
    (∀ U V : Set Λ, IsOpen U → IsOpen V → U.Nonempty → V.Nonempty →
      ∃ n : ℕ, (P^[n] '' U ∩ V).Nonempty) ∧
    ∃ δ > 0, ∀ p : Λ, ∀ U ∈ 𝓝 p, ∃ q ∈ U, ∃ n : ℕ, δ ≤ dist (P^[n] p) (P^[n] q)

/-! ## A horseshoe is chaotic in the sense of Devaney -/

lemma shift_iterate (n : ℕ) (s : ℤ → Bool) : shift^[n] s = fun k => s (k + n) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply, ih]; funext k; simp [shift, add_assoc]

/-- Basic open sets of `ℤ → Bool`: agreement on a window. -/
lemma exists_window (s : ℤ → Bool) (U : Set (ℤ → Bool)) (hU : U ∈ 𝓝 s) :
    ∃ m : ℕ, ∀ q : ℤ → Bool, (∀ k : ℤ, |k| ≤ m → q k = s k) → q ∈ U := by
  rw [nhds_pi, Filter.mem_pi] at hU
  obtain ⟨F, hF, t, ht, hsub⟩ := hU
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ k ∈ F, |k| ≤ (m : ℤ) := by
    obtain ⟨M, hM⟩ := (hF.image (fun k : ℤ => k.natAbs)).bddAbove
    refine ⟨M, fun k hk => ?_⟩
    have h1 : k.natAbs ≤ M := hM (mem_image_of_mem _ hk)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  refine ⟨m, fun q hq => hsub fun k hk => ?_⟩
  rw [hq k (hm k hk)]
  exact mem_of_mem_nhds (ht k)

theorem HasHorseshoe.isDevaneyChaotic {f : Pt N → Pt N} (h : HasHorseshoe f) :
    IsDevaneyChaotic f := by
  obtain ⟨Λ, T, P, hP, e, he⟩ := h
  have hit : ∀ (n : ℕ) p, e (P^[n] p) = shift^[n] (e p) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro p; rw [iterate_succ_apply, ih, he, iterate_succ_apply]
  have hcs : Continuous shift := continuous_pi fun k => continuous_apply _
  have hPe : P = fun p => e.symm (shift (e p)) := by
    funext p; rw [← he, e.symm_apply_apply]
  have : CompactSpace Λ := isCompact_iff_compactSpace.mp hP.compact
  refine ⟨Λ, T, P, hP, ?_, ?_, ?_, ?_, ?_⟩
  · -- infinite
    rw [← Set.infinite_coe_iff]
    exact Infinite.of_injective e.symm e.symm.injective
  · rw [hPe]; exact e.symm.continuous.comp (hcs.comp e.continuous)
  · -- dense periodic points
    intro p
    rw [mem_closure_iff_nhds]
    intro U hU
    have hU' : e '' U ∈ 𝓝 (e p) := e.isOpenMap.image_mem_nhds hU
    obtain ⟨m, hm⟩ := exists_window _ _ hU'
    set L : ℤ := 2 * m + 1 with hL
    let q : ℤ → Bool := fun k => e p ((k + m) % L - m)
    obtain ⟨r, hrU, hr⟩ := hm q (fun k hk => by
      have h1 := abs_le.mp hk
      have : (k + m) % L = k + m := Int.emod_eq_of_lt (by omega) (by omega)
      simp only [q, this, add_sub_cancel_right])
    refine ⟨r, hrU, 2 * m + 1, by omega, ?_⟩
    apply e.injective
    rw [hit, hr, shift_iterate]
    funext k
    have h1 : (k + ((2 * m + 1 : ℕ) : ℤ) + m) % L = (k + m) % L := by
      have : k + ((2 * m + 1 : ℕ) : ℤ) + m = (k + m) + L := by push_cast; ring
      rw [this, Int.add_emod_right]
    simp only [q, h1]
  · -- transitivity
    intro U V hU hV ⟨p, hp⟩ ⟨q, hq⟩
    obtain ⟨m, hm⟩ := exists_window _ _ (e.isOpenMap.image_mem_nhds (hU.mem_nhds hp))
    obtain ⟨l, hl⟩ := exists_window _ _ (e.isOpenMap.image_mem_nhds (hV.mem_nhds hq))
    let r : ℤ → Bool := fun k => if k ≤ m then e p k else e q (k - (m + l + 1))
    obtain ⟨a, haU, ha⟩ := hm r (fun k hk => by
      have h1 := abs_le.mp hk
      simp only [r, ite_eq_left h1.2])
    obtain ⟨b, hbV, hb⟩ := hl (shift^[m + l + 1] r) (fun k hk => by
      have h1 := abs_le.mp hk
      rw [shift_iterate]
      have h2 : ¬ (k + ((m + l + 1 : ℕ) : ℤ) ≤ m) := by push_cast; omega
      have h3 : k + ((m + l + 1 : ℕ) : ℤ) - (m + l + 1) = k := by push_cast; ring
      simp only [r, ite_eq_right h2, h3])
    refine ⟨m + l + 1, b, ⟨a, haU, ?_⟩, hbV⟩
    apply e.injective
    rw [hit, ha, hb]
  · -- sensitivity
    let A : Bool → Set Λ := fun b => {p | e p 0 = b}
    have hc0 : Continuous fun p : Λ => e p 0 := (continuous_apply 0).comp e.continuous
    have hA : ∀ b, IsClosed (A b) := fun b => isClosed_eq hc0 continuous_const
    obtain ⟨δ, hδ, hd⟩ := Metric.exists_pos_forall_lt_edist (hA true).isCompact (hA false)
      (by
        rw [Set.disjoint_left]; intro p h1 h2
        simp only [A, mem_ofPred_eq] at h1 h2
        simp [h1] at h2)
    refine ⟨δ, by exact_mod_cast hδ, fun p U hU => ?_⟩
    obtain ⟨m, hm⟩ := exists_window _ _ (e.isOpenMap.image_mem_nhds hU)
    let r : ℤ → Bool := fun k => if k = m + 1 then !(e p k) else e p k
    obtain ⟨q, hqU, hq⟩ := hm r (fun k hk => by
      have h1 := abs_le.mp hk
      have h2 : ¬ k = m + 1 := by omega
      simp only [r, ite_eq_right h2])
    refine ⟨q, hqU, m + 1, ?_⟩
    have h1 : e (P^[m + 1] p) 0 = e p (m + 1) := by rw [hit, shift_iterate]; simp
    have h2 : e (P^[m + 1] q) 0 = !(e p (m + 1)) := by
      rw [hit, shift_iterate, hq]; simp [r]
    have key : ∀ a b : Λ, e a 0 = true → e b 0 = false → (δ : ℝ) ≤ dist a b := by
      intro a b ha hb
      have h4 := hd a ha b hb
      rw [edist_nndist] at h4
      exact_mod_cast h4.le
    cases hb : e p (m + 1) with
    | true => exact key _ _ (by rw [h1, hb]) (by rw [h2, hb]; rfl)
    | false => rw [dist_comm]; exact key _ _ (by rw [h2, hb]; rfl) (by rw [h1, hb])

/-! ## The counterexample -/

open Real (smoothTransition)

noncomputable section

variable {n : ℕ}

/-- first coordinate -/
abbrev e0 : Fin (n + 4) := ⟨0, by omega⟩
/-- second coordinate -/
abbrev e1 : Fin (n + 4) := ⟨1, by omega⟩
/-- third coordinate -/
abbrev e2 : Fin (n + 4) := ⟨2, by omega⟩
/-- fourth coordinate -/
abbrev e3 : Fin (n + 4) := ⟨3, by omega⟩

lemma forall_fin {P : Fin (n + 4) → Prop} (h0 : P e0) (h1 : P e1) (h2 : P e2) (h3 : P e3)
    (hj : ∀ j (h : j + 4 < n + 4), P ⟨j + 4, h⟩) : ∀ i, P i := by
  rintro ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | j + 4, h => exact hj j h

/-- The total kick over half a period. -/
def A0 : ℝ := ∫ u in (0 : ℝ)..Real.pi, smoothTransition (Real.sin u)

/-- A smooth function equal to `-1` for `y ≤ -1/5` and to `1` for `y ≥ 1/5`. -/
def chi (y : ℝ) : ℝ := 2 * smoothTransition ((5 * y + 1) / 2) - 1

/-- A smooth function equal to `5 |y| - 3 - 2 y` for `|y| ≥ 1/5`. -/
def kick (y : ℝ) : ℝ := 5 * (y * chi y) - 3 - 2 * y

/-- The counterexample in dimension `n + 4`: the first two coordinates rotate, the next two are
kicked alternately by the rotation, the others decay. -/
def field (n : ℕ) (x : Pt (n + 4)) : Pt (n + 4) := fun i =>
  match i.val with
  | 0 => - x e1
  | 1 => x e0
  | 2 => A0⁻¹ * smoothTransition (x e0) * x e3 - (1 - x e0 ^ 2 - x e1 ^ 2) * x e2
  | 3 => A0⁻¹ * smoothTransition (- x e0) * kick (x e2) - (1 - x e0 ^ 2 - x e1 ^ 2) * x e3
  | _ => - x i

/-- A vector with given first four coordinates and the rest zero. -/
def vec (a b c d : ℝ) : Pt (n + 4) := fun i =>
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => 0

lemma contDiff_tau : ContDiff ℝ (⊤ : ℕ∞) smoothTransition := Real.smoothTransition.contDiff

lemma contDiff_kick : ContDiff ℝ (⊤ : ℕ∞) kick := by
  have h : ContDiff ℝ (⊤ : ℕ∞) fun y : ℝ => smoothTransition ((5 * y + 1) / 2) :=
    contDiff_tau.comp (by fun_prop)
  unfold kick chi
  fun_prop

theorem contDiff_field : ContDiff ℝ (⊤ : ℕ∞) (field n) := by
  have hp : ∀ i : Fin (n + 4), ContDiff ℝ (⊤ : ℕ∞) fun x : Pt (n + 4) => x i :=
    fun i => by fun_prop
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : Pt (n + 4) => smoothTransition (x e0) :=
    contDiff_tau.comp (hp _)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) fun x : Pt (n + 4) => smoothTransition (- x e0) :=
    contDiff_tau.comp (hp _).neg
  have h3 : ContDiff ℝ (⊤ : ℕ∞) fun x : Pt (n + 4) => kick (x e2) := contDiff_kick.comp (hp _)
  have hr : ContDiff ℝ (⊤ : ℕ∞) fun x : Pt (n + 4) => 1 - x e0 ^ 2 - x e1 ^ 2 :=
    (contDiff_const.sub ((hp _).pow 2)).sub ((hp _).pow 2)
  refine contDiff_pi.2 (forall_fin ?_ ?_ ?_ ?_ ?_)
  · exact (hp _).neg
  · exact hp _
  · exact ((contDiff_const.mul h1).mul (hp _)).sub (hr.mul (hp _))
  · exact ((contDiff_const.mul h2).mul h3).sub (hr.mul (hp _))
  · exact fun j h => (hp _).neg

/-- The only fixed point is the origin. -/
theorem field_eq_zero_iff (x : Pt (n + 4)) : field n x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : x e1 = 0 := by
      have : - x e1 = 0 := congrFun h e0
      linarith
    have h0 : x e0 = 0 := congrFun h e1
    have h2 : x e2 = 0 := by
      have : A0⁻¹ * smoothTransition (x e0) * x e3 - (1 - x e0 ^ 2 - x e1 ^ 2) * x e2 = 0 :=
        congrFun h e2
      rw [h0, h1, Real.smoothTransition.zero] at this
      linarith
    have h3 : x e3 = 0 := by
      have : A0⁻¹ * smoothTransition (- x e0) * kick (x e2)
          - (1 - x e0 ^ 2 - x e1 ^ 2) * x e3 = 0 := congrFun h e3
      rw [h0, h1, neg_zero, Real.smoothTransition.zero] at this
      linarith
    funext i
    revert i
    refine forall_fin h0 h1 h2 h3 fun j hj => ?_
    have : - x ⟨j + 4, hj⟩ = 0 := congrFun h ⟨j + 4, hj⟩
    simpa using this
  · rintro rfl
    funext i
    revert i
    refine forall_fin ?_ ?_ ?_ ?_ fun j hj => ?_ <;> simp [field]

theorem isolatedFixedPoints_field : isolatedFixedPoints (field n) = {0} := by
  ext p
  constructor
  · exact fun h => (field_eq_zero_iff p).1 h.1
  · rintro rfl
    exact ⟨(field_eq_zero_iff 0).2 rfl, univ, univ_mem, fun q _ hq => (field_eq_zero_iff q).1 hq⟩

theorem noClusterPoints_field : NoClusterPoints (field n) := by
  intro p hp
  rw [isolatedFixedPoints_field, accPt_iff_frequently] at hp
  by_cases h : p = 0
  · obtain ⟨y, hy1, hy2⟩ := hp.exists
    exact hy1 (Eq.trans hy2 h.symm)
  · obtain ⟨y, ⟨-, hy⟩, hy'⟩ := (hp.and_eventually (isOpen_ne.mem_nhds h)).exists
    exact hy' hy

/-! ### Every solution has `N - 2` tame components -/

lemma forwardCase_of {I : Set ℝ} {u : ℝ → ℝ} (hI : IsOpen I) (hne : I.Nonempty)
    (h : ¬ BddAbove I → (∃ L, Tendsto u atTop (𝓝 L)) ∨
     (∃ p : ℝ → ℝ, Continuous p ∧ (∃ T, 0 < T ∧ Function.Periodic p T) ∧
        Tendsto (fun t => u t - p t) atTop (𝓝 0)) ∨
     (¬ ∃ C, ∀ᶠ t in atTop, |u t| ≤ C)) : ForwardCase I u := by
  by_cases hb : BddAbove I
  · refine Or.inr ⟨sSup I, isLUB_csSup hne hb, ?_⟩
    by_cases h1 : ∃ C, ∀ᶠ t in 𝓝[<] (sSup I), |u t| ≤ C
    · by_cases h2 : ∃ L, Tendsto u (𝓝[<] (sSup I)) (𝓝 L)
      · refine Or.inr (Or.inr ⟨h1, h2, fun hm => ?_⟩)
        obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hI _ hm
        have hx : sSup I + ε / 2 ∈ I := hsub (by
          rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
          linarith)
        have := le_csSup hb hx
        linarith
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inl h1
  · exact Or.inl ⟨hb, h hb⟩

lemma eventually_mem_of_not_bddAbove {I : Set ℝ} (hc : I.OrdConnected) (hne : I.Nonempty)
    (hb : ¬ BddAbove I) : ∀ᶠ t in atTop, t ∈ I := by
  obtain ⟨a, ha⟩ := hne
  filter_upwards [eventually_ge_atTop a] with t ht
  rw [not_bddAbove_iff] at hb
  obtain ⟨b, hbI, hb⟩ := hb t
  exact hc.out ha hbI ⟨ht, hb.le⟩

lemma forwardCase_periodic {I : Set ℝ} {u : ℝ → ℝ} (hI : IsOpen I) (hc : I.OrdConnected)
    (hne : I.Nonempty) (p : ℝ → ℝ) (hp : Continuous p) (T : ℝ) (hT : 0 < T)
    (hpT : Function.Periodic p T) (h : ∀ t ∈ I, u t = p t) : ForwardCase I u := by
  refine forwardCase_of hI hne fun hb => Or.inr (Or.inl ⟨p, hp, ⟨T, hT, hpT⟩, ?_⟩)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_of_not_bddAbove hc hne hb] with t ht
  rw [h t ht, sub_self]

lemma forwardCase_decay {I : Set ℝ} {u : ℝ → ℝ} (hI : IsOpen I) (hc : I.OrdConnected)
    (hne : I.Nonempty) (c : ℝ) (h : ∀ t ∈ I, u t = c * Real.exp (-t)) : ForwardCase I u := by
  refine forwardCase_of hI hne fun hb => Or.inl ⟨c * 0, ?_⟩
  refine ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul c)).congr' ?_
  filter_upwards [eventually_mem_of_not_bddAbove hc hne hb] with t ht
  exact (h t ht).symm

lemma forwardCase_growth {I : Set ℝ} {u : ℝ → ℝ} (hI : IsOpen I) (hc : I.OrdConnected)
    (hne : I.Nonempty) (c : ℝ) (h : ∀ t ∈ I, u t = c * Real.exp t) : ForwardCase I u := by
  refine forwardCase_of hI hne fun hb => ?_
  have hev := eventually_mem_of_not_bddAbove hc hne hb
  by_cases h0 : c = 0
  · refine Or.inl ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hev] with t ht
    rw [h t ht, h0, zero_mul]
  · refine Or.inr (Or.inr ?_)
    rintro ⟨C, hC⟩
    have h1 : Tendsto (fun t => |c| * Real.exp t) atTop atTop :=
      Real.tendsto_exp_atTop.const_mul_atTop (abs_pos.2 h0)
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((hC.and hev).and (h1.eventually_gt_atTop C)).exists
    rw [h t ht2, abs_mul, abs_of_pos (Real.exp_pos t)] at ht1
    linarith

lemma const_of_deriv_zero {I : Set ℝ} (hI : IsOpen I) (hc : I.OrdConnected) {w : ℝ → ℝ}
    (h : ∀ t ∈ I, HasDerivAt w 0 t) : ∃ a, ∀ t ∈ I, w t = a :=
  hI.exists_is_const_of_deriv_eq_zero hc.isPreconnected
    (fun t ht => (h t ht).differentiableAt.differentiableWithinAt) (fun t ht => (h t ht).deriv)

theorem allSolutionsTame_field : AllSolutionsTame (field n) := by
  intro I x hx
  have hd : ∀ i, ∀ t ∈ I, HasDerivAt (fun t => x t i) (field n (x t) i) t :=
    fun i t ht => (hasDerivAt_pi.1 (hx.sol t ht)) i
  have hI := hx.isOpen
  have hc := hx.ordConnected
  have hne := hx.nonempty
  have hI' : IsOpen (Neg.neg ⁻¹' I) := hI.preimage continuous_neg
  have hc' : (Neg.neg ⁻¹' I).OrdConnected :=
    ⟨fun a ha b hb t ht => hc.out hb ha ⟨by simpa using ht.2, by simpa using ht.1⟩⟩
  have hne' : (Neg.neg ⁻¹' I).Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨-t, by simpa using ht⟩
  have d0 : ∀ t ∈ I, HasDerivAt (fun t => x t e0) (- x t e1) t := hd e0
  have d1 : ∀ t ∈ I, HasDerivAt (fun t => x t e1) (x t e0) t := hd e1
  obtain ⟨a, ha⟩ := const_of_deriv_zero hI hc
    (w := fun t => x t e0 * Real.cos t + x t e1 * Real.sin t) (fun t ht => by
      convert ((d0 t ht).mul (Real.hasDerivAt_cos t)).add
        ((d1 t ht).mul (Real.hasDerivAt_sin t)) using 1
      ring)
  obtain ⟨b, hb⟩ := const_of_deriv_zero hI hc
    (w := fun t => x t e1 * Real.cos t - x t e0 * Real.sin t) (fun t ht => by
      convert ((d1 t ht).mul (Real.hasDerivAt_cos t)).sub
        ((d0 t ht).mul (Real.hasDerivAt_sin t)) using 1
      ring)
  have f0 : ∀ t ∈ I, x t e0 = a * Real.cos t - b * Real.sin t := fun t ht => by
    have h1 : x t e0 * Real.cos t + x t e1 * Real.sin t = a := ha t ht
    have h2 : x t e1 * Real.cos t - x t e0 * Real.sin t = b := hb t ht
    rw [← h1, ← h2]
    linear_combination (- x t e0) * Real.sin_sq_add_cos_sq t
  have f1 : ∀ t ∈ I, x t e1 = a * Real.sin t + b * Real.cos t := fun t ht => by
    have h1 : x t e0 * Real.cos t + x t e1 * Real.sin t = a := ha t ht
    have h2 : x t e1 * Real.cos t - x t e0 * Real.sin t = b := hb t ht
    rw [← h1, ← h2]
    linear_combination (- x t e1) * Real.sin_sq_add_cos_sq t
  refine ⟨Finset.univ \ {e2, e3}, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_pair (by simp)]
  · refine forall_fin ?_ ?_ ?_ ?_ ?_
    · refine fun _ => ⟨forwardCase_periodic hI hc hne (fun t => a * Real.cos t - b * Real.sin t)
        (by fun_prop) (2 * Real.pi) Real.two_pi_pos (fun t => by simp) f0, ?_⟩
      refine forwardCase_periodic hI' hc' hne' (fun t => a * Real.cos t + b * Real.sin t)
        (by fun_prop) (2 * Real.pi) Real.two_pi_pos (fun t => by simp) (fun t ht => ?_)
      change x (-t) e0 = _
      rw [f0 (-t) ht]; simp
    · refine fun _ => ⟨forwardCase_periodic hI hc hne (fun t => a * Real.sin t + b * Real.cos t)
        (by fun_prop) (2 * Real.pi) Real.two_pi_pos (fun t => by simp) f1, ?_⟩
      refine forwardCase_periodic hI' hc' hne' (fun t => - (a * Real.sin t) + b * Real.cos t)
        (by fun_prop) (2 * Real.pi) Real.two_pi_pos (fun t => by simp) (fun t ht => ?_)
      change x (-t) e1 = _
      rw [f1 (-t) ht]; simp
    · intro h; simp at h
    · intro h; simp at h
    · intro j hj _
      obtain ⟨c, hcj⟩ := const_of_deriv_zero hI hc
        (w := fun t => x t ⟨j + 4, hj⟩ * Real.exp t) (fun t ht => by
          have h1 : HasDerivAt (fun t => x t ⟨j + 4, hj⟩) (- x t ⟨j + 4, hj⟩) t := hd _ t ht
          convert h1.mul (Real.hasDerivAt_exp t) using 1
          ring)
      have fj : ∀ t ∈ I, x t ⟨j + 4, hj⟩ = c * Real.exp (-t) := fun t ht => by
        have h1 : x t ⟨j + 4, hj⟩ * Real.exp t = c := hcj t ht
        rw [← h1, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      refine ⟨forwardCase_decay hI hc hne c fj,
        forwardCase_growth hI' hc' hne' c (fun t ht => ?_)⟩
      change x (-t) _ = _
      rw [fj (-t) ht, neg_neg]

/-! ### The horseshoe: an equation on the shift space -/

/-- Bi-infinite sequences of two symbols. -/
abbrev Sig := ℤ → Bool

/-- The shift by `k`. -/
def sh (k : ℤ) (s : Sig) : Sig := fun j => s (j + k)

lemma continuous_sh (k : ℤ) : Continuous (sh k) := continuous_pi fun _ => continuous_apply _

lemma sh_sh (k l : ℤ) (s : Sig) : sh k (sh l s) = sh (k + l) s := by
  funext j; simp [sh, add_assoc]

lemma sh_zero (s : Sig) : sh 0 s = s := by funext j; simp [sh]

/-- The sign attached to a symbol. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

lemma abs_sgn (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

/-- The contraction whose fixed point codes the horseshoe. -/
def contr (g : C(Sig, ℝ)) : C(Sig, ℝ) where
  toFun s := sgn (s 0) * ((g (sh 1 s) + g (sh (-1) s) + 3) / 5)
  continuous_toFun := by
    have h1 : Continuous fun s : Sig => sgn (s 0) :=
      (continuous_of_discreteTopology (f := sgn)).comp (continuous_apply 0)
    have h2 := g.continuous.comp (continuous_sh 1)
    have h3 := g.continuous.comp (continuous_sh (-1))
    exact h1.mul (((h2.add h3).add continuous_const).div_const 5)

lemma contr_contracting : ContractingWith (2 / 5) contr := by
  refine ⟨by rw [div_lt_one (by norm_num)]; norm_num, LipschitzWith.of_dist_le_mul fun g h => ?_⟩
  refine (ContinuousMap.dist_le (by positivity)).2 fun s => ?_
  have h1 := ContinuousMap.dist_apply_le_dist (f := g) (g := h) (sh 1 s)
  have h2 := ContinuousMap.dist_apply_le_dist (f := g) (g := h) (sh (-1) s)
  rw [Real.dist_eq] at h1 h2 ⊢
  have : contr g s - contr h s = sgn (s 0) *
      (((g (sh 1 s) - h (sh 1 s)) + (g (sh (-1) s) - h (sh (-1) s))) / 5) := by
    simp only [contr, ContinuousMap.coe_mk]; ring
  rw [this, abs_mul, abs_sgn, one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  have h3 := abs_add_le (g (sh 1 s) - h (sh 1 s)) (g (sh (-1) s) - h (sh (-1) s))
  push_cast
  linarith

/-- The coding function. -/
def G : C(Sig, ℝ) := contr_contracting.fixedPoint contr

lemma G_eq (s : Sig) : G s = sgn (s 0) * ((G (sh 1 s) + G (sh (-1) s) + 3) / 5) := by
  have h : contr G = G := contr_contracting.fixedPoint_isFixedPt
  exact (DFunLike.congr_fun h s).symm

lemma abs_G_le (s : Sig) : |G s| ≤ 1 := by
  have h : ‖G‖ ≤ (2 * ‖G‖ + 3) / 5 := by
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun s => ?_
    have h1 := ContinuousMap.norm_coe_le_norm G (sh 1 s)
    have h2 := ContinuousMap.norm_coe_le_norm G (sh (-1) s)
    rw [Real.norm_eq_abs] at h1 h2 ⊢
    rw [G_eq, abs_mul, abs_sgn, one_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
    have h3 := abs_add_le (G (sh 1 s) + G (sh (-1) s)) 3
    have h4 := abs_add_le (G (sh 1 s)) (G (sh (-1) s))
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h3
    linarith
  have h1 := ContinuousMap.norm_coe_le_norm G s
  rw [Real.norm_eq_abs] at h1
  linarith

lemma G_true {s : Sig} (h : s 0 = true) : 1 / 5 ≤ G s := by
  have h1 := (abs_le.1 (abs_G_le (sh 1 s))).1
  have h2 := (abs_le.1 (abs_G_le (sh (-1) s))).1
  rw [G_eq, h, sgn, ite_eq_left rfl]
  linarith

lemma G_false {s : Sig} (h : s 0 = false) : G s ≤ -(1 / 5) := by
  have h1 := (abs_le.1 (abs_G_le (sh 1 s))).1
  have h2 := (abs_le.1 (abs_G_le (sh (-1) s))).1
  rw [G_eq, h, sgn, ite_eq_right (by simp)]
  linarith

/-- The second-order difference equation satisfied along the shift. -/
lemma kick_G (s : Sig) : kick (G s) = G (sh 1 s) + G (sh (-1) s) - 2 * G s := by
  have hG := G_eq s
  cases h : s 0 with
  | true =>
    have h1 : chi (G s) = 1 := by
      rw [chi, Real.smoothTransition.one_of_one_le (by linarith [G_true h])]; norm_num
    rw [h, sgn, ite_eq_left rfl] at hG
    rw [kick, h1]; linarith
  | false =>
    have h1 : chi (G s) = -1 := by
      rw [chi, Real.smoothTransition.zero_of_nonpos (by linarith [G_false h])]; norm_num
    rw [h, sgn, ite_eq_right (by simp)] at hG
    rw [kick, h1]; linarith

lemma kick_G_succ (s : Sig) : kick (G (sh 1 s)) = G (sh 2 s) + G s - 2 * G (sh 1 s) := by
  rw [kick_G, sh_sh, sh_sh]
  norm_num [sh_zero]

/-! ### The horseshoe: explicit solutions -/

lemma continuous_tau_sin : Continuous fun u => smoothTransition (Real.sin u) :=
  Real.smoothTransition.continuous.comp Real.continuous_sin

lemma continuous_tau_neg_sin : Continuous fun u => smoothTransition (-Real.sin u) :=
  Real.smoothTransition.continuous.comp Real.continuous_sin.neg

/-- The primitive of the first kick. -/
def IA (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, smoothTransition (Real.sin u)

/-- The primitive of the second kick. -/
def IB (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, smoothTransition (-Real.sin u)

lemma hasDerivAt_IA (t : ℝ) : HasDerivAt IA (smoothTransition (Real.sin t)) t :=
  (continuous_tau_sin.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma hasDerivAt_IB (t : ℝ) : HasDerivAt IB (smoothTransition (-Real.sin t)) t :=
  (continuous_tau_neg_sin.integral_hasStrictDerivAt 0 t).hasDerivAt

lemma A0_pos : 0 < A0 :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_tau_sin.intervalIntegrable _ _)
    (fun _ hx => Real.smoothTransition.pos_of_pos (Real.sin_pos_of_mem_Ioo hx)) Real.pi_pos

lemma sin_nonpos_of_mem {t : ℝ} (h1 : Real.pi ≤ t) (h2 : t ≤ 2 * Real.pi) : Real.sin t ≤ 0 := by
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := t - Real.pi) (by linarith) (by linarith)
  rw [Real.sin_sub_pi] at this
  linarith

lemma IA_of_ge {t : ℝ} (h1 : Real.pi ≤ t) (h2 : t ≤ 2 * Real.pi) : IA t = A0 := by
  have hi := fun a b => continuous_tau_sin.intervalIntegrable (μ := MeasureTheory.volume) a b
  rw [IA, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi) (hi Real.pi t), ← A0]
  have : ∫ u in Real.pi..t, smoothTransition (Real.sin u) = ∫ u in Real.pi..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le h1] at hu
    exact Real.smoothTransition.zero_of_nonpos (sin_nonpos_of_mem hu.1 (hu.2.trans h2))
  rw [this, intervalIntegral.integral_zero, add_zero]

lemma IB_of_le {t : ℝ} (h1 : 0 ≤ t) (h2 : t ≤ Real.pi) : IB t = 0 := by
  have : IB t = ∫ u in (0 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le h1] at hu
    exact Real.smoothTransition.zero_of_nonpos
      (neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans h2)))
  rw [this, intervalIntegral.integral_zero]

lemma IA_zero : IA 0 = 0 := intervalIntegral.integral_same

lemma IB_two_pi : IB (2 * Real.pi) = A0 := by
  have hi := fun a b => continuous_tau_neg_sin.intervalIntegrable (μ := MeasureTheory.volume) a b
  have h0 : IB Real.pi = 0 := IB_of_le Real.pi_pos.le le_rfl
  have h1 : ∫ u in (0 : ℝ)..Real.pi, smoothTransition (-Real.sin (u + Real.pi)) = A0 := by
    rw [A0]
    refine intervalIntegral.integral_congr fun u _ => ?_
    simp only [Real.sin_add_pi, neg_neg]
  rw [intervalIntegral.integral_comp_add_right (fun u => smoothTransition (-Real.sin u)),
    zero_add, ← two_mul] at h1
  rw [IB, ← intervalIntegral.integral_add_adjacent_intervals (hi 0 Real.pi)
    (hi Real.pi (2 * Real.pi)), h1]
  rw [IB] at h0
  rw [h0, zero_add]

/-- The solution over one period, `0 ≤ t ≤ 2π`. -/
def piece (s : Sig) (t : ℝ) : Pt (n + 4) :=
  vec (Real.sin t) (-Real.cos t)
    (G s + A0⁻¹ * IA t * (G (sh 1 s) - G s))
    (G (sh 1 s) - G s + A0⁻¹ * IB t * kick (G (sh 1 s)))

lemma piece_e0 (s : Sig) (t : ℝ) : piece (n := n) s t e0 = Real.sin t := rfl

lemma piece_e1 (s : Sig) (t : ℝ) : piece (n := n) s t e1 = -Real.cos t := rfl

lemma piece_e2 (s : Sig) (t : ℝ) :
    piece (n := n) s t e2 = G s + A0⁻¹ * IA t * (G (sh 1 s) - G s) := rfl

lemma piece_e3 (s : Sig) (t : ℝ) :
    piece (n := n) s t e3 = G (sh 1 s) - G s + A0⁻¹ * IB t * kick (G (sh 1 s)) := rfl

lemma piece_rest (s : Sig) (t : ℝ) (j : ℕ) (hj : j + 4 < n + 4) :
    piece (n := n) s t ⟨j + 4, hj⟩ = 0 := rfl

lemma hasDerivAt_piece (s : Sig) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 * Real.pi) :
    HasDerivAt (piece (n := n) s) (field n (piece s t)) t := by
  have hA : HasDerivAt (fun t => G s + A0⁻¹ * IA t * (G (sh 1 s) - G s))
      (A0⁻¹ * smoothTransition (Real.sin t) * (G (sh 1 s) - G s)) t :=
    (((hasDerivAt_IA t).const_mul _).mul_const _).const_add _
  have hB : HasDerivAt (fun t => G (sh 1 s) - G s + A0⁻¹ * IB t * kick (G (sh 1 s)))
      (A0⁻¹ * smoothTransition (-Real.sin t) * kick (G (sh 1 s))) t :=
    (((hasDerivAt_IB t).const_mul _).mul_const _).const_add _
  have hr : 1 - Real.sin t ^ 2 - (-Real.cos t) ^ 2 = 0 := by
    linarith [Real.sin_sq_add_cos_sq t, neg_sq (Real.cos t)]
  refine hasDerivAt_pi.2 (forall_fin ?_ ?_ ?_ ?_ ?_)
  · change HasDerivAt Real.sin (- -Real.cos t) t
    rw [neg_neg]; exact Real.hasDerivAt_sin t
  · change HasDerivAt (fun t => -Real.cos t) (Real.sin t) t
    have h := (Real.hasDerivAt_cos t).fun_neg
    rwa [neg_neg] at h
  · change HasDerivAt _ (A0⁻¹ * smoothTransition (Real.sin t) *
      (G (sh 1 s) - G s + A0⁻¹ * IB t * kick (G (sh 1 s)))
      - (1 - Real.sin t ^ 2 - (-Real.cos t) ^ 2) *
        (G s + A0⁻¹ * IA t * (G (sh 1 s) - G s))) t
    rw [hr, zero_mul, sub_zero]
    rcases le_total t Real.pi with h | h
    · rw [IB_of_le h0 h, mul_zero, zero_mul, add_zero]; exact hA
    · have h2 := Real.smoothTransition.zero_of_nonpos (sin_nonpos_of_mem h h1)
      rw [h2, mul_zero, zero_mul] at hA ⊢
      exact hA
  · change HasDerivAt _ (A0⁻¹ * smoothTransition (-Real.sin t) *
      kick (G s + A0⁻¹ * IA t * (G (sh 1 s) - G s))
      - (1 - Real.sin t ^ 2 - (-Real.cos t) ^ 2) *
        (G (sh 1 s) - G s + A0⁻¹ * IB t * kick (G (sh 1 s)))) t
    rw [hr, zero_mul, sub_zero]
    rcases le_total t Real.pi with h | h
    · have h2 := Real.smoothTransition.zero_of_nonpos
        (neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi h0 h))
      rw [h2, mul_zero, zero_mul] at hB ⊢
      exact hB
    · rw [IA_of_ge h h1, inv_mul_cancel₀ A0_pos.ne', one_mul, add_sub_cancel]; exact hB
  · intro j hj
    change HasDerivAt (fun _ => (0 : ℝ)) (-0) t
    rw [neg_zero]; exact hasDerivAt_const t 0

lemma piece_match (s : Sig) : piece (n := n) s (2 * Real.pi) = piece (sh 1 s) 0 := by
  have h1 : IA (2 * Real.pi) = A0 := IA_of_ge (by linarith [Real.pi_pos]) le_rfl
  have h2 : IB 0 = 0 := IB_of_le le_rfl Real.pi_pos.le
  have h3 := A0_pos.ne'
  have h4 : sh 1 (sh 1 s) = sh 2 s := by rw [sh_sh]; norm_num
  funext i
  revert i
  refine forall_fin ?_ ?_ ?_ ?_ ?_
  · rw [piece_e0, piece_e0, Real.sin_two_pi, Real.sin_zero]
  · rw [piece_e1, piece_e1, Real.cos_two_pi, Real.cos_zero]
  · rw [piece_e2, piece_e2, h1, IA_zero, inv_mul_cancel₀ h3]; ring
  · rw [piece_e3, piece_e3, IB_two_pi, h2, inv_mul_cancel₀ h3, h4, kick_G_succ]; ring
  · intro j hj; rw [piece_rest, piece_rest]

/-- The global solution coded by `s`. -/
def orbit (s : Sig) (t : ℝ) : Pt (n + 4) :=
  piece (sh ⌊t / (2 * Real.pi)⌋ s) (t - ⌊t / (2 * Real.pi)⌋ * (2 * Real.pi))

lemma orbit_eq (s : Sig) (k : ℤ) {t : ℝ} (h1 : k * (2 * Real.pi) ≤ t)
    (h2 : t ≤ (k + 1) * (2 * Real.pi)) :
    orbit (n := n) s t = piece (sh k s) (t - k * (2 * Real.pi)) := by
  have hp := Real.two_pi_pos
  rcases h2.lt_or_eq with h | h
  · have hf : ⌊t / (2 * Real.pi)⌋ = k := by
      rw [Int.floor_eq_iff, le_div_iff₀ hp, div_lt_iff₀ hp]
      exact ⟨h1, h⟩
    rw [orbit, hf]
  · have hf : ⌊t / (2 * Real.pi)⌋ = k + 1 := by
      rw [h, mul_div_cancel_right₀ _ hp.ne']
      exact_mod_cast Int.floor_intCast (R := ℝ) (k + 1)
    rw [orbit, hf, h]
    push_cast
    have e1 : ((k : ℝ) + 1) * (2 * Real.pi) - (k + 1) * (2 * Real.pi) = 0 := sub_self _
    have e2 : ((k : ℝ) + 1) * (2 * Real.pi) - k * (2 * Real.pi) = 2 * Real.pi := by ring
    rw [e1, e2, piece_match, sh_sh, add_comm 1 k]

theorem isSol_orbit (s : Sig) : IsSol (field n) univ (orbit s) := by
  intro t _
  have hp := Real.two_pi_pos
  -- derivative on an interval of the mesh containing `t`
  have key : ∀ (k : ℤ), k * (2 * Real.pi) ≤ t → t ≤ (k + 1) * (2 * Real.pi) →
      HasDerivAt (fun u => piece (n := n) (sh k s) (u - k * (2 * Real.pi)))
        (field n (orbit s t)) t := by
    intro k h1 h2
    rw [orbit_eq s k h1 h2]
    have := hasDerivAt_piece (n := n) (sh k s) (t := t - k * (2 * Real.pi)) (by linarith)
      (by linarith)
    simpa using this.comp_sub_const t (k * (2 * Real.pi))
  -- right side
  have hR : HasDerivWithinAt (orbit (n := n) s) (field n (orbit s t)) (Ici t) t := by
    set k := ⌊t / (2 * Real.pi)⌋ with hk
    have h1 : k * (2 * Real.pi) ≤ t := by
      have := Int.floor_le (t / (2 * Real.pi))
      rwa [le_div_iff₀ hp] at this
    have h2 : t < (k + 1) * (2 * Real.pi) := by
      have := Int.lt_floor_add_one (t / (2 * Real.pi))
      rwa [div_lt_iff₀ hp] at this
    refine (key k h1 h2.le).hasDerivWithinAt.congr_of_eventuallyEq ?_ (orbit_eq s k h1 h2.le)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h2)] with u hu hu'
    exact orbit_eq s k (h1.trans hu) (le_of_lt hu')
  -- left side
  have hL : HasDerivWithinAt (orbit (n := n) s) (field n (orbit s t)) (Iic t) t := by
    set k := ⌈t / (2 * Real.pi)⌉ - 1 with hk
    have h1 : k * (2 * Real.pi) < t := by
      have := Int.ceil_lt_add_one (t / (2 * Real.pi))
      rw [← sub_lt_iff_lt_add, lt_div_iff₀ hp] at this
      rw [hk]; push_cast; exact this
    have h2 : t ≤ (k + 1) * (2 * Real.pi) := by
      have := Int.le_ceil (t / (2 * Real.pi))
      rw [div_le_iff₀ hp] at this
      rw [hk]; push_cast; linarith
    refine (key k h1.le h2).hasDerivWithinAt.congr_of_eventuallyEq ?_ (orbit_eq s k h1.le h2)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h1)] with u hu hu'
    exact orbit_eq s k (le_of_lt hu') (le_trans hu h2)
  have := hL.union hR
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- Uniqueness of solutions of a `C^1` system. -/
lemma sol_unique {f : Pt N → Pt N} (hf : ContDiff ℝ 1 f) {x y : ℝ → Pt N}
    (hx : IsSol f univ x) (hy : IsSol f univ y) (h : x 0 = y 0) : x = y := by
  have hxc : Continuous x :=
    continuous_iff_continuousAt.2 fun t => (hx t (mem_univ t)).continuousAt
  have hyc : Continuous y :=
    continuous_iff_continuousAt.2 fun t => (hy t (mem_univ t)).continuousAt
  have hcl : IsClosed {t | x t = y t} := isClosed_eq hxc hyc
  have hop : IsOpen {t | x t = y t} := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨K, U, hU, hK⟩ := (hf.contDiffAt (x := x t)).exists_lipschitzOnWith
    have h1 : ∀ᶠ u in 𝓝 t, x u ∈ U := hxc.continuousAt hU
    have h2 : ∀ᶠ u in 𝓝 t, y u ∈ U := hyc.continuousAt (by
      have e : x t = y t := ht
      rwa [← e])
    exact ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => U) (K := K)
      (Eventually.of_forall fun _ => hK)
      (h1.mono fun u hu => ⟨hx u (mem_univ u), hu⟩)
      (h2.mono fun u hu => ⟨hy u (mem_univ u), hu⟩) ht
  have hun := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨0, h⟩
  funext t
  have : t ∈ {t | x t = y t} := hun ▸ mem_univ t
  exact this

lemma continuous_vec {X : Type*} [TopologicalSpace X] {a b c d : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hc : Continuous c) (hd : Continuous d) :
    Continuous fun x => (vec (a x) (b x) (c x) (d x) : Pt (n + 4)) :=
  continuous_pi (forall_fin ha hb hc hd fun _ _ => continuous_const)

lemma continuous_kick : Continuous kick := contDiff_kick.continuous

lemma continuous_piece : Continuous fun p : Sig × ℝ => piece (n := n) p.1 p.2 := by
  have hA : Continuous IA := continuous_iff_continuousAt.2 fun t => (hasDerivAt_IA t).continuousAt
  have hB : Continuous IB := continuous_iff_continuousAt.2 fun t => (hasDerivAt_IB t).continuousAt
  have h0 : Continuous fun p : Sig × ℝ => G p.1 := G.continuous.comp continuous_fst
  have h1 : Continuous fun p : Sig × ℝ => G (sh 1 p.1) :=
    G.continuous.comp ((continuous_sh 1).comp continuous_fst)
  have hA' : Continuous fun p : Sig × ℝ => IA p.2 := hA.comp continuous_snd
  have hB' : Continuous fun p : Sig × ℝ => IB p.2 := hB.comp continuous_snd
  refine continuous_vec (Real.continuous_sin.comp continuous_snd)
    (Real.continuous_cos.comp continuous_snd).neg ?_ ?_
  · exact h0.add ((continuous_const.mul hA').mul (h1.sub h0))
  · exact (h1.sub h0).add ((continuous_const.mul hB').mul (continuous_kick.comp h1))

lemma orbit_bounded : ∃ C, ∀ (s : Sig) (t : ℝ), ‖orbit (n := n) s t‖ ≤ C := by
  have hp := Real.two_pi_pos
  obtain ⟨C, hC⟩ := ((isCompact_univ (X := Sig)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    (continuous_piece (n := n)).continuousOn
  refine ⟨C, fun s t => hC (_, _) ⟨mem_univ _, ?_, ?_⟩⟩
  · have := Int.floor_le (t / (2 * Real.pi))
    rw [le_div_iff₀ hp] at this
    simpa using this
  · have := Int.lt_floor_add_one (t / (2 * Real.pi))
    rw [div_lt_iff₀ hp] at this
    simp only
    linarith

/-- The point of the section coded by `s`. -/
def pt (n : ℕ) (s : Sig) : Pt (n + 4) := piece s 0

lemma pt_e2 (s : Sig) : pt n s e2 = G s := by
  rw [pt, piece_e2, IA_zero]; ring

lemma pt_e3 (s : Sig) : pt n s e3 = G (sh 1 s) - G s := by
  rw [pt, piece_e3, IB_of_le le_rfl Real.pi_pos.le]; ring

lemma continuous_pt : Continuous (pt n) := by
  have h : Continuous fun s : Sig => (s, (0 : ℝ)) := continuous_id.prodMk continuous_const
  have h2 := (continuous_piece (n := n)).comp h
  have e : pt n = (fun p : Sig × ℝ => piece (n := n) p.1 p.2) ∘ fun s : Sig => (s, (0 : ℝ)) := by
    funext s
    simp only [Function.comp_apply, pt]
  rw [e]
  exact h2

lemma pt_injective : Function.Injective (pt n) := by
  intro s r h
  have h2 : G s = G r := by rw [← pt_e2 (n := n), ← pt_e2 (n := n), h]
  have h3 : G (sh 1 s) = G (sh 1 r) := by
    have : G (sh 1 s) - G s = G (sh 1 r) - G r := by
      rw [← pt_e3 (n := n), ← pt_e3 (n := n), h]
    linarith
  have key : ∀ k : ℤ, G (sh k s) = G (sh k r) ∧ G (sh (k + 1) s) = G (sh (k + 1) r) := by
    intro k
    induction k using Int.induction_on with
    | zero => rw [sh_zero, sh_zero, zero_add]; exact ⟨h2, h3⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have a := kick_G_succ (sh k s)
      have b := kick_G_succ (sh k r)
      simp only [sh_sh] at a b
      rw [add_comm 1 (k : ℤ), add_comm 2 (k : ℤ)] at a b
      have e : (k : ℤ) + 1 + 1 = k + 2 := by ring
      rw [e]
      rw [ih.1, ih.2] at a
      linarith
    | pred k ih =>
      have a := kick_G (sh (-k) s)
      have b := kick_G (sh (-k) r)
      simp only [sh_sh] at a b
      have e1 : (1 : ℤ) + -k = -k + 1 := by ring
      have e2 : (-1 : ℤ) + -k = -k - 1 := by ring
      rw [e1, e2] at a b
      rw [ih.1, ih.2] at a
      have e : (-(k : ℤ) - 1) + 1 = -k := by ring
      rw [e]
      exact ⟨by linarith, ih.1⟩
  funext k
  have hk := (key k).1
  have e1 : sh k s 0 = s k := by simp [sh]
  have e2 : sh k r 0 = r k := by simp [sh]
  cases hs : s k <;> cases hr : r k
  · rfl
  · have a := G_false (e1.trans hs)
    have b := G_true (e2.trans hr)
    linarith
  · have a := G_true (e1.trans hs)
    have b := G_false (e2.trans hr)
    linarith
  · rfl

theorem hasHorseshoe_field : HasHorseshoe (field n) := by
  have hemb : IsEmbedding (pt n) :=
    (continuous_pt.isClosedEmbedding pt_injective).isEmbedding
  let e : Sig ≃ₜ range (pt n) := hemb.toHomeomorph
  have he : ∀ s, (e s : Pt (n + 4)) = pt n s := fun s => rfl
  refine ⟨range (pt n), 2 * Real.pi, fun p => e (shift (e.symm p)),
    ⟨isCompact_range continuous_pt, Real.two_pi_pos, ?_⟩, e.symm, fun p => ?_⟩
  · obtain ⟨C, hC⟩ := orbit_bounded (n := n)
    refine ⟨C, fun p => ⟨orbit (e.symm p), isSol_orbit _, ?_, ?_, hC _, fun y hy hy0 => ?_⟩⟩
    · have h := orbit_eq (n := n) (e.symm p) 0 (t := 0) (by simp) (by
        simpa using Real.two_pi_pos.le)
      rw [h, sh_zero, Int.cast_zero, zero_mul, sub_zero]
      have : (e (e.symm p) : Pt (n + 4)) = pt n (e.symm p) := he _
      rw [e.apply_symm_apply] at this
      exact this.symm
    · have h := orbit_eq (n := n) (e.symm p) 1 (t := 2 * Real.pi) (by simp) (by
        push_cast; linarith [Real.two_pi_pos])
      rw [h, Int.cast_one, one_mul, sub_self]
      rfl
    · refine sol_unique (contDiff_field.of_le (by exact_mod_cast le_top)) hy (isSol_orbit _) ?_
      have h := orbit_eq (n := n) (e.symm p) 0 (t := 0) (by simp) (by
        simpa using Real.two_pi_pos.le)
      rw [h, sh_zero, Int.cast_zero, zero_mul, sub_zero, hy0]
      have : (e (e.symm p) : Pt (n + 4)) = pt n (e.symm p) := he _
      rw [e.apply_symm_apply] at this
      exact this
  · exact e.symm_apply_apply _

/-! ## Main theorems -/

/-- In every dimension `N = n + 4 ≥ 4` there is a `C^∞` system with exactly one fixed point,
all of whose solutions have `N - 2` components of the kind listed in Criterion 1, and which has a
bounded horseshoe and is chaotic in the sense of Devaney. -/
theorem counterexample (n : ℕ) : ∃ f : Pt (n + 4) → Pt (n + 4),
    ContDiff ℝ (⊤ : ℕ∞) f ∧ isolatedFixedPoints f = {0} ∧ NoClusterPoints f ∧
    AllSolutionsTame f ∧ HasHorseshoe f ∧ IsDevaneyChaotic f :=
  ⟨field n, contDiff_field, isolatedFixedPoints_field, noClusterPoints_field,
    allSolutionsTame_field, hasHorseshoe_field, hasHorseshoe_field.isDevaneyChaotic⟩

/-- Criterion 1 is false in every dimension `N > 3`, with "chaos" read as a horseshoe, as Devaney
chaos, or as any property that is implied by one of the two. -/
theorem criterion1_false (N : ℕ) (hN : 3 < N) (Chaotic : (Pt N → Pt N) → Prop)
    (h : ∀ f, HasHorseshoe f → IsDevaneyChaotic f → Chaotic f) : ¬ Criterion1 N Chaotic := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 4 := ⟨N - 4, by omega⟩
  obtain ⟨f, hf, -, hc, ht, hh, hd⟩ := counterexample n
  exact fun hcrit => hcrit f hf.continuous hc ht (h f hh hd)

theorem criterion1_false_horseshoe (N : ℕ) (hN : 3 < N) : ¬ Criterion1 N HasHorseshoe :=
  criterion1_false N hN _ fun _ h _ => h

theorem criterion1_false_devaney (N : ℕ) (hN : 3 < N) : ¬ Criterion1 N IsDevaneyChaotic :=
  criterion1_false N hN _ fun _ _ h => h

/-! ## Sanity checks of the definitions -/

/-- The hypothesis "every maximal solution ..." is not vacuous: maximal solutions exist. -/
theorem isMaximalSol_orbit (s : Sig) : IsMaximalSol (field n) univ (orbit s) :=
  ⟨isOpen_univ, ordConnected_univ, univ_nonempty, isSol_orbit s,
    fun _ _ _ _ _ _ _ => subset_univ _⟩

lemma eq_id_of_zero {Λ : Set (Pt N)} {T : ℝ} {P : Λ → Λ}
    (h : IsBoundedReturnMap (0 : Pt N → Pt N) Λ T P) (p : Λ) : P p = p := by
  obtain ⟨C, hC⟩ := h.flow
  obtain ⟨x, hx, h0, hT, -, -⟩ := hC p
  have hd : ∀ t, HasDerivAt x 0 t := fun t => hx t (mem_univ t)
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) T 0
  exact Subtype.ext (by rw [← hT, this, h0])

/-- The two notions of chaos are not satisfied by every system: the system `x' = 0` has
neither property. -/
theorem zero_not_hasHorseshoe : ¬ HasHorseshoe (0 : Pt N → Pt N) := by
  rintro ⟨Λ, T, P, hP, e, he⟩
  have h := he (e.symm fun k => decide (k = 0))
  rw [eq_id_of_zero hP, e.apply_symm_apply] at h
  have := congrFun h 0
  simp [shift] at this

theorem zero_not_isDevaneyChaotic : ¬ IsDevaneyChaotic (0 : Pt N → Pt N) := by
  rintro ⟨Λ, T, P, hP, hinf, -, -, -, δ, hδ, h⟩
  obtain ⟨p, hp⟩ := hinf.nonempty
  obtain ⟨q, hq, m, hm⟩ := h ⟨p, hp⟩ _ (Metric.ball_mem_nhds _ hδ)
  have hid : P = id := funext fun p => eq_id_of_zero hP p
  rw [hid, iterate_id, id, id, dist_comm] at hm
  exact absurd (Metric.mem_ball.1 hq) (not_lt.2 hm)

end

end HeidelZhang
