import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.SpecificLimits.Normed

open scoped ENNReal
open Filter Topology

namespace ConnesUniform

universe u v w

/-- `A` is a dual Banach algebra with predual `V`: as a Banach space `A` is the dual of `V`, and
multiplication is separately weak*-continuous (equivalently, `V ⊆ A*` is a closed submodule). -/
structure DualBanachAlgebra (𝕜 : Type*) [RCLike 𝕜] (A : Type u) [NonUnitalNormedRing A]
    [NormedSpace 𝕜 A] (V : Type w) [NormedAddCommGroup V] [NormedSpace 𝕜 V] where
  /-- the identification `A = V*` -/
  toDual : A ≃L[𝕜] StrongDual 𝕜 V
  mul_left_cont : ∀ a : A, Continuous fun x : WeakDual 𝕜 V =>
    StrongDual.toWeakDual (toDual (a * toDual.symm (WeakDual.toStrongDual x)))
  mul_right_cont : ∀ a : A, Continuous fun x : WeakDual 𝕜 V =>
    StrongDual.toWeakDual (toDual (toDual.symm (WeakDual.toStrongDual x) * a))

section
variable {𝕜 : Type*} [RCLike 𝕜] {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- The weak* topology of `A = V*`. -/
@[reducible] noncomputable def DualBanachAlgebra.wstar (S : DualBanachAlgebra 𝕜 A V) :
    TopologicalSpace A :=
  TopologicalSpace.induced (fun a => StrongDual.toWeakDual (S.toDual a)) inferInstance

/-- A weak*-continuous linear functional on `A = V*` is evaluation at an element of `V`. -/
theorem DualBanachAlgebra.exists_eval (S : DualBanachAlgebra 𝕜 A V) (f : A →ₗ[𝕜] 𝕜)
    (hf : Continuous[S.wstar, inferInstance] f) : ∃ v : V, ∀ a, f a = S.toDual a v := by
  let g : WeakDual 𝕜 V →ₗ[𝕜] 𝕜 :=
    f ∘ₗ (S.toDual.symm.toLinearMap) ∘ₗ (WeakDual.toStrongDual (𝕜 := 𝕜) (E := V)).toLinearMap
  have hg : Continuous g := by
    have h1 : Continuous[inferInstance, S.wstar]
        (fun x : WeakDual 𝕜 V => S.toDual.symm (WeakDual.toStrongDual x)) := by
      refine continuous_induced_rng.2 ?_
      have : ((fun a => StrongDual.toWeakDual (S.toDual a)) ∘
          fun x : WeakDual 𝕜 V => S.toDual.symm (WeakDual.toStrongDual x)) = id := by
        funext x; simp
      rw [this]; exact continuous_id
    exact @Continuous.comp _ _ _ _ S.wstar _ _ _ hf h1
  obtain ⟨v, hv⟩ := LinearMap.dualEmbedding_surjective (topDualPairing 𝕜 V)
    (⟨g, hg⟩ : WeakBilin (topDualPairing 𝕜 V) →L[𝕜] 𝕜)
  refine ⟨v, fun a => ?_⟩
  have := congrArg (fun k : WeakBilin (topDualPairing 𝕜 V) →L[𝕜] 𝕜 =>
    k (StrongDual.toWeakDual (S.toDual a))) hv
  have h2 : g (StrongDual.toWeakDual (S.toDual a)) = f a := by simp [g]
  rw [← h2]
  exact this.symm

theorem DualBanachAlgebra.continuous_eval (S : DualBanachAlgebra 𝕜 A V) (v : V) :
    Continuous[S.wstar, inferInstance] (fun a => S.toDual a v) := by
  have h : Continuous (fun x : WeakDual 𝕜 V => x v) := WeakDual.eval_continuous v
  exact @Continuous.comp _ _ _ S.wstar _ _ _ _ h continuous_induced_dom

end

/-- A Banach `A`-bimodule `W` (bounded bilinear actions, not assumed contractive or unital). -/
structure Bimodule (𝕜 : Type*) [RCLike 𝕜] (A : Type u) [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
    (W : Type v) [NormedAddCommGroup W] [NormedSpace 𝕜 W] where
  /-- `l a w = a · w` -/
  l : A →L[𝕜] W →L[𝕜] W
  /-- `r a w = w · a` -/
  r : A →L[𝕜] W →L[𝕜] W
  l_mul : ∀ a b w, l (a * b) w = l a (l b w)
  r_mul : ∀ a b w, r (a * b) w = r b (r a w)
  l_r : ∀ a b w, l a (r b w) = r b (l a w)

section
variable {𝕜 : Type*} [RCLike 𝕜] {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {W : Type v} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- Left action on the dual module `E = W*`: `(a · x)(w) = x(w · a)`. -/
def Bimodule.dl (M : Bimodule 𝕜 A W) (a : A) (x : StrongDual 𝕜 W) : StrongDual 𝕜 W :=
  x.comp (M.r a)

/-- Right action on the dual module `E = W*`: `(x · a)(w) = x(a · w)`. -/
def Bimodule.dr (M : Bimodule 𝕜 A W) (x : StrongDual 𝕜 W) (a : A) : StrongDual 𝕜 W :=
  x.comp (M.l a)

/-- The dual bimodule `E = W*` is normal: both module actions `A → E` are weak*-continuous. -/
def Normal (S : DualBanachAlgebra 𝕜 A V) (M : Bimodule 𝕜 A W) : Prop :=
  ∀ x : StrongDual 𝕜 W,
    Continuous[S.wstar, inferInstance] (fun a => StrongDual.toWeakDual (M.dl a x)) ∧
    Continuous[S.wstar, inferInstance] (fun a => StrongDual.toWeakDual (M.dr x a))

/-- `D : A → E = W*` is a derivation: `D(ab) = D(a) · b + a · D(b)`. -/
def IsDerivation (M : Bimodule 𝕜 A W) (D : A →L[𝕜] StrongDual 𝕜 W) : Prop :=
  ∀ a b, D (a * b) = M.dr (D a) b + M.dl a (D b)

/-- `D : A → E = W*` is weak*-weak* continuous. -/
def WStarCont (S : DualBanachAlgebra 𝕜 A V) (D : A →L[𝕜] StrongDual 𝕜 W) : Prop :=
  Continuous[S.wstar, inferInstance] (fun a => StrongDual.toWeakDual (D a))

/-- The inner derivation `ad_x(a) = a · x - x · a`. -/
noncomputable def Bimodule.ad (M : Bimodule 𝕜 A W) (x : StrongDual 𝕜 W) :
    A →L[𝕜] StrongDual 𝕜 W :=
  (ContinuousLinearMap.compL 𝕜 W W 𝕜 x).comp M.r - (ContinuousLinearMap.compL 𝕜 W W 𝕜 x).comp M.l

theorem Bimodule.ad_apply (M : Bimodule 𝕜 A W) (x : StrongDual 𝕜 W) (a : A) :
    M.ad x a = M.dl a x - M.dr x a := rfl

theorem Bimodule.ad_apply' (M : Bimodule 𝕜 A W) (x : StrongDual 𝕜 W) (a : A) (w : W) :
    M.ad x a w = x (M.r a w) - x (M.l a w) := rfl

/-- Connes amenability: every weak*-continuous derivation into a normal dual Banach
`A`-bimodule `E = W*` is inner. -/
def ConnesAmenable (S : DualBanachAlgebra 𝕜 A V) : Prop :=
  ∀ (W : Type v) [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    (M : Bimodule 𝕜 A W), Normal S M → ∀ D : A →L[𝕜] StrongDual 𝕜 W,
      IsDerivation M D → WStarCont S D → ∃ x : StrongDual 𝕜 W, ∀ a, D a = M.dl a x - M.dr x a

/-- Uniform approximate Connes amenability: every such derivation is a limit of inner derivations,
uniformly on the unit ball of `A`. -/
def UniformlyApproxConnesAmenable (S : DualBanachAlgebra 𝕜 A V) : Prop :=
  ∀ (W : Type v) [NormedAddCommGroup W] [NormedSpace 𝕜 W] [CompleteSpace W]
    (M : Bimodule 𝕜 A W), Normal S M → ∀ D : A →L[𝕜] StrongDual 𝕜 W,
      IsDerivation M D → WStarCont S D → ∀ ε > 0, ∃ x : StrongDual 𝕜 W,
        ∀ a, ‖a‖ ≤ 1 → ‖D a - (M.dl a x - M.dr x a)‖ ≤ ε

theorem wstarCont_iff (S : DualBanachAlgebra 𝕜 A V) (D : A →L[𝕜] StrongDual 𝕜 W) :
    WStarCont S D ↔ ∀ w : W, ∃ v : V, ∀ a, D a w = S.toDual a v := by
  constructor
  · intro h w
    refine S.exists_eval ((ContinuousLinearMap.apply 𝕜 𝕜 w).comp D).toLinearMap ?_
    have h1 : Continuous (fun x : WeakDual 𝕜 W => x w) := WeakDual.eval_continuous w
    have h2 : Continuous[S.wstar, inferInstance] (fun a => D a w) :=
      @Continuous.comp _ _ _ S.wstar _ _ (fun a => StrongDual.toWeakDual (D a))
        (fun x : WeakDual 𝕜 W => x w) h1 h
    exact h2
  · intro h
    refine @WeakDual.continuous_of_continuous_eval A 𝕜 W _ _ _ _ _ _ _ S.wstar _ fun w => ?_
    obtain ⟨v, hv⟩ := h w
    have := S.continuous_eval v
    refine (@continuous_congr _ _ S.wstar _ _ _ fun a => ?_).2 this
    exact hv a

theorem normal_iff (S : DualBanachAlgebra 𝕜 A V) (M : Bimodule 𝕜 A W) :
    Normal S M ↔ ∀ (x : StrongDual 𝕜 W) (w : W),
      (∃ v : V, ∀ a, x (M.r a w) = S.toDual a v) ∧ (∃ v : V, ∀ a, x (M.l a w) = S.toDual a v) := by
  have e1 : ∀ x, Continuous[S.wstar, inferInstance] (fun a => StrongDual.toWeakDual (M.dl a x)) ↔
      ∀ w, ∃ v : V, ∀ a, x (M.r a w) = S.toDual a v := fun x =>
    wstarCont_iff S ((ContinuousLinearMap.compL 𝕜 W W 𝕜 x).comp M.r)
  have e2 : ∀ x, Continuous[S.wstar, inferInstance] (fun a => StrongDual.toWeakDual (M.dr x a)) ↔
      ∀ w, ∃ v : V, ∀ a, x (M.l a w) = S.toDual a v := fun x =>
    wstarCont_iff S ((ContinuousLinearMap.compL 𝕜 W W 𝕜 x).comp M.l)
  simp only [Normal, e1, e2, ← forall_and]

theorem isDerivation_iff (M : Bimodule 𝕜 A W) (D : A →L[𝕜] StrongDual 𝕜 W) :
    IsDerivation M D ↔ ∀ a b w, D (a * b) w = D a (M.l b w) + D b (M.r a w) := by
  simp only [IsDerivation, ContinuousLinearMap.ext_iff]
  rfl

theorem isDerivation_ad (M : Bimodule 𝕜 A W) (x : StrongDual 𝕜 W) : IsDerivation M (M.ad x) := by
  rw [isDerivation_iff]
  intro a b w
  simp only [M.ad_apply', M.l_mul, M.r_mul, M.l_r]
  ring

theorem wstarCont_ad (S : DualBanachAlgebra 𝕜 A V) (M : Bimodule 𝕜 A W) (h : Normal S M)
    (x : StrongDual 𝕜 W) : WStarCont S (M.ad x) := by
  rw [wstarCont_iff]
  intro w
  obtain ⟨⟨v, hv⟩, ⟨u, hu⟩⟩ := (normal_iff S M).1 h x w
  exact ⟨v - u, fun a => by rw [M.ad_apply', hv, hu, map_sub]⟩

end

/-! ### The `ℓ¹`-sum of countably many copies of a predual module -/

section
variable {𝕜 : Type*} [RCLike 𝕜] {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  {V : Type w} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {W : Type v} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- `ℓ¹(ℕ, W)`. -/
abbrev L1 (W : Type v) [NormedAddCommGroup W] := lp (fun _ : ℕ => W) 1

theorem summ (w : L1 W) : Summable fun n => ‖w n‖ := by
  simpa using (lp.memℓp w).summable (by simp)

theorem norm1 (w : L1 W) : ‖w‖ = ∑' n, ‖w n‖ := by
  rw [lp.norm_eq_tsum_rpow (by simp)]; simp

theorem mem1 {w : ℕ → W} (h : Summable fun n => ‖w n‖) : Memℓp w 1 :=
  memℓp_gen (by simpa using h)

theorem ext1_key (T : A →L[𝕜] W →L[𝕜] W) (a : A) (w : L1 W) :
    Summable fun n => ‖T a (w n)‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (T a).le_opNorm (w n))
    ((summ w).mul_left ‖T a‖)

/-- Coordinatewise extension of a bounded bilinear map to `ℓ¹(ℕ, W)`. -/
noncomputable def ext1 (T : A →L[𝕜] W →L[𝕜] W) : A →L[𝕜] L1 W →L[𝕜] L1 W :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ 𝕜
    (fun (a : A) (w : L1 W) => (⟨fun n => T a (w n), mem1 (ext1_key T a w)⟩ : L1 W))
    (fun a b w => by ext n; simp; rfl)
    (fun c a w => by ext n; simp)
    (fun a w z => by ext n; simp; rfl)
    (fun c a w => by ext n; simp)) ‖T‖ (fun a w => by
      rw [norm1, norm1, ← tsum_mul_left]
      exact (ext1_key T a w).tsum_le_tsum (fun n => T.le_opNorm₂ a (w n)) ((summ w).mul_left _))

theorem ext1_apply (T : A →L[𝕜] W →L[𝕜] W) (a : A) (w : L1 W) (n : ℕ) :
    ext1 T a w n = T a (w n) := rfl

/-- The `ℓ¹`-sum of copies of a bimodule; its dual is the `ℓ^∞`-sum of copies of the dual. -/
noncomputable def Bimodule.l1 (M : Bimodule 𝕜 A W) : Bimodule 𝕜 A (L1 W) where
  l := ext1 M.l
  r := ext1 M.r
  l_mul a b w := by ext n; simp [ext1_apply, M.l_mul]
  r_mul a b w := by ext n; simp [ext1_apply, M.r_mul]
  l_r a b w := by ext n; simp [ext1_apply, M.l_r]

/-- `D` is bounded by `C` as a bilinear form on `A × W`. -/
def Bdd (D : A →L[𝕜] StrongDual 𝕜 W) (C : ℝ) : Prop := ∀ a w, ‖D a w‖ ≤ C * ‖a‖ * ‖w‖

theorem sumD_bd (D : ℕ → A →L[𝕜] StrongDual 𝕜 W) (hD : ∀ n, Bdd (D n) 1) (a : A) (w : L1 W)
    (n : ℕ) : ‖D n a (w n)‖ ≤ ‖a‖ * ‖w n‖ := by
  simpa using hD n a (w n)

theorem sumD_summable (D : ℕ → A →L[𝕜] StrongDual 𝕜 W) (hD : ∀ n, Bdd (D n) 1) (a : A)
    (w : L1 W) : Summable fun n => D n a (w n) :=
  Summable.of_norm_bounded ((summ w).mul_left ‖a‖) (sumD_bd D hD a w)

/-- The map into the dual of the `ℓ¹`-sum given by a bounded sequence of maps. -/
noncomputable def sumD (D : ℕ → A →L[𝕜] StrongDual 𝕜 W) (hD : ∀ n, Bdd (D n) 1) :
    A →L[𝕜] StrongDual 𝕜 (L1 W) :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ 𝕜
    (fun (a : A) (w : L1 W) => ∑' n, D n a (w n))
    (fun a b w => by
      rw [← (sumD_summable D hD a w).tsum_add (sumD_summable D hD b w)]; simp)
    (fun c a w => by
      rw [smul_eq_mul, ← tsum_mul_left]; simp)
    (fun a w z => by
      rw [← (sumD_summable D hD a w).tsum_add (sumD_summable D hD a z)]; simp)
    (fun c a w => by
      rw [smul_eq_mul, ← tsum_mul_left]; simp)) 1 (fun a w => by
      rw [one_mul]
      change ‖∑' n, D n a (w n)‖ ≤ _
      refine (tsum_of_norm_bounded ((summ w).mul_left ‖a‖).hasSum (sumD_bd D hD a w)).trans ?_
      rw [norm1, tsum_mul_left])

theorem sumD_apply (D : ℕ → A →L[𝕜] StrongDual 𝕜 W) (hD : ∀ n, Bdd (D n) 1) (a : A) (w : L1 W) :
    sumD D hD a w = ∑' n, D n a (w n) := rfl

/-- If each coordinate functional is evaluation at an element of `V`, with a summable bound, then
the sum is evaluation at an element of `V`. -/
theorem exists_eval_tsum [CompleteSpace V] (S : DualBanachAlgebra 𝕜 A V) (f : ℕ → A →L[𝕜] 𝕜)
    (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n) (hc : Summable c) (hf : ∀ n a, ‖f n a‖ ≤ ‖a‖ * c n)
    (h : ∀ n, ∃ v : V, ∀ a, f n a = S.toDual a v) :
    ∃ v : V, ∀ a, ∑' n, f n a = S.toDual a v := by
  choose v hv using h
  obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : StrongDual 𝕜 V, ‖S.toDual.symm φ‖ ≤ C * ‖φ‖ :=
    ⟨_, ContinuousLinearMap.opNorm_nonneg _,
      (S.toDual.symm : StrongDual 𝕜 V →L[𝕜] A).le_opNorm⟩
  have hb : ∀ n, ‖v n‖ ≤ C * c n := by
    intro n
    refine NormedSpace.norm_le_dual_bound 𝕜 (v n) (mul_nonneg hC0 (hc0 n)) ?_
    intro φ
    have h1 := hv n (S.toDual.symm φ)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [← h1]
    refine (hf n _).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right (hC φ) (hc0 n)]
  have hs : Summable v := Summable.of_norm_bounded (hc.mul_left _) hb
  refine ⟨∑' n, v n, fun a => ?_⟩
  rw [(S.toDual a).map_tsum hs]
  exact tsum_congr fun n => hv n a

theorem normal_l1 [CompleteSpace V] (S : DualBanachAlgebra 𝕜 A V) (M : Bimodule 𝕜 A W)
    (h : Normal S M) : Normal S M.l1 := by
  rw [normal_iff] at h ⊢
  intro x w
  have coord : ∀ w : L1 W, x w = ∑' n, x (lp.single 1 n (w n)) := fun w =>
    ((lp.hasSum_single (by simp) w).mapL x).tsum_eq.symm
  have main : ∀ T : A →L[𝕜] W →L[𝕜] W,
      (∀ (y : StrongDual 𝕜 W) (z : W), ∃ v : V, ∀ a, y (T a z) = S.toDual a v) →
      ∃ v : V, ∀ a, x (ext1 T a w) = S.toDual a v := by
    intro T hT
    let y : ℕ → StrongDual 𝕜 W := fun n =>
      x.comp (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => W) 1 n)
    let f : ℕ → A →L[𝕜] 𝕜 := fun n =>
      (y n).comp ((ContinuousLinearMap.apply 𝕜 W (w n)).comp T)
    obtain ⟨v, hv⟩ := exists_eval_tsum S f (fun n => ‖x‖ * ‖T‖ * ‖w n‖)
      (fun n => by positivity) ((summ w).mul_left _)
      (fun n a => by
        have h1 : f n a = x (lp.single 1 n (T a (w n))) := rfl
        rw [h1]
        refine (x.le_opNorm _).trans ?_
        rw [lp.norm_single (by simp)]
        have := T.le_opNorm₂ a (w n)
        nlinarith [mul_le_mul_of_nonneg_left this (norm_nonneg x)])
      (fun n => hT (y n) (w n))
    refine ⟨v, fun a => ?_⟩
    rw [← hv a, coord]
    rfl
  exact ⟨main M.r fun y z => (h y z).1, main M.l fun y z => (h y z).2⟩

/-- **Uniform constant.** Under uniform approximate Connes amenability, for each normal dual
bimodule there is a `K` such that every contractive weak*-continuous derivation is within `1/2` of
an inner derivation implemented by an element of norm at most `K`. -/
theorem exists_const [CompleteSpace V] [CompleteSpace W] (S : DualBanachAlgebra 𝕜 A V)
    (hU : UniformlyApproxConnesAmenable.{u, v, w} S) (M : Bimodule 𝕜 A W) (hM : Normal S M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ D : A →L[𝕜] StrongDual 𝕜 W, IsDerivation M D → WStarCont S D → Bdd D 1 →
      ∃ x : StrongDual 𝕜 W, ‖x‖ ≤ K ∧ ∀ a w, ‖D a w - M.ad x a w‖ ≤ 1 / 2 * ‖a‖ * ‖w‖ := by
  by_contra hcon
  push Not at hcon
  choose D hD1 hD2 hD3 hD4 using fun n : ℕ => hcon n n.cast_nonneg
  have hder : IsDerivation M.l1 (sumD D hD3) := by
    rw [isDerivation_iff]
    intro a b w
    rw [sumD_apply, sumD_apply, sumD_apply,
      ← (sumD_summable D hD3 a _).tsum_add (sumD_summable D hD3 b _)]
    refine tsum_congr fun n => ?_
    exact (isDerivation_iff M (D n)).1 (hD1 n) a b (w n)
  have hw : WStarCont S (sumD D hD3) := by
    rw [wstarCont_iff]
    intro w
    exact exists_eval_tsum S
      (fun n => (ContinuousLinearMap.apply 𝕜 𝕜 (w n)).comp (D n)) (fun n => ‖w n‖)
      (fun n => norm_nonneg _) (summ w) (fun n a => sumD_bd D hD3 a w n)
      (fun n => (wstarCont_iff S (D n)).1 (hD2 n) (w n))
  obtain ⟨x, hx⟩ := hU (L1 W) M.l1 (normal_l1 S M hM) (sumD D hD3) hder hw (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_ge ‖x‖
  let y : StrongDual 𝕜 W := x.comp (lp.singleContinuousLinearMap 𝕜 (fun _ : ℕ => W) 1 n)
  have hy : ‖y‖ ≤ n := by
    refine ContinuousLinearMap.opNorm_le_bound _ n.cast_nonneg fun z => ?_
    have h1 : y z = x (lp.single 1 n z) := rfl
    rw [h1]
    refine (x.le_opNorm _).trans ?_
    rw [lp.norm_single (by simp)]
    exact mul_le_mul_of_nonneg_right hn (norm_nonneg z)
  obtain ⟨a, z, haz⟩ := hD4 n y hy
  -- evaluate the uniform estimate at the unit vector in direction `a` and at `single n z`
  have e1 : ∀ b, sumD D hD3 b (lp.single 1 n z) = D n b z := by
    intro b
    rw [sumD_apply, tsum_eq_single n]
    · simp
    · intro m hm
      rw [lp.single_apply_ne _ _ _ hm, map_zero]
  have e2 : ∀ (T : A →L[𝕜] W →L[𝕜] W) b, ext1 T b (lp.single 1 n z) = lp.single 1 n (T b z) := by
    intro T b
    ext m
    rw [ext1_apply]
    by_cases hm : m = n
    · subst hm; simp
    · rw [lp.single_apply_ne _ _ _ hm, lp.single_apply_ne _ _ _ hm, map_zero]
  have e3 : ∀ b, (sumD D hD3 b - (M.l1.dl b x - M.l1.dr x b)) (lp.single 1 n z)
      = D n b z - M.ad y b z := by
    intro b
    change sumD D hD3 b (lp.single 1 n z) -
      (x (ext1 M.r b (lp.single 1 n z)) - x (ext1 M.l b (lp.single 1 n z))) = _
    rw [e1, e2, e2]
    rfl
  have h1 : ∀ b : A, ‖b‖ ≤ 1 → ‖D n b z - M.ad y b z‖ ≤ 1 / 2 * ‖z‖ := by
    intro b hb
    have := (ContinuousLinearMap.le_opNorm (sumD D hD3 b - (M.l1.dl b x - M.l1.dr x b))
      (lp.single (E := fun _ : ℕ => W) 1 n z)).trans
      (mul_le_mul_of_nonneg_right (hx b hb) (norm_nonneg _))
    rwa [lp.norm_single (by simp), e3] at this
  rcases (norm_nonneg a).eq_or_lt with ha | ha
  · have : a = 0 := norm_eq_zero.1 ha.symm
    subst this
    simp at haz
  · set c : 𝕜 := ((‖a‖⁻¹ : ℝ) : 𝕜)
    have hc : ‖c‖ = ‖a‖⁻¹ := by simp [c]
    have h2 := h1 (c • a) (by rw [norm_smul, hc, inv_mul_cancel₀ ha.ne'])
    have h3 : D n (c • a) z - M.ad y (c • a) z = c * (D n a z - M.ad y a z) := by
      rw [map_smul, map_smul, mul_sub]; rfl
    rw [h3, norm_mul, hc, inv_mul_le_iff₀ ha] at h2
    linarith

/-- **Main theorem** (answer to Question 3.3). A dual Banach algebra is uniformly approximately
Connes amenable if and only if it is Connes amenable. -/
theorem uniformlyApprox_iff [CompleteSpace V] (S : DualBanachAlgebra 𝕜 A V) :
    UniformlyApproxConnesAmenable.{u, v, w} S ↔ ConnesAmenable.{u, v, w} S := by
  constructor
  · intro hU W _ _ _ M hM D hD hDw
    obtain ⟨K, hK0, hK⟩ := exists_const S hU M hM
    obtain ⟨C, hC0, hC⟩ : ∃ C : ℝ, 0 < C ∧ Bdd D C := by
      refine ⟨‖D‖ + 1, by have := D.opNorm_nonneg; linarith, fun a w => ?_⟩
      refine ((D a).le_opNorm w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
      have := D.le_opNorm a
      nlinarith [norm_nonneg a]
    have step : ∀ (n : ℕ) (D : {D : A →L[𝕜] StrongDual 𝕜 W //
          IsDerivation M D ∧ WStarCont S D ∧ Bdd D (C * (1 / 2) ^ n)}),
        ∃ x : StrongDual 𝕜 W, ‖x‖ ≤ K * (C * (1 / 2) ^ n) ∧
          ∀ a w, ‖D.1 a w - M.ad x a w‖ ≤ C * (1 / 2) ^ (n + 1) * ‖a‖ * ‖w‖ := by
      rintro n ⟨D, h1, h2, h3⟩
      set t : ℝ := C * (1 / 2) ^ n
      have ht : 0 < t := by positivity
      set c : 𝕜 := ((t⁻¹ : ℝ) : 𝕜)
      have hc : ‖c‖ = t⁻¹ := by
        simp only [c, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 ht)]
      have hc0 : c ≠ 0 := by rw [← norm_pos_iff, hc]; positivity
      obtain ⟨x, hx1, hx2⟩ := hK (c • D)
        (by rw [isDerivation_iff] at h1 ⊢
            intro a b w
            change c * D (a * b) w = c * D a (M.l b w) + c * D b (M.r a w)
            rw [h1, mul_add])
        (by rw [wstarCont_iff] at h2 ⊢
            intro w
            obtain ⟨v, hv⟩ := h2 w
            refine ⟨c • v, fun a => ?_⟩
            rw [map_smul, ← hv a]; rfl)
        (by intro a w
            change ‖c * D a w‖ ≤ _
            rw [norm_mul, hc, one_mul, inv_mul_le_iff₀ ht, ← mul_assoc]
            exact h3 a w)
      refine ⟨c⁻¹ • x, ?_, fun a w => ?_⟩
      · rw [norm_smul, norm_inv, hc, inv_inv, mul_comm]
        exact mul_le_mul_of_nonneg_right hx1 ht.le
      · have e : D a w - M.ad (c⁻¹ • x) a w = c⁻¹ * ((c • D) a w - M.ad x a w) := by
          rw [M.ad_apply', M.ad_apply']
          change D a w - (c⁻¹ * x (M.r a w) - c⁻¹ * x (M.l a w)) =
            c⁻¹ * (c * D a w - (x (M.r a w) - x (M.l a w)))
          rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hc0]
          ring
        rw [e, norm_mul, norm_inv, hc, inv_inv]
        have := mul_le_mul_of_nonneg_left (hx2 a w) ht.le
        refine this.trans (le_of_eq ?_)
        simp only [t]
        ring
    choose X hX1 hX2 using step
    let E : ∀ n : ℕ, {D : A →L[𝕜] StrongDual 𝕜 W //
        IsDerivation M D ∧ WStarCont S D ∧ Bdd D (C * (1 / 2) ^ n)} := fun n =>
      Nat.rec ⟨D, hD, hDw, by simpa using hC⟩ (fun n D => ⟨D.1 - M.ad (X n D), by
        refine ⟨?_, ?_, hX2 n D⟩
        · have h1 := (isDerivation_iff M _).1 D.2.1
          have h2 := (isDerivation_iff M _).1 (isDerivation_ad M (X n D))
          rw [isDerivation_iff]
          intro a b w
          change D.1 (a * b) w - M.ad (X n D) (a * b) w =
            (D.1 a (M.l b w) - M.ad (X n D) a (M.l b w)) +
            (D.1 b (M.r a w) - M.ad (X n D) b (M.r a w))
          rw [h1, h2]
          ring
        · have h1 := (wstarCont_iff S _).1 D.2.2.1
          have h2 := (wstarCont_iff S _).1 (wstarCont_ad S M hM (X n D))
          rw [wstarCont_iff]
          intro w
          obtain ⟨v, hv⟩ := h1 w
          obtain ⟨u, hu⟩ := h2 w
          refine ⟨v - u, fun a => ?_⟩
          change D.1 a w - M.ad (X n D) a w = _
          rw [hv, hu, map_sub]⟩) n
    have hEs : ∀ n a w, (E (n + 1)).1 a w = (E n).1 a w - M.ad (X n (E n)) a w := fun n a w => rfl
    have hsum : Summable fun n => X n (E n) :=
      Summable.of_norm_bounded
        (((summable_geometric_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).mul_left C).mul_left K)
        (fun n => hX1 n (E n))
    refine ⟨∑' n, X n (E n), fun a => ?_⟩
    rw [← M.ad_apply]
    ext w
    have hpart : ∀ N, ∑ n ∈ Finset.range N, M.ad (X n (E n)) a w = D a w - (E N).1 a w := by
      intro N
      induction N with
      | zero => simp [E]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, hEs]
        ring
    have hlim0 : Tendsto (fun N => (E N).1 a w) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun N => (E N).2.2.2 a w) ?_
      have := ((((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul C).mul_const ‖a‖).mul_const ‖w‖)
      simpa using this
    have hlim1 : Tendsto (fun N => ∑ n ∈ Finset.range N, M.ad (X n (E n)) a w) atTop
        (𝓝 (D a w)) := by
      simp only [hpart]
      simpa using (tendsto_const_nhds (x := D a w)).sub hlim0
    have hlim2 : Tendsto (fun N => ∑ n ∈ Finset.range N, M.ad (X n (E n)) a w) atTop
        (𝓝 (M.ad (∑' n, X n (E n)) a w)) := by
      have h1 := (hsum.hasSum.mapL (ContinuousLinearMap.apply 𝕜 𝕜 (M.r a w))).tendsto_sum_nat
      have h2 := (hsum.hasSum.mapL (ContinuousLinearMap.apply 𝕜 𝕜 (M.l a w))).tendsto_sum_nat
      have h3 := h1.sub h2
      simp only [← Finset.sum_sub_distrib] at h3
      exact h3
    exact tendsto_nhds_unique hlim1 hlim2
  · intro hC W _ _ _ M hM D hD hDw ε hε
    obtain ⟨x, hx⟩ := hC W M hM D hD hDw
    exact ⟨x, fun a _ => by rw [hx a]; simpa using hε.le⟩

end


/-! ### The net formulation, and non-vacuity checks -/

section
variable {𝕜 : Type*} [RCLike 𝕜] {A : Type u} [NonUnitalNormedRing A] [NormedSpace 𝕜 A]
  {W : Type v} [NormedAddCommGroup W] [NormedSpace 𝕜 W]

/-- The `ε` formulation used in `UniformlyApproxConnesAmenable` is the same as the source's:
there is a net `x_i` in `E` with `ad_{x_i} → D` uniformly on the unit ball of `A`. -/
theorem uniformly_inner_iff_net (M : Bimodule 𝕜 A W) (D : A →L[𝕜] StrongDual 𝕜 W) :
    (∀ ε > 0, ∃ x : StrongDual 𝕜 W, ∀ a, ‖a‖ ≤ 1 → ‖D a - (M.dl a x - M.dr x a)‖ ≤ ε) ↔
      ∃ (ι : Type) (l : Filter ι) (x : ι → StrongDual 𝕜 W), l.NeBot ∧
        TendstoUniformlyOn (fun i a => M.dl a (x i) - M.dr (x i) a) (fun a => D a) l
          (Metric.closedBall 0 1) := by
  constructor
  · intro h
    choose x hx using fun n : ℕ => h (1 / (n + 1 : ℝ)) (by positivity)
    refine ⟨ℕ, atTop, x, inferInstance, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn a ha
    rw [dist_eq_norm]
    refine (hx n a (by simpa using ha)).trans_lt (lt_of_le_of_lt ?_ hN)
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  · rintro ⟨ι, l, x, hl, h⟩ ε hε
    rw [Metric.tendstoUniformlyOn_iff] at h
    obtain ⟨i, hi⟩ := (h ε hε).exists
    exact ⟨x i, fun a ha => by
      have := hi a (by simpa using ha)
      rw [dist_eq_norm] at this
      exact this.le⟩

end

/-- The field of scalars is a dual Banach algebra (with predual itself). -/
noncomputable def scalarAlgebra (𝕜 : Type u) [RCLike 𝕜] : DualBanachAlgebra 𝕜 𝕜 𝕜 where
  toDual := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := 𝕜))
  mul_left_cont a := by
    refine WeakDual.continuous_of_continuous_eval fun y => ?_
    have h : Continuous fun x : WeakDual 𝕜 𝕜 => x 1 := WeakDual.eval_continuous 1
    have e : (fun x : WeakDual 𝕜 𝕜 => (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := 𝕜))
        (a * (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := 𝕜)).symm
          (WeakDual.toStrongDual x)) y) = fun x : WeakDual 𝕜 𝕜 => y * (a * x 1) := by
      funext x; rfl
    exact (continuous_congr fun x => congrFun e x).2
      (continuous_const.mul (continuous_const.mul h))
  mul_right_cont a := by
    refine WeakDual.continuous_of_continuous_eval fun y => ?_
    have h : Continuous fun x : WeakDual 𝕜 𝕜 => x 1 := WeakDual.eval_continuous 1
    have e : (fun x : WeakDual 𝕜 𝕜 => (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := 𝕜))
        ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := 𝕜)).symm
          (WeakDual.toStrongDual x) * a) y) = fun x : WeakDual 𝕜 𝕜 => y * (x 1 * a) := by
      funext x; rfl
    exact (continuous_congr fun x => congrFun e x).2
      (continuous_const.mul (h.mul continuous_const))

/-- Non-vacuity: the scalars are Connes amenable (the implementing element is
`x = 1 · e - e · 1` with `e = D 1`). -/
theorem scalar_connesAmenable (𝕜 : Type u) [RCLike 𝕜] :
    ConnesAmenable.{u, v, u} (scalarAlgebra 𝕜) := by
  intro W _ _ _ M _ D hD _
  rw [isDerivation_iff] at hD
  refine ⟨M.dl 1 (D 1) - M.dr (D 1) 1, fun a => ?_⟩
  have hl : ∀ a w, M.l a w = a • M.l 1 w := fun a w => by
    have : M.l a = a • M.l 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [this]; rfl
  have hr : ∀ a w, M.r a w = a • M.r 1 w := fun a w => by
    have : M.r a = a • M.r 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [this]; rfl
  have hDa : ∀ w, D a w = a * D 1 w := fun w => by
    have : D a = a • D 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [this]; rfl
  have l1 : ∀ w, M.l 1 (M.l 1 w) = M.l 1 w := fun w => by
    have := M.l_mul 1 1 w; rw [mul_one] at this; exact this.symm
  have r1 : ∀ w, M.r 1 (M.r 1 w) = M.r 1 w := fun w => by
    have := M.r_mul 1 1 w; rw [mul_one] at this; exact this.symm
  have h1 : ∀ w, D 1 w = D 1 (M.l 1 w) + D 1 (M.r 1 w) := fun w => by
    have := hD 1 1 w; rwa [mul_one] at this
  have h2 : ∀ w, D 1 (M.r 1 (M.l 1 w)) = 0 := fun w => by
    have := h1 (M.l 1 w); rw [l1] at this
    linear_combination -this
  ext w
  change D a w = (D 1 (M.r 1 (M.r a w)) - D 1 (M.l 1 (M.r a w))) -
    (D 1 (M.r 1 (M.l a w)) - D 1 (M.l 1 (M.l a w)))
  rw [hDa, hr a w, hl a w]
  simp only [map_smul, smul_eq_mul, l1, r1, M.l_r, h2]
  linear_combination a * h1 w

/-- The scalars with zero multiplication. -/
def Null (𝕜 : Type u) : Type u := 𝕜

instance (𝕜 : Type u) [RCLike 𝕜] : NormedAddCommGroup (Null 𝕜) :=
  inferInstanceAs (NormedAddCommGroup 𝕜)

noncomputable instance (𝕜 : Type u) [RCLike 𝕜] : NonUnitalNormedRing (Null 𝕜) :=
  { (inferInstance : NormedAddCommGroup (Null 𝕜)) with
    mul := fun _ _ => 0
    left_distrib := fun _ _ _ => (add_zero (0 : Null 𝕜)).symm
    right_distrib := fun _ _ _ => (add_zero (0 : Null 𝕜)).symm
    zero_mul := fun _ => rfl
    mul_zero := fun _ => rfl
    mul_assoc := fun _ _ _ => rfl
    norm_mul_le := fun a b => by
      change ‖(0 : Null 𝕜)‖ ≤ _
      rw [norm_zero]; positivity }

theorem Null.mul_eq {𝕜 : Type u} [RCLike 𝕜] (a b : Null 𝕜) : a * b = 0 := rfl

noncomputable instance (𝕜 : Type u) [RCLike 𝕜] : NormedSpace 𝕜 (Null 𝕜) :=
  inferInstanceAs (NormedSpace 𝕜 𝕜)

/-- The null algebra on the scalars is a dual Banach algebra. -/
noncomputable def nullAlgebra (𝕜 : Type u) [RCLike 𝕜] : DualBanachAlgebra 𝕜 (Null 𝕜) 𝕜 where
  toDual := (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜) (E := 𝕜))
  mul_left_cont a := by simp only [Null.mul_eq]; exact continuous_const
  mul_right_cont a := by simp only [Null.mul_eq]; exact continuous_const

/-- Non-vacuity in the other direction: the null algebra is not uniformly approximately Connes
amenable, so the property is a real restriction. -/
theorem null_not_uniformly (𝕜 : Type u) [RCLike 𝕜] :
    ¬ UniformlyApproxConnesAmenable.{u, u, u} (nullAlgebra 𝕜) := by
  intro h
  let M : Bimodule 𝕜 (Null 𝕜) 𝕜 :=
    { l := 0, r := 0, l_mul := by intros; simp, r_mul := by intros; simp, l_r := by intros; simp }
  let D : Null 𝕜 →L[𝕜] StrongDual 𝕜 𝕜 := (nullAlgebra 𝕜).toDual
  obtain ⟨x, hx⟩ := h 𝕜 M
    ((normal_iff _ _).2 fun x w => ⟨⟨0, fun a => by simp [M]⟩, ⟨0, fun a => by simp [M]⟩⟩) D
    ((isDerivation_iff _ _).2 fun a b w => by simp [M, Null.mul_eq])
    ((wstarCont_iff _ _).2 fun w => ⟨w, fun a => rfl⟩) (1 / 2) (by norm_num)
  have h1 := hx (1 : 𝕜) (by change ‖(1 : 𝕜)‖ ≤ 1; simp)
  have h2 := (ContinuousLinearMap.le_opNorm (D (1 : 𝕜) - (M.dl (1 : 𝕜) x - M.dr x (1 : 𝕜)))
    (1 : 𝕜)).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have e : (D (1 : 𝕜) - (M.dl (1 : 𝕜) x - M.dr x (1 : 𝕜))) (1 : 𝕜) = 1 := by
    change (1 : 𝕜) * 1 - (x 0 - x 0) = 1
    simp
  rw [e] at h2
  norm_num at h2

end ConnesUniform

#print axioms ConnesUniform.uniformlyApprox_iff
#print axioms ConnesUniform.uniformly_inner_iff_net
#print axioms ConnesUniform.scalar_connesAmenable
#print axioms ConnesUniform.null_not_uniformly
