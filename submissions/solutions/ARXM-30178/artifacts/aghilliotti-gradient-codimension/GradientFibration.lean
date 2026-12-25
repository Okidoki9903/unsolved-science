import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

open Filter
open scoped Topology
noncomputable section
namespace GradientFibration

abbrev Y (m : ℕ) := Fin m → ℂ
abbrev I (m : ℕ) := (Fin m × Fin m) ⊕ Fin m
abbrev X (m : ℕ) := I m → ℂ

def param {m : ℕ} (y : Y m) : X m
  | .inl (i,j) => y i * y j
  | .inr i => y i ^ 3

def mixed {m : ℕ} (y h : Y m) : X m
  | .inl (i,j) => y i * h j + h i * y j
  | .inr i => 3 * y i ^ 2 * h i

def dual {m : ℕ} (y : Y m) (x : X m) : Y m := fun j =>
  (∑ i, x (.inl (i,j)) * y i) + (∑ i, x (.inl (j,i)) * y i) +
    3 * x (.inr j) * y j ^ 2

def psi {m : ℕ} (p : X m × Y m) : ℂ := ∑ i, p.1 i * param p.2 i

def grad {m : ℕ} (p : X m × Y m) : X m × Y m := (param p.2, dual p.2 p.1)

theorem param_injective {m : ℕ} : Function.Injective (param (m:=m)) := by
  intro y z h
  funext i
  have h₂ : y i * y i = z i * z i := congrFun h (Sum.inl (i,i))
  have h₃ : y i ^ 3 = z i ^ 3 := congrFun h (Sum.inr i)
  by_cases hy : y i = 0
  · rw [hy, zero_mul, eq_comm, mul_eq_zero] at h₂
    rw [hy, h₂.elim id id]
  · have hz : (y i - z i) * (y i * y i) = 0 := by
      linear_combination h₃ - z i * h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (mul_ne_zero hy hy))

theorem mixed_ker {m : ℕ} {y h : Y m} (hy : y ≠ 0) (hh : mixed y h = 0) : h = 0 := by
  classical
  have he : ∃ i, y i ≠ 0 := by
    by_contra! hzero
    exact hy (funext hzero)
  obtain ⟨i, hi⟩ := he
  have ha : 2 * y i * h i = 0 := by
    have p : y i * h i + h i * y i = 0 := congrFun hh (Sum.inl (i,i))
    linear_combination p
  have hzero : h i = 0 := (mul_eq_zero.mp ha).resolve_left (mul_ne_zero (by norm_num) hi)
  funext j
  have p : y i * h j + h i * y j = 0 := congrFun hh (Sum.inl (i,j))
  simp [hzero, hi] at p
  exact p

def dualLinear {m : ℕ} (y : Y m) : X m →ₗ[ℂ] Y m where
  toFun := dual y
  map_add' x u := by
    ext j
    simp [dual, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c x := by
    ext j
    simp only [dual, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    ring

theorem dual_onto {m : ℕ} {y : Y m} (hy : y ≠ 0) :
    Function.Surjective (dualLinear y) := by
  classical
  have he : ∃ i, y i ≠ 0 := by
    by_contra! hzero
    exact hy (funext hzero)
  obtain ⟨i, hi⟩ := he
  intro v
  let a : Y m := fun j => if j=i then 0 else v j / y i
  let r : Y m := fun j => if j=i then (v i - ∑ k, a k * y k) / (2*y i) else a j
  let x : X m := fun j => match j with
    | .inl (j,k) => if j=i then r k else 0
    | .inr _ => 0
  have hsum : ∀ j, (∑ k, x (.inl (k,j)) * y k) = r j * y i := by
    intro j
    rw [Finset.sum_eq_single i]
    · simp [x]
    · intro k _ hki
      simp [x, hki]
    · intro h
      exact False.elim (h (Finset.mem_univ i))
  have hsum' : ∀ j, (∑ k, x (.inl (j,k)) * y k) =
      if j=i then (∑ k, r k * y k) else 0 := by
    intro j
    by_cases h : j=i <;> simp [x, h]
  have hr : (∑ k, r k * y k) = (∑ k, a k * y k) + r i * y i := by
    calc
      _ = ∑ k, (a k * y k + (if k = i then r i * y i else 0)) := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases h : k=i
        · subst k
          simp [a]
        · simp [r, h]
      _ = _ := by rw [Finset.sum_add_distrib]; simp
  refine ⟨x, ?_⟩
  ext j
  change dual y x j = v j
  rw [dual, hsum, hsum']
  by_cases h : j=i
  · subst j
    rw [ite_eq_left rfl, hr]
    simp only [x, mul_zero, zero_mul, add_zero]
    dsimp [r]
    rw [ite_eq_left rfl]
    field_simp
    ring
  · rw [ite_eq_right h]
    simp [x, r, a, h, hi]

theorem fiber_iff {m : ℕ} (p q : X m × Y m) :
    grad q = grad p ↔ q.2 = p.2 ∧ q.1-p.1 ∈ LinearMap.ker (dualLinear p.2) := by
  constructor
  · intro h
    have hy : q.2 = p.2 := param_injective (congrArg Prod.fst h)
    refine ⟨hy, ?_⟩
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    have hx : dual q.2 q.1 = dual p.2 p.1 := congrArg Prod.snd h
    rw [hy] at hx
    exact hx
  · rintro ⟨hy, hx⟩
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hx
    apply Prod.ext
    · exact congrArg param hy
    · change dual q.2 q.1 = dual p.2 p.1
      rw [hy]
      exact hx

abbrev V (m : ℕ) := X m × Y m

def evalX {m : ℕ} (i : I m) : V m →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ (X m) (Y m))

def evalY {m : ℕ} (i : Fin m) : V m →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ (X m) (Y m))

@[simp] theorem evalX_apply {m : ℕ} (i : I m) (p : V m) : evalX i p = p.1 i := rfl
@[simp] theorem evalY_apply {m : ℕ} (i : Fin m) (p : V m) : evalY i p = p.2 i := rfl

def paramCoordDeriv {m : ℕ} (y : Y m) : I m → V m →L[ℂ] ℂ
  | .inl (i,j) => y i • evalY j + y j • evalY i
  | .inr i => (3 * y i ^ 2) • evalY i

theorem has_paramCoordDeriv {m : ℕ} (p : V m) (i : I m) :
    HasFDerivAt (fun q : V m => param q.2 i) (paramCoordDeriv p.2 i) p := by
  rcases i with ⟨i,j⟩ | i
  · exact (evalY i).hasFDerivAt.mul (evalY j).hasFDerivAt
  · have h := ((evalY i).hasFDerivAt (x:=p)).pow 3
    simpa [paramCoordDeriv, param, evalY_apply, nsmul_eq_mul] using h

theorem paramCoordDeriv_apply {m : ℕ} (y : Y m) (i : I m) (v : V m) :
    paramCoordDeriv y i v = mixed y v.2 i := by
  rcases i with ⟨i,j⟩ | i <;> simp [paramCoordDeriv, mixed, mul_comm]

def prodDeriv {m : ℕ} (p : V m) (i : I m) (j : Fin m) : V m →L[ℂ] ℂ :=
  p.1 i • evalY j + p.2 j • evalX i

theorem has_prodDeriv {m : ℕ} (p : V m) (i : I m) (j : Fin m) :
    HasFDerivAt (fun q : V m => q.1 i * q.2 j) (prodDeriv p i j) p :=
  (evalX i).hasFDerivAt.mul (evalY j).hasFDerivAt

def cubicTermDeriv {m : ℕ} (p : V m) (j : Fin m) : V m →L[ℂ] ℂ :=
  (3:ℂ) • (p.1 (.inr j) • ((2 * p.2 j) • evalY j) + p.2 j ^ 2 • evalX (.inr j))

theorem has_cubicTermDeriv {m : ℕ} (p : V m) (j : Fin m) :
    HasFDerivAt (fun q : V m => 3 * (q.1 (.inr j) * q.2 j ^ 2))
      (cubicTermDeriv p j) p := by
  have h := ((evalX (.inr j)).hasFDerivAt.mul
    (((evalY j).hasFDerivAt (x:=p)).pow 2)).const_mul (3:ℂ)
  simpa [cubicTermDeriv, nsmul_eq_mul] using h

def dualCoordDeriv {m : ℕ} (p : V m) (j : Fin m) : V m →L[ℂ] ℂ :=
  (∑ i, prodDeriv p (.inl (i,j)) i) + (∑ i, prodDeriv p (.inl (j,i)) i) + cubicTermDeriv p j

theorem has_dualCoordDeriv {m : ℕ} (p : V m) (j : Fin m) :
    HasFDerivAt (fun q : V m => dual q.2 q.1 j) (dualCoordDeriv p j) p := by
  have left := HasFDerivAt.sum (u:=Finset.univ) (fun i _ => has_prodDeriv p (.inl (i,j)) i)
  have right := HasFDerivAt.sum (u:=Finset.univ) (fun i _ => has_prodDeriv p (.inl (j,i)) i)
  have h := (left.add right).add (has_cubicTermDeriv p j)
  convert h using 1
  · funext q
    simp [dual, Finset.sum_apply]
    ring
  · rfl

def derivative {m : ℕ} (p : V m) : V m →L[ℂ] V m :=
  (ContinuousLinearMap.pi (paramCoordDeriv p.2)).prod
    (ContinuousLinearMap.pi (dualCoordDeriv p))

theorem has_grad_deriv {m : ℕ} (p : V m) : HasFDerivAt grad (derivative p) p :=
  (hasFDerivAt_pi.mpr (has_paramCoordDeriv p)).prodMk
    (hasFDerivAt_pi.mpr (has_dualCoordDeriv p))

theorem derivative_fst {m : ℕ} (p v : V m) : (derivative p v).1 = mixed p.2 v.2 := by
  funext i
  exact paramCoordDeriv_apply p.2 i v

theorem derivative_snd_zero {m : ℕ} (p : V m) (u : X m) :
    (derivative p (u,0)).2 = dual p.2 u := by
  funext j
  change dualCoordDeriv p j (u,0) = dual p.2 u j
  simp [dualCoordDeriv, prodDeriv, cubicTermDeriv, dual, mul_comm, ← mul_assoc]

theorem derivative_ker_iff {m : ℕ} (p v : V m) (hp : p.2 ≠ 0) :
    derivative p v = 0 ↔ v.2 = 0 ∧ v.1 ∈ LinearMap.ker (dualLinear p.2) := by
  constructor
  · intro h
    have hmix : mixed p.2 v.2 = 0 := by
      rw [← derivative_fst, h]
      rfl
    have hv := mixed_ker hp hmix
    refine ⟨hv, ?_⟩
    have hvec : v = (v.1,0) := Prod.ext rfl hv
    rw [hvec] at h
    rw [LinearMap.mem_ker]
    change dual p.2 v.1 = 0
    rw [← derivative_snd_zero p, h]
    rfl
  · rintro ⟨hv, hx⟩
    have hvec : v = (v.1,0) := Prod.ext rfl hv
    apply Prod.ext
    · rw [derivative_fst,hv]
      funext i
      rcases i with ⟨i,j⟩ | i <;> simp [mixed]
    · rw [hvec, derivative_snd_zero]
      exact hx

def psiDerivative {m : ℕ} (p : V m) : V m →L[ℂ] ℂ :=
  ∑ i, (p.1 i • paramCoordDeriv p.2 i + param p.2 i • evalX i)

theorem has_psi_deriv {m : ℕ} (p : V m) : HasFDerivAt psi (psiDerivative p) p := by
  have hx := HasFDerivAt.sum (u:=Finset.univ)
    (fun i _ => ((evalX i).hasFDerivAt (x:=p)).mul (has_paramCoordDeriv p i))
  convert hx using 1
  · funext q
    simp [psi, Finset.sum_apply]
  · rfl

theorem psi_has_gradient {m : ℕ} (p : V m) (v : V m) :
    fderiv ℂ psi p v = (∑ i, (grad p).1 i * v.1 i) + ∑ j, (grad p).2 j * v.2 j := by
  rw [(has_psi_deriv p).fderiv]
  simp only [psiDerivative, sum_apply, add_apply,
    smul_apply, smul_eq_mul, evalX_apply, paramCoordDeriv_apply,
    Finset.sum_add_distrib, grad]
  rw [add_comm]
  congr 1
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, mixed, dual, add_mul, mul_add,
    Finset.sum_add_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i j => p.1 (.inl (i,j)) * (p.2 i * v.2 j))]
  congr 2
  all_goals
    first
    | (apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring)
    | (funext j; ring)

def kerEquiv {m : ℕ} (p : V m) (hy : p.2 ≠ 0) :
    LinearMap.ker (derivative p).toLinearMap ≃ₗ[ℂ] LinearMap.ker (dualLinear p.2) where
  toFun v := ⟨v.1.1, ((derivative_ker_iff p v.1 hy).mp v.2).2⟩
  invFun x := ⟨(x.1,0), (derivative_ker_iff p (x.1,0) hy).mpr ⟨rfl,x.2⟩⟩
  left_inv v := Subtype.ext (Prod.ext rfl (((derivative_ker_iff p v.1 hy).mp v.2).1.symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ambient_dim (m : ℕ) : Module.finrank ℂ (V m) = m*m + 2*m := by
  simp [V, X, Y, I, Module.finrank_prod]
  omega

theorem dual_ker_dim {m : ℕ} {y : Y m} (hy : y ≠ 0) :
    Module.finrank ℂ (LinearMap.ker (dualLinear y)) = m*m := by
  have h := LinearMap.finrank_range_add_finrank_ker (dualLinear y)
  rw [LinearMap.range_eq_top.mpr (dual_onto hy), finrank_top] at h
  have hy_dim : Module.finrank ℂ (Y m) = m := by simp [Y]
  have hx_dim : Module.finrank ℂ (X m) = m*m+m := by simp [X, I]
  rw [hy_dim, hx_dim] at h
  exact Nat.add_left_cancel (h.trans (Nat.add_comm _ _))

theorem rank_nonzero {m : ℕ} (p : V m) (hy : p.2 ≠ 0) :
    Module.finrank ℂ (LinearMap.range (fderiv ℂ grad p).toLinearMap) = 2*m := by
  rw [(has_grad_deriv p).fderiv]
  have h := LinearMap.finrank_range_add_finrank_ker (derivative p).toLinearMap
  rw [ambient_dim, (kerEquiv p hy).finrank_eq, dual_ker_dim hy] at h
  exact Nat.add_right_cancel (h.trans (Nat.add_comm _ _))

theorem rank_zero {m : ℕ} (p : V m) (hy : p.2 = 0) :
    Module.finrank ℂ (LinearMap.range (fderiv ℂ grad p).toLinearMap) ≤ m := by
  rw [(has_grad_deriv p).fderiv]
  let incl : Y m →ₗ[ℂ] V m := LinearMap.inr ℂ (X m) (Y m)
  have h : LinearMap.range (derivative p).toLinearMap ≤ LinearMap.range incl := by
    rintro v ⟨w,rfl⟩
    refine ⟨(derivative p w).2, Prod.ext ?_ rfl⟩
    change 0 = (derivative p w).1
    rw [derivative_fst, hy]
    funext i
    rcases i with ⟨i,j⟩ | i <;> simp [mixed]
  exact (Submodule.finrank_mono h).trans (by
    have e := LinearMap.finrank_range_add_finrank_ker incl
    simp only [Y, Module.finrank_pi, Fintype.card_fin] at e
    omega)

theorem fiber_is_translate {m : ℕ} (p : V m) :
    {q | grad q = grad p} =
      (fun u : X m => (p.1 + u, p.2)) '' (LinearMap.ker (dualLinear p.2) : Set (X m)) := by
  ext q
  change grad q = grad p ↔ _
  rw [fiber_iff]
  constructor
  · rintro ⟨hy,hx⟩
    exact ⟨q.1-p.1,hx,Prod.ext (by abel_nf) hy.symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨rfl,by simpa using hu⟩

def basisX {m : ℕ} (i : Fin m) : X m := Pi.single (.inl (i,i)) 1
def axisY {m : ℕ} (i : Fin m) (t : ℝ) : Y m := (t:ℂ) • Pi.single i 1

theorem axisY_nonzero {m : ℕ} (i : Fin m) {t : ℝ} (ht : t ≠ 0) : axisY i t ≠ 0 := by
  intro h
  have h' := congrFun h i
  simp [axisY, ht] at h'

theorem dual_basisX {m : ℕ} (y : Y m) (i j : Fin m) :
    dual y (basisX i) j = if j=i then 2*y i else 0 := by
  classical
  by_cases h : j=i
  · subst j
    simp [dual, basisX, Pi.single_apply, Finset.sum_ite_eq', two_mul]
  · simp [dual, basisX, h]

theorem dual_axisY {m : ℕ} (i : Fin m) (t : ℝ) (x : X m) :
    dual (axisY i t) x i = (t:ℂ) * (2 * x (.inl (i,i)) + 3 * (t:ℂ) * x (.inr i)) := by
  classical
  unfold dual
  have hsum (v : Fin m → ℂ) :
      (∑ j, v j * axisY i t j) = v i * (t:ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp [axisY]
    · intro j _ hj
      simp [axisY, hj]
    · simp
  rw [hsum,hsum]
  simp [axisY]
  ring

theorem no_kernel_extension {m : ℕ} (a b : Fin m) (hab : a ≠ b) (x : X m) :
    ¬ ∃ W : V m → V m, ContinuousAt W (x,0) ∧
      (∀ p, p.2 ≠ 0 → (fderiv ℂ grad p) (W p) = 0) ∧
      (∀ p, p.2 ≠ 0 → (fderiv ℂ grad p) (basisX b,0) = 0 → W p = (basisX b,0)) := by
  rintro ⟨W,hW,hker,hfix⟩
  have ct (i : Fin m) : ContinuousAt (fun t : ℝ => ((x,axisY i t) : V m)) 0 := by
    apply Continuous.continuousAt
    apply continuous_const.prodMk
    exact Complex.continuous_ofReal.smul continuous_const
  have hlim (i : Fin m) :
      Tendsto (fun t : ℝ => W (x,axisY i t)) (𝓝[>] 0) (𝓝 (W (x,0))) := by
    have hzero : axisY i 0 = 0 := by simp [axisY]
    have hw : ContinuousAt W ((x,axisY i 0) : V m) := by simpa [hzero] using hW
    have hcomp : ContinuousAt (W ∘ (fun t : ℝ => ((x,axisY i t) : V m))) 0 :=
      ContinuousAt.comp (f := fun t : ℝ => ((x,axisY i t) : V m)) hw (ct i)
    simpa [Function.comp_def, hzero] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ)) hcomp.tendsto)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hc : (fun t : ℝ => W (x,axisY a t)) =ᶠ[𝓝[>] 0] fun _ => (basisX b,0) := by
    filter_upwards [hpos] with t ht
    have hy := axisY_nonzero a ht.ne'
    refine hfix (x,axisY a t) hy ?_
    rw [(has_grad_deriv (x,axisY a t)).fderiv, derivative_ker_iff _ _ hy]
    refine ⟨rfl, ?_⟩
    rw [LinearMap.mem_ker]
    funext j
    change dual (axisY a t) (basisX b) j = 0
    have hz : axisY a t b = 0 := by simp [axisY, hab.symm]
    simp [dual_basisX, hz]
  have heq : W (x,0) = (basisX b,0) :=
    tendsto_nhds_unique (hlim a) (tendsto_const_nhds.congr' hc.symm)
  have hx : Tendsto (fun t : ℝ => (W (x,axisY b t)).1 (.inl (b,b))) (𝓝[>] 0) (𝓝 1) := by
    have hq := (continuous_apply (Sum.inl (b,b))).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp (hlim b))
    simpa [Function.comp_def, heq, basisX] using hq
  have hz : Tendsto (fun t : ℝ => (W (x,axisY b t)).1 (.inr b)) (𝓝[>] 0) (𝓝 0) := by
    have hq := (continuous_apply (Sum.inr b)).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp (hlim b))
    simpa [Function.comp_def, heq, basisX, Pi.single_apply] using hq
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (Complex.continuous_ofReal.continuousAt (x:=(0:ℝ))).tendsto
  let g : ℝ → ℂ := fun t =>
    2 * (W (x,axisY b t)).1 (.inl (b,b)) + 3*(t:ℂ)*(W (x,axisY b t)).1 (.inr b)
  have hg : Tendsto g (𝓝[>] 0) (𝓝 2) := by
    simpa [g] using (tendsto_const_nhds.mul hx).add ((tendsto_const_nhds.mul ht).mul hz)
  have hg₀ : g =ᶠ[𝓝[>] 0] fun _ => 0 := by
    filter_upwards [hpos] with t ht
    have hy := axisY_nonzero b ht.ne'
    have h := hker (x,axisY b t) hy
    rw [(has_grad_deriv (x,axisY b t)).fderiv, derivative_ker_iff _ _ hy] at h
    have h' : dual (axisY b t) (W (x,axisY b t)).1 b = 0 := congrFun h.2 b
    rw [dual_axisY] at h'
    exact (mul_eq_zero.mp h').resolve_left (Complex.ofReal_ne_zero.mpr ht.ne')
  have htwo : (2:ℂ) = 0 := tendsto_nhds_unique hg (tendsto_const_nhds.congr' hg₀.symm)
  norm_num at htwo

def zeroParameter {m : ℕ} : Submodule ℂ (V m) :=
  LinearMap.ker (LinearMap.snd ℂ (X m) (Y m))

def zeroParameterEquiv {m : ℕ} : zeroParameter (m:=m) ≃ₗ[ℂ] X m where
  toFun p := p.1.1
  invFun u := ⟨(u,0), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl (show (0:Y m) = p.1.2 by exact p.2.symm))
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem zeroParameter_dim (m : ℕ) :
    Module.finrank ℂ (zeroParameter (m:=m)) = m*m+m := by
  rw [zeroParameterEquiv.finrank_eq]
  simp [X, I]

/-- At every nonzero parameter the actual complex Hessian has rank 2m, and
all of its gradient fibers are a single affine translate of dimension m². -/
theorem maximal_rank_and_fibers {m : ℕ} (hm : 2 ≤ m) (p : V m) :
    (Module.finrank ℂ (LinearMap.range (fderiv ℂ grad p).toLinearMap) = 2*m ↔ p.2 ≠ 0) ∧
    (p.2 ≠ 0 →
      Module.finrank ℂ (LinearMap.ker (dualLinear p.2)) = m*m ∧
      {q | grad q = grad p} =
        (fun u : X m => (p.1 + u, p.2)) '' (LinearMap.ker (dualLinear p.2) : Set (X m))) := by
  refine ⟨⟨?_, rank_nonzero p⟩, ?_⟩
  · intro hr hy
    have h := rank_zero p hy
    rw [hr] at h
    omega
  · intro hp
    exact ⟨dual_ker_dim hp, fiber_is_translate p⟩

/-- The regular kernel evaluation at one fixed vector cannot extend continuously
at any point in the codimension-m plane. -/
theorem codimension_by_axes {m : ℕ} (hm : 2 ≤ m) :
    Module.finrank ℂ (V m) - Module.finrank ℂ (zeroParameter (m:=m)) = m ∧
    ∃ v : V m, ∀ x : X m,
      ¬ ∃ W : V m → V m, ContinuousAt W (x,0) ∧
        (∀ p, p.2 ≠ 0 → (fderiv ℂ grad p) (W p) = 0) ∧
        (∀ p, p.2 ≠ 0 → (fderiv ℂ grad p) v = 0 → W p = v) := by
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  have hab : a ≠ b := by
    intro h
    have h' := congrArg Fin.val h
    exact (by decide : (0:ℕ) ≠ 1) h'
  refine ⟨?_,⟨(basisX b,0), no_kernel_extension a b hab⟩⟩
  rw [ambient_dim, zeroParameter_dim]
  omega

end GradientFibration
