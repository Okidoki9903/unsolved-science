import Mathlib

/-!
# OP6, OP7 and OP9 of arXiv:1107.4876 (Abate): three negative answers

* OP6 (`op6`, with `F6_superattracting`, `F6_dominant`): for the superattracting dominant germ
  `f(x,y,z) = (y³z², yz³, x³y³z⁴)` of `ℂ³` the sequence of orders `c(fᵏ)` satisfies no linear
  recursion with integer coefficients, not even eventually.
* OP7 (`op7`): `f(x,y,z) = (x², y², xz + y³)` is superattracting, its leading part
  `H = (x², y², xz)` is dominant and degenerate, its postcritical set is the cone `xy = 0`, and `f`
  is not holomorphically conjugate to `H`.
* OP9 (`op9`): `(z², w²)` and `(w², z²)` are superattracting, non-degenerate and homogeneous of the
  same order and have the same postcritical set, but are not even topologically conjugate.

Germs are given by polynomial maps.  Conjugacies are local homeomorphisms (biholomorphisms) near
the origin and are only required to conjugate on some neighbourhood of it.
-/

open MvPolynomial Filter Topology

namespace LocalHolomorphicDynamics

/-- A polynomial self-map of `ℂⁿ`. -/
abbrev PolyMap (n : ℕ) := Fin n → MvPolynomial (Fin n) ℂ

namespace PolyMap

variable {n : ℕ}

/-- The underlying holomorphic map. -/
noncomputable def toFun (F : PolyMap n) (z : Fin n → ℂ) : Fin n → ℂ := fun i => eval z (F i)

/-- The iterates, as polynomial maps (see `toFun_iter`). -/
noncomputable def iter (F : PolyMap n) : ℕ → PolyMap n
  | 0 => X
  | k + 1 => fun i => bind₁ (iter F k) (F i)

theorem toFun_iter (F : PolyMap n) (k : ℕ) : toFun (iter F k) = (toFun F)^[k] := by
  induction k with
  | zero => funext z i; simp [iter, toFun]
  | succ k ih =>
    funext z i
    rw [Function.iterate_succ_apply', ← ih]
    simp only [toFun, iter, eval, eval₂Hom_bind₁]
    rfl

/-- The order `c(F)`: the least degree of a nonzero homogeneous component (Definition 11). -/
noncomputable def order (F : PolyMap n) : ℕ := sInf {d | ∃ i, homogeneousComponent d (F i) ≠ 0}

/-- The first nonzero term `H` of the homogeneous expansion. -/
noncomputable def leading (F : PolyMap n) : PolyMap n := fun i => homogeneousComponent (order F) (F i)

/-- The Jacobian determinant. -/
noncomputable def jacDet (F : PolyMap n) : MvPolynomial (Fin n) ℂ :=
  Matrix.det (Matrix.of fun i j => pderiv j (F i))

/-- Dominant: the Jacobian determinant does not vanish identically. -/
def Dominant (F : PolyMap n) : Prop := jacDet F ≠ 0

/-- Superattracting: fixes the origin with order at least two. -/
def Superattracting (F : PolyMap n) : Prop := toFun F 0 = 0 ∧ 2 ≤ order F

/-- The critical set. -/
def crit (F : PolyMap n) : Set (Fin n → ℂ) := {z | eval z (jacDet F) = 0}

/-- The postcritical set (Definition 12). -/
noncomputable def pcrit (F : PolyMap n) : Set (Fin n → ℂ) := ⋃ k : ℕ, (toFun F)^[k] '' crit F

theorem order_of_isHomogeneous [NeZero n] (F : PolyMap n) (e : Fin n → ℕ)
    (hF : ∀ i, (F i).IsHomogeneous (e i)) (h0 : ∀ i, F i ≠ 0) :
    order F = sInf (Set.range e) := by
  unfold order
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine exists_congr fun i => ?_
  rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr (hF i))]
  by_cases h : d = e i
  · simp [h, h0 i]
  · simp [h, Ne.symm h]

end PolyMap

open PolyMap

/-! ### OP6 -/

/-- The sequence satisfies, from some index on, a linear recursion with integer coefficients. -/
def EventuallyLinearRecurrent (c : ℕ → ℕ) : Prop :=
  ∃ (d N : ℕ) (a : Fin d → ℤ), ∀ k, N ≤ k → (c (k + d) : ℤ) = ∑ i, a i * (c (k + i) : ℤ)

/-- The germ `f(x,y,z) = (y³z², yz³, x³y³z⁴)`. -/
noncomputable def F6 : PolyMap 3 :=
  ![X 1 ^ 3 * X 2 ^ 2, X 1 * X 2 ^ 3, X 0 ^ 3 * X 1 ^ 3 * X 2 ^ 4]

/-- The degrees of the three monomials of `fᵏ`. -/
def weight : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 1, 1)
  | k + 1 => (3 * (weight k).2.1 + 2 * (weight k).2.2, (weight k).2.1 + 3 * (weight k).2.2,
      3 * (weight k).1 + 3 * (weight k).2.1 + 4 * (weight k).2.2)

theorem iter_F6 (k : ℕ) :
    ((iter F6 k 0).IsHomogeneous (weight k).1 ∧ iter F6 k 0 ≠ 0) ∧
    ((iter F6 k 1).IsHomogeneous (weight k).2.1 ∧ iter F6 k 1 ≠ 0) ∧
    ((iter F6 k 2).IsHomogeneous (weight k).2.2 ∧ iter F6 k 2 ≠ 0) := by
  induction k with
  | zero =>
    refine ⟨⟨isHomogeneous_X _ _, X_ne_zero _⟩, ⟨isHomogeneous_X _ _, X_ne_zero _⟩,
      ⟨isHomogeneous_X _ _, X_ne_zero _⟩⟩
  | succ k ih =>
    obtain ⟨⟨h0, n0⟩, ⟨h1, n1⟩, ⟨h2, n2⟩⟩ := ih
    have e0 : iter F6 (k + 1) 0 = iter F6 k 1 ^ 3 * iter F6 k 2 ^ 2 := by simp [iter, F6]
    have e1 : iter F6 (k + 1) 1 = iter F6 k 1 * iter F6 k 2 ^ 3 := by simp [iter, F6]
    have e2 : iter F6 (k + 1) 2 = iter F6 k 0 ^ 3 * iter F6 k 1 ^ 3 * iter F6 k 2 ^ 4 := by
      simp [iter, F6]
    rw [e0, e1, e2]
    refine ⟨⟨?_, by positivity⟩, ⟨?_, by positivity⟩, ⟨?_, by positivity⟩⟩
    · convert (h1.pow 3).mul (h2.pow 2) using 1
      simp only [weight]; ring
    · convert h1.mul (h2.pow 3) using 1
      simp only [weight]; ring
    · convert ((h0.pow 3).mul (h1.pow 3)).mul (h2.pow 4) using 1
      simp only [weight]; ring

theorem weight_le (k : ℕ) : (weight k).1 ≤ (weight k).2.2 ∧ (weight k).2.1 ≤ (weight k).2.2 := by
  cases k with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ k => simp only [weight]; omega

theorem order_iter_F6 (k : ℕ) : order (iter F6 k) = min (weight k).1 (weight k).2.1 := by
  obtain ⟨⟨h0, n0⟩, ⟨h1, n1⟩, ⟨h2, n2⟩⟩ := iter_F6 k
  rw [order_of_isHomogeneous (iter F6 k) ![(weight k).1, (weight k).2.1, (weight k).2.2]
    (by intro i; fin_cases i <;> assumption) (by intro i; fin_cases i <;> assumption)]
  obtain ⟨a, b⟩ := weight_le k
  apply le_antisymm
  · rcases le_total (weight k).1 (weight k).2.1 with h | h
    · rw [min_eq_left h]; exact Nat.sInf_le ⟨0, rfl⟩
    · rw [min_eq_right h]; exact Nat.sInf_le ⟨1, rfl⟩
  · refine le_csInf ⟨_, 0, rfl⟩ ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact min_le_left _ _
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans a

theorem weight_mod (k : ℕ) : (weight (k + 1)).1 % 3 = 2 ∧ (weight (k + 1)).2.1 % 3 = 1 ∧
    (weight (k + 1)).2.2 % 3 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [weight]
    simp only
    omega

/-- The difference of the two competing weights. -/
def diff (k : ℕ) : ℤ := (weight k).1 - (weight k).2.1

theorem diff_rec_aux (k : ℕ) : diff (k + 2) = -2 * diff (k + 1) - 3 * diff k := by
  simp only [diff, weight]
  push_cast
  ring

theorem diff_ne_zero (k : ℕ) : diff (k + 1) ≠ 0 := by
  have := weight_mod k
  simp only [diff]
  omega

/-- The complex eigenvalue `-1 + √-2` of the exponent matrix. -/
noncomputable def mu : ℂ := ⟨-1, Real.sqrt 2⟩

theorem mu_sq : mu ^ 2 = -2 * mu - 3 := by
  apply Complex.ext
  · simp [mu, pow_two]; norm_num
  · simp [mu, pow_two]; ring

theorem im_mu_pow (k : ℕ) : (mu ^ k).im = Real.sqrt 2 * diff k ∧
    (mu ^ (k + 1)).im = Real.sqrt 2 * diff (k + 1) := by
  induction k with
  | zero => simp [mu, diff, weight]
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    have : mu ^ (k + 1 + 1) = -2 * mu ^ (k + 1) - 3 * mu ^ k := by
      rw [show k + 1 + 1 = k + 2 by ring, pow_add, mu_sq, pow_succ]; ring
    rw [this, diff_rec_aux]
    have h1 : ((-2 : ℂ) * mu ^ (k + 1) - 3 * mu ^ k).im =
        -2 * (mu ^ (k + 1)).im - 3 * (mu ^ k).im := by
      simp
    rw [h1, ih.1, ih.2]
    push_cast
    ring

/-- A geometric progression with non-real ratio cannot stay in an open half plane. -/
theorem not_forall_im_pos (α ω : ℂ) (hω : ω.im ≠ 0) : ¬ ∀ j : ℕ, 0 < (α * ω ^ j).im := by
  intro h
  let e : ℕ → ℝ := fun j => (α * ω ^ j).im
  have he : ∀ j, 0 < e j := h
  have hrec : ∀ j, e (j + 2) = 2 * ω.re * e (j + 1) - (ω.re ^ 2 + ω.im ^ 2) * e j := by
    intro j
    simp only [e, pow_add, pow_one, pow_two]
    simp only [Complex.mul_im, Complex.mul_re]
    ring
  let r : ℕ → ℝ := fun j => e (j + 1) / e j
  have hr : ∀ j, 0 < r j := fun j => div_pos (he _) (he _)
  have hstep : ∀ j, r (j + 1) * r j ≤ r j ^ 2 - ω.im ^ 2 := by
    intro j
    have h1 : r (j + 1) * r j = e (j + 2) / e j := by
      simp only [r]
      field_simp [(he (j + 1)).ne', (he j).ne']
    have h2 : e (j + 2) / e j = 2 * ω.re * r j - (ω.re ^ 2 + ω.im ^ 2) := by
      rw [hrec]
      simp only [r]
      field_simp [(he j).ne']
    rw [h1, h2]
    nlinarith [sq_nonneg (r j - ω.re)]
  have hI : 0 < ω.im ^ 2 := by positivity
  have hdec : ∀ j, r (j + 1) ≤ r j := by
    intro j
    have := hstep j
    have hp := hr j
    by_contra hc
    push Not at hc
    nlinarith
  have hle : ∀ j, r j ≤ r 0 := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hdec j).trans ih
  have hstep' : ∀ j, r (j + 1) ≤ r j - ω.im ^ 2 / r 0 := by
    intro j
    have h1 := hstep j
    have hp := hr j
    have h2 : r (j + 1) ≤ r j - ω.im ^ 2 / r j := by
      rw [← mul_le_mul_iff_left₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
      linarith
    have h3 : ω.im ^ 2 / r 0 ≤ ω.im ^ 2 / r j := div_le_div_of_nonneg_left hI.le hp (hle j)
    linarith
  have hlin : ∀ j : ℕ, r j ≤ r 0 - j * (ω.im ^ 2 / r 0) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hstep' j
      push_cast
      linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (r 0 / (ω.im ^ 2 / r 0))
  have hpos : 0 < ω.im ^ 2 / r 0 := div_pos hI (hr 0)
  rw [div_lt_iff₀ hpos] at hN
  have := hlin N
  have := hr N
  linarith

/-- An integer linear recurrence is eventually periodic modulo 3. -/
theorem eventually_periodic {c : ℕ → ℕ} (hc : EventuallyLinearRecurrent c) :
    ∃ K P : ℕ, 0 < P ∧ ∀ k, K ≤ k → (c (k + P) : ZMod 3) = c k := by
  obtain ⟨d, N, a, h⟩ := hc
  let w : ℕ → Fin (d + 1) → ZMod 3 := fun k i => (c (N + k + i) : ZMod 3)
  let T : (Fin (d + 1) → ZMod 3) → (Fin (d + 1) → ZMod 3) := fun u i =>
    if hi : (i : ℕ) < d then u ⟨i + 1, by omega⟩ else ∑ j : Fin d, (a j : ZMod 3) * u ⟨j + 1, by omega⟩
  have hT : ∀ k, w (k + 1) = T (w k) := by
    intro k
    funext i
    simp only [w, T]
    split_ifs with hi
    · congr 2; ring
    · have hid : (i : ℕ) = d := by have := i.2; omega
      have h1 := congrArg (Int.cast : ℤ → ZMod 3) (h (N + (k + 1)) (by omega))
      push_cast at h1
      rw [hid, h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 3
      ring
  have hiter : ∀ k, w k = T^[k] (w 0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [hT, ih, Function.iterate_succ_apply']
  obtain ⟨p, q, hpq, hw⟩ := Finite.exists_ne_map_eq_of_infinite w
  wlog hlt : p < q generalizing p q
  · exact this q p hpq.symm hw.symm (by omega)
  refine ⟨N + p, q - p, by omega, fun k hk => ?_⟩
  have hshift : ∀ j, w (p + j) = w (q + j) := by
    intro j
    rw [hiter (p + j), hiter (q + j), add_comm p, add_comm q, Function.iterate_add_apply,
      Function.iterate_add_apply, ← hiter, ← hiter, hw]
  have h2 := congrFun (hshift (k - (N + p))) 0
  simp only [w, Fin.val_zero, add_zero] at h2
  have e1 : N + (p + (k - (N + p))) = k := by omega
  have e2 : N + (q + (k - (N + p))) = k + (q - p) := by omega
  rw [e1, e2] at h2
  exact h2.symm

theorem F6_superattracting : Superattracting F6 := by
  constructor
  · funext i; fin_cases i <;> simp [toFun, F6]
  · have h := order_iter_F6 1
    have : iter F6 1 = F6 := by
      funext i
      simp [iter]
    rw [this] at h
    rw [h]
    decide

theorem F6_dominant : Dominant F6 := by
  intro h
  have h1 := congrArg (eval (fun _ => (1 : ℂ))) h
  simp [jacDet, Matrix.det_fin_three, F6, pderiv_X] at h1
  norm_num at h1

/-- **OP6 fails in dimension three.** -/
theorem op6 : ¬ EventuallyLinearRecurrent (fun k => order (iter F6 k)) := by
  intro hc
  obtain ⟨K, P, hP, hper⟩ := eventually_periodic hc
  have key : ∀ k, K ≤ k + 1 → (0 < diff (k + 1 + P) ↔ 0 < diff (k + 1)) := by
    intro k hk
    have h := hper (k + 1) hk
    simp only [order_iter_F6] at h
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    have m1 := weight_mod k
    have m2 := weight_mod (k + P)
    have e : k + P + 1 = k + 1 + P := by ring
    rw [e] at m2
    simp only [diff]
    omega
  have hall : ∀ j, (0 < diff (K + 1 + P * j) ↔ 0 < diff (K + 1)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih, show K + 1 + P * (j + 1) = (K + P * j) + 1 + P by ring,
        show K + 1 + P * j = (K + P * j) + 1 by ring]
      exact key _ (by omega)
  have hω : (mu ^ P).im ≠ 0 := by
    rw [(im_mu_pow P).1]
    obtain ⟨p, rfl⟩ : ∃ p, P = p + 1 := ⟨P - 1, by omega⟩
    have := diff_ne_zero p
    positivity
  have him : ∀ j, (mu ^ (K + 1) * (mu ^ P) ^ j).im = Real.sqrt 2 * diff (K + 1 + P * j) := by
    intro j
    rw [← pow_mul, ← pow_add, (im_mu_pow _).1]
  have hs : 0 < Real.sqrt 2 := by positivity
  by_cases hsign : 0 < diff (K + 1)
  · refine not_forall_im_pos (mu ^ (K + 1)) (mu ^ P) hω fun j => ?_
    rw [him]
    have := (hall j).mpr hsign
    positivity
  · refine not_forall_im_pos (-mu ^ (K + 1)) (mu ^ P) hω fun j => ?_
    rw [neg_mul, Complex.neg_im, him]
    have h1 : ¬ 0 < diff (K + 1 + P * j) := fun h => hsign ((hall j).mp h)
    have h2 : diff (K + 1 + P * j) ≠ 0 := by
      rw [show K + 1 + P * j = (K + P * j) + 1 by ring]; exact diff_ne_zero _
    have h3 : diff (K + 1 + P * j) < 0 := by omega
    have h4 : ((diff (K + 1 + P * j) : ℤ) : ℝ) < 0 := by exact_mod_cast h3
    nlinarith


/-! ### Conjugacy -/

/-- Local topological conjugacy at the origin. -/
def TopConj {n : ℕ} (f g : (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  ∃ φ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
    0 ∈ φ.source ∧ φ 0 = 0 ∧ ∀ᶠ z in 𝓝 0, φ (f z) = g (φ z)

/-- Local holomorphic conjugacy at the origin. -/
def HolConj {n : ℕ} (f g : (Fin n → ℂ) → (Fin n → ℂ)) : Prop :=
  ∃ φ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
    0 ∈ φ.source ∧ φ 0 = 0 ∧ AnalyticAt ℂ φ 0 ∧ AnalyticAt ℂ φ.symm 0 ∧
      ∀ᶠ z in 𝓝 0, φ (f z) = g (φ z)

theorem HolConj.topConj {n : ℕ} {f g : (Fin n → ℂ) → (Fin n → ℂ)} (h : HolConj f g) :
    TopConj f g := by
  obtain ⟨φ, h1, h2, -, -, h3⟩ := h
  exact ⟨φ, h1, h2, h3⟩

/-- Local homeomorphism (resp. biholomorphism) germs carrying one set germ onto another. -/
def TopConjSets {n : ℕ} (S T : Set (Fin n → ℂ)) : Prop :=
  ∃ φ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
    0 ∈ φ.source ∧ φ 0 = 0 ∧ ∀ᶠ z in 𝓝 0, (z ∈ S ↔ φ z ∈ T)

def HolConjSets {n : ℕ} (S T : Set (Fin n → ℂ)) : Prop :=
  ∃ φ : OpenPartialHomeomorph (Fin n → ℂ) (Fin n → ℂ),
    0 ∈ φ.source ∧ φ 0 = 0 ∧ AnalyticAt ℂ φ 0 ∧ AnalyticAt ℂ φ.symm 0 ∧
      ∀ᶠ z in 𝓝 0, (z ∈ S ↔ φ z ∈ T)

theorem HolConjSets.refl {n : ℕ} (S : Set (Fin n → ℂ)) : HolConjSets S S :=
  ⟨OpenPartialHomeomorph.refl _, trivial, rfl, analyticAt_id, analyticAt_id,
    Eventually.of_forall fun _ => Iff.rfl⟩

/-! ### OP9 -/

noncomputable def F9 : PolyMap 2 := ![X 0 ^ 2, X 1 ^ 2]
noncomputable def G9 : PolyMap 2 := ![X 1 ^ 2, X 0 ^ 2]

theorem toFun_F9 (z : Fin 2 → ℂ) : toFun F9 z = ![z 0 ^ 2, z 1 ^ 2] := by
  funext i; fin_cases i <;> simp [toFun, F9]

theorem toFun_G9 (z : Fin 2 → ℂ) : toFun G9 z = ![z 1 ^ 2, z 0 ^ 2] := by
  funext i; fin_cases i <;> simp [toFun, G9]

theorem order_F9 : order F9 = 2 := by
  rw [order_of_isHomogeneous F9 (fun _ => 2)
    (by intro i; fin_cases i <;> exact isHomogeneous_X_pow _ _)
    (by intro i; fin_cases i <;> simp [F9])]
  simp [Set.range_const]

theorem order_G9 : order G9 = 2 := by
  rw [order_of_isHomogeneous G9 (fun _ => 2)
    (by intro i; fin_cases i <;> exact isHomogeneous_X_pow _ _)
    (by intro i; fin_cases i <;> simp [G9])]
  simp [Set.range_const]

theorem crit_F9 : crit F9 = {z | z 0 * z 1 = 0} := by
  ext z
  simp [crit, jacDet, Matrix.det_fin_two, F9, pderiv_X]

theorem crit_G9 : crit G9 = {z | z 0 * z 1 = 0} := by
  ext z
  simp [crit, jacDet, Matrix.det_fin_two, G9, pderiv_X, or_comm]

theorem pcrit_eq_of_mapsTo {n : ℕ} (F : PolyMap n) (h : ∀ z ∈ crit F, toFun F z ∈ crit F) :
    pcrit F = crit F := by
  apply Set.Subset.antisymm
  · refine Set.iUnion_subset fun k => ?_
    rintro _ ⟨z, hz, rfl⟩
    exact Set.MapsTo.iterate (f := toFun F) (s := crit F) (fun z hz => h z hz) k hz
  · intro z hz
    exact Set.mem_iUnion.mpr ⟨0, z, hz, rfl⟩

theorem pcrit_F9 : pcrit F9 = {z | z 0 * z 1 = 0} := by
  rw [pcrit_eq_of_mapsTo, crit_F9]
  intro z hz
  rw [crit_F9] at hz ⊢
  simpa [toFun_F9] using hz

theorem pcrit_G9 : pcrit G9 = {z | z 0 * z 1 = 0} := by
  rw [pcrit_eq_of_mapsTo, crit_G9]
  intro z hz
  rw [crit_G9] at hz ⊢
  simpa [toFun_G9, or_comm] using hz

/-- Near the origin a conjugacy sends the axes into the axes. -/
theorem axes_of_conj (φ : OpenPartialHomeomorph (Fin 2 → ℂ) (Fin 2 → ℂ))
    {z : Fin 2 → ℂ} (hz : z ∈ φ.source)
    (hconj : ∀ᶠ w in 𝓝 z, φ (toFun F9 w) = toFun G9 (φ w)) (hz1 : z 1 = 0) :
    φ z 0 * φ z 1 = 0 := by
  by_contra hne
  have h0 : φ z 0 ≠ 0 := left_ne_zero_of_mul hne
  have h1 : φ z 1 ≠ 0 := right_ne_zero_of_mul hne
  let a : ℂ → (Fin 2 → ℂ) := fun ε => ![z 0, ε]
  have ha : Tendsto a (𝓝 0) (𝓝 z) := by
    have hc : Continuous a := by fun_prop
    have : a 0 = z := by funext i; fin_cases i <;> simp [a, hz1]
    simpa [this] using hc.tendsto 0
  have hb : Tendsto (fun ε => a (-ε)) (𝓝 0) (𝓝 z) := by
    refine ha.comp ?_
    simpa using (continuous_neg (G := ℂ)).tendsto 0
  have hφ : ContinuousAt φ z := φ.continuousAt hz
  have hpa := hφ.tendsto.comp ha
  have hpb := hφ.tendsto.comp hb
  have hsum : ∀ i, Tendsto (fun ε => φ (a ε) i + φ (a (-ε)) i) (𝓝 0) (𝓝 (φ z i + φ z i)) :=
    fun i => ((continuous_apply i).continuousAt.tendsto.comp hpa).add
      ((continuous_apply i).continuousAt.tendsto.comp hpb)
  have hs0 : φ z 0 + φ z 0 ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero h0
  have hs1 : φ z 1 + φ z 1 ≠ 0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero h1
  have ev : ∀ᶠ ε in 𝓝 (0 : ℂ), a ε = a (-ε) := by
    filter_upwards [ha.eventually hconj, hb.eventually hconj, (hsum 0).eventually_ne hs0,
      (hsum 1).eventually_ne hs1, ha.eventually (φ.open_source.mem_nhds hz),
      hb.eventually (φ.open_source.mem_nhds hz)] with ε e1 e2 e3 e4 e5 e6
    have hF : toFun F9 (a ε) = toFun F9 (a (-ε)) := by
      rw [toFun_F9, toFun_F9]; funext i; fin_cases i <;> simp [a]
    rw [hF, e2, toFun_G9, toFun_G9] at e1
    have q0 := congrFun e1 1
    have q1 := congrFun e1 0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at q0 q1
    apply φ.injOn e5 e6
    funext i
    fin_cases i
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp q0 with h | h
      · exact h.symm
      · exact absurd (by rw [h]; ring) e3
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp q1 with h | h
      · exact h.symm
      · exact absurd (by rw [h]; ring) e4
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp ev
  have hlt : dist ((δ / 2 : ℝ) : ℂ) 0 < δ := by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have := congrFun (hball hlt) 1
  simp only [a, Matrix.cons_val_one, Matrix.cons_val_fin_one] at this
  have h2 : ((δ / 2 : ℝ) : ℂ) = 0 := by linear_combination this / 2
  have h3 : δ / 2 = 0 := by exact_mod_cast h2
  linarith

theorem not_topConj_F9_G9 : ¬ TopConj (toFun F9) (toFun G9) := by
  rintro ⟨φ, hsrc, h0, hconj⟩
  have hconj' := (hconj.eventually_nhds).and (φ.open_source.mem_nhds hsrc)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hconj'
  let ρ : ℝ := min (ε / 2) (1 / 2)
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  let γ : ℝ × ℝ → (Fin 2 → ℂ) := fun p => ![(p.1 : ℂ) * Complex.exp (p.2 * Complex.I), 0]
  have hγ : Continuous γ := by fun_prop
  let Q : Set (ℝ × ℝ) := Set.Ioo 0 ρ ×ˢ Set.univ
  have hQ : IsPreconnected Q := isPreconnected_Ioo.prod isPreconnected_univ
  let D := γ '' Q
  have hnorm : ∀ p ∈ Q, dist (γ p) 0 < ε := by
    rintro ⟨r, θ⟩ ⟨⟨hr0, hr1⟩, -⟩
    have h1 : r < ε / 2 := lt_of_lt_of_le hr1 (min_le_left _ _)
    rw [dist_pi_lt_iff hε]
    intro i
    fin_cases i
    · simp only [γ, Fin.zero_eta, Matrix.cons_val_zero, Pi.zero_apply, dist_zero_right, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      rw [Real.norm_of_nonneg hr0.le]
      linarith
    · simpa [γ] using hε
  have hne : ∀ p ∈ Q, γ p ≠ 0 := by
    rintro ⟨r, θ⟩ ⟨⟨hr0, hr1⟩, -⟩ h
    have := congrFun h 0
    simp only [γ, Matrix.cons_val_zero, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero, or_false,
      Complex.ofReal_eq_zero] at this
    exact hr0.ne' this
  have hsq : ∀ p ∈ Q, (p.1 ^ 2, 2 * p.2) ∈ Q ∧ toFun F9 (γ p) = γ (p.1 ^ 2, 2 * p.2) := by
    rintro ⟨r, θ⟩ ⟨⟨hr0, hr1⟩, -⟩
    have hh : r < 1 / 2 := lt_of_lt_of_le hr1 (min_le_right _ _)
    refine ⟨⟨⟨by positivity, by nlinarith⟩, trivial⟩, ?_⟩
    rw [toFun_F9]
    funext i
    fin_cases i
    · simp only [γ, Fin.zero_eta, Matrix.cons_val_zero]
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf
    · simp [γ]
  have haxes : ∀ p ∈ Q, φ (γ p) 0 * φ (γ p) 1 = 0 := fun p hp =>
    axes_of_conj φ (hball (hnorm p hp)).2 (hball (hnorm p hp)).1 (by simp [γ])
  have hφne : ∀ p ∈ Q, φ (γ p) ≠ 0 := by
    intro p hp h
    exact hne p hp (φ.injOn (hball (hnorm p hp)).2 hsrc (by rw [h, h0]))
  let ψ : ℝ × ℝ → (Fin 2 → ℂ) := fun p => φ (γ p)
  have hψ : ContinuousOn ψ Q := fun p hp =>
    ((φ.continuousAt (hball (hnorm p hp)).2).comp hγ.continuousAt).continuousWithinAt
  have hconn : IsPreconnected (ψ '' Q) := hQ.image ψ hψ
  let U : Set (Fin 2 → ℂ) := {w | w 0 ≠ 0}
  let V : Set (Fin 2 → ℂ) := {w | w 1 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (continuous_apply 0) continuous_const
  have hV : IsOpen V := isOpen_ne_fun (continuous_apply 1) continuous_const
  have hcover : ψ '' Q ⊆ U ∪ V := by
    rintro _ ⟨p, hp, rfl⟩
    by_contra hc
    simp only [U, V, Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
    apply hφne p hp
    funext i
    fin_cases i
    · exact hc.1
    · exact hc.2
  have hswap : ∀ p ∈ Q, (ψ p ∈ U → ψ (p.1 ^ 2, 2 * p.2) ∈ V) ∧
      (ψ p ∈ V → ψ (p.1 ^ 2, 2 * p.2) ∈ U) := by
    intro p hp
    have h1 : φ (toFun F9 (γ p)) = toFun G9 (φ (γ p)) := (hball (hnorm p hp)).1.self_of_nhds
    rw [(hsq p hp).2, toFun_G9] at h1
    constructor
    · intro h
      change φ (γ _) 1 ≠ 0
      rw [h1]
      exact pow_ne_zero 2 (show φ (γ p) 0 ≠ 0 from h)
    · intro h
      change φ (γ _) 0 ≠ 0
      rw [h1]
      exact pow_ne_zero 2 (show φ (γ p) 1 ≠ 0 from h)
  have hp0 : ((ρ / 2, 0) : ℝ × ℝ) ∈ Q := ⟨⟨by positivity, by linarith⟩, trivial⟩
  have hp1 := (hsq _ hp0).1
  have hmeetU : (ψ '' Q ∩ U).Nonempty := by
    rcases hcover ⟨_, hp0, rfl⟩ with h | h
    · exact ⟨_, ⟨_, hp0, rfl⟩, h⟩
    · exact ⟨_, ⟨_, hp1, rfl⟩, (hswap _ hp0).2 h⟩
  have hmeetV : (ψ '' Q ∩ V).Nonempty := by
    rcases hcover ⟨_, hp0, rfl⟩ with h | h
    · exact ⟨_, ⟨_, hp1, rfl⟩, (hswap _ hp0).1 h⟩
    · exact ⟨_, ⟨_, hp0, rfl⟩, h⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, hpU, hpV⟩ := hconn U V hU hV hcover hmeetU hmeetV
  exact mul_ne_zero hpU hpV (haxes p hp)

/-- **OP9 fails.** -/
theorem op9 : Superattracting F9 ∧ Superattracting G9 ∧ order F9 = order G9 ∧
    Dominant F9 ∧ Dominant G9 ∧
    (∀ z, toFun F9 z = 0 → z = 0) ∧ (∀ z, toFun G9 z = 0 → z = 0) ∧
    pcrit F9 = pcrit G9 ∧ HolConjSets (pcrit F9) (pcrit G9) ∧
    ¬ TopConj (toFun F9) (toFun G9) ∧ ¬ HolConj (toFun F9) (toFun G9) := by
  refine ⟨⟨by rw [toFun_F9]; funext i; fin_cases i <;> simp, order_F9.ge⟩,
    ⟨by rw [toFun_G9]; funext i; fin_cases i <;> simp, order_G9.ge⟩,
    by rw [order_F9, order_G9], ?_, ?_, ?_, ?_, by rw [pcrit_F9, pcrit_G9], ?_,
    not_topConj_F9_G9, fun h => not_topConj_F9_G9 h.topConj⟩
  · intro h
    have h1 := congrArg (eval (fun _ => (1 : ℂ))) h
    simp [jacDet, Matrix.det_fin_two, F9, pderiv_X] at h1
  · intro h
    have h1 := congrArg (eval (fun _ => (1 : ℂ))) h
    simp [jacDet, Matrix.det_fin_two, G9, pderiv_X] at h1
  · intro z hz
    rw [toFun_F9] at hz
    funext i
    have := congrFun hz
    fin_cases i
    · simpa using this 0
    · simpa using this 1
  · intro z hz
    rw [toFun_G9] at hz
    funext i
    have := congrFun hz
    fin_cases i
    · simpa using this 1
    · simpa using this 0
  · rw [pcrit_F9, pcrit_G9]
    exact HolConjSets.refl _

/-! ### OP7 -/

noncomputable def F7 : PolyMap 3 := ![X 0 ^ 2, X 1 ^ 2, X 0 * X 2 + X 1 ^ 3]
noncomputable def H7 : PolyMap 3 := ![X 0 ^ 2, X 1 ^ 2, X 0 * X 2]

theorem toFun_F7 (z : Fin 3 → ℂ) : toFun F7 z = ![z 0 ^ 2, z 1 ^ 2, z 0 * z 2 + z 1 ^ 3] := by
  funext i; fin_cases i <;> simp [toFun, F7]

theorem toFun_H7 (z : Fin 3 → ℂ) : toFun H7 z = ![z 0 ^ 2, z 1 ^ 2, z 0 * z 2] := by
  funext i; fin_cases i <;> simp [toFun, H7]

theorem component_F7 (d : ℕ) (i : Fin 3) : homogeneousComponent d (F7 i) =
    (if d = 2 then H7 i else 0) + (if d = 3 then (![0, 0, X 1 ^ 3] : PolyMap 3) i else 0) := by
  have key : ∀ (m : ℕ) (p : MvPolynomial (Fin 3) ℂ), p.IsHomogeneous m →
      homogeneousComponent d p = if d = m then p else 0 := by
    intro m p hp
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr hp)]
  fin_cases i
  · simp [F7, H7, key 2 _ (isHomogeneous_X_pow (0 : Fin 3) 2)]
  · simp [F7, H7, key 2 _ (isHomogeneous_X_pow (1 : Fin 3) 2)]
  · have h1 : (X 0 * X 2 : MvPolynomial (Fin 3) ℂ).IsHomogeneous 2 :=
      (isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 2)
    simp [F7, H7, key 2 _ h1, key 3 _ (isHomogeneous_X_pow (1 : Fin 3) 3)]

theorem order_F7 : order F7 = 2 := by
  apply le_antisymm
  · refine Nat.sInf_le ⟨0, ?_⟩
    rw [component_F7]
    simp [H7]
  · refine le_csInf ⟨2, 0, by rw [component_F7]; simp [H7]⟩ ?_
    rintro d ⟨i, hi⟩
    by_contra hd
    apply hi
    rw [component_F7, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]

theorem leading_F7 : leading F7 = H7 := by
  funext i
  rw [leading, order_F7, component_F7]
  simp

theorem crit_F7 : crit F7 = {z | z 0 * z 1 = 0} := by
  ext z
  simp [crit, jacDet, Matrix.det_fin_three, F7, pderiv_X]
  tauto

theorem pcrit_F7 : pcrit F7 = {z | z 0 * z 1 = 0} := by
  rw [pcrit_eq_of_mapsTo, crit_F7]
  intro z hz
  rw [crit_F7] at hz ⊢
  simpa [toFun_F7] using hz

theorem not_holConj_F7_H7 : ¬ HolConj (toFun F7) (toFun H7) := by
  rintro ⟨φ, hsrc, h0, han, hans, hconj⟩
  have hgood := hconj.and (φ.open_source.mem_nhds hsrc)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hgood
  have hmem : ∀ a b c : ℂ, ‖a‖ < ε → ‖b‖ < ε → ‖c‖ < ε → dist ![a, b, c] (0 : Fin 3 → ℂ) < ε := by
    intro a b c ha hb hc
    rw [dist_pi_lt_iff hε]
    intro i
    fin_cases i
    · simpa using ha
    · simpa using hb
    · simpa using hc
  have hz : ‖(0 : ℂ)‖ < ε := by simpa using hε
  have hF : ∀ y t : ℂ, toFun F7 ![0, y, t] = ![0, y ^ 2, y ^ 3] := by
    intro y t
    rw [toFun_F7]
    funext i; fin_cases i <;> simp
  have heq : ∀ y t : ℂ, ‖y‖ < ε → ‖t‖ < ε →
      φ ![0, y ^ 2, y ^ 3] 0 = φ ![0, y, t] 0 ^ 2 ∧
      φ ![0, y ^ 2, y ^ 3] 1 = φ ![0, y, t] 1 ^ 2 ∧
      φ ![0, y ^ 2, y ^ 3] 2 = φ ![0, y, t] 0 * φ ![0, y, t] 2 := by
    intro y t hy ht
    have h := (hball (hmem 0 y t hz hy ht)).1
    rw [hF, toFun_H7] at h
    refine ⟨?_, ?_, ?_⟩
    · simpa using congrFun h 0
    · simpa using congrFun h 1
    · simpa using congrFun h 2
  -- the hyperplane `x = 0` is sent into itself
  have step1 : ∀ y t : ℂ, ‖y‖ < ε → ‖t‖ < ε → φ ![0, y, t] 0 = 0 := by
    intro y t₀ hy ht₀
    by_contra hne
    let v := φ ![0, y, t₀]
    have hfin : (Set.pi Set.univ fun i : Fin 3 => ({v i, -v i} : Set ℂ)).Finite :=
      Set.Finite.pi fun i => Set.toFinite _
    have hinf : (Metric.ball (0 : ℂ) ε).Infinite :=
      infinite_of_mem_nhds 0 (Metric.ball_mem_nhds 0 hε)
    refine hinf ?_
    refine Set.Finite.of_finite_image (f := fun t => φ ![0, y, t]) (hfin.subset ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩ i -
      have ht' : ‖t‖ < ε := by simpa using ht
      obtain ⟨a0, a1, a2⟩ := heq y t hy ht'
      obtain ⟨b0, b1, b2⟩ := heq y t₀ hy ht₀
      have c0 := sq_eq_sq_iff_eq_or_eq_neg.mp (a0.symm.trans b0)
      have c1 := sq_eq_sq_iff_eq_or_eq_neg.mp (a1.symm.trans b1)
      have c2 := a2.symm.trans b2
      fin_cases i
      · exact c0
      · exact c1
      · rcases c0 with c0 | c0
        · left
          rw [c0] at c2
          exact mul_left_cancel₀ hne c2
        · right
          rw [c0] at c2
          have : φ ![0, y, t₀] 0 * φ ![0, y, t] 2 = φ ![0, y, t₀] 0 * -φ ![0, y, t₀] 2 := by
            linear_combination -c2
          exact mul_left_cancel₀ hne this
    · intro s hs t ht hst
      have hs' : ‖s‖ < ε := by simpa using hs
      have ht' : ‖t‖ < ε := by simpa using ht
      have := φ.injOn (hball (hmem 0 y s hz hy hs')).2 (hball (hmem 0 y t hz hy ht')).2 hst
      simpa using congrFun this 2
  have step2 : ∀ y : ℂ, ‖y‖ < ε → φ ![0, y ^ 2, y ^ 3] 2 = 0 := by
    intro y hy
    rw [(heq y 0 hy hz).2.2, step1 y 0 hy hz, zero_mul]
  -- first derivatives
  have hstrict := han.hasStrictFDerivAt
  set φ' := fderiv ℂ φ 0 with hφ'
  have hinj : ∀ w, φ' w = 0 → w = 0 := by
    intro w hw
    have h1 : HasFDerivAt φ φ' 0 := hstrict.hasFDerivAt
    have hans' : AnalyticAt ℂ φ.symm (φ 0) := by rw [h0]; exact hans
    have h2 := hans'.differentiableAt.hasFDerivAt.comp (0 : Fin 3 → ℂ) h1
    have h3 : (φ.symm ∘ φ) =ᶠ[𝓝 0] id := φ.eventually_left_inverse hsrc
    have h4 := (h2.congr_of_eventuallyEq h3.symm).unique (hasFDerivAt_id (0 : Fin 3 → ℂ))
    have h5 := congrArg (fun L : (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ) => L w) h4
    simpa [hw] using h5.symm
  let e : Fin 3 → ℂ := ![0, 0, 1]
  have hline : ∀ t : ℂ, t • e = ![0, 0, t] := by
    intro t; funext i; fin_cases i <;> simp [e]
  have hder : ∀ i, (∀ t : ℂ, ‖t‖ < ε → φ ![0, 0, t] i = 0) → φ' e i = 0 := by
    intro i hi
    have h1 : HasFDerivAt (fun z => φ z i) ((ContinuousLinearMap.proj i).comp φ') 0 :=
      (hasFDerivAt_pi'.mp hstrict.hasFDerivAt) i
    have h2 : HasDerivAt (fun t : ℂ => t • e) e 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const e
    have h3 : HasFDerivAt (fun z => φ z i) ((ContinuousLinearMap.proj i).comp φ') ((0 : ℂ) • e) := by
      rw [zero_smul]; exact h1
    have h4 := h3.comp_hasDerivAt (0 : ℂ) h2
    have h5 : (fun t : ℂ => φ (t • e) i) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with t ht
      rw [hline]
      exact hi t (by simpa using ht)
    have h6 := (h4.congr_of_eventuallyEq h5.symm).unique (hasDerivAt_const (0 : ℂ) (0 : ℂ))
    simpa using h6
  have d0 : φ' e 0 = 0 := hder 0 fun t ht => step1 0 t hz ht
  have d1 : φ' e 1 = 0 := by
    refine hder 1 fun t ht => ?_
    have h := (heq 0 t hz ht).2.1
    have : (![0, 0 ^ 2, 0 ^ 3] : Fin 3 → ℂ) = 0 := by funext i; fin_cases i <;> simp
    rw [this, h0] at h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp h.symm
  have d2 : φ' e 2 = 0 := by
    let u : ℂ → (Fin 3 → ℂ) := fun y => ![0, y ^ 2, y ^ 3]
    let w : ℂ → (Fin 3 → ℂ) := fun y => ![0, y ^ 2, -y ^ 3]
    have hu : Tendsto u (𝓝 0) (𝓝 0) := by
      have hc : Continuous u := by fun_prop
      have : u 0 = 0 := by funext i; fin_cases i <;> simp [u]
      simpa [this] using hc.tendsto 0
    have hw : Tendsto w (𝓝 0) (𝓝 0) := by
      have hc : Continuous w := by fun_prop
      have : w 0 = 0 := by funext i; fin_cases i <;> simp [w]
      simpa [this] using hc.tendsto 0
    have hlo := hstrict.isLittleO.comp_tendsto (hu.prodMk_nhds hw)
    by_contra hne
    have hpos : 0 < ‖φ' e 2‖ := norm_pos_iff.mpr hne
    have hbound := hlo.bound (half_pos hpos)
    have hev := hbound.and (Metric.ball_mem_nhds (0 : ℂ) hε)
    obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp hev
    let y : ℂ := ((δ / 2 : ℝ) : ℂ)
    have hy : dist y 0 < δ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
    have hy0 : y ≠ 0 := by
      simp only [y, ne_eq, Complex.ofReal_eq_zero]; linarith
    obtain ⟨hb1, hb2⟩ := hb hy
    have hyε : ‖y‖ < ε := by simpa using hb2
    have hdiff : u y - w y = (2 * y ^ 3) • e := by
      funext i; fin_cases i <;> simp [u, w, e]; ring
    simp only [Function.comp_apply] at hb1
    rw [hdiff, map_smul] at hb1
    have hcoord := (norm_le_pi_norm (φ (u y) - φ (w y) - (2 * y ^ 3) • φ' e) 2).trans hb1
    have e1 : φ (u y) 2 = 0 := step2 y hyε
    have e2 : φ (w y) 2 = 0 := by
      have := step2 (-y) (by simpa using hyε)
      have h' : (![0, (-y) ^ 2, (-y) ^ 3] : Fin 3 → ℂ) = w y := by
        funext i; fin_cases i
        · simp [w]
        · simp [w]
        · simp [w]; ring
      rwa [h'] at this
    have hne1 : ‖e‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; fin_cases i <;> simp [e]
    have hs : 0 < ‖2 * y ^ 3‖ := norm_pos_iff.mpr (mul_ne_zero two_ne_zero (pow_ne_zero 3 hy0))
    rw [Pi.sub_apply, Pi.sub_apply, e1, e2, Pi.smul_apply, sub_zero, zero_sub, norm_neg, smul_eq_mul,
      norm_mul, norm_smul] at hcoord
    nlinarith [mul_le_mul_of_nonneg_left hne1 hs.le]
  have he : e = 0 := by
    apply hinj
    funext i
    fin_cases i
    · exact d0
    · exact d1
    · exact d2
  have := congrFun he 2
  simp [e] at this

/-- **OP7 fails**, even with a dominant leading part. -/
theorem op7 : Superattracting F7 ∧ Dominant F7 ∧ Dominant (leading F7) ∧
    (∃ v, v ≠ 0 ∧ toFun (leading F7) v = 0) ∧
    (∀ (c : ℂ), ∀ z ∈ pcrit F7, c • z ∈ pcrit F7) ∧
    ¬ HolConj (toFun F7) (toFun (leading F7)) := by
  rw [leading_F7]
  refine ⟨⟨by rw [toFun_F7]; funext i; fin_cases i <;> simp, order_F7.ge⟩, ?_, ?_,
    ⟨![0, 0, 1], ?_, ?_⟩, ?_, not_holConj_F7_H7⟩
  · intro h
    have h1 := congrArg (eval (fun _ => (1 : ℂ))) h
    simp [jacDet, Matrix.det_fin_three, F7, pderiv_X] at h1
  · intro h
    have h1 := congrArg (eval (fun _ => (1 : ℂ))) h
    simp [jacDet, Matrix.det_fin_three, H7, pderiv_X] at h1
  · intro h
    have := congrFun h 2
    simp at this
  · rw [toFun_H7]
    funext i; fin_cases i <;> simp
  · intro c z hz
    rw [pcrit_F7] at hz ⊢
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hz ⊢
    linear_combination c ^ 2 * hz

end LocalHolomorphicDynamics
