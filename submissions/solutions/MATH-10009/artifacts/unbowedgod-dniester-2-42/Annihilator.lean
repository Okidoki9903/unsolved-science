import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open MonoidAlgebra

namespace Dniester242

/-- The lamplighter group `(ℤ/2) ≀ ℤ`: finitely supported lamp configurations on `ℤ` and a position. -/
@[ext] structure Lamp where
  lamps : ℤ →₀ ZMod 2
  pos : ℤ

namespace Lamp

/-- Translation of a configuration by `m`. -/
noncomputable def shift (m : ℤ) (β : ℤ →₀ ZMod 2) : ℤ →₀ ZMod 2 :=
  Finsupp.equivMapDomain (Equiv.addRight m) β

@[simp] lemma shift_apply (m : ℤ) (β : ℤ →₀ ZMod 2) (i : ℤ) : shift m β i = β (i - m) := by
  simp [shift, Finsupp.equivMapDomain_apply, sub_eq_add_neg]

noncomputable instance : Group Lamp where
  mul g h := ⟨g.lamps + shift g.pos h.lamps, g.pos + h.pos⟩
  one := ⟨0, 0⟩
  inv g := ⟨-shift (-g.pos) g.lamps, -g.pos⟩
  mul_assoc g h k := by
    refine Lamp.ext (Finsupp.ext fun i => ?_) (add_assoc _ _ _)
    change (g.lamps i + shift g.pos h.lamps i) + shift (g.pos + h.pos) k.lamps i =
      g.lamps i + shift g.pos (h.lamps + shift h.pos k.lamps) i
    simp [add_assoc, sub_sub]
  one_mul g := by
    refine Lamp.ext (Finsupp.ext fun i => ?_) (zero_add _)
    change (0 : ZMod 2) + shift 0 g.lamps i = g.lamps i
    simp
  mul_one g := by
    refine Lamp.ext (Finsupp.ext fun i => ?_) (add_zero _)
    change g.lamps i + shift g.pos 0 i = g.lamps i
    simp
  inv_mul_cancel g := by
    refine Lamp.ext (Finsupp.ext fun i => ?_) (neg_add_cancel _)
    exact neg_add_cancel (shift (-g.pos) g.lamps i)

@[simp] lemma mul_pos' (g h : Lamp) : (g * h).pos = g.pos + h.pos := rfl
@[simp] lemma mul_lamps (g h : Lamp) (i : ℤ) : (g * h).lamps i = g.lamps i + h.lamps (i - g.pos) := by
  change (g.lamps + shift g.pos h.lamps) i = _
  simp
@[simp] lemma one_pos' : (1 : Lamp).pos = 0 := rfl
@[simp] lemma one_lamps : (1 : Lamp).lamps = 0 := rfl

/-- The lamp at the origin. -/
noncomputable def a : Lamp := ⟨Finsupp.single 0 1, 0⟩
/-- The unit translation. -/
noncomputable def t : Lamp := ⟨0, 1⟩

@[simp] lemma a_pos : a.pos = 0 := rfl
@[simp] lemma t_pos : t.pos = 1 := rfl
@[simp] lemma t_lamps : t.lamps = 0 := rfl
lemma a_lamps (i : ℤ) : a.lamps i = if i = 0 then 1 else 0 := by
  simp [a, Finsupp.single_apply, eq_comm]

lemma a_mul_a : a * a = 1 := by
  refine Lamp.ext (Finsupp.ext fun i => ?_) (by simp)
  simp only [mul_lamps, a_pos, sub_zero, a_lamps, one_lamps, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs
  · decide
  · simp

lemma a_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_left a_mul_a

end Lamp

open Lamp

variable {K : Type*} [Field K]

/-- The element `(1 - t)(1 + a)` of the group algebra. -/
noncomputable def x (K : Type*) [Field K] : MonoidAlgebra K Lamp :=
  (1 - single t 1) * (1 + single a 1)

/-- The left annihilator of an element, as a left ideal. -/
noncomputable def leftAnn {R : Type*} [Ring R] (r : R) : Submodule R R :=
  LinearMap.ker (LinearMap.toSpanSingleton R R r)

lemma mem_leftAnn {R : Type*} [Ring R] (r u : R) : u ∈ leftAnn r ↔ u * r = 0 := by
  simp [leftAnn]

/-- What a group element shows at lamps `s` and `s + j`, together with its position. -/
def see (j s : ℤ) (g : Lamp) : ℤ × ZMod 2 × ZMod 2 := (g.pos, g.lamps s, g.lamps (s + j))

/-- Push an element of the group algebra forward along `see`. -/
noncomputable def Q (j s : ℤ) : MonoidAlgebra K Lamp →+ (ℤ × ZMod 2 × ZMod 2 →₀ K) :=
  (Finsupp.mapDomain.addMonoidHom (see j s)).comp
    (coeffAddEquiv (R := K) (M := Lamp)).toAddMonoidHom

lemma Q_apply (j s : ℤ) (u : MonoidAlgebra K Lamp) : Q j s u = u.coeff.mapDomain (see j s) := rfl

lemma Q_single (j s : ℤ) (g : Lamp) (r : K) :
    Q j s (single g r) = Finsupp.single (see j s g) r := by
  simp [Q_apply]

lemma Q_left (j s : ℤ) (g : Lamp) (r : K) (u : MonoidAlgebra K Lamp) :
    Q j s (single g r * u) = r • (Q j (s - g.pos) u).mapDomain
      (fun y => (g.pos + y.1, g.lamps s + y.2.1, g.lamps (s + j) + y.2.2)) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [mul_add, map_add, hu, hv, map_add (Q j (s - g.pos)), Finsupp.mapDomain_add, smul_add]
  | single h c =>
    rw [single_mul_single, Q_single, Q_single, Finsupp.mapDomain_single, Finsupp.smul_single,
      smul_eq_mul]
    congr 1
    simp [see, sub_add_eq_add_sub]

lemma Q_right_t (j s n : ℤ) (e : ZMod 2 × ZMod 2) (u : MonoidAlgebra K Lamp) :
    Q j s (u * single t 1) (n, e) = Q j s u (n - 1, e) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [add_mul, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hu, hv]
  | single h c =>
    rw [single_mul_single, Q_single, Q_single, Finsupp.single_apply, Finsupp.single_apply, mul_one]
    refine if_congr ?_ rfl rfl
    simp [see, Prod.ext_iff, eq_sub_iff_add_eq]

lemma Q_right_a (j s n : ℤ) (e : ZMod 2 × ZMod 2) (hs : n ≠ s) (hj : n ≠ s + j)
    (u : MonoidAlgebra K Lamp) :
    Q j s (u * single a 1) (n, e) = Q j s u (n, e) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u v hu hv => rw [add_mul, map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hu, hv]
  | single h c =>
    rw [single_mul_single, Q_single, Q_single, Finsupp.single_apply, Finsupp.single_apply, mul_one]
    refine if_congr ?_ rfl rfl
    by_cases hn : h.pos = n
    · have h1 : s - h.pos ≠ 0 := by rw [hn]; exact sub_ne_zero.2 hs.symm
      have h2 : s + j - h.pos ≠ 0 := by rw [hn]; exact sub_ne_zero.2 hj.symm
      simp [see, a_lamps, h1, h2]
    · simp [see, Prod.ext_iff, hn]

/-- If `v (1 + a) = 0` then `v = v' - v' a` for some `v'`. -/
lemma exists_of_mul_one_add_a (v : MonoidAlgebra K Lamp) (hv : v * (1 + single a 1) = 0) :
    ∃ v' : MonoidAlgebra K Lamp, v = v' - v' * single a 1 := by
  classical
  have key : ∀ g : Lamp, v.coeff (g * a) = -v.coeff g := by
    intro g
    have h := congrArg (fun z : MonoidAlgebra K Lamp => z.coeff g) hv
    simp only [mul_add, mul_one, coeff_add, Finsupp.add_apply, coeff_mul_single_apply, a_inv,
      coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h
    exact eq_neg_of_add_eq_zero_right h
  refine ⟨ofCoeff (v.coeff.filter fun g => g.lamps g.pos = 0), ?_⟩
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  have hg : (g * a).lamps (g * a).pos = g.lamps g.pos + 1 := by simp [a_lamps]
  simp only [coeff_sub, Finsupp.sub_apply, coeff_mul_single_apply, a_inv, mul_one,
    Finsupp.filter_apply, hg]
  have : g.lamps g.pos = 0 ∨ g.lamps g.pos = 1 := by
    generalize g.lamps g.pos = z
    revert z; decide
  rcases this with h | h
  · simp [h]
  · have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h, key, h2]

/-- Away from the two observed lamps, the pushforward of an annihilating element is constant. -/
lemma Q_step {u : MonoidAlgebra K Lamp} (hu : u ∈ leftAnn (x K)) (j s n : ℤ)
    (e : ZMod 2 × ZMod 2) (hs : n ≠ s) (hj : n ≠ s + j) :
    Q j s u (n, e) = Q j s u (n - 1, e) := by
  rw [mem_leftAnn, x, ← mul_assoc] at hu
  obtain ⟨v', hv'⟩ := exists_of_mul_one_add_a _ hu
  have h := congrArg (fun z => Q j s z (n, e)) hv'
  simp only [mul_sub, mul_one, map_sub, Finsupp.sub_apply, Q_right_t, Q_right_a j s n e hs hj,
    sub_self] at h
  exact sub_eq_zero.1 h

lemma Q_chain {u : MonoidAlgebra K Lamp} (hu : u ∈ leftAnn (x K)) (j s p q : ℤ)
    (e : ZMod 2 × ZMod 2) (hpq : p ≤ q) (h : ∀ m, p < m → m ≤ q → m ≠ s ∧ m ≠ s + j) :
    Q j s u (q, e) = Q j s u (p, e) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, q = p + k := ⟨(q - p).toNat, by omega⟩
  clear hpq
  induction k with
  | zero => simp
  | succ k ih =>
    have hq := h (p + (k + 1 : ℕ)) (by omega) le_rfl
    rw [Q_step hu j s _ e hq.1 hq.2, show p + ((k + 1 : ℕ) : ℤ) - 1 = p + k by push_cast; ring]
    exact ih fun m h1 h2 => h m h1 (by omega)

lemma Q_eq_zero_of_pos {u : MonoidAlgebra K Lamp} (j s n : ℤ) (e : ZMod 2 × ZMod 2)
    (h : ∀ g ∈ u.coeff.support, g.pos ≠ n) : Q j s u (n, e) = 0 := by
  classical
  by_contra hne
  have hm : (n, e) ∈ (u.coeff.mapDomain (see j s)).support := Finsupp.mem_support_iff.2 hne
  obtain ⟨g, hg, hge⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hm)
  exact h g hg (congrArg Prod.fst hge)

/-- Annihilating elements supported on positions in `[-B, B]` are invisible to every pair of lamps
at distance `2 B + 2`. -/
lemma Q_eq_zero {u : MonoidAlgebra K Lamp} (hu : u ∈ leftAnn (x K)) (B : ℤ) (hB0 : 0 ≤ B)
    (hB : ∀ g ∈ u.coeff.support, |g.pos| ≤ B) (s : ℤ) : Q (2 * B + 2) s u = 0 := by
  have far : ∀ n e, (n < -B ∨ B < n) → Q (2 * B + 2) s u (n, e) = 0 := by
    intro n e hn
    refine Q_eq_zero_of_pos _ _ _ _ fun g hg h => ?_
    have := abs_le.1 (hB g hg)
    omega
  refine Finsupp.ext fun ⟨n, e⟩ => ?_
  rw [Finsupp.coe_zero, Pi.zero_apply]
  rcases lt_or_ge n s with h1 | h1
  · rw [Q_chain hu _ s (min n (-B - 1)) n e (min_le_left _ _) fun m _ _ => by omega]
    exact far _ _ (Or.inl (by omega))
  rcases lt_or_ge n (s + (2 * B + 2)) with h2 | h2
  · rcases lt_or_ge s (-B) with h3 | h3
    · rw [Q_chain hu _ s s n e h1 fun m _ _ => by omega]
      exact far _ _ (Or.inl h3)
    · rw [← Q_chain hu _ s n (s + (2 * B + 2) - 1) e (by omega) fun m _ _ => by omega]
      exact far _ _ (Or.inr (by omega))
  · rw [← Q_chain hu _ s n (max n (B + 1)) e (le_max_left _ _) fun m _ _ => by omega]
    exact far _ _ (Or.inr (by omega))

/-- Elements invisible to every pair of lamps at distance `j` form a left ideal. -/
noncomputable def V (K : Type*) [Field K] (j : ℤ) :
    Submodule (MonoidAlgebra K Lamp) (MonoidAlgebra K Lamp) where
  carrier := {u | ∀ s, Q j s u = 0}
  add_mem' hu hv s := by rw [map_add, hu s, hv s, add_zero]
  zero_mem' s := map_zero _
  smul_mem' c u hu s := by
    rw [smul_eq_mul]
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp
    | add c d hc hd => rw [add_mul, map_add, hc, hd, add_zero]
    | single g r => rw [Q_left, hu, Finsupp.mapDomain_zero, smul_zero]

namespace Lamp

lemma mul_comm_of_pos {g h : Lamp} (hg : g.pos = 0) (hh : h.pos = 0) : g * h = h * g :=
  Lamp.ext (Finsupp.ext fun i => by simp [hg, hh, add_comm]) (by simp [hg, hh])

lemma t_pow (n : ℕ) : t ^ n = ⟨0, n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    exact Lamp.ext (Finsupp.ext fun i => by simp) (by simp)

/-- The lamp at position `n`. -/
noncomputable def b (n : ℕ) : Lamp := ⟨Finsupp.single (n : ℤ) 1, 0⟩

@[simp] lemma b_pos (n : ℕ) : (b n).pos = 0 := rfl

lemma b_lamps (n : ℕ) (i : ℤ) : (b n).lamps i = if i = n then 1 else 0 := by
  simp [b, Finsupp.single_apply, eq_comm]

lemma b_mul_b (n : ℕ) : b n * b n = 1 := by
  refine Lamp.ext (Finsupp.ext fun i => ?_) (by simp)
  simp only [mul_lamps, b_pos, sub_zero, b_lamps, one_lamps, Finsupp.coe_zero, Pi.zero_apply]
  split_ifs
  · decide
  · simp

lemma t_pow_mul_a (n : ℕ) : t ^ n * a = b n * t ^ n := by
  rw [t_pow]
  refine Lamp.ext (Finsupp.ext fun i => ?_) (by simp)
  simp [a_lamps, b_lamps, sub_eq_zero]

end Lamp

/-- The annihilating element `(1 - a) (1 - tᴶ a t⁻ᴶ) (1 + t + ⋯ + tᴶ⁻¹)`. -/
noncomputable def w (K : Type*) [Field K] (J : ℕ) : MonoidAlgebra K Lamp :=
  (1 - single a 1) * (1 - single (b J) 1) * ∑ i ∈ Finset.range J, single t 1 ^ i

lemma w_mem (J : ℕ) : w K J ∈ leftAnn (x K) := by
  rw [mem_leftAnn, w, x]
  set A : MonoidAlgebra K Lamp := single a 1 with hA
  set C : MonoidAlgebra K Lamp := single (b J) 1 with hC
  set T : MonoidAlgebra K Lamp := single t 1 with hT
  have hAA : A * A = 1 := by rw [hA, single_mul_single, a_mul_a, mul_one]; rfl
  have hCC : C * C = 1 := by rw [hC, single_mul_single, b_mul_b, mul_one]; rfl
  have hAC : A * C = C * A := by
    rw [hA, hC, single_mul_single, single_mul_single, mul_comm_of_pos rfl rfl]
  have hT' : T ^ J * A = C * T ^ J := by
    rw [hT, hA, hC, single_pow, one_pow, single_mul_single, single_mul_single, t_pow_mul_a]
  have hgeom : (∑ i ∈ Finset.range J, T ^ i) * (1 - T) = 1 - T ^ J := by
    exact geom_sum_mul_neg T J
  have h1 : (1 - A) * (1 - C) * (1 + A) = 0 := by
    have : (1 - A) * (1 - C) = (1 - C) * (1 - A) := by
      simp only [mul_sub, sub_mul, mul_one, one_mul, hAC]; abel
    rw [this, mul_assoc]
    have : (1 - A) * (1 + A) = 0 := by
      simp only [mul_add, sub_mul, mul_one, one_mul, hAA]; abel
    rw [this, mul_zero]
  have h2 : (1 - A) * (1 - C) * (T ^ J * (1 + A)) = 0 := by
    have : T ^ J * (1 + A) = (1 + C) * T ^ J := by
      simp only [mul_add, add_mul, mul_one, one_mul, hT']
    rw [this, mul_assoc, ← mul_assoc (1 - C)]
    have : (1 - C) * (1 + C) = 0 := by
      simp only [mul_add, sub_mul, mul_one, one_mul, hCC]; abel
    rw [this, zero_mul, mul_zero]
  calc (1 - A) * (1 - C) * (∑ i ∈ Finset.range J, T ^ i) * ((1 - T) * (1 + A))
      = (1 - A) * (1 - C) * ((∑ i ∈ Finset.range J, T ^ i) * (1 - T)) * (1 + A) := by
        simp only [mul_assoc]
    _ = (1 - A) * (1 - C) * (1 + A) - (1 - A) * (1 - C) * (T ^ J * (1 + A)) := by
        rw [hgeom, mul_sub, sub_mul, mul_one]; simp only [mul_assoc]
    _ = 0 := by rw [h1, h2, sub_zero]

lemma w_notMem (J : ℕ) (hJ : 0 < J) : w K J ∉ V K J := by
  intro h
  have h0 := congrArg (fun f => f ((0 : ℤ), ((0 : ZMod 2), (0 : ZMod 2)))) (h 0)
  have hw : w K J = ∑ i ∈ Finset.range J, (single (t ^ i) 1 - single (a * t ^ i) 1 -
      (single (b J * t ^ i) 1 - single (a * b J * t ^ i) 1)) := by
    rw [w, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [single_pow, one_pow, mul_sub, sub_mul, one_mul, mul_one, single_mul_single]
  have hJ' : ¬ (0 : ℤ) = J := by omega
  have key : Q (J : ℤ) 0 (w K J) ((0 : ℤ), ((0 : ZMod 2), (0 : ZMod 2))) = 1 := by
    rw [hw, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single 0]
    · simp [Q_single, see, a_lamps, b_lamps, hJ']
    · intro i _ hi
      simp [Q_single, see, t_pow, hi]
    · intro h; exact absurd (Finset.mem_range.2 hJ) h
  rw [key] at h0
  simp at h0

/-- For every field `K`, the left annihilator of `(1 - t)(1 + a)` in the group algebra of the
lamplighter group is not finitely generated as a left ideal. -/
theorem leftAnn_not_fg (K : Type*) [Field K] : ¬ (leftAnn (x K)).FG := by
  classical
  rintro ⟨S, hS⟩
  obtain ⟨B, hB⟩ := Finset.exists_le
    (S.biUnion fun u : MonoidAlgebra K Lamp => u.coeff.support.image fun g => |g.pos|)
  set B' : ℕ := B.toNat with hB'
  have hle : leftAnn (x K) ≤ V K ((2 * B' + 2 : ℕ) : ℤ) := by
    rw [← hS, Submodule.span_le]
    intro u hu s
    have hu' : u ∈ leftAnn (x K) := by rw [← hS]; exact Submodule.subset_span hu
    have := Q_eq_zero hu' (B' : ℤ) (by omega) (fun g hg => ?_) s
    · simpa using this
    · have := hB |g.pos| (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_image_of_mem _ hg⟩)
      omega
  exact w_notMem (2 * B' + 2) (by omega) (hle (w_mem _))

/-! ### Sanity checks -/

lemma Lamp.t_zpow (n : ℤ) : t ^ n = ⟨0, n⟩ := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ n ih =>
    rw [zpow_add_one, ih]
    exact Lamp.ext (Finsupp.ext fun i => by simp) (by simp)
  | pred n ih =>
    rw [zpow_sub_one, ih, mul_inv_eq_iff_eq_mul]
    exact Lamp.ext (Finsupp.ext fun i => by simp) (by simp)

/-- The group `Lamp` is generated by the two elements `a` and `t`. -/
lemma Lamp.closure_eq_top : Subgroup.closure {a, t} = ⊤ := by
  refine (Subgroup.eq_top_iff' _).2 fun g => ?_
  have ha : a ∈ Subgroup.closure {a, t} := Subgroup.subset_closure (by simp)
  have ht : ∀ n : ℤ, t ^ n ∈ Subgroup.closure {a, t} := fun n =>
    Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) n
  have key : ∀ α : ℤ →₀ ZMod 2, (⟨α, 0⟩ : Lamp) ∈ Subgroup.closure {a, t} := by
    intro α
    induction α using Finsupp.induction with
    | zero => exact Subgroup.one_mem _
    | single_add i z β _ hz hβ =>
      have hz1 : z = 1 := by revert z; decide
      have hmul : (⟨Finsupp.single i z + β, 0⟩ : Lamp) =
          (t ^ i * a * t ^ (-i)) * ⟨β, 0⟩ := by
        rw [t_zpow, t_zpow]
        refine Lamp.ext (Finsupp.ext fun j => ?_) (by simp)
        simp [hz1, a_lamps, Finsupp.single_apply, sub_eq_zero, eq_comm]
      rw [hmul]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (ht i) ha) (ht (-i))) hβ
  have hg : g = ⟨g.lamps, 0⟩ * t ^ g.pos := by
    rw [t_zpow]
    exact Lamp.ext (Finsupp.ext fun i => by simp) (by simp)
  rw [hg]
  exact Subgroup.mul_mem _ (key _) (ht _)

/-- The annihilator is not zero, so the statement is about a genuine zero divisor. -/
lemma leftAnn_ne_bot (K : Type*) [Field K] : leftAnn (x K) ≠ ⊥ := by
  intro h
  have hw : w K 1 = 0 := by
    have := w_mem (K := K) 1
    rwa [h, Submodule.mem_bot] at this
  exact w_notMem (K := K) 1 one_pos (hw ▸ Submodule.zero_mem _)

/-- **Dniester Notebook 2.42** (A. E. Zalesski), answered in the negative.  The question: is it true
that the left annihilator of every element of a group algebra over a field is finitely generated as
a left ideal?  One group, generated by two elements, gives a counterexample over every field. -/
theorem dniester_2_42 : ∃ (G : Type) (_ : Group G),
    (∃ g h : G, Subgroup.closure {g, h} = ⊤) ∧
    ∀ (K : Type*) [Field K], ∃ r : MonoidAlgebra K G, ¬ (leftAnn r).FG :=
  ⟨Lamp, inferInstance, ⟨a, t, Lamp.closure_eq_top⟩, fun K _ => ⟨x K, leftAnn_not_fg K⟩⟩

/-- The same answer as the literal negation of the question. -/
theorem dniester_2_42_literal :
    ¬ ∀ (K : Type*) (_ : Field K) (G : Type) (_ : Group G) (r : MonoidAlgebra K G),
      (leftAnn r).FG := by
  intro h
  obtain ⟨G, _, _, hG⟩ := dniester_2_42
  obtain ⟨r, hr⟩ := hG (ULift ℚ)
  exact hr (h _ inferInstance G inferInstance r)

end Dniester242
