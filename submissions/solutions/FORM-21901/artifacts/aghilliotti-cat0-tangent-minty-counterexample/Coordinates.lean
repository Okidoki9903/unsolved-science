import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-!
Exact coordinate part of the CAT(0) tangent-bundle counterexample.
The written proof identifies these formulas with tangent inner products in
the glued Euclidean space. No CAT(0) gluing theorem is asserted here.
-/

open Set

namespace GluedPlane
noncomputable section

def b : ℝ := √3 / 2

theorem b_pos : 0 < b := by
  unfold b
  positivity

theorem b_sq : b^2 = 3/4 := by
  unfold b
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  nlinarith

def norm (x y : ℝ) : ℝ := √(x^2+y^2)

theorem norm_nonneg (x y : ℝ) : 0 ≤ norm x y :=
  Real.sqrt_nonneg _

theorem norm_sq (x y : ℝ) : (norm x y)^2 = x^2+y^2 :=
  Real.sq_sqrt (by positivity)

def projection (i : Fin 3) (x y : ℝ) : ℝ :=
  if i = 0 then x else if i = 1 then -x/2 + b*y else -x/2 - b*y

def transverse (i : Fin 3) (x y : ℝ) : ℝ :=
  if i = 0 then y else if i = 1 then -b*x-y/2 else b*x-y/2

theorem projection_square (i : Fin 3) (x y : ℝ) :
    projection i x y ^ 2 + |transverse i x y| ^ 2 = (norm x y)^2 := by
  rw [sq_abs, norm_sq]
  have bx := congrArg (fun t : ℝ => t*x^2) b_sq
  have by' := congrArg (fun t : ℝ => t*y^2) b_sq
  fin_cases i <;> norm_num [projection, transverse] <;> nlinarith

theorem one_small_projection (x y : ℝ) :
    ∃ i : Fin 3, projection i x y ≤ -(norm x y)/2 := by
  let r := norm x y
  let p := x
  let q := -x/2 + b*y
  let s := -x/2 - b*y
  have hs : p+q+s = 0 := by dsimp [p,q,s]; ring
  have hsq : p^2+q^2+s^2 = 3*r^2/2 := by
    dsimp [p,q,s,r]
    rw [norm_sq]
    have hb := congrArg (fun z : ℝ => z*y^2) b_sq
    nlinarith
  by_contra! h
  have hp : 0 < p+r/2 := by
    have h0 := h (0 : Fin 3)
    norm_num [projection] at h0
    dsimp [p,r]
    linarith
  have hq : 0 < q+r/2 := by
    have h1 := h (1 : Fin 3)
    norm_num [projection] at h1
    dsimp [q,r]
    linarith
  have ht : 0 < s+r/2 := by
    have h2 := h (2 : Fin 3)
    norm_num [projection] at h2
    dsimp [s,r]
    linarith
  have hh := congrArg (fun z : ℝ => (z+3*r/2)^2) hs
  nlinarith [mul_pos hp hq, mul_pos hp ht, mul_pos hq ht]

def planarTest (r p m : ℝ) : ℝ := r^2 + 1/2 - (3/2)*p - b*m

theorem planar_test_positive {r p m : ℝ}
    (hr : 0 ≤ r) (hp : p ≤ -r/2) (_hm : 0 ≤ m) (h : p^2+m^2=r^2) :
    planarTest r p m ≥ r^2+1/2 := by
  have hpp : r^2/4 ≤ p^2 := by
    nlinarith [mul_nonneg (show 0 ≤ -p-r/2 by linarith)
      (show 0 ≤ -p+r/2 by linarith)]
  have hb := congrArg (fun z : ℝ => z*r^2) b_sq
  have hm' : m ≤ b*r := by
    by_contra! hcontra
    have hprod : 0 < (m-b*r)*(m+b*r) := by
      apply mul_pos (sub_pos.mpr hcontra)
      have := mul_nonneg b_pos.le hr
      linarith
    nlinarith
  have hbound := mul_le_mul_of_nonneg_left hm' b_pos.le
  unfold planarTest
  nlinarith

theorem main_violation (x y : ℝ) :
    ∃ i : Fin 3, 0 < planarTest (norm x y) (projection i x y) |transverse i x y| := by
  obtain ⟨i, hi⟩ := one_small_projection x y
  have h := planar_test_positive (norm_nonneg x y) hi (abs_nonneg _)
    (projection_square i x y)
  exact ⟨i, lt_of_lt_of_le (by positivity) h⟩

theorem anchor_pairing : (1/2 : ℝ)*(3/2) - b*b = 0 := by
  nlinarith [b_sq]

def seamNumerator (u v : ℝ) : ℝ := b*u - v/2

def unfoldedTest (u v : ℝ) : ℝ :=
  planarTest (norm u v) (-u/2-b*v) |seamNumerator u v|

def apexTest (r : ℝ) : ℝ := r*(r+1)+(1/2)*(r+1)

theorem unfolded_formula {u v : ℝ} (h : 0 ≤ seamNumerator u v) :
    unfoldedTest u v = u^2+v^2+1/2+2*b*v := by
  unfold unfoldedTest planarTest
  rw [abs_of_nonneg h, norm_sq]
  unfold seamNumerator
  nlinarith [congrArg (fun z : ℝ => z*u) b_sq]

theorem apex_test_positive {r : ℝ} (hr : 0 ≤ r) : 0 < apexTest r := by
  unfold apexTest
  positivity

theorem wing_violation (u v : ℝ) (hv : 0 ≤ v) :
    0 < if 0 ≤ seamNumerator u v then unfoldedTest u v else apexTest (norm u v) := by
  split_ifs with h
  · rw [unfolded_formula h]
    have hp := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) b_pos.le) hv
    positivity
  · exact apex_test_positive (norm_nonneg u v)

theorem v_realized_in_unit_ball (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (1-t/2)^2+(b*t)^2 ≤ 1 := by
  have hb := congrArg (fun z : ℝ => z*t^2) b_sq
  nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]

def crossing (u v : ℝ) : ℝ := seamNumerator u v / (b+v)

theorem crossing_nonnegative_iff (u v : ℝ) (hv : 0 ≤ v) :
    0 ≤ crossing u v ↔ 0 ≤ seamNumerator u v := by
  unfold crossing
  rw [le_div_iff₀ (add_pos_of_pos_of_nonneg b_pos hv), zero_mul]

inductive Point
  | main (x y : ℝ)
  | wing (page : Fin 3) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 < v)

def checkedPairing (z : Point) (i : Fin 3) : Option ℝ :=
  match z with
  | .main x y => some (planarTest (norm x y) (projection i x y) |transverse i x y|)
  | .wing j u v _ _ =>
      if i = j then none
      else some (if 0 ≤ seamNumerator u v then unfoldedTest u v else apexTest (norm u v))

theorem every_point_obstructed (z : Point) :
    ∃ (i : Fin 3) (value : ℝ), checkedPairing z i = some value ∧ 0 < value := by
  cases z with
  | main x y =>
      obtain ⟨i, hi⟩ := main_violation x y
      exact ⟨i, _, rfl, hi⟩
  | wing j u v hu hv =>
      let i : Fin 3 := if j = 0 then 1 else 0
      have hne : i ≠ j := by
        dsimp [i]
        split_ifs with h
        · subst j
          decide
        · exact Ne.symm h
      exact ⟨i, _, by simp [checkedPairing, hne], wing_violation u v hv.le⟩

/-- Generic maximal-extension step. Its inputs are exactly the seed
compatibility and strict obstruction verified by the coordinate proof. -/
theorem maximal_extension_no_candidate {X E : Type*} (compatible : E → E → Prop)
    (seed : Set E) (candidate : X → E)
    (hseed : ∀ ⦃a b⦄, a ∈ seed → b ∈ seed → compatible a b)
    (hblock : ∀ x, ∃ e ∈ seed, ¬ compatible (candidate x) e) :
    ∃ M : Set E, seed ⊆ M ∧
      (∀ ⦃a b⦄, a ∈ M → b ∈ M → compatible a b) ∧
      (∀ N : Set E, M ⊆ N →
        (∀ ⦃a b⦄, a ∈ N → b ∈ N → compatible a b) → N ⊆ M) ∧
      ∀ x, candidate x ∉ M := by
  let S : Set (Set E) := {s | seed ⊆ s ∧ ∀ ⦃a b⦄, a ∈ s → b ∈ s → compatible a b}
  have hS : seed ∈ S := ⟨Subset.rfl, hseed⟩
  obtain ⟨M, hsub, hmax⟩ := zorn_subset_nonempty S (by
    intro chain hchainS hchain hne
    refine ⟨⋃₀ chain, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨s, hs⟩ := hne
      intro a ha
      exact mem_sUnion.mpr ⟨s, hs, (hchainS hs).1 ha⟩
    · intro a b ha hb
      obtain ⟨s, hs, ha'⟩ := mem_sUnion.mp ha
      obtain ⟨t, ht, hb'⟩ := mem_sUnion.mp hb
      rcases hchain.total hs ht with hst | hts
      · exact (hchainS ht).2 (hst ha') hb'
      · exact (hchainS hs).2 ha' (hts hb')
    · intro s hs a ha
      exact mem_sUnion.mpr ⟨s, hs, ha⟩) seed hS
  refine ⟨M, hsub, hmax.1.2, ?_, ?_⟩
  · intro N hMN hN
    exact hmax.2 ⟨hsub.trans hMN, hN⟩ hMN
  · intro x hx
    obtain ⟨e, he, hab⟩ := hblock x
    exact hab (hmax.1.2 hx (hsub he))

end
end GluedPlane
