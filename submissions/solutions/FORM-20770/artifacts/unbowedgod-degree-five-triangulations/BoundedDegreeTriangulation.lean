import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Nat.Log
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic

/-!
# FORM-20770, Problem 9 (M. Abam), Dagstuhl Seminar 09111, 2009

"Given `n` points in `ℝ²`, can one find a subset of size `Ω(n)` that has a bounded degree
triangulation?  More precisely, for a given constant `c`, what is the minimum value `t` such that
any set of `n` points has a subset of `t` points such that it has a triangulation of maximum
degree `c`?"

Main results: `max_degree_five` and `no_linear_subset`.  For every `c ≤ 5` the answer is no:
there are `n` points in general position all of whose subsets with a triangulation of maximum
degree at most `5` have at most `6 (⌈log₂ n⌉ + 1)` points.
Conversely (`max_degree_four_lower`) every set of more than `4^L` points in general position has a
subset of `L + 2` points with a triangulation of maximum degree at most `4`.  So the answer is
`Θ(log n)` for `c = 4` and `c = 5`.  The case `c ≥ 6` is not settled here.
-/

open Finset

namespace BoundedDegreeTriangulation

/-- Points of the Euclidean plane, in coordinates. -/
abbrev Pt := ℝ × ℝ

/-- `𝒯` is a triangulation of the finite point set `S`: a finite set of nondegenerate closed
triangles with vertices in `S`, containing no further point of `S`, with pairwise disjoint
interiors, and covering exactly the convex hull of `S`.  (Every point of `S` lies in the hull, so
it lies in some triangle, so it is a vertex of that triangle.) -/
structure IsTriangulation (S : Finset Pt) (𝒯 : Finset (Finset Pt)) : Prop where
  subset : ∀ T ∈ 𝒯, T ⊆ S
  card_three : ∀ T ∈ 𝒯, T.card = 3
  nondegenerate : ∀ T ∈ 𝒯, ¬ Collinear ℝ (T : Set Pt)
  empty : ∀ T ∈ 𝒯, ∀ p ∈ S, p ∈ convexHull ℝ (T : Set Pt) → p ∈ T
  disjoint : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' →
    Disjoint (interior (convexHull ℝ (T : Set Pt))) (interior (convexHull ℝ (T' : Set Pt)))
  cover : (⋃ T ∈ 𝒯, convexHull ℝ (T : Set Pt)) = convexHull ℝ (S : Set Pt)

open Classical in
/-- Degree of `v` in a triangulation of `S`: the number of other points of `S` joined to `v` by an
edge, that is, sharing a triangle with `v`. -/
noncomputable def degree (S : Finset Pt) (𝒯 : Finset (Finset Pt)) (v : Pt) : ℕ :=
  (S.filter fun w => w ≠ v ∧ ∃ T ∈ 𝒯, v ∈ T ∧ w ∈ T).card

/-- Twice the signed area of the triangle `p q r`. -/
def orient (p q r : Pt) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

lemma three_distinct {T : Finset Pt} (h : T.card = 3) {v : Pt} (hv : v ∈ T) :
    ∃ w a, v ≠ w ∧ v ≠ a ∧ w ≠ a ∧ T = {v, w, a} := by
  have h2 : (T.erase v).card = 2 := by rw [card_erase_of_mem hv, h]
  obtain ⟨w, a, hwa, he⟩ := card_eq_two.mp h2
  have hw : w ∈ T.erase v := by simp [he]
  have ha : a ∈ T.erase v := by simp [he]
  refine ⟨w, a, (ne_of_mem_erase hw).symm, (ne_of_mem_erase ha).symm, hwa, ?_⟩
  rw [← insert_erase hv, he]

lemma orient_ne_zero {v w a : Pt} (hvw : v ≠ w) (h : ¬ Collinear ℝ ({v, w, a} : Set Pt)) :
    orient v w a ≠ 0 := by
  intro h0
  apply h
  rw [collinear_iff_of_mem (p₀ := v) (by simp)]
  refine ⟨w - v, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  unfold orient at h0
  rcases hp with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · by_cases h1 : w.1 - v.1 = 0
    · have h2 : w.2 - v.2 ≠ 0 := by
        intro h2
        exact hvw (Prod.ext (by linarith) (by linarith))
      have h3 : p.1 - v.1 = 0 := by
        rw [h1] at h0
        have : (w.2 - v.2) * (p.1 - v.1) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left h2
      refine ⟨(p.2 - v.2) / (w.2 - v.2), ?_⟩
      ext
      · simp [h1]; linarith
      · simp; field_simp; ring
    · refine ⟨(p.1 - v.1) / (w.1 - v.1), ?_⟩
      ext
      · simp; field_simp; ring
      · simp; field_simp; linarith

lemma mem_hull_three {v w a p : Pt} :
    p ∈ convexHull ℝ ({v, w, a} : Set Pt) ↔
      ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x + y + z = 1 ∧ x • v + y • w + z • a = p := by
  constructor
  · intro h
    rw [convexHull_insert (by simp), mem_convexJoin] at h
    obtain ⟨q, hq, r, hr, hp⟩ := h
    rw [Set.mem_singleton_iff] at hq
    subst hq
    rw [convexHull_pair] at hr
    obtain ⟨s, t, hs, ht, hst, rfl⟩ := hr
    obtain ⟨b, c, hb, hc, hbc, rfl⟩ := hp
    refine ⟨b, c * s, c * t, hb, mul_nonneg hc hs, mul_nonneg hc ht, ?_, ?_⟩
    · rw [add_assoc, ← mul_add, hst, mul_one, hbc]
    · rw [smul_add, smul_smul, smul_smul, add_assoc]
  · rintro ⟨x, y, z, hx, hy, hz, hs, rfl⟩
    have hc := convex_convexHull ℝ ({v, w, a} : Set Pt)
    have hm : ∀ q ∈ ({v, w, a} : Set Pt), q ∈ convexHull ℝ ({v, w, a} : Set Pt) :=
      fun q hq => subset_convexHull ℝ _ hq
    have := hc.sum_mem (t := (Finset.univ : Finset (Fin 3))) (w := ![x, y, z]) (z := ![v, w, a])
      (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, hs])
      (by intro i _; fin_cases i <;> (apply hm; simp))
    simpa [Fin.sum_univ_three] using this

/-- Points strictly to the left of the three sides of a positively oriented triangle are interior. -/
lemma mem_interior_of_orient {v w a p : Pt} (h1 : 0 < orient v w p) (h2 : 0 < orient w a p)
    (h3 : 0 < orient a v p) : p ∈ interior (convexHull ℝ ({v, w, a} : Set Pt)) := by
  let U : Set Pt := {p | 0 < orient v w p ∧ 0 < orient w a p ∧ 0 < orient a v p}
  have o1 : IsOpen {p : Pt | 0 < orient v w p} :=
    isOpen_lt continuous_const (by unfold orient; fun_prop)
  have o2 : IsOpen {p : Pt | 0 < orient w a p} :=
    isOpen_lt continuous_const (by unfold orient; fun_prop)
  have o3 : IsOpen {p : Pt | 0 < orient a v p} :=
    isOpen_lt continuous_const (by unfold orient; fun_prop)
  have hU : IsOpen U := o1.inter (o2.inter o3)
  refine interior_maximal ?_ hU ⟨h1, h2, h3⟩
  rintro q ⟨q1, q2, q3⟩
  rw [mem_hull_three]
  have hD : orient v w q + orient w a q + orient a v q = orient v w a := by unfold orient; ring
  have hp : 0 < orient v w a := by rw [← hD]; positivity
  refine ⟨orient w a q / orient v w a, orient a v q / orient v w a, orient v w q / orient v w a,
    by positivity, by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, ← add_div, div_eq_one_iff_eq hp.ne', ← hD]; ring
  · have hne := hp.ne'
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      unfold orient; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      unfold orient; ring

/-- Two positively oriented triangles on the same side of a common directed edge overlap. -/
lemma overlap {v w a b : Pt} (ha : 0 < orient v w a) (hb : 0 < orient v w b) :
    ∃ p, p ∈ interior (convexHull ℝ ({v, w, a} : Set Pt)) ∧
      p ∈ interior (convexHull ℝ ({v, w, b} : Set Pt)) := by
  let m : ℝ → Pt := fun t =>
    ((v.1 + w.1) / 2 - t * (w.2 - v.2), (v.2 + w.2) / 2 + t * (w.1 - v.1))
  have hvw : 0 < (w.1 - v.1) ^ 2 + (w.2 - v.2) ^ 2 := by
    rcases eq_or_ne (w.1 - v.1) 0 with h | h
    · rcases eq_or_ne (w.2 - v.2) 0 with h' | h'
      · unfold orient at ha; rw [h, h'] at ha; simp at ha
      · positivity
    · positivity
  have hm : Continuous m := by fun_prop
  have key : ∀ c, 0 < orient v w c → ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 < orient w c (m t) ∧ 0 < orient c v (m t) := by
    intro c hc
    have c1 : Continuous fun t => orient w c (m t) := by unfold orient; fun_prop
    have c2 : Continuous fun t => orient c v (m t) := by unfold orient; fun_prop
    have e1 : 0 < orient w c (m 0) := by
      have : orient w c (m 0) = orient v w c / 2 := by simp only [orient, m]; ring
      rw [this]; linarith
    have e2 : 0 < orient c v (m 0) := by
      have : orient c v (m 0) = orient v w c / 2 := by simp only [orient, m]; ring
      rw [this]; linarith
    have h1 := (c1.tendsto 0).eventually (lt_mem_nhds e1)
    have h2 := (c2.tendsto 0).eventually (lt_mem_nhds e2)
    exact (h1.and h2).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨ta, tb⟩, ht⟩ :=
    (((key a ha).and (key b hb)).and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  have ht : 0 < t := ht
  have h0 : 0 < orient v w (m t) := by
    have : orient v w (m t) = t * ((w.1 - v.1) ^ 2 + (w.2 - v.2) ^ 2) := by
      simp only [orient, m]; ring
    rw [this]; positivity
  exact ⟨m t, mem_interior_of_orient h0 ta.1 ta.2, mem_interior_of_orient h0 tb.1 tb.2⟩

section count

variable {S : Finset Pt} {𝒯 : Finset (Finset Pt)}

/-- Every vertex has at least as many neighbours as incident triangles. -/
lemma card_triangles_le_degree (h : IsTriangulation S 𝒯) (v : Pt) :
    (𝒯.filter fun T => v ∈ T).card ≤ degree S 𝒯 v := by
  classical
  have ex : ∀ T ∈ 𝒯.filter (fun T => v ∈ T),
      ∃ w a, v ≠ w ∧ T = ({v, w, a} : Finset Pt) ∧ 0 < orient v w a := by
    intro T hT
    rw [mem_filter] at hT
    obtain ⟨w, a, hw, ha, hwa, he⟩ := three_distinct (h.card_three T hT.1) hT.2
    have hnd := h.nondegenerate T hT.1
    have hne : orient v w a ≠ 0 := by
      apply orient_ne_zero hw
      rw [he] at hnd
      simpa using hnd
    rcases lt_or_gt_of_ne hne with hl | hg
    · refine ⟨a, w, ha, ?_, ?_⟩
      · rw [he]; congr 1; exact pair_comm w a
      · have : orient v a w = - orient v w a := by unfold orient; ring
        rw [this]; linarith
    · exact ⟨w, a, hw, he, hg⟩
  choose! f g hf1 hf2 hf3 using ex
  unfold degree
  apply card_le_card_of_injOn f
  · intro T hT
    have hT' : T ∈ 𝒯.filter (fun T => v ∈ T) := hT
    have hw : f T ∈ T := by
      have : f T ∈ ({v, f T, g T} : Finset Pt) := by simp
      rwa [← hf2 T hT'] at this
    have hm := mem_filter.mp hT'
    rw [mem_coe, mem_filter]
    exact ⟨h.subset T hm.1 hw, (hf1 T hT').symm, T, hm.1, hm.2, hw⟩
  · intro T hT T' hT' hff
    have hT : T ∈ 𝒯.filter (fun T => v ∈ T) := hT
    have hT' : T' ∈ 𝒯.filter (fun T => v ∈ T) := hT'
    by_contra hne
    have hd := h.disjoint T (mem_filter.mp hT).1 T' (mem_filter.mp hT').1 hne
    have o1 := hf3 T hT
    have o2 := hf3 T' hT'
    rw [← hff] at o2
    obtain ⟨p, p1, p2⟩ := overlap o1 o2
    have e1 := hf2 T hT
    have e2 := hf2 T' hT'
    rw [← hff] at e2
    rw [e1, e2] at hd
    push_cast at hd
    exact Set.disjoint_left.mp hd p1 p2

/-- The vertical line through `v` meets the triangle `T` strictly above (`s = 1`) or strictly
below (`s = -1`) its vertex `v`. -/
def Mid (T : Finset Pt) (v : Pt) (s : ℝ) : Prop :=
  v ∈ T ∧ ∃ ε > 0, ((v.1, v.2 + s * ε) : Pt) ∈ convexHull ℝ (T : Set Pt)

/-- A triangle with three different abscissae has one middle vertex, and the vertical line through
it meets the triangle on one side only. -/
lemma mid_unique {T : Finset Pt} (hc : T.card = 3) (hx : ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p = q)
    {v v' : Pt} {s s' : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (h : Mid T v s) (h' : Mid T v' s') : v = v' ∧ s = s' := by
  obtain ⟨hv, ε, hε, he⟩ := h
  obtain ⟨hv', ε', hε', he'⟩ := h'
  obtain ⟨w, a, hvw, hva, hwa, hT⟩ := three_distinct hc hv
  have hwT : w ∈ T := by simp [hT]
  have haT : a ∈ T := by simp [hT]
  have xw : w.1 - v.1 ≠ 0 := fun h => hvw (hx v hv w hwT (by linarith))
  have xa : a.1 - v.1 ≠ 0 := fun h => hva (hx v hv a haT (by linarith))
  have xwa : w.1 - a.1 ≠ 0 := fun h => hwa (hx w hwT a haT (by linarith))
  rw [hT] at he he'
  push_cast at he he'
  rw [mem_hull_three] at he he'
  obtain ⟨x, y, z, x0, y0, z0, hsum, hp⟩ := he
  obtain ⟨x', y', z', x0', y0', z0', hsum', hp'⟩ := he'
  have p1 := congrArg Prod.fst hp
  have p2 := congrArg Prod.snd hp
  have p1' := congrArg Prod.fst hp'
  have p2' := congrArg Prod.snd hp'
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at p1 p2 p1' p2'
  have hxe : x = 1 - y - z := by linarith
  have hxe' : x' = 1 - y' - z' := by linarith
  subst hxe hxe'
  have q1 : y * (w.1 - v.1) + z * (a.1 - v.1) = 0 := by linarith
  have q2 : y * (w.2 - v.2) + z * (a.2 - v.2) = s * ε := by linarith
  have hsε : s * ε ≠ 0 := by
    rcases hs with rfl | rfl <;> simp [hε.ne']
  have hsε' : s' * ε' ≠ 0 := by
    rcases hs' with rfl | rfl <;> simp [hε'.ne']
  have ypos : 0 < y := by
    rcases y0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at q1 q2
      have : z = 0 := by
        have : z * (a.1 - v.1) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right xa
      rw [this] at q2; apply hsε; linarith
  have zpos : 0 < z := by
    rcases z0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at q1 q2
      have : y = 0 := by
        have : y * (w.1 - v.1) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right xw
      rw [this] at q2; apply hsε; linarith
  -- `v` is strictly between `w` and `a`
  have hprod : (w.1 - v.1) * (a.1 - v.1) < 0 := by
    have : z * ((w.1 - v.1) * (a.1 - v.1)) = - (y * (w.1 - v.1) ^ 2) := by
      have : z * (a.1 - v.1) = - (y * (w.1 - v.1)) := by linarith
      calc z * ((w.1 - v.1) * (a.1 - v.1)) = (w.1 - v.1) * (z * (a.1 - v.1)) := by ring
        _ = _ := by rw [this]; ring
    have h2 : 0 < y * (w.1 - v.1) ^ 2 := by positivity
    by_contra hcon
    push Not at hcon
    have := mul_nonneg z0 hcon
    linarith
  have hvv : v' = v := by
    rw [hT] at hv'
    simp only [mem_insert, mem_singleton] at hv'
    rcases hv' with h | h | h
    · exact h
    · exfalso
      subst h
      -- `v' = w` would be strictly between `v` and `a`
      have r1 : (1 - y' - z') * (v.1 - v'.1) + z' * (a.1 - v'.1) = 0 := by linarith
      have r2 : (1 - y' - z') * (v.2 - v'.2) + z' * (a.2 - v'.2) = s' * ε' := by linarith
      have hsgn : 0 < (v.1 - v'.1) * (a.1 - v'.1) := by nlinarith [sq_nonneg (v.1 - v'.1), sq_pos_of_ne_zero xw]
      have t1 : (1 - y' - z') * (v.1 - v'.1) ^ 2 + z' * ((v.1 - v'.1) * (a.1 - v'.1)) = 0 := by
        have := congrArg (fun t => (v.1 - v'.1) * t) r1
        simp only [mul_zero] at this
        linarith
      have t2 : 0 ≤ (1 - y' - z') * (v.1 - v'.1) ^ 2 := mul_nonneg x0' (sq_nonneg _)
      have t3 : 0 ≤ z' * ((v.1 - v'.1) * (a.1 - v'.1)) := mul_nonneg z0' hsgn.le
      have u1 : 1 - y' - z' = 0 := by
        have : (1 - y' - z') * (v.1 - v'.1) ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd (by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp h] : v'.1 - v.1 = 0) xw
      have u2 : z' = 0 := by
        have : z' * ((v.1 - v'.1) * (a.1 - v'.1)) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hsgn.ne'
      rw [u1, u2] at r2
      apply hsε'; linarith
    · exfalso
      subst h
      have r1 : (1 - y' - z') * (v.1 - v'.1) + y' * (w.1 - v'.1) = 0 := by linarith
      have r2 : (1 - y' - z') * (v.2 - v'.2) + y' * (w.2 - v'.2) = s' * ε' := by linarith
      have hsgn : 0 < (v.1 - v'.1) * (w.1 - v'.1) := by nlinarith [sq_nonneg (v.1 - v'.1), sq_pos_of_ne_zero xa]
      have t1 : (1 - y' - z') * (v.1 - v'.1) ^ 2 + y' * ((v.1 - v'.1) * (w.1 - v'.1)) = 0 := by
        have := congrArg (fun t => (v.1 - v'.1) * t) r1
        simp only [mul_zero] at this
        linarith
      have t2 : 0 ≤ (1 - y' - z') * (v.1 - v'.1) ^ 2 := mul_nonneg x0' (sq_nonneg _)
      have t3 : 0 ≤ y' * ((v.1 - v'.1) * (w.1 - v'.1)) := mul_nonneg y0' hsgn.le
      have u1 : 1 - y' - z' = 0 := by
        have : (1 - y' - z') * (v.1 - v'.1) ^ 2 = 0 := by linarith
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd (by nlinarith [pow_eq_zero_iff (two_ne_zero) |>.mp h] : v'.1 - v.1 = 0) xa
      have u2 : y' = 0 := by
        have : y' * ((v.1 - v'.1) * (w.1 - v'.1)) = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_right hsgn.ne'
      rw [u1, u2] at r2
      apply hsε'; linarith
  refine ⟨hvv.symm, ?_⟩
  subst hvv
  have q1' : y' * (w.1 - v'.1) + z' * (a.1 - v'.1) = 0 := by linarith
  have q2' : y' * (w.2 - v'.2) + z' * (a.2 - v'.2) = s' * ε' := by linarith
  -- the weights are proportional
  have hprop : y' * z = y * z' := by
    have : (y' * z - y * z') * (a.1 - v'.1) = 0 := by
      have e1 : z * (a.1 - v'.1) = - (y * (w.1 - v'.1)) := by linarith
      have e2 : z' * (a.1 - v'.1) = - (y' * (w.1 - v'.1)) := by linarith
      calc (y' * z - y * z') * (a.1 - v'.1) = y' * (z * (a.1 - v'.1)) - y * (z' * (a.1 - v'.1)) := by ring
        _ = 0 := by rw [e1, e2]; ring
    have := (mul_eq_zero.mp this).resolve_right xa
    linarith
  have hfin : y' * (s * ε) = y * (s' * ε') := by
    rw [← q2, ← q2']
    calc y' * (y * (w.2 - v'.2) + z * (a.2 - v'.2))
        = y * (y' * (w.2 - v'.2)) + (y' * z) * (a.2 - v'.2) := by ring
      _ = _ := by rw [hprop]; ring
  rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
  · rfl
  · exfalso
    have : 0 ≤ y' * (1 * ε) := by positivity
    have : 0 < y * ε' := by positivity
    linarith
  · exfalso
    have : 0 ≤ y' * ε := by positivity
    have : 0 < y * (1 * ε') := by positivity
    linarith
  · rfl

/-- The point set `S` has points of its convex hull vertically above (`s = 1`) or below (`s = -1`)
the point `v`. -/
def Open (S : Finset Pt) (s : ℝ) (v : Pt) : Prop :=
  ∃ δ > 0, ((v.1, v.2 + s * δ) : Pt) ∈ convexHull ℝ (S : Set Pt)

lemma exists_mid (h : IsTriangulation S 𝒯) {v : Pt} (hv : v ∈ S) {s : ℝ} (hup : Open S s v) :
    ∃ T ∈ 𝒯, Mid T v s := by
  classical
  obtain ⟨δ, hδ, hd⟩ := hup
  let K : Set Pt := ⋃ T ∈ 𝒯.filter (fun T => v ∉ T), convexHull ℝ (T : Set Pt)
  have hK : IsClosed K :=
    isClosed_biUnion_finset fun T _ => T.finite_toSet.isClosed_convexHull ℝ
  have hvK : v ∉ K := by
    intro hm
    simp only [K, Set.mem_iUnion, mem_filter] at hm
    obtain ⟨T, ⟨hT, hvT⟩, hm⟩ := hm
    exact hvT (h.empty T hT v hv hm)
  let g : ℝ → Pt := fun t => (v.1, v.2 + s * (t * δ))
  have hg : Continuous g := by fun_prop
  have hg0 : g 0 = v := by simp [g]
  have e1 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), g t ∉ K := by
    have : Kᶜ ∈ nhds (g 0) := by rw [hg0]; exact hK.isOpen_compl.mem_nhds hvK
    exact ((hg.tendsto 0).eventually this).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 :=
    (eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨t1, t2⟩, t0⟩ := ((e1.and e2).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  have t0 : 0 < t := t0
  have hgt : g t ∈ convexHull ℝ (S : Set Pt) := by
    have := (convex_convexHull ℝ (S : Set Pt)) (subset_convexHull ℝ _ (mem_coe.mpr hv)) hd
      (sub_nonneg.mpr t2.le) t0.le (by ring)
    convert this using 1
    ext
    · simp [g]
      ring
    · simp [g]
      ring
  rw [← h.cover] at hgt
  simp only [Set.mem_iUnion] at hgt
  obtain ⟨T, hT, hTm⟩ := hgt
  refine ⟨T, hT, ?_, t * δ, by positivity, hTm⟩
  by_contra hvT
  apply t1
  simp only [K, Set.mem_iUnion, mem_filter]
  exact ⟨T, ⟨hT, hvT⟩, hTm⟩

open Classical in
/-- Sweeping a vertical line: every triangle is charged by its middle vertex. -/
lemma card_open_le (h : IsTriangulation S 𝒯) (hx : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) :
    (S.filter (Open S 1)).card + (S.filter (Open S (-1))).card ≤ 𝒯.card := by
  have hA : ∀ v ∈ S.filter (Open S 1), ∃ T ∈ 𝒯, Mid T v 1 := fun v hv =>
    exists_mid h (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have hB : ∀ v ∈ S.filter (Open S (-1)), ∃ T ∈ 𝒯, Mid T v (-1) := fun v hv =>
    exists_mid h (mem_filter.mp hv).1 (mem_filter.mp hv).2
  choose! f f1 f2 using hA
  choose! g g1 g2 using hB
  have mu : ∀ T ∈ 𝒯, ∀ {v v' : Pt} {s s' : ℝ}, (s = 1 ∨ s = -1) → (s' = 1 ∨ s' = -1) →
      Mid T v s → Mid T v' s' → v = v' ∧ s = s' := fun T hT _ _ _ _ hs hs' m m' =>
    mid_unique (h.card_three T hT)
      (fun p hp q hq => hx p (h.subset T hT hp) q (h.subset T hT hq)) hs hs' m m'
  have hfi : Set.InjOn f (S.filter (Open S 1) : Finset Pt) := by
    intro v hv v' hv' he
    have m := f2 v (mem_coe.mp hv)
    have m' := f2 v' (mem_coe.mp hv')
    rw [← he] at m'
    exact (mu (f v) (f1 v (mem_coe.mp hv)) (Or.inl rfl) (Or.inl rfl) m m').1
  have hgi : Set.InjOn g (S.filter (Open S (-1)) : Finset Pt) := by
    intro v hv v' hv' he
    have m := g2 v (mem_coe.mp hv)
    have m' := g2 v' (mem_coe.mp hv')
    rw [← he] at m'
    exact (mu (g v) (g1 v (mem_coe.mp hv)) (Or.inr rfl) (Or.inr rfl) m m').1
  have hdis : Disjoint ((S.filter (Open S 1)).image f) ((S.filter (Open S (-1))).image g) := by
    rw [disjoint_left]
    intro T hT hT'
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hT
    obtain ⟨v', hv', he⟩ := mem_image.mp hT'
    have m := f2 v hv
    have m' := g2 v' hv'
    rw [he] at m'
    have := (mu (f v) (f1 v hv) (Or.inl rfl) (Or.inr rfl) m m').2
    norm_num at this
  rw [← card_image_of_injOn hfi, ← card_image_of_injOn hgi, ← card_union_of_disjoint hdis]
  apply card_le_card
  intro T hT
  rcases mem_union.mp hT with hT | hT
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp hT
    exact f1 v hv
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp hT
    exact g1 v hv

/-- The degree sum of a triangulation is at least three times the number of triangles. -/
lemma three_mul_card_le (h : IsTriangulation S 𝒯) :
    3 * 𝒯.card ≤ ∑ v ∈ S, degree S 𝒯 v := by
  classical
  calc 3 * 𝒯.card = ∑ T ∈ 𝒯, 3 := by simp [mul_comm]
    _ = ∑ T ∈ 𝒯, (S.filter fun v => v ∈ T).card := by
        apply sum_congr rfl
        intro T hT
        have : S.filter (fun v => v ∈ T) = T := by
          ext v
          simp only [mem_filter]
          exact ⟨fun hv => hv.2, fun hv => ⟨h.subset T hT hv, hv⟩⟩
        rw [this, h.card_three T hT]
    _ = ∑ v ∈ S, (𝒯.filter fun T => v ∈ T).card :=
        (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v T => v ∈ T)).symm
    _ ≤ _ := sum_le_sum fun v _ => card_triangles_le_degree h v

open Classical in
/-- **Degree sum.**  If `u` points of `S` lie on the upper hull and `l` points on the lower hull,
then every triangulation of `S` has degree sum at least `6 |S| - 3 (u + l)`. -/
theorem degree_sum (h : IsTriangulation S 𝒯) (hx : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q) :
    6 * S.card ≤ ∑ v ∈ S, degree S 𝒯 v +
      3 * ((S.filter fun v => ¬ Open S 1 v).card + (S.filter fun v => ¬ Open S (-1) v).card) := by
  have h1 := card_open_le h hx
  have h2 := three_mul_card_le h
  have h3 := card_filter_add_card_filter_not (s := S) (Open S 1)
  have h4 := card_filter_add_card_filter_not (s := S) (Open S (-1))
  omega

end count

/-! ### The Erdős–Szekeres type point set -/

/-- Translation by `(4^m, 16^m)`. -/
def shift (m : ℕ) (p : Pt) : Pt := (p.1 + 4 ^ m, p.2 + 16 ^ m)

lemma shift_injective (m : ℕ) : Function.Injective (shift m) := by
  intro p q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [shift] at h1 h2
  exact Prod.ext (by linarith) (by linarith)

/-- The `2^m` points `(∑ bᵢ 4^i, ∑ bᵢ 16^i)` with binary digits `bᵢ`, `i < m`. -/
noncomputable def ES : ℕ → Finset Pt
  | 0 => {(0, 0)}
  | m + 1 => ES m ∪ (ES m).image (shift m)

lemma sixteen (m : ℕ) : (16 : ℝ) ^ m = 4 ^ m * 4 ^ m := by
  rw [← mul_pow]; norm_num

lemma mem_bounds (m : ℕ) : ∀ p ∈ ES m, 0 ≤ p.1 ∧ 3 * p.1 ≤ 4 ^ m - 1 ∧ 0 ≤ p.2 ∧
    15 * p.2 ≤ 4 ^ m * 4 ^ m - 1 := by
  induction m with
  | zero => intro p hp; simp [ES] at hp; subst hp; simp
  | succ m ih =>
    intro p hp
    have ha : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    simp only [ES, mem_union, mem_image] at hp
    rcases hp with hp | ⟨q, hq, rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih p hp
      exact ⟨h1, by nlinarith, h3, by nlinarith⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ih q hq
      simp only [shift, sixteen]
      exact ⟨by positivity, by nlinarith, by positivity, by nlinarith⟩

/-- Slopes between the two halves are large. -/
lemma cross (m : ℕ) {p q : Pt} (hp : p ∈ ES m) (hq : q ∈ ES m) :
    p.1 < (shift m q).1 ∧
    7 * 4 ^ m * ((shift m q).1 - p.1) ≤ 10 * ((shift m q).2 - p.2) ∧
    5 * ((shift m q).2 - p.2) ≤ 8 * 4 ^ m * ((shift m q).1 - p.1) := by
  obtain ⟨a1, a2, a3, a4⟩ := mem_bounds m p hp
  obtain ⟨b1, b2, b3, b4⟩ := mem_bounds m q hq
  have ha : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
  simp only [shift, sixteen]
  set a : ℝ := 4 ^ m
  refine ⟨by linarith, ?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Slopes inside `ES m` are small, and abscissae are distinct. -/
lemma slope (m : ℕ) : ∀ p ∈ ES m, ∀ q ∈ ES m, p ≠ q → p.1 ≠ q.1 ∧
    (p.1 < q.1 → 5 * (q.2 - p.2) ≤ 2 * 4 ^ m * (q.1 - p.1)) := by
  induction m with
  | zero => intro p hp q hq h; simp [ES] at hp hq; rw [hp, hq] at h; exact absurd rfl h
  | succ m ih =>
    intro p hp q hq h
    have ha : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    simp only [ES, mem_union, mem_image] at hp hq
    rcases hp with hp | ⟨p, hp, rfl⟩ <;> rcases hq with hq | ⟨q, hq, rfl⟩
    · obtain ⟨h1, h2⟩ := ih p hp q hq h
      refine ⟨h1, fun hlt => ?_⟩
      have := h2 hlt
      nlinarith [sub_pos.mpr hlt]
    · obtain ⟨h1, _, h3⟩ := cross m hp hq
      exact ⟨h1.ne, fun _ => by linarith⟩
    · obtain ⟨h1, _, _⟩ := cross m hq hp
      exact ⟨h1.ne', fun hlt => absurd hlt (not_lt.mpr h1.le)⟩
    · obtain ⟨h1, h2⟩ := ih p hp q hq (fun he => h (by rw [he]))
      simp only [shift]
      refine ⟨fun he => h1 (by linarith), fun hlt => ?_⟩
      have hlt : p.1 < q.1 := by linarith
      have := h2 hlt
      nlinarith [sub_pos.mpr hlt]

lemma ES_inj (m : ℕ) : ∀ p ∈ ES m, ∀ q ∈ ES m, p.1 = q.1 → p = q := by
  intro p hp q hq h
  by_contra hne
  exact (slope m p hp q hq hne).1 h

lemma card_ES (m : ℕ) : (ES m).card = 2 ^ m := by
  induction m with
  | zero => simp [ES]
  | succ m ih =>
    rw [ES, card_union_of_disjoint, card_image_of_injective _ (shift_injective m), ih, pow_succ]
    · ring
    · rw [disjoint_left]
      intro p hp hp'
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp'
      exact lt_irrefl _ (cross m hp hq).1

lemma llr (m : ℕ) {i j k : Pt} (hi : i ∈ ES m) (hj : j ∈ ES m) (hk : k ∈ ES m) (hij : i.1 < j.1) :
    0 < orient i j (shift m k) := by
  have h1 := (slope m i hi j hj (fun h => by rw [h] at hij; exact lt_irrefl _ hij)).2 hij
  obtain ⟨h2, h3, _⟩ := cross m hi hk
  have ha : (0 : ℝ) < 4 ^ m := by positivity
  unfold orient
  set X := j.1 - i.1
  set Y := (shift m k).1 - i.1
  have hX : 0 < X := sub_pos.mpr hij
  have hY : 0 < Y := sub_pos.mpr h2
  have e1 : 5 * (j.2 - i.2) * Y ≤ 2 * 4 ^ m * X * Y := mul_le_mul_of_nonneg_right h1 hY.le
  have e2 : 7 * 4 ^ m * Y * X ≤ 10 * ((shift m k).2 - i.2) * X := mul_le_mul_of_nonneg_right h3 hX.le
  have e3 : 0 < 4 ^ m * X * Y := by positivity
  nlinarith

lemma lrr (m : ℕ) {i j k : Pt} (hi : i ∈ ES m) (hj : j ∈ ES m) (hk : k ∈ ES m) (hjk : j.1 < k.1) :
    orient i (shift m j) (shift m k) < 0 := by
  have h1 := (slope m j hj k hk (fun h => by rw [h] at hjk; exact lt_irrefl _ hjk)).2 hjk
  obtain ⟨h2, h3, _⟩ := cross m hi hj
  have ha : (0 : ℝ) < 4 ^ m := by positivity
  have hid : orient i (shift m j) (shift m k) =
      ((shift m j).1 - i.1) * (k.2 - j.2) - ((shift m j).2 - i.2) * (k.1 - j.1) := by
    simp only [orient, shift]; ring
  rw [hid]
  set X := k.1 - j.1
  set Y := (shift m j).1 - i.1
  have hX : 0 < X := sub_pos.mpr hjk
  have hY : 0 < Y := sub_pos.mpr h2
  have e1 : 5 * (k.2 - j.2) * Y ≤ 2 * 4 ^ m * X * Y := mul_le_mul_of_nonneg_right h1 hY.le
  have e2 : 7 * 4 ^ m * Y * X ≤ 10 * ((shift m j).2 - i.2) * X := mul_le_mul_of_nonneg_right h3 hX.le
  have e3 : 0 < 4 ^ m * X * Y := by positivity
  nlinarith

lemma orient_shift (m : ℕ) (p q r : Pt) :
    orient (shift m p) (shift m q) (shift m r) = orient p q r := by
  simp only [orient, shift]; ring

/-- `ES m` is in general position. -/
lemma ES_general (m : ℕ) : ∀ p ∈ ES m, ∀ q ∈ ES m, ∀ r ∈ ES m, p.1 < q.1 → q.1 < r.1 →
    orient p q r ≠ 0 := by
  induction m with
  | zero =>
    intro p hp q hq r _ h
    simp [ES] at hp hq
    rw [hp, hq] at h
    exact absurd h (lt_irrefl _)
  | succ m ih =>
    intro p hp q hq r hr hpq hqr
    simp only [ES, mem_union, mem_image] at hp hq hr
    rcases hp with hp | ⟨p, hp, rfl⟩ <;> rcases hq with hq | ⟨q, hq, rfl⟩ <;>
      rcases hr with hr | ⟨r, hr, rfl⟩
    · exact ih p hp q hq r hr hpq hqr
    · exact (llr m hp hq hr hpq).ne'
    · exact absurd hqr (not_lt.mpr (cross m hr hq).1.le)
    · exact (lrr m hp hq hr (by simpa [shift] using hqr)).ne
    · exact absurd hpq (not_lt.mpr (cross m hq hp).1.le)
    · exact absurd hpq (not_lt.mpr (cross m hq hp).1.le)
    · exact absurd hqr (not_lt.mpr (cross m hr hq).1.le)
    · rw [orient_shift]
      exact ih p hp q hq r hr (by simpa [shift] using hpq) (by simpa [shift] using hqr)

/-- All triples of `Q` turn the same way: right for `s = 1` (a cap), left for `s = -1` (a cup). -/
def Turn (s : ℝ) (Q : Finset Pt) : Prop :=
  ∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ Q, p.1 < q.1 → q.1 < r.1 → s * orient p q r < 0

/-- Caps and cups of `ES m` have at most `m + 1` points. -/
lemma turn_card (m : ℕ) : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ Q ⊆ ES m, Turn s Q → Q.card ≤ m + 1 := by
  induction m with
  | zero =>
    intro s _ Q hQ _
    have := card_le_card hQ
    simpa [ES] using this
  | succ m ih =>
    intro s hs Q hQ hT
    classical
    let A := Q.filter fun p => p ∈ ES m
    let B := (ES m).filter fun p => shift m p ∈ Q
    have hAB : Q.card ≤ A.card + B.card := by
      have : Q ⊆ A ∪ B.image (shift m) := by
        intro p hp
        have := hQ hp
        simp only [ES, mem_union, mem_image] at this
        rcases this with h | ⟨q, hq, rfl⟩
        · exact mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)
        · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨hq, hp⟩))
      exact (card_le_card this).trans
        ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
    have hA : Turn s A := fun p hp q hq r hr =>
      hT p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 r (mem_filter.mp hr).1
    have hB : Turn s B := by
      intro p hp q hq r hr h1 h2
      rw [← orient_shift m]
      exact hT _ (mem_filter.mp hp).2 _ (mem_filter.mp hq).2 _ (mem_filter.mp hr).2
        (by simpa [shift] using h1) (by simpa [shift] using h2)
    have cA := ih s hs A (fun p hp => (mem_filter.mp hp).2) hA
    have cB := ih s hs B (filter_subset _ _) hB
    rcases hs with rfl | rfl
    · -- caps: two points on the left and one on the right turn left
      rcases B.eq_empty_or_nonempty with hBe | ⟨k, hk⟩
      · rw [hBe, card_empty] at hAB; omega
      · have : A.card ≤ 1 := by
          rw [card_le_one]
          intro i hi j hj
          by_contra hne
          have hi' := mem_filter.mp hi
          have hj' := mem_filter.mp hj
          have hk' := mem_filter.mp hk
          rcases lt_or_gt_of_ne (slope m i hi'.2 j hj'.2 hne).1 with hlt | hlt
          · have := hT i hi'.1 j hj'.1 _ hk'.2 hlt (cross m hj'.2 hk'.1).1
            have := llr m hi'.2 hj'.2 hk'.1 hlt
            linarith
          · have := hT j hj'.1 i hi'.1 _ hk'.2 hlt (cross m hi'.2 hk'.1).1
            have := llr m hj'.2 hi'.2 hk'.1 hlt
            linarith
        omega
    · rcases A.eq_empty_or_nonempty with hAe | ⟨i, hi⟩
      · rw [hAe, card_empty] at hAB; omega
      · have : B.card ≤ 1 := by
          rw [card_le_one]
          intro j hj k hk
          by_contra hne
          have hi' := mem_filter.mp hi
          have hj' := mem_filter.mp hj
          have hk' := mem_filter.mp hk
          rcases lt_or_gt_of_ne (slope m j hj'.1 k hk'.1 hne).1 with hlt | hlt
          · have := hT i hi'.1 _ hj'.2 _ hk'.2 (cross m hi'.2 hj'.1).1 (by simpa [shift] using hlt)
            have := lrr m hi'.2 hj'.1 hk'.1 hlt
            linarith
          · have := hT i hi'.1 _ hk'.2 _ hj'.2 (cross m hi'.2 hk'.1).1 (by simpa [shift] using hlt)
            have := lrr m hi'.2 hk'.1 hj'.1 hlt
            linarith
        omega

/-- The hull points on one side of a subset of `ES m` form a cap or a cup. -/
lemma turn_hull {m : ℕ} {S : Finset Pt} (hS : S ⊆ ES m) {s : ℝ} (hs : s = 1 ∨ s = -1)
    {Q : Finset Pt} (hQS : Q ⊆ S) (hQ : ∀ v ∈ Q, ¬ Open S s v) : Turn s Q := by
  intro p hp q hq r hr hpq hqr
  have hne := ES_general m p (hS (hQS hp)) q (hS (hQS hq)) r (hS (hQS hr)) hpq hqr
  by_contra hcon
  push Not at hcon
  have hpos : 0 < s * orient p q r := by
    rcases hcon.lt_or_eq with h | h
    · exact h
    · exfalso
      have : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      rcases mul_eq_zero.mp h.symm with h | h
      · exact this h
      · exact hne h
  have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hd : 0 < r.1 - p.1 := by linarith
  refine hQ q hq ⟨s * orient p q r / (r.1 - p.1), by positivity, ?_⟩
  have hmem := (convex_convexHull ℝ (S : Set Pt))
    (subset_convexHull ℝ _ (mem_coe.mpr (hQS hp))) (subset_convexHull ℝ _ (mem_coe.mpr (hQS hr)))
    (a := (r.1 - q.1) / (r.1 - p.1)) (b := (q.1 - p.1) / (r.1 - p.1))
    (div_nonneg (by linarith) hd.le) (div_nonneg (by linarith) hd.le)
    (by rw [← add_div]; rw [div_eq_one_iff_eq hd.ne']; ring)
  convert hmem using 1
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    have : s * (s * orient p q r / (r.1 - p.1)) = orient p q r / (r.1 - p.1) := by
      rw [← mul_div_assoc, ← mul_assoc, hss, one_mul]
    rw [this]
    field_simp
    unfold orient
    ring

/-- A triangulation of a subset of `ES m` has degree sum at least `6 |S| - 6 (m + 1)`. -/
theorem degree_sum_ES {m : ℕ} {S : Finset Pt} (hS : S ⊆ ES m) {𝒯 : Finset (Finset Pt)}
    (h : IsTriangulation S 𝒯) : 6 * S.card ≤ ∑ v ∈ S, degree S 𝒯 v + 6 * (m + 1) := by
  classical
  have h1 := degree_sum h (fun p hp q hq => ES_inj m p (hS hp) q (hS hq))
  have h2 := turn_card m 1 (Or.inl rfl) (S.filter fun v => ¬ Open S 1 v)
    ((filter_subset _ _).trans hS)
    (turn_hull hS (Or.inl rfl) (filter_subset _ _) fun v hv => (mem_filter.mp hv).2)
  have h3 := turn_card m (-1) (Or.inr rfl) (S.filter fun v => ¬ Open S (-1) v)
    ((filter_subset _ _).trans hS)
    (turn_hull hS (Or.inr rfl) (filter_subset _ _) fun v hv => (mem_filter.mp hv).2)
  omega

/-- No three points of `P` are collinear. -/
def GeneralPosition (P : Finset Pt) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear ℝ ({p, q, r} : Set Pt)

lemma not_collinear_of_orient {p q r : Pt} (h : orient p q r ≠ 0) :
    ¬ Collinear ℝ ({p, q, r} : Set Pt) := by
  intro hc
  rw [collinear_iff_of_mem (p₀ := p) (by simp)] at hc
  obtain ⟨d, hd⟩ := hc
  obtain ⟨a, ha⟩ := hd q (by simp)
  obtain ⟨b, hb⟩ := hd r (by simp)
  apply h
  have a1 := congrArg Prod.fst ha
  have a2 := congrArg Prod.snd ha
  have b1 := congrArg Prod.fst hb
  have b2 := congrArg Prod.snd hb
  simp at a1 a2 b1 b2
  unfold orient
  rw [a1, a2, b1, b2]
  ring

lemma generalPosition_ES (m : ℕ) : GeneralPosition (ES m) := by
  have main : ∀ p ∈ ES m, ∀ q ∈ ES m, ∀ r ∈ ES m, p.1 < q.1 → q.1 < r.1 →
      ¬ Collinear ℝ ({p, q, r} : Set Pt) := fun p hp q hq r hr h1 h2 =>
    not_collinear_of_orient (ES_general m p hp q hq r hr h1 h2)
  intro p hp q hq r hr hpq hpr hqr
  have e1 := (slope m p hp q hq hpq).1
  have e2 := (slope m p hp r hr hpr).1
  have e3 := (slope m q hq r hr hqr).1
  rcases lt_or_gt_of_ne e1 with a | a <;> rcases lt_or_gt_of_ne e2 with b | b <;>
    rcases lt_or_gt_of_ne e3 with c | c
  · exact main p hp q hq r hr a c
  · rw [Set.pair_comm q r]; exact main p hp r hr q hq b c
  · linarith
  · rw [show ({p, q, r} : Set Pt) = {r, p, q} by ext x; simp; tauto]
    exact main r hr p hp q hq b a
  · rw [show ({p, q, r} : Set Pt) = {q, p, r} by ext x; simp; tauto]
    exact main q hq p hp r hr a b
  · linarith
  · rw [show ({p, q, r} : Set Pt) = {q, r, p} by ext x; simp; tauto]
    exact main q hq r hr p hp c b
  · rw [show ({p, q, r} : Set Pt) = {r, q, p} by ext x; simp; tauto]
    exact main r hr q hq p hp c a

/-- **Main theorem.**  For every `n` there are `n` points in general position such that every
subset having a triangulation of maximum degree at most `5` has at most `6 (⌈log₂ n⌉ + 1)`
points. -/
theorem max_degree_five (n : ℕ) :
    ∃ P : Finset Pt, P.card = n ∧ GeneralPosition P ∧
      ∀ S ⊆ P, ∀ 𝒯, IsTriangulation S 𝒯 → (∀ v ∈ S, degree S 𝒯 v ≤ 5) →
        S.card ≤ 6 * (Nat.clog 2 n + 1) := by
  have hle : n ≤ (ES (Nat.clog 2 n)).card := by
    rw [card_ES]; exact Nat.le_pow_clog (by norm_num) n
  obtain ⟨P, hP, hc⟩ := exists_subset_card_eq hle
  refine ⟨P, hc, fun p hp q hq r hr => generalPosition_ES _ p (hP hp) q (hP hq) r (hP hr), ?_⟩
  intro S hS 𝒯 h hd
  have h1 := degree_sum_ES (hS.trans hP) h
  have h2 : ∑ v ∈ S, degree S 𝒯 v ≤ S.card * 5 := by
    simpa using sum_le_card_nsmul S _ 5 hd
  omega

/-- **Consequence for Problem 9.**  With maximum degree `5` (or less) a subset of linear size is
impossible: no constant `ε > 0` works, not even for all sufficiently large point sets. -/
theorem no_linear_subset :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ P : Finset Pt, N ≤ P.card → GeneralPosition P →
      ∃ S ⊆ P, ε * P.card ≤ S.card ∧
        ∃ 𝒯, IsTriangulation S 𝒯 ∧ ∀ v ∈ S, degree S 𝒯 v ≤ 5 := by
  rintro ⟨ε, hε, N, h⟩
  have key : ∀ m : ℕ, 6 ≤ m → (m + 1) ^ 2 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih => rw [pow_succ 2]; nlinarith
  obtain ⟨k, hk⟩ := exists_nat_gt (6 / ε)
  let m := k + N + 6
  have hN : N ≤ (ES m).card := by
    rw [card_ES]
    exact (Nat.lt_two_pow_self (n := N)).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨S, hS, hc, 𝒯, hT, hd⟩ := h (ES m) hN (generalPosition_ES m)
  have h1 := degree_sum_ES hS hT
  have h2 : ∑ v ∈ S, degree S 𝒯 v ≤ S.card * 5 := by
    simpa using sum_le_card_nsmul S _ 5 hd
  have h3 : S.card ≤ 6 * (m + 1) := by omega
  have h4 : ((S.card : ℕ) : ℝ) ≤ 6 * (m + 1) := by exact_mod_cast h3
  rw [card_ES] at hc
  have h5 : ((m : ℝ) + 1) ^ 2 ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast key m (by omega)
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast (by omega : k ≤ m)
  have h6 : 6 < ε * (m + 1) := by
    have := (div_lt_iff₀ hε).mp hk
    nlinarith
  have hm0 : (0 : ℝ) < m + 1 := by positivity
  have h7 : ε * ((m : ℝ) + 1) ^ 2 ≤ 6 * (m + 1) :=
    (mul_le_mul_of_nonneg_left h5 hε.le).trans (hc.trans h4)
  nlinarith

/-- The definition is inhabited: a nondegenerate triangle is a triangulation of its vertices, with
all degrees equal to `2`. -/
theorem triangle_isTriangulation {S : Finset Pt} (h3 : S.card = 3)
    (hS : ¬ Collinear ℝ (S : Set Pt)) :
    IsTriangulation S {S} ∧ ∀ v ∈ S, degree S {S} v = 2 := by
  classical
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro T hT; rw [mem_singleton.mp hT]
  · intro T hT; rw [mem_singleton.mp hT, h3]
  · intro T hT; rw [mem_singleton.mp hT]; exact hS
  · intro T hT p hp _; rw [mem_singleton.mp hT]; exact hp
  · intro T hT T' hT' hne
    exact absurd ((mem_singleton.mp hT).trans (mem_singleton.mp hT').symm) hne
  · simp
  · intro v hv
    have : S.filter (fun w => w ≠ v ∧ ∃ T ∈ ({S} : Finset (Finset Pt)), v ∈ T ∧ w ∈ T) =
        S.erase v := by
      ext w
      simp only [mem_filter, mem_singleton, exists_eq_left, mem_erase]
      tauto
    unfold degree
    convert congrArg card this using 1
    rw [card_erase_of_mem hv, h3]

/-! ### The matching lower bound: convex chains and zigzag triangulations -/

section ear

lemma orient_combo (p q x y : Pt) {a b : ℝ} (h : a + b = 1) :
    orient p q (a • x + b • y) = a * orient p q x + b * orient p q y := by
  have hb : b = 1 - a := by linarith
  subst hb
  simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma orient_le_of_hull {S : Finset Pt} {p q : Pt} (h : ∀ c ∈ S, orient p q c ≤ 0) :
    ∀ x ∈ convexHull ℝ (S : Set Pt), orient p q x ≤ 0 := by
  have hc : Convex ℝ {x : Pt | orient p q x ≤ 0} := by
    intro x hx y hy a b ha hb hab
    have hx : orient p q x ≤ 0 := hx
    have hy : orient p q y ≤ 0 := hy
    show orient p q (a • x + b • y) ≤ 0
    rw [orient_combo p q x y hab]
    nlinarith
  intro x hx
  exact convexHull_min (fun c hc' => h c (mem_coe.mp hc')) hc hx

lemma orient_ge_of_hull {S : Finset Pt} {p q : Pt} (h : ∀ c ∈ S, 0 ≤ orient p q c) :
    ∀ x ∈ convexHull ℝ (S : Set Pt), 0 ≤ orient p q x := by
  intro x hx
  have := orient_le_of_hull (S := S) (p := q) (q := p)
    (fun c hc => by have := h c hc; unfold orient at *; linarith) x hx
  unfold orient at *
  linarith

lemma mem_hull_of_orient {v w a q : Pt} (hp : 0 < orient v w a) (q1 : 0 ≤ orient v w q)
    (q2 : 0 ≤ orient w a q) (q3 : 0 ≤ orient a v q) : q ∈ convexHull ℝ ({v, w, a} : Set Pt) := by
  rw [mem_hull_three]
  have hD : orient v w q + orient w a q + orient a v q = orient v w a := by unfold orient; ring
  refine ⟨orient w a q / orient v w a, orient a v q / orient v w a, orient v w q / orient v w a,
    by positivity, by positivity, by positivity, ?_, ?_⟩
  · rw [← add_div, ← add_div, div_eq_one_iff_eq hp.ne', ← hD]; ring
  · have hne := hp.ne'
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      field_simp
      unfold orient; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      unfold orient; ring

/-- Interior points of a set on one side of a line are strictly on that side. -/
lemma orient_pos_of_interior {A : Set Pt} {p q x : Pt} (hpq : p ≠ q)
    (hA : ∀ y ∈ A, 0 ≤ orient p q y) (hx : x ∈ interior A) : 0 < orient p q x := by
  let m : ℝ → Pt := fun t => (x.1 + t * (q.2 - p.2), x.2 - t * (q.1 - p.1))
  have hm : Continuous m := by fun_prop
  have hm0 : m 0 = x := by simp [m]
  have hnorm : 0 < (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
    rcases eq_or_ne (q.1 - p.1) 0 with h | h
    · rcases eq_or_ne (q.2 - p.2) 0 with h' | h'
      · exact absurd (Prod.ext (by linarith) (by linarith)) hpq
      · positivity
    · positivity
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), m t ∈ interior A := by
    have : interior A ∈ nhds (m 0) := by rw [hm0]; exact isOpen_interior.mem_nhds hx
    exact ((hm.tendsto 0).eventually this).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, ht0⟩ := (hev.and (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0))).exists
  have ht0 : 0 < t := ht0
  have h1 := hA _ (interior_subset ht)
  have h2 : orient p q (m t) = orient p q x - t * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := by
    simp only [orient, m]; ring
  have h3 : 0 < t * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := by positivity
  linarith

variable {S : Finset Pt} {𝒯 : Finset (Finset Pt)}

/-- Adding an ear: the new point `a` sees exactly the hull edge `p q` of `S`. -/
lemma ear (h : IsTriangulation S 𝒯) {a p q : Pt} (hp : p ∈ S) (hq : q ∈ S)
    (hapq : 0 < orient a p q) (h1 : ∀ c ∈ S, orient p q c ≤ 0)
    (h1' : ∀ c ∈ S, orient p q c = 0 → c = p ∨ c = q)
    (h2 : ∀ c ∈ S, 0 ≤ orient a p c) (h3 : ∀ c ∈ S, orient a q c ≤ 0) :
    IsTriangulation (insert a S) (insert {a, p, q} 𝒯) := by
  have hpqa : 0 < orient p q a := by
    have : orient p q a = orient a p q := by unfold orient; ring
    rw [this]; exact hapq
  have haS : a ∉ S := fun ha => by have := h1 a ha; linarith
  have hap : a ≠ p := fun e => haS (e ▸ hp)
  have haq : a ≠ q := fun e => haS (e ▸ hq)
  have hpq : p ≠ q := by
    rintro rfl
    unfold orient at hapq
    linarith
  have hull1 := orient_le_of_hull h1
  have hull2 := orient_ge_of_hull h2
  have hull3 := orient_le_of_hull h3
  have htri : ∀ y ∈ convexHull ℝ ((({a, p, q} : Finset Pt)) : Set Pt), 0 ≤ orient p q y := by
    apply orient_ge_of_hull
    intro c hc
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact hpqa.le
    · unfold orient; linarith
    · unfold orient; linarith
  have hdis : ∀ T ∈ 𝒯, Disjoint (interior (convexHull ℝ ((({a, p, q} : Finset Pt)) : Set Pt)))
      (interior (convexHull ℝ (T : Set Pt))) := by
    intro T hT
    rw [Set.disjoint_left]
    intro x hx hx'
    have e1 := orient_pos_of_interior hpq htri hx
    have e2 := hull1 x (convexHull_mono (by exact_mod_cast h.subset T hT) (interior_subset hx'))
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hT
    rcases mem_insert.mp hT with rfl | hT
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem hp
      · exact mem_insert_of_mem hq
    · exact (h.subset T hT).trans (subset_insert _ _)
  · intro T hT
    rcases mem_insert.mp hT with rfl | hT
    · rw [card_insert_of_notMem (by simp [hap, haq]), card_pair hpq]
    · exact h.card_three T hT
  · intro T hT
    rcases mem_insert.mp hT with rfl | hT
    · push_cast
      exact not_collinear_of_orient hapq.ne'
    · exact h.nondegenerate T hT
  · intro T hT c hc hcT
    rcases mem_insert.mp hT with rfl | hT
    · rcases mem_insert.mp hc with rfl | hc
      · simp
      · have e1 := htri c hcT
        rcases h1' c hc (le_antisymm (h1 c hc) e1) with rfl | rfl <;> simp
    · rcases mem_insert.mp hc with hca | hc
      · exfalso
        have := hull1 c (convexHull_mono (by exact_mod_cast h.subset T hT) hcT)
        rw [hca] at this
        linarith
      · exact h.empty T hT c hc hcT
  · intro T hT T' hT' hne
    rcases mem_insert.mp hT with e | hT <;> rcases mem_insert.mp hT' with e' | hT'
    · exact absurd (e.trans e'.symm) hne
    · rw [e]; exact hdis T' hT'
    · rw [e']; exact (hdis T hT).symm
    · exact h.disjoint T hT T' hT' hne
  · rw [set_biUnion_insert, h.cover]
    apply Set.Subset.antisymm
    · apply Set.union_subset
      · apply convexHull_mono
        intro x hx
        have hx : x ∈ ({a, p, q} : Finset Pt) := by exact_mod_cast hx
        simp only [mem_insert, mem_singleton] at hx
        rw [mem_coe, mem_insert]
        rcases hx with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hp
        · exact Or.inr hq
      · apply convexHull_mono
        rw [coe_subset]
        exact subset_insert _ _
    · intro x hx
      rw [coe_insert, convexHull_insert ⟨p, hp⟩, mem_convexJoin] at hx
      obtain ⟨a', ha', c, hc, hxs⟩ := hx
      rw [Set.mem_singleton_iff] at ha'
      subst ha'
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hxs
      have c1 := hull1 c hc
      have c2 := hull2 c hc
      have c3 := hull3 c hc
      have z1 : orient a' p a' = 0 := by unfold orient; ring
      have z2 : orient a' q a' = 0 := by unfold orient; ring
      have x1 := orient_combo p q a' c hst
      have x2 := orient_combo a' p a' c hst
      have x3 := orient_combo a' q a' c hst
      rw [z1] at x2
      rw [z2] at x3
      have flip : ∀ y, orient q a' y = - orient a' q y := fun y => by unfold orient; ring
      rcases le_or_gt 0 (orient p q (s • a' + t • c)) with hge | hlt
      · left
        push_cast
        apply mem_hull_of_orient hapq
        · rw [x2]; have := mul_nonneg ht c2; linarith
        · exact hge
        · rw [flip, x3]; have := mul_nonneg ht (neg_nonneg.mpr c3); linarith
      · right
        -- the segment from `a` to `c` crosses the edge `p q` at `e`
        have hcneg : orient p q c < 0 := by
          by_contra hcon
          have : orient p q c = 0 := le_antisymm c1 (not_lt.mp hcon)
          rw [this] at x1
          have := mul_nonneg hs hpqa.le
          linarith
        set A := orient p q a' with hA
        set C := orient p q c with hC
        have hden : 0 < A - C := by linarith
        let u : ℝ := A / (A - C)
        have hu0 : 0 ≤ u := by positivity
        have hu1 : u ≤ 1 := by
          rw [div_le_one hden]; linarith
        have hut : u ≤ t := by
          rw [x1] at hlt
          have hs' : s = 1 - t := by linarith
          rw [hs'] at hlt
          rw [div_le_iff₀ hden]
          nlinarith
        have hsum : (1 - u) + u = 1 := by ring
        have e1 : orient p q ((1 - u) • a' + u • c) = 0 := by
          rw [orient_combo p q a' c hsum, ← hA, ← hC]
          simp only [u]
          field_simp
          ring
        have e2 : 0 ≤ orient a' p ((1 - u) • a' + u • c) := by
          rw [orient_combo a' p a' c hsum, z1]
          have := mul_nonneg hu0 c2
          linarith
        have e3 : 0 ≤ orient q a' ((1 - u) • a' + u • c) := by
          rw [flip, orient_combo a' q a' c hsum, z2]
          have := mul_nonneg hu0 (neg_nonneg.mpr c3)
          linarith
        have hmem := mem_hull_of_orient hapq e2 e1.ge e3
        have heS : (1 - u) • a' + u • c ∈ convexHull ℝ (S : Set Pt) := by
          rw [mem_hull_three] at hmem
          obtain ⟨x, y, z, hx0, hy0, hz0, hxyz, hp'⟩ := hmem
          have hx : x = 0 := by
            have hh : orient p q ((1 - u) • a' + u • c) = x * A := by
              rw [← hp', hA]
              have hz : z = 1 - x - y := by linarith
              subst hz
              simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
                smul_eq_mul]
              ring
            rw [e1] at hh
            exact (mul_eq_zero.mp hh.symm).resolve_right hpqa.ne'
          rw [hx, zero_smul, zero_add] at hp'
          rw [← hp']
          exact (convex_convexHull ℝ (S : Set Pt)) (subset_convexHull ℝ _ (mem_coe.mpr hp))
            (subset_convexHull ℝ _ (mem_coe.mpr hq)) hy0 hz0 (by linarith)
        rcases hu1.lt_or_eq with hu1 | hu1
        · have h1u : 0 < 1 - u := by linarith
          have hcomb := (convex_convexHull ℝ (S : Set Pt)) heS hc
            (a := (1 - t) / (1 - u)) (b := (t - u) / (1 - u))
            (div_nonneg (by linarith) h1u.le) (div_nonneg (by linarith) h1u.le)
            (by rw [← add_div, div_eq_one_iff_eq h1u.ne']; ring)
          have hs' : s = 1 - t := by linarith
          convert hcomb using 1
          rw [hs']
          ext
          · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
            field_simp
            ring
          · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
            field_simp
            ring
        · have ht1 : t = 1 := by linarith
          have hs0 : s = 0 := by linarith
          rw [ht1, hs0, zero_smul, one_smul, zero_add]
          exact hc

lemma ear_degree_apex (h : IsTriangulation S 𝒯) {a p q : Pt} (haS : a ∉ S) :
    degree (insert a S) (insert {a, p, q} 𝒯) a ≤ 2 := by
  classical
  unfold degree
  refine (card_le_card (t := {p, q}) ?_).trans card_le_two
  intro w hw
  simp only [mem_filter, mem_insert] at hw
  obtain ⟨_, hwa, T, hT, haT, hwT⟩ := hw
  rcases hT with rfl | hT
  · simp only [mem_insert, mem_singleton] at hwT ⊢
    exact hwT.resolve_left hwa
  · exact absurd (h.subset T hT haT) haS

lemma ear_degree_other (h : IsTriangulation S 𝒯) {a p q v : Pt} (hv : v ∈ S) (haS : a ∉ S)
    (hvp : v ≠ p) (hvq : v ≠ q) :
    degree (insert a S) (insert {a, p, q} 𝒯) v ≤ degree S 𝒯 v := by
  classical
  unfold degree
  apply card_le_card
  intro w hw
  simp only [mem_filter, mem_insert] at hw
  obtain ⟨_, hwv, T, hT, hvT, hwT⟩ := hw
  rcases hT with rfl | hT
  · exfalso
    simp only [mem_insert, mem_singleton] at hvT
    rcases hvT with rfl | h | h
    · exact haS hv
    · exact hvp h
    · exact hvq h
  · rw [mem_filter]
    exact ⟨h.subset T hT hwT, hwv, T, hT, hvT, hwT⟩

lemma ear_degree_base (h : IsTriangulation S 𝒯) {a p q v v' : Pt}
    (hvv : ({p, q} : Finset Pt) = {v, v'}) (hadj : ∃ T ∈ 𝒯, v ∈ T ∧ v' ∈ T) :
    degree (insert a S) (insert {a, p, q} 𝒯) v ≤ degree S 𝒯 v + 1 := by
  classical
  unfold degree
  refine (card_le_card (t := insert a (S.filter fun w => w ≠ v ∧ ∃ T ∈ 𝒯, v ∈ T ∧ w ∈ T))
    ?_).trans (card_insert_le _ _)
  intro w hw
  simp only [mem_filter, mem_insert] at hw ⊢
  obtain ⟨_, hwv, T, hT, hvT, hwT⟩ := hw
  rcases hT with rfl | hT
  · rw [hvv] at hwT
    simp only [mem_insert, mem_singleton] at hwT
    rcases hwT with hw | hw | hw
    · exact Or.inl hw
    · exact absurd hw hwv
    · right
      obtain ⟨T, hT, hvT, hv'T⟩ := hadj
      rw [hw]
      exact ⟨h.subset T hT hv'T, hw ▸ hwv, T, hT, hvT, hv'T⟩
  · exact Or.inr ⟨h.subset T hT hwT, hwv, T, hT, hvT, hwT⟩

end ear

section chains

/-- Lexicographic order on the points. -/
abbrev lx (p : Pt) : ℝ ×ₗ ℝ := toLex p

lemma lx_lt {p q : Pt} : lx p < lx q ↔ p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2 := by
  exact Prod.Lex.toLex_lt_toLex

lemma lx_inj {p q : Pt} (h : lx p = lx q) : p = q := toLex.injective h

/-- `Q` is a convex chain: in lexicographic order all triples turn left (`s = 1`, a cup) or all
triples turn right (`s = -1`, a cap). -/
def Chain (s : ℝ) (Q : Finset Pt) : Prop :=
  ∀ p ∈ Q, ∀ q ∈ Q, ∀ r ∈ Q, lx p < lx q → lx q < lx r → 0 < s * orient p q r

lemma chain_trans {s : ℝ} (hs : s = 1 ∨ s = -1) {p q r t : Pt} (hpq : lx p < lx q)
    (hqr : lx q < lx r) (hrt : lx r < lx t) (h1 : 0 < s * orient p q r)
    (h2 : 0 < s * orient q r t) : 0 < s * orient p q t ∧ 0 < s * orient p r t := by
  rw [lx_lt] at hpq hqr hrt
  set u1 := q.1 - p.1 with hu1
  set u2 := q.2 - p.2 with hu2
  set v1 := r.1 - q.1 with hv1
  set v2 := r.2 - q.2 with hv2
  set w1 := t.1 - r.1 with hw1
  set w2 := t.2 - r.2 with hw2
  have e1 : orient p q r = u1 * v2 - u2 * v1 := by simp only [orient, u1, u2, v1, v2]; ring
  have e2 : orient q r t = v1 * w2 - v2 * w1 := by simp only [orient, v1, v2, w1, w2]; ring
  have e3 : orient p q t = (u1 * v2 - u2 * v1) + (u1 * w2 - u2 * w1) := by
    simp only [orient, u1, u2, v1, v2, w1, w2]; ring
  have e4 : orient p r t = (u1 * w2 - u2 * w1) + (v1 * w2 - v2 * w1) := by
    simp only [orient, u1, u2, v1, v2, w1, w2]; ring
  rw [e1] at h1
  rw [e2] at h2
  have hu : 0 < u1 ∨ u1 = 0 ∧ 0 < u2 := by
    rcases hpq with h | ⟨h, h'⟩
    · left; simp only [u1]; linarith
    · right; simp only [u1, u2]; constructor <;> linarith
  have hv : 0 < v1 ∨ v1 = 0 ∧ 0 < v2 := by
    rcases hqr with h | ⟨h, h'⟩
    · left; simp only [v1]; linarith
    · right; simp only [v1, v2]; constructor <;> linarith
  have hw : 0 < w1 ∨ w1 = 0 ∧ 0 < w2 := by
    rcases hrt with h | ⟨h, h'⟩
    · left; simp only [w1]; linarith
    · right; simp only [w1, w2]; constructor <;> linarith
  clear_value u1 u2 v1 v2 w1 w2
  have key : 0 < s * (u1 * w2 - u2 * w1) := by
    rcases hv with hv | ⟨hv, hv'⟩
    · have hid : (s * (u1 * w2 - u2 * w1)) * v1 =
          (s * (u1 * v2 - u2 * v1)) * w1 + (s * (v1 * w2 - v2 * w1)) * u1 := by ring
      have hpos : 0 < (s * (u1 * v2 - u2 * v1)) * w1 + (s * (v1 * w2 - v2 * w1)) * u1 := by
        rcases hu with hu | ⟨hu, hu'⟩
        · have : 0 ≤ w1 := by rcases hw with hw | hw; exacts [hw.le, hw.1.ge]
          have := mul_nonneg h1.le this
          have := mul_pos h2 hu
          linarith
        · rcases hw with hw | ⟨hw, hw'⟩
          · have e0 : (s * (v1 * w2 - v2 * w1)) * u1 = 0 := by rw [hu, mul_zero]
            have := mul_pos h1 hw
            linarith
          · exfalso
            rw [hu] at h1
            rw [hw] at h2
            rcases hs with rfl | rfl
            · have := mul_pos hu' hv; linarith
            · have := mul_pos hv hw'; linarith
      rw [← hid] at hpos
      exact pos_of_mul_pos_left hpos hv.le
    · exfalso
      rw [hv] at h1 h2
      rcases hs with rfl | rfl
      · have : 0 ≤ w1 := by rcases hw with hw | hw; exacts [hw.le, hw.1.ge]
        have := mul_nonneg hv'.le this
        linarith
      · have : 0 ≤ u1 := by rcases hu with hu | hu; exacts [hu.le, hu.1.ge]
        have := mul_nonneg this hv'.le
        linarith
  rw [e3, e4]
  constructor
  · rw [mul_add]; linarith
  · rw [mul_add]; linarith

lemma exists_max {Q : Finset Pt} (h : Q.Nonempty) : ∃ x ∈ Q, ∀ q ∈ Q, lx q ≤ lx x :=
  exists_max_image Q lx h

lemma exists_min {Q : Finset Pt} (h : Q.Nonempty) : ∃ x ∈ Q, ∀ q ∈ Q, lx x ≤ lx q :=
  exists_min_image Q lx h

lemma lt_of_le_ne {p q : Pt} (h : lx p ≤ lx q) (hne : p ≠ q) : lx p < lx q :=
  lt_of_le_of_ne h fun e => hne (lx_inj e)

/-- A chain can be prolonged on the right as soon as its last two points allow it. -/
lemma chain_right {s : ℝ} (hs : s = 1 ∨ s = -1) {R : Finset Pt} (hR : Chain s R) {w x y : Pt}
    (hw : w ∈ R) (hx : x ∈ R) (hwx : w ≠ x) (hmax : ∀ q ∈ R, lx q ≤ lx x)
    (hmax2 : ∀ q ∈ R, q ≠ x → lx q ≤ lx w) (hxy : lx x < lx y) (ho : 0 < s * orient w x y) :
    Chain s (insert y R) := by
  have hwx' := lt_of_le_ne (hmax w hw) hwx
  have hall : ∀ q ∈ R, q ≠ x → 0 < s * orient q x y := by
    intro q hq hqx
    rcases eq_or_ne q w with rfl | hqw
    · exact ho
    · have hqw' := lt_of_le_ne (hmax2 q hq hqx) hqw
      exact (chain_trans hs hqw' hwx' hxy (hR q hq w hw x hx hqw' hwx') ho).2
  have hlty : ∀ q ∈ R, lx q < lx y := fun q hq => (hmax q hq).trans_lt hxy
  intro p hp q hq r hr hpq hqr
  rcases mem_insert.mp hr with rfl | hr
  · rcases mem_insert.mp hq with rfl | hq
    · exact absurd hqr (lt_irrefl _)
    rcases mem_insert.mp hp with rfl | hp
    · exact absurd (hpq.trans hqr) (lt_irrefl _)
    rcases eq_or_ne q x with rfl | hqx
    · exact hall p hp (fun e => by rw [e] at hpq; exact lt_irrefl _ hpq)
    · have hqx' := lt_of_le_ne (hmax q hq) hqx
      exact (chain_trans hs hpq hqx' hxy (hR p hp q hq x hx hpq hqx') (hall q hq hqx)).1
  · have hry := hlty r hr
    rcases mem_insert.mp hq with rfl | hq
    · exact absurd (hqr.trans hry) (lt_irrefl _)
    rcases mem_insert.mp hp with rfl | hp
    · exact absurd ((hpq.trans hqr).trans hry) (lt_irrefl _)
    exact hR p hp q hq r hr hpq hqr

lemma chain_left {s : ℝ} (hs : s = 1 ∨ s = -1) {Q : Finset Pt} (hQ : Chain s Q) {w x y : Pt}
    (hy : y ∈ Q) (hx : x ∈ Q) (hyx : y ≠ x) (hmin : ∀ q ∈ Q, lx x ≤ lx q)
    (hmin2 : ∀ q ∈ Q, q ≠ x → lx y ≤ lx q) (hwx : lx w < lx x) (ho : 0 < s * orient w x y) :
    Chain s (insert w Q) := by
  have hxy' := lt_of_le_ne (hmin y hy) hyx.symm
  have hall : ∀ q ∈ Q, q ≠ x → 0 < s * orient w x q := by
    intro q hq hqx
    rcases eq_or_ne q y with rfl | hqy
    · exact ho
    · have hqy' := lt_of_le_ne (hmin2 q hq hqx) hqy.symm
      exact (chain_trans hs hwx hxy' hqy' ho (hQ x hx y hy q hq hxy' hqy')).1
  have hwlt : ∀ q ∈ Q, lx w < lx q := fun q hq => hwx.trans_le (hmin q hq)
  intro p hp q hq r hr hpq hqr
  rcases mem_insert.mp hp with rfl | hp
  · rcases mem_insert.mp hq with rfl | hq
    · exact absurd hpq (lt_irrefl _)
    rcases mem_insert.mp hr with rfl | hr
    · exact absurd (hpq.trans hqr) (lt_irrefl _)
    rcases eq_or_ne q x with rfl | hqx
    · exact hall r hr (fun e => by rw [e] at hqr; exact lt_irrefl _ hqr)
    · have hqx' := lt_of_le_ne (hmin q hq) hqx.symm
      exact (chain_trans hs hwx hqx' hqr (hall q hq hqx) (hQ x hx q hq r hr hqx' hqr)).2
  · have hwp := hwlt p hp
    rcases mem_insert.mp hq with rfl | hq
    · exact absurd (hwp.trans hpq) (lt_irrefl _)
    rcases mem_insert.mp hr with rfl | hr
    · exact absurd ((hwp.trans hpq).trans hqr) (lt_irrefl _)
    exact hQ p hp q hq r hr hpq hqr

lemma chain_subset {s : ℝ} {Q Q' : Finset Pt} (h : Chain s Q) (hs : Q' ⊆ Q) : Chain s Q' :=
  fun p hp q hq r hr => h p (hs hp) q (hs hq) r (hs hr)

lemma chain_two {s : ℝ} {Q : Finset Pt} (h : Q.card = 2) : Chain s Q := by
  intro p hp q hq r hr hpq hqr
  have : ({p, q, r} : Finset Pt) ⊆ Q := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hc := card_le_card this
  have h1 : p ≠ q := fun e => by rw [e] at hpq; exact lt_irrefl _ hpq
  have h2 : q ≠ r := fun e => by rw [e] at hqr; exact lt_irrefl _ hqr
  have h3 : p ≠ r := fun e => by rw [e] at hpq; exact lt_irrefl _ (hpq.trans hqr)
  rw [card_insert_of_notMem (by simp [h1, h3]), card_pair h2] at hc
  omega

/-- The Erdős–Szekeres cups–caps theorem. -/
lemma cups_caps (k l : ℕ) : ∀ P : Finset Pt, GeneralPosition P → (k + l).choose k < P.card →
    (∃ Q ⊆ P, Q.card = k + 2 ∧ Chain 1 Q) ∨ (∃ Q ⊆ P, Q.card = l + 2 ∧ Chain (-1) Q) := by
  classical
  induction k generalizing l with
  | zero =>
    intro P _ h
    left
    obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq (s := P) (n := 2)
        (by simp at h; omega)
    exact ⟨Q, hQ, by omega, chain_two hc⟩
  | succ k ihk =>
    induction l with
    | zero =>
      intro P _ h
      right
      obtain ⟨Q, hQ, hc⟩ := exists_subset_card_eq (s := P) (n := 2)
        (by simp at h; omega)
      exact ⟨Q, hQ, by omega, chain_two hc⟩
    | succ l ihl =>
      intro P hP h
      let A := P.filter fun x => ∃ R ⊆ P, R.card = k + 2 ∧ Chain 1 R ∧ x ∈ R ∧
        ∀ q ∈ R, lx q ≤ lx x
      have hAP : A ⊆ P := filter_subset _ _
      have hgp : ∀ Q ⊆ P, GeneralPosition Q := fun Q hQ p hp q hq r hr =>
        hP p (hQ hp) q (hQ hq) r (hQ hr)
      rcases lt_or_ge ((k + (l + 1)).choose k) (P \ A).card with hlt | hge
      · rcases ihk (l + 1) (P \ A) (hgp _ sdiff_subset) hlt with ⟨Q, hQ, hc, hQc⟩ | ⟨Q, hQ, hc, hQc⟩
        · exfalso
          obtain ⟨x, hx, hmax⟩ := exists_max (Q := Q) (card_pos.mp (by omega))
          have hxm := mem_sdiff.mp (hQ hx)
          exact hxm.2 (mem_filter.mpr ⟨hxm.1, Q, hQ.trans sdiff_subset, hc, hQc, hx, hmax⟩)
        · exact Or.inr ⟨Q, hQ.trans sdiff_subset, hc, hQc⟩
      · have hA : (k + 1 + l).choose (k + 1) < A.card := by
          have h1 := card_sdiff_add_card_eq_card hAP
          have h2 : (k + 1 + (l + 1)).choose (k + 1) =
              (k + (l + 1)).choose k + (k + 1 + l).choose (k + 1) := by
            have : k + 1 + (l + 1) = (k + l + 1) + 1 := by ring
            rw [this, Nat.choose_succ_succ]
            congr 2
            ring
          omega
        rcases ihl A (hgp _ hAP) hA with ⟨Q, hQ, hc, hQc⟩ | ⟨Q, hQ, hc, hQc⟩
        · exact Or.inl ⟨Q, hQ.trans hAP, hc, hQc⟩
        · obtain ⟨x, hx, hmin⟩ := exists_min (Q := Q) (card_pos.mp (by omega))
          obtain ⟨y, hy, hmin2⟩ := exists_min (Q := Q.erase x)
            (card_pos.mp (by rw [card_erase_of_mem hx]; omega))
          rw [mem_erase] at hy
          obtain ⟨hxP, R, hRP, hRc, hR, hxR, hmax⟩ := mem_filter.mp (hQ hx)
          obtain ⟨w, hw, hmax2⟩ := exists_max (Q := R.erase x)
            (card_pos.mp (by rw [card_erase_of_mem hxR]; omega))
          rw [mem_erase] at hw
          have hwx := lt_of_le_ne (hmax w hw.2) hw.1
          have hxy := lt_of_le_ne (hmin y hy.2) hy.1.symm
          have hyP : y ∈ P := hAP (hQ hy.2)
          have hne : orient w x y ≠ 0 := by
            apply orient_ne_zero hw.1
            refine hP w (hRP hw.2) x hxP y hyP hw.1 ?_ hy.1.symm
            intro e
            rw [e] at hwx
            exact lt_irrefl _ (hwx.trans hxy)
          rcases lt_or_gt_of_ne hne with hneg | hpos
          · right
            have hwQ : w ∉ Q := fun h => absurd (hmin w h) (not_le.mpr hwx)
            refine ⟨insert w Q, insert_subset (hRP hw.2) (hQ.trans hAP), ?_, ?_⟩
            · rw [card_insert_of_notMem hwQ, hc]
            · exact chain_left (Or.inr rfl) hQc hy.2 hx hy.1 hmin
                (fun q hq hqx => hmin2 q (mem_erase.mpr ⟨hqx, hq⟩)) hwx (by linarith)
          · left
            have hyR : y ∉ R := fun h => absurd (hmax y h) (not_le.mpr hxy)
            refine ⟨insert y R, insert_subset hyP hRP, ?_, ?_⟩
            · rw [card_insert_of_notMem hyR, hRc]
            · exact chain_right (Or.inl rfl) hR hw.2 hxR hw.1 hmax
                (fun q hq hqx => hmax2 q (mem_erase.mpr ⟨hqx, hq⟩)) hxy (by linarith)

/-- `S` has a triangulation with all degrees at most `4`, first point of degree at most `c₁`, last
point of degree at most `c₂`, and first and last point joined by an edge. -/
def Zig (S : Finset Pt) (c₁ c₂ : ℕ) : Prop :=
  ∃ 𝒯, IsTriangulation S 𝒯 ∧ (∀ v ∈ S, degree S 𝒯 v ≤ 4) ∧
    (∀ a ∈ S, (∀ q ∈ S, lx a ≤ lx q) → degree S 𝒯 a ≤ c₁) ∧
    (∀ b ∈ S, (∀ q ∈ S, lx q ≤ lx b) → degree S 𝒯 b ≤ c₂) ∧
    ∀ a ∈ S, ∀ b ∈ S, (∀ q ∈ S, lx a ≤ lx q) → (∀ q ∈ S, lx q ≤ lx b) → ∃ T ∈ 𝒯, a ∈ T ∧ b ∈ T

/-- The signed version of `ear`. -/
lemma ear_signed {S : Finset Pt} {𝒯 : Finset (Finset Pt)} (h : IsTriangulation S 𝒯) {s : ℝ}
    (hs : s = 1 ∨ s = -1) {a p q : Pt} (hp : p ∈ S) (hq : q ∈ S)
    (hapq : 0 < s * orient a p q) (h1 : ∀ c ∈ S, c ≠ p → c ≠ q → s * orient p q c < 0)
    (h2 : ∀ c ∈ S, 0 ≤ s * orient a p c) (h3 : ∀ c ∈ S, s * orient a q c ≤ 0) :
    IsTriangulation (insert a S) (insert {a, p, q} 𝒯) := by
  rcases hs with rfl | rfl
  · refine ear h hp hq (by linarith) ?_ ?_ (fun c hc => by have := h2 c hc; linarith)
      (fun c hc => by have := h3 c hc; linarith)
    · intro c hc
      by_cases hcp : c = p
      · rw [hcp]; unfold orient; linarith
      · by_cases hcq : c = q
        · rw [hcq]; unfold orient; linarith
        · have := h1 c hc hcp hcq; linarith
    · intro c hc h0
      by_contra hcon
      push Not at hcon
      have := h1 c hc hcon.1 hcon.2
      rw [h0] at this
      linarith
  · have hset : ({a, p, q} : Finset Pt) = {a, q, p} := by rw [pair_comm]
    rw [hset]
    have f1 : ∀ x y z : Pt, orient x z y = - orient x y z := fun x y z => by unfold orient; ring
    have f2 : ∀ c, orient q p c = - orient p q c := fun c => by unfold orient; ring
    refine ear h hq hp (by rw [f1]; linarith) ?_ ?_ (fun c hc => by have := h3 c hc; linarith)
      (fun c hc => by have := h2 c hc; linarith)
    · intro c hc
      rw [f2]
      by_cases hcp : c = p
      · rw [hcp]; unfold orient; linarith
      · by_cases hcq : c = q
        · rw [hcq]; unfold orient; linarith
        · have := h1 c hc hcp hcq; linarith
    · intro c hc h0
      rw [f2] at h0
      by_contra hcon
      push Not at hcon
      have := h1 c hc hcon.2 hcon.1
      have h0' : orient p q c = 0 := by linarith
      rw [h0'] at this
      linarith

lemma zig_three {s : ℝ} {S : Finset Pt} (hS : S.card = 3) (hc : Chain s S) : Zig S 2 2 := by
  obtain ⟨a, ha, hmin⟩ := exists_min (Q := S) (card_pos.mp (by omega))
  obtain ⟨b, hb, hmax⟩ := exists_max (Q := S.erase a)
    (card_pos.mp (by rw [card_erase_of_mem ha]; omega))
  obtain ⟨c, hcm⟩ := card_pos.mp (show 0 < ((S.erase a).erase b).card by
    rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega)
  rw [mem_erase] at hb hcm
  rw [mem_erase] at hcm
  have hac := lt_of_le_ne (hmin c hcm.2.2) hcm.2.1.symm
  have hcb := lt_of_le_ne (hmax c (mem_erase.mpr hcm.2)) hcm.1
  have ho := hc a ha c hcm.2.2 b hb.2 hac hcb
  have hne : orient a c b ≠ 0 := fun e => by rw [e, mul_zero] at ho; exact lt_irrefl _ ho
  have hSeq : ({a, c, b} : Finset Pt) = S := by
    apply eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ha
      · exact hcm.2.2
      · exact hb.2
    · rw [hS, card_insert_of_notMem (by simp [hcm.2.1.symm, hb.1.symm]), card_pair hcm.1]
  have hnc : ¬ Collinear ℝ (S : Set Pt) := by
    rw [← hSeq]
    push_cast
    exact not_collinear_of_orient hne
  obtain ⟨hT, hd⟩ := triangle_isTriangulation hS hnc
  exact ⟨{S}, hT, fun v hv => by rw [hd v hv]; norm_num, fun v hv _ => (hd v hv).le,
    fun v hv _ => (hd v hv).le, fun x hx y hy _ _ => ⟨S, mem_singleton_self _, hx, hy⟩⟩

lemma Zig.mono {S : Finset Pt} {c₁ c₂ d₁ d₂ : ℕ} (h : Zig S c₁ c₂) (h1 : c₁ ≤ d₁)
    (h2 : c₂ ≤ d₂) : Zig S d₁ d₂ := by
  obtain ⟨𝒯, a, b, c, d, e⟩ := h
  exact ⟨𝒯, a, b, fun x hx hm => (c x hx hm).trans h1, fun x hx hm => (d x hx hm).trans h2, e⟩

/-- Convex chains have zigzag triangulations, which have maximum degree at most `4`. -/
lemma zigzag {s : ℝ} (hs : s = 1 ∨ s = -1) (n : ℕ) : ∀ S : Finset Pt, S.card = n + 3 →
    Chain s S → Zig S 2 3 ∧ Zig S 3 2 := by
  induction n with
  | zero =>
    intro S hS hc
    have := zig_three (by omega) hc
    exact ⟨this.mono le_rfl (by norm_num), this.mono (by norm_num) le_rfl⟩
  | succ n ih =>
    intro S hS hc
    have r1 : ∀ x y z : Pt, orient x z y = - orient x y z := fun x y z => by unfold orient; ring
    have r2 : ∀ x y z : Pt, orient y z x = orient x y z := fun x y z => by unfold orient; ring
    have z1 : ∀ x y : Pt, orient x y x = 0 := fun x y => by unfold orient; ring
    have z2 : ∀ x y : Pt, orient x y y = 0 := fun x y => by unfold orient; ring
    constructor
    · -- cut off the first point
      obtain ⟨a, ha, hmin⟩ := exists_min (Q := S) (card_pos.mp (by omega))
      set S' := S.erase a with hS'
      have hS'c : S'.card = n + 3 := by rw [hS', card_erase_of_mem ha]; omega
      have hins : insert a S' = S := insert_erase ha
      have haS' : a ∉ S' := notMem_erase _ _
      have hsub : S' ⊆ S := erase_subset _ _
      obtain ⟨p, hp, hpmin⟩ := exists_min (Q := S') (card_pos.mp (by omega))
      obtain ⟨q, hq, hqmax⟩ := exists_max (Q := S') (card_pos.mp (by omega))
      have hlt : ∀ c ∈ S', lx a < lx c := fun c hc' =>
        lt_of_le_ne (hmin c (hsub hc')) fun e => haS' (e ▸ hc')
      have hpq : lx p < lx q := by
        obtain ⟨c, hcS, hcp⟩ := exists_mem_ne (s := S') (by omega) p
        exact (lt_of_le_ne (hpmin c hcS) hcp.symm).trans_le (hqmax c hcS)
      obtain ⟨𝒯, hT, hd4, hdmin, hdmax, hadj⟩ := (ih S' hS'c (chain_subset hc hsub)).2
      obtain ⟨T, hTm, hpT, hqT⟩ := hadj p hp q hq hpmin hqmax
      have hE := ear_signed hT hs (a := a) hp hq
        (hc a ha p (hsub hp) q (hsub hq) (hlt p hp) hpq)
        (by
          intro c hcS hcp hcq
          have := hc p (hsub hp) c (hsub hcS) q (hsub hq) (lt_of_le_ne (hpmin c hcS) (Ne.symm hcp))
            (lt_of_le_ne (hqmax c hcS) hcq)
          rw [r1 p c q]; linarith)
        (by
          intro c hcS
          rcases eq_or_ne c p with rfl | hcp
          · rw [z2, mul_zero]
          · exact (hc a ha p (hsub hp) c (hsub hcS) (hlt p hp)
              (lt_of_le_ne (hpmin c hcS) (Ne.symm hcp))).le)
        (by
          intro c hcS
          rcases eq_or_ne c q with rfl | hcq
          · rw [z2, mul_zero]
          · have := hc a ha c (hsub hcS) q (hsub hq) (hlt c hcS) (lt_of_le_ne (hqmax c hcS) hcq)
            rw [r1 a c q]; linarith)
      have dp := ear_degree_base hT (a := a) (p := p) (q := q) (v := p) (v' := q) rfl ⟨T, hTm, hpT, hqT⟩
      have dq := ear_degree_base hT (a := a) (p := p) (q := q) (pair_comm p q)
        ⟨T, hTm, hqT, hpT⟩
      have da := ear_degree_apex hT (a := a) (p := p) (q := q) haS'
      have e1 := hdmin p hp hpmin
      have e2 := hdmax q hq hqmax
      rw [hins] at hE dp dq da
      refine ⟨_, hE, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rcases eq_or_ne v a with rfl | hva
        · omega
        have hvS : v ∈ S' := mem_erase.mpr ⟨hva, hv⟩
        rcases eq_or_ne v p with rfl | hvp
        · omega
        rcases eq_or_ne v q with rfl | hvq
        · omega
        have := ear_degree_other hT (a := a) hvS haS' hvp hvq
        rw [hins] at this
        exact this.trans (hd4 v hvS)
      · intro x hx hxm
        have : x = a := lx_inj (le_antisymm (hxm a ha) (hmin x hx))
        rw [this]; exact da
      · intro x hx hxm
        have hxa : x ≠ a := by
          rintro rfl
          exact absurd (hxm p (hsub hp)) (not_le.mpr (hlt p hp))
        have : x = q := lx_inj (le_antisymm (hqmax x (mem_erase.mpr ⟨hxa, hx⟩)) (hxm q (hsub hq)))
        rw [this]; omega
      · intro x hx y hy hxm hym
        have hxa : x = a := lx_inj (le_antisymm (hxm a ha) (hmin x hx))
        have hya : y ≠ a := by
          rintro rfl
          exact absurd (hym p (hsub hp)) (not_le.mpr (hlt p hp))
        have hyq : y = q :=
          lx_inj (le_antisymm (hqmax y (mem_erase.mpr ⟨hya, hy⟩)) (hym q (hsub hq)))
        exact ⟨{a, p, q}, mem_insert_self _ _, by simp [hxa], by simp [hyq]⟩
    · -- cut off the last point
      obtain ⟨b, hb, hmax⟩ := exists_max (Q := S) (card_pos.mp (by omega))
      set S' := S.erase b with hS'
      have hS'c : S'.card = n + 3 := by rw [hS', card_erase_of_mem hb]; omega
      have hins : insert b S' = S := insert_erase hb
      have hbS' : b ∉ S' := notMem_erase _ _
      have hsub : S' ⊆ S := erase_subset _ _
      obtain ⟨p, hp, hpmin⟩ := exists_min (Q := S') (card_pos.mp (by omega))
      obtain ⟨q, hq, hqmax⟩ := exists_max (Q := S') (card_pos.mp (by omega))
      have hlt : ∀ c ∈ S', lx c < lx b := fun c hc' =>
        lt_of_le_ne (hmax c (hsub hc')) fun e => hbS' (e ▸ hc')
      have hpq : lx p < lx q := by
        obtain ⟨c, hcS, hcp⟩ := exists_mem_ne (s := S') (by omega) p
        exact (lt_of_le_ne (hpmin c hcS) hcp.symm).trans_le (hqmax c hcS)
      obtain ⟨𝒯, hT, hd4, hdmin, hdmax, hadj⟩ := (ih S' hS'c (chain_subset hc hsub)).1
      obtain ⟨T, hTm, hpT, hqT⟩ := hadj p hp q hq hpmin hqmax
      have hE := ear_signed hT hs (a := b) hp hq
        (by
          have := hc p (hsub hp) q (hsub hq) b hb hpq (hlt q hq)
          rw [← r2 b p q] ; exact this)
        (by
          intro c hcS hcp hcq
          have := hc p (hsub hp) c (hsub hcS) q (hsub hq) (lt_of_le_ne (hpmin c hcS) (Ne.symm hcp))
            (lt_of_le_ne (hqmax c hcS) hcq)
          rw [r1 p c q]; linarith)
        (by
          intro c hcS
          rcases eq_or_ne c p with rfl | hcp
          · rw [z2, mul_zero]
          · have := hc p (hsub hp) c (hsub hcS) b hb (lt_of_le_ne (hpmin c hcS) (Ne.symm hcp))
              (hlt c hcS)
            rw [← r2 b p c]; exact this.le)
        (by
          intro c hcS
          rcases eq_or_ne c q with rfl | hcq
          · rw [z2, mul_zero]
          · have := hc c (hsub hcS) q (hsub hq) b hb (lt_of_le_ne (hqmax c hcS) hcq) (hlt q hq)
            have e : orient b q c = - orient c q b := by unfold orient; ring
            rw [e]; linarith)
      have dp := ear_degree_base hT (a := b) (p := p) (q := q) (v := p) (v' := q) rfl ⟨T, hTm, hpT, hqT⟩
      have dq := ear_degree_base hT (a := b) (p := p) (q := q) (pair_comm p q)
        ⟨T, hTm, hqT, hpT⟩
      have da := ear_degree_apex hT (a := b) (p := p) (q := q) hbS'
      have e1 := hdmin p hp hpmin
      have e2 := hdmax q hq hqmax
      rw [hins] at hE dp dq da
      refine ⟨_, hE, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rcases eq_or_ne v b with rfl | hva
        · omega
        have hvS : v ∈ S' := mem_erase.mpr ⟨hva, hv⟩
        rcases eq_or_ne v p with rfl | hvp
        · omega
        rcases eq_or_ne v q with rfl | hvq
        · omega
        have := ear_degree_other hT (a := b) hvS hbS' hvp hvq
        rw [hins] at this
        exact this.trans (hd4 v hvS)
      · intro x hx hxm
        have hxb : x ≠ b := by
          rintro rfl
          exact absurd (hxm p (hsub hp)) (not_le.mpr (hlt p hp))
        have : x = p := lx_inj (le_antisymm (hxm p (hsub hp)) (hpmin x (mem_erase.mpr ⟨hxb, hx⟩)))
        rw [this]; omega
      · intro x hx hxm
        have : x = b := lx_inj (le_antisymm (hmax x hx) (hxm b hb))
        rw [this]; exact da
      · intro x hx y hy hxm hym
        have hyb : y = b := lx_inj (le_antisymm (hmax y hy) (hym b hb))
        have hxb : x ≠ b := by
          rintro rfl
          exact absurd (hxm p (hsub hp)) (not_le.mpr (hlt p hp))
        have hxp : x = p :=
          lx_inj (le_antisymm (hxm p (hsub hp)) (hpmin x (mem_erase.mpr ⟨hxb, hx⟩)))
        exact ⟨{b, p, q}, mem_insert_self _ _, by simp [hxp], by simp [hyb]⟩

/-- **Matching lower bound.**  Every set of more than `4^L` points in general position (`L ≥ 1`)
has a subset of `L + 2` points with a triangulation of maximum degree at most `4`. -/
theorem max_degree_four_lower (L : ℕ) (hL : 1 ≤ L) (P : Finset Pt) (hP : GeneralPosition P)
    (hc : 4 ^ L < P.card) :
    ∃ S ⊆ P, S.card = L + 2 ∧ ∃ 𝒯, IsTriangulation S 𝒯 ∧ ∀ v ∈ S, degree S 𝒯 v ≤ 4 := by
  have hch : (L + L).choose L < P.card := by
    have : (L + L).choose L ≤ 2 ^ (L + L) := Nat.choose_le_two_pow _ _
    have h4 : 2 ^ (L + L) = 4 ^ L := by
      rw [← two_mul, pow_mul]; norm_num
    omega
  have key : ∀ s : ℝ, (s = 1 ∨ s = -1) → ∀ S ⊆ P, S.card = L + 2 → Chain s S →
      ∃ 𝒯, IsTriangulation S 𝒯 ∧ ∀ v ∈ S, degree S 𝒯 v ≤ 4 := by
    intro s hs S _ hSc hS
    obtain ⟨𝒯, h1, h2, _⟩ := (zigzag hs (L - 1) S (by omega) hS).1
    exact ⟨𝒯, h1, h2⟩
  rcases cups_caps L L P hP hch with ⟨S, hS, hSc, hS'⟩ | ⟨S, hS, hSc, hS'⟩
  · exact ⟨S, hS, hSc, key 1 (Or.inl rfl) S hS hSc hS'⟩
  · exact ⟨S, hS, hSc, key (-1) (Or.inr rfl) S hS hSc hS'⟩

end chains

end BoundedDegreeTriangulation
