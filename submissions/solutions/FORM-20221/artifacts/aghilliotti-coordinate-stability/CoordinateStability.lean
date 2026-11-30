import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

namespace CoordinateStability

noncomputable section

abbrev In (L t : ℝ) : Prop := -L ≤ t ∧ t ≤ L

def blend (a b r : ℝ) : ℝ := r*a+(1-r)*b

def SectionDefect (L e : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x z r, In L x → In L z → 0 ≤ r → r ≤ 1 →
    f (blend x z r) ≤ blend (f x) (f z) r + e

def RectangleDefect (L e : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x z y w r s, In L x → In L z → In L y → In L w →
    0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 →
    f (blend x z r) (blend y w s) ≤
      blend (blend (f x y) (f x w) s) (blend (f z y) (f z w) s) r + e

theorem blend_mem {L x z r : ℝ} (hx : In L x) (hz : In L z)
    (hr : 0 ≤ r) (hr' : r ≤ 1) : In L (blend x z r) := by
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hz₁,hz₂⟩ := hz
  constructor <;> unfold blend <;> nlinarith

theorem blend_mono {a b c d r : ℝ} (h₁ : a ≤ c) (h₂ : b ≤ d)
    (hr : 0 ≤ r) (hr' : r ≤ 1) : blend a b r ≤ blend c d r := by
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ hr)
    (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hr'))

theorem section_of_near {L : ℝ} {f g : ℝ → ℝ} (h : SectionDefect L 0 g)
    (lower : ∀ x, In L x → g x ≤ f x) (upper : ∀ x, In L x → f x ≤ g x+1) :
    SectionDefect L 1 f := by
  intro x z r hx hz hr hr'
  have h1 := upper _ (blend_mem hx hz hr hr')
  have h2 := h x z r hx hz hr hr'
  have h3 := blend_mono (lower x hx) (lower z hz) hr hr'
  linarith

theorem section_reflect {L e : ℝ} {f : ℝ → ℝ} (h : SectionDefect L e f) :
    SectionDefect L e (fun x => f (-x)) := by
  intro x z r hx hz hr hr'
  have h' := h (-x) (-z) r ⟨by linarith [hx.2], by linarith [hx.1]⟩
    ⟨by linarith [hz.2], by linarith [hz.1]⟩ hr hr'
  have hneg : blend (-x) (-z) r = -(blend x z r) := by unfold blend; ring
  rw [hneg] at h'
  exact h'

theorem positive_part_convex (x z r k : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    max 0 (blend x z r-k) ≤ blend (max 0 (x-k)) (max 0 (z-k)) r := by
  apply max_le
  · exact add_nonneg (mul_nonneg hr (le_max_left _ _))
      (mul_nonneg (sub_nonneg.mpr hr') (le_max_left _ _))
  · have hb := blend_mono (le_max_right 0 (x-k)) (le_max_right 0 (z-k)) hr hr'
    convert hb using 1
    unfold blend
    ring

theorem hinge_section (L A b c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    SectionDefect L 0 (fun x => A+b*x+c*max 0 (x+1)+d*max 0 (x-1)) := by
  intro x z r _ _ hr hr'
  have h1 := mul_le_mul_of_nonneg_left (positive_part_convex x z r (-1) hr hr') hc
  have h2 := mul_le_mul_of_nonneg_left (positive_part_convex x z r 1 hr hr') hd
  simp only [sub_neg_eq_add] at h1
  dsimp
  unfold blend at *
  linarith

def clip (x : ℝ) : ℝ := min 1 (max 0 x)

theorem clip_nonneg (x : ℝ) : 0 ≤ clip x := le_min (by norm_num) (le_max_left _ _)
theorem clip_le_one (x : ℝ) : clip x ≤ 1 := min_le_left _ _
theorem clip_of_le_zero {x : ℝ} (h : x ≤ 0) : clip x = 0 := by
  simp [clip, max_eq_left h]
theorem clip_of_one_le {x : ℝ} (h : 1 ≤ x) : clip x = 1 :=
  min_eq_left (h.trans (le_max_right _ _))
theorem clip_of_mem {x : ℝ} (h₁ : 0 ≤ x) (h₂ : x ≤ 1) : clip x = x := by
  simp [clip, max_eq_right h₁, min_eq_right h₂]
theorem clip_neg (x : ℝ) : clip (1-x) = 1-clip x := by
  rcases le_or_gt x 0 with h|h
  · rw [clip_of_le_zero h, clip_of_one_le (by linarith)]
    ring
  rcases le_or_gt 1 x with h'|h'
  · rw [clip_of_one_le h', clip_of_le_zero (by linarith)]
    ring
  rw [clip_of_mem h.le h'.le, clip_of_mem (by linarith) (by linarith)]

def u (L x : ℝ) : ℝ := clip ((x+L)/(L-1))
def v (x : ℝ) : ℝ := clip ((x+1)/2)
def w (L x : ℝ) : ℝ := clip ((x-1)/(L-1))

theorem interp_lower {L x : ℝ} (hL : 3 ≤ L) (hx₀ : -L ≤ x) (hx₁ : x ≤ -1) :
    u L x = (x+L)/(L-1) ∧ v x = 0 ∧ w L x = 0 := by
  have hp : 0 < L-1 := by linarith
  refine ⟨clip_of_mem (div_nonneg (by linarith) hp.le) ?_, clip_of_le_zero (by linarith), ?_⟩
  · exact (div_le_iff₀ hp).2 (by linarith)
  · exact clip_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)

theorem interp_middle {L x : ℝ} (hL : 3 ≤ L) (hx₀ : -1 ≤ x) (hx₁ : x ≤ 1) :
    u L x = 1 ∧ v x = (x+1)/2 ∧ w L x = 0 := by
  have hp : 0 < L-1 := by linarith
  exact ⟨clip_of_one_le ((le_div_iff₀ hp).2 (by linarith)),
    clip_of_mem (by linarith) (by linarith),
    clip_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le)⟩

theorem interp_upper {L x : ℝ} (hL : 3 ≤ L) (hx₀ : 1 ≤ x) (hx₁ : x ≤ L) :
    u L x = 1 ∧ v x = 1 ∧ w L x = (x-1)/(L-1) := by
  have hp : 0 < L-1 := by linarith
  exact ⟨clip_of_one_le ((le_div_iff₀ hp).2 (by linarith)),
    clip_of_one_le (by linarith),
    clip_of_mem (div_nonneg (by linarith) hp.le) ((div_le_iff₀ hp).2 (by linarith))⟩

theorem order_weights {L x : ℝ} (hL : 3 ≤ L) (hx : In L x) :
    0 ≤ 1-u L x ∧ 0 ≤ u L x-v x ∧ 0 ≤ v x-w L x ∧ 0 ≤ w L x := by
  refine ⟨sub_nonneg.mpr (clip_le_one _), ?_, ?_, clip_nonneg _⟩
  all_goals
    rcases le_or_gt x (-1) with ha|ha
    · obtain ⟨hu,hv,hw⟩ := interp_lower hL hx.1 ha
      simp only [hv,hw]
      first | exact sub_nonneg.mpr (clip_nonneg _) | linarith
    rcases le_or_gt x 1 with hb|hb
    · obtain ⟨hu,hv,hw⟩ := interp_middle hL ha.le hb
      first
      | rw [hu]; exact sub_nonneg.mpr (clip_le_one _)
      | rw [hw]; exact sub_nonneg.mpr (clip_nonneg _)
    obtain ⟨hu,hv,hw⟩ := interp_upper hL hb.le hx.2
    simp only [hu,hv]
    first | linarith | exact sub_nonneg.mpr (clip_le_one _)

def interp (L x a b c d : ℝ) : ℝ :=
  (1-u L x)*a+(u L x-v x)*b+(v x-w L x)*c+w L x*d

theorem interp_reflect (L x a b c d : ℝ) (hL : 3 ≤ L) :
    interp L (-x) a b c d = interp L x d c b a := by
  have e : L-1 ≠ 0 := by linarith
  have hu : ((-x+L)/(L-1)) = 1-(x-1)/(L-1) := by field_simp; ring
  have hw : ((-x-1)/(L-1)) = 1-(x+L)/(L-1) := by field_simp; ring
  have hv : ((-x+1)/2) = 1-(x+1)/2 := by ring
  unfold interp u v w
  rw [hu, hw, hv, clip_neg, clip_neg, clip_neg]
  ring

theorem interp_nodes (L a b c d : ℝ) (hL : 3 ≤ L) :
    interp L (-L) a b c d = a ∧ interp L (-1) a b c d = b ∧
    interp L 1 a b c d = c ∧ interp L L a b c d = d := by
  have e : L-1 ≠ 0 := by linarith
  obtain ⟨h0u,h0v,h0w⟩ := interp_lower hL (le_refl (-L)) (by linarith)
  obtain ⟨h1u,h1v,h1w⟩ := interp_middle hL (le_refl (-1)) (by norm_num)
  obtain ⟨h2u,h2v,h2w⟩ := interp_middle hL (by norm_num) (le_refl 1)
  obtain ⟨h3u,h3v,h3w⟩ := interp_upper hL (by linarith) (le_refl L)
  constructor
  · simp [interp,h0u,h0v,h0w]
  constructor
  · norm_num [interp,h1u,h1v,h1w]
  constructor
  · norm_num [interp,h2u,h2v,h2w]
  · simp [interp,h3u,h3v,h3w,e]

def mid (L : ℝ) : ℝ := (L+1)/2
def edge (L : ℝ) : ℝ := 3*mid L
def outer (L : ℝ) : ℝ := (L+1)*edge L

def row (L x : ℝ) : ℝ := interp L x 0 (mid L) (mid L) (edge L)
def rim (L x : ℝ) : ℝ := interp L x (outer L) (edge L) 0 (outer L)

def rowMinor (L x : ℝ) : ℝ :=
  (x+L)/2 + ((edge L-mid L)/(L-1)-1/2)*max 0 (x-1)

theorem rowMinor_section {L : ℝ} (hL : 3 ≤ L) :
    SectionDefect L 0 (rowMinor L) := by
  have hp : 0 < L-1 := by linarith
  have hcoef : 0 ≤ (edge L-mid L)/(L-1)-1/2 := by
    rw [sub_nonneg, le_div_iff₀ hp]
    unfold edge mid
    linarith
  convert hinge_section L (L/2) (1/2) 0 _ (by norm_num) hcoef using 2
  unfold rowMinor
  ring

theorem rowMinor_near {L x : ℝ} (hL : 3 ≤ L) (hx : In L x) :
    rowMinor L x ≤ row L x ∧ row L x ≤ rowMinor L x+1 := by
  have hp : 0 < L-1 := by linarith
  rcases le_or_gt x (-1) with ha|ha
  · obtain ⟨hu,hv,hw⟩ := interp_lower hL hx.1 ha
    have he : max 0 (x-1) = 0 := max_eq_left (by linarith)
    unfold rowMinor row interp
    rw [hu,hv,hw,he]
    have e : (x+L)/(L-1)*mid L = (x+L)/2 + (x+L)/(L-1) := by
      unfold mid
      field_simp
      ring
    have h0 := (div_nonneg (by linarith [hx.1]) hp.le : 0 ≤ (x+L)/(L-1))
    have h1 : (x+L)/(L-1) ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
    simp only [sub_zero, zero_mul, zero_add, add_zero, mul_zero]
    rw [e]
    constructor <;> linarith
  rcases le_or_gt x 1 with hb|hb
  · obtain ⟨hu,hv,hw⟩ := interp_middle hL ha.le hb
    unfold rowMinor row interp
    rw [hu,hv,hw,max_eq_left (sub_nonpos.mpr hb)]
    unfold edge mid
    constructor <;> nlinarith
  obtain ⟨hu,hv,hw⟩ := interp_upper hL hb.le hx.2
  unfold rowMinor row interp
  rw [hu,hv,hw,max_eq_right (sub_nonneg.mpr hb.le)]
  have he : (L-1) ≠ 0 := ne_of_gt hp
  have hor : (x+L)/2 + ((edge L-mid L)/(L-1)-1/2)*(x-1) =
      (1-(x-1)/(L-1))*mid L + (x-1)/(L-1)*edge L := by
    unfold edge mid
    ring
  rw [hor]
  constructor <;> linarith


def rimMinor (L x : ℝ) : ℝ :=
  edge L + ((edge L-outer L)/(L-1))*(x+1) +
    (-edge L/2-(edge L-outer L)/(L-1))*max 0 (x+1) +
    (outer L/(L-1)+edge L/2)*max 0 (x-1)

theorem rimMinor_section {L : ℝ} (hL : 3 ≤ L) :
    SectionDefect L 0 (rimMinor L) := by
  have hp : 0 < L-1 := by linarith
  have he : 0 ≤ edge L := by unfold edge mid; linarith
  have hc : 0 ≤ -edge L/2-(edge L-outer L)/(L-1) := by
    rw [sub_nonneg, div_le_iff₀ hp]
    unfold outer
    nlinarith
  have hd : 0 ≤ outer L/(L-1)+edge L/2 := by
    unfold outer
    positivity
  convert hinge_section L (edge L+(edge L-outer L)/(L-1)) ((edge L-outer L)/(L-1))
    _ _ hc hd using 2
  unfold rimMinor
  ring

theorem rimMinor_eq {L x : ℝ} (hL : 3 ≤ L) (hx : In L x) :
    rimMinor L x = rim L x := by
  have hp : 0 < L-1 := by linarith
  rcases le_or_gt x (-1) with ha|ha
  · obtain ⟨hu,hv,hw⟩ := interp_lower hL hx.1 ha
    unfold rimMinor rim interp
    rw [hu,hv,hw,max_eq_left (by linarith : x+1 ≤ 0), max_eq_left (by linarith : x-1 ≤ 0)]
    field_simp
    ring
  rcases le_or_gt x 1 with hb|hb
  · obtain ⟨hu,hv,hw⟩ := interp_middle hL ha.le hb
    unfold rimMinor rim interp
    rw [hu,hv,hw,max_eq_right (by linarith : 0 ≤ x+1), max_eq_left (by linarith : x-1 ≤ 0)]
    ring
  obtain ⟨hu,hv,hw⟩ := interp_upper hL hb.le hx.2
  unfold rimMinor rim interp
  rw [hu,hv,hw,max_eq_right (by linarith : 0 ≤ x+1),max_eq_right (sub_nonneg.mpr hb.le)]
  ring

theorem aspRim {L : ℝ} (hL : 3 ≤ L) : SectionDefect L 1 (rim L) := by
  apply section_of_near (rimMinor_section hL)
  · intro x hx
    exact (rimMinor_eq hL hx).le
  · intro x hx
    linarith [rimMinor_eq hL hx]

theorem aspRow {L : ℝ} (hL : 3 ≤ L) : SectionDefect L 1 (row L) :=
  section_of_near (rowMinor_section hL) (fun _ hx => (rowMinor_near hL hx).1)
    (fun _ hx => (rowMinor_near hL hx).2)

def grid (L x y : ℝ) : ℝ := interp L y (rim L x) (row L x) (row L (-x)) (rim L (-x))

theorem interp_mix {L y a b c d a' b' c' d' r : ℝ} :
    interp L y (blend a a' r) (blend b b' r) (blend c c' r) (blend d d' r) =
      blend (interp L y a b c d) (interp L y a' b' c' d') r := by
  unfold interp blend
  ring

theorem interp_shift (L y a b c d e : ℝ) :
    interp L y (a+e) (b+e) (c+e) (d+e) = interp L y a b c d + e := by
  unfold interp
  ring

theorem interp_mono {L y a b c d a' b' c' d' : ℝ} (hL : 3 ≤ L) (hy : In L y)
    (ha : a ≤ a') (hb : b ≤ b') (hc : c ≤ c') (hd : d ≤ d') :
    interp L y a b c d ≤ interp L y a' b' c' d' := by
  obtain ⟨h0,h1,h2,h3⟩ := order_weights hL hy
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha h0)
    (mul_le_mul_of_nonneg_left hb h1)) (mul_le_mul_of_nonneg_left hc h2))
    (mul_le_mul_of_nonneg_left hd h3)

theorem interp_nonneg {L x a b c d : ℝ} (hL : 3 ≤ L) (hx : In L x)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ interp L x a b c d := by
  simpa [interp] using interp_mono hL hx ha hb hc hd

theorem grid_nonneg {L x y : ℝ} (hL : 3 ≤ L) (hx : In L x) (hy : In L y) :
    0 ≤ grid L x y := by
  have hxm : In L (-x) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have hm : 0 ≤ mid L := by unfold mid; linarith
  have he : 0 ≤ edge L := by unfold edge; positivity
  have hc : 0 ≤ outer L := by unfold outer; positivity
  unfold grid row rim
  exact interp_nonneg hL hy (interp_nonneg hL hx hc he le_rfl hc)
    (interp_nonneg hL hx le_rfl hm hm he) (interp_nonneg hL hxm le_rfl hm hm he)
    (interp_nonneg hL hxm hc he le_rfl hc)

theorem grid_row {L y : ℝ} (hL : 3 ≤ L) (hy : In L y) :
    SectionDefect L 1 (fun x => grid L x y) := by
  intro x z r hx hz hr hr'
  have h1 := aspRim hL x z r hx hz hr hr'
  have h2 := aspRow hL x z r hx hz hr hr'
  have h3 := section_reflect (aspRow hL) x z r hx hz hr hr'
  have h4 := section_reflect (aspRim hL) x z r hx hz hr hr'
  have h := interp_mono hL hy h1 h2 h3 h4
  dsimp at h
  rw [interp_shift, interp_mix] at h
  exact h

theorem grid_rotates {L : ℝ} (hL : 3 ≤ L) (x y : ℝ) : grid L x y = grid L y (-x) := by
  unfold grid row rim
  have hX : ∀ a b c d, interp L (-x) a b c d = interp L x d c b a :=
    fun a b c d => interp_reflect L x a b c d hL
  have hY : ∀ a b c d, interp L (-y) a b c d = interp L y d c b a :=
    fun a b c d => interp_reflect L y a b c d hL
  simp only [hX, hY]
  unfold interp
  ring

theorem grid_column {L x : ℝ} (hL : 3 ≤ L) (hx : In L x) :
    SectionDefect L 1 (grid L x) := by
  have hm : In L (-x) := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have e : grid L x = fun y => grid L y (-x) := funext (grid_rotates hL x)
  rw [e]
  exact grid_row hL hm

theorem grid_rect {L : ℝ} (hL : 3 ≤ L) : RectangleDefect L 2 (grid L) := by
  intro x z y w r s hx hz hy hw hr hr' hs hs'
  have ha := grid_row hL (blend_mem hy hw hs hs') x z r hx hz hr hr'
  have hb := grid_column hL hx y w s hy hw hs hs'
  have hc := grid_column hL hz y w s hy hw hs hs'
  have hd := blend_mono hb hc hr hr'
  dsimp at ha
  unfold blend at *
  linarith

theorem grid_nodes {L : ℝ} (hL : 3 ≤ L) :
    grid L (-1) (-1) = mid L ∧ grid L 1 (-1) = mid L ∧
    grid L 1 1 = mid L ∧ grid L (-1) 1 = mid L ∧
    grid L (-L) (-1) = 0 ∧ grid L 1 (-L) = 0 ∧
    grid L L 1 = 0 ∧ grid L (-1) L = 0 := by
  have dg : ∀ x, grid L x (-L) = rim L x ∧ grid L x (-1) = row L x ∧
    grid L x 1 = row L (-x) ∧ grid L x L = rim L (-x) :=
    fun x => interp_nodes L _ _ _ _ hL
  have a := interp_nodes L 0 (mid L) (mid L) (edge L) hL
  have b := interp_nodes L (outer L) (edge L) 0 (outer L) hL
  change row L (-L) = 0 ∧ row L (-1) = mid L ∧ row L 1 = mid L ∧
    row L L = edge L at a
  change rim L (-L) = outer L ∧ rim L (-1) = edge L ∧ rim L 1 = 0 ∧
    rim L L = outer L at b
  simp only [(dg _).1, (dg _).2.1, (dg _).2.2.1, (dg _).2.2.2, neg_neg,
    a.1, a.2.1, a.2.2.1, b.2.2.1, and_self]

theorem cycle_obstruction {L K : ℝ} (hL : 3 ≤ L) (hK : 2*K < mid L) {g : ℝ → ℝ → ℝ}
    (hg : RectangleDefect L 0 g)
    (hd : ∀ x y, In L x → In L y → |grid L x y-g x y| ≤ K) : False := by
  have h₀ : In L (-L) := ⟨le_rfl, by linarith⟩
  have h₁ : In L (-1) := ⟨by linarith, by linarith⟩
  have h₂ : In L 1 := ⟨by linarith, by linarith⟩
  have h₃ : In L L := ⟨by linarith, le_rfl⟩
  let q : ℝ := 2/(L+1)
  have hq : 0 < q := by dsimp [q]; positivity
  have hq' : q ≤ 1 := by dsimp [q]; rw [div_le_iff₀ (by positivity)]; linarith
  have a : blend (-L) 1 q = -1 := by unfold blend q; field_simp; ring
  have b : blend L (-1) q = 1 := by unfold blend q; field_simp; ring
  have h00 := hg (-L) 1 (-1) (-1) q 1 h₀ h₂ h₁ h₁ hq.le hq' (by norm_num) le_rfl
  have h10 := hg 1 1 (-L) 1 1 q h₂ h₂ h₀ h₂ (by norm_num) le_rfl hq.le hq'
  have h11 := hg L (-1) 1 1 q 1 h₃ h₁ h₂ h₂ hq.le hq' (by norm_num) le_rfl
  have h01 := hg (-1) (-1) L (-1) 1 q h₁ h₁ h₃ h₁ (by norm_num) le_rfl hq.le hq'
  rw [a] at h00 h10
  rw [b] at h11 h01
  unfold blend at h00 h10 h11 h01
  simp only [one_mul, sub_self, zero_mul, add_zero] at h00 h10 h11 h01
  obtain ⟨x0,x1,x2,x3,y0,y1,y2,y3⟩ := grid_nodes hL
  have low0 := (abs_le.mp (hd (-1) (-1) h₁ h₁)).2
  have low1 := (abs_le.mp (hd 1 (-1) h₂ h₁)).2
  have low2 := (abs_le.mp (hd 1 1 h₂ h₂)).2
  have low3 := (abs_le.mp (hd (-1) 1 h₁ h₂)).2
  rw [x0] at low0
  rw [x1] at low1
  rw [x2] at low2
  rw [x3] at low3
  have high0 := (abs_le.mp (hd (-L) (-1) h₀ h₁)).1
  have high1 := (abs_le.mp (hd 1 (-L) h₂ h₀)).1
  have high2 := (abs_le.mp (hd L 1 h₃ h₂)).1
  have high3 := (abs_le.mp (hd (-1) L h₁ h₃)).1
  rw [y0,zero_sub] at high0
  rw [y1,zero_sub] at high1
  rw [y2,zero_sub] at high2
  rw [y3,zero_sub] at high3
  have hsum :
     g (-L) (-1) + g 1 (-L) + g L 1 + g (-1) L <
     g (-1) (-1) + g 1 (-1) + g 1 1 + g (-1) 1 := by linarith
  have h := mul_lt_mul_of_pos_left hsum hq
  linarith

abbrev UnitIn (t : ℝ) : Prop := 0 ≤ t ∧ t ≤ 1

/-- Dragomir's rectangle inequality, with one additive one-sided defect. -/
def UnitDefect (e : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x z y w r s, UnitIn x → UnitIn z → UnitIn y → UnitIn w →
    0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 →
    f (blend x z r) (blend y w s) ≤
      blend (blend (f x y) (f x w) s) (blend (f z y) (f z w) s) r + e

def toSquare (L x : ℝ) : ℝ := L*(2*x-1)
def fromSquare (L x : ℝ) : ℝ := (x+L)/(2*L)

theorem toSquare_mem {L x : ℝ} (hL : 0 ≤ L) (hx : UnitIn x) : In L (toSquare L x) := by
  obtain ⟨h₀,h₁⟩ := hx
  constructor <;> unfold toSquare <;> nlinarith

theorem fromSquare_mem {L x : ℝ} (hL : 0 < L) (hx : In L x) : UnitIn (fromSquare L x) := by
  obtain ⟨h₀,h₁⟩ := hx
  have h : 0 < 2*L := by positivity
  exact ⟨div_nonneg (by linarith) h.le,(div_le_iff₀ h).2 (by linarith)⟩

theorem toSquare_blend (L x z r : ℝ) :
    toSquare L (blend x z r) = blend (toSquare L x) (toSquare L z) r := by
  unfold toSquare blend
  ring

theorem fromSquare_blend (L x z r : ℝ) :
    fromSquare L (blend x z r) = blend (fromSquare L x) (fromSquare L z) r := by
  unfold fromSquare blend
  ring

theorem square_roundtrip {L : ℝ} (hL : 0 < L) (x : ℝ) :
    toSquare L (fromSquare L x) = x := by
  unfold toSquare fromSquare
  field_simp
  ring

theorem continuous_grid (L : ℝ) :
    Continuous (fun p : ℝ × ℝ => grid L p.1 p.2) := by
  unfold grid row rim interp u v w clip
  fun_prop

theorem resize_defect {L : ℝ} (hL : 3 ≤ L) :
    UnitDefect 1 (fun x y => grid L (toSquare L x) (toSquare L y)/2) := by
  intro x z y w r s hx hz hy hw hr hr' hs hs'
  have hL' : 0 ≤ L := by linarith
  have h := grid_rect hL (toSquare L x) (toSquare L z) (toSquare L y) (toSquare L w) r s
    (toSquare_mem hL' hx) (toSquare_mem hL' hz) (toSquare_mem hL' hy) (toSquare_mem hL' hw)
    hr hr' hs hs'
  rw [← toSquare_blend, ← toSquare_blend] at h
  dsimp
  unfold blend at *
  linarith

/-- For every proposed uniform constant K, the fixed unit square carries a continuous
    real 1-approximately coordinate-convex function with no exact approximant within K. -/
theorem no_finite_stability_constant (K : ℝ) :
    ∃ f : ℝ → ℝ → ℝ, Continuous (fun p : ℝ × ℝ => f p.1 p.2) ∧ UnitDefect 1 f ∧
      (∀ x y, UnitIn x → UnitIn y → 0 ≤ f x y) ∧
      (∀ g : ℝ → ℝ → ℝ, UnitDefect 0 g →
        ∃ x y, UnitIn x ∧ UnitIn y ∧ K < |f x y-g x y|) := by
  let L : ℝ := 8*max 0 K + 4
  have hL : 3 ≤ L := by dsimp [L]; linarith [le_max_left (0:ℝ) K]
  have hL' : 0 < L := by linarith
  let f : ℝ → ℝ → ℝ := fun x y => grid L (toSquare L x) (toSquare L y)/2
  refine ⟨f, ?_, resize_defect hL, ?_, ?_⟩
  · have h : Continuous (fun p : ℝ × ℝ => (toSquare L p.1, toSquare L p.2)) := by
      unfold toSquare
      fun_prop
    exact (continuous_grid L |>.comp h).div_const 2
  · intro x y hx hy
    exact div_nonneg (grid_nonneg hL (toSquare_mem hL'.le hx) (toSquare_mem hL'.le hy))
      (by norm_num)
  intro g hg
  by_contra! hc
  let G : ℝ → ℝ → ℝ := fun x y => 2*g (fromSquare L x) (fromSquare L y)
  have Gdef : RectangleDefect L 0 G := by
    intro x z y w r s hx hz hy hw hr hr' hs hs'
    have h := hg (fromSquare L x) (fromSquare L z) (fromSquare L y) (fromSquare L w) r s
      (fromSquare_mem hL' hx) (fromSquare_mem hL' hz) (fromSquare_mem hL' hy)
      (fromSquare_mem hL' hw) hr hr' hs hs'
    rw [← fromSquare_blend, ← fromSquare_blend] at h
    dsimp [G]
    unfold blend at *
    linarith
  have hK : 2*(2*K) < mid L := by
    dsimp [L,mid]
    linarith [le_max_right (0:ℝ) K]
  refine cycle_obstruction hL hK Gdef ?_
  intro x y hx hy
  have h := hc (fromSquare L x) (fromSquare L y) (fromSquare_mem hL' hx)
    (fromSquare_mem hL' hy)
  unfold f at h
  rw [square_roundtrip hL',square_roundtrip hL'] at h
  have e : grid L x y-G x y = 2*(grid L x y/2-g (fromSquare L x) (fromSquare L y)) := by
    dsimp [G]
    ring
  rw [e,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  linarith


/-- The actual printed ordering of variables in the §6 display. All evaluations
    are in the domain on the unit square. -/
def PrintedDefect (e : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x z y w r s, UnitIn x → UnitIn z → UnitIn y → UnitIn w →
    0 ≤ r → r ≤ 1 → 0 ≤ s → s ≤ 1 →
    f (blend x z r) (blend y w s) ≤
      blend (blend (f r y) (f r w) x) (blend (f s y) (f s w) x) z + e

private theorem unit_zero : UnitIn 0 := ⟨by norm_num,by norm_num⟩
private theorem unit_one : UnitIn 1 := ⟨by norm_num,by norm_num⟩

theorem printed_oscillation {e : ℝ} {f : ℝ → ℝ → ℝ} (h : PrintedDefect e f)
    {x y z w : ℝ} (hx : UnitIn x) (hy : UnitIn y) (hz : UnitIn z) (hw : UnitIn w) :
    f x y ≤ f z w + 2*e := by
  have h1 := h 1 0 y w x 1 unit_one unit_zero hy hw hx.1 hx.2 unit_one.1 unit_one.2
  have h2 := h 1 1 w y z 0 unit_one unit_one hw hy hz.1 hz.2 unit_zero.1 unit_zero.2
  simp [blend] at h1 h2
  linarith

theorem printed_exact_constant {f : ℝ → ℝ → ℝ} (h : PrintedDefect 0 f)
    {x y z w : ℝ} (hx : UnitIn x) (hy : UnitIn y) (hz : UnitIn z) (hw : UnitIn w) :
    f x y = f z w := by
  have h1 := printed_oscillation h hx hy hz hw
  have h2 := printed_oscillation h hz hw hx hy
  exact le_antisymm (by linarith) (by linarith)

theorem printed_constants_exact (c : ℝ) : PrintedDefect 0 (fun _ _ => c) := by
  intro x z y w r s _ _ _ _ _ _ _ _
  simp [blend]
  ring_nf <;> exact le_rfl

theorem printed_approximation {e : ℝ} {f : ℝ → ℝ → ℝ} (h : PrintedDefect e f) :
    ∃ c : ℝ, ∀ x y, UnitIn x → UnitIn y → |f x y-c| ≤ e := by
  let vals : Set ℝ := {a | ∃ x y, UnitIn x ∧ UnitIn y ∧ f x y = a}
  have hne : vals.Nonempty := ⟨f 0 0, 0, 0, unit_zero, unit_zero, rfl⟩
  have hosc : ∀ a ∈ vals, ∀ b ∈ vals, a ≤ b+2*e := by
    rintro a ⟨x,y,hx,hy,rfl⟩ b ⟨z,w,hz,hw,rfl⟩
    exact printed_oscillation h hx hy hz hw
  have hval : f 0 0 ∈ vals := ⟨0,0,unit_zero,unit_zero,rfl⟩
  have hu : BddAbove vals := ⟨f 0 0+2*e, fun a ha => hosc a ha _ hval⟩
  have hl : BddBelow vals := ⟨f 0 0-2*e, fun a ha => by linarith [hosc _ hval a ha]⟩
  have he : sSup vals ≤ sInf vals+2*e := by
    apply csSup_le hne
    intro a ha
    have hbot : a-2*e ≤ sInf vals := le_csInf hne fun b hb => by linarith [hosc a ha b hb]
    linarith
  refine ⟨(sSup vals+sInf vals)/2, ?_⟩
  intro x y hx hy
  have hm : f x y ∈ vals := ⟨x,y,hx,hy,rfl⟩
  have h0 := csInf_le hl hm
  have h1 := le_csSup hu hm
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def printedWitness (x y : ℝ) : ℝ :=
  if x = 1/2 ∧ y = 0 then 0 else if x = 0 ∧ y = 1 then 2 else 1

private theorem pw_nonneg (x y : ℝ) : 0 ≤ printedWitness x y := by
  unfold printedWitness
  split
  · norm_num
  · split <;> norm_num

private theorem pw_ge_one {x y : ℝ} (h : ¬ (x = 1/2 ∧ y = 0)) :
    1 ≤ printedWitness x y := by
  unfold printedWitness
  simp only [ite_eq_right h]
  split <;> norm_num

theorem printedWitness_defect : PrintedDefect 1 printedWitness := by
  intro x z y w r s hx hz hy hw hr hr' hs hs'
  let a := blend (printedWitness r y) (printedWitness r w) x
  let b := blend (printedWitness s y) (printedWitness s w) x
  have h0 : 0 ≤ blend a b z := by
    have h₀ (t : ℝ) : 0 ≤ blend (printedWitness t y) (printedWitness t w) x := by
      unfold blend
      exact add_nonneg (mul_nonneg hx.1 (pw_nonneg _ _))
        (mul_nonneg (sub_nonneg.mpr hx.2) (pw_nonneg _ _))
    unfold blend
    exact add_nonneg (mul_nonneg hz.1 (h₀ r)) (mul_nonneg (sub_nonneg.mpr hz.2) (h₀ s))
  change printedWitness (blend x z r) (blend y w s) ≤ blend a b z + 1
  by_cases h : blend x z r = 0 ∧ blend y w s = 1
  · have hb : 1 ≤ b := by
      have hleft : ¬ (s = 1/2 ∧ y = 0) := by
        rintro ⟨h₁,h₂⟩
        have he := h.2
        rw [h₁,h₂] at he
        unfold blend at he
        linarith [hw.2]
      have hright : ¬ (s = 1/2 ∧ w = 0) := by
        rintro ⟨h₁,h₂⟩
        have he := h.2
        rw [h₁,h₂] at he
        unfold blend at he
        linarith [hy.2]
      have he := blend_mono (pw_ge_one hleft) (pw_ge_one hright) hx.1 hx.2
      change blend 1 1 x ≤ b at he
      unfold blend at he
      linarith
    have ha : z*(1:ℝ) ≤ z*a := by
      by_cases he : r = 1/2
      · have hh := h.1
        rw [he] at hh
        unfold blend at hh
        have hzero : z = 0 := by linarith [hx.1,hz.1]
        simp [hzero]
      have hae : 1 ≤ a := by
        have e0 := blend_mono (pw_ge_one (y := y) (fun hh => he hh.1))
          (pw_ge_one (y := w) (fun hh => he hh.1)) hx.1 hx.2
        change blend 1 1 x ≤ a at e0
        unfold blend at e0
        linarith
      exact mul_le_mul_of_nonneg_left hae hz.1
    have hb' := mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hz.2)
    have hi : 1 ≤ blend a b z := by unfold blend; linarith
    rw [h.1,h.2]
    have hv : printedWitness 0 1 = 2 := by norm_num [printedWitness]
    rw [hv]
    linarith
  · have hf : printedWitness (blend x z r) (blend y w s) ≤ 1 := by
      unfold printedWitness
      simp only [ite_eq_right h]
      split <;> norm_num
    linarith

/-- The least uniform approximation coefficient for the literal display on the
    unit square is 1, even if all functions on the square are allowed. -/
theorem printed_constant_sharp (K : ℝ) (hK : K < 1) :
    ∃ f : ℝ → ℝ → ℝ, PrintedDefect 1 f ∧
      ∀ g : ℝ → ℝ → ℝ, PrintedDefect 0 g →
        ∃ x y, UnitIn x ∧ UnitIn y ∧ K < |f x y-g x y| := by
  refine ⟨printedWitness,printedWitness_defect,?_⟩
  intro g hg
  by_contra! hc
  have hh : UnitIn (1/2 : ℝ) := ⟨by norm_num,by norm_num⟩
  have he := printed_exact_constant hg hh unit_zero unit_zero unit_one
  have h0 := (abs_le.mp (hc (1/2) 0 hh unit_zero)).1
  have h1 := (abs_le.mp (hc 0 1 unit_zero unit_one)).2
  norm_num [printedWitness] at h0 h1
  linarith

end
end CoordinateStability
