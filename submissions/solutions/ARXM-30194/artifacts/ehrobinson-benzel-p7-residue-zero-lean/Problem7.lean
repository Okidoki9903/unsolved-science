import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Ring.Parity

/-!
# Propp's Problem 7: the full reduced family

`problem7_reduced` proves the requested existence statement for every admissible
natural pair (d,J), including J=0. The four tiling definitions below are copied
verbatim from w_lean/Benzel.lean. Its sector construction and triangular-family
proof are retained as reusable lemmas.

The uniform construction removes the first r rows of one sector and inserts
Kim's five explicit tile arrays. Small-row staircase identities give exact
patch/complement equality. Three inverse-coordinate residue cases give patch
coverage; linear arithmetic proves tile containment and uniqueness. No area
count, finite certificates, or external solver are used in the proof.
-/

namespace Benzel

/-- The six defining inequalities, with the third coordinate fixed by i+j+k=1. -/
def InBenzel (a b i j : Int) : Prop :=
  let k := 1 - i - j;
  -(a-1) ≤ j-i ∧ j-i ≤ b-1 ∧ -(a-1) ≤ k-j ∧ k-j ≤ b-1 ∧
    -(a-1) ≤ i-k ∧ i-k ≤ b-1

inductive Kind | b0 | b1 | b2 | stone
  deriving DecidableEq

def cellsOf : Kind → Int × Int → List (Int × Int)
  | .b0, (i,j) => [(i,j),(i+1,j-1),(i+2,j-2)]
  | .b1, (i,j) => [(i,j),(i+1,j),(i+2,j)]
  | .b2, (i,j) => [(i,j),(i,j+1),(i,j+2)]
  | .stone, (i,j) => [(i,j),(i+1,j),(i,j+1)]

/-- Each cell is assigned an allowed tile containing it. Every cell in that tile
lies in the benzel and is assigned the same tile. Thus the image of the assignment
is a partition of the benzel into the three bone orientations and right stones. -/
def IsTiling103 (a b : Int) (f : Int × Int → Kind × (Int × Int)) : Prop :=
  ∀ c, InBenzel a b c.1 c.2 →
    c ∈ cellsOf (f c).1 (f c).2 ∧
    ∀ c' ∈ cellsOf (f c).1 (f c).2,
      InBenzel a b c'.1 c'.2 ∧ f c' = f c

def rho (c : Int × Int) : Int × Int := (c.2, 1-c.1-c.2)

lemma rho_three (c : Int × Int) : rho (rho (rho c)) = c := by
  rcases c with ⟨i,j⟩; simp [rho]; ring

lemma benzel_rotate (a b : Int) (c : Int × Int) :
    InBenzel a b (rho c).1 (rho c).2 ↔ InBenzel a b c.1 c.2 := by
  simp only [InBenzel, rho]; omega

/-- Twice the triangular number. Using this polynomial avoids division in bounds. -/
def tri2 (h : Int) : Int := h*(h+1)

lemma level_exists (n : Int) : ∃ h : Nat, 2*n ≤ tri2 h := by
  refine ⟨(2*max n 0).toNat, ?_⟩
  have he : ((2*max n 0).toNat : Int) = 2*max n 0 := Int.toNat_of_nonneg (by positivity)
  rw [he]; dsimp [tri2]
  have : n ≤ max n 0 := le_max_left _ _
  have : 0 ≤ max n 0 := le_max_right _ _
  nlinarith

noncomputable def level (n : Int) : Int := Nat.find (level_exists n)

lemma level_nonneg (n : Int) : 0 ≤ level n := by unfold level; positivity
lemma level_upper (n : Int) : 2*n ≤ tri2 (level n) := Nat.find_spec (level_exists n)
lemma level_min (n h : Int) (hh : 0 ≤ h) (hn : 2*n ≤ tri2 h) : level n ≤ h := by
  have he : (h.toNat : Int) = h := Int.toNat_of_nonneg hh
  have := Nat.find_min' (level_exists n) (show 2*n ≤ tri2 (h.toNat : Int) by simpa [he] using hn)
  have hh' : (Nat.find (level_exists n) : Int) ≤ (h.toNat : Int) := by exact_mod_cast this
  simpa only [level, he] using hh'

lemma level_pos (n : Int) (hn : 0 < n) : 0 < level n := by
  have hu := level_upper n
  have hp := level_nonneg n
  dsimp [tri2] at hu
  by_contra h; have : level n = 0 := by omega
  simp [this] at hu; omega

lemma level_lower (n : Int) (hn : 0 < n) : tri2 (level n - 1) < 2*n := by
  have hp := level_pos n hn
  by_contra h
  have := level_min n (level n-1) (by omega) (by omega)
  omega

lemma tri2_mono {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) : tri2 x ≤ tri2 y := by
  dsimp [tri2]; nlinarith

lemma level_mono {n n' : Int} (h : n ≤ n') : level n ≤ level n' := by
  apply level_min _ _ (level_nonneg _)
  have := level_upper n'; omega

/-- The staircase level is capped at d beyond the first J rows. -/
noncomputable def height (d J m i : Int) : Int := if i ≤ J then level (m+i) else d

/-- Admissible outer-sector parameters; m is the number of residual stones. -/
structure Parameters (d J m : Int) : Prop where
  d_pos : 1 ≤ d
  J_nonneg : 0 ≤ J
  m_nonneg : 0 ≤ m
  balance : 2*(m+J) = d*(d-1)

lemma height_bounds {d J m i : Int} (P : Parameters d J m) (hi : 0 < i) :
    1 ≤ height d J m i ∧ height d J m i ≤ d ∧
    (i ≤ J → height d J m i < d) := by
  unfold height
  split_ifs with h
  · have hp := level_pos (m+i) (by have := P.m_nonneg; omega)
    have hb : level (m+i) ≤ d-1 := by
      apply level_min _ _ (by have := P.d_pos; omega)
      dsimp [tri2]; have := P.balance; nlinarith
    omega
  · have := P.d_pos; omega

lemma height_mono {d J m i k : Int} (P : Parameters d J m)
    (hi : 0 < i) (hik : i ≤ k) : height d J m i ≤ height d J m k := by
  have hb := height_bounds P hi
  unfold height at *
  split_ifs at * <;> try omega
  apply level_mono; omega

/-- Equal inner levels occupy at most h consecutive integer row indices. -/
lemma height_plateau {d J m i k : Int} (P : Parameters d J m)
    (hi : 0 < i) (hk : k ≤ J) (hik : i ≤ k)
    (he : height d J m i = height d J m k) : k-i < height d J m i := by
  have hii : i ≤ J := by omega
  simp only [height, ite_eq_left hii, ite_eq_left hk] at he ⊢
  have hl := level_lower (m+i) (by have := P.m_nonneg; omega)
  have hu := level_upper (m+k)
  rw [← he] at hu
  dsimp [tri2] at hl hu
  nlinarith

/-- Lower and upper inclusive endpoints of a vertical bone sector. -/
noncomputable def lower (d J m i : Int) : Int :=
  if i ≤ J then 1-2*i-height d J m i else i+1-(d+3*J)
noncomputable def upper (d J m i : Int) : Int :=
  if i ≤ J then i-height d J m i else min (i-d) (2*d+3*J-2*i)

def width (d J i : Int) : Int := min (min i J) (d+2*J-i)

/-- The unrotated sector; the other two are its images under rho and rho². -/
noncomputable def Sector (d J m : Int) (c : Int × Int) : Prop :=
  0 < c.1 ∧ c.1 < d+2*J ∧ lower d J m c.1 ≤ c.2 ∧ c.2 ≤ upper d J m c.1

lemma interval_length {d J m i : Int} (P : Parameters d J m)
    (hi : 0 < i) (hi' : i < d+2*J) :
    upper d J m i + 1 = lower d J m i + 3*width d J i := by
  have := P.d_pos
  have := P.J_nonneg
  unfold upper lower width
  split_ifs <;> simp only [min_def] <;> split_ifs <;> omega

lemma sector_geometry {d J m : Int} (P : Parameters d J m) (c : Int × Int) :
    Sector d J m c ↔ InBenzel (d+3*J) (2*d+3*J) c.1 c.2 ∧
      0 < c.1 ∧ height d J m c.1 ≤ c.1-c.2 ∧
      1-2*c.1-c.2 ≤ height d J m c.1 := by
  rcases c with ⟨i,j⟩
  simp only [Sector, Prod.fst, Prod.snd]
  have hd := P.d_pos
  have hJ := P.J_nonneg
  constructor
  · rintro ⟨hi, hi', hL, hU⟩
    have hb := height_bounds P hi
    unfold lower at hL
    unfold upper at hU
    by_cases hij : i ≤ J
    · simp only [ite_eq_left hij] at hL hU
      simp only [InBenzel, Prod.fst, Prod.snd]
      omega
    · simp only [ite_eq_right hij, min_le_iff, le_min_iff] at hL hU
      have he : height d J m i = d := by simp [height, hij]
      simp only [InBenzel, Prod.fst, Prod.snd]
      omega
  · rintro ⟨hB, hi, hx, hz⟩
    have hb := height_bounds P hi
    dsimp [InBenzel] at hB
    change 0 < i ∧ i < d+2*J ∧ lower d J m i ≤ j ∧ j ≤ upper d J m i
    unfold lower upper
    by_cases hij : i ≤ J
    · simp only [ite_eq_left hij]; omega
    · simp only [ite_eq_right hij, le_min_iff]
      have he : height d J m i = d := by simp [height, hij]
      omega

lemma sector_disjoint {d J m : Int} (P : Parameters d J m) (c : Int × Int)
    (hc : Sector d J m c) : ¬ Sector d J m (rho c) := by
  obtain ⟨hB, hi, hx, hz⟩ := (sector_geometry P c).mp hc
  intro hc'
  obtain ⟨_, hj, hy, hx'⟩ := (sector_geometry P (rho c)).mp hc'
  rcases c with ⟨i,j⟩
  simp only [rho, Prod.fst, Prod.snd] at *
  have hb := height_bounds P hj
  have hbI := height_bounds P hi
  have hij : j < i := by omega
  have hm := height_mono P hj (by omega : j ≤ i)
  have he : height d J m j = height d J m i := by omega
  have hdif : i-j = height d J m j := by omega
  by_cases hjJ : j ≤ J
  · by_cases hiJ : i ≤ J
    · have := height_plateau P hj hiJ (by omega) he
      omega
    · have hb' := height_bounds P hj
      have heI : height d J m i = d := by simp [height, hiJ]
      omega
  · have hjH : height d J m j = d := by simp [height, hjJ]
    have hiJ : ¬ i ≤ J := by omega
    have hL := hc.2.2.1
    simp only [lower, ite_eq_right hiJ] at hL
    dsimp [InBenzel] at hB
    omega

/-- The central all-stone triangle, written as three linear inequalities. -/
def Core (t : Int) (c : Int × Int) : Prop :=
  c.1-c.2 ≤ t-1 ∧ c.1+2*c.2-1 ≤ t-1 ∧ 1-2*c.1-c.2 ≤ t-1

lemma core_rotate (t : Int) (c : Int × Int) : Core t (rho c) ↔ Core t c := by
  simp only [Core, rho]; omega

lemma core_benzel (t : Int) (c : Int × Int) :
    Core t c ↔ InBenzel t (2*t) c.1 c.2 := by
  simp only [Core, InBenzel]; omega

lemma core_contained {d J m t : Int} (P : Parameters d J m) (ht : t ≤ d)
    {c : Int × Int} (hc : Core t c) : InBenzel (d+3*J) (2*d+3*J) c.1 c.2 := by
  have := P.J_nonneg
  dsimp [Core] at hc
  dsimp [InBenzel]
  omega

lemma height_le_of_bound {d J m i x : Int} (P : Parameters d J m)
    (hi : 0 < i) (hx : 0 ≤ x) (hb : 2*(m+i) ≤ tri2 x) : height d J m i ≤ x := by
  unfold height
  split_ifs with hij
  · exact level_min _ _ hx hb
  · by_contra h
    have hm := tri2_mono hx (show x ≤ d-1 by omega)
    have := P.balance
    dsimp [tri2] at hm hb
    nlinarith

lemma triangular_height {d J m t i : Int} (P : Parameters d J m)
    (ht : 1 ≤ t) (htd : t ≤ d) (hm : 2*m = t*(t-1)) (hi : 0 < i) :
    t ≤ height d J m i := by
  unfold height
  split_ifs with hij
  · have hn := level_nonneg (m+i)
    have hu := level_upper (m+i)
    by_contra h
    have hb := tri2_mono hn (show level (m+i) ≤ t-1 by omega)
    dsimp [tri2] at hb hu
    nlinarith
  · exact htd

lemma core_sector_disjoint {d J m t : Int} (P : Parameters d J m)
    (ht : 1 ≤ t) (htd : t ≤ d) (hm : 2*m = t*(t-1))
    (c : Int × Int) (hc : Core t c) : ¬ Sector d J m c := by
  intro hs
  obtain ⟨_, hi, hx, _⟩ := (sector_geometry P c).mp hs
  have := triangular_height P ht htd hm hi
  dsimp [Core] at hc
  omega

lemma cover_largest {d J m t : Int} (P : Parameters d J m)
    (ht : 1 ≤ t) (hm : 2*m = t*(t-1)) (i j : Int)
    (hB : InBenzel (d+3*J) (2*d+3*J) i j)
    (hx : t ≤ i-j) (hy : i+2*j-1 ≤ i-j) (hz : 1-2*i-j ≤ i-j) :
    Sector d J m (i,j) ∨ Sector d J m (rho (rho (i,j))) := by
  have hi : 0 < i := by omega
  have hix : i ≤ i-j := by omega
  have hxx : 0 ≤ i-j-1 := by omega
  have htri := tri2_mono (show 0 ≤ t-1 by omega) (show t-1 ≤ i-j-1 by omega)
  have hbound : 2*(m+i) ≤ tri2 (i-j) := by
    dsimp [tri2] at *; nlinarith
  have hH := height_le_of_bound P hi (by omega : 0 ≤ i-j) hbound
  by_cases hzH : 1-2*i-j ≤ height d J m i
  · exact Or.inl ((sector_geometry P (i,j)).mpr ⟨hB, hi, hH, hzH⟩)
  · right
    have hb := height_bounds P hi
    have hiJ : i ≤ J := by
      by_contra hn
      have hh : height d J m i = d := by simp [height, hn]
      dsimp [InBenzel] at hB
      omega
    have hu := level_upper (m+i)
    have he : height d J m i = level (m+i) := by simp [height, hiJ]
    have hzpos : 0 ≤ 1-2*i-j-1 := by omega
    have htri' := tri2_mono (level_nonneg (m+i))
      (show level (m+i) ≤ 1-2*i-j-1 by omega)
    have hk : 0 < 1-i-j := by omega
    have hbound' : 2*(m+(1-i-j)) ≤ tri2 (1-2*i-j) := by
      dsimp [tri2] at *; nlinarith
    have hH' := height_le_of_bound P hk (by omega : 0 ≤ 1-2*i-j) hbound'
    apply (sector_geometry P _).mpr
    have hB' := (benzel_rotate (d+3*J) (2*d+3*J) (rho (i,j))).mpr
      ((benzel_rotate (d+3*J) (2*d+3*J) (i,j)).mpr hB)
    have hb' := height_bounds P hk
    refine ⟨hB', ?_⟩
    simp only [rho, Prod.fst, Prod.snd]
    constructor
    · exact hk
    constructor
    · convert hH' using 1 <;> ring
    · have : 1 - 2 * (1 - i - j) - i = i+2*j-1 := by ring
      omega

/-- Direct coverage: no lattice-point cardinality formula is required. -/
lemma triangular_cover {d J m t : Int} (P : Parameters d J m)
    (ht : 1 ≤ t) (hm : 2*m = t*(t-1)) (c : Int × Int)
    (hB : InBenzel (d+3*J) (2*d+3*J) c.1 c.2) :
    Core t c ∨ Sector d J m c ∨ Sector d J m (rho c) ∨ Sector d J m (rho (rho c)) := by
  by_cases hc : Core t c
  · exact Or.inl hc
  right
  rcases c with ⟨i,j⟩
  simp only [Core] at hc
  by_cases hx : i+2*j-1 ≤ i-j ∧ 1-2*i-j ≤ i-j
  · have hh := cover_largest P ht hm i j hB (by omega) hx.1 hx.2
    tauto
  · by_cases hy : 1-2*i-j ≤ i+2*j-1
    · have hB' := (benzel_rotate (d+3*J) (2*d+3*J) (i,j)).mpr hB
      have hh := cover_largest P ht hm j (1-i-j) hB' (by omega) (by omega) (by omega)
      change Sector d J m (rho (i,j)) ∨ Sector d J m (rho (rho (rho (i,j)))) at hh
      rw [rho_three] at hh
      tauto
    · have hB' := (benzel_rotate (d+3*J) (2*d+3*J) (rho (i,j))).mpr
        ((benzel_rotate (d+3*J) (2*d+3*J) (i,j)).mpr hB)
      have hh := cover_largest P ht hm (1-i-j) i (by convert hB' using 1 <;> simp [rho] <;> ring)
        (by omega) (by omega) (by omega)
      have he : (1-i-j,i) = rho (rho (i,j)) := by simp [rho] <;> ring
      rw [he] at hh
      rw [rho_three] at hh
      tauto

abbrev Tile := Kind × (Int × Int)
abbrev Assignment := (Int × Int) → Tile

def PartialTiling (R : (Int × Int) → Prop) (f : Assignment) : Prop :=
  ∀ c, R c → c ∈ cellsOf (f c).1 (f c).2 ∧
    ∀ c' ∈ cellsOf (f c).1 (f c).2, R c' ∧ f c' = f c

noncomputable def glue (R : (Int × Int) → Prop) (f g : Assignment) : Assignment :=
  by
    classical
    exact fun c => if R c then f c else g c

lemma partial_union {R S : (Int × Int) → Prop} {f g : Assignment}
    (hf : PartialTiling R f) (hg : PartialTiling S g)
    (hd : ∀ c, R c → ¬ S c) :
    PartialTiling (fun c => R c ∨ S c) (glue R f g) := by
  classical
  intro c hc
  by_cases hR : R c
  · obtain ⟨hcT, hT⟩ := hf c hR
    simp only [glue, ite_eq_left hR]
    refine ⟨hcT, ?_⟩
    intro c' hc'
    obtain ⟨hR', he⟩ := hT c' hc'
    exact ⟨Or.inl hR', by simpa [hR'] using he⟩
  · obtain ⟨hcT, hT⟩ := hg c (hc.resolve_left hR)
    simp only [glue, ite_eq_right hR]
    refine ⟨hcT, ?_⟩
    intro c' hc'
    obtain ⟨hS', he⟩ := hT c' hc'
    have hR' : ¬ R c' := fun h => hd c' h hS'
    exact ⟨Or.inr hS', by simpa [hR'] using he⟩

/-- Rotate a tile, renormalizing the anchor for the two reversed bone directions. -/
def rotateTile : Tile → Tile
  | (.b0, (i,j)) => (.b1, (j-2,1-i-j))
  | (.b1, (i,j)) => (.b2, (j,1-i-j-2))
  | (.b2, (i,j)) => (.b0, (j,1-i-j))
  | (.stone, (i,j)) => (.stone, (j,1-i-j-1))

lemma rotateTile_mem (T : Tile) (c : Int × Int) :
    rho c ∈ cellsOf (rotateTile T).1 (rotateTile T).2 ↔ c ∈ cellsOf T.1 T.2 := by
  rcases T with ⟨k,i,j⟩
  rcases c with ⟨x,y⟩
  cases k <;> simp [rotateTile, rho, cellsOf, Prod.mk.injEq] <;> omega

def rotateAssignment (f : Assignment) : Assignment := fun c =>
  rotateTile (rotateTile (f (rho c)))

lemma partial_rotate {R : (Int × Int) → Prop} {f : Assignment}
    (hf : PartialTiling R f) :
    PartialTiling (fun c => R (rho c)) (rotateAssignment f) := by
  intro c hc
  obtain ⟨hcT, hT⟩ := hf (rho c) hc
  have hmem : ∀ c', c' ∈ cellsOf (rotateAssignment f c).1 (rotateAssignment f c).2 ↔
      rho c' ∈ cellsOf (f (rho c)).1 (f (rho c)).2 := by
    intro c'
    have h1 := rotateTile_mem (rotateTile (f (rho c))) (rho (rho c'))
    have h2 := rotateTile_mem (f (rho c)) (rho c')
    rw [rho_three] at h1
    exact h1.trans h2
  refine ⟨(hmem c).mpr hcT, ?_⟩
  intro c' hc'
  obtain ⟨hR', he⟩ := hT (rho c') ((hmem c').mp hc')
  exact ⟨hR', by simp only [rotateAssignment, he]⟩

/-- Anchor the bone at the multiple of three measured from the row's lower end. -/
noncomputable def sectorAssignment (d J m : Int) : Assignment := fun c =>
  (.b2, (c.1, lower d J m c.1 + 3*((c.2-lower d J m c.1)/3)))

lemma interval_anchor (L U j : Int) (N : Int) (hlen : U+1 = L+3*N)
    (hj : L ≤ j ∧ j ≤ U) :
    let A := L+3*((j-L)/3)
    (j = A ∨ j = A+1 ∨ j = A+2) ∧
    ∀ j', (j'=A ∨ j'=A+1 ∨ j'=A+2) →
      (L ≤ j' ∧ j' ≤ U) ∧ L+3*((j'-L)/3)=A := by
  dsimp
  constructor
  · omega
  · intro j' hj'
    constructor <;> omega

lemma sector_partial {d J m : Int} (P : Parameters d J m) :
    PartialTiling (Sector d J m) (sectorAssignment d J m) := by
  intro c hc
  rcases c with ⟨i,j⟩
  obtain ⟨hi, hi', hL, hU⟩ := hc
  have ha := interval_anchor (lower d J m i) (upper d J m i) j (width d J i)
    (interval_length P hi hi') ⟨hL,hU⟩
  constructor
  · simpa [sectorAssignment, cellsOf] using ha.1
  · rintro ⟨i',j'⟩ hmem
    simp only [sectorAssignment, cellsOf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    have hi_eq : i'=i := by tauto
    subst i'
    have hj' : j' = lower d J m i + 3*((j-lower d J m i)/3) ∨
        j' = lower d J m i + 3*((j-lower d J m i)/3)+1 ∨
        j' = lower d J m i + 3*((j-lower d J m i)/3)+2 := by tauto
    obtain ⟨hLU, he⟩ := ha.2 j' hj'
    exact ⟨⟨hi,hi',hLU.1,hLU.2⟩, by simp only [sectorAssignment, he]⟩

/-- The residue of i-j chooses which corner of its right stone a cell occupies. -/
def stoneAssignment (t : Int) : Assignment := fun c =>
  if (c.1-c.2-(t-2)) % 3 = 0 then (.stone, c)
  else if (c.1-c.2-(t-2)) % 3 = 1 then (.stone, (c.1-1,c.2))
  else (.stone, (c.1,c.2-1))

lemma stone_partial (t : Int) : PartialTiling (Core t) (stoneAssignment t) := by
  intro c hc
  rcases c with ⟨i,j⟩
  dsimp [Core] at hc
  simp only [stoneAssignment, Prod.fst, Prod.snd]
  split_ifs with h0 h1
  all_goals constructor
  all_goals try (solve | simp [cellsOf])
  all_goals
    rintro ⟨x,y⟩ hmem
    simp only [cellsOf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with hmem | hmem | hmem
    all_goals
      rcases hmem with ⟨rfl,rfl⟩
      simp only [Prod.fst, Prod.snd] at *
      constructor
      · dsimp [Core]; omega
      · split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

/-- Union of the three disjoint rotated bone sectors. -/
noncomputable def Outer (d J m : Int) (c : Int × Int) : Prop :=
  Sector d J m c ∨ Sector d J m (rho c) ∨ Sector d J m (rho (rho c))

noncomputable def outerAssignment (d J m : Int) : Assignment :=
  glue (Sector d J m) (sectorAssignment d J m)
    (glue (fun c => Sector d J m (rho c)) (rotateAssignment (sectorAssignment d J m))
      (rotateAssignment (rotateAssignment (sectorAssignment d J m))))

lemma outer_partial {d J m : Int} (P : Parameters d J m) :
    PartialTiling (Outer d J m) (outerAssignment d J m) := by
  apply partial_union (sector_partial P)
    (partial_union (partial_rotate (sector_partial P))
      (partial_rotate (partial_rotate (sector_partial P))) ?_) ?_
  · intro c h1 h2
    exact sector_disjoint P (rho c) h1 h2
  · intro c h0 h12
    rcases h12 with h1 | h2
    · exact sector_disjoint P c h0 h1
    · have hh := sector_disjoint P (rho (rho c)) h2
      rw [rho_three] at hh
      exact hh h0

lemma outer_contained {d J m : Int} (P : Parameters d J m) (c : Int × Int)
    (hc : Outer d J m c) : InBenzel (d+3*J) (2*d+3*J) c.1 c.2 := by
  rcases hc with h0 | h1 | h2
  · exact ((sector_geometry P c).mp h0).1
  · exact (benzel_rotate _ _ c).mp ((sector_geometry P (rho c)).mp h1).1
  · exact (benzel_rotate _ _ c).mp ((benzel_rotate _ _ (rho c)).mp
      ((sector_geometry P (rho (rho c))).mp h2).1)

/-- Reusable outer-sector extension, for every admissible residual stone count m.
The hypotheses specify precisely what remains for the core: it lies in the
benzel, is disjoint from all three sectors, and covers their complement.
Any partial tiling of that core extends using the explicit bone anchors. -/
theorem outer_extension {d J m : Int} (P : Parameters d J m)
    (R : (Int × Int) → Prop) (g : Assignment)
    (hinside : ∀ c, R c → InBenzel (d+3*J) (2*d+3*J) c.1 c.2)
    (hdisjoint : ∀ c, R c → ¬ Outer d J m c)
    (hcover : ∀ c, InBenzel (d+3*J) (2*d+3*J) c.1 c.2 → Outer d J m c ∨ R c)
    (hcore : PartialTiling R g) :
    IsTiling103 (d+3*J) (2*d+3*J) (glue (Outer d J m) (outerAssignment d J m) g) := by
  have hp := partial_union (outer_partial P) hcore
    (fun c ho hr => hdisjoint c hr ho)
  intro c hc
  obtain ⟨hmem, htile⟩ := hp c (hcover c hc)
  refine ⟨hmem, ?_⟩
  intro c' hc'
  obtain ⟨hregion, he⟩ := htile c' hc'
  refine ⟨?_, he⟩
  exact hregion.elim (outer_contained P c') (hinside c')

lemma triangular_outer_disjoint {d J m t : Int} (P : Parameters d J m)
    (ht : 1 ≤ t) (htd : t ≤ d) (hm : 2*m = t*(t-1)) :
    ∀ c, Core t c → ¬ Outer d J m c := by
  intro c hc ho
  rcases ho with h0 | h1 | h2
  · exact core_sector_disjoint P ht htd hm c hc h0
  · exact core_sector_disjoint P ht htd hm (rho c) ((core_rotate t c).mpr hc) h1
  · exact core_sector_disjoint P ht htd hm (rho (rho c))
      ((core_rotate t (rho c)).mpr ((core_rotate t c).mpr hc)) h2

/-- The actual assignment: outer bones in the three orientations, then central stones. -/
noncomputable def triangularAssignment (d J m t : Int) : Assignment :=
  glue (Outer d J m) (outerAssignment d J m) (stoneAssignment t)

theorem tiling_triangular_int {d J m t : Int} (P : Parameters d J m)
    (ht : 1 ≤ t) (htd : t ≤ d) (hm : 2*m = t*(t-1)) :
    IsTiling103 (d+3*J) (2*d+3*J) (triangularAssignment d J m t) := by
  apply outer_extension P (Core t) (stoneAssignment t)
  · exact fun _ hc => core_contained P htd hc
  · exact triangular_outer_disjoint P ht htd hm
  · intro c hc
    have hh := triangular_cover P ht hm c hc
    change Outer d J m c ∨ Core t c
    exact hh.elim Or.inr Or.inl
  · exact stone_partial t

lemma twice_triangular_nat (n : Nat) (hn : 1 ≤ n) :
    2 * ((n*(n-1)/2 : Nat) : Int) = (n : Int)*((n : Int)-1) := by
  have he : 2 * (n*(n-1)/2) = n*(n-1) := Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one n)
  have hn' : ((n-1 : Nat) : Int) = (n : Int)-1 := by omega
  have hh : (2 : Int) * ((n*(n-1)/2 : Nat) : Int) = (n : Int)*((n-1 : Nat) : Int) := by
    exact_mod_cast he
  simpa only [hn'] using hh

/-- For every triangular residual stone count, the explicit staircase and central
stone construction tiles the entire benzel. This includes J=0 and t=1. -/
theorem tiling_triangular (d t : Nat) (h1 : 1 ≤ t) (h2 : t ≤ d)
    (J : Nat) (hJ : J + t*(t-1)/2 = d*(d-1)/2) :
    ∃ f, IsTiling103 (d + 3*J) (2*d + 3*J) f := by
  have hd : 1 ≤ d := by omega
  have htI : (1 : Int) ≤ t := by exact_mod_cast h1
  have htdI : (t : Int) ≤ d := by exact_mod_cast h2
  have hm := twice_triangular_nat t h1
  have hdtri := twice_triangular_nat d hd
  have hjI : (J : Int) + ((t*(t-1)/2 : Nat) : Int) = ((d*(d-1)/2 : Nat) : Int) := by
    exact_mod_cast hJ
  have P : Parameters (d : Int) (J : Int) ((t*(t-1)/2 : Nat) : Int) :=
    ⟨by exact_mod_cast hd, by positivity, by positivity, by omega⟩
  exact ⟨triangularAssignment d J (t*(t-1)/2 : Nat) t, tiling_triangular_int P htI htdI hm⟩


lemma cover_largest_le {d J m t : Int} (P : Parameters d J m)
    (ht : 1 ≤ t) (hm : 2*m ≤ t*(t-1)) (i j : Int)
    (hB : InBenzel (d+3*J) (2*d+3*J) i j)
    (hx : t ≤ i-j) (hy : i+2*j-1 ≤ i-j) (hz : 1-2*i-j ≤ i-j) :
    Sector d J m (i,j) ∨ Sector d J m (rho (rho (i,j))) := by
  have hi : 0 < i := by omega
  have hix : i ≤ i-j := by omega
  have hxx : 0 ≤ i-j-1 := by omega
  have htri := tri2_mono (show 0 ≤ t-1 by omega) (show t-1 ≤ i-j-1 by omega)
  have hbound : 2*(m+i) ≤ tri2 (i-j) := by
    dsimp [tri2] at *; nlinarith
  have hH := height_le_of_bound P hi (by omega : 0 ≤ i-j) hbound
  by_cases hzH : 1-2*i-j ≤ height d J m i
  · exact Or.inl ((sector_geometry P (i,j)).mpr ⟨hB, hi, hH, hzH⟩)
  · right
    have hb := height_bounds P hi
    have hiJ : i ≤ J := by
      by_contra hn
      have hh : height d J m i = d := by simp [height, hn]
      dsimp [InBenzel] at hB
      omega
    have hu := level_upper (m+i)
    have he : height d J m i = level (m+i) := by simp [height, hiJ]
    have hzpos : 0 ≤ 1-2*i-j-1 := by omega
    have htri' := tri2_mono (level_nonneg (m+i))
      (show level (m+i) ≤ 1-2*i-j-1 by omega)
    have hk : 0 < 1-i-j := by omega
    have hbound' : 2*(m+(1-i-j)) ≤ tri2 (1-2*i-j) := by
      dsimp [tri2] at *; nlinarith
    have hH' := height_le_of_bound P hk (by omega : 0 ≤ 1-2*i-j) hbound'
    apply (sector_geometry P _).mpr
    have hB' := (benzel_rotate (d+3*J) (2*d+3*J) (rho (i,j))).mpr
      ((benzel_rotate (d+3*J) (2*d+3*J) (i,j)).mpr hB)
    have hb' := height_bounds P hk
    refine ⟨hB', ?_⟩
    simp only [rho, Prod.fst, Prod.snd]
    constructor
    · exact hk
    constructor
    · convert hH' using 1 <;> ring
    · have : 1 - 2 * (1 - i - j) - i = i+2*j-1 := by ring
      omega

/-- Direct coverage: no lattice-point cardinality formula is required. -/
lemma bounded_cover {d J m t : Int} (P : Parameters d J m)
    (ht : 1 ≤ t) (hm : 2*m ≤ t*(t-1)) (c : Int × Int)
    (hB : InBenzel (d+3*J) (2*d+3*J) c.1 c.2) :
    Core t c ∨ Sector d J m c ∨ Sector d J m (rho c) ∨ Sector d J m (rho (rho c)) := by
  by_cases hc : Core t c
  · exact Or.inl hc
  right
  rcases c with ⟨i,j⟩
  simp only [Core] at hc
  by_cases hx : i+2*j-1 ≤ i-j ∧ 1-2*i-j ≤ i-j
  · have hh := cover_largest_le P ht hm i j hB (by omega) hx.1 hx.2
    tauto
  · by_cases hy : 1-2*i-j ≤ i+2*j-1
    · have hB' := (benzel_rotate (d+3*J) (2*d+3*J) (i,j)).mpr hB
      have hh := cover_largest_le P ht hm j (1-i-j) hB' (by omega) (by omega) (by omega)
      change Sector d J m (rho (i,j)) ∨ Sector d J m (rho (rho (rho (i,j)))) at hh
      rw [rho_three] at hh
      tauto
    · have hB' := (benzel_rotate (d+3*J) (2*d+3*J) (rho (i,j))).mpr
        ((benzel_rotate (d+3*J) (2*d+3*J) (i,j)).mpr hB)
      have hh := cover_largest_le P ht hm (1-i-j) i (by convert hB' using 1 <;> simp [rho] <;> ring)
        (by omega) (by omega) (by omega)
      have he : (1-i-j,i) = rho (rho (i,j)) := by simp [rho] <;> ring
      rw [he] at hh
      rw [rho_three] at hh
      tauto

structure PatchParameters (d J m r s : Int) : Prop extends Parameters d J m where
  r_pos : 1 ≤ r
  s_nonneg : 0 ≤ s
  s_lt : s < r
  r_lt : r < d
  residual : 2*m = r*(r+1)-2*s

lemma level_eq_of_bracket {n h : Int} (hh : 1 ≤ h)
    (hl : h*(h-1) < 2*n) (hu : 2*n ≤ h*(h+1)) : level n = h := by
  have ha := level_min n h (by omega) hu
  have hb := level_upper n
  have hc := level_nonneg n
  by_contra hn
  have he := tri2_mono hc (show level n ≤ h-1 by omega)
  dsimp [tri2] at *
  nlinarith

lemma height_min {d J m i : Int} (P : Parameters d J m) (hi : 0 < i) :
    height d J m i = min d (level (m+i)) := by
  by_cases hij : i ≤ J
  · have hb := (height_bounds P hi).2.1
    simp only [height, if_pos hij] at hb ⊢
    omega
  · have hh : d ≤ level (m+i) := by
      have hu := level_upper (m+i)
      have hn := level_nonneg (m+i)
      by_contra h
      have hh := tri2_mono hn (show level (m+i) ≤ d-1 by omega)
      have := P.balance
      dsimp [tri2] at *
      nlinarith
    simp only [height, if_neg hij]
    omega

lemma height_small {d J m r s i : Int} (Q : PatchParameters d J m r s)
    (hi : 0 < i) (hi' : i ≤ 2*r+1) :
    height d J m i =
      if i ≤ s then r else if i ≤ r+s+1 then r+1 else min d (r+2) := by
  rw [height_min Q.toParameters hi]
  have hr := Q.r_pos
  have hs := Q.s_nonneg
  have hsr := Q.s_lt
  have hrd := Q.r_lt
  have hm := Q.residual
  split_ifs with h1 h2
  · have he : level (m+i) = r := by
      apply level_eq_of_bracket hr <;> nlinarith
    rw [he]; omega
  · have he : level (m+i) = r+1 := by
      apply level_eq_of_bracket (by omega) <;> nlinarith
    rw [he]; omega
  · have he : level (m+i) = r+2 := by
      apply level_eq_of_bracket (by omega) <;> nlinarith
    rw [he]

lemma patch_parameter_bounds {d J m r s : Int} (Q : PatchParameters d J m r s) :
    (d = r+1 → J = s) ∧ (r+2 ≤ d → r+1+s ≤ J) := by
  have h := Q.balance
  have hm := Q.residual
  have hr := Q.r_pos
  have hs := Q.s_nonneg
  constructor
  · intro hd; subst d; nlinarith
  · intro hd
    have : 0 ≤ (d-r-2)*(d+r+1) := mul_nonneg (by omega) (by omega)
    nlinarith

noncomputable def Retained (d J m r : Int) (c : Int × Int) : Prop :=
  (Sector d J m c ∧ r < c.1) ∨ Sector d J m (rho c) ∨ Sector d J m (rho (rho c))

def PatchRegion (d r s : Int) (c : Int × Int) : Prop :=
  let x := c.1; let y := c.2
  1-r ≤ x ∧ x ≤ r ∧
  ((x ≤ 0 ∧ x ≤ s-r ∧ 2-r-2*x ≤ y) ∨
   (x ≤ 0 ∧ s-r < x ∧ 1-r-2*x ≤ y) ∨
   (0 < x ∧ x ≤ s ∧ 1-r-2*x ≤ y) ∨
   (0 < x ∧ s < x ∧ -r-2*x ≤ y)) ∧
  ((x < r-2*s ∧ 2*y ≤ r+1-x) ∨ (r-2*s ≤ x ∧ 2*y ≤ r-x)) ∧
  (d = r+1 → s < x → x-r-3*s ≤ y)

lemma complement_bounds {d J m r s : Int} (Q : PatchParameters d J m r s)
    (x y : Int) (hB : InBenzel (d+3*J) (2*d+3*J) x y)
    (hn : ¬ Retained d J m r (x,y)) :
    1-r ≤ x ∧ x ≤ r ∧ y ≤ r ∧ 1-x-y ≤ 2*r+1 := by
  have hr := Q.r_pos
  have hs := Q.s_nonneg
  have hsr := Q.s_lt
  have hh := bounded_cover Q.toParameters (t := r+1) (by omega)
    (by have := Q.residual; nlinarith) (x,y) hB
  simp only [Retained, Prod.fst] at hn
  rcases hh with hc | hc | hc | hc
  · dsimp [Core] at hc; omega
  · have hx : x ≤ r := by
      by_contra hx
      exact hn (Or.inl ⟨hc, by omega⟩)
    obtain ⟨_, hx0, h1, h2⟩ := (sector_geometry Q.toParameters (x,y)).mp hc
    have he := height_small Q hx0 (by omega : x ≤ 2*r+1)
    simp only [Prod.fst, Prod.snd] at *
    split_ifs at he <;> omega
  · exact False.elim (hn (Or.inr (Or.inl hc)))
  · exact False.elim (hn (Or.inr (Or.inr hc)))

lemma height_small_cases {d J m r s : Int} (Q : PatchParameters d J m r s)
    (i : Int) (hi : i ≤ 2*r+1) :
    i ≤ 0 ∨
    (i ≤ s ∧ height d J m i = r) ∨
    (s < i ∧ i ≤ r+s+1 ∧ height d J m i = r+1) ∨
    (r+s+1 < i ∧ height d J m i = min d (r+2)) := by
  by_cases hp : 0 < i
  · have he := height_small Q hp hi
    split_ifs at he <;> omega
  · omega

lemma patch_contained {d J m r s : Int} (Q : PatchParameters d J m r s)
    (x y : Int) (hp : PatchRegion d r s (x,y)) :
    InBenzel (d+3*J) (2*d+3*J) x y := by
  have hr := Q.r_pos
  have hs := Q.s_nonneg
  have hsr := Q.s_lt
  have hd := Q.r_lt
  have hJ := patch_parameter_bounds Q
  dsimp [PatchRegion, InBenzel] at *
  omega

lemma patch_complement {d J m r s : Int} (Q : PatchParameters d J m r s)
    (x y : Int) (hB : InBenzel (d+3*J) (2*d+3*J) x y) :
    PatchRegion d r s (x,y) ↔ ¬ Retained d J m r (x,y) := by
  have hr := Q.r_pos
  have hs := Q.s_nonneg
  have hsr := Q.s_lt
  have hd := Q.r_lt
  have hJ := patch_parameter_bounds Q
  have hB1 := (benzel_rotate _ _ (x,y)).mpr hB
  have hB2 := (benzel_rotate _ _ (rho (x,y))).mpr hB1
  have hS1 := sector_geometry Q.toParameters (rho (x,y))
  have hS2 := sector_geometry Q.toParameters (rho (rho (x,y)))
  simp only [hB1, hB2, true_and] at hS1 hS2
  simp only [rho, Prod.fst, Prod.snd] at hS1 hS2
  constructor
  · intro hp
    have hb : y ≤ 2*r+1 ∧ 1-x-y ≤ 2*r+1 := by
      dsimp [PatchRegion] at hp; omega
    have hy := height_small_cases Q y hb.1
    have hk := height_small_cases Q (1-x-y) hb.2
    simp only [Retained, rho, Prod.fst, Prod.snd, hS1, hS2]
    dsimp [PatchRegion] at hp
    omega
  · intro hn
    have hb := complement_bounds Q x y hB hn
    have hy := height_small_cases Q y (by omega : y ≤ 2*r+1)
    have hk := height_small_cases Q (1-x-y) hb.2.2.2
    simp only [Retained, rho, Prod.fst, Prod.snd, hS1, hS2] at hn
    dsimp [PatchRegion]
    dsimp [InBenzel] at hB
    omega

inductive PatchKind | diag | big | small | low | high

def patchIndex (d r s : Int) : PatchKind → Int → Int → Prop
  | .diag, u, v => 0 ≤ u ∧ u < s ∧ 0 ≤ v ∧ v < r-s
  | .big, u, v => 0 ≤ v ∧ v < r-s ∧ v ≤ u ∧ u < r
  | .small, u, v => 0 ≤ v ∧ v ≤ u ∧ u < s-1
  | .low, x, h => r+2 ≤ d ∧ s < x ∧ x ≤ r ∧ 0 ≤ h ∧ h < x-s
  | .high, x, h => r-s < x ∧ x ≤ r ∧ 0 ≤ h ∧ h < x-r+s

def patchTile (r s : Int) : PatchKind → Int → Int → Tile
  | .diag, u, v => (.b0, (1-r+u+2*v, r-2*u-v))
  | .big, u, v => (.stone, (s-r+1+u+v, r-2*s-1-2*u+v))
  | .small, u, v => (.stone, (r-2*s+2+u+v, s-2-2*u+v))
  | .low, x, h => (.b2, (x, -r-2*x+3*h))
  | .high, x, h => (.b2, (x, 2*r-3*s+1-2*x+3*h))

def PatchTile (d r s : Int) (T : Tile) : Prop :=
  ∃ k u v, patchIndex d r s k u v ∧ T = patchTile r s k u v

lemma patch_tile_inside {d r s : Int} (hr : 1 ≤ r) (hs : 0 ≤ s)
    (hsr : s < r) (hd : r < d) {T : Tile} (hT : PatchTile d r s T)
    {c : Int × Int} (hc : c ∈ cellsOf T.1 T.2) : PatchRegion d r s c := by
  obtain ⟨k,u,v,hi,rfl⟩ := hT
  rcases c with ⟨x,y⟩
  cases k <;>
    simp only [patchIndex, patchTile, cellsOf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hi hc <;>
    dsimp [PatchRegion] <;> omega

lemma patch_tile_unique {d r s : Int} (hr : 1 ≤ r) (hs : 0 ≤ s)
    (hsr : s < r) {T U : Tile} (hT : PatchTile d r s T) (hU : PatchTile d r s U)
    {c : Int × Int} (hcT : c ∈ cellsOf T.1 T.2) (hcU : c ∈ cellsOf U.1 U.2) : T = U := by
  obtain ⟨k,u,v,hi,rfl⟩ := hT
  obtain ⟨l,a,b,hj,rfl⟩ := hU
  rcases c with ⟨x,y⟩
  cases k <;> cases l <;>
    simp [patchIndex, patchTile, cellsOf, Prod.mk.injEq] at hi hj hcT hcU ⊢ <;> omega

namespace KimLocal
def region (r s i j : Int) : Prop :=
  1-r ≤ i ∧ i ≤ r ∧
  ((i ≤ 0 ∧ i ≤ s-r ∧ 2-r-2*i ≤ j) ∨
   (i ≤ 0 ∧ s-r < i ∧ 1-r-2*i ≤ j) ∨
   (0 < i ∧ i ≤ s ∧ 1-r-2*i ≤ j) ∨
   (0 < i ∧ s < i ∧ -r-2*i ≤ j)) ∧
  ((i < r-2*s ∧ 2*j ≤ r+1-i) ∨ (r-2*s ≤ i ∧ 2*j ≤ r-i))

def diag (r s u v : Int) : Prop := 0 ≤ u ∧ u < s ∧ 0 ≤ v ∧ v < r-s
def big (r s u v : Int) : Prop := 0 ≤ v ∧ v < r-s ∧ v ≤ u ∧ u < r
def small (s u v : Int) : Prop := 0 ≤ v ∧ v ≤ u ∧ u < s-1
def low (r s i j : Int) : Prop := s < i ∧ i ≤ r ∧ -r-2*i ≤ j ∧ j ≤ i-r-3*s-1
def high (r s i j : Int) : Prop := r-s < i ∧ i ≤ r ∧ 2*r-3*s+1-2*i ≤ j ∧ j ≤ i-r

/- Set i-j-r = 3q+e. These are the inverse tile coordinates in the three
   residue classes. The families in each disjunction are pairwise disjoint. -/
theorem cover0 (r s i q : Int) (hr : 1 ≤ r) (hs : 0 ≤ s) (hsr : s < r) :
    region r s i (i-r-3*q) ↔
    diag r s (r-i+2*q) (i-q-1) ∨
    big r s (q+r-s-1) (i-q-1) ∨
    small s (q+s-1) (i-r-q+s-1) ∨
    low r s i (i-r-3*q) ∨ high r s i (i-r-3*q) := by
  unfold region diag big small low high
  omega

theorem cover1 (r s i q : Int) (hr : 1 ≤ r) (hs : 0 ≤ s) (hsr : s < r) :
    region r s i (i-r-3*q-1) ↔
    diag r s (r-i+2*q+1) (i-q-1) ∨
    big r s (q+r-s) (i-q-1) ∨
    small s (q+s-1) (i-r-q+s-1) ∨
    low r s i (i-r-3*q-1) ∨ high r s i (i-r-3*q-1) := by
  unfold region diag big small low high
  omega

theorem cover2 (r s i q : Int) (hr : 1 ≤ r) (hs : 0 ≤ s) (hsr : s < r) :
    region r s i (i-r-3*q-2) ↔
    diag r s (r-i+2*q+1) (i-q-2) ∨
    big r s (q+r-s) (i-q-1) ∨
    small s (q+s-1) (i-r-q+s-2) ∨
    low r s i (i-r-3*q-2) ∨ high r s i (i-r-3*q-2) := by
  unfold region diag big small low high
  omega



end KimLocal

lemma patch_cover0 {d r s : Int} (hr : 1 ≤ r) (hs : 0 ≤ s)
    (hsr : s < r) (hd : r < d) (x q : Int)
    (hp : PatchRegion d r s (x,(x-r-3*q-0))) :
    ∃ T, PatchTile d r s T ∧ (x,(x-r-3*q-0)) ∈ cellsOf T.1 T.2 := by
  have hg : KimLocal.region r s x (x-r-3*q-0) := by
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hc := (KimLocal.cover0 r s x q hr hs hsr).mp (by simpa using hg)
  rcases hc with h | h | h | h | h
  · refine ⟨patchTile r s .diag (r-x+2*q+0) (x-q-1), ⟨.diag, r-x+2*q+0, x-q-1, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.diag, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega
  · refine ⟨patchTile r s .big (q+r-s-1) (x-q-1), ⟨.big, q+r-s-1, x-q-1, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.big, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega
  · refine ⟨patchTile r s .small (q+s-1) (x-r-q+s-1), ⟨.small, q+s-1, x-r-q+s-1, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.small, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega
  · refine ⟨patchTile r s .low (x) (((x-r-3*q-0)+r+2*x)/3), ⟨.low, x, ((x-r-3*q-0)+r+2*x)/3, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.low, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega
  · refine ⟨patchTile r s .high (x) (((x-r-3*q-0)-(2*r-3*s+1-2*x))/3), ⟨.high, x, ((x-r-3*q-0)-(2*r-3*s+1-2*x))/3, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.high, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega

lemma patch_cover1 {d r s : Int} (hr : 1 ≤ r) (hs : 0 ≤ s)
    (hsr : s < r) (hd : r < d) (x q : Int)
    (hp : PatchRegion d r s (x,(x-r-3*q-1))) :
    ∃ T, PatchTile d r s T ∧ (x,(x-r-3*q-1)) ∈ cellsOf T.1 T.2 := by
  have hg : KimLocal.region r s x (x-r-3*q-1) := by
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hc := (KimLocal.cover1 r s x q hr hs hsr).mp (by simpa using hg)
  rcases hc with h | h | h | h | h
  · refine ⟨patchTile r s .diag (r-x+2*q+1) (x-q-1), ⟨.diag, r-x+2*q+1, x-q-1, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.diag, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega
  · refine ⟨patchTile r s .big (q+r-s-0) (x-q-1), ⟨.big, q+r-s-0, x-q-1, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.big, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega
  · refine ⟨patchTile r s .small (q+s-1) (x-r-q+s-1), ⟨.small, q+s-1, x-r-q+s-1, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.small, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega
  · refine ⟨patchTile r s .low (x) (((x-r-3*q-1)+r+2*x)/3), ⟨.low, x, ((x-r-3*q-1)+r+2*x)/3, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.low, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega
  · refine ⟨patchTile r s .high (x) (((x-r-3*q-1)-(2*r-3*s+1-2*x))/3), ⟨.high, x, ((x-r-3*q-1)-(2*r-3*s+1-2*x))/3, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.high, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega

lemma patch_cover2 {d r s : Int} (hr : 1 ≤ r) (hs : 0 ≤ s)
    (hsr : s < r) (hd : r < d) (x q : Int)
    (hp : PatchRegion d r s (x,(x-r-3*q-2))) :
    ∃ T, PatchTile d r s T ∧ (x,(x-r-3*q-2)) ∈ cellsOf T.1 T.2 := by
  have hg : KimLocal.region r s x (x-r-3*q-2) := by
    exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  have hc := (KimLocal.cover2 r s x q hr hs hsr).mp (by simpa using hg)
  rcases hc with h | h | h | h | h
  · refine ⟨patchTile r s .diag (r-x+2*q+1) (x-q-2), ⟨.diag, r-x+2*q+1, x-q-2, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.diag, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega
  · refine ⟨patchTile r s .big (q+r-s-0) (x-q-1), ⟨.big, q+r-s-0, x-q-1, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.big, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega
  · refine ⟨patchTile r s .small (q+s-1) (x-r-q+s-2), ⟨.small, q+s-1, x-r-q+s-2, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.small, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega
  · refine ⟨patchTile r s .low (x) (((x-r-3*q-2)+r+2*x)/3), ⟨.low, x, ((x-r-3*q-2)+r+2*x)/3, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.low, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega
  · refine ⟨patchTile r s .high (x) (((x-r-3*q-2)-(2*r-3*s+1-2*x))/3), ⟨.high, x, ((x-r-3*q-2)-(2*r-3*s+1-2*x))/3, ?_, rfl⟩, ?_⟩
    · dsimp [patchIndex, KimLocal.high, PatchRegion] at *
      omega
    · simp [patchTile, cellsOf, Prod.mk.injEq]
      omega

lemma patch_cover {d r s : Int} (hr : 1 ≤ r) (hs : 0 ≤ s)
    (hsr : s < r) (hd : r < d) (c : Int × Int) (hp : PatchRegion d r s c) :
    ∃ T, PatchTile d r s T ∧ c ∈ cellsOf T.1 T.2 := by
  rcases c with ⟨x,y⟩
  generalize hq : (x-y-r)/3 = q
  have he : x-y-r = 3*q ∨ x-y-r = 3*q+1 ∨ x-y-r = 3*q+2 := by
    omega
  rcases he with he | he | he
  · have hy : y = x-r-3*q-0 := by omega
    subst y
    exact patch_cover0 hr hs hsr hd x q hp
  · have hy : y = x-r-3*q-1 := by omega
    subst y
    exact patch_cover1 hr hs hsr hd x q hp
  · have hy : y = x-r-3*q-2 := by omega
    subst y
    exact patch_cover2 hr hs hsr hd x q hp

/-- Select the unique tile supplied by the explicit five-family formula.
Existence is proved by the three inverse-coordinate cases, and uniqueness
by integer arithmetic; this choice performs no tiling search. -/
noncomputable def patchAssignment (d r s : Int) : Assignment := by
  classical
  exact fun c => if h : ∃ T, PatchTile d r s T ∧ c ∈ cellsOf T.1 T.2
    then Classical.choose h else (.stone, c)

lemma patch_assignment_spec {d r s : Int} {c : Int × Int}
    (h : ∃ T, PatchTile d r s T ∧ c ∈ cellsOf T.1 T.2) :
    PatchTile d r s (patchAssignment d r s c) ∧
      c ∈ cellsOf (patchAssignment d r s c).1 (patchAssignment d r s c).2 := by
  classical
  simpa only [patchAssignment, dif_pos h] using Classical.choose_spec h

lemma patch_partial {d r s : Int} (hr : 1 ≤ r) (hs : 0 ≤ s)
    (hsr : s < r) (hd : r < d) :
    PartialTiling (PatchRegion d r s) (patchAssignment d r s) := by
  intro c hc
  obtain ⟨hT,hmem⟩ := patch_assignment_spec (patch_cover hr hs hsr hd c hc)
  refine ⟨hmem, ?_⟩
  intro c' hc'
  have hp := patch_tile_inside hr hs hsr hd hT hc'
  obtain ⟨hU,hmemU⟩ := patch_assignment_spec (patch_cover hr hs hsr hd c' hp)
  exact ⟨hp, patch_tile_unique hr hs hsr hU hT hmemU hc'⟩

lemma cut_sector_partial {d J m r : Int} (P : Parameters d J m) :
    PartialTiling (fun c => Sector d J m c ∧ r < c.1) (sectorAssignment d J m) := by
  intro c hc
  obtain ⟨hmem,ht⟩ := sector_partial P c hc.1
  refine ⟨hmem, ?_⟩
  intro c' hc'
  obtain ⟨hS,he⟩ := ht c' hc'
  have hfirst : c'.1 = c.1 := by
    rcases c with ⟨x,y⟩
    rcases c' with ⟨x',y'⟩
    simp only [sectorAssignment, cellsOf, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hc'
    dsimp; tauto
  exact ⟨⟨hS, by rw [hfirst]; exact hc.2⟩,he⟩

noncomputable def retainedAssignment (d J m r : Int) : Assignment :=
  glue (fun c => Sector d J m c ∧ r < c.1) (sectorAssignment d J m)
    (glue (fun c => Sector d J m (rho c)) (rotateAssignment (sectorAssignment d J m))
      (rotateAssignment (rotateAssignment (sectorAssignment d J m))))

lemma retained_partial {d J m r : Int} (P : Parameters d J m) :
    PartialTiling (Retained d J m r) (retainedAssignment d J m r) := by
  apply partial_union (cut_sector_partial P)
    (partial_union (partial_rotate (sector_partial P))
      (partial_rotate (partial_rotate (sector_partial P))) ?_) ?_
  · intro c h1 h2
    exact sector_disjoint P (rho c) h1 h2
  · intro c h0 h12
    rcases h12 with h1 | h2
    · exact sector_disjoint P c h0.1 h1
    · have hh := sector_disjoint P (rho (rho c)) h2
      rw [rho_three] at hh
      exact hh h0.1

lemma retained_contained {d J m r : Int} (P : Parameters d J m)
    (c : Int × Int) (hc : Retained d J m r c) :
    InBenzel (d+3*J) (2*d+3*J) c.1 c.2 := by
  apply outer_contained P c
  rcases hc with hc | hc | hc
  · exact Or.inl hc.1
  · exact Or.inr (Or.inl hc)
  · exact Or.inr (Or.inr hc)

noncomputable def kimAssignment (d J m r s : Int) : Assignment :=
  glue (Retained d J m r) (retainedAssignment d J m r) (patchAssignment d r s)

theorem tiling_kim_int {d J m r s : Int} (Q : PatchParameters d J m r s) :
    IsTiling103 (d+3*J) (2*d+3*J) (kimAssignment d J m r s) := by
  have hdis : ∀ c, Retained d J m r c → ¬ PatchRegion d r s c := by
    rintro ⟨x,y⟩ ht hp
    exact (patch_complement Q x y (patch_contained Q x y hp)).mp hp ht
  have hpart := partial_union (retained_partial Q.toParameters)
    (patch_partial Q.r_pos Q.s_nonneg Q.s_lt Q.r_lt) hdis
  intro c hc
  have hcover : Retained d J m r c ∨ PatchRegion d r s c := by
    by_cases h : Retained d J m r c
    · exact Or.inl h
    · exact Or.inr ((patch_complement Q c.1 c.2 hc).mpr h)
  obtain ⟨hm,ht⟩ := hpart c hcover
  refine ⟨hm, ?_⟩
  intro c' hc'
  obtain ⟨hreg,he⟩ := ht c' hc'
  refine ⟨?_,he⟩
  exact hreg.elim (retained_contained Q.toParameters c') (patch_contained Q c'.1 c'.2)

lemma patch_parameters_exist {d J m : Int} (P : Parameters d J m) (hm : 0 < m) :
    ∃ r s, PatchParameters d J m r s := by
  let r := level m
  have hr : 1 ≤ r := level_pos m hm
  have hu := level_upper m
  have hl := level_lower m hm
  have hrd : r ≤ d-1 := by
    apply level_min m (d-1) (by have := P.d_pos; omega)
    have := P.balance
    have := P.J_nonneg
    dsimp [tri2]; nlinarith
  let n := r.toNat+1
  have hn : (n : Int) = r+1 := by
    simp only [n, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (by omega : 0 ≤ r)]
  have ht := twice_triangular_nat n (by dsimp [n]; omega)
  rw [hn] at ht
  let s : Int := ((n*(n-1)/2 : Nat) : Int)-m
  have he : 2*m = r*(r+1)-2*s := by
    change 2*m = r*(r+1)-2*(((n*(n-1)/2 : Nat) : Int)-m)
    nlinarith only [ht]
  have hs : 0 ≤ s := by dsimp [tri2] at hu; change 2*m ≤ r*(r+1) at hu; omega
  have hsr : s < r := by
    change (r-1)*((r-1)+1) < 2*m at hl
    nlinarith
  exact ⟨r,s,⟨P,hr,hs,hsr,by omega,he⟩⟩

end Benzel

open Benzel

/-- Uniform type-103 tilings throughout the reduced family, including J=0. -/
theorem problem7_reduced (d J : Nat) (hd : 3 ≤ d) (hJ : J + 1 ≤ d*(d-1)/2) :
    ∃ f, IsTiling103 (d + 3*J) (2*d + 3*J) f := by
  let m : Int := ((d*(d-1)/2 : Nat) : Int) - J
  have hm : 0 < m := by dsimp [m]; omega
  have hb := twice_triangular_nat d (by omega)
  have P : Parameters (d : Int) (J : Int) m :=
    ⟨by omega, by positivity, by omega, by
      change 2*(((d*(d-1)/2 : Nat) : Int) - (J : Int) + J) = (d : Int)*((d : Int)-1)
      nlinarith only [hb]⟩
  obtain ⟨r,s,Q⟩ := patch_parameters_exist P hm
  exact ⟨kimAssignment d J m r s, tiling_kim_int Q⟩

