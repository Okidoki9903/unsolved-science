import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

/- The three-prime CRT grid, with side lengths p+3, q+3 and r+3. -/
namespace ThreePrimeGrid

open Finset

abbrev Point := ℕ × ℕ × ℕ

/-- The seven residue classes, specified in CRT coordinates. -/
structure Classes where
  x : ℕ
  y : ℕ
  z : ℕ
  xy : ℕ × ℕ
  xz : ℕ × ℕ
  yz : ℕ × ℕ
  xyz : Point

def side (n a : ℕ) : Finset ℕ := (range (n+3)).erase a

def grid (p q r : ℕ) (s : Classes) : Finset Point :=
  side p s.x ×ˢ (side q s.y ×ˢ side r s.z)

def xyLine (r : ℕ) (s : Classes) : Finset Point :=
  {s.xy.1} ×ˢ ({s.xy.2} ×ˢ side r s.z)

def xzLine (q : ℕ) (s : Classes) : Finset Point :=
  {s.xz.1} ×ˢ (side q s.y ×ˢ {s.xz.2})

def yzLine (p : ℕ) (s : Classes) : Finset Point :=
  side p s.x ×ˢ ({s.yz.1} ×ˢ {s.yz.2})

def extras (p q r : ℕ) (s : Classes) : Finset Point :=
  xyLine r s ∪ xzLine q s ∪ yzLine p s ∪ {s.xyz}

def holes (p q r : ℕ) (s : Classes) : Finset Point :=
  grid p q r s \ extras p q r s

/-- Written as a natural polynomial to avoid truncated subtraction. -/
def optimum (p q r : ℕ) : ℕ := p*q*r + 2*(p*q+p*r+q*r) + 3*(p+q+r) + 1

theorem side_card (n a : ℕ) (ha : a < n+3) : (side n a).card = n+2 := by
  simp [side, card_erase_of_mem (mem_range.mpr ha)]

theorem mem_holes_iff (p q r : ℕ) (s : Classes) (x y z : ℕ) :
    (x,y,z) ∈ holes p q r s ↔ x < p+3 ∧ y < q+3 ∧ z < r+3 ∧
      x ≠ s.x ∧ y ≠ s.y ∧ z ≠ s.z ∧ (x,y) ≠ s.xy ∧
      (x,z) ≠ s.xz ∧ (y,z) ≠ s.yz ∧ (x,y,z) ≠ s.xyz := by
  cases s with
  | mk a b c xy xz yz xyz =>
    rcases xy with ⟨i,j⟩
    rcases xz with ⟨k,l⟩
    rcases yz with ⟨m,n⟩
    rcases xyz with ⟨u,v,w⟩
    simp only [holes, grid, extras, xyLine, xzLine, yzLine, side, mem_sdiff,
      mem_product, Prod.mk.injEq, mem_erase, mem_range, mem_union, mem_singleton]
    simp only [ne_eq, Prod.mk.injEq]
    grind

private theorem balance (p q r : ℕ) :
    optimum p q r + (r+2 + (q+2) + (p+2) + 1) = (p+2)*((q+2)*(r+2)) := by
  unfold optimum
  ring

theorem lower_bound (p q r : ℕ) (s : Classes)
    (hx : s.x < p+3) (hy : s.y < q+3) (hz : s.z < r+3) :
    optimum p q r ≤ (holes p q r s).card := by
  have budget : (extras p q r s).card ≤ r+2 + (q+2) + (p+2) + 1 := by
    unfold extras
    calc
      _ ≤ ((xyLine r s ∪ xzLine q s ∪ yzLine p s).card + ({s.xyz} : Finset Point).card) :=
        card_union_le _ _
      _ ≤ (xyLine r s ∪ xzLine q s).card + (yzLine p s).card + _ := by
        gcongr
        exact card_union_le _ _
      _ ≤ (xyLine r s).card + (xzLine q s).card + (yzLine p s).card + _ := by
        gcongr
        exact card_union_le _ _
      _ = _ := by
        simp [xyLine, xzLine, yzLine, side_card _ _ hx, side_card _ _ hy, side_card _ _ hz]
  have accounted := card_sdiff_add_card_inter (grid p q r s) (extras p q r s)
  have overlap := card_le_card (inter_subset_right (s₁ := grid p q r s) (s₂ := extras p q r s))
  have gc : (grid p q r s).card = (p+2)*((q+2)*(r+2)) := by
    simp [grid, side_card _ _ hx, side_card _ _ hy, side_card _ _ hz]
  unfold holes
  have hb := balance p q r
  omega

/-- Equality in the union bound forces containment and successively disjoint pieces. -/
private theorem equality_in_union_bound {α : Type*} [DecidableEq α]
    (g a b c d : Finset α) (m : ℕ) (h : m + (a.card+b.card+c.card+d.card) = g.card) :
    (g \ (a ∪ b ∪ c ∪ d)).card = m ↔
    (a ∪ b ∪ c ∪ d) ⊆ g ∧ Disjoint a b ∧ Disjoint (a ∪ b) c ∧ Disjoint (a ∪ b ∪ c) d := by
  have hi := card_sdiff_add_card_inter g (a ∪ b ∪ c ∪ d)
  have hm := card_le_card (inter_subset_right (s₁ := g) (s₂ := a ∪ b ∪ c ∪ d))
  have h1 := card_union_le a b
  have h2 := card_union_le (a ∪ b) c
  have h3 := card_union_le (a ∪ b ∪ c) d
  constructor
  · intro e
    have eqi := eq_of_subset_of_card_le (inter_subset_right (s₁ := g) (s₂ := a ∪ b ∪ c ∪ d))
      (show (a ∪ b ∪ c ∪ d).card ≤ (g ∩ (a ∪ b ∪ c ∪ d)).card by omega)
    refine ⟨?_, card_union_eq_card_add_card.mp (by omega),
      card_union_eq_card_add_card.mp (by omega), card_union_eq_card_add_card.mp (by omega)⟩
    rw [← eqi]
    exact inter_subset_left
  · rintro ⟨hs,h₁,h₂,h₃⟩
    rw [card_sdiff_of_subset hs, card_union_of_disjoint h₃,
      card_union_of_disjoint h₂, card_union_of_disjoint h₁]
    omega

theorem optimizer_iff (p q r : ℕ) (s : Classes)
    (hx : s.x < p+3) (hy : s.y < q+3) (hz : s.z < r+3) :
    (holes p q r s).card = optimum p q r ↔
    extras p q r s ⊆ grid p q r s ∧ Disjoint (xyLine r s) (xzLine q s) ∧
    Disjoint (xyLine r s ∪ xzLine q s) (yzLine p s) ∧
    Disjoint (xyLine r s ∪ xzLine q s ∪ yzLine p s) ({s.xyz} : Finset Point) := by
  apply equality_in_union_bound
  simpa [grid, xyLine, xzLine, yzLine, side_card _ _ hx,
    side_card _ _ hy, side_card _ _ hz] using balance p q r

def witness : Classes := ⟨0,0,0,(1,1),(2,1),(2,2),(2,1,2)⟩

theorem attains (p q r : ℕ) : (holes p q r witness).card = optimum p q r := by
  have hxy : Disjoint (xyLine r witness) (xzLine q witness) := by
    rw [disjoint_left]
    rintro ⟨x,y,z⟩
    simp [xyLine, xzLine, witness]
    omega
  have hyz : Disjoint (xyLine r witness ∪ xzLine q witness) (yzLine p witness) := by
    rw [disjoint_left]
    rintro ⟨x,y,z⟩
    simp [xyLine, xzLine, yzLine, witness]
    omega
  have hpt : Disjoint (xyLine r witness ∪ xzLine q witness ∪ yzLine p witness)
      ({witness.xyz} : Finset Point) := by
    simp [xyLine, xzLine, yzLine, witness]
  have subset : extras p q r witness ⊆ grid p q r witness := by
    rintro ⟨x,y,z⟩ h
    simp [extras, grid, xyLine, xzLine, yzLine, witness, side] at h ⊢
    omega
  have zero (n : ℕ) : (side n 0).card = n+2 := side_card n 0 (by omega)
  have gc : (grid p q r witness).card = (p+2)*((q+2)*(r+2)) := by
    simp [grid, witness, zero]
  have ec : (extras p q r witness).card = r+2 + (q+2) + (p+2) + 1 := by
    unfold extras
    rw [card_union_of_disjoint hpt, card_union_of_disjoint hyz, card_union_of_disjoint hxy]
    simp [xyLine, xzLine, yzLine, witness, zero]
  unfold holes
  rw [card_sdiff_of_subset subset, gc, ec]
  have hb := balance p q r
  omega

/-- The requested expression in the original side lengths, over the integers. -/
theorem closed_form (p q r : ℕ) :
    (optimum p q r : ℤ) =
      ((p:ℤ)+3)*(q+3)*(r+3) - (p+3)*(q+3) - (p+3)*(r+3) - (q+3)*(r+3) + 1 := by
  simp [optimum]
  ring

/-- Integer-period version of the seven avoidance conditions in `mem_holes_iff`. -/
def residueHoles (p q r : ℕ) (s : Classes) : Finset ℕ :=
  (range ((p+3)*((q+3)*(r+3)))).filter fun n =>
    (n % (p+3), n % (q+3), n % (r+3)) ∈ holes p q r s

/-- Chinese remaindering preserves the number of uncovered residues. -/
theorem residue_card (p q r : ℕ) (s : Classes)
    (hpq : (p+3).Coprime (q+3)) (hpr : (p+3).Coprime (r+3))
    (hqr : (q+3).Coprime (r+3)) :
    (residueHoles p q r s).card = (holes p q r s).card := by
  have hpqr := hpq.mul_right hpr
  apply card_bij (fun n _ => (n % (p+3), n % (q+3), n % (r+3)))
  · intro n hn
    exact (mem_filter.mp hn).2
  · intro n hn m hm heq
    simp only [Prod.mk.injEq] at heq
    have h₁ : n ≡ m [MOD p+3] := heq.1
    have h₂ : n ≡ m [MOD q+3] := heq.2.1
    have h₃ : n ≡ m [MOD r+3] := heq.2.2
    exact ((Nat.modEq_and_modEq_iff_modEq_mul hpqr).mp
      ⟨h₁, (Nat.modEq_and_modEq_iff_modEq_mul hqr).mp ⟨h₂,h₃⟩⟩).eq_of_lt_of_lt
      (mem_range.mp (mem_filter.mp hn).1) (mem_range.mp (mem_filter.mp hm).1)
  · rintro ⟨x,y,z⟩ h
    obtain ⟨hx,hy,hz,_⟩ := (mem_holes_iff ..).mp h
    let yz := Nat.chineseRemainder hqr y z
    let n := Nat.chineseRemainder hpqr x yz
    have nx : (n:ℕ) % (p+3) = x := Eq.trans n.property.1 (Nat.mod_eq_of_lt hx)
    have yr : (n:ℕ) ≡ (yz:ℕ) [MOD q+3] ∧ (n:ℕ) ≡ (yz:ℕ) [MOD r+3] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hqr).mpr n.property.2
    have ny : (n:ℕ) % (q+3) = y :=
      Eq.trans (yr.1.trans yz.property.1) (Nat.mod_eq_of_lt hy)
    have nz : (n:ℕ) % (r+3) = z :=
      Eq.trans (yr.2.trans yz.property.2) (Nat.mod_eq_of_lt hz)
    have hn : (n:ℕ) < (p+3)*((q+3)*(r+3)) :=
      Nat.chineseRemainder_lt_mul hpqr x yz (by omega) (by positivity)
    exact ⟨n, mem_filter.mpr ⟨mem_range.mpr hn, by simpa only [nx,ny,nz] using h⟩,
      by simp only [nx,ny,nz]⟩

/-- All CRT coordinate residues selected by a seven-class system are in range. -/
def Valid (p q r : ℕ) (s : Classes) : Prop :=
  s.x < p+3 ∧ s.y < q+3 ∧ s.z < r+3 ∧
  s.xy.1 < p+3 ∧ s.xy.2 < q+3 ∧ s.xz.1 < p+3 ∧ s.xz.2 < r+3 ∧
  s.yz.1 < q+3 ∧ s.yz.2 < r+3 ∧
  s.xyz.1 < p+3 ∧ s.xyz.2.1 < q+3 ∧ s.xyz.2.2 < r+3

/-- The optimum for the integer residue systems whose CRT coordinates are in range.
The constructed system attains the lower bound within one complete period. -/
theorem least_residue_count (p q r : ℕ)
    (hpq : (p+3).Coprime (q+3)) (hpr : (p+3).Coprime (r+3))
    (hqr : (q+3).Coprime (r+3)) :
    IsLeast {k : ℕ | ∃ s : Classes,
      Valid p q r s ∧ k = (residueHoles p q r s).card}
      (optimum p q r) := by
  constructor
  · refine ⟨witness, by unfold Valid; dsimp [witness]; omega, ?_⟩
    rw [residue_card p q r _ hpq hpr hqr, attains]
  · rintro k ⟨s,hv,rfl⟩
    rw [residue_card p q r _ hpq hpr hqr]
    exact lower_bound p q r s hv.1 hv.2.1 hv.2.2.1

end ThreePrimeGrid
