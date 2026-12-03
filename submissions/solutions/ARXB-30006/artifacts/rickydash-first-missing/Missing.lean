import Std

namespace MissingClade

inductive Shape where
  | leaf
  | fork (left right : Shape)
  deriving DecidableEq

def leaves : Shape → Nat
  | .leaf => 1
  | .fork l r => leaves l + leaves r

inductive Fringe (s : Shape) : Shape → Prop where
  | self : Fringe s s
  | left {l : Shape} (r : Shape) : Fringe s l → Fringe s (.fork l r)
  | right (l : Shape) {r : Shape} : Fringe s r → Fringe s (.fork l r)

theorem fringe_trans {a b c : Shape} (ab : Fringe a b) (bc : Fringe b c) : Fringe a c := by
  induction bc with
  | self => exact ab
  | left r _ ih => exact .left r ih
  | right l _ ih => exact .right l ih

def extend (s : Shape) : Nat → Shape
  | 0 => s
  | n+1 => .fork (extend s n) .leaf

theorem leaves_extend (s : Shape) (n : Nat) : leaves (extend s n) = leaves s + n := by
  induction n with
  | zero => simp [extend]
  | succ n ih => simp [extend, leaves, ih, Nat.add_assoc]

theorem fringe_extend (s : Shape) (n : Nat) : Fringe s (extend s n) := by
  induction n with
  | zero => exact .self
  | succ n ih => exact .left .leaf ih

def Covers (host : Shape) (k : Nat) : Prop := ∀ s, leaves s = k → Fringe s host

theorem covers_smaller {host : Shape} {k m : Nat} (cover : Covers host k) (h : m ≤ k) :
    Covers host m := by
  intro s hs
  have hsize : leaves (extend s (k-m)) = k := by rw [leaves_extend, hs]; omega
  exact fringe_trans (fringe_extend s (k-m)) (cover _ hsize)

/-- A Boolean word records the successive single-leaf child orientations above a cherry. -/
def orient : List Bool → Shape
  | [] => .fork .leaf .leaf
  | false :: word => .fork .leaf (orient word)
  | true :: word => .fork (orient word) .leaf

theorem orient_internal (word : List Bool) : orient word ≠ .leaf := by
  cases word with
  | nil => simp [orient]
  | cons b word => cases b <;> simp [orient]

theorem orient_leaves (word : List Bool) : leaves (orient word) = word.length + 2 := by
  induction word with
  | nil => decide
  | cons b w ih => cases b <;> simp [orient, leaves, ih] <;> omega

theorem orient_injective (a b : List Bool) (h : orient a = orient b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y b =>
      have hn := orient_internal b
      cases y <;> simp [orient] at h <;> grind
  | cons x a ih =>
    have hn := orient_internal a
    cases b with
    | nil => cases x <;> simp [orient] at h <;> grind
    | cons y b =>
      cases x <;> cases y <;> simp [orient] at h <;> grind

def harmonic : Nat → Rat
  | 0 => 0
  | n+1 => harmonic n + (↑(n+1) : Rat)⁻¹

theorem harmonic_step (n : Nat) : harmonic n ≤ harmonic (n+1) := by
  have hp : 0 < (↑(n+1) : Rat)⁻¹ := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega))
  simp only [harmonic]; grind

theorem harmonic_mono {a b : Nat} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    exact Rat.le_refl
  | succ b ih =>
    by_cases he : a = b+1
    · subst a; exact Rat.le_refl
    · exact Rat.le_trans (ih (by omega)) (harmonic_step _)

theorem harmonic_pos {n : Nat} (h : 1 ≤ n) : 0 < harmonic n := by
  have h1 := harmonic_mono h
  have one : harmonic 1 = 1 := by decide +kernel
  rw [one] at h1; grind

/-- The smaller child has size j+1. Each factor is the successive split gain. -/
def splitGain (m : Nat) : Nat → Rat
  | 0 => 1
  | j+1 => splitGain m j * (harmonic (m-(j+1)-1) * (harmonic (j+1))⁻¹)

theorem gain_nondecreasing {m j : Nat} (hm : 2*(j+2) ≤ m)
    (hpos : 0 ≤ splitGain m j) : splitGain m j ≤ splitGain m (j+1) := by
  have hh : harmonic (j+1) ≤ harmonic (m-(j+1)-1) := harmonic_mono (by omega)
  have hp : 0 < harmonic (j+1) := harmonic_pos (by omega)
  have hinv := Rat.inv_pos.mpr hp
  have hmul := Rat.mul_le_mul_of_nonneg_right hh (Rat.le_of_lt hinv)
  have hc := Rat.mul_inv_cancel (harmonic (j+1)) (by grind)
  rw [hc] at hmul
  have hmain := Rat.mul_le_mul_of_nonneg_left hmul hpos
  simpa [splitGain] using hmain

theorem gain_ge_one {m j : Nat} (hm : 2*(j+1) ≤ m) : 1 ≤ splitGain m j := by
  induction j with
  | zero => exact Rat.le_refl
  | succ j ih =>
    have h := ih (by omega)
    exact Rat.le_trans h (gain_nondecreasing (by omega) (by grind))

theorem gain_at_branch {m j : Nat} (hm : 2*(j+2) ≤ m) :
    harmonic (m-2) ≤ splitGain m (j+1) := by
  induction j with
  | zero =>
    have h1 : harmonic 1 = 1 := by decide +kernel
    have inv1 : (1 : Rat)⁻¹ = 1 := by decide +kernel
    simp [splitGain, h1, Nat.sub_sub, inv1]
  | succ j ih =>
    have hl := ih (by omega)
    have hp := gain_ge_one (m:=m) (j:=j+1) (by omega)
    exact Rat.le_trans hl (gain_nondecreasing (by omega) (by grind))

theorem noncomb_factor {m j : Nat} (hm : 2*(j+2) ≤ m) : (3/2 : Rat) ≤ splitGain m (j+1) := by
  have h0 : (3/2 : Rat) = harmonic 2 := by decide +kernel
  rw [h0]
  exact Rat.le_trans (harmonic_mono (by omega)) (gain_at_branch hm)

theorem large_branch_factor {m j : Nat} (hm : 2*(j+2) ≤ m) (h6 : 6 ≤ m) :
    (25/12 : Rat) ≤ splitGain m (j+1) := by
  have h0 : (25/12 : Rat) = harmonic 4 := by decide +kernel
  rw [h0]
  exact Rat.le_trans (harmonic_mono (by omega)) (gain_at_branch hm)

/-- Presence of all requested labels in a finite list of sampled types. -/
def collected {α : Type} (wanted draws : List α) : Prop :=
  ∀ a, a ∈ wanted → a ∈ draws

theorem collected_append_left {α : Type} {w a : List α} (b : List α)
    (h : collected w a) : collected w (a ++ b) := by
  intro x hx
  exact List.mem_append.mpr (Or.inl (h x hx))

theorem collected_append_right {α : Type} (a : List α) {w b : List α}
    (h : collected w b) : collected w (a ++ b) := by
  intro x hx
  exact List.mem_append.mpr (Or.inr (h x hx))

theorem batch_obstruction {α : Type} {w a b : List α}
    (h : ¬collected w (a ++ b)) : ¬collected w a ∧ ¬collected w b :=
  ⟨fun ha => h (collected_append_left b ha), fun hb => h (collected_append_right a hb)⟩

theorem first_arrival_witness {α : Type} {w a b : List α}
    (h : collected w (a ++ b)) (ha : ¬collected w a) :
    ∃ x, x ∈ w ∧ x ∉ a ∧ x ∈ b := by
  classical
  apply Classical.byContradiction
  intro no
  apply ha
  intro x hx
  cases List.mem_append.mp (h x hx) with
  | inl a => exact a
  | inr b => exact Classical.byContradiction (fun absent => no ⟨x, hx, absent, b⟩)

def factorProduct : List Rat → Rat
  | [] => 1
  | a::rest => a * factorProduct rest

theorem product_nonneg (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ factorProduct xs := by
  induction xs with
  | nil => decide +kernel
  | cons x xs ih =>
    exact Rat.mul_nonneg (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem product_at_most_one (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    factorProduct xs ≤ 1 := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have hx := h x (by simp)
    have tail := ih (fun y hy => h y (by simp [hy]))
    have step := Rat.mul_le_mul_of_nonneg_left tail hx.1
    simpa [factorProduct] using Rat.le_trans step (by simpa using hx.2)

theorem product_append (xs ys : List Rat) :
    factorProduct (xs ++ ys) = factorProduct xs * factorProduct ys := by
  induction xs with
  | nil => simp [factorProduct]
  | cons x xs ih => simp [factorProduct, ih, Rat.mul_assoc]

theorem subset_product_upper (xs ys : List Rat) (hx : ∀ x ∈ xs, 0 ≤ x)
    (hy : ∀ y ∈ ys, 0 ≤ y ∧ y ≤ 1) :
    factorProduct (xs ++ ys) ≤ factorProduct xs := by
  rw [product_append]
  have step := Rat.mul_le_mul_of_nonneg_left (product_at_most_one ys hy) (product_nonneg xs hx)
  simpa using step

end MissingClade
