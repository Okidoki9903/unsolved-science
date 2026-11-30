import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat

namespace EvenCycleBooks

def order (r b : ℕ) : ℕ := 4*r+b+2

def lower (r j : ℕ) : ℕ :=
  if j % 2 = 0 then r+2+j/2 else 2*r+3+j/2

def upper (r j : ℕ) : ℕ :=
  if j % 2 = 0 then 2*r+2-j/2 else 3*r+2-j/2

def distance (r : ℕ) (j : Fin r) : ℕ := r-j.val

theorem distance_pos {r : ℕ} (j : Fin r) : 1 ≤ distance r j := by
  have := j.isLt
  unfold distance
  omega

theorem distance_le {r : ℕ} (j : Fin r) : distance r j ≤ r :=
  Nat.sub_le _ _

theorem upper_eq_lower_add {r : ℕ} (j : Fin r) :
    upper r j.val = lower r j.val + distance r j := by
  have := j.isLt
  unfold upper lower distance
  split <;> omega

def endpoint (r : ℕ) (j : Fin r × Bool) : ℕ :=
  if j.2 then upper r j.1.val else lower r j.1.val

theorem endpoint_injective (r : ℕ) : Function.Injective (endpoint r) := by
  rintro ⟨⟨i, hi⟩, bi⟩ ⟨⟨j, hj⟩, bj⟩ h
  cases bi <;> cases bj
  · suffices i = j by subst j; rfl
    change lower r i = lower r j at h
    unfold lower at h
    split at h <;> split at h <;> omega
  · change lower r i = upper r j at h
    unfold lower upper at h
    split at h <;> split at h <;> omega
  · change upper r i = lower r j at h
    unfold lower upper at h
    split at h <;> split at h <;> omega
  · suffices i = j by subst j; rfl
    change upper r i = upper r j at h
    unfold upper at h
    split at h <;> split at h <;> omega

theorem lower_bounds {r : ℕ} (j : Fin r) :
    r+2 ≤ lower r j.val ∧ lower r j.val ≤ 3*r+2 := by
  have := j.isLt
  unfold lower
  split <;> omega

theorem upper_bounds {r : ℕ} (j : Fin r) :
    r+2 ≤ upper r j.val ∧ upper r j.val ≤ 3*r+2 := by
  have := j.isLt
  unfold upper
  split <;> omega

def middle (r b : ℕ) : Finset ℕ := Finset.Icc (r+2) (3*r+b+1)
def endpoints (r : ℕ) : Finset ℕ := Finset.univ.image (endpoint r)
def triangles (r b : ℕ) : Finset ℕ := middle r b \ endpoints r

theorem endpoints_in_middle {r b : ℕ} (hb : 1 ≤ b) :
    endpoints r ⊆ middle r b := by
  intro t h
  rcases Finset.mem_image.mp h with ⟨⟨j, u⟩, -, rfl⟩
  apply Finset.mem_Icc.mpr
  unfold endpoint
  cases u with
  | false => have := lower_bounds j; simp only [Bool.false_eq_true, ite_false]; omega
  | true => have := upper_bounds j; simp only [ite_true]; omega

theorem triangles_card {r b : ℕ} (hb : 1 ≤ b) : (triangles r b).card = b := by
  have hE : (endpoints r).card = 2*r := by
    rw [endpoints, Finset.card_image_of_injective _ (endpoint_injective r)]
    simp [mul_comm]
  have hM : (middle r b).card = 2*r+b := by
    rw [middle, Nat.card_Icc]
    omega
  rw [triangles, Finset.card_sdiff_of_subset (endpoints_in_middle hb), hE, hM]
  omega

-- The two square pages indexed by j, read from the spine label 1 to the spine label p.
def squareA (r : ℕ) (j : Fin r) : ℕ × ℕ :=
  (lower r j.val, distance r j+1)

def squareB (r b : ℕ) (j : Fin r) : ℕ × ℕ :=
  (order r b - distance r j, upper r j.val)

-- Actual edge-sum values obtained from the spine and the indicated pages.
def emitted (r b z : ℕ) : Prop :=
  z = order r b + 1 ∨
  (∃ j : Fin r,
    z = 1 + (squareA r j).1 ∨
    z = (squareA r j).1 + (squareA r j).2 ∨
    z = (squareA r j).2 + order r b ∨
    z = 1 + (squareB r b j).1 ∨
    z = (squareB r b j).1 + (squareB r b j).2 ∨
    z = (squareB r b j).2 + order r b) ∨
  (∃ t ∈ triangles r b, z = 1 + t ∨ z = t + order r b)

private theorem middle_bounds {r b t : ℕ} (ht : t ∈ triangles r b) :
    r+2 ≤ t ∧ t ≤ 3*r+b+1 :=
  Finset.mem_Icc.mp (Finset.mem_sdiff.mp ht).1

private theorem emitted_in_range {r b z : ℕ} (hb : 1 ≤ b) (h : emitted r b z) :
    r+3 ≤ z ∧ z ≤ 2*order r b-r-1 := by
  rcases h with h | ⟨j, hj⟩ | ⟨t, ht, hz⟩
  · unfold order at *
    omega
  · have hg := upper_eq_lower_add j
    have hl := lower_bounds j
    have hu := upper_bounds j
    have h1 := distance_pos j
    have h2 := distance_le j
    simp only [squareA, squareB, order] at hj ⊢
    rcases hj with h | h | h | h | h | h <;> omega
  · have := middle_bounds ht
    unfold order at *
    rcases hz with h | h <;> omega

private theorem trichotomy_middle {r b t : ℕ} (ht : t ∈ middle r b) :
    (∃ j : Fin r, t = lower r j.val) ∨
    (∃ j : Fin r, t = upper r j.val) ∨ t ∈ triangles r b := by
  by_cases h : t ∈ endpoints r
  · rcases Finset.mem_image.mp h with ⟨⟨j, u⟩, -, rfl⟩
    cases u
    · exact Or.inl ⟨j, rfl⟩
    · exact Or.inr (Or.inl ⟨j, rfl⟩)
  · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨ht, h⟩))

private theorem distance_complete {r d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ r) :
    ∃ j : Fin r, distance r j = d := by
  refine ⟨⟨r-d, by omega⟩, ?_⟩
  change r-(r-d) = d
  omega

private theorem range_emitted {r b z : ℕ} (hb : 1 ≤ b)
    (hl : r+3 ≤ z) (hu : z ≤ 2*order r b-r-1) :
    emitted r b z := by
  by_cases hc : z = order r b + 1
  · exact Or.inl hc
  by_cases hlo : z ≤ order r b
  · let t := z-1
    by_cases htop : order r b-r ≤ t
    · obtain ⟨j, hj⟩ := distance_complete (r := r) (d := order r b-t)
        (by dsimp [t]; omega) (by omega)
      exact Or.inr (Or.inl ⟨j, Or.inr (Or.inr (Or.inr (Or.inl (by
        simp only [squareB]
        dsimp [t] at hj
        omega))))⟩)
    · have hM : t ∈ middle r b := by
        apply Finset.mem_Icc.mpr
        unfold order at hlo htop
        dsimp [t] at *
        omega
      rcases trichotomy_middle hM with ⟨j, hj⟩ | ⟨j, hj⟩ | hT
      · exact Or.inr (Or.inl ⟨j, Or.inl (by
          simp only [squareA]
          dsimp [t] at hj
          omega)⟩)
      · have hd := upper_eq_lower_add j
        exact Or.inr (Or.inl ⟨j, Or.inr (Or.inl (by
          simp only [squareA]
          dsimp [t] at hj
          omega))⟩)
      · exact Or.inr (Or.inr ⟨t, hT, Or.inl (by dsimp [t]; omega)⟩)
  · let t := z-order r b
    by_cases hbottom : t ≤ r+1
    · obtain ⟨j, hj⟩ := distance_complete (r := r) (d := t-1)
        (by dsimp [t]; omega) (by omega)
      exact Or.inr (Or.inl ⟨j, Or.inr (Or.inr (Or.inl (by
        simp only [squareA]
        dsimp [t] at hj
        omega)))⟩)
    · have hM : t ∈ middle r b := by
        apply Finset.mem_Icc.mpr
        dsimp [t] at hbottom ⊢
        unfold order at hu hlo hc hbottom ⊢
        omega
      rcases trichotomy_middle hM with ⟨j, hj⟩ | ⟨j, hj⟩ | hT
      · have hd := upper_eq_lower_add j
        have h1 := distance_le j
        have h2 : r ≤ order r b := by unfold order; omega
        exact Or.inr (Or.inl ⟨j, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
          simp only [squareB]
          dsimp [t] at hj
          omega)))))⟩)
      · exact Or.inr (Or.inl ⟨j, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
          simp only [squareB]
          dsimp [t] at hj
          omega)))))⟩)
      · exact Or.inr (Or.inr ⟨t, hT, Or.inr (by dsimp [t]; omega)⟩)

theorem exact_sums {r b z : ℕ} (hb : 1 ≤ b) :
    emitted r b z ↔ r+3 ≤ z ∧ z ≤ 2*order r b-r-1 :=
  ⟨emitted_in_range hb, fun h => range_emitted hb h.1 h.2⟩

def edgeCount (r b : ℕ) : ℕ := 6*r+2*b+1
def magic (r b : ℕ) : ℕ := order r b + edgeCount r b + r+3
def edgeLabel (r b s : ℕ) : ℕ := magic r b - s

theorem magic_formula (r b : ℕ) : magic r b = 11*r+3*b+6 := by
  unfold magic edgeCount order
  omega

theorem each_edge_is_magic {r b s : ℕ} (hb : 1 ≤ b) (h : emitted r b s) :
    s + edgeLabel r b s = magic r b := by
  have hh := (exact_sums hb).mp h
  unfold edgeLabel magic edgeCount order at *
  omega

theorem edge_labels_exact {r b k : ℕ} (hb : 1 ≤ b) :
    (∃ s, emitted r b s ∧ k = edgeLabel r b s) ↔
      order r b + 1 ≤ k ∧ k ≤ order r b + edgeCount r b := by
  constructor
  · rintro ⟨s, hs, hk⟩
    obtain ⟨hl, hu⟩ := (exact_sums hb).mp hs
    unfold edgeLabel magic edgeCount order at *
    omega
  · rintro ⟨hl, hu⟩
    refine ⟨magic r b-k, (exact_sums hb).mpr ?_, ?_⟩
    · unfold magic edgeCount order at *
      omega
    · unfold edgeLabel magic edgeCount order at *
      omega

theorem edge_label_injective {r b : ℕ} (hb : 1 ≤ b) :
    Set.InjOn (edgeLabel r b) {s | emitted r b s} := by
  intro s hs t ht h
  have h1 := each_edge_is_magic hb hs
  have h2 := each_edge_is_magic hb ht
  omega

-- Vertex slots for the two spine ends and the three disjoint label blocks.
inductive Vertex (r b : ℕ) where
  | left
  | small (j : Fin r)
  | mid (t : {t // t ∈ middle r b})
  | large (j : Fin r)
  | right

def label {r b : ℕ} : Vertex r b → ℕ
  | .left => 1
  | .small j => distance r j+1
  | .mid t => t.val
  | .large j => order r b-distance r j
  | .right => order r b

private def zone (r b z : ℕ) : ℕ :=
  if z = 1 then 0
  else if z ≤ r+1 then 1
  else if z ≤ 3*r+b+1 then 2
  else if z < order r b then 3
  else 4

private def vertexZone {r b : ℕ} : Vertex r b → ℕ
  | .left => 0
  | .small _ => 1
  | .mid _ => 2
  | .large _ => 3
  | .right => 4

private theorem label_zone {r b : ℕ} (v : Vertex r b) :
    zone r b (label v) = vertexZone v := by
  cases v with
  | left => simp [zone, label, vertexZone]
  | small j =>
    have hpos := distance_pos j
    have hle := distance_le j
    have h0 : distance r j ≠ 0 := by omega
    have h1 : distance r j+1 ≤ r+1 := by omega
    simp [zone, label, vertexZone, h0, h1]
  | mid t =>
    have hm := Finset.mem_Icc.mp t.property
    have h0 : t.val ≠ 1 := by omega
    have h1 : ¬ t.val ≤ r+1 := by omega
    simp [zone, label, vertexZone, h0, h1, hm.2]
  | large j =>
    have hpos := distance_pos j
    have hle := distance_le j
    have h0 : order r b-distance r j ≠ 1 := by unfold order; omega
    have h1 : ¬ order r b-distance r j ≤ r+1 := by unfold order; omega
    have h2 : ¬ order r b-distance r j ≤ 3*r+b+1 := by unfold order; omega
    have h3 : order r b-distance r j < order r b := by unfold order; omega
    simp [zone, label, vertexZone, h0, h1, h2, h3]
  | right =>
    have h0 : order r b ≠ 1 := by unfold order; omega
    have h1 : ¬ order r b ≤ r+1 := by unfold order; omega
    have h2 : ¬ order r b ≤ 3*r+b+1 := by unfold order; omega
    simp [zone, label, vertexZone, h0, h1, h2]

theorem label_injective (r b : ℕ) : Function.Injective (label (r := r) (b := b)) := by
  intro v w h
  have hz := congrArg (zone r b) h
  rw [label_zone, label_zone] at hz
  cases v <;> cases w <;> simp only [vertexZone] at hz <;> try contradiction
  all_goals simp only [label] at h
  · rfl
  · rename_i j k
    congr 1
    apply Fin.ext
    have h1 := j.isLt
    have h2 := k.isLt
    unfold distance at h
    omega
  · congr 1
    exact Subtype.ext h
  · rename_i j k
    congr 1
    apply Fin.ext
    have h1 := j.isLt
    have h2 := k.isLt
    unfold distance order at h
    omega
  · rfl

theorem label_range {r b z : ℕ} :
    (∃ v : Vertex r b, label v = z) ↔ 1 ≤ z ∧ z ≤ order r b := by
  constructor
  · rintro ⟨v, rfl⟩
    cases v with
    | left => simp only [label, order]; omega
    | small j =>
      have := distance_le j
      simp only [label, order]
      omega
    | mid t =>
      have hm := Finset.mem_Icc.mp t.property
      simp only [label, order]
      omega
    | large j =>
      have := distance_le j
      simp only [label, order]
      omega
    | right => simp only [label, order]; omega
  · rintro ⟨hl, hu⟩
    by_cases hleft : z = 1
    · exact ⟨.left, hleft.symm⟩
    by_cases hright : z = order r b
    · exact ⟨.right, hright.symm⟩
    by_cases hsmall : z ≤ r+1
    · obtain ⟨j, hj⟩ := distance_complete (r := r) (d := z-1)
        (by omega) (by omega)
      refine ⟨.small j, ?_⟩
      simp only [label, hj]
      omega
    by_cases hlarge : order r b-r ≤ z
    · obtain ⟨j, hj⟩ := distance_complete (r := r) (d := order r b-z)
        (by omega) (by omega)
      refine ⟨.large j, ?_⟩
      simp only [label, hj]
      omega
    have hm : z ∈ middle r b := by
      apply Finset.mem_Icc.mpr
      unfold order at hlarge
      omega
    exact ⟨.mid ⟨z, hm⟩, rfl⟩

end EvenCycleBooks
