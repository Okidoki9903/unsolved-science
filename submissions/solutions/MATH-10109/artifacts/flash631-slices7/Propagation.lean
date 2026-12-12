import Std

namespace CapPropagation

structure Slice where
  x : Int
  y : Int
  z : Int

def quadratic (m : Int) (t : Slice) : Int :=
  3 * (t.x ^ 2 + t.y ^ 2 + t.z ^ 2) - m ^ 2

def cubic (m : Int) (t : Slice) : Int :=
  (3 * t.x - m) * (3 * t.y - m) * (3 * t.z - m)

def Valid (m R : Int) (t : Slice) : Prop :=
  0 ≤ t.x ∧ t.x ≤ t.y ∧ t.y ≤ t.z ∧ t.z ≤ R ∧ t.x + t.y + t.z = m

theorem quadratic_eq_squares {m : Int} {t : Slice} (hsum : t.x + t.y + t.z = m) :
    quadratic m t = (t.x - t.y) ^ 2 + (t.y - t.z) ^ 2 + (t.z - t.x) ^ 2 := by
  rw [← hsum]
  unfold quadratic
  grind

theorem cubic_eq_moment {m : Int} {t : Slice} (hsum : t.x + t.y + t.z = m) :
    cubic m t = 3 * (t.x ^ 3 + t.y ^ 3 + t.z ^ 3 + 6 * t.x * t.y * t.z) - m ^ 3 := by
  rw [← hsum]
  unfold cubic
  grind

theorem largest_entry_identity {m : Int} {t : Slice}
    (hsum : t.x + t.y + t.z = m) :
    (3 * t.z - m) * quadratic m t + cubic m t =
      3 * (3 * t.z - m) * (t.z - t.y) * (t.z - t.x) := by
  rw [← hsum]
  unfold quadratic cubic
  grind

theorem slice_nonneg {m R : Int} {t : Slice} (ht : Valid m R t) :
    0 ≤ (3 * R - m) * quadratic m t + cubic m t := by
  rcases ht with ⟨_, hxy, hyz, hzR, hsum⟩
  have hq : 0 ≤ quadratic m t := by
    rw [quadratic_eq_squares hsum]
    have square_nonneg (a : Int) : 0 ≤ a ^ 2 :=
      Int.pow_nonneg_of_even (by decide)
    exact Int.add_nonneg
      (Int.add_nonneg (square_nonneg _) (square_nonneg _)) (square_nonneg _)
  have htop : 0 ≤ (3 * t.z - m) * quadratic m t + cubic m t := by
    rw [largest_entry_identity hsum]
    exact Int.mul_nonneg
      (Int.mul_nonneg (Int.mul_nonneg (by decide) (by omega)) (by omega)) (by omega)
  have hcap : (3 * t.z - m) * quadratic m t ≤ (3 * R - m) * quadratic m t :=
    Int.mul_le_mul_of_nonneg_right (by omega) hq
  omega

private theorem sum_nonneg {m R : Int} (slices : List Slice)
    (valid : ∀ t ∈ slices, Valid m R t) :
    0 ≤ (3 * R - m) * (slices.map (quadratic m)).sum + (slices.map (cubic m)).sum := by
  induction slices with
  | nil => simp
  | cons t ts ih =>
    have ht := slice_nonneg (valid t List.mem_cons_self)
    have hts := ih (fun s hs => valid s (List.mem_cons_of_mem t hs))
    simp only [List.map_cons, List.sum_cons, Int.mul_add]
    omega

theorem propagate {m p R : Int} (hm : 0 < m) (slices : List Slice)
    (valid : ∀ t ∈ slices, Valid m R t)
    (hq : (slices.map (quadratic m)).sum = m * (p - m))
    (hc : (slices.map (cubic m)).sum = m * (p - m ^ 2)) :
    m * (p + 3 * R) ≤ p * (3 * R + 1) := by
  have h := sum_nonneg slices valid
  rw [hq, hc] at h
  have hfactor :
      (3 * R - m) * (m * (p - m)) + m * (p - m ^ 2) =
        m * (p * (3 * R + 1) - m * (p + 3 * R)) := by
    grind
  rw [hfactor] at h
  have hdiff := Int.nonneg_of_mul_nonneg_right h hm
  omega

end CapPropagation
