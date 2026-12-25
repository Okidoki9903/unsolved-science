import Std

namespace FourCut

/-- Outer label at a Langford slot. The Boolean records reflection to the second hub. -/
def outer (n R U p : Nat) (reflected : Bool) : Nat :=
  if reflected then 3*n - 2*R + U - (n+p) else n+p

/-- All new outer vertices avoid the two fixed bands of the protected seed. -/
theorem free_band (n R U p : Nat) (reflected : Bool) (hn : 3*R+1 ≤ n)
    (hu : U ≤ R) (hp : 1 ≤ p) (hend : p ≤ 2*(n-R)) :
    U ≤ outer n R U p reflected ∧ outer n R U p reflected ≤ 3*n - 2*R := by
  cases reflected <;> simp [outer] <;> omega

/-- Agreement of the move at complementary slots makes the vertex labeling injective. -/
theorem free_injective (n R U : Nat) (move : Nat → Bool) (hn : 3*R+1 ≤ n)
    (hu : U ≤ R)
    (agree : ∀ p q, 1 ≤ p → p ≤ 2*(n-R) → 1 ≤ q → q ≤ 2*(n-R) →
      p+q = n-2*R+U → move p = move q)
    (p q : Nat) (hp : 1 ≤ p) (hp' : p ≤ 2*(n-R))
    (hq : 1 ≤ q) (hq' : q ≤ 2*(n-R))
    (collide : outer n R U p (move p) = outer n R U q (move q)) : p = q := by
  cases mp : move p <;> cases mq : move q <;> simp [outer, mp, mq] at collide
  · omega
  · have h := agree p q hp hp' hq hq' (by omega)
    simp [mp, mq] at h
  · have h := agree p q hp hp' hq hq' (by omega)
    simp [mp, mq] at h
  · omega

/-- Actual edge lengths from the high hub and between the reflected outer vertices. -/
theorem reflected_lengths (n R U p q : Nat) (hn : 3*R+1 ≤ n)
    (hp : 1 ≤ p) (hpq : p < q) (hend : q ≤ 2*(n-R)) :
    3*n-2*R+U - outer n R U p true = n+p ∧
    3*n-2*R+U - outer n R U q true = n+q ∧
    outer n R U p true - outer n R U q true = q-p := by
  simp [outer]
  omega

end FourCut
