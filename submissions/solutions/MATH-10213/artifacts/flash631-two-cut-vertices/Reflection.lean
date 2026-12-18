import Std

namespace CactusReflection

/-- Select a sublist of component sizes and sum the selected entries. -/
inductive Pick : List Nat → Nat → Prop
  | nil : Pick [] 0
  | skip {x k xs} : Pick xs k → Pick (x :: xs) k
  | take {x k xs} : Pick xs k → Pick (x :: xs) (x+k)

private theorem ones (s b : Nat) (hb : b ≤ s) : Pick (List.replicate s 1) b := by
  induction s generalizing b with
  | zero => have : b = 0 := by omega
            subst b
            exact .nil
  | succ s ih =>
    rw [List.replicate_succ]
    cases b with
    | zero => exact .skip (ih 0 (by omega))
    | succ b =>
      rw [show b+1=1+b by omega]
      exact .take (ih b (by omega))

private theorem completeWithOnes (s : Nat) (xs : List Nat)
    (h : ∀ x ∈ xs, x ≤ s+1) (k : Nat) (hk : k ≤ s+xs.sum) :
    Pick (xs ++ List.replicate s 1) k := by
  induction xs generalizing k with
  | nil => exact ones s k (by simpa using hk)
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, y ≤ s+1 := fun y hy => h y (by simp [hy])
    simp only [List.sum_cons] at hk
    by_cases hb : k ≤ s+xs.sum
    · exact .skip (ih ht k hb)
    · have hs : k = x+(k-x) := by omega
      rw [hs]
      exact .take (ih ht (k-x) (by omega))

private theorem mapAddSum (a : Nat) (es : List Nat) :
    (es.map (fun e => e+a)).sum = es.sum + a*es.length := by
  induction es with
  | nil => simp
  | cons e es ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, ih]; omega

private theorem entryLEsum (xs : List Nat) (x : Nat) (h : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    obtain h | h := h
    · omega
    · have := ih h; omega

/-- A graph has s singleton components and non-singleton components of sizes e+2.
The first premise is their spanning-tree edge bound. The second says twice the
total edge count is strictly less than the number of vertices. -/
theorem sparseComponentSums (s E : Nat) (es : List Nat)
    (treeEdges : (es.map (fun e => e+1)).sum ≤ E)
    (sparse : 2*E < s+(es.map (fun e => e+2)).sum)
    (k : Nat) (hk : k ≤ s+(es.map (fun e => e+2)).sum) :
    Pick (es.map (fun e => e+2) ++ List.replicate s 1) k := by
  rw [mapAddSum] at treeEdges sparse
  have hsum : es.sum < s := by omega
  apply completeWithOnes s _ _ k hk
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have := entryLEsum es e he
  omega

def gap (x y : Nat) := (x-y)+(y-x)

theorem reflectedGap (H x y : Nat) (hx : x ≤ H) (hy : y ≤ H) :
    gap (H-x) (H-y) = gap x y := by unfold gap; omega

theorem mixedCollision (n star p q : Nat) (hstar : n ≤ star) (hq : q < star) :
    n+p = star-q ↔ p+q = star-n := by omega

/-- Formula for the label of each outer endpoint, indexed by its Skolem position. -/
def outer (n star : Nat) (moved : Bool) (p : Nat) : Nat :=
  if moved then star-p else n+p

/-- Constancy of the move-bit along complementary positions gives injection of
all outer labels, even when the two positions share a triangle. -/
theorem outerInjective (n star : Nat) (hstar : n ≤ star) (slot : Nat → Prop) (moved : Nat → Bool)
    (small : ∀ p, slot p → moved p = true → p < star)
    (closed : ∀ p q, slot p → slot q → p+q = star-n → moved p = moved q)
    (p q : Nat) (sp : slot p) (sq : slot q)
    (h : outer n star (moved p) p = outer n star (moved q) q) : p=q := by
  cases hp : moved p <;> cases hq : moved q
  · simpa [outer, hp, hq] using h
  · have hc := (mixedCollision n star p q hstar (small q sq hq)).mp (by simpa [outer,hp,hq] using h)
    have := closed p q sp sq hc
    simp [hp,hq] at this
  · have hc := (mixedCollision n star q p hstar (small p sp hp)).mp (by simpa [outer,hp,hq] using h.symm)
    have := closed q p sq sp hc
    simp [hp,hq] at this
  · have h1 := small p sp hp
    have h2 := small q sq hq
    simp only [outer,hp,hq, ite_true] at h
    omega

end CactusReflection
