import Std

/-!
# Necessary growth for sequentially differential distributive lattices

Worley, Problem 42. The main statements are `solution` and
`Worley42.square_root_from_counts`. The hypothesis `Worley42.Realizes`
is the cover equation for the full lattice of finite ideals, with all ranks
present and the finite sets for counting chosen separately for each prefix.
The conversion from distributive lattices is in Section 1 of growth.md.
The marked-point bijection and its pool size are used in moments.md.
The inversion algorithm, existence and ratio thresholds have written proofs.
-/

/-!
# Counting on cubes of addable points

The candidate list is finite and can be chosen separately for each cube.
The relation and the downward-closure condition refer to the full poset.
-/

namespace Worley42

def F (r : Nat → Int) (s : Nat) : Nat → Int
  | 0 => r s
  | j + 1 => F r (s + 1) j - F r s j

universe u

variable {α : Type u} [LT α]

def DownwardClosed (I : List α) : Prop := ∀ {x y}, x ∈ I → y < x → y ∈ I

def Addable (I : List α) (x : α) : Prop := x ∉ I ∧ ∀ y, y < x → y ∈ I

def Maximal (I : List α) (x : α) : Prop := x ∈ I ∧ ∀ y, y ∈ I → ¬ x < y

def Missing (I U : List α) (x : α) : Prop :=
  ∀ y, (y < x ∧ y ∉ I) ↔ y ∈ U

def BelowAll (U : List α) (x : α) : Prop := ∀ u, u ∈ U → x < u

open Classical

noncomputable def indicator (p : Prop) : Int := if p then 1 else 0

noncomputable def tally (X : List α) (p : α → Prop) : Int :=
  (X.map fun x => indicator (p x)).sum

noncomputable def A (X I : List α) : Int := tally X (Addable I)

noncomputable def M (X I : List α) : Int := tally X (Maximal I)

noncomputable def B (X I U : List α) : Int := tally X (Missing I U)

noncomputable def C (X I U : List α) : Int :=
  tally X fun x => Maximal I x ∧ BelowAll U x

theorem ideal_cons {I : List α} {q : α} (hi : DownwardClosed I) (hq : Addable I q) :
    DownwardClosed (q :: I) := by
  intro x y hx hy
  rcases List.mem_cons.mp hx with rfl | hx
  · exact List.mem_cons_of_mem _ (hq.2 y hy)
  · exact List.mem_cons_of_mem _ (hi hx hy)

theorem addable_cons {I : List α} {q u : α} (hu : Addable I u) (hne : u ≠ q) :
    Addable (q :: I) u :=
  ⟨fun h => (List.mem_cons.mp h).elim hne hu.1,
    fun y hy => List.mem_cons_of_mem _ (hu.2 y hy)⟩

theorem missing_outside {I U : List α} {x : α} (hi : DownwardClosed I)
    (hirr : ∀ x : α, ¬ x < x) (hu : U ≠ []) (hx : Missing I U x) :
    x ∉ I ∧ x ∉ U := by
  constructor
  · intro hxi
    cases U with
    | nil => exact hu rfl
    | cons u us =>
      have h := (hx u).mpr List.mem_cons_self
      exact h.2 (hi hxi h.1)
  · exact fun hxu => hirr x ((hx x).mpr hxu).1

private theorem indicator_nonneg (p : Prop) : 0 ≤ indicator p := by
  by_cases hp : p <;> simp [indicator, hp]

omit [LT α] in
theorem tally_nonneg (X : List α) (p : α → Prop) : 0 ≤ tally X p := by
  induction X with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    change 0 ≤ indicator (p x) + tally xs p
    have := indicator_nonneg (p x)
    omega

omit [LT α] in
theorem tally_pos_of_mem {X : List α} {p : α → Prop} {x : α}
    (hmem : x ∈ X) (hp : p x) : 1 ≤ tally X p := by
  induction X with
  | nil => cases hmem
  | cons y ys ih =>
    change 1 ≤ indicator (p y) + tally ys p
    rcases List.mem_cons.mp hmem with rfl | hmem
    · have := tally_nonneg ys p
      simp only [indicator, ite_eq_left hp]
      omega
    · have := ih hmem
      have := indicator_nonneg (p y)
      omega

omit [LT α] in
theorem tally_eq_zero_of_forall_not {X : List α} {p : α → Prop}
    (h : ∀ x ∈ X, ¬ p x) : tally X p = 0 := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    change indicator (p x) + tally xs p = 0
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    simp [indicator, h x List.mem_cons_self]

omit [LT α] in
theorem tally_eq_filter_length (X : List α) (p : α → Prop) :
    tally X p = ((X.filter fun x => decide (p x)).length : Int) := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    change indicator (p x) + tally xs p = (((x :: xs).filter fun x => decide (p x)).length : Int)
    rw [ih]
    by_cases hp : p x <;> simp [indicator, hp, Int.add_comm]

/-- All points relevant to cover counts through rank `n` lie in `X`. -/
def CoversRanks (X : List α) (n : Nat) : Prop :=
  X.Nodup ∧ ∀ I : List α, I.Nodup → DownwardClosed I → I.length ≤ n →
    (∀ x ∈ I, x ∈ X) ∧ (∀ x, Addable I x → x ∈ X)

end Worley42

namespace Worley42

universe u

variable {α : Type u} [LT α]

open Classical

omit [LT α] in
private theorem tally_eq_add_sub (X : List α) (p a b c : α → Prop)
    (pointwise : ∀ x, indicator (p x) = indicator (a x) + indicator (b x) - indicator (c x)) :
    tally X p = tally X a + tally X b - tally X c := by
  induction X with
  | nil => rfl
  | cons x xs ih =>
    change indicator (p x) + tally xs p =
      (indicator (a x) + tally xs a) + (indicator (b x) + tally xs b) -
        (indicator (c x) + tally xs c)
    rw [pointwise x, ih]
    omega

omit [LT α] in
private theorem tally_eq_add (X : List α) (p a b : α → Prop)
    (pointwise : ∀ x, indicator (p x) = indicator (a x) + indicator (b x)) :
    tally X p = tally X a + tally X b := by
  have h := tally_eq_add_sub X p a b (fun _ => False) (fun x => by
    simpa [indicator] using pointwise x)
  rw [tally_eq_zero_of_forall_not (fun _ _ => id), Int.sub_zero] at h
  exact h

omit [LT α] in
private theorem tally_eq_sub (X : List α) (p a b : α → Prop)
    (pointwise : ∀ x, indicator (p x) = indicator (a x) - indicator (b x)) :
    tally X p = tally X a - tally X b := by
  have h := tally_eq_add_sub X p a (fun _ => False) b (fun x => by
    simpa [indicator] using pointwise x)
  rw [tally_eq_zero_of_forall_not (fun _ _ => id), Int.add_zero] at h
  exact h

omit [LT α] in
theorem tally_singleton {X : List α} {q : α}
    (hX : X.Nodup) (hq : q ∈ X) : tally X (fun x => x = q) = 1 := by
  induction X with
  | nil => cases hq
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hX
    change indicator (x = q) + tally xs (fun y => y = q) = 1
    rcases List.mem_cons.mp hq with heq | hq
    · subst x
      rw [tally_eq_zero_of_forall_not (p := fun y => y = q) (fun y hy heq => hx (heq ▸ hy))]
      simp [indicator]
    · have hne : x ≠ q := fun h => hx (h.symm ▸ hq)
      simp [indicator, hne, ih hxs hq]

private theorem addable_step (X : List α) {I : List α} {q : α}
    (hirr : ∀ x : α, ¬ x < x) (hi : DownwardClosed I) (hq : Addable I q) :
    A X (q :: I) = A X I + B X I [q] - tally X (fun x => x = q) := by
  unfold A B
  apply tally_eq_add_sub
  intro x
  by_cases hx : x = q
  · subst x
    have hnew : ¬ Addable (q :: I) q := fun h => h.1 List.mem_cons_self
    have hmiss : ¬ Missing I [q] q := fun h => hirr q ((h q).mpr List.mem_cons_self).1
    simp [indicator, hnew, hq, hmiss]
  · by_cases hqx : q < x
    · have hold : ¬ Addable I x := fun h => hq.1 (h.2 q hqx)
      have hiff : Addable (q :: I) x ↔ Missing I [q] x := by
        constructor
        · intro h y
          constructor
          · rintro ⟨hy, hyI⟩
            exact List.mem_cons.mpr (Or.inl ((List.mem_cons.mp (h.2 y hy)).resolve_right hyI))
          · intro hy
            have heq : y = q := by simpa using hy
            subst y
            exact ⟨hqx, hq.1⟩
        · intro h
          refine ⟨?_, ?_⟩
          · intro hm
            exact (List.mem_cons.mp hm).elim hx (fun hxi => hq.1 (hi hxi hqx))
          · intro y hy
            by_cases hyI : y ∈ I
            · exact List.mem_cons_of_mem _ hyI
            · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp ((h y).mp ⟨hy, hyI⟩)))
      simp [indicator, hx, hold, hiff]
    · have hmiss : ¬ Missing I [q] x := fun h => hqx ((h q).mpr List.mem_cons_self).1
      have hiff : Addable (q :: I) x ↔ Addable I x := by
        constructor
        · intro h
          refine ⟨fun hxi => h.1 (List.mem_cons_of_mem _ hxi), ?_⟩
          intro y hy
          exact (List.mem_cons.mp (h.2 y hy)).resolve_left (fun heq => hqx (heq ▸ hy))
        · intro h
          exact addable_cons h hx
      simp [indicator, hx, hmiss, hiff]

theorem maximal_cons {I : List α} {q x : α} (hi : DownwardClosed I) (hq : Addable I q)
    (hirr : ∀ x : α, ¬ x < x) :
    Maximal (q :: I) x ↔ x = q ∨ (Maximal I x ∧ ¬ x < q) := by
  constructor
  · intro hm
    rcases List.mem_cons.mp hm.1 with hx | hx
    · exact Or.inl hx
    · exact Or.inr ⟨⟨hx, fun y hy => hm.2 y (List.mem_cons_of_mem _ hy)⟩,
        hm.2 q List.mem_cons_self⟩
  · rintro (heq | ⟨hm, hxq⟩)
    · subst x
      exact ⟨List.mem_cons_self, fun y hy hyq =>
        (List.mem_cons.mp hy).elim (fun heq => hirr q (heq ▸ hyq))
          (fun hyI => hq.1 (hi hyI hyq))⟩
    · exact ⟨List.mem_cons_of_mem _ hm.1, fun y hy hxy =>
        (List.mem_cons.mp hy).elim (fun heq => hxq (heq ▸ hxy)) (fun hyI => hm.2 y hyI hxy)⟩

private theorem maximal_step (X : List α) {I : List α} {q : α}
    (hirr : ∀ x : α, ¬ x < x) (hi : DownwardClosed I) (hq : Addable I q) :
    M X (q :: I) = M X I + tally X (fun x => x = q) - C X I [q] := by
  unfold M C
  apply tally_eq_add_sub
  intro x
  have hbelow : BelowAll [q] x ↔ x < q := by simp [BelowAll]
  rw [maximal_cons hi hq hirr, hbelow]
  by_cases hx : x = q
  · subst x
    have hnmax : ¬ Maximal I q := fun hm => hq.1 hm.1
    simp [indicator, hnmax]
  · by_cases hm : Maximal I x <;> by_cases hlt : x < q <;> simp [indicator, hx, hm, hlt]

private theorem missing_step (X : List α) {I U : List α} {q : α} (hqU : q ∉ U) :
    B X (q :: I) U = B X I U + B X I (q :: U) := by
  unfold B
  apply tally_eq_add
  intro x
  by_cases hqx : q < x ∧ q ∉ I
  · have hold : ¬ Missing I U x := fun h => hqU ((h q).mp hqx)
    have hiff : Missing (q :: I) U x ↔ Missing I (q :: U) x := by
      constructor
      · intro h y
        by_cases hy : y = q
        · subst y
          simp [hqx.1, hqx.2]
        · simpa [hy] using h y
      · intro h y
        by_cases hy : y = q
        · subst y
          simp [hqU]
        · simpa [hy] using h y
    simp [indicator, hiff, hold]
  · have hadded : ¬ Missing I (q :: U) x := fun h => hqx ((h q).mpr List.mem_cons_self)
    have hiff : Missing (q :: I) U x ↔ Missing I U x := by
      constructor
      · intro h y
        by_cases hy : y = q
        · subst y
          simp [hqx, hqU]
        · simpa [hy] using h y
      · intro h y
        by_cases hy : y = q
        · subst y
          simp [hqU]
        · simpa [hy] using h y
    simp [indicator, hiff, hadded]

theorem below_all_cons {U : List α} {q x : α} :
    BelowAll (q :: U) x ↔ x < q ∧ BelowAll U x := by
  constructor
  · intro h
    exact ⟨h q List.mem_cons_self, fun u hu => h u (List.mem_cons_of_mem _ hu)⟩
  · rintro ⟨hq, hu⟩ y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hq
    · exact hu y hy

private theorem common_max_step (X : List α) {I U : List α} {q : α}
    (hirr : ∀ x : α, ¬ x < x) (hi : DownwardClosed I) (hq : Addable I q)
    (hne : U ≠ []) (hu : ∀ u ∈ U, Addable I u) :
    C X (q :: I) U = C X I U - C X I (q :: U) := by
  unfold C
  apply tally_eq_sub
  intro x
  have hnq : ¬ BelowAll U q := by
    intro h
    cases U with
    | nil => exact hne rfl
    | cons u us =>
      exact hq.1 ((hu u List.mem_cons_self).2 q (h u List.mem_cons_self))
  have hiff : (Maximal (q :: I) x ∧ BelowAll U x) ↔
      (Maximal I x ∧ BelowAll U x) ∧ ¬ x < q := by
    rw [maximal_cons hi hq hirr]
    constructor
    · rintro ⟨rfl | ⟨hm, hlt⟩, hb⟩
      · exact (hnq hb).elim
      · exact ⟨⟨hm, hb⟩, hlt⟩
    · rintro ⟨⟨hm, hb⟩, hlt⟩
      exact ⟨Or.inr ⟨hm, hlt⟩, hb⟩
  rw [hiff, below_all_cons]
  by_cases hm : Maximal I x <;> by_cases hb : BelowAll U x <;> by_cases hlt : x < q <;>
    simp [indicator, hm, hb, hlt]

theorem addable_of_missing {I U : List α} {x : α}
    (hi : DownwardClosed I) (hirr : ∀ x : α, ¬ x < x) (hne : U ≠ []) (hx : Missing I U x) :
    Addable (U ++ I) x := by
  obtain ⟨hnI, hnU⟩ := missing_outside hi hirr hne hx
  refine ⟨fun h => (List.mem_append.mp h).elim hnU hnI, ?_⟩
  intro y hy
  by_cases hyI : y ∈ I
  · exact List.mem_append.mpr (Or.inr hyI)
  · exact List.mem_append.mpr (Or.inl ((hx y).mp ⟨hy, hyI⟩))

theorem addable_of_missing_singleton {I : List α} {q x : α}
    (hi : DownwardClosed I) (hirr : ∀ x : α, ¬ x < x) (hx : Missing I [q] x) :
    Addable (q :: I) x :=
  addable_of_missing hi hirr (by simp) hx

private theorem ideal_of_cube {I U J : List α}
    (hi : DownwardClosed I) (hAdd : ∀ u ∈ U, Addable I u)
    (hJI : ∀ x ∈ I, x ∈ J) (hJU : ∀ x ∈ J, x ∈ I ∨ x ∈ U) : DownwardClosed J := by
  intro x y hx hy
  rcases hJU x hx with hxI | hxU
  · exact hJI y (hi hxI hy)
  · exact hJI y ((hAdd x hxU).2 y hy)

/-- Coverage through the top rank includes every point counted by `B`. -/
theorem missing_mem_of_cover {X I U : List α} {x : α} {n : Nat}
    (hirr : ∀ x : α, ¬ x < x) (hCover : CoversRanks X n)
    (hI : I.Nodup) (hi : DownwardClosed I) (hU : U.Nodup) (hne : U ≠ [])
    (hAdd : ∀ u ∈ U, Addable I u) (hSize : I.length + U.length ≤ n)
    (hx : Missing I U x) : x ∈ X := by
  have hn : (U ++ I).Nodup := List.nodup_append.mpr ⟨hU, hI, by
    intro a ha b hb heq
    exact (hAdd a ha).1 (heq.symm ▸ hb)⟩
  have hTop : DownwardClosed (U ++ I) := ideal_of_cube hi hAdd
    (fun _ hxI => List.mem_append.mpr (Or.inr hxI))
    (fun _ hx => (List.mem_append.mp hx).symm)
  have hTopSize : (U ++ I).length ≤ n := by
    simpa only [List.length_append, Nat.add_comm] using hSize
  exact (hCover.2 _ hn hTop hTopSize).2 x (addable_of_missing hi hirr hne hx)

/-- Equation (4), for a duplicate-free list of freely addable points.
The balance hypothesis is imposed only on the ideals of the cube. -/
theorem cube_difference {r : Nat → Int} {X I U : List α}
    (hirr : ∀ x : α, ¬ x < x) (hX : X.Nodup) (hI : I.Nodup) (hi : DownwardClosed I)
    (hU : U.Nodup) (hne : U ≠ []) (hAdd : ∀ u ∈ U, Addable I u) (hUX : ∀ u ∈ U, u ∈ X)
    (hBalance : ∀ J : List α, J.Nodup → (∀ x ∈ I, x ∈ J) →
      (∀ x ∈ J, x ∈ I ∨ x ∈ U) → r J.length = A X J - M X J) :
    F r I.length U.length = B X I U - (if U.length = 1 then 2 else 0) +
      (-1 : Int) ^ (U.length + 1) * C X I U := by
  induction U generalizing I with
  | nil => exact (hne rfl).elim
  | cons q U ih =>
    obtain ⟨hqU, hUtail⟩ := List.nodup_cons.mp hU
    have hq := hAdd q List.mem_cons_self
    have hqX := hUX q List.mem_cons_self
    have hIq := List.nodup_cons.mpr ⟨hq.1, hI⟩
    have hiq : DownwardClosed (q :: I) := ideal_cons hi hq
    by_cases htail : U = []
    · subst U
      have hzero := hBalance I hI (fun _ h => h) (fun _ h => Or.inl h)
      have hone := hBalance (q :: I) hIq (fun _ h => List.mem_cons_of_mem _ h) (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hx)
      have hA := addable_step X hirr hi hq
      have hM := maximal_step X hirr hi hq
      have hqCount := tally_singleton hX hqX
      change r (I.length + 1) = A X (q :: I) - M X (q :: I) at hone
      change r (I.length + 1) - r I.length = B X I [q] -
        (if (1 : Nat) = 1 then 2 else 0) + (-1 : Int) ^ (1 + 1) * C X I [q]
      have hsign : (-1 : Int) ^ (1 + 1) = 1 := by decide
      simp only [ite_true, hsign, Int.one_mul]
      omega
    · have hAddTail : ∀ u ∈ U, Addable I u := fun u hu => hAdd u (List.mem_cons_of_mem _ hu)
      have hUXTail : ∀ u ∈ U, u ∈ X := fun u hu => hUX u (List.mem_cons_of_mem _ hu)
      have hAddAfter : ∀ u ∈ U, Addable (q :: I) u := fun u hu =>
        addable_cons (hAddTail u hu) (fun heq => hqU (heq ▸ hu))
      have hOld := ih hI hi hUtail htail hAddTail hUXTail (by
        intro J hJ hIJ hJU
        exact hBalance J hJ hIJ (fun x hx =>
          (hJU x hx).imp_right (List.mem_cons_of_mem _)))
      have hNew := ih hIq hiq hUtail htail hAddAfter hUXTail (by
        intro J hJ hIJ hJU
        refine hBalance J hJ (fun x hx => hIJ x (List.mem_cons_of_mem _ hx)) ?_
        intro x hx
        rcases hJU x hx with h | h
        · rcases List.mem_cons.mp h with rfl | hI
          · exact Or.inr List.mem_cons_self
          · exact Or.inl hI
        · exact Or.inr (List.mem_cons_of_mem _ h))
      change F r (I.length + 1) U.length = _ at hNew
      change F r (I.length + 1) U.length - F r I.length U.length =
        B X I (q :: U) - (if U.length + 1 = 1 then 2 else 0) +
          (-1 : Int) ^ (U.length + 1 + 1) * C X I (q :: U)
      have hsize : U.length + 1 ≠ 1 := by
        intro h
        exact htail (List.length_eq_zero_iff.mp (by omega))
      have hsign : (-1 : Int) ^ (U.length + 1 + 1) = -((-1 : Int) ^ (U.length + 1)) := by
        rw [Int.pow_succ]
        simp
      rw [hNew, hOld, missing_step X hqU, common_max_step X hirr hi hq htail hAddTail,
        ite_eq_right hsize, Int.sub_zero, hsign, Int.neg_mul, Int.mul_sub]
      omega

/-- A rank balance verified through the top rank of the cube suffices for (4).
`CoversRanks` ensures each relevant ideal and its addable points lie in `X`. -/
theorem cube_difference_of_cover {r : Nat → Int} {X I U : List α}
    (hirr : ∀ x : α, ¬ x < x) (hCover : CoversRanks X (I.length + U.length))
    (hI : I.Nodup) (hi : DownwardClosed I) (hU : U.Nodup) (hne : U ≠ [])
    (hAdd : ∀ u ∈ U, Addable I u)
    (hBalance : ∀ J : List α, J.Nodup → DownwardClosed J → J.length ≤ I.length + U.length →
      r J.length = A X J - M X J) :
    F r I.length U.length = B X I U - (if U.length = 1 then 2 else 0) +
      (-1 : Int) ^ (U.length + 1) * C X I U := by
  refine cube_difference hirr hCover.1 hI hi hU hne hAdd ?_ ?_
  · intro u hu
    exact (hCover.2 I hI hi (by omega)).2 u (hAdd u hu)
  · intro J hJ hJI hJU
    refine hBalance J hJ (ideal_of_cube hi hAdd hJI hJU) ?_
    have hSubset : J ⊆ I ++ U := fun x hx => List.mem_append.mpr (hJU x hx)
    have hLength := hJ.length_le_of_subset hSubset
    simpa only [List.length_append] using hLength

end Worley42

/-!
# Removing and adjoining marked maximal points

The correspondence preserves membership, and hence the rank of each
duplicate-free list. The list order of an ideal carries no information.
-/

namespace Worley42

section

universe u

variable {α : Type u} [LT α]

open Classical

noncomputable def eraseMarks (I T : List α) : List α :=
  I.filter fun x => decide (x ∉ T)

def AboveAll (T : List α) (x : α) : Prop := ∀ t, t ∈ T → t < x

omit [LT α] in
theorem mem_eraseMarks {I T : List α} {x : α} :
    x ∈ eraseMarks I T ↔ x ∈ I ∧ x ∉ T := by
  simp [eraseMarks]

/-- Removing marked maxima leaves an ideal to which all the marks are addable. -/
theorem remove_marks {I T : List α} (hI : I.Nodup) (hi : DownwardClosed I) (hT : T.Nodup)
    (marks : ∀ t ∈ T, Maximal I t) :
    let J := eraseMarks I T
    J.Nodup ∧ DownwardClosed J ∧ (∀ t ∈ T, Addable J t) ∧
      List.Perm (T ++ J) I ∧ J.length + T.length = I.length := by
  let J := eraseMarks I T
  have hJ : J.Nodup := hI.sublist List.filter_sublist
  have hj : DownwardClosed J := by
    intro x y hx hlt
    have hxi := (mem_eraseMarks.mp hx).1
    exact mem_eraseMarks.mpr ⟨hi hxi hlt, fun hyT => (marks y hyT).2 x hxi hlt⟩
  have add : ∀ t ∈ T, Addable J t := by
    intro t ht
    refine ⟨fun h => (mem_eraseMarks.mp h).2 ht, ?_⟩
    intro y hy
    have hti := (marks t ht).1
    exact mem_eraseMarks.mpr ⟨hi hti hy, fun hyT => (marks y hyT).2 t hti hy⟩
  have hTI : (T ++ J).Nodup := List.nodup_append.mpr ⟨hT, hJ, by
    intro x hx y hy eq
    exact (mem_eraseMarks.mp hy).2 (eq ▸ hx)⟩
  have perm : List.Perm (T ++ J) I := (List.perm_ext_iff_of_nodup hTI hI).mpr (by
    intro x
    rw [List.mem_append, mem_eraseMarks]
    by_cases hx : x ∈ T
    · simp [hx, (marks x hx).1]
    · simp [hx])
  have len := perm.length_eq
  rw [List.length_append, Nat.add_comm] at len
  exact ⟨hJ, hj, add, perm, len⟩

/-- Adjoining freely addable points makes them maximal. Erasing them recovers
the starting list in its original order. -/
theorem adjoin_marks {J T : List α} (hJ : J.Nodup) (hj : DownwardClosed J) (hT : T.Nodup)
    (add : ∀ t ∈ T, Addable J t) :
    (T ++ J).Nodup ∧ DownwardClosed (T ++ J) ∧ (∀ t ∈ T, Maximal (T ++ J) t) ∧
      eraseMarks (T ++ J) T = J := by
  refine ⟨List.nodup_append.mpr ⟨hT, hJ, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx y hy eq
    exact (add x hx).1 (eq.symm ▸ hy)
  · intro x y hx hy
    refine List.mem_append.mpr (Or.inr ?_)
    exact (List.mem_append.mp hx).elim (fun ht => (add x ht).2 y hy) (fun hxi => hj hxi hy)
  · intro t ht
    refine ⟨List.mem_append.mpr (Or.inl ht), ?_⟩
    intro y hy hty
    exact (add t ht).1
      ((List.mem_append.mp hy).elim (fun hyT => (add y hyT).2 t hty)
        (fun hyJ => hj hyJ hty))
  · have kill : T.filter (fun x => decide (x ∉ T)) = [] := List.filter_eq_nil_iff.mpr (by
      intro x hx
      simp [hx])
    have keep : J.filter (fun x => decide (x ∉ T)) = J := List.filter_eq_self.mpr (by
      intro x hx
      exact decide_eq_true (fun ht => (add x ht).1 hx))
    simp only [eraseMarks, List.filter_append, kill, keep, List.nil_append]

/-- A point is in the pool over the marked set exactly when the marked set
is its full set of missing predecessors at the smaller ideal. -/
theorem missing_iff_addable_above {I J T : List α} {x : α}
    (hirr : ∀ x : α, ¬ x < x) (hj : DownwardClosed J) (hne : T ≠ [])
    (whole : ∀ y, y ∈ I ↔ y ∈ J ∨ y ∈ T) (disjoint : ∀ t ∈ T, t ∉ J) :
    Missing J T x ↔ Addable I x ∧ AboveAll T x := by
  constructor
  · intro hx
    have outside := missing_outside hj hirr hne hx
    refine ⟨⟨fun h => ((whole x).mp h).elim outside.1 outside.2, ?_⟩, ?_⟩
    · intro y hy
      by_cases hJ : y ∈ J
      · exact (whole y).mpr (Or.inl hJ)
      · exact (whole y).mpr (Or.inr ((hx y).mp ⟨hy, hJ⟩))
    · exact fun t ht => ((hx t).mpr ht).1
  · rintro ⟨add, above⟩ y
    exact ⟨fun h => ((whole y).mp (add.2 y h.1)).resolve_left h.2,
      fun ht => ⟨above y ht, disjoint y ht⟩⟩

theorem marked_missing_iff {I T : List α} {x : α}
    (hirr : ∀ x : α, ¬ x < x) (hi : DownwardClosed I) (hne : T ≠ [])
    (marks : ∀ t ∈ T, Maximal I t) :
    Missing (eraseMarks I T) T x ↔ Addable I x ∧ AboveAll T x := by
  apply missing_iff_addable_above hirr ?_ hne ?_ ?_
  · intro a b ha hba
    have hai := (mem_eraseMarks.mp ha).1
    exact mem_eraseMarks.mpr ⟨hi hai hba, fun hb => (marks b hb).2 a hai hba⟩
  · intro y
    rw [mem_eraseMarks]
    by_cases hy : y ∈ T
    · simp [hy, (marks y hy).1]
    · simp [hy]
  · exact fun t ht h => (mem_eraseMarks.mp h).2 ht

/-- A list of upper points covers all marked maxima precisely when each of
its members has the same set of missing predecessors after erasing the marks. -/
theorem marked_lists_iff {I T U : List α}
    (hirr : ∀ x : α, ¬ x < x) (hi : DownwardClosed I) (hne : T ≠ [])
    (marks : ∀ t ∈ T, Maximal I t) :
    (∀ x ∈ U, Missing (eraseMarks I T) T x) ↔
      (∀ x ∈ U, Addable I x) ∧ (∀ t ∈ T, ∀ x ∈ U, t < x) := by
  constructor
  · intro h
    exact ⟨fun x hx => ((marked_missing_iff hirr hi hne marks).mp (h x hx)).1,
      fun t ht x hx => ((marked_missing_iff hirr hi hne marks).mp (h x hx)).2 t ht⟩
  · rintro ⟨add, above⟩ x hx
    exact (marked_missing_iff hirr hi hne marks).mpr ⟨add x hx, fun t ht => above t ht x hx⟩

/-- The number of possible upper points in the marked pair is exactly the
term obtained from equation (4) at the smaller ideal. -/
theorem marked_pool_size {r : Nat → Int} {X I T : List α}
    (hirr : ∀ x : α, ¬ x < x) (covered : CoversRanks X I.length)
    (balance : ∀ J : List α, J.Nodup → DownwardClosed J → J.length ≤ I.length →
      r J.length = A X J - M X J)
    (hI : I.Nodup) (hi : DownwardClosed I) (hT : T.Nodup) (hne : T ≠ [])
    (marks : ∀ t ∈ T, Maximal I t) :
    tally X (fun x => Addable I x ∧ AboveAll T x) =
      F r (I.length - T.length) T.length + (if T.length = 1 then 2 else 0) +
        (-1 : Int) ^ T.length * C X (eraseMarks I T) T := by
  obtain ⟨hJ, hj, add, _, len⟩ := remove_marks hI hi hT marks
  have eqn := cube_difference_of_cover hirr (len.symm ▸ covered) hJ hj hT hne add
    (len.symm ▸ balance)
  have count : tally X (fun x => Addable I x ∧ AboveAll T x) = B X (eraseMarks I T) T := by
    unfold B
    congr 1
    funext x
    exact propext (marked_missing_iff hirr hi hne marks).symm
  have length_sub : (eraseMarks I T).length = I.length - T.length := by omega
  rw [Int.pow_succ, Int.mul_neg, Int.mul_one, Int.neg_mul, length_sub] at eqn
  rw [count]
  omega

end

end Worley42

/-!
# Reserved addable points in Worley's Problem 42

A finite list of points suffices to construct the initial reserve and extend
it to a given rank. The reserve is kept fixed during those extensions.
-/

namespace Worley42

section

universe u

variable {α : Type u} [LT α]

open Classical

private noncomputable def pointsWhere (X : List α) (P : α → Prop) : List α :=
  X.filter fun x => decide (P x)

omit [LT α] in
private theorem mem_pointsWhere {X : List α} {P : α → Prop} {x : α} :
    x ∈ pointsWhere X P ↔ x ∈ X ∧ P x := by
  simp [pointsWhere]

omit [LT α] in
private theorem pointsWhere_nodup {X : List α} (hX : X.Nodup) (P : α → Prop) :
    (pointsWhere X P).Nodup :=
  hX.sublist List.filter_sublist

omit [LT α] in
private theorem tally_eq_length_pointsWhere (X : List α) (P : α → Prop) :
    tally X P = ((pointsWhere X P).length : Int) :=
  tally_eq_filter_length X P

/-- Select at most one witness for each entry of `P`, keeping only distinct
witnesses. The selection covers every entry admitting a witness in `U`. -/
private theorem select_cover (P U : List α) :
    ∃ S : List α, S.Nodup ∧ S ⊆ U ∧ S.length ≤ P.length ∧
      ∀ p ∈ P, (∃ u ∈ U, p < u) → ∃ v ∈ S, p < v := by
  classical
  induction P with
  | nil => exact ⟨[], List.nodup_nil, List.nil_subset _, Nat.le_refl _, by simp⟩
  | cons p P ih =>
    obtain ⟨S, hnodup, hsub, hlen, hcover⟩ := ih
    by_cases hp : ∃ u ∈ U, p < u
    · obtain ⟨u, hu, hpu⟩ := hp
      by_cases hmem : u ∈ S
      · refine ⟨S, hnodup, hsub, by simpa using Nat.le_succ_of_le hlen, ?_⟩
        intro q hq hex
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨u, hmem, hpu⟩
        · exact hcover q hq hex
      · refine ⟨u :: S, List.nodup_cons.mpr ⟨hmem, hnodup⟩, ?_, by simpa using hlen, ?_⟩
        · intro v hv
          rcases List.mem_cons.mp hv with rfl | hv
          · exact hu
          · exact hsub hv
        · intro q hq hex
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨u, List.mem_cons_self, hpu⟩
          · obtain ⟨v, hv, hqv⟩ := hcover q hq hex
            exact ⟨v, List.mem_cons_of_mem _ hv, hqv⟩
    · refine ⟨S, hnodup, hsub, by simpa using Nat.le_succ_of_le hlen, ?_⟩
      intro q hq hex
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (hp hex).elim
      · exact hcover q hq hex

private theorem exists_maximal {I : List α} (hI : 0 < I.length)
    (hirr : ∀ x : α, ¬ x < x) (htrans : ∀ {x y z : α}, x < y → y < z → x < z) :
    ∃ p, Maximal I p := by
  classical
  induction I with
  | nil => simp at hI
  | cons x xs ih =>
    by_cases hx : ∃ y ∈ xs, x < y
    · obtain ⟨y, hy, hxy⟩ := hx
      obtain ⟨p, hp⟩ := ih (List.length_pos_of_mem hy)
      refine ⟨p, List.mem_cons_of_mem _ hp.1, ?_⟩
      intro q hq hpq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hp.2 y hy (htrans hpq hxy)
      · exact hp.2 q hq hpq
    · refine ⟨x, List.mem_cons_self, ?_⟩
      intro q hq hxq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact hirr _ hxq
      · exact hx ⟨q, hq, hxq⟩

private def HoldsReserve (X J E : List α) (h : Nat) : Prop :=
  E.Nodup ∧ E.length = h ∧ ∀ u ∈ E, u ∈ X ∧ Addable J u ∧
    ∀ p, Maximal J p → ¬ p < u

/-- Cover the old maxima that lie below addable points. The surviving addable
points have no current maximum below them. -/
private theorem reserve_seed {X I : List α} {h : Nat}
    (hX : X.Nodup) (hI : I.Nodup) (hi : DownwardClosed I) (hsub : I ⊆ X)
    (hbudget : (h : Int) ≤ A X I - M X I) :
    ∃ J E, J.Nodup ∧ DownwardClosed J ∧ I.length ≤ J.length ∧ J.length ≤ 2 * I.length ∧
      HoldsReserve X J E h := by
  classical
  let P := pointsWhere X (Maximal I)
  let U := pointsWhere X (Addable I)
  have hP : P.length ≤ I.length :=
    (pointsWhere_nodup hX _).length_le_of_subset fun _ hp => (mem_pointsWhere.mp hp).2.1
  have hU : U.Nodup := pointsWhere_nodup hX _
  have hcount : (h : Int) ≤ (U.length : Int) - (P.length : Int) := by
    simpa only [A, M, tally_eq_length_pointsWhere] using hbudget
  obtain ⟨S, hS, hSU, hsP, hcover⟩ := select_cover P U
  let J := S ++ I
  let R := pointsWhere U fun u => u ∉ S
  have hJ : J.Nodup := by
    refine List.nodup_append.mpr ⟨hS, hI, ?_⟩
    intro q hq z hz heq
    subst z
    exact (mem_pointsWhere.mp (hSU hq)).2.1 hz
  have hj : DownwardClosed J := by
    intro q p hq hpq
    apply List.mem_append_right
    rcases List.mem_append.mp hq with hq | hq
    · exact (mem_pointsWhere.mp (hSU hq)).2.2 p hpq
    · exact hi hq hpq
  have hsubset : U ⊆ S ++ R := by
    intro u hu
    by_cases hus : u ∈ S
    · exact List.mem_append_left _ hus
    · exact List.mem_append_right _ (mem_pointsWhere.mpr ⟨hu, hus⟩)
  have hpartition := hU.length_le_of_subset hsubset
  rw [List.length_append] at hpartition
  have hR : h ≤ R.length := by omega
  have hlen : J.length = S.length + I.length := List.length_append
  refine ⟨J, R.take h, hJ, hj, by omega, by omega, ?_⟩
  refine ⟨(pointsWhere_nodup hU _).sublist (List.take_sublist _ _),
    List.length_take_of_le hR, ?_⟩
  intro u hu
  obtain ⟨huU, huS⟩ := mem_pointsWhere.mp (List.mem_of_mem_take hu)
  obtain ⟨huX, huI⟩ := mem_pointsWhere.mp huU
  refine ⟨huX, ⟨fun hum => (List.mem_append.mp hum).elim huS huI.1,
    fun p hpu => List.mem_append_right _ (huI.2 p hpu)⟩, ?_⟩
  intro p hp hpu
  have hpI := huI.2 p hpu
  have hp0 : Maximal I p :=
    ⟨hpI, fun q hq => hp.2 q (List.mem_append_right _ hq)⟩
  obtain ⟨v, hvS, hpv⟩ := hcover p (mem_pointsWhere.mpr ⟨hsub hpI, hp0⟩) ⟨u, huU, hpu⟩
  exact hp.2 v (List.mem_append_left _ hvS) hpv

/-- A nonempty ideal has a maximal point to count in the cover difference,
so at least one addable point lies outside the fixed reserve. -/
private theorem reserve_step {X J E : List α} {h : Nat}
    (hirr : ∀ x : α, ¬ x < x) (htrans : ∀ {x y z : α}, x < y → y < z → x < z)
    (hX : X.Nodup) (hJ : J.Nodup) (hj : DownwardClosed J) (hsub : J ⊆ X)
    (hne : 0 < J.length) (hbudget : (h : Int) ≤ A X J - M X J)
    (hE : HoldsReserve X J E h) :
    ∃ v, (v :: J).Nodup ∧ DownwardClosed (v :: J) ∧ HoldsReserve X (v :: J) E h := by
  classical
  obtain ⟨p, hp⟩ := exists_maximal hne hirr htrans
  have hM : 1 ≤ M X J := tally_pos_of_mem (hsub hp.1) hp
  let U := pointsWhere X (Addable J)
  have htally : A X J = (U.length : Int) := tally_eq_length_pointsWhere _ _
  have hlarger : E.length < U.length := by
    have hlen := hE.2.1
    omega
  have hout : ∃ v ∈ U, v ∉ E := by
    apply Classical.byContradiction
    intro hnone
    apply (Nat.not_le_of_lt hlarger) ((pointsWhere_nodup hX _).length_le_of_subset ?_)
    intro v hv
    exact Classical.byContradiction fun hvE => hnone ⟨v, hv, hvE⟩
  obtain ⟨v, hv, hvE⟩ := hout
  have hvAdd := (mem_pointsWhere.mp hv).2
  refine ⟨v, List.nodup_cons.mpr ⟨hvAdd.1, hJ⟩, ideal_cons hj hvAdd,
    hE.1, hE.2.1, ?_⟩
  intro u hu
  obtain ⟨huX, huAdd, huMax⟩ := hE.2.2 u hu
  refine ⟨huX, addable_cons huAdd (fun heq => hvE (heq ▸ hu)), ?_⟩
  intro p hpm hpu
  exact huMax p ⟨huAdd.2 p hpu, fun q hq => hpm.2 q (List.mem_cons_of_mem _ hq)⟩ hpu

/-- Starting from a nonempty ideal of rank `k`, a reserve of size `h` exists
at each target rank from `2 * k` through the end of the covered prefix. -/
theorem reserveAtRank {X I : List α} {r : Nat → Int} {h k s N : Nat}
    (hirr : ∀ x : α, ¬ x < x) (htrans : ∀ {x y z : α}, x < y → y < z → x < z)
    (hX : CoversRanks X N)
    (hcount : ∀ J : List α, J.Nodup → DownwardClosed J → J.length ≤ N →
      r J.length = A X J - M X J)
    (hpositive : ∀ n, k ≤ n → n ≤ N → (h : Int) ≤ r n)
    (hI : I.Nodup) (hi : DownwardClosed I) (hsize : I.length = k) (hk : 0 < k)
    (hs : 2 * k ≤ s) (hsN : s ≤ N) :
    ∃ (J E : List α), J.Nodup ∧ DownwardClosed J ∧ J.length = s ∧ E.Nodup ∧ E.length = h ∧
      ∀ u ∈ E, u ∈ X ∧ Addable J u ∧ ∀ p, Maximal J p → ¬ p < u := by
  have hbudget (J : List α) (hJ : J.Nodup) (hj : DownwardClosed J) (hlo : k ≤ J.length)
      (hhi : J.length ≤ N) : (h : Int) ≤ A X J - M X J :=
    hcount J hJ hj hhi ▸ hpositive J.length hlo hhi
  obtain ⟨J, E, hJ, hj, hJlo, hJhi, hE⟩ := reserve_seed hX.1 hI hi
    (hX.2 I hI hi (by omega)).1 (hbudget I hI hi (by omega) (by omega))
  have advance (t : Nat) (K : List α) (hK : K.Nodup) (hki : DownwardClosed K)
      (hKlo : k ≤ K.length) (hKhi : K.length + t ≤ N) (hKE : HoldsReserve X K E h) :
      ∃ L, L.Nodup ∧ DownwardClosed L ∧ L.length = K.length + t ∧ HoldsReserve X L E h := by
    induction t generalizing K with
    | zero => exact ⟨K, hK, hki, (Nat.add_zero _).symm, hKE⟩
    | succ t ih =>
      have hKN : K.length ≤ N := by omega
      obtain ⟨v, hvK, hvki, hvE⟩ := reserve_step hirr htrans hX.1 hK hki
        (hX.2 K hK hki hKN).1 (by omega) (hbudget K hK hki hKlo hKN) hKE
      obtain ⟨L, hL, hli, hLsize, hLE⟩ :=
        ih (v :: K) hvK hvki (by simp; omega) (by simp; omega) hvE
      exact ⟨L, hL, hli, by simp at hLsize; omega, hLE⟩
  obtain ⟨L, hL, hli, hLsize, hLE⟩ :=
    advance (s - J.length) J hJ hj (by omega) (by omega) hE
  exact ⟨L, E, hL, hli, by omega, hLE⟩

end

end Worley42

/-!
# Nonnegative third differences on finite rank intervals

Full batches of addable points replenish the supply as long as the rank
balance is nonnegative. A partial batch keeps some original points addable
and puts the other members of the batch among the new maxima.
-/

namespace Worley42

section

universe u

variable {α : Type u} [LT α]

open Classical

private theorem batch_choose {X I : List α} {m : Nat} (hX : X.Nodup)
    (enough : (m : Int) ≤ A X I) :
    ∃ U : List α, U.Nodup ∧ U.length = m ∧ ∀ x ∈ U, x ∈ X ∧ Addable I x := by
  let L := X.filter fun x => decide (Addable I x)
  have hCount : A X I = (L.length : Int) := tally_eq_filter_length _ _
  rw [hCount] at enough
  have hLen : m ≤ L.length := by omega
  have hL : L.Nodup := hX.sublist List.filter_sublist
  refine ⟨L.take m, hL.sublist (List.take_sublist m L), List.length_take_of_le hLen, ?_⟩
  intro x hx
  have hxL : x ∈ L := List.mem_of_mem_take hx
  simpa [L] using hxL

omit [LT α] in
private theorem batch_tally_lower {X U : List α} {p : α → Prop}
    (hU : U.Nodup) (hSub : ∀ x ∈ U, x ∈ X ∧ p x) : (U.length : Int) ≤ tally X p := by
  rw [tally_eq_filter_length]
  have h : U ⊆ X.filter (fun x => decide (p x)) := by
    intro x hx
    simpa using hSub x hx
  have := hU.length_le_of_subset h
  omega

private theorem batch_adjoin {I U : List α} (hI : I.Nodup) (hi : DownwardClosed I) (hU : U.Nodup)
    (add : ∀ x ∈ U, Addable I x) :
    (U ++ I).Nodup ∧ DownwardClosed (U ++ I) ∧ ∀ x ∈ U, Maximal (U ++ I) x := by
  refine ⟨List.nodup_append.mpr ⟨hU, hI, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    exact (add x hx).1 (hxy.symm ▸ hy)
  · intro x y hx hy
    refine List.mem_append.mpr (Or.inr ?_)
    exact (List.mem_append.mp hx).elim (fun hu => (add x hu).2 y hy) (fun hxi => hi hxi hy)
  · intro x hx
    refine ⟨List.mem_append.mpr (Or.inl hx), ?_⟩
    intro y hy hxy
    exact (add x hx).1
      ((List.mem_append.mp hy).elim (fun hu => (add y hu).2 x hxy) (fun hyi => hi hyi hxy))

private theorem batch_addable_away {I U : List α} {x : α}
    (hx : Addable I x) (away : x ∉ U) : Addable (U ++ I) x :=
  ⟨fun h => (List.mem_append.mp h).elim away hx.1,
    fun y hy => List.mem_append.mpr (Or.inr (hx.2 y hy))⟩

omit [LT α] in
private theorem batch_split {U : List α} (hU : U.Nodup) (k : Nat) :
    (U.take k).Nodup ∧ (U.drop k).Nodup ∧ ∀ x ∈ U.drop k, x ∉ U.take k := by
  have h : (U.take k ++ U.drop k).Nodup := by simpa
  obtain ⟨hl, hr, hd⟩ := List.nodup_append.mp h
  exact ⟨hl, hr, fun x hx hxl => hd x hxl x hx rfl⟩

private theorem batch_cube {r : Nat → Int} {X I U : List α} {N : Nat}
    (hirr : ∀ x : α, ¬ x < x) (covered : CoversRanks X N)
    (balance : ∀ J : List α, J.Nodup → DownwardClosed J → J.length ≤ N →
      r J.length = A X J - M X J)
    (hI : I.Nodup) (hi : DownwardClosed I) (hU : U.Nodup) (hne : U ≠ [])
    (add : ∀ x ∈ U, Addable I x) (rank : I.length + U.length ≤ N) :
    F r I.length U.length = B X I U - (if U.length = 1 then 2 else 0) +
      (-1 : Int) ^ (U.length + 1) * C X I U :=
  cube_difference_of_cover hirr ⟨covered.1, fun J hJ hj hjlen =>
    covered.2 J hJ hj (Nat.le_trans hjlen rank)⟩ hI hi hU hne add
    (fun J hJ hj hjlen => balance J hJ hj (Nat.le_trans hjlen rank))

private theorem third_of_batch {r : Nat → Int} {X I U : List α} {N : Nat}
    (hirr : ∀ x : α, ¬ x < x) (covered : CoversRanks X N)
    (balance : ∀ J : List α, J.Nodup → DownwardClosed J → J.length ≤ N →
      r J.length = A X J - M X J)
    (hI : I.Nodup) (hi : DownwardClosed I) (hU : U.Nodup) (len : U.length = 3)
    (add : ∀ x ∈ U, Addable I x) (rank : I.length + 3 ≤ N) :
    0 ≤ F r I.length 3 := by
  have hne : U ≠ [] := by
    intro h
    simp [h] at len
  have h := batch_cube hirr covered balance hI hi hU hne add (by simpa [len] using rank)
  rw [len] at h
  have hsign : (-1 : Int) ^ (3 + 1) = 1 := by decide
  have hnot : (3 : Nat) ≠ 1 := by decide
  simp only [ite_eq_right hnot, Int.sub_zero, hsign, Int.one_mul] at h
  have hB : 0 ≤ B X I U := tally_nonneg _ _
  have hC : 0 ≤ C X I U := tally_nonneg _ _
  omega

/-- Three available addable points suffice for a nonnegative third difference. -/
theorem third_of_high {r : Nat → Int} {X I : List α} {N : Nat}
    (hirr : ∀ x : α, ¬ x < x) (covered : CoversRanks X N)
    (balance : ∀ J : List α, J.Nodup → DownwardClosed J → J.length ≤ N →
      r J.length = A X J - M X J)
    (hI : I.Nodup) (hi : DownwardClosed I) (high : 3 ≤ r I.length) (rank : I.length + 3 ≤ N) :
    0 ≤ F r I.length 3 := by
  have hbal := balance I hI hi (by omega)
  have hM : 0 ≤ M X I := tally_nonneg _ _
  have enough : (3 : Int) ≤ A X I := by omega
  obtain ⟨U, hU, len, add⟩ := batch_choose covered.1 enough
  exact third_of_batch hirr covered balance hI hi hU len (fun x hx => (add x hx).2) rank

/-- A single addable point bounds the first difference below by minus two. -/
theorem first_lower {r : Nat → Int} {X I : List α} {N : Nat}
    (hirr : ∀ x : α, ¬ x < x) (covered : CoversRanks X N)
    (balance : ∀ J : List α, J.Nodup → DownwardClosed J → J.length ≤ N →
      r J.length = A X J - M X J)
    (hI : I.Nodup) (hi : DownwardClosed I) (rank : I.length + 1 ≤ N)
    (addable : ∃ q, Addable I q) : -2 ≤ F r I.length 1 := by
  obtain ⟨q, hq⟩ := addable
  have h := batch_cube (U := [q]) hirr covered balance hI hi (by simp) (by simp)
    (by simpa using hq) (by simpa using rank)
  change F r I.length 1 = B X I [q] -
    (if (1 : Nat) = 1 then 2 else 0) + (-1 : Int) ^ (1 + 1) * C X I [q] at h
  have hsign : (-1 : Int) ^ (1 + 1) = 1 := by decide
  simp only [ite_true, hsign, Int.one_mul] at h
  have hB : 0 ≤ B X I [q] := tally_nonneg _ _
  have hC : 0 ≤ C X I [q] := tally_nonneg _ _
  omega

/-- A large initial balance supplies enough freely addable points slightly
beyond an interval of nonnegative balances. -/
theorem batch_window {r : Nat → Int} {X I : List α} {K start s N : Nat}
    (hirr : ∀ x : α, ¬ x < x) (covered : CoversRanks X N)
    (balance : ∀ J : List α, J.Nodup → DownwardClosed J → J.length ≤ N →
      r J.length = A X J - M X J)
    (hI : I.Nodup) (hi : DownwardClosed I) (size : I.length = start)
    (first : (6 * (K : Int) + 32) ≤ r start) (hs : start ≤ s)
    (positive : ∀ t, start ≤ t → t ≤ s → 0 ≤ r t)
    (u : Nat) (hu : s ≤ u) (hw : u ≤ s + 2 * K + 10) (rank : u + 3 ≤ N) :
    0 ≤ F r u 3 := by
  let H := 6 * K + 32
  have hH : 0 < H := by simp [H]
  have hbal := balance I hI hi (by omega)
  rw [size] at hbal
  have hM : 0 ≤ M X I := tally_nonneg _ _
  have init : (H : Int) ≤ A X I := by
    dsimp [H]
    omega
  have blocks : ∀ k : Nat, start + k * H ≤ s →
      ∃ J : List α, J.Nodup ∧ DownwardClosed J ∧ J.length = start + k * H ∧ (H : Int) ≤ A X J := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨I, hI, hi, by simpa, init⟩
    | succ k ih =>
      intro bound
      have step : start + (k + 1) * H = start + k * H + H := by
        rw [Nat.succ_mul, Nat.add_assoc]
      obtain ⟨J, hJ, hIdeal, len, enough⟩ := ih (by omega)
      obtain ⟨U, hU, hULen, add⟩ := batch_choose covered.1 enough
      obtain ⟨hnew, hinew, hmax⟩ := batch_adjoin hJ hIdeal hU (fun x hx => (add x hx).2)
      have newLen : (U ++ J).length = start + (k + 1) * H := by
        simp [hULen, len, step, Nat.add_comm H]
      have nmax : (H : Int) ≤ M X (U ++ J) := by
        rw [← hULen]
        exact batch_tally_lower hU (fun x hx => ⟨(add x hx).1, hmax x hx⟩)
      have hnewbal := balance (U ++ J) hnew hinew (by omega)
      have hnewpos := positive (U ++ J).length (by omega) (by omega)
      exact ⟨U ++ J, hnew, hinew, newLen, by omega⟩
  let q := (s - start) / H
  have hq : q * H ≤ s - start := Nat.div_mul_le_self _ _
  obtain ⟨J, hJ, hj, hlen, enough⟩ := blocks q (by omega)
  let t := s - J.length
  have ht : t < H := by
    have hmod := Nat.mod_lt (s - start) hH
    have hdiv := Nat.mod_add_div (s - start) H
    rw [Nat.mul_comm H] at hdiv
    change (s - start) % H + q * H = s - start at hdiv
    omega
  obtain ⟨U, hU, hULen, add⟩ := batch_choose covered.1 enough
  let P := U.take t
  let R := U.drop t
  obtain ⟨hP, hR, haway⟩ := batch_split hU t
  have hPLen : P.length = t := List.length_take_of_le (by omega)
  have hRLen : R.length = H - t := by simp [R, hULen]
  let L := P ++ J
  obtain ⟨hL, hl, hmax⟩ := batch_adjoin hJ hj hP
    (fun x hx => (add x (List.mem_of_mem_take hx)).2)
  have hLLen : L.length = s := by
    change (P ++ J).length = s
    simp only [List.length_append, hPLen]
    omega
  have hleft : (P.length : Int) ≤ M X L :=
    batch_tally_lower hP (fun x hx => ⟨(add x (List.mem_of_mem_take hx)).1, hmax x hx⟩)
  have hright : (R.length : Int) ≤ A X L :=
    batch_tally_lower hR (fun x hx =>
      ⟨(add x (List.mem_of_mem_drop hx)).1,
        batch_addable_away (add x (List.mem_of_mem_drop hx)).2 (haway x hx)⟩)
  have hLbal := balance L hL hl (by omega)
  have hLpos := positive s hs (Nat.le_refl s)
  have hEnough : ((u - s + 3 : Nat) : Int) ≤ A X L := by
    rw [hLLen] at hLbal
    dsimp [H] at hRLen ht
    omega
  obtain ⟨V, hV, hVLen, Vadd⟩ := batch_choose covered.1 hEnough
  let E := V.take (u - s)
  let W := V.drop (u - s)
  obtain ⟨hE, hW, hsep⟩ := batch_split hV (u - s)
  obtain ⟨hEL, hel, _⟩ := batch_adjoin hL hl hE
    (fun x hx => (Vadd x (List.mem_of_mem_take hx)).2)
  have eLen : E.length = u - s := List.length_take_of_le (by omega)
  have wLen : W.length = 3 := by simp [W, hVLen]
  have elLen : (E ++ L).length = u := by simp only [List.length_append, eLen, hLLen]; omega
  have Wadd : ∀ x ∈ W, Addable (E ++ L) x := fun x hx =>
    batch_addable_away (Vadd x (List.mem_of_mem_drop hx)).2 (hsep x hx)
  have erank : (E ++ L).length + 3 ≤ N := by rwa [elLen]
  have hthird := third_of_batch (I := E ++ L) (U := W) hirr covered balance hEL hel hW wLen
    Wadd erank
  rwa [elLen] at hthird

end

end Worley42

/-!
# Difference bounds from reserved addable points

The ideal and its addable points are supplied by the reserve construction.
Only cover counts through the largest rank in each cube are used.
-/

namespace Worley42

universe u

variable {α : Type u} [LT α]
variable {r : Nat → Int} {X I : List α} {N : Nat}

private theorem cube_from_ranks {U : List α}
    (hirr : ∀ x : α, ¬ x < x) (covered : CoversRanks X N)
    (balance : ∀ J : List α, J.Nodup → DownwardClosed J → J.length ≤ N →
      r J.length = A X J - M X J)
    (hI : I.Nodup) (hi : DownwardClosed I) (hU : U.Nodup) (nonempty : U ≠ [])
    (addable : ∀ x ∈ U, Addable I x) (rank : I.length + U.length ≤ N) :
    F r I.length U.length = B X I U - (if U.length = 1 then 2 else 0) +
      (-1 : Int) ^ (U.length + 1) * C X I U := by
  have smaller : CoversRanks X (I.length + U.length) :=
    ⟨covered.1, fun J hJ hiJ hlen => covered.2 J hJ hiJ (Nat.le_trans hlen rank)⟩
  exact cube_difference_of_cover hirr smaller hI hi hU nonempty addable
    (fun J hJ hiJ hlen => balance J hJ hiJ (Nat.le_trans hlen rank))

private theorem C_zero_of_inactive {U : List α} {e : α}
    (mem : e ∈ U) (inactive : ∀ p, Maximal I p → ¬ p < e) : C X I U = 0 :=
  tally_eq_zero_of_forall_not (fun p _ h => inactive p h.1 (h.2 e mem))

/-- A pair of distinct addable points gives nonnegative second difference
when one has no maximal predecessor in the ideal. -/
theorem second_difference_of_inactive {e f : α}
    (hirr : ∀ x : α, ¬ x < x) (covered : CoversRanks X N)
    (balance : ∀ J : List α, J.Nodup → DownwardClosed J → J.length ≤ N →
      r J.length = A X J - M X J)
    (hI : I.Nodup) (hi : DownwardClosed I) (he : Addable I e) (hf : Addable I f)
    (hne : e ≠ f) (inactive : ∀ p, Maximal I p → ¬ p < e)
    (rank : I.length + 2 ≤ N) : 0 ≤ F r I.length 2 := by
  have addable : ∀ x ∈ [e, f], Addable I x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · have : x = f := List.mem_singleton.mp hx
      exact this.symm ▸ hf
  have identity := cube_from_ranks hirr covered balance hI hi (U := [e, f])
    (by simp [hne]) (by simp) addable rank
  have zero : C X I [e, f] = 0 := C_zero_of_inactive List.mem_cons_self inactive
  have nonneg : 0 ≤ B X I [e, f] := tally_nonneg _ _
  simp only [List.length_cons, List.length_nil, zero, Int.mul_zero, Int.add_zero] at identity
  change F r I.length 2 = B X I [e, f] - (if (2 : Nat) = 1 then 2 else 0) at identity
  rw [ite_eq_right (by decide : (2 : Nat) ≠ 1), Int.sub_zero] at identity
  omega

private theorem odd_sign {m : Nat} (odd : m % 2 = 1) :
    (-1 : Int) ^ (m + 1) = 1 := by
  have even : m + 1 = 2 * ((m + 1) / 2) := by omega
  rw [even, Int.pow_mul]
  change (1 : Int) ^ ((m + 1) / 2) = 1
  exact Int.one_pow

/-- At `e :: I`, odd orders use only new addable points, so `e` is a common
maximal predecessor. Even orders include `f`, which has no maximal predecessor. -/
theorem higher_difference_of_inactive {e f : α} {m : Nat}
    (hirr : ∀ x : α, ¬ x < x) (covered : CoversRanks X N)
    (balance : ∀ J : List α, J.Nodup → DownwardClosed J → J.length ≤ N →
      r J.length = A X J - M X J)
    (hI : I.Nodup) (hi : DownwardClosed I) (he : Addable I e) (hf : Addable I f)
    (hne : e ≠ f) (eInactive : ∀ p, Maximal I p → ¬ p < e)
    (fInactive : ∀ p, Maximal I p → ¬ p < f)
    (hm : 2 ≤ m) (width : (m : Int) ≤ F r I.length 1 + 2)
    (rank : I.length + 1 + m ≤ N) : (↑(m % 2) : Int) ≤ F r (I.length + 1) m := by
  classical
  have single := cube_from_ranks hirr covered balance hI hi (U := [e])
    (by simp) (by simp) (by simpa using he) (by change I.length + 1 ≤ N; omega)
  have zero : C X I [e] = 0 := C_zero_of_inactive List.mem_cons_self eInactive
  simp only [List.length_cons, List.length_nil, zero, Int.mul_zero, Int.add_zero] at single
  change F r I.length 1 = B X I [e] - 2 at single
  let added := X.filter (fun x => decide (Missing I [e] x))
  have addedLength : B X I [e] = (added.length : Int) :=
    tally_eq_filter_length X (Missing I [e])
  have enough : m ≤ added.length := by omega
  have addedNodup : added.Nodup := List.Nodup.sublist List.filter_sublist covered.1
  have memAdded : ∀ x ∈ added, Missing I [e] x := fun x hx =>
    of_decide_eq_true ((List.mem_filter.mp hx).2)
  have newNodup : (e :: I).Nodup := List.nodup_cons.mpr ⟨he.1, hI⟩
  have newIdeal : DownwardClosed (e :: I) := ideal_cons hi he
  have eMax : Maximal (e :: I) e := (maximal_cons hi he hirr).2 (Or.inl rfl)
  have fAdd : Addable (e :: I) f := addable_cons hf (Ne.symm hne)
  have fStillInactive : ∀ p, Maximal (e :: I) p → ¬ p < f := by
    intro p hMax hpf
    rcases (maximal_cons hi he hirr).1 hMax with equal | ⟨oldMax, _⟩
    · rw [equal] at hpf
      exact he.1 (hf.2 e hpf)
    · exact fInactive p oldMax hpf
  have fNotNew : f ∉ added := fun hfNew =>
    he.1 (hf.2 e ((memAdded f hfNew e).mpr List.mem_cons_self).1)
  have applyCube : ∀ U : List α, U.Nodup → U.length = m →
      (∀ x ∈ U, Addable (e :: I) x) →
      F r (I.length + 1) m = B X (e :: I) U + (-1 : Int) ^ (m + 1) * C X (e :: I) U := by
    intro U hU size addable
    have identity := cube_from_ranks hirr covered balance newNodup newIdeal hU
      (List.ne_nil_of_length_pos (by omega)) addable (by rw [List.length_cons, size]; exact rank)
    have notSingle : m ≠ 1 := by omega
    rw [List.length_cons, size, ite_eq_right notSingle, Int.sub_zero] at identity
    exact identity
  by_cases odd : m % 2 = 1
  · let U := added.take m
    have hU : U.Nodup := List.Nodup.sublist (List.take_sublist m added) addedNodup
    have size : U.length = m := by simp only [U, List.length_take, Nat.min_eq_left enough]
    have missing : ∀ x ∈ U, Missing I [e] x :=
      fun x hx => memAdded x (List.mem_of_mem_take hx)
    have identity := applyCube U hU size (fun x hx => addable_of_missing_singleton hi hirr (missing x hx))
    have cpos : 1 ≤ C X (e :: I) U := by
      have eMem := (covered.2 (e :: I) newNodup newIdeal (by simp only [List.length_cons]; omega)).1
        e List.mem_cons_self
      exact tally_pos_of_mem eMem ⟨eMax, fun x hx => ((missing x hx e).mpr List.mem_cons_self).1⟩
    have bnonneg : 0 ≤ B X (e :: I) U := tally_nonneg _ _
    rw [odd_sign odd, Int.one_mul] at identity
    rw [odd]
    omega
  · let tail := added.take (m - 1)
    let U := f :: tail
    have tailNodup : tail.Nodup := List.Nodup.sublist (List.take_sublist (m - 1) added) addedNodup
    have hU : U.Nodup := List.nodup_cons.mpr ⟨fun h => fNotNew (List.mem_of_mem_take h), tailNodup⟩
    have size : U.length = m := by
      have bound : m - 1 ≤ added.length := by omega
      simp only [U, tail, List.length_cons, List.length_take, Nat.min_eq_left bound]
      omega
    have addable : ∀ x ∈ U, Addable (e :: I) x := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxTail
      · exact fAdd
      · exact addable_of_missing_singleton hi hirr (memAdded x (List.mem_of_mem_take hxTail))
    have identity := applyCube U hU size addable
    have zero : C X (e :: I) U = 0 := C_zero_of_inactive List.mem_cons_self fStillInactive
    rw [zero, Int.mul_zero, Int.add_zero] at identity
    have even : m % 2 = 0 := by omega
    rw [even, identity]
    exact tally_nonneg _ _

end Worley42

/-!
# Forward differences in Worley's Problem 42

The lattice argument supplies `TailBounds`. This file proves the consequences
for the integer sequence and verifies the insertion inequality for `2^s`.
-/

namespace Worley42

/-- For `s ≥ 1`, `d r s` is the increment from `r (s - 1)` to `r s`. -/
def d (r : Nat → Int) : Nat → Int
  | 0 => 0
  | s + 1 => F r s 1

/-- In the higher orders, the lower bound is zero for even orders and one
for odd orders. The width uses the increment ending at `s`. -/
structure TailBounds (r : Nat → Int) (start : Nat) : Prop where
  value_pos : ∀ s, start ≤ s → 1 ≤ r s
  step_pos : ∀ s, start ≤ s → 1 ≤ d r (s + 1)
  higher : ∀ s j, start ≤ s → 2 ≤ j → j ≤ (d r s).toNat + 2 →
    (↑(j % 2) : Int) ≤ F r s j

theorem row_step (r : Nat → Int) (s j : Nat) :
    F r (s + 1) j = F r s j + F r s (j + 1) := by
  change F r (s + 1) j = F r s j + (F r (s + 1) j - F r s j)
  omega

theorem increment_step (r : Nat → Int) (s : Nat) :
    d r (s + 2) = d r (s + 1) + F r s 2 :=
  row_step r s 1

theorem value_step (r : Nat → Int) (s : Nat) :
    r (s + 1) = r s + d r (s + 1) :=
  row_step r s 0

variable {r : Nat → Int} {start : Nat}

private theorem entry_nonneg (bounds : TailBounds r start) {s j : Nat}
    (hs : start ≤ s) (hj : j ≤ (d r s).toNat + 2) : 0 ≤ F r s j := by
  cases j with
  | zero =>
      exact Int.le_trans (by decide) (bounds.value_pos s hs)
  | succ j =>
      cases j with
      | zero =>
          exact Int.le_trans (by decide) (bounds.step_pos s hs)
      | succ j =>
          exact Int.le_trans (Int.natCast_nonneg _) (bounds.higher s _ hs (by omega) hj)

/-- Each adjacent pair in the permitted row has sum at least one. -/
theorem adjacent_lower (bounds : TailBounds r start) {s j : Nat}
    (hs : start ≤ s) (hj : j + 1 ≤ (d r s).toNat + 2) :
    1 ≤ F r s j + F r s (j + 1) := by
  have left := entry_nonneg bounds hs (show j ≤ (d r s).toNat + 2 by omega)
  have right := entry_nonneg bounds hs hj
  by_cases hsmall : j < 2
  · have hpos : 1 ≤ F r s j := by
      rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
      · exact bounds.value_pos s hs
      · exact bounds.step_pos s hs
    omega
  · by_cases hodd : j % 2 = 1
    · have hpos := bounds.higher s j hs (by omega) (by omega)
      rw [hodd] at hpos
      omega
    · have hoddNext : (j + 1) % 2 = 1 := by omega
      have hpos := bounds.higher s (j + 1) hs (by omega) hj
      rw [hoddNext] at hpos
      omega

private theorem double_row {s width : Nat}
    (initial : ∀ j, j ≤ width → 1 ≤ F r s j) :
    ∀ steps j, j + steps ≤ width → (2 : Int) ^ steps ≤ F r (s + steps) j := by
  intro steps
  induction steps with
  | zero =>
      intro j hj
      exact initial j hj
  | succ steps ih =>
      intro j hj
      have left := ih j (by omega)
      have right := ih (j + 1) (by omega)
      rw [← Nat.add_assoc, row_step, Int.pow_succ]
      omega

/-- Starting with `m ≤ d_s` worth of forward differences gives a factor of
`2^m` in `r_(s+m+1)` and in the increment from there to `r_(s+m+2)`. -/
theorem newton_doubling (bounds : TailBounds r start) {s m : Nat}
    (hs : start ≤ s) (hm : m ≤ (d r s).toNat) :
    (2 : Int) ^ m ≤ r (s + m + 1) ∧ (2 : Int) ^ m ≤ d r (s + m + 2) := by
  have initial : ∀ j, j ≤ m + 1 → 1 ≤ F r (s + 1) j := by
    intro j hj
    rw [row_step]
    exact adjacent_lower bounds hs (by omega)
  have value := double_row initial m 0 (by omega)
  have step := double_row initial m 1 (by omega)
  have index : s + 1 + m = s + m + 1 := by omega
  rw [index] at value step
  exact ⟨value, step⟩

/-- With the endpoint indexed at `s + m`, the bound is `2^(m-1)`. -/
theorem newton_doubling_at (bounds : TailBounds r start) {s m : Nat}
    (hs : start ≤ s) (hm : 1 ≤ m) (hwidth : (m : Int) ≤ d r s) :
    (2 : Int) ^ (m - 1) ≤ r (s + m) ∧
      (2 : Int) ^ (m - 1) ≤ d r (s + m + 1) := by
  have hnonneg : 0 ≤ d r s := by omega
  have hnat := (Int.le_toNat hnonneg).2 hwidth
  have lower := newton_doubling bounds hs (m := m - 1) (by omega)
  have index : s + (m - 1) + 1 = s + m := by omega
  have nextIndex : s + (m - 1) + 2 = s + m + 1 := by omega
  simpa only [index, nextIndex] using lower

private theorem third_pos (bounds : TailBounds r start) {s : Nat}
    (hs : start + 1 ≤ s) : 1 ≤ F r s 3 := by
  have index : s - 1 + 1 = s := by omega
  have hstep := bounds.step_pos (s - 1) (by omega)
  rw [index] at hstep
  have hwidth := (Int.le_toNat (show 0 ≤ d r s by omega)).2 hstep
  exact bounds.higher s 3 (by omega) (by decide) (by omega)

/-- After the first index with a positive previous increment, the second
forward difference grows by at least one per index. -/
theorem second_difference_lower (bounds : TailBounds r start) (k : Nat) :
    (k : Int) ≤ F r (start + 1 + k) 2 := by
  induction k with
  | zero =>
      exact entry_nonneg bounds (by omega) (by omega)
  | succ k ih =>
      have third := third_pos bounds (s := start + 1 + k) (by omega)
      rw [Int.natCast_succ]
      change (k : Int) + 1 ≤ F r ((start + 1 + k) + 1) 2
      rw [row_step]
      change (k : Int) + 1 ≤ F r (start + 1 + k) 2 + F r (start + 1 + k) 3
      omega

/-- A slope of at least `rate` persists from index `start + rate + 2`. -/
theorem increment_linear_lower (bounds : TailBounds r start) (rate k : Nat) :
    (↑(rate * k) : Int) ≤ d r (start + 1 + rate + 1 + k) := by
  induction k with
  | zero =>
      have hstep := bounds.step_pos (start + 1 + rate) (by omega)
      simp only [Nat.mul_zero, Nat.add_zero]
      omega
  | succ k ih =>
      have second := second_difference_lower bounds (rate + k)
      rw [Int.natCast_add] at second
      have stepIndex : start + 1 + rate + 1 + (k + 1) =
          (start + 1 + (rate + k)) + 2 := by omega
      rw [Nat.mul_succ, Int.natCast_add, stepIndex, increment_step]
      have ihIndex : start + 1 + rate + 1 + k = (start + 1 + (rate + k)) + 1 := by omega
      rw [ihIndex] at ih
      omega

/-- Both the value and the next increment have an exponent within
`start + 2 * (sqrt n + 1) + 3` of `n`. -/
theorem square_root_growth (bounds : TailBounds r start) {n : Nat} (hn : start ≤ n) :
    (2 : Int) ^ (n - (start + 2 * (n.sqrt + 1) + 3)) ≤ r n ∧
      (2 : Int) ^ (n - (start + 2 * (n.sqrt + 1) + 3)) ≤ d r (n + 1) := by
  let k := n.sqrt + 1
  let s := start + 1 + k + 1 + k
  let m := n - (s + 1)
  have cutoff : start + 2 * (n.sqrt + 1) + 3 = s + 1 := by dsimp [s, k]; omega
  rw [cutoff]
  change (2 : Int) ^ m ≤ r n ∧ (2 : Int) ^ m ≤ d r (n + 1)
  by_cases hlarge : s + 1 ≤ n
  · have hstart : start ≤ s := by dsimp [s]; omega
    have hcap : m ≤ k * k :=
      Nat.le_trans (Nat.sub_le n (s + 1)) (Nat.le_of_lt (Nat.lt_succ_sqrt n))
    have slope : (↑(k * k) : Int) ≤ d r s := increment_linear_lower bounds k k
    have hwidth := Int.le_trans (Int.ofNat_le.2 hcap) slope
    have hnonneg : 0 ≤ d r s := by omega
    have lower := newton_doubling bounds hstart ((Int.le_toNat hnonneg).2 hwidth)
    have atValue : s + m + 1 = n := by dsimp [m]; omega
    have atStep : s + m + 2 = n + 1 := by dsimp [m]; omega
    simpa only [atValue, atStep] using lower
  · have hzero : m = 0 := by dsimp [m]; omega
    rw [hzero, Int.pow_zero]
    exact ⟨bounds.value_pos n hn, bounds.step_pos n hn⟩

/-- For every integer `q ≥ 2`, eventually `r_n ≥ 2^floor((q-1)*n/q)`. -/
theorem eventual_growth (bounds : TailBounds r start) (q : Nat) (hq : 2 ≤ q) :
    ∃ cutoff, ∀ n, cutoff ≤ n → (2 : Int) ^ ((q - 1) * n / q) ≤ r n := by
  let base := start + 1 + 2 * q + 1
  refine ⟨(2 * base + 3) * q, ?_⟩
  intro n hn
  have qpos : 0 < q := by omega
  have ndiv := Nat.div_le_self n q
  have hdiv := (Nat.le_div_iff_mul_le qpos).2 hn
  let s := n / q - 1
  let m := n - n / q
  have hs : 2 * base + 2 ≤ s := by dsimp [s]; omega
  have hstart : start ≤ s := by dsimp [base] at hs; omega
  have hbase : base ≤ s := by omega
  have index : s + m + 1 = n := by dsimp [s, m]; omega
  have slope := increment_linear_lower bounds (2 * q) (s - base)
  change (↑(2 * q * (s - base)) : Int) ≤ d r (base + (s - base)) at slope
  rw [Nat.add_sub_of_le hbase] at slope
  have below : n < q * (s + 2) := by
    have h := Nat.lt_mul_div_succ n qpos
    have hindex : n / q + 1 = s + 2 := by dsimp [s]; omega
    rwa [hindex] at h
  have capacity : q * (s + 2) ≤ 2 * q * (s - base) := calc
    q * (s + 2) ≤ q * (2 * (s - base)) := Nat.mul_le_mul_left q (by omega)
    _ = 2 * q * (s - base) := by rw [← Nat.mul_assoc, Nat.mul_comm q 2]
  have hm : m ≤ 2 * q * (s - base) := by
    exact Nat.le_trans (Nat.sub_le n (n / q)) (Nat.le_trans (Nat.le_of_lt below) capacity)
  have castBound := Int.le_trans (Int.ofNat_le.2 hm) slope
  have lower := (newton_doubling bounds hstart ((Int.le_toNat (by omega)).2 castBound)).1
  rw [index] at lower
  have hproduct : (q - 1) * n ≤ m * q := by
    dsimp [m]
    rw [Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_sub_right_distrib, Nat.mul_comm q n]
    have hmultiple := Nat.div_mul_le_self n q
    omega
  have hexponent : (q - 1) * n / q ≤ m := by
    have h := Nat.div_le_div_right (c := q) hproduct
    rwa [Nat.mul_div_cancel m qpos] at h
  have hpowers : (2 : Int) ^ ((q - 1) * n / q) ≤ (2 : Int) ^ m := by
    have castPowers := Int.ofNat_le.2 (Nat.pow_le_pow_right (n := 2) (by decide) hexponent)
    rw [Int.natCast_pow, Int.natCast_pow] at castPowers
    exact castPowers
  exact Int.le_trans hpowers lower

private theorem prefix_upper (r : Nat → Int) (n : Nat) :
    ∃ bound : Int, ∀ j, j ≤ n → r j ≤ bound := by
  induction n with
  | zero =>
      exact ⟨r 0, fun j hj => by rw [show j = 0 by omega]; exact Int.le_refl _⟩
  | succ n ih =>
      obtain ⟨bound, hbound⟩ := ih
      refine ⟨max bound (r (n + 1)), ?_⟩
      intro j hj
      by_cases hprefix : j ≤ n
      · exact Int.le_trans (hbound j hprefix) (Int.le_max_left _ _)
      · rw [show j = n + 1 by omega]
        exact Int.le_max_right _ _

private theorem positive_increment_after
    (unbounded : ∀ bound : Int, ∃ s, bound < r s) (cutoff : Nat) :
    ∃ s, cutoff ≤ s ∧ 1 ≤ d r (s + 1) := by
  obtain ⟨bound, hbound⟩ := prefix_upper r cutoff
  obtain ⟨witness, hwitness⟩ := unbounded bound
  have hafter : cutoff ≤ witness := by
    by_cases h : cutoff ≤ witness
    · exact h
    · have hbefore := hbound witness (by omega)
      omega
  have hrise : r cutoff < r witness :=
    Int.lt_of_le_of_lt (hbound cutoff (Nat.le_refl _)) hwitness
  have positive : ∀ k, r cutoff < r (cutoff + k) →
      ∃ s, cutoff ≤ s ∧ 1 ≤ d r (s + 1) := by
    intro k
    induction k with
    | zero =>
        intro h
        change r cutoff < r cutoff at h
        omega
    | succ k ih =>
        intro h
        by_cases earlier : r cutoff < r (cutoff + k)
        · exact ih earlier
        · refine ⟨cutoff + k, by omega, ?_⟩
          change r cutoff < r ((cutoff + k) + 1) at h
          rw [value_step r (cutoff + k)] at h
          omega
  apply positive (witness - cutoff)
  rwa [Nat.add_sub_of_le hafter]

/-- An unbounded sequence with eventually nonnegative second differences
has strictly positive increments from some index onward. -/
theorem eventual_positive_increments (unbounded : ∀ bound : Int, ∃ s, bound < r s)
    (convex : ∃ c, ∀ s, c ≤ s → 0 ≤ F r s 2) :
    ∃ p, ∀ s, p ≤ s → 1 ≤ d r (s + 1) := by
  obtain ⟨c, hc⟩ := convex
  obtain ⟨p, hpc, hp⟩ := positive_increment_after unbounded c
  refine ⟨p, ?_⟩
  have positive : ∀ k, 1 ≤ d r (p + k + 1) := by
    intro k
    induction k with
    | zero => exact hp
    | succ k ih =>
        change 1 ≤ d r ((p + k) + 2)
        rw [increment_step]
        have second := hc (p + k) (by omega)
        omega
  intro s hs
  have step := positive (s - p)
  rwa [Nat.add_sub_of_le hs] at step

/-- The insertion input is indexed at `s + 1`. Its width is determined by
the increment from `s` to `s + 1`, as required in `TailBounds`. -/
theorem tail_bounds_of_eventual
    (values : ∃ c, ∀ s, c ≤ s → 1 ≤ r s)
    (unbounded : ∀ bound : Int, ∃ s, bound < r s)
    (convex : ∃ c, ∀ s, c ≤ s → 0 ≤ F r s 2)
    (insertion : (∃ c, ∀ s, c ≤ s → 2 ≤ r s) →
      ∃ c, ∀ s j, c ≤ s → 2 ≤ j → j ≤ (F r s 1).toNat + 2 →
        (↑(j % 2) : Int) ≤ F r (s + 1) j) :
    ∃ c, TailBounds r c := by
  obtain ⟨v, hv⟩ := values
  obtain ⟨p, hp⟩ := eventual_positive_increments unbounded convex
  have two : ∃ c, ∀ s, c ≤ s → 2 ≤ r s := by
    refine ⟨v + p + 1, ?_⟩
    intro s hs
    have index : s - 1 + 1 = s := by omega
    have value := hv (s - 1) (by omega)
    have step := hp (s - 1) (by omega)
    have grow := value_step r (s - 1)
    rw [index] at grow step
    omega
  obtain ⟨c, hc⟩ := insertion two
  refine ⟨v + p + c + 1, ?_⟩
  constructor
  · exact fun s hs => hv s (by omega)
  · exact fun s hs => hp s (by omega)
  · intro s j hs hj hwidth
    have index : s - 1 + 1 = s := by omega
    rw [← index] at hwidth ⊢
    exact hc (s - 1) j (by omega) hj hwidth

/-- The sequence that attains exponential base two. -/
def powersOfTwo (s : Nat) : Int := (2 : Int) ^ s

/-- Every forward difference of `2^s` is `2^s` at the same starting index. -/
theorem powers_of_two_difference (s j : Nat) : F powersOfTwo s j = (2 : Int) ^ s := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
      change F powersOfTwo (s + 1) j - F powersOfTwo s j = (2 : Int) ^ s
      rw [ih (s + 1), ih s, Int.pow_succ]
      omega

private theorem index_le_power (s : Nat) : (s : Int) + 1 ≤ (2 : Int) ^ s := by
  induction s with
  | zero => decide
  | succ s ih =>
      rw [Int.natCast_succ, Int.pow_succ]
      have hs := Int.natCast_nonneg s
      omega

theorem powers_of_two_tail : TailBounds powersOfTwo 0 where
  value_pos s _ := by
    have lower := index_le_power s
    have hs := Int.natCast_nonneg s
    unfold powersOfTwo
    omega
  step_pos s _ := by
    change 1 ≤ F powersOfTwo s 1
    rw [powers_of_two_difference]
    have lower := index_le_power s
    have hs := Int.natCast_nonneg s
    omega
  higher s j _ _ _ := by
    rw [powers_of_two_difference]
    have lower := index_le_power s
    have hs := Int.natCast_nonneg s
    have hj : j % 2 ≤ 1 := by omega
    omega

private theorem sign_bounds (m : Nat) :
    -1 ≤ (-1 : Int) ^ m ∧ (-1 : Int) ^ m ≤ 1 := by
  induction m with
  | zero => decide
  | succ m ih =>
      rw [Int.pow_succ, Int.mul_neg, Int.mul_one]
      omega

/-- The stated integer insertion inequality with a nonnegative offset `t`. -/
def InsertionTest (r : Nat → Int) (s m t : Nat) : Prop :=
  0 ≤ F r s m + (if m = 1 then 2 else 0) + (-1 : Int) ^ m * (t : Int)

/-- The sequence `2^s` passes the insertion test for all `t ≤ s`. -/
theorem powers_of_two_insertion {s m t : Nat} (ht : t ≤ s) :
    InsertionTest powersOfTwo s m t := by
  unfold InsertionTest
  rw [powers_of_two_difference]
  have power := index_le_power s
  have signed := Int.mul_le_mul_of_nonneg_right (sign_bounds m).1 (Int.natCast_nonneg t)
  rw [Int.neg_mul, Int.one_mul] at signed
  have correction : (0 : Int) ≤ if m = 1 then 2 else 0 := by
    by_cases hm : m = 1
    · rw [ite_eq_left hm]
      decide
    · rw [ite_eq_right hm]
      exact Int.le_refl _
  have nonneg : 0 ≤ (2 : Int) ^ s + (-1 : Int) ^ m * (t : Int) := by omega
  rw [Int.add_right_comm]
  exact Int.add_nonneg nonneg correction

end Worley42

/-!
# Eventual positivity under bounds on third differences

The two third-difference hypotheses describe a window after a nonnegative
prefix and the behavior at any index where the value is at least three.
-/

namespace Worley42

private theorem accumulate {g : Nat → Int} {a k : Nat} {step : Int}
    (h : ∀ u, a ≤ u → u < a + k → g u + step ≤ g (u + 1)) :
    g a + (k : Int) * step ≤ g (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      have before := ih (fun u huA huEnd => h u huA (by omega))
      have last := h (a + k) (by omega) (by omega)
      rw [Int.natCast_succ, Int.add_mul, Int.one_mul]
      change g a + ((k : Int) * step + step) ≤ g ((a + k) + 1)
      omega

private theorem differences_accumulate {r : Nat → Int} {a b order : Nat} {step : Int}
    (hab : a ≤ b) (h : ∀ u, a ≤ u → u < b → step ≤ F r u (order + 1)) :
    F r a order + ((b - a : Nat) : Int) * step ≤ F r b order := by
  have index : a + (b - a) = b := Nat.add_sub_of_le hab
  have lower := accumulate (g := fun u => F r u order) (a := a) (k := b - a) (step := step)
    (fun u huA huEnd => by
      rw [row_step r u order]
      rw [index] at huEnd
      have hd := h u huA huEnd
      omega)
  rw [index] at lower
  exact lower

private theorem negative_steps_violate_lower {r : Nat → Int} {K a span : Nat}
    (lower : ∀ n, -(K : Int) ≤ r n) (width : r a + (K : Int) < (span : Int))
    (negative : ∀ u, a ≤ u → u < a + span → F r u 1 ≤ -1) : False := by
  have fall := accumulate (g := fun u => -r u) (a := a) (k := span) (step := 1)
    (fun u huA huEnd => by
      have h := negative u huA huEnd
      have identity : r (u + 1) = r u + F r u 1 := row_step r u 0
      omega)
  simp only [Int.mul_one] at fall
  have bottom := lower (a + span)
  omega

private theorem least_witness {P : Nat → Prop} (existsP : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, k < n → ¬ P k := by
  obtain ⟨n, hn⟩ := existsP
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases earlier : ∃ k, k < n ∧ P k
      · obtain ⟨k, hk, hp⟩ := earlier
        exact ih k hk hp
      · exact ⟨n, hn, fun k hk hp => earlier ⟨k, hk, hp⟩⟩

private theorem always_convex_after_third {r : Nat → Int} {K start : Nat}
    (lower : ∀ n, -(K : Int) ≤ r n)
    (third : ∀ s, start ≤ s → 0 ≤ F r s 3) :
    ∃ c, ∀ s, c ≤ s → 0 ≤ F r s 2 := by
  have someConvex : ∃ c, start ≤ c ∧ 0 ≤ F r c 2 := by
    by_cases existsConvex : ∃ c, start ≤ c ∧ 0 ≤ F r c 2
    · exact existsConvex
    · exfalso
      let a := start + (F r start 1).toNat + 1
      have initial : F r start 1 ≤ ((F r start 1).toNat : Int) := by
        by_cases nonneg : 0 ≤ F r start 1
        · rw [Int.toNat_of_nonneg nonneg]
          exact Int.le_refl _
        · exact Int.le_trans (by omega : F r start 1 ≤ 0) (Int.natCast_nonneg _)
      have negative : ∀ u, a ≤ u → F r u 1 ≤ -1 := by
        intro u hu
        have hStart : start ≤ u := by dsimp [a] at hu; omega
        have index : start + (u - start) = u := Nat.add_sub_of_le hStart
        have descent := accumulate (g := fun n => -F r n 1) (a := start) (k := u - start) (step := 1)
          (fun n hnStart _ => by
            have h : ¬ 0 ≤ F r n 2 := fun hn => existsConvex ⟨n, hnStart, hn⟩
            have identity : F r (n + 1) 1 = F r n 1 + F r n 2 := row_step r n 1
            omega)
        rw [index, Int.mul_one] at descent
        dsimp [a] at hu
        omega
      let span := (r a + (K : Int)).toNat + 1
      have nonneg : 0 ≤ r a + (K : Int) := by have := lower a; omega
      have width : r a + (K : Int) < (span : Int) := by
        dsimp [span]
        rw [Int.toNat_of_nonneg nonneg]
        omega
      exact negative_steps_violate_lower lower width (fun u hu _ => negative u hu)
  obtain ⟨c, hc, hsec⟩ := someConvex
  refine ⟨c, fun s hs => ?_⟩
  have rise := differences_accumulate (r := r) (order := 2) hs
    (fun u hu _ => third u (Nat.le_trans hc hu))
  simp only [Int.mul_zero, Int.add_zero] at rise
  exact Int.le_trans hsec rise

private theorem keep_high_state {r : Nat → Int} {a : Nat}
    (high : ∀ u, 3 ≤ r u → 0 ≤ F r u 3)
    (initial : 3 ≤ r a ∧ 1 ≤ F r a 1 ∧ 1 ≤ F r a 2) :
    ∀ k, 3 ≤ r (a + k) ∧ 1 ≤ F r (a + k) 1 ∧ 1 ≤ F r (a + k) 2 := by
  intro k
  induction k with
  | zero => exact initial
  | succ k ih =>
      obtain ⟨value, first, second⟩ := ih
      have third := high (a + k) value
      have valueStep : r ((a + k) + 1) = r (a + k) + F r (a + k) 1 := row_step r (a + k) 0
      have firstStep : F r ((a + k) + 1) 1 = F r (a + k) 1 + F r (a + k) 2 := row_step r (a + k) 1
      have secondStep : F r ((a + k) + 1) 2 = F r (a + k) 2 + F r (a + k) 3 := row_step r (a + k) 2
      change 3 ≤ r ((a + k) + 1) ∧
        1 ≤ F r ((a + k) + 1) 1 ∧ 1 ≤ F r ((a + k) + 1) 2
      exact ⟨by omega, by omega, by omega⟩

private theorem convex_after_negative {r : Nat → Int} {K a : Nat}
    (lower : ∀ n, -(K : Int) ≤ r n)
    (before : 0 ≤ r a) (after : r (a + 1) < 0)
    (third : ∀ u, a ≤ u → u ≤ a + 2 * K + 10 → 0 ≤ F r u 3)
    (high : ∀ u, 3 ≤ r u → 0 ≤ F r u 3) :
    ∃ c, ∀ s, c ≤ s → 0 ≤ F r s 2 := by
  have firstNeg : F r a 1 ≤ -1 := by
    have identity : r (a + 1) = r a + F r a 1 := row_step r a 0
    omega
  have someRecovery : ∃ j, a + 1 ≤ j ∧ j ≤ a + 1 + K ∧ 0 ≤ F r j 1 := by
    by_cases existsRecovery : ∃ j, a + 1 ≤ j ∧ j ≤ a + 1 + K ∧ 0 ≤ F r j 1
    · exact existsRecovery
    · exfalso
      have width : r (a + 1) + (K : Int) < ((K + 1 : Nat) : Int) := by omega
      apply negative_steps_violate_lower lower width
      intro u huStart huEnd
      have neg : ¬ 0 ≤ F r u 1 := fun h => existsRecovery ⟨u, huStart, by omega, h⟩
      omega
  obtain ⟨j, hjMin, hjMax, recover⟩ := someRecovery
  have someSecond : ∃ i, a ≤ i ∧ i < j ∧ 1 ≤ F r i 2 := by
    by_cases existsSecond : ∃ i, a ≤ i ∧ i < j ∧ 1 ≤ F r i 2
    · exact existsSecond
    · exfalso
      have index : a + (j - a) = j := by omega
      have decline := accumulate (g := fun u => -F r u 1) (a := a) (k := j - a) (step := 0)
        (fun u huStart huEnd => by
          rw [index] at huEnd
          have h : ¬ 1 ≤ F r u 2 := fun hu => existsSecond ⟨u, huStart, huEnd, hu⟩
          have identity : F r (u + 1) 1 = F r u 1 + F r u 2 := row_step r u 1
          omega)
      rw [index, Int.mul_zero, Int.add_zero] at decline
      omega
  obtain ⟨i, hiMin, hiMax, second⟩ := someSecond
  let c := j + 1 + (K + 3)
  have hsecond : ∀ s, j ≤ s → s ≤ c → 1 ≤ F r s 2 := by
    intro s hsj hsc
    have rise := differences_accumulate (r := r) (order := 2) (a := i) (b := s) (by omega)
      (fun u huStart huEnd => third u (by omega) (by dsimp [c] at hsc; omega))
    simp only [Int.mul_zero, Int.add_zero] at rise
    omega
  have hfirst : ∀ s, j + 1 ≤ s → s ≤ c → 1 ≤ F r s 1 := by
    intro s hsj hsc
    have rise := differences_accumulate (r := r) (order := 1) (a := j) (b := s) (step := 1)
      (by omega) (fun u huStart huEnd => hsecond u huStart (by omega))
    rw [Int.mul_one] at rise
    omega
  have rise := accumulate (g := r) (a := j + 1) (k := K + 3) (step := 1)
    (fun u huStart huEnd => by
      have identity : r (u + 1) = r u + F r u 1 := row_step r u 0
      have h := hfirst u huStart (by dsimp [c]; omega)
      omega)
  change r (j + 1) + ((K + 3 : Nat) : Int) * 1 ≤ r c at rise
  rw [Int.mul_one] at rise
  have hc : 3 ≤ r c := by have := lower (j + 1); omega
  have state := keep_high_state high (a := c) ⟨hc, hfirst c (by dsimp [c]; omega) (Nat.le_refl _),
    hsecond c (by dsimp [c]; omega) (Nat.le_refl _)⟩
  refine ⟨c, fun s hs => ?_⟩
  have last := (state (s - c)).2.2
  rw [Nat.add_sub_of_le hs] at last
  omega

/-- A bounded-below, unbounded sequence with the stated third-difference
windows is eventually positive and has eventually nonnegative second differences. -/
theorem signed_positive {r : Nat → Int} {K start : Nat}
    (lower : ∀ n, -(K : Int) ≤ r n)
    (unbounded : ∀ bound : Int, ∃ s, bound < r s)
    (first : 0 ≤ r start)
    (window : ∀ s, start ≤ s → (∀ t, start ≤ t → t ≤ s → 0 ≤ r t) →
      ∀ u, s ≤ u → u ≤ s + 2 * K + 10 → 0 ≤ F r u 3)
    (high : ∀ u, 3 ≤ r u → 0 ≤ F r u 3) :
    (∃ c, ∀ s, c ≤ s → 1 ≤ r s) ∧ (∃ c, ∀ s, c ≤ s → 0 ≤ F r s 2) := by
  have convex : ∃ c, ∀ s, c ≤ s → 0 ≤ F r s 2 := by
    by_cases someNegative : ∃ q, start ≤ q ∧ r q < 0
    · obtain ⟨q, ⟨hqStart, hqNeg⟩, least⟩ := least_witness someNegative
      have hqGt : start < q := by
        have unequal : q ≠ start := fun eq => by rw [eq] at hqNeg; omega
        omega
      let a := q - 1
      have hStart : start ≤ a := by dsimp [a]; omega
      have index : a + 1 = q := by dsimp [a]; omega
      have nonnegativePrefix : ∀ t, start ≤ t → t ≤ a → 0 ≤ r t := by
        intro t htStart htEnd
        have absent := least t (by omega)
        by_cases ht : r t < 0
        · exact False.elim (absent ⟨htStart, ht⟩)
        · omega
      have before := nonnegativePrefix a hStart (Nat.le_refl _)
      have after : r (a + 1) < 0 := by rwa [index]
      exact convex_after_negative lower before after (window a hStart nonnegativePrefix) high
    · apply always_convex_after_third lower (start := start)
      intro s hs
      apply window s hs ?_ s (Nat.le_refl _) (by omega)
      intro t ht _
      by_cases htNeg : r t < 0
      · exact False.elim (someNegative ⟨t, ht, htNeg⟩)
      · omega
  obtain ⟨p, positiveStep⟩ := eventual_positive_increments unbounded convex
  refine ⟨⟨p + K + 1, fun s hs => ?_⟩, convex⟩
  have index : p + (s - p) = s := by omega
  have rise := accumulate (g := r) (a := p) (k := s - p) (step := 1)
    (fun u huStart _ => by
      have identity := value_step r u
      have step := positiveStep u huStart
      omega)
  rw [index, Int.mul_one] at rise
  have bottom := lower p
  omega

end Worley42

/-!
# From a realization to the inequalities

The order and the notion of ideal refer to the entire type. Only the finite
list used for counting is local to each prefix of ranks.
-/

namespace Worley42

universe u

structure Realizes (α : Type u) [LT α] (r : Nat → Int) : Prop where
  irrefl : ∀ x : α, ¬ x < x
  trans : ∀ {x y z : α}, x < y → y < z → x < z
  every_rank : ∀ n, ∃ I : List α, I.Nodup ∧ DownwardClosed I ∧ I.length = n
  counts : ∀ N, ∃ X : List α, CoversRanks X N ∧
    ∀ J : List α, J.Nodup → DownwardClosed J → J.length ≤ N → r J.length = A X J - M X J

variable {α : Type u} [LT α] {r : Nat → Int}

theorem tail_of_realization (L : Realizes α r)
    (unbounded : ∀ bound : Int, ∃ s, bound < r s)
    (positive : ∃ c, ∀ s, c ≤ s → 1 ≤ r s)
    (convex : ∃ c, ∀ s, c ≤ s → 0 ≤ F r s 2) :
    ∃ c, TailBounds r c := by
  apply tail_bounds_of_eventual positive unbounded convex
  rintro ⟨v, hv⟩
  obtain ⟨p, hp⟩ := eventual_positive_increments unbounded convex
  obtain ⟨I, hI, hi, hlen⟩ := L.every_rank (v + 1)
  refine ⟨2 * (v + 1) + p, ?_⟩
  intro s j hs hj hwidth
  obtain ⟨X, covered, balance⟩ := L.counts (s + 1 + j)
  obtain ⟨J, E, hJ, ideal, size, hE, len, ready⟩ :=
    reserveAtRank (s := s) (h := 2) L.irrefl L.trans covered balance
      (fun n h _ => hv n (by omega)) hI hi hlen (by omega) (by omega) (by omega)
  match E with
  | [e, f] =>
    have nef : e ≠ f := by simpa using hE
    obtain ⟨_, he, quietE⟩ := ready e (by simp)
    obtain ⟨_, hf, quietF⟩ := ready f (by simp)
    have pos : 1 ≤ F r s 1 := hp s (by omega)
    have width : (j : Int) ≤ F r J.length 1 + 2 := by rw [size]; omega
    have result := higher_difference_of_inactive L.irrefl covered balance hJ ideal he hf
      nef quietE quietF hj width (by omega)
    rwa [size] at result
  | [] | [_] | _ :: _ :: _ :: _ => simp at len

end Worley42

namespace Worley42

universe u

variable {α : Type u} [LT α] {r : Nat → Int}

/-- The third-difference windows come from actual finite ideals. -/
theorem bounds_from_counts (L : Realizes α r)
    (boundedBelow : ∃ K : Nat, ∀ n, -(K : Int) ≤ r n)
    (unbounded : ∀ bound : Int, ∃ s, bound < r s) :
    ∃ c, TailBounds r c := by
  obtain ⟨K, lower⟩ := boundedBelow
  obtain ⟨start, first⟩ := unbounded (6 * (K : Int) + 32)
  have window : ∀ s, start ≤ s → (∀ t, start ≤ t → t ≤ s → 0 ≤ r t) →
      ∀ u, s ≤ u → u ≤ s + 2 * K + 10 → 0 ≤ F r u 3 := by
    intro s hs pos u hu hw
    obtain ⟨I, hI, hi, size⟩ := L.every_rank start
    obtain ⟨X, covered, balance⟩ := L.counts (u + 3)
    exact batch_window L.irrefl covered balance hI hi size (Int.le_of_lt first) hs
      pos u hu hw (Nat.le_refl _)
  have high : ∀ u, 3 ≤ r u → 0 ≤ F r u 3 := by
    intro u hu
    obtain ⟨I, hI, hi, size⟩ := L.every_rank u
    obtain ⟨X, covered, balance⟩ := L.counts (u + 3)
    have result := third_of_high L.irrefl covered balance hI hi (by rwa [size]) (by omega)
    rwa [size] at result
  obtain ⟨pos, convex⟩ := signed_positive lower unbounded (by omega) window high
  exact tail_of_realization L unbounded pos convex

/-- Quantitative form, with natural subtraction in the exponent. -/
theorem square_root_from_counts (L : Realizes α r)
    (boundedBelow : ∃ K : Nat, ∀ n, -(K : Int) ≤ r n)
    (unbounded : ∀ bound : Int, ∃ s, bound < r s) :
    ∃ c, ∀ n, c ≤ n →
      (2 : Int) ^ (n - (c + 2 * (n.sqrt + 1) + 3)) ≤ r n ∧
      (2 : Int) ^ (n - (c + 2 * (n.sqrt + 1) + 3)) ≤ r (n + 1) - r n := by
  obtain ⟨c, bounds⟩ := bounds_from_counts L boundedBelow unbounded
  exact ⟨c, fun _ hn => square_root_growth bounds hn⟩

end Worley42

/-- Necessary growth in the finite-ideal model of Problem 42.
For every integer q ≥ 2, the lower bound holds at all sufficiently large ranks. -/
theorem solution {α : Type u} [LT α] {r : Nat → Int}
    (L : Worley42.Realizes α r)
    (boundedBelow : ∃ K : Nat, ∀ n, -(K : Int) ≤ r n)
    (unbounded : ∀ bound : Int, ∃ s, bound < r s) :
    ∀ q : Nat, 2 ≤ q → ∃ cutoff, ∀ n, cutoff ≤ n → (2 : Int) ^ ((q - 1) * n / q) ≤ r n := by
  obtain ⟨_, bounds⟩ := Worley42.bounds_from_counts L boundedBelow unbounded
  exact Worley42.eventual_growth bounds
