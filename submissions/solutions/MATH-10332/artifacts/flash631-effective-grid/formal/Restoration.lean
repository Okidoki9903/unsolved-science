import Std

namespace Transfer

open Std Lean.Grind

variable {I : Type u} {R : Type v} [CommRing R]

/-- The unnormalized sum on a finite list of grid points. -/
def total (grid : List I) (f : I → R) : R := (grid.map f).sum

@[simp] theorem total_nil (f : I → R) : total [] f = 0 := rfl

@[simp] theorem total_cons (i : I) (grid : List I) (f : I → R) :
    total (i :: grid) f = f i + total grid f := rfl

private theorem total_congr {grid : List I} {f g : I → R}
    (h : ∀ i ∈ grid, f i = g i) : total grid f = total grid g := by
  induction grid with
  | nil => rfl
  | cons i rest ih =>
    simp only [total_cons]
    rw [h i List.mem_cons_self, ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

private theorem total_zero (grid : List I) : total grid (fun _ => (0 : R)) = 0 := by
  induction grid with
  | nil => rfl
  | cons i rest ih => simp only [total_cons, ih, Semiring.add_zero]

private theorem total_append (left right : List I) (f : I → R) :
    total (left ++ right) f = total left f + total right f := by
  induction left with
  | nil => simp [AddCommMonoid.zero_add]
  | cons i rest ih => simp [ih, Semiring.add_assoc]

private theorem total_add (grid : List I) (f g : I → R) :
    total grid (fun i => f i + g i) = total grid f + total grid g := by
  induction grid with
  | nil => simp [Semiring.add_zero]
  | cons i rest ih => simp only [total_cons, ih]; grind

private theorem total_sub (grid : List I) (f g : I → R) :
    total grid (fun i => f i - g i) = total grid f - total grid g := by
  induction grid with
  | nil => simp; grind
  | cons i rest ih => simp only [total_cons, ih]; grind

private theorem total_perm {left right : List I} (h : left.Perm right) (f : I → R) :
    total left f = total right f := by
  induction h with
  | nil => rfl
  | cons i _ ih => simp only [total_cons, ih]
  | swap a b tail => simp only [total_cons]; grind
  | trans _ _ il ir => exact il.trans ir

private theorem total_reindex {grid : List I} {shift : I → I}
    (p : (grid.map shift).Perm grid) (f : I → R) :
    total grid (fun i => f (shift i)) = total grid f := by
  simpa only [total, List.map_map, Function.comp_def] using total_perm p f

private theorem total_supported {inside outside : List I} {f : I → R}
    (h : ∀ i ∈ outside, f i = 0) : total (inside ++ outside) f = total inside f := by
  rw [total_append,total_congr h,total_zero,Semiring.add_zero]

private theorem total_ones (grid : List I) :
    total grid (fun _ => (1 : R)) = OfNat.ofNat (α := R) grid.length := by
  induction grid with
  | nil => rfl
  | cons i tail ih =>
    rw [total_cons,ih,List.length_cons,Semiring.ofNat_succ (α := R) tail.length]
    exact Semiring.add_comm _ _

section Ordered

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

omit [LawfulOrderLT R] in
private theorem total_le {grid : List I} {f g : I → R}
    (h : ∀ i ∈ grid, f i ≤ g i) : total grid f ≤ total grid g := by
  induction grid with
  | nil => simp [Std.le_refl]
  | cons i rest ih =>
    simp only [total_cons]
    exact OrderedAdd.add_le_add (h i List.mem_cons_self)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

omit [LawfulOrderLT R] in
private theorem total_nonneg {grid : List I} {f : I → R}
    (h : ∀ i ∈ grid, 0 ≤ f i) : 0 ≤ total grid f := by
  rw [← total_zero grid]
  exact total_le h

private theorem term_bound (p q a b : R) (pa : p ≤ 1) (qb : q + b ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (p + a) * (q + b) - p * q ≤ a + b := by
  have left := OrderedRing.mul_le_mul_of_nonneg_left qb ha
  have right := OrderedRing.mul_le_mul_of_nonneg_right pa hb
  rw [Semiring.mul_one] at left
  rw [Semiring.one_mul] at right
  calc
    (p + a) * (q + b) - p * q = a * (q + b) + p * b := by grind
    _ ≤ a + b := OrderedAdd.add_le_add left right

/-- The full-grid overlap increases by at most the total mass added to the
two arrays. Reindexing the second increment uses the finite permutation. -/
theorem overlapIncrement (grid : List I) (shift : I → I)
    (permutation : (grid.map shift).Perm grid) (p q α β : I → R)
    (hp : ∀ i ∈ grid, p i ≤ 1) (hq : ∀ i ∈ grid, q i + β i ≤ 1)
    (ha : ∀ i ∈ grid, 0 ≤ α i) (hb : ∀ i ∈ grid, 0 ≤ β i) :
    total grid (fun i => (p i + α i) * (q (shift i) + β (shift i))) -
      total grid (fun i => p i * q (shift i)) ≤ total grid α + total grid β := by
  have terms (i : I) (hi : i ∈ grid) :
      (p i + α i) * (q (shift i) + β (shift i)) - p i * q (shift i) ≤ α i + β (shift i) := by
    have hs : shift i ∈ grid := permutation.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)
    exact term_bound _ _ _ _ (hp i hi) (hq _ hs) (ha i hi) (hb _ hs)
  have summed := total_le terms
  rw [total_sub, total_add, total_reindex permutation β] at summed
  exact summed

/-- Every demand between zero and the total nonnegative capacity can be
allocated exactly on a finite grid, with no allocation off that grid. -/
theorem exactRefill (grid : List I) (unique : grid.Nodup) (capacity : I → R)
    (nonneg : ∀ i ∈ grid, 0 ≤ capacity i) (demand : R)
    (low : 0 ≤ demand) (high : demand ≤ total grid capacity) :
    ∃ a : I → R, (∀ i ∈ grid, 0 ≤ a i ∧ a i ≤ capacity i) ∧
      (∀ i ∉ grid, a i = 0) ∧ total grid a = demand := by
  classical
  induction grid generalizing demand with
  | nil =>
    have eq : demand = 0 := Std.IsPartialOrder.le_antisymm _ _ high low
    exact ⟨fun _ => 0, by simp, fun _ _ => rfl, eq.symm⟩
  | cons i rest ih =>
    obtain ⟨hi, trail⟩ := List.nodup_cons.mp unique
    have ci : 0 ≤ capacity i := nonneg i List.mem_cons_self
    have cr : ∀ j ∈ rest, 0 ≤ capacity j := fun j hj => nonneg j (List.mem_cons_of_mem _ hj)
    have tailCapacity : 0 ≤ total rest capacity := total_nonneg cr
    let here := if demand ≤ capacity i then demand else capacity i
    have hereLow : 0 ≤ here := by unfold here; split <;> assumption
    have hereHigh : here ≤ capacity i := by
      unfold here
      split
      · assumption
      · exact Std.le_refl _
    have remainingLow : 0 ≤ demand - here := by
      unfold here
      split <;> grind
    have remainingHigh : demand - here ≤ total rest capacity := by
      simp only [total_cons] at high
      unfold here
      split <;> grind
    obtain ⟨restFill,restBox,restOutside,restMass⟩ :=
      ih trail cr (demand - here) remainingLow remainingHigh
    let a := fun j => if j = i then here else restFill j
    have aHead : a i = here := by simp [a]
    have aTail (j : I) (hj : j ∈ rest) : a j = restFill j := by
      have ne : j ≠ i := fun e => hi (e ▸ hj)
      simp [a,ne]
    refine ⟨a, ?_, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | jr
      · exact aHead ▸ ⟨hereLow,hereHigh⟩
      · rw [aTail j jr]
        exact restBox j jr
    · intro j hj
      have ne : j ≠ i := fun e => hj (List.mem_cons.mpr (Or.inl e))
      have no : j ∉ rest := fun h => hj (List.mem_cons_of_mem _ h)
      simp [a,ne,restOutside j no]
    · rw [total_cons,aHead,total_congr aTail,restMass]
      grind

/-- Two exact demands can share the capacities while leaving some unused. -/
theorem refillPairAtMost (grid : List I) (unique : grid.Nodup) (capacity : I → R)
    (nonneg : ∀ i ∈ grid, 0 ≤ capacity i) (first second : R)
    (hp : 0 ≤ first) (hq : 0 ≤ second) (mass : first + second ≤ total grid capacity) :
    ∃ α β : I → R, (∀ i ∈ grid, 0 ≤ α i ∧ 0 ≤ β i ∧ α i + β i ≤ capacity i) ∧
      (∀ i ∉ grid, α i = 0 ∧ β i = 0) ∧ total grid α = first ∧ total grid β = second := by
  have enough : first ≤ total grid capacity := by grind
  obtain ⟨α,ab,az,am⟩ := exactRefill grid unique capacity nonneg first hp enough
  have remaining (i : I) (hi : i ∈ grid) : 0 ≤ capacity i - α i := by
    have bout := (ab i hi).2
    grind
  have enoughRemaining : second ≤ total grid (fun i => capacity i - α i) := by
    rw [total_sub,am]
    grind
  obtain ⟨β,bb,bz,bm⟩ := exactRefill grid unique (fun i => capacity i - α i)
    remaining second hq enoughRemaining
  refine ⟨α,β,?_,fun i hi => ⟨az i hi,bz i hi⟩,am,bm⟩
  intro i hi
  obtain ⟨a0,_⟩ := ab i hi
  obtain ⟨b0,cap⟩ := bb i hi
  exact ⟨a0,b0,by grind⟩

/-- Split every capacity between two exact nonnegative prescribed masses. -/
theorem splitRefill (grid : List I) (unique : grid.Nodup) (capacity : I → R)
    (nonneg : ∀ i ∈ grid, 0 ≤ capacity i) (first second : R)
    (hp : 0 ≤ first) (hq : 0 ≤ second) (mass : total grid capacity = first + second) :
    ∃ α β : I → R, (∀ i ∈ grid, 0 ≤ α i ∧ 0 ≤ β i ∧ α i + β i = capacity i) ∧
      (∀ i ∉ grid, α i = 0 ∧ β i = 0) ∧ total grid α = first ∧ total grid β = second := by
  classical
  have enough : first ≤ total grid capacity := by grind
  obtain ⟨α,box,outside,ha⟩ := exactRefill grid unique capacity nonneg first hp enough
  let β := fun i => if i ∈ grid then capacity i - α i else 0
  have on (i : I) (hi : i ∈ grid) : β i = capacity i - α i := by simp [β,hi]
  refine ⟨α, β, ?_, ?_, ha, ?_⟩
  · intro i hi
    have b := box i hi
    rw [on i hi]
    grind
  · intro i hi
    exact ⟨outside i hi, by simp [β,hi]⟩
  · rw [total_congr on,total_sub,ha,mass]
    grind

/-- Discard the exterior and refill the interior. The same restored arrays
work for every permutation of the full grid. -/
theorem restoreGrid (inside outside : List I) (unique : (inside ++ outside).Nodup)
    (p q : I → R) (nonneg : ∀ i ∈ inside ++ outside, 0 ≤ p i ∧ 0 ≤ q i)
    (box : ∀ i ∈ inside, p i + q i ≤ 1)
    (mass : total (inside ++ outside) (fun i => p i + q i) = total inside (fun _ => 1)) :
    ∃ P Q : I → R, (∀ i ∈ inside, 0 ≤ P i ∧ 0 ≤ Q i ∧ P i + Q i = 1) ∧
      (∀ i ∉ inside, P i = 0 ∧ Q i = 0) ∧
      total (inside ++ outside) P = total (inside ++ outside) p ∧
      total (inside ++ outside) Q = total (inside ++ outside) q ∧
      ∀ shift : I → I, ((inside ++ outside).map shift).Perm (inside ++ outside) →
        total (inside ++ outside) (fun i => P i * Q (shift i)) -
          total (inside ++ outside) (fun i => p i * q (shift i)) ≤
          total inside (fun i => 1 - (p i + q i)) := by
  classical
  obtain ⟨insideUnique, _, separated⟩ := List.nodup_append.mp unique
  have disjoint (i : I) (hi : i ∈ outside) : i ∉ inside :=
    fun hj => separated i hj i hi rfl
  let room := fun i => 1 - (p i + q i)
  have roomNonnegative (i : I) (hi : i ∈ inside) : 0 ≤ room i := by
    have h := box i hi
    dsimp [room]
    grind
  have roomMass : total inside room = total outside p + total outside q := by
    rw [total_append,total_add,total_add] at mass
    change total inside (fun i => 1 - (p i + q i)) = _
    rw [total_sub,total_add]
    grind
  have outsideP : 0 ≤ total outside p :=
    total_nonneg (fun i hi => (nonneg i (List.mem_append_right inside hi)).1)
  have outsideQ : 0 ≤ total outside q :=
    total_nonneg (fun i hi => (nonneg i (List.mem_append_right inside hi)).2)
  obtain ⟨α,β,added,off,αMass,βMass⟩ := splitRefill inside insideUnique room roomNonnegative
    (total outside p) (total outside q) outsideP outsideQ roomMass
  let keep := fun (f : I → R) i => if i ∈ inside then f i else 0
  let P := fun i => keep p i + α i
  let Q := fun i => keep q i + β i
  have insideValues (i : I) (hi : i ∈ inside) : 0 ≤ P i ∧ 0 ≤ Q i ∧ P i + Q i = 1 := by
    obtain ⟨p0,q0⟩ := nonneg i (List.mem_append_left outside hi)
    obtain ⟨a0,b0,eq⟩ := added i hi
    simp only [P,Q,keep,ite_eq_left hi]
    dsimp [room] at eq
    grind
  have offValues (i : I) (hi : i ∉ inside) : P i = 0 ∧ Q i = 0 := by
    simp [P,Q,keep,hi,(off i hi).1,(off i hi).2,Semiring.add_zero]
  have massP : total (inside ++ outside) P = total (inside ++ outside) p := by
    rw [total_supported (fun i hi => (offValues i (disjoint i hi)).1),total_append]
    have same : total inside P = total inside (fun i => p i + α i) :=
      total_congr (fun i hi => by simp [P,keep,hi])
    rw [same,total_add,αMass]
  have massQ : total (inside ++ outside) Q = total (inside ++ outside) q := by
    rw [total_supported (fun i hi => (offValues i (disjoint i hi)).2),total_append]
    have same : total inside Q = total inside (fun i => q i + β i) :=
      total_congr (fun i hi => by simp [Q,keep,hi])
    rw [same,total_add,βMass]
  refine ⟨P,Q,insideValues,offValues,massP,massQ,?_⟩
  intro shift permutation
  have keptP (i : I) (hi : i ∈ inside ++ outside) : keep p i ≤ 1 := by
    by_cases h : i ∈ inside
    · have both := box i h
      have q0 := (nonneg i hi).2
      simp only [keep,ite_eq_left h]
      grind
    · simp only [keep,ite_eq_right h]
      exact Std.le_of_lt OrderedRing.zero_lt_one
  have restoredQ (i : I) (_hi : i ∈ inside ++ outside) : keep q i + β i ≤ 1 := by
    change Q i ≤ 1
    by_cases h : i ∈ inside
    · obtain ⟨p0, _,eq⟩ := insideValues i h
      grind
    · rw [(offValues i h).2]
      exact Std.le_of_lt OrderedRing.zero_lt_one
  have additions (i : I) : 0 ≤ α i ∧ 0 ≤ β i := by
    by_cases h : i ∈ inside
    · exact ⟨(added i h).1,(added i h).2.1⟩
    · obtain ⟨eqα,eqβ⟩ := off i h
      rw [eqα,eqβ]
      exact ⟨Std.le_refl _,Std.le_refl _⟩
  have inc := overlapIncrement _ shift permutation (keep p) (keep q) α β keptP restoredQ
    (fun i _ => (additions i).1) (fun i _ => (additions i).2)
  rw [total_supported (fun i hi => (off i (disjoint i hi)).1),
      total_supported (fun i hi => (off i (disjoint i hi)).2),αMass,βMass,← roomMass] at inc
  change total (inside ++ outside) (fun i => P i * Q (shift i)) -
    total (inside ++ outside) (fun i => keep p i * keep q (shift i)) ≤ total inside room at inc
  have keepBounds (f : I → R) (i : I) (h : 0 ≤ f i) :
      0 ≤ keep f i ∧ keep f i ≤ f i := by
    by_cases hi : i ∈ inside
    · simpa [keep,hi] using And.intro h (Std.le_refl (f i))
    · simpa [keep,hi] using And.intro (Std.le_refl (0 : R)) h
  have deletion : total (inside ++ outside) (fun i => keep p i * keep q (shift i)) ≤
      total (inside ++ outside) (fun i => p i * q (shift i)) := by
    apply total_le
    intro i hi
    have hit : shift i ∈ inside ++ outside := permutation.mem_iff.mp (List.mem_map.mpr ⟨i,hi,rfl⟩)
    have p0 := (nonneg i hi).1
    have pp := keepBounds p i p0
    have qq := keepBounds q (shift i) (nonneg _ hit).2
    exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right pp.2 qq.1)
      (OrderedRing.mul_le_mul_of_nonneg_left qq.2 p0)
  change total (inside ++ outside) (fun i => P i * Q (shift i)) -
    total (inside ++ outside) (fun i => p i * q (shift i)) ≤ total inside room
  grind

end Ordered

private theorem map_unique (shift : I → J) (inj : ∀ i j, shift i = shift j → i = j)
    {grid : List I} (unique : grid.Nodup) : (grid.map shift).Nodup := by
  induction grid with
  | nil => simp
  | cons i tail ih =>
    obtain ⟨fresh,only⟩ := List.nodup_cons.mp unique
    apply List.nodup_cons.mpr
    refine ⟨?_,ih only⟩
    intro hit
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp hit
    exact fresh ((inj j i eq) ▸ hj)

private theorem mod_small (x n : Nat) (bounded : x < n+n) :
    x % n = if x < n then x else x-n := by
  by_cases h : x < n
  · simpa only [ite_eq_left h] using Nat.mod_eq_of_lt h
  · rw [ite_eq_right h,Nat.mod_eq_sub_mod (by omega : x ≥ n),Nat.mod_eq_of_lt (by omega : x-n < n)]

/-- Translation by any residue is a permutation of the complete cyclic grid. -/
theorem cyclicPerm {n : Nat} (k : Fin n) :
    ((List.finRange n).map (fun i => i+k)).Perm (List.finRange n) := by
  have klt := k.isLt
  have injection (i j : Fin n) (e : i+k = j+k) : i = j := by
    have ilt := i.isLt
    have jlt := j.isLt
    have eq := congrArg Fin.val e
    simp only [Fin.val_add] at eq
    rw [mod_small _ _ (by omega : i.val+k.val < n+n),mod_small _ _ (by omega : j.val+k.val < n+n)] at eq
    apply Fin.ext
    split at eq <;> split at eq <;> omega
  have onto (j : Fin n) : ∃ i, i+k = j := by
    have jlt := j.isLt
    by_cases h : k.val ≤ j.val
    · let i : Fin n := ⟨j.val-k.val,by omega⟩
      have sum : i.val+k.val = j.val := by dsimp [i]; omega
      exact ⟨i,Fin.ext (by rw [Fin.val_add,sum,Nat.mod_eq_of_lt jlt])⟩
    · let i : Fin n := ⟨n+j.val-k.val,by omega⟩
      have sum : i.val+k.val = n+j.val := by dsimp [i]; omega
      refine ⟨i,Fin.ext ?_⟩
      rw [Fin.val_add,sum,mod_small _ _ (by omega : n+j.val < n+n),ite_eq_right (by omega : ¬ n+j.val < n)]
      omega
  apply (List.perm_ext_iff_of_nodup (map_unique _ injection (List.nodup_finRange n))
    (List.nodup_finRange n)).2
  intro j
  refine ⟨fun _ => List.mem_finRange j,fun _ => ?_⟩
  obtain ⟨i,e⟩ := onto j
  exact List.mem_map.mpr ⟨i,List.mem_finRange i,e⟩

section Ordered

variable [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]

theorem overlapIncrementCyclic {n : Nat} (k : Fin n) (p q α β : Fin n → R)
    (hp : ∀ i, p i ≤ 1) (hq : ∀ i, q i + β i ≤ 1)
    (ha : ∀ i, 0 ≤ α i) (hb : ∀ i, 0 ≤ β i) :
    total (List.finRange n) (fun i => (p i + α i) * (q (i+k) + β (i+k))) -
      total (List.finRange n) (fun i => p i * q (i+k)) ≤
      total (List.finRange n) α + total (List.finRange n) β :=
  overlapIncrement _ _ (cyclicPerm k) p q α β (fun i _ => hp i) (fun i _ => hq i)
    (fun i _ => ha i) (fun i _ => hb i)

/-- The restored arrays preserve both masses and obey the same capacity
bound simultaneously at every cyclic shift. -/
theorem restoreCyclic {n : Nat} (inside outside : List (Fin n))
    (partition : inside ++ outside = List.finRange n)
    (p q : Fin n → R) (nonneg : ∀ i, 0 ≤ p i ∧ 0 ≤ q i)
    (box : ∀ i ∈ inside, p i + q i ≤ 1)
    (mass : total (List.finRange n) (fun i => p i + q i) = total inside (fun _ => 1)) :
    ∃ P Q : Fin n → R, (∀ i ∈ inside, 0 ≤ P i ∧ 0 ≤ Q i ∧ P i + Q i = 1) ∧
      (∀ i ∉ inside, P i = 0 ∧ Q i = 0) ∧
      total (List.finRange n) P = total (List.finRange n) p ∧
      total (List.finRange n) Q = total (List.finRange n) q ∧
      ∀ k : Fin n, total (List.finRange n) (fun i => P i * Q (i+k)) -
        total (List.finRange n) (fun i => p i * q (i+k)) ≤
        total inside (fun i => 1 - (p i + q i)) := by
  have unique : (inside ++ outside).Nodup := by rw [partition]; exact List.nodup_finRange n
  obtain ⟨P,Q,hinside,hoff,hp,hq,compare⟩ := restoreGrid inside outside unique p q
    (fun i _ => nonneg i) box (by rw [partition]; exact mass)
  refine ⟨P,Q,hinside,hoff,?_,?_,?_⟩
  · simpa only [partition] using hp
  · simpa only [partition] using hq
  · intro k
    have perm : ((inside ++ outside).map (fun i => i+k)).Perm (inside ++ outside) := by
      rw [partition]
      exact cyclicPerm k
    simpa only [partition] using compare (fun i => i+k) perm

/-- The first half of the ordered list of `4n` midpoint labels. -/
def midpointInterior (n : Nat) : List (Fin (4*n)) := (List.finRange (4*n)).take (2*n)

/-- The finite restoration used by the midpoint sampling transfer, with
both unnormalized masses equal to `n`. -/
theorem restoreMidpoints (n : Nat) (p q : Fin (4*n) → R)
    (nonneg : ∀ i, 0 ≤ p i ∧ 0 ≤ q i) (box : ∀ i ∈ midpointInterior n, p i + q i ≤ 1)
    (hp : total (List.finRange (4*n)) p = OfNat.ofNat (α := R) n)
    (hq : total (List.finRange (4*n)) q = OfNat.ofNat (α := R) n) :
    ∃ P Q : Fin (4*n) → R,
      (∀ i ∈ midpointInterior n, 0 ≤ P i ∧ 0 ≤ Q i ∧ P i + Q i = 1) ∧
      (∀ i ∉ midpointInterior n, P i = 0 ∧ Q i = 0) ∧
      total (List.finRange (4*n)) P = OfNat.ofNat (α := R) n ∧
      total (List.finRange (4*n)) Q = OfNat.ofNat (α := R) n ∧
      ∀ k : Fin (4*n), total (List.finRange (4*n)) (fun i => P i * Q (i+k)) -
        total (List.finRange (4*n)) (fun i => p i * q (i+k)) ≤
        total (midpointInterior n) (fun i => 1 - (p i + q i)) := by
  have length : (midpointInterior n).length = n+n := by
    simp [midpointInterior,List.length_take]
    omega
  have totalMass : total (List.finRange (4*n)) (fun i => p i + q i) =
      total (midpointInterior n) (fun _ => 1) := by
    rw [total_add,hp,hq,total_ones,length,Semiring.ofNat_add]
  obtain ⟨P,Q,inside,off,pm,qm,compare⟩ := restoreCyclic (midpointInterior n) _
    (List.take_append_drop (2*n) (List.finRange (4*n))) p q nonneg box totalMass
  exact ⟨P,Q,inside,off,pm.trans hp,qm.trans hq,compare⟩

end Ordered

end Transfer

#print axioms Transfer.overlapIncrement
#print axioms Transfer.exactRefill
#print axioms Transfer.refillPairAtMost
#print axioms Transfer.splitRefill
#print axioms Transfer.restoreGrid
#print axioms Transfer.cyclicPerm
#print axioms Transfer.overlapIncrementCyclic
#print axioms Transfer.restoreCyclic
#print axioms Transfer.restoreMidpoints
