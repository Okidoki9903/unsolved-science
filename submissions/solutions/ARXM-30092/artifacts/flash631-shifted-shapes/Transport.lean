import Std

/-!
Finite switching estimates for tail counts. The vertex lists may differ.
Edges are a list, so different switches with the same endpoints all count.
All weights and constants are exact rationals.
-/

namespace Worley.Transport

variable {α β : Type}

/-- Finite sum over a list, with multiplicity. -/
def total (xs : List α) (f : α → Rat) : Rat := (xs.map f).sum

private theorem total_le {xs : List α} {f g : α → Rat}
    (h : ∀ x ∈ xs, f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [total, List.map_cons, List.sum_cons] at ht ⊢
    grind

private theorem total_add (xs : List α) (f g : α → Rat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total, Rat.add_zero]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    grind

private theorem total_mul (xs : List α) (c : Rat) (f : α → Rat) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Rat.mul_add]

variable [DecidableEq α]

private theorem total_single (xs : List α) (a : α) (f : α → Rat)
    (hd : xs.Nodup) :
    total xs (fun x => if a = x then f x else 0) = if a ∈ xs then f a else 0 := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.nodup_cons.mp hd
    specialize ih hs
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    by_cases h : a = x
    · subst x
      simp [hx, Rat.add_zero]
    · simp [h, Rat.zero_add]

/-- Group a sum over switches by either endpoint. -/
theorem count_by_endpoint (xs : List α) (es : List β) (p : β → α) (f : α → Rat)
    (hd : xs.Nodup) (hm : ∀ e ∈ es, p e ∈ xs) :
    total xs (fun x => f x * ((es.map p).count x : Rat)) =
      total es (fun e => f (p e)) := by
  have hz : (xs.map (fun _ => (0 : Rat))).sum = 0 := by
    clear hd hm
    induction xs <;> simp_all [Rat.zero_add]
  induction es with
  | nil => simp [total, hz]
  | cons e es ih =>
    have he := hm e (by simp)
    specialize ih (fun b hb => hm b (by simp [hb]))
    have step : (fun x => f x * (((e :: es).map p).count x : Rat)) =
        fun x => (if p e = x then f x else 0) + f x * ((es.map p).count x : Rat) := by
      funext x
      by_cases h : p e = x
      · simp [h, List.count_cons_self, Rat.mul_add, Rat.add_comm]
      · simp [h, List.count_cons_of_ne h, Rat.zero_add]
    rw [step, total_add, total_single xs (p e) f hd, ite_eq_left he, ih]
    simp [total]

variable {S T : List α} {E : List (α × α)}

/-- The witnesses enumerate every endpoint exactly once on its own side. -/
structure Switches (S T : List α) (E : List (α × α)) : Prop where
  sources : S.Nodup
  targets : T.Nodup
  src : ∀ e ∈ E, e.1 ∈ S
  dst : ∀ e ∈ E, e.2 ∈ T

def outdeg (E : List (α × α)) (x : α) : Nat := (E.map Prod.fst).count x
def indeg (E : List (α × α)) (y : α) : Nat := (E.map Prod.snd).count y

private theorem div_compare {a b c d : Rat} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  apply Rat.le_of_mul_le_mul_right _ hd
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hd)]
  apply Rat.le_of_mul_le_mul_right _ hb
  rw [Rat.mul_assoc, Rat.mul_comm d b, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hb)]
  exact h

theorem source_identity (G : Switches S T E) (W : α → Rat) (N : α → Nat) :
    total S (fun x => W x * outdeg E x / ((N x : Rat) + 1)) =
    total E (fun e => W e.1 / ((N e.1 : Rat) + 1)) := by
  rw [← count_by_endpoint S E Prod.fst (fun x => W x / ((N x : Rat) + 1)) G.sources G.src]
  congr 1
  funext x
  unfold outdeg
  simp only [Rat.div_def]
  grind

variable {W : α → Rat} {M N : α → Nat} {B K C : Rat}

/-- Dividing by the new tail count cancels the factor in the indegree bound.
The denominator is clamped to one to include targets with zero tail count. -/
theorem edge_bound (G : Switches S T E)
    (hw : ∀ y ∈ T, 0 ≤ W y) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (step : ∀ e ∈ E, N e.2 ≤ N e.1 + 1)
    (weight : ∀ e ∈ E, W e.1 ≤ K * W e.2)
    (cap : ∀ y ∈ T, (indeg E y : Rat) ≤ C * N y) :
    total E (fun e => W e.1 / ((N e.1 : Rat) + 1)) ≤ K * C * total T W := by
  let f := fun y => K * W y / (max 1 (N y) : Nat)
  have pos (y : α) : (0 : Rat) < (max 1 (N y) : Nat) := Rat.natCast_pos.mpr (by omega)
  apply Rat.le_trans (b := total E (fun e => f e.2))
  · apply total_le
    intro e he
    have ht := step e he
    have h1 : (0 : Rat) < (N e.1 : Rat) + 1 := by
      have h0 := Rat.natCast_nonneg (a := N e.1)
      grind
    have h2 : ((max 1 (N e.2) : Nat) : Rat) ≤ (N e.1 : Rat) + 1 := by
      simpa using (Rat.natCast_le_natCast.mpr
        (show max 1 (N e.2) ≤ N e.1 + 1 by omega))
    apply div_compare h1 (pos e.2)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (weight e he) Rat.natCast_nonneg)
      (Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg hk (hw _ (G.dst e he))))
  rw [← count_by_endpoint T E Prod.snd f G.targets G.dst, ← total_mul]
  apply total_le
  intro y hy
  have hcap := Rat.le_trans (cap y hy) (Rat.mul_le_mul_of_nonneg_left
    (Rat.natCast_le_natCast.mpr (Nat.le_max_right 1 (N y))) hc)
  apply Rat.le_of_mul_le_mul_right _ (pos y)
  change (K * W y / _ * (indeg E y : Rat)) * _ ≤ _
  rw [Rat.mul_assoc, Rat.mul_comm (indeg E y : Rat), ← Rat.mul_assoc,
    Rat.div_mul_cancel (Rat.ne_of_gt (pos y))]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hcap (Rat.mul_nonneg hk (hw y hy)))
  grind

/-- The weighted sum of source degrees with the tail discount. -/
theorem switching_bound (G : Switches S T E)
    (hw : ∀ y ∈ T, 0 ≤ W y) (hk : 0 ≤ K) (hc : 0 ≤ C)
    (step : ∀ e ∈ E, N e.2 ≤ N e.1 + 1)
    (weight : ∀ e ∈ E, W e.1 ≤ K * W e.2)
    (cap : ∀ y ∈ T, (indeg E y : Rat) ≤ C * N y) :
    total S (fun x => W x * outdeg E x / ((N x : Rat) + 1)) ≤ K * C * total T W := by
  rw [source_identity G]
  exact edge_bound G hw hk hc step weight cap

/-- A lower bound on the supply of switches controls the weighted sum of
tail-count ratios over the good sources. No normalization is needed. -/
theorem tail_ratio (G : Switches S T E)
    (hs : ∀ x ∈ S, 0 ≤ W x) (ht : ∀ y ∈ T, 0 ≤ W y)
    (hk : 0 ≤ K) (hc : 0 ≤ C)
    (step : ∀ e ∈ E, N e.2 ≤ N e.1 + 1)
    (weight : ∀ e ∈ E, W e.1 ≤ K * W e.2)
    (cap : ∀ y ∈ T, (indeg E y : Rat) ≤ C * N y)
    (supply : ∀ x ∈ S, B * ((M x : Rat) - N x) ≤ outdeg E x) :
    B * total S (fun x => W x * ((M x : Rat) + 1) / ((N x : Rat) + 1)) ≤
      B * total S W + K * C * total T W := by
  have upper := switching_bound G ht hk hc step weight cap
  apply Rat.le_trans (b := B * total S W +
      total S (fun x => W x * outdeg E x / ((N x : Rat) + 1))) _ (by grind)
  rw [← total_mul, ← total_mul, ← total_add]
  apply total_le
  intro x hx
  have hp : (0 : Rat) < (N x : Rat) + 1 := by
    have h0 := Rat.natCast_nonneg (a := N x)
    grind
  have hl := Rat.mul_le_mul_of_nonneg_left (supply x hx) (hs x hx)
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.mul_assoc B, Rat.div_mul_cancel (Rat.ne_of_gt hp), Rat.add_mul,
    Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  grind

/-- Normalized estimate for a good subset of the full target list, with positive total
mass. The missing sources contribute zero to the numerator. -/
theorem average_tail_ratio (G : Switches S T E)
    (ht : ∀ y ∈ T, 0 ≤ W y)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hb : 0 < B)
    (step : ∀ e ∈ E, N e.2 ≤ N e.1 + 1)
    (weight : ∀ e ∈ E, W e.1 ≤ K * W e.2)
    (cap : ∀ y ∈ T, (indeg E y : Rat) ≤ C * N y)
    (supply : ∀ x ∈ S, B * ((M x : Rat) - N x) ≤ outdeg E x)
    (sub : S ⊆ T) (hz : 0 < total T W) :
    total S (fun x => W x * ((M x : Rat) + 1) / ((N x : Rat) + 1)) / total T W ≤
      1 + K * C / B := by
  have hs : ∀ x ∈ S, 0 ≤ W x := fun x hx => ht x (sub hx)
  have hm : total S W ≤ total T W := by
    have eq := count_by_endpoint T S id W G.targets (fun _ h => sub h)
    simp only [List.map_id, id_eq] at eq
    rw [← eq]
    apply total_le
    intro x hx
    have h : (S.count x : Rat) ≤ 1 := by
      simpa using Rat.natCast_le_natCast.mpr (List.nodup_iff_count.mp G.sources x)
    simpa using Rat.mul_le_mul_of_nonneg_left h (ht x hx)
  have upper := tail_ratio G hs ht hk hc step weight cap supply
  have mass := Rat.mul_le_mul_of_nonneg_left hm (Rat.le_of_lt hb)
  apply Rat.le_of_mul_le_mul_right _ hz
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hz)]
  apply Rat.le_of_mul_le_mul_left _ hb
  rw [← Rat.mul_assoc B, Rat.mul_add, Rat.mul_comm B (K * C / B),
    Rat.div_mul_cancel (Rat.ne_of_gt hb)]
  grind

/-- In the reverse direction the incoming degree is at least B times the target tail count,
while a source has at most C switches per part counted by M. -/
theorem reverse_moment (G : Switches S T E)
    (hs : ∀ x ∈ S, 0 ≤ W x) (ht : ∀ y ∈ T, 0 ≤ W y) (hk : 0 ≤ K)
    (weight : ∀ e ∈ E, W e.2 ≤ K * W e.1)
    (supply : ∀ y ∈ T, B * N y ≤ (indeg E y : Rat))
    (cap : ∀ x ∈ S, (outdeg E x : Rat) ≤ C * M x) :
    B * total T (fun y => W y * N y) ≤ K * C * total S (fun x => W x * M x) := by
  apply Rat.le_trans (b := total E (fun e => W e.2))
  · rw [← count_by_endpoint T E Prod.snd W G.targets G.dst, ← total_mul]
    apply total_le
    intro y hy
    have h := Rat.mul_le_mul_of_nonneg_left (supply y hy) (ht y hy)
    rw [← Rat.mul_assoc, Rat.mul_comm B, Rat.mul_assoc]
    exact h
  apply Rat.le_trans (b := total E (fun e => K * W e.1)) (total_le weight)
  rw [← count_by_endpoint S E Prod.fst (fun x => K * W x) G.sources G.src, ← total_mul]
  apply total_le
  intro x hx
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (cap x hx) (Rat.mul_nonneg hk (hs x hx)))
  grind

/-! Strict partitions are represented by positive, distinct parts in any order. -/

def Strict (n : Nat) (xs : List Nat) : Prop :=
  xs.sum = n ∧ xs.Nodup ∧ ∀ x ∈ xs, 0 < x

def tail (y : Nat) (xs : List Nat) : Nat := xs.countP (fun x => y ≤ x)

/-- Replace the two parts u and r by their sum, allowing a reordering. -/
def Merge (src dst : List Nat) (u r : Nat) : Prop :=
  ∃ rest, src.Perm (u :: r :: rest) ∧ dst.Perm ((u + r) :: rest)

variable {src dst src' : List Nat} {n u r y u' : Nat}

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Merge.strict (m : Merge src dst u r) (h : Strict n src) (fresh : u + r ∉ src) :
    Strict n dst := by
  obtain ⟨rest, a, b⟩ := m
  obtain ⟨size, nd, pos⟩ := h
  have pos' : ∀ x ∈ u :: r :: rest, 0 < x := fun x hx => pos x (a.symm.subset hx)
  refine ⟨?_, b.nodup_iff.mpr ?_, ?_⟩
  · rw [← size, perm_sum a, perm_sum b]
    simp [Nat.add_assoc]
  · have nd' := a.nodup_iff.mp nd
    have f := mt a.mem_iff.mpr fresh
    simp only [List.mem_cons, List.nodup_cons] at nd' f ⊢
    grind
  · intro x hx
    have hx' := b.subset hx
    have hu := pos' u (by simp)
    rcases List.mem_cons.mp hx' with h | h
    · omega
    · exact pos' x (by simp [h])

theorem exists_strict_merge (h : Strict n src) (hu : u ∈ src) (hr : r ∈ src)
    (hne : r ≠ u) (fresh : u + r ∉ src) :
    ∃ dst, Merge src dst u r ∧ Strict n dst := by
  have hr' := (List.mem_erase_of_ne hne).mpr hr
  have m : Merge src ((u + r) :: (src.erase u).erase r) u r :=
    ⟨_, (List.perm_cons_erase hu).trans ((List.perm_cons_erase hr').cons u), .refl _⟩
  exact ⟨_, m, m.strict h fresh⟩

/-- The destination and the two numbers u + r and r recover the source
up to permutation. -/
theorem Merge.inverse_unique (m : Merge src dst u r) (m' : Merge src' dst u' r)
    (same : u + r = u' + r) : src.Perm src' := by
  have : u = u' := by omega
  subst u'
  obtain ⟨_, a, b⟩ := m
  obtain ⟨_, a', b'⟩ := m'
  exact a.trans (((b.symm.trans b').cons_inv.cons r |>.cons u).trans a'.symm)

theorem Merge.tail_step (m : Merge src dst u r) (y : Nat) :
    tail y dst ≤ tail y src + 1 := by
  obtain ⟨_, a, b⟩ := m
  unfold tail
  rw [a.countP_eq, b.countP_eq]
  simp only [List.countP_cons]
  split <;> omega

theorem Merge.tail_exact (m : Merge src dst u r) (hr : r < u) (hu : u < y)
    (hy : y ≤ u + r) : tail y dst = tail y src + 1 := by
  obtain ⟨_, a, b⟩ := m
  unfold tail
  rw [a.countP_eq, b.countP_eq]
  simp [hy, Nat.not_le.mpr hu, Nat.not_le.mpr (Nat.lt_trans hr hu)]

/-- The discount estimate for a list of merges at two tail thresholds.
Only the weight and degree estimates are needed from the chosen family. -/
theorem merge_average {S T : List (List Nat)} {E : List (List Nat × List Nat)}
    {W : List Nat → Rat} {z y : Nat} (G : Switches S T E)
    (ht : ∀ t ∈ T, 0 ≤ W t)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hb : 0 < B)
    (merges : ∀ e ∈ E, ∃ u r, Merge e.1 e.2 u r)
    (weight : ∀ e ∈ E, W e.1 ≤ K * W e.2)
    (cap : ∀ t ∈ T, (indeg E t : Rat) ≤ C * tail y t)
    (supply : ∀ s ∈ S, B * ((tail z s : Rat) - tail y s) ≤ outdeg E s)
    (sub : S ⊆ T) (hz : 0 < total T W) :
    total S (fun s => W s * ((tail z s : Rat) + 1) / ((tail y s : Rat) + 1)) /
        total T W ≤ 1 + K * C / B := by
  apply average_tail_ratio G ht hk hc hb _ weight cap supply sub hz
  intro e he
  obtain ⟨_, _, m⟩ := merges e he
  exact m.tail_step y

end Worley.Transport
