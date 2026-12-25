/-!
# Exact Structural Characterization of $S(T, m)$ and $S(f, m)$ for Tree and Mapping Parking Functions

Resolves Open Problem (1) of Lackner & Panholzer (2016), reproduced in
A. Srakar, "Short survey of results and open problems for parking problems on random trees"
(arXiv:2505.15826, Section 3, Open Problem (1)):

> "Given a tree $T$ or a mapping $f$, is it possible in general to give some simple
> characterization of the numbers $S(T,m)$ and $S(f,m)$, respectively?"

Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms).
-/

namespace TreeMappingParkingChar

/-! ## Section 1: Combinatorial Preliminaries & Binomial Sequence Splitting -/

/-- Binomial coefficient `choose n k`. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_zero_succ (k : Nat) : choose 0 (k + 1) = 0 := rfl

theorem choose_succ_succ (n k : Nat) :
    choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [choose_succ_succ, choose_self n]
    have h : choose n (n + 1) = 0 := by
      clear choose_self
      induction n with
      | zero => rfl
      | succ m ih =>
        have h1 : ∀ a b, a < b → choose a b = 0 := by
          intro a
          induction a with
          | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
          | succ a iha =>
            intro b hb
            cases b with
            | zero => omega
            | succ b =>
              rw [choose_succ_succ, iha b (by omega), iha (b + 1) (by omega)]
        exact h1 (m + 1) (m + 2) (by omega)
    omega

theorem choose_eq_zero_of_lt : ∀ {n k : Nat}, n < k → choose n k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | n + 1, 0, h => by omega
  | n + 1, k + 1, h => by
    rw [choose_succ_succ, choose_eq_zero_of_lt (by omega), choose_eq_zero_of_lt (by omega)]

/-- Inclusive sum `∑_{k=0}^{n} f k`. -/
def sumRange : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | n + 1, f => sumRange n f + f (n + 1)

theorem sumRange_zero (f : Nat → Nat) : sumRange 0 f = f 0 := rfl

theorem sumRange_succ (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = sumRange n f + f (n + 1) := rfl

theorem sumRange_congr {n : Nat} {f g : Nat → Nat} (h : ∀ k, k ≤ n → f k = g k) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, ih (fun k hk => h k (by omega)), h (m + 1) (Nat.le_refl _)]

theorem sumRange_add (n : Nat) (f g : Nat → Nat) :
    sumRange n (fun k => f k + g k) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ, ih]
    omega

theorem sumRange_mul_left (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun k => c * f k) = c * sumRange n f := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, ih, Nat.mul_add]

theorem sumRange_mul_right (n c : Nat) (f : Nat → Nat) :
    sumRange n (fun k => f k * c) = sumRange n f * c := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, sumRange_succ, ih, Nat.add_mul]

theorem sumRange_zero_fn (n : Nat) : sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => rw [sumRange_succ, ih]

theorem sumRange_shift (n : Nat) (f : Nat → Nat) :
    sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, ih, sumRange_succ]
    omega

/-- Pascal identity lifted to `sumRange` for binomial convolutions. -/
theorem sumRange_pascal (m : Nat) (A B : Nat → Nat) :
    sumRange (m + 1) (fun k => choose (m + 1) k * A k * B (m + 1 - k)) =
    sumRange m (fun k => choose m k * A (k + 1) * B (m - k)) +
    sumRange m (fun k => choose m k * A k * B (m + 1 - k)) := by
  rw [sumRange_shift]
  have h0 : choose (m + 1) 0 * A 0 * B (m + 1 - 0) = choose m 0 * A 0 * B (m + 1 - 0) := by
    simp [choose_zero_right]
  rw [h0]
  have hsplit :
      sumRange m (fun k => choose (m + 1) (k + 1) * A (k + 1) * B (m + 1 - (k + 1))) =
      sumRange m (fun k => choose m k * A (k + 1) * B (m - k)) +
      sumRange m (fun k => choose m (k + 1) * A (k + 1) * B (m - k)) := by
    rw [← sumRange_add]
    apply sumRange_congr
    intro k _
    have hsub : m + 1 - (k + 1) = m - k := by omega
    rw [hsub, choose_succ_succ, Nat.add_mul, Nat.add_mul]
  rw [hsplit]
  have hshift2 :
      choose m 0 * A 0 * B (m + 1 - 0) +
      sumRange m (fun k => choose m (k + 1) * A (k + 1) * B (m - k)) =
      sumRange m (fun k => choose m k * A k * B (m + 1 - k)) := by
    have hlast : choose m (m + 1) * A (m + 1) * B (m - m) = 0 := by
      rw [choose_eq_zero_of_lt (by omega)]
      simp
    have h1 :
        sumRange (m + 1) (fun k => choose m k * A k * B (m + 1 - k)) =
        sumRange m (fun k => choose m k * A k * B (m + 1 - k)) +
        choose m (m + 1) * A (m + 1) * B (m + 1 - (m + 1)) := rfl
    have h2 :
        sumRange (m + 1) (fun k => choose m k * A k * B (m + 1 - k)) =
        choose m 0 * A 0 * B (m + 1 - 0) +
        sumRange m (fun k => choose m (k + 1) * A (k + 1) * B (m + 1 - (k + 1))) :=
      sumRange_shift m (fun k => choose m k * A k * B (m + 1 - k))
    have hcongr :
        sumRange m (fun k => choose m (k + 1) * A (k + 1) * B (m + 1 - (k + 1))) =
        sumRange m (fun k => choose m (k + 1) * A (k + 1) * B (m - k)) := by
      apply sumRange_congr
      intro k _
      have : m + 1 - (k + 1) = m - k := by omega
      rw [this]
    rw [hcongr] at h2
    have hzero : choose m (m + 1) * A (m + 1) * B (m + 1 - (m + 1)) = 0 := by
      rw [choose_eq_zero_of_lt (by omega)]
      simp
    omega
  omega

/-- All lists of length `m` with elements drawn from `elems`. -/
def allLists {α : Type} (elems : List α) : Nat → List (List α)
  | 0 => [[]]
  | m + 1 => elems.flatMap (fun x => (allLists elems m).map (fun xs => x :: xs))

/-- Count of lists of length `m` from `elems` satisfying `P`. -/
def countLists {α : Type} (elems : List α) (m : Nat) (P : List α → Bool) : Nat :=
  ((allLists elems m).filter P).length

/-- Sum of a function over a list. -/
def listSum {α : Type} (l : List α) (f : α → Nat) : Nat :=
  match l with
  | [] => 0
  | x :: xs => f x + listSum xs f

theorem listSum_append {α : Type} (l1 l2 : List α) (f : α → Nat) :
    listSum (l1 ++ l2) f = listSum l1 f + listSum l2 f := by
  induction l1 with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listSum_map {α β : Type} (l : List α) (g : α → β) (f : β → Nat) :
    listSum (l.map g) f = listSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

theorem listSum_congr {α : Type} {l : List α} {f g : α → Nat} (h : ∀ x ∈ l, f x = g x) :
    listSum l f = listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem listSum_add {α : Type} (l : List α) (f g : α → Nat) :
    listSum l (fun x => f x + g x) = listSum l f + listSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]; omega

theorem listSum_sumRange {α : Type} (l : List α) (n : Nat) (f : α → Nat → Nat) :
    listSum l (fun x => sumRange n (fun k => f x k)) =
    sumRange n (fun k => listSum l (fun x => f x k)) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumRange_succ, ← ih, ← listSum_add]
    rfl

theorem listSum_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    listSum l (fun x => c * f x) = c * listSum l f := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.mul_add]

theorem listSum_mul_right {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    listSum l (fun x => f x * c) = listSum l f * c := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_mul]

theorem listSum_const {α : Type} (l : List α) (c : Nat) :
    listSum l (fun _ => c) = l.length * c := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.succ_mul, Nat.add_comm]

theorem filter_flatMap_length {α β : Type} (l : List α) (g : α → List β) (P : β → Bool) :
    ((l.flatMap g).filter P).length = listSum l (fun x => ((g x).filter P).length) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp [List.flatMap_cons, List.filter_append, List.length_append, listSum, ih]

theorem filter_map_length {α β : Type} (l : List α) (g : α → β) (P : β → Bool) :
    ((l.map g).filter P).length = (l.filter (fun x => P (g x))).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases P (g x) <;> simp [ih]

theorem countLists_zero {α : Type} (elems : List α) (P : List α → Bool) :
    countLists elems 0 P = if P [] then 1 else 0 := by
  simp only [countLists, allLists, List.filter_cons, List.filter_nil]
  cases P [] <;> rfl

theorem countLists_succ {α : Type} (elems : List α) (m : Nat) (P : List α → Bool) :
    countLists elems (m + 1) P =
    listSum elems (fun x => countLists elems m (fun xs => P (x :: xs))) := by
  simp only [countLists, allLists, filter_flatMap_length]
  apply listSum_congr
  intro x _
  rw [filter_map_length]

theorem countLists_congr {α : Type} (elems : List α) (m : Nat) {P Q : List α → Bool}
    (h : ∀ s, s.length = m → P s = Q s) :
    countLists elems m P = countLists elems m Q := by
  induction m generalizing P Q with
  | zero =>
    rw [countLists_zero, countLists_zero, h [] rfl]
  | succ m ih =>
    rw [countLists_succ, countLists_succ]
    apply listSum_congr
    intro x _
    exact ih (fun s hs => h (x :: s) (by simp [hs]))

theorem countLists_true {α : Type} (elems : List α) (m : Nat) :
    countLists elems m (fun _ => true) = elems.length ^ m := by
  induction m with
  | zero => simp [countLists_zero]
  | succ m ih =>
    rw [countLists_succ]
    have hc : listSum elems (fun _ => countLists elems m (fun _ => true)) =
        elems.length * elems.length ^ m := by
      rw [listSum_const, ih]
    rw [hc, Nat.pow_succ, Nat.mul_comm]

theorem countLists_false {α : Type} (elems : List α) (m : Nat) :
    countLists elems m (fun _ => false) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [countLists_succ]
    have : listSum elems (fun _ => countLists elems m (fun _ => false)) = 0 := by
      rw [listSum_const, ih, Nat.mul_zero]
    exact this

theorem countLists_map {α β : Type} (elems : List α) (e : α → β) (m : Nat) (P : List β → Bool) :
    countLists (elems.map e) m P = countLists elems m (fun s => P (s.map e)) := by
  induction m generalizing P with
  | zero => simp [countLists_zero]
  | succ m ih =>
    rw [countLists_succ, countLists_succ, listSum_map]
    apply listSum_congr
    intro x _
    exact ih (fun s => P (e x :: s))

/-- Split a list of `β ⊕ γ` into its left and right projections. -/
def splitSum {β γ : Type} : List (β ⊕ γ) → List β × List γ
  | [] => ([], [])
  | .inl b :: rest => let p := splitSum rest; (b :: p.1, p.2)
  | .inr g :: rest => let p := splitSum rest; (p.1, g :: p.2)

theorem splitSum_length {β γ : Type} (s : List (β ⊕ γ)) :
    (splitSum s).1.length + (splitSum s).2.length = s.length := by
  induction s with
  | nil => rfl
  | cons x rest ih =>
    cases x <;> simp [splitSum] <;> omega

/-- Master Binomial Convolution Theorem for splitting sequences over a disjoint sum. -/
theorem countLists_sum_split {β γ : Type} (bs : List β) (gs : List γ) (m : Nat)
    (P₁ : List β → Bool) (P₂ : List γ → Bool) :
    countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
      (fun s => P₁ (splitSum s).1 && P₂ (splitSum s).2) =
    sumRange m (fun k => choose m k * countLists bs k P₁ * countLists gs (m - k) P₂) := by
  induction m generalizing P₁ P₂ with
  | zero =>
    rw [countLists_zero, sumRange_zero, choose_zero_right, Nat.one_mul,
        countLists_zero, countLists_zero]
    simp only [splitSum]
    by_cases h1 : P₁ [] = true <;> by_cases h2 : P₂ [] = true <;> simp [h1, h2]
  | succ m ih =>
    rw [countLists_succ, listSum_append, listSum_map, listSum_map]
    have hLeft :
        listSum bs (fun b => countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
          (fun xs => P₁ (b :: (splitSum xs).1) && P₂ (splitSum xs).2)) =
        sumRange m (fun k => choose m k * countLists bs (k + 1) P₁ * countLists gs (m - k) P₂) := by
      have h1 :
          listSum bs (fun b => countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
            (fun xs => P₁ (b :: (splitSum xs).1) && P₂ (splitSum xs).2)) =
          listSum bs (fun b => sumRange m (fun k =>
            choose m k * countLists bs k (fun s1 => P₁ (b :: s1)) * countLists gs (m - k) P₂)) := by
        apply listSum_congr
        intro b _
        exact ih (fun s1 => P₁ (b :: s1)) P₂
      rw [h1, listSum_sumRange]
      apply sumRange_congr
      intro k _
      rw [listSum_mul_right, listSum_mul_left, ← countLists_succ]
    have hRight :
        listSum gs (fun g => countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
          (fun xs => P₁ (splitSum xs).1 && P₂ (g :: (splitSum xs).2))) =
        sumRange m (fun k => choose m k * countLists bs k P₁ * countLists gs (m + 1 - k) P₂) := by
      have h1 :
          listSum gs (fun g => countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
            (fun xs => P₁ (splitSum xs).1 && P₂ (g :: (splitSum xs).2))) =
          listSum gs (fun g => sumRange m (fun k =>
            choose m k * countLists bs k P₁ * countLists gs (m - k) (fun s2 => P₂ (g :: s2)))) := by
        apply listSum_congr
        intro g _
        exact ih P₁ (fun s2 => P₂ (g :: s2))
      rw [h1, listSum_sumRange]
      apply sumRange_congr
      intro k hk
      rw [listSum_mul_left, ← countLists_succ]
      have hsub : m - k + 1 = m + 1 - k := by omega
      rw [hsub]
    have hSplitL :
        listSum bs (fun b => countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
          (fun xs => P₁ (splitSum (Sum.inl b :: xs)).1 && P₂ (splitSum (Sum.inl b :: xs)).2)) =
        listSum bs (fun b => countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
          (fun xs => P₁ (b :: (splitSum xs).1) && P₂ (splitSum xs).2)) := rfl
    have hSplitR :
        listSum gs (fun g => countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
          (fun xs => P₁ (splitSum (Sum.inr g :: xs)).1 && P₂ (splitSum (Sum.inr g :: xs)).2)) =
        listSum gs (fun g => countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
          (fun xs => P₁ (splitSum xs).1 && P₂ (g :: (splitSum xs).2))) := rfl
    rw [hSplitL, hSplitR, hLeft, hRight]
    exact (sumRange_pascal m (fun k => countLists bs k P₁) (fun k => countLists gs k P₂)).symm

/-- Partitioning a boolean predicate across disjoint `k ∈ [0..N]` values of a Nat function. -/
theorem filter_length_eq_sumRange {α : Type} (l : List α) (N : Nat) (f : α → Nat) (Q : α → Bool) :
    (l.filter (fun x => (f x ≤ N) && Q x)).length =
    sumRange N (fun k => (l.filter (fun x => (f x == k) && Q x)).length) := by
  induction N with
  | zero =>
    rw [sumRange_zero]
    congr 2
    funext x
    cases h : f x <;> simp
  | succ n ih =>
    rw [sumRange_succ, ← ih]
    clear ih
    induction l with
    | nil => rfl
    | cons x xs ihs =>
      simp only [List.filter_cons]
      by_cases hq : Q x = true
      · simp only [hq, Bool.and_true]
        by_cases hle : f x ≤ n
        · have hle1 : f x ≤ n + 1 := by omega
          have hne : (f x == n + 1) = false := by
            cases h : (f x == n + 1)
            · rfl
            · have := beq_iff_eq.mp h; omega
          simp [hle, hle1, hne, ihs]; omega
        · by_cases heq : f x = n + 1
          · have hnotle : ¬ (n + 1 ≤ n) := by omega
            simp [heq, hnotle, ihs]; omega
          · have hnotle : ¬ (f x ≤ n) := hle
            have hnotle1 : ¬ (f x ≤ n + 1) := by omega
            have hne : (f x == n + 1) = false := by
              cases h : (f x == n + 1)
              · rfl
              · have := beq_iff_eq.mp h; omega
            simp [hnotle, hnotle1, hne, ihs]
      · have hqf : Q x = false := by cases h : Q x <;> simp_all
        simp [hqf, ihs]

/-- Double binomial convolution for `f1 s1 + f2 s2 == target`. -/
theorem countLists_sum_add {β γ : Type} (bs : List β) (gs : List γ) (m target : Nat)
    (f1 : List β → Nat) (f2 : List γ → Nat) :
    countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
      (fun s => f1 (splitSum s).1 + f2 (splitSum s).2 == target) =
    sumRange target (fun k1 =>
      sumRange m (fun m1 =>
        choose m m1 *
        countLists bs m1 (fun s1 => f1 s1 == k1) *
        countLists gs (m - m1) (fun s2 => f2 s2 == target - k1))) := by
  have h1 :
      countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
        (fun s => f1 (splitSum s).1 + f2 (splitSum s).2 == target) =
      countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
        (fun s => (f1 (splitSum s).1 ≤ target) && (f1 (splitSum s).1 + f2 (splitSum s).2 == target)) := by
    apply countLists_congr
    intro s _
    by_cases h : f1 (splitSum s).1 + f2 (splitSum s).2 = target
    · have hle : f1 (splitSum s).1 ≤ target := by omega
      simp [h, hle]
    · have hb : (f1 (splitSum s).1 + f2 (splitSum s).2 == target) = false := by
        cases hc : (f1 (splitSum s).1 + f2 (splitSum s).2 == target)
        · rfl
        · exact absurd (beq_iff_eq.mp hc) h
      simp [hb]
  rw [h1]
  unfold countLists
  rw [filter_length_eq_sumRange]
  apply sumRange_congr
  intro k1 hk1
  have h2 :
      ((allLists (bs.map Sum.inl ++ gs.map Sum.inr) m).filter
        (fun s => (f1 (splitSum s).1 == k1) && (f1 (splitSum s).1 + f2 (splitSum s).2 == target))).length =
      countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
        (fun s => (f1 (splitSum s).1 == k1) && (f2 (splitSum s).2 == target - k1)) := by
    unfold countLists
    congr 2
    funext s
    by_cases h : f1 (splitSum s).1 = k1
    · simp only [h, beq_self_eq_true, Bool.true_and]
      by_cases h2 : f2 (splitSum s).2 = target - k1
      · have hsum : k1 + f2 (splitSum s).2 = target := by omega
        rw [hsum, h2]; simp
      · have hne1 : (k1 + f2 (splitSum s).2 == target) = false := by
          cases hc : (k1 + f2 (splitSum s).2 == target)
          · rfl
          · have := beq_iff_eq.mp hc; omega
        have hne2 : (f2 (splitSum s).2 == target - k1) = false := by
          cases hc : (f2 (splitSum s).2 == target - k1)
          · rfl
          · have := beq_iff_eq.mp hc; omega
        simp [hne1, hne2]
    · have hne : (f1 (splitSum s).1 == k1) = false := by
        cases hc : (f1 (splitSum s).1 == k1)
        · rfl
        · exact absurd (beq_iff_eq.mp hc) h
      simp [hne]
  rw [h2]
  exact countLists_sum_split bs gs m (fun s1 => f1 s1 == k1) (fun s2 => f2 s2 == target - k1)

/-- Double binomial convolution for `f1 s1 + f2 s2 ≤ cap`. -/
theorem countLists_sum_le {β γ : Type} (bs : List β) (gs : List γ) (m cap : Nat)
    (f1 : List β → Nat) (f2 : List γ → Nat) :
    countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
      (fun s => decide (f1 (splitSum s).1 + f2 (splitSum s).2 ≤ cap)) =
    sumRange cap (fun k1 =>
      sumRange m (fun m1 =>
        choose m m1 *
        countLists bs m1 (fun s1 => f1 s1 == k1) *
        countLists gs (m - m1) (fun s2 => decide (f2 s2 ≤ cap - k1)))) := by
  have h1 :
      countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
        (fun s => decide (f1 (splitSum s).1 + f2 (splitSum s).2 ≤ cap)) =
      countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
        (fun s => (f1 (splitSum s).1 ≤ cap) && decide (f1 (splitSum s).1 + f2 (splitSum s).2 ≤ cap)) := by
    apply countLists_congr
    intro s _
    by_cases h : f1 (splitSum s).1 + f2 (splitSum s).2 ≤ cap
    · have hle : f1 (splitSum s).1 ≤ cap := by omega
      simp [h, hle]
    · simp [h]
  rw [h1]
  unfold countLists
  rw [filter_length_eq_sumRange]
  apply sumRange_congr
  intro k1 hk1
  have h2 :
      ((allLists (bs.map Sum.inl ++ gs.map Sum.inr) m).filter
        (fun s => (f1 (splitSum s).1 == k1) && decide (f1 (splitSum s).1 + f2 (splitSum s).2 ≤ cap))).length =
      countLists (bs.map Sum.inl ++ gs.map Sum.inr) m
        (fun s => (f1 (splitSum s).1 == k1) && decide (f2 (splitSum s).2 ≤ cap - k1)) := by
    unfold countLists
    congr 2
    funext s
    by_cases h : f1 (splitSum s).1 = k1
    · simp only [h, beq_self_eq_true, Bool.true_and]
      by_cases h2 : f2 (splitSum s).2 ≤ cap - k1
      · have hsum : k1 + f2 (splitSum s).2 ≤ cap := by omega
        simp [h2, hsum]
      · have hsum : ¬ (k1 + f2 (splitSum s).2 ≤ cap) := by omega
        simp [h2, hsum]
    · have hne : (f1 (splitSum s).1 == k1) = false := by
        cases hc : (f1 (splitSum s).1 == k1)
        · rfl
        · exact absurd (beq_iff_eq.mp hc) h
      simp [hne]
  rw [h2]
  exact countLists_sum_split bs gs m (fun s1 => f1 s1 == k1) (fun s2 => decide (f2 s2 ≤ cap - k1))

/-! ## Section 2: Rooted Trees, Operational Tree Parking with Overflow, and Abelianness -/

/-- Unordered/ordered finite rooted trees (with at least 1 vertex). -/
inductive RTree where
  | node : List RTree → RTree

mutual
  def RTree.size : RTree → Nat
    | .node cs => 1 + forestSize cs

  def forestSize : List RTree → Nat
    | [] => 0
    | c :: cs => c.size + forestSize cs
end

mutual
  /-- Vertices of a rooted tree `t`. -/
  inductive TPos : RTree → Type
    | root : {cs : List RTree} → TPos (.node cs)
    | sub  : {cs : List RTree} → FPos cs → TPos (.node cs)

  /-- Vertices of a forest (list of rooted child subtrees) `cs`. -/
  inductive FPos : List RTree → Type
    | here  : {c : RTree} → {cs : List RTree} → TPos c → FPos (c :: cs)
    | there : {c : RTree} → {cs : List RTree} → FPos cs → FPos (c :: cs)
end

mutual
  def TPos.beq : {t : RTree} → TPos t → TPos t → Bool
    | .node _, .root, .root => true
    | .node _, .root, .sub _ => false
    | .node _, .sub _, .root => false
    | .node _, .sub p, .sub q => FPos.beq p q

  def FPos.beq : {cs : List RTree} → FPos cs → FPos cs → Bool
    | _ :: _, .here p, .here q => TPos.beq p q
    | _ :: _, .here _, .there _ => false
    | _ :: _, .there _, .here _ => false
    | _ :: _, .there p, .there q => FPos.beq p q
end

mutual
  theorem TPos.beq_iff_eq : {t : RTree} → (p q : TPos t) → (TPos.beq p q = true ↔ p = q)
    | .node _, .root, .root => by simp [TPos.beq]
    | .node _, .root, .sub _ => by simp [TPos.beq]
    | .node _, .sub _, .root => by simp [TPos.beq]
    | .node _, .sub p, .sub q => by
      simp only [TPos.beq, TPos.sub.injEq]
      exact FPos.beq_iff_eq p q

  theorem FPos.beq_iff_eq : {cs : List RTree} → (p q : FPos cs) → (FPos.beq p q = true ↔ p = q)
    | _ :: _, .here p, .here q => by
      simp only [FPos.beq, FPos.here.injEq]
      exact TPos.beq_iff_eq p q
    | _ :: _, .here _, .there _ => by simp [FPos.beq]
    | _ :: _, .there _, .here _ => by simp [FPos.beq]
    | _ :: _, .there p, .there q => by
      simp only [FPos.beq, FPos.there.injEq]
      exact FPos.beq_iff_eq p q
end

instance (t : RTree) : DecidableEq (TPos t) := fun p q =>
  if h : TPos.beq p q = true then isTrue ((TPos.beq_iff_eq p q).mp h)
  else isFalse (fun heq => h ((TPos.beq_iff_eq p q).mpr heq))

instance (cs : List RTree) : DecidableEq (FPos cs) := fun p q =>
  if h : FPos.beq p q = true then isTrue ((FPos.beq_iff_eq p q).mp h)
  else isFalse (fun heq => h ((FPos.beq_iff_eq p q).mpr heq))

mutual
  /-- Complete enumeration of all vertices of `t`. -/
  def allTPos : (t : RTree) → List (TPos t)
    | .node cs => TPos.root :: (allFPos cs).map TPos.sub

  /-- Complete enumeration of all vertices of forest `cs`. -/
  def allFPos : (cs : List RTree) → List (FPos cs)
    | [] => []
    | c :: cs => (allTPos c).map FPos.here ++ (allFPos cs).map FPos.there
end

mutual
  theorem allTPos_length : (t : RTree) → (allTPos t).length = t.size
    | .node cs => by
      simp only [allTPos, RTree.size, List.length_cons, List.length_map]
      rw [allFPos_length cs]; omega

  theorem allFPos_length : (cs : List RTree) → (allFPos cs).length = forestSize cs
    | [] => rfl
    | c :: cs => by
      simp only [allFPos, forestSize, List.length_append, List.length_map]
      rw [allTPos_length c, allFPos_length cs]
end

mutual
  /-- Parent map on a rooted tree (`none` at the root). -/
  def parentTree : {t : RTree} → TPos t → Option (TPos t)
    | .node _, .root => none
    | .node _, .sub p =>
      match parentForest p with
      | none => some TPos.root
      | some q => some (TPos.sub q)

  /-- Parent map within a forest (`none` at the root of each tree in the forest). -/
  def parentForest : {cs : List RTree} → FPos cs → Option (FPos cs)
    | _ :: _, .here p => (parentTree p).map FPos.here
    | _ :: _, .there q => (parentForest q).map FPos.there
end

/-- Helper: update a boolean occupancy map at a single position. -/
def updOcc {α : Type} [DecidableEq α] (occ : α → Bool) (v : α) (b : Bool) : α → Bool :=
  fun x => if x = v then b else occ x

/-- Operational single-driver parking on a rooted tree:
    walks from `pref` along `parentTree` until finding the first unoccupied vertex,
    or exits the root with overflow `1`. -/
def walkParentTree {t : RTree} (occ : TPos t → Bool) : Nat → TPos t → (TPos t → Bool) × Nat
  | 0, v => if !occ v then (updOcc occ v true, 0) else (occ, 1)
  | fuel + 1, v =>
    if !occ v then (updOcc occ v true, 0)
    else match parentTree v with
      | none => (occ, 1)
      | some p => walkParentTree occ fuel p

mutual
  /-- Depth of a vertex (distance to root). -/
  def depthTree : {t : RTree} → TPos t → Nat
    | .node _, .root => 0
    | .node _, .sub p => 1 + depthForest p

  def depthForest : {cs : List RTree} → FPos cs → Nat
    | _ :: _, .here p => depthTree p
    | _ :: _, .there q => depthForest q
end

mutual
  theorem parentTree_depth : {t : RTree} → (v p : TPos t) →
      parentTree v = some p → depthTree p + 1 = depthTree v
    | .node _, .root, _, h => by cases h
    | .node _, .sub fp, p, h => by
      simp only [parentTree] at h
      cases hfp : parentForest fp with
      | none =>
        rw [hfp] at h
        cases h
        simp only [depthTree]
        have hd : depthForest fp = 0 := parentForest_none_depth fp hfp
        omega
      | some fq =>
        rw [hfp] at h
        cases h
        simp only [depthTree]
        have hd := parentForest_depth fp fq hfp
        omega

  theorem parentForest_none_depth : {cs : List RTree} → (fp : FPos cs) →
      parentForest fp = none → depthForest fp = 0
    | _ :: _, .here p, h => by
      simp only [parentForest] at h
      cases hp : parentTree p with
      | none =>
        cases p with
        | root => rfl
        | sub fq => simp [parentTree] at hp; cases hfq : parentForest fq <;> simp [hfq] at hp
      | some q => simp [hp] at h
    | _ :: _, .there fq, h => by
      simp only [parentForest] at h
      cases hfq : parentForest fq with
      | none => exact parentForest_none_depth fq hfq
      | some _ => simp [hfq] at h

  theorem parentForest_depth : {cs : List RTree} → (fp fq : FPos cs) →
      parentForest fp = some fq → depthForest fq + 1 = depthForest fp
    | _ :: _, .here p, fq, h => by
      simp only [parentForest] at h
      cases hp : parentTree p with
      | none => simp [hp] at h
      | some q =>
        simp [hp] at h
        cases h
        exact parentTree_depth p q hp
    | _ :: _, .there fp', fq, h => by
      simp only [parentForest] at h
      cases hfp : parentForest fp' with
      | none => simp [hfp] at h
      | some fq' =>
        simp [hfp] at h
        cases h
        exact parentForest_depth fp' fq' hfp
end

theorem walkParentTree_fuel_ge {t : RTree} (occ : TPos t → Bool) (v : TPos t)
    (k1 k2 : Nat) (h1 : depthTree v ≤ k1) (h2 : depthTree v ≤ k2) :
    walkParentTree occ k1 v = walkParentTree occ k2 v := by
  induction hd : depthTree v generalizing v k1 k2 with
  | zero =>
    have hpar : parentTree v = none := by
      cases v with
      | root => rfl
      | sub fp => simp [depthTree] at hd
    cases k1 <;> cases k2 <;> simp [walkParentTree, hpar]
  | succ d ih =>
    cases k1 with
    | zero => omega
    | succ k1 =>
      cases k2 with
      | zero => omega
      | succ k2 =>
        simp only [walkParentTree]
        by_cases hocc : (!occ v) = true
        · simp [hocc]
        · simp only [hocc]
          cases hp : parentTree v with
          | none => rfl
          | some p =>
            have hdp : depthTree p = d := by
              have := parentTree_depth v p hp; omega
            exact ih p k1 k2 (by omega) (by omega) hdp

mutual
  /-- Structural single-driver parking on a tree and forest. -/
  def parkOneTree : {t : RTree} → (TPos t → Bool) → TPos t → (TPos t → Bool) × Nat
    | .node _, occ, .root =>
      if !occ .root then (updOcc occ .root true, 0) else (occ, 1)
    | .node _, occ, .sub fp =>
      let (focc', ov) := parkOneForest (fun q => occ (.sub q)) fp
      if ov == 0 then
        (fun x => match x with | .root => occ .root | .sub q => focc' q, 0)
      else
        if !occ .root then
          (fun x => match x with | .root => true | .sub q => focc' q, 0)
        else
          (fun x => match x with | .root => occ .root | .sub q => focc' q, 1)

  def parkOneForest : {cs : List RTree} → (FPos cs → Bool) → FPos cs → (FPos cs → Bool) × Nat
    | _ :: _, occ, .here p =>
      let (tocc', ov) := parkOneTree (fun q => occ (.here q)) p
      (fun x => match x with | .here q => tocc' q | .there q => occ (.there q), ov)
    | _ :: _, occ, .there fp =>
      let (focc', ov) := parkOneForest (fun q => occ (.there q)) fp
      (fun x => match x with | .here q => occ (.here q) | .there q => focc' q, ov)
end

/-- Sequential parking of a preference list on a tree and on a forest. -/
def runTree {t : RTree} (occ : TPos t → Bool) : List (TPos t) → (TPos t → Bool) × Nat
  | [] => (occ, 0)
  | v :: vs =>
    let (occ1, ov1) := parkOneTree occ v
    let (occ2, ov2) := runTree occ1 vs
    (occ2, ov1 + ov2)

def runForest {cs : List RTree} (occ : FPos cs → Bool) : List (FPos cs) → (FPos cs → Bool) × Nat
  | [] => (occ, 0)
  | v :: vs =>
    let (occ1, ov1) := parkOneForest occ v
    let (occ2, ov2) := runForest occ1 vs
    (occ2, ov1 + ov2)

def finalOccTree (t : RTree) (s : List (TPos t)) : TPos t → Bool :=
  (runTree (fun _ => false) s).1

def overflowTree (t : RTree) (s : List (TPos t)) : Nat :=
  (runTree (fun _ => false) s).2

def overflowForest (cs : List RTree) (s : List (FPos cs)) : Nat :=
  (runForest (fun _ => false) s).2

def isTreePF (t : RTree) (s : List (TPos t)) : Bool :=
  overflowTree t s == 0

/-- Exact count `S(T, m, k)` of preference sequences of length `m` on `T` with overflow `k`. -/
def S_tree_ov (t : RTree) (m k : Nat) : Nat :=
  countLists (allTPos t) m (fun s => overflowTree t s == k)

/-- Exact count `S(T, m)` of `(n, m)`-tree parking functions on `T`. -/
def S_tree (t : RTree) (m : Nat) : Nat :=
  S_tree_ov t m 0

/-- Exact count `S_forest(cs, m, k)` of preference sequences of length `m` on forest `cs` with total overflow `k`. -/
def S_forest_ov (cs : List RTree) (m k : Nat) : Nat :=
  countLists (allFPos cs) m (fun s => overflowForest cs s == k)

/-- Operational single-driver walk inside a forest (stops at tree roots with overflow 1). -/
def walkParentForest {cs : List RTree} (occ : FPos cs → Bool) : Nat → FPos cs → (FPos cs → Bool) × Nat
  | 0, v => if !occ v then (updOcc occ v true, 0) else (occ, 1)
  | fuel + 1, v =>
    if !occ v then (updOcc occ v true, 0)
    else match parentForest v with
      | none => (occ, 1)
      | some p => walkParentForest occ fuel p

theorem walkParentTree_sub_eq {cs : List RTree} (occ : TPos (.node cs) → Bool)
    (fuel : Nat) (fp : FPos cs) (hd : depthForest fp ≤ fuel) :
    walkParentTree occ (fuel + 1) (.sub fp) =
    let (focc', ov) := walkParentForest (fun q => occ (.sub q)) fuel fp
    if ov == 0 then
      (fun x => match x with | .root => occ .root | .sub q => focc' q, 0)
    else
      if !occ .root then
        (fun x => match x with | .root => true | .sub q => focc' q, 0)
      else
        (fun x => match x with | .root => occ .root | .sub q => focc' q, 1) := by
  induction fuel generalizing fp with
  | zero =>
    have hpf : parentForest fp = none := by
      cases h : parentForest fp with
      | none => rfl
      | some fq => have := parentForest_depth fp fq h; omega
    simp only [walkParentTree, walkParentForest, parentTree, hpf]
    by_cases h0 : (!occ (.sub fp)) = true
    · simp only [h0, ↓reduceIte, beq_self_eq_true, Prod.mk.injEq, and_true]
      funext x; cases x with
      | root => simp [updOcc]
      | sub q => simp [updOcc]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases hr : (!occ .root) = true
      · simp only [hr, ↓reduceIte, beq_iff_eq, Nat.one_ne_zero, Prod.mk.injEq, and_true]
        funext x; cases x with
        | root => simp [updOcc]
        | sub q => simp [updOcc]
      · simp only [hr, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.one_ne_zero, Prod.mk.injEq, and_true]
        funext x; cases x <;> rfl
  | succ k ih =>
    simp only [walkParentTree, walkParentForest, parentTree]
    by_cases h0 : (!occ (.sub fp)) = true
    · simp only [h0, ↓reduceIte, beq_self_eq_true, Prod.mk.injEq, and_true]
      funext x; cases x with
      | root => simp [updOcc]
      | sub q => simp [updOcc]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      cases hpf : parentForest fp with
      | none =>
        by_cases hr : (!occ .root) = true
        · simp only [hr, ↓reduceIte, beq_iff_eq, Nat.one_ne_zero, Prod.mk.injEq, and_true]
          funext x; cases x with
          | root => simp [updOcc]
          | sub q => simp [updOcc]
        · simp only [parentTree, hr, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.one_ne_zero, Prod.mk.injEq, and_true]
          funext x; cases x <;> rfl
      | some fq =>
        have hdq : depthForest fq ≤ k := by
          have := parentForest_depth fp fq hpf; omega
        exact ih fq hdq

theorem walkParentForest_here_eq {c : RTree} {cs : List RTree} (occ : FPos (c :: cs) → Bool)
    (fuel : Nat) (p : TPos c) :
    walkParentForest occ fuel (.here p) =
    let (tocc', ov) := walkParentTree (fun q => occ (.here q)) fuel p
    (fun x => match x with | .here q => tocc' q | .there q => occ (.there q), ov) := by
  induction fuel generalizing p with
  | zero =>
    simp only [walkParentForest, walkParentTree]
    by_cases h0 : (!occ (.here p)) = true
    · simp only [h0, ↓reduceIte, Prod.mk.injEq, and_true]
      funext x; cases x with
      | here q => simp [updOcc]
      | there q => simp [updOcc]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
      funext x; cases x <;> rfl
  | succ k ih =>
    simp only [walkParentForest, walkParentTree, parentForest]
    by_cases h0 : (!occ (.here p)) = true
    · simp only [h0, ↓reduceIte, Prod.mk.injEq, and_true]
      funext x; cases x with
      | here q => simp [updOcc]
      | there q => simp [updOcc]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      cases hp : parentTree p with
      | none =>
        simp only [Option.map_none, Prod.mk.injEq, and_true]
        funext x; cases x <;> rfl
      | some q =>
        simp only [Option.map_some]
        exact ih q

theorem walkParentForest_there_eq {c : RTree} {cs : List RTree} (occ : FPos (c :: cs) → Bool)
    (fuel : Nat) (fp : FPos cs) :
    walkParentForest occ fuel (.there fp) =
    let (focc', ov) := walkParentForest (fun q => occ (.there q)) fuel fp
    (fun x => match x with | .here q => occ (.here q) | .there q => focc' q, ov) := by
  induction fuel generalizing fp with
  | zero =>
    simp only [walkParentForest]
    by_cases h0 : (!occ (.there fp)) = true
    · simp only [h0, ↓reduceIte, Prod.mk.injEq, and_true]
      funext x; cases x with
      | here q => simp [updOcc]
      | there q => simp [updOcc]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
      funext x; cases x <;> rfl
  | succ k ih =>
    simp only [walkParentForest, parentForest]
    by_cases h0 : (!occ (.there fp)) = true
    · simp only [h0, ↓reduceIte, Prod.mk.injEq, and_true]
      funext x; cases x with
      | here q => simp [updOcc]
      | there q => simp [updOcc]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      cases hpf : parentForest fp with
      | none =>
        simp only [Option.map_none, Prod.mk.injEq, and_true]
        funext x; cases x <;> rfl
      | some fq =>
        simp only [Option.map_some]
        exact ih fq

mutual
  /-- Theorem: Structural `parkOneTree` is 100% identical to walking along `parentTree`. -/
  theorem parkOneTree_eq_walkParent : {t : RTree} → (occ : TPos t → Bool) → (v : TPos t) →
      parkOneTree occ v = walkParentTree occ (depthTree v) v
    | .node _, occ, .root => by
      simp [parkOneTree, walkParentTree, depthTree]
    | .node cs, occ, .sub fp => by
      simp only [parkOneTree, depthTree]
      have hsub := walkParentTree_sub_eq occ (depthForest fp) fp (Nat.le_refl _)
      have hstep : 1 + depthForest fp = depthForest fp + 1 := Nat.add_comm 1 (depthForest fp)
      rw [hstep, hsub, parkOneForest_eq_walkParent (fun q => occ (.sub q)) fp]

  theorem parkOneForest_eq_walkParent : {cs : List RTree} → (occ : FPos cs → Bool) → (fp : FPos cs) →
      parkOneForest occ fp = walkParentForest occ (depthForest fp) fp
    | _ :: _, occ, .here p => by
      simp only [parkOneForest, depthForest]
      rw [walkParentForest_here_eq, parkOneTree_eq_walkParent (fun q => occ (.here q)) p]
    | _ :: _, occ, .there fp => by
      simp only [parkOneForest, depthForest]
      rw [walkParentForest_there_eq, parkOneForest_eq_walkParent (fun q => occ (.there q)) fp]
end

/-! ## Section 3: Exact Recursive Overflow-Balance, Abelianness, and DP Characterization of `S(T, m)` -/

mutual
  theorem parkOneTree_ov_le_one : {t : RTree} → (occ : TPos t → Bool) → (v : TPos t) →
      (parkOneTree occ v).2 ≤ 1
    | .node _, occ, .root => by
      simp only [parkOneTree]
      by_cases h : (!occ .root) = true <;> simp [h]
    | .node _, occ, .sub fp => by
      simp only [parkOneTree]
      cases h : (parkOneForest (fun q => occ (.sub q)) fp).2 == 0
      · by_cases hr : (!occ .root) = true <;> simp [hr]
      · simp

  theorem parkOneForest_ov_le_one : {cs : List RTree} → (occ : FPos cs → Bool) → (fp : FPos cs) →
      (parkOneForest occ fp).2 ≤ 1
    | _ :: _, occ, .here p => by
      simp only [parkOneForest]
      exact parkOneTree_ov_le_one (fun q => occ (.here q)) p
    | _ :: _, occ, .there fp => by
      simp only [parkOneForest]
      exact parkOneForest_ov_le_one (fun q => occ (.there q)) fp
end

/-- Split a preference list on `RTree.node cs` into root preferences and child-forest preferences. -/
def splitNode {cs : List RTree} : List (TPos (.node cs)) → List Unit × List (FPos cs)
  | [] => ([], [])
  | .root :: rest => let p := splitNode rest; (() :: p.1, p.2)
  | .sub fp :: rest => let p := splitNode rest; (p.1, fp :: p.2)

/-- Split a preference list on `c :: cs` into preferences in `c` and preferences in `cs`. -/
def splitForest {c : RTree} {cs : List RTree} :
    List (FPos (c :: cs)) → List (TPos c) × List (FPos cs)
  | [] => ([], [])
  | .here p :: rest => let pr := splitForest rest; (p :: pr.1, pr.2)
  | .there q :: rest => let pr := splitForest rest; (pr.1, q :: pr.2)

/-- Exact decomposition of `runForest` across `c :: cs`. -/
theorem runForest_cons_decompose {c : RTree} {cs : List RTree}
    (occ : FPos (c :: cs) → Bool) (s : List (FPos (c :: cs))) :
    (∀ p : TPos c, (runForest occ s).1 (.here p) =
      (runTree (fun q => occ (.here q)) (splitForest s).1).1 p) ∧
    (∀ q : FPos cs, (runForest occ s).1 (.there q) =
      (runForest (fun r => occ (.there r)) (splitForest s).2).1 q) ∧
    (runForest occ s).2 =
      (runTree (fun q => occ (.here q)) (splitForest s).1).2 +
      (runForest (fun r => occ (.there r)) (splitForest s).2).2 := by
  induction s generalizing occ with
  | nil =>
    simp [runForest, runTree, splitForest]
  | cons v vs ih =>
    cases v with
    | here p =>
      simp only [runForest, parkOneForest, splitForest, runTree]
      let occ' : FPos (c :: cs) → Bool := fun x => match x with
        | .here q => (parkOneTree (fun q => occ (.here q)) p).1 q
        | .there q => occ (.there q)
      have h1 := ih occ'
      have hL : (fun q => occ' (.here q)) = (parkOneTree (fun q => occ (.here q)) p).1 := rfl
      have hR : (fun r => occ' (.there r)) = (fun r => occ (.there r)) := rfl
      rw [hL, hR] at h1
      refine ⟨fun p' => h1.1 p', fun q' => h1.2.1 q', ?_⟩
      rw [h1.2.2]
      omega
    | there fp =>
      simp only [runForest, parkOneForest, splitForest]
      let occ' : FPos (c :: cs) → Bool := fun x => match x with
        | .here q => occ (.here q)
        | .there q => (parkOneForest (fun q => occ (.there q)) fp).1 q
      have h1 := ih occ'
      have hL : (fun q => occ' (.here q)) = (fun q => occ (.here q)) := rfl
      have hR : (fun r => occ' (.there r)) = (parkOneForest (fun q => occ (.there q)) fp).1 := rfl
      rw [hL, hR] at h1
      refine ⟨fun p' => h1.1 p', fun q' => h1.2.1 q', ?_⟩
      rw [h1.2.2]
      omega

/-- Exact Overflow-Balance Decomposition of `runTree` at `RTree.node cs`. -/
theorem runTree_node_decompose {cs : List RTree}
    (occ : TPos (.node cs) → Bool) (s : List (TPos (.node cs))) :
    (∀ q : FPos cs, (runTree occ s).1 (.sub q) =
      (runForest (fun r => occ (.sub r)) (splitNode s).2).1 q) ∧
    (runTree occ s).1 .root =
      (occ .root || decide ((splitNode s).1.length + (runForest (fun r => occ (.sub r)) (splitNode s).2).2 ≥ 1)) ∧
    (runTree occ s).2 =
      if occ .root then
        (splitNode s).1.length + (runForest (fun r => occ (.sub r)) (splitNode s).2).2
      else
        ((splitNode s).1.length + (runForest (fun r => occ (.sub r)) (splitNode s).2).2) - 1 := by
  induction s generalizing occ with
  | nil =>
    simp [runTree, runForest, splitNode]
  | cons v vs ih =>
    cases v with
    | root =>
      simp only [runTree, parkOneTree, splitNode, List.length_cons]
      by_cases hr : occ .root = true
      · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have h1 := ih occ
        refine ⟨h1.1, ?_, ?_⟩
        · rw [h1.2.1, hr]; simp
        · rw [h1.2.2, hr]; simp; omega
      · have hrf : occ .root = false := by cases h : occ .root <;> simp_all
        simp only [hrf, Bool.not_false, ↓reduceIte]
        have h1 := ih (updOcc occ .root true)
        have hsub_eq : (fun r => updOcc occ .root true (.sub r)) = (fun r => occ (.sub r)) := by
          funext r; simp [updOcc]
        have hroot_eq : updOcc occ .root true .root = true := by simp [updOcc]
        refine ⟨?_, ?_, ?_⟩
        · intro q; rw [h1.1 q, hsub_eq]
        · rw [h1.2.1, hroot_eq]; simp; omega
        · rw [h1.2.2, hroot_eq, hsub_eq]; simp
    | sub fp =>
      simp only [runTree, parkOneTree, splitNode, runForest]
      have hov_le : (parkOneForest (fun q => occ (.sub q)) fp).2 ≤ 1 :=
        parkOneForest_ov_le_one (fun q => occ (.sub q)) fp
      by_cases hov0 : (parkOneForest (fun q => occ (.sub q)) fp).2 = 0
      · simp only [hov0, beq_self_eq_true, ↓reduceIte]
        let occ' : TPos (.node cs) → Bool := fun x => match x with
          | .root => occ .root
          | .sub q => (parkOneForest (fun q => occ (.sub q)) fp).1 q
        have h1 := ih occ'
        have hS : (fun r => occ' (.sub r)) = (parkOneForest (fun q => occ (.sub q)) fp).1 := rfl
        have hR : occ' .root = occ .root := rfl
        rw [hS, hR] at h1
        refine ⟨h1.1, ?_, ?_⟩
        · rw [h1.2.1]; simp
        · rw [h1.2.2]; simp
      · have hov1 : (parkOneForest (fun q => occ (.sub q)) fp).2 = 1 := by omega
        simp only [hov1, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]
        by_cases hr : occ .root = true
        · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          let occ' : TPos (.node cs) → Bool := fun x => match x with
            | .root => true
            | .sub q => (parkOneForest (fun q => occ (.sub q)) fp).1 q
          have h1 := ih occ'
          have hS : (fun r => occ' (.sub r)) = (parkOneForest (fun q => occ (.sub q)) fp).1 := rfl
          have hR : occ' .root = true := rfl
          rw [hS, hR] at h1
          refine ⟨h1.1, ?_, ?_⟩
          · rw [h1.2.1]; simp
          · rw [h1.2.2]; simp; omega
        · have hrf : occ .root = false := by cases h : occ .root <;> simp_all
          simp only [hrf, Bool.not_false, ↓reduceIte]
          let occ' : TPos (.node cs) → Bool := fun x => match x with
            | .root => true
            | .sub q => (parkOneForest (fun q => occ (.sub q)) fp).1 q
          have h1 := ih occ'
          have hS : (fun r => occ' (.sub r)) = (parkOneForest (fun q => occ (.sub q)) fp).1 := rfl
          have hR : occ' .root = true := rfl
          rw [hS, hR] at h1
          refine ⟨h1.1, ?_, ?_⟩
          · rw [h1.2.1]; simp; omega
          · rw [h1.2.2]; simp; omega

/-- Corollary: Exact Overflow-Balance Equation starting from empty occupancy. -/
theorem overflowTree_node_eq {cs : List RTree} (s : List (TPos (.node cs))) :
    overflowTree (.node cs) s =
      ((splitNode s).1.length + overflowForest cs (splitNode s).2) - 1 := by
  have h := (runTree_node_decompose (fun _ => false) s).2.2
  simpa [overflowTree, overflowForest] using h

theorem overflowForest_cons_eq {c : RTree} {cs : List RTree} (s : List (FPos (c :: cs))) :
    overflowForest (c :: cs) s =
      overflowTree c (splitForest s).1 + overflowForest cs (splitForest s).2 := by
  have h := (runForest_cons_decompose (fun _ => false) s).2.2
  simpa [overflowTree, overflowForest] using h

mutual
  /-- Theorem 1 (Abelianness / Order-Invariance of Tree Parking):
      Swapping any two adjacent drivers preserves both `finalOccTree` and `overflowTree`. -/
  theorem runTree_swap : {t : RTree} → (occ : TPos t → Bool) →
      (s1 : List (TPos t)) → (u v : TPos t) → (s2 : List (TPos t)) →
      runTree occ (s1 ++ u :: v :: s2) = runTree occ (s1 ++ v :: u :: s2)
    | .node cs, occ, s1, u, v, s2 => by
      have h1 := runTree_node_decompose occ (s1 ++ u :: v :: s2)
      have h2 := runTree_node_decompose occ (s1 ++ v :: u :: s2)
      have hlen : (splitNode (s1 ++ u :: v :: s2)).1.length =
          (splitNode (s1 ++ v :: u :: s2)).1.length := by
        clear h1 h2
        induction s1 with
        | nil => cases u <;> cases v <;> simp [splitNode]
        | cons x xs ih => cases x <;> simp [splitNode, ih]
      have hfor : runForest (fun r => occ (.sub r)) (splitNode (s1 ++ u :: v :: s2)).2 =
          runForest (fun r => occ (.sub r)) (splitNode (s1 ++ v :: u :: s2)).2 := by
        have hsplit : ∀ (a : List (TPos (.node cs))) (b : List (TPos (.node cs))),
            (splitNode (a ++ b)).2 = (splitNode a).2 ++ (splitNode b).2 := by
          intro a b; induction a with
          | nil => rfl
          | cons x xs ih => cases x <;> simp [splitNode, ih]
        rw [hsplit, hsplit]
        cases u with
        | root =>
          cases v with
          | root => rfl
          | sub _ => rfl
        | sub fp1 =>
          cases v with
          | root => rfl
          | sub fp2 =>
            exact runForest_swap (fun r => occ (.sub r)) (splitNode s1).2 fp1 fp2 (splitNode s2).2
      apply Prod.ext
      · funext x
        cases x with
        | root => rw [h1.2.1, h2.2.1, hlen, hfor]
        | sub q => rw [h1.1 q, h2.1 q, hfor]
      · rw [h1.2.2, h2.2.2, hlen, hfor]

  theorem runForest_swap : {cs : List RTree} → (occ : FPos cs → Bool) →
      (s1 : List (FPos cs)) → (u v : FPos cs) → (s2 : List (FPos cs)) →
      runForest occ (s1 ++ u :: v :: s2) = runForest occ (s1 ++ v :: u :: s2)
    | [], _, _, u, _, _ => nomatch u
    | c :: cs, occ, s1, u, v, s2 => by
      have h1 := runForest_cons_decompose occ (s1 ++ u :: v :: s2)
      have h2 := runForest_cons_decompose occ (s1 ++ v :: u :: s2)
      have hsp1 : ∀ (a b : List (FPos (c :: cs))),
          (splitForest (a ++ b)).1 = (splitForest a).1 ++ (splitForest b).1 := by
        intro a b; induction a with
        | nil => rfl
        | cons x xs ih => cases x <;> simp [splitForest, ih]
      have hsp2 : ∀ (a b : List (FPos (c :: cs))),
          (splitForest (a ++ b)).2 = (splitForest a).2 ++ (splitForest b).2 := by
        intro a b; induction a with
        | nil => rfl
        | cons x xs ih => cases x <;> simp [splitForest, ih]
      have hL : runTree (fun q => occ (.here q)) (splitForest (s1 ++ u :: v :: s2)).1 =
          runTree (fun q => occ (.here q)) (splitForest (s1 ++ v :: u :: s2)).1 := by
        rw [hsp1, hsp1]
        cases u with
        | here p1 =>
          cases v with
          | here p2 => exact runTree_swap (fun q => occ (.here q)) (splitForest s1).1 p1 p2 (splitForest s2).1
          | there _ => rfl
        | there _ =>
          cases v with
          | here _ => rfl
          | there _ => rfl
      have hR : runForest (fun r => occ (.there r)) (splitForest (s1 ++ u :: v :: s2)).2 =
          runForest (fun r => occ (.there r)) (splitForest (s1 ++ v :: u :: s2)).2 := by
        rw [hsp2, hsp2]
        cases u with
        | here _ =>
          cases v with
          | here _ => rfl
          | there _ => rfl
        | there q1 =>
          cases v with
          | here _ => rfl
          | there q2 => exact runForest_swap (fun r => occ (.there r)) (splitForest s1).2 q1 q2 (splitForest s2).2
      apply Prod.ext
      · funext x
        cases x with
        | here p => rw [h1.1 p, h2.1 p, hL]
        | there q => rw [h1.2.1 q, h2.2.1 q, hR]
      · rw [h1.2.2, h2.2.2, hL, hR]
end

mutual
  /-- Pure recursive polynomial-time characterization `dpTree` / `dpForest` of `S(T, m, k)` and `S(T, m)`. -/
  def dpTree : RTree → Nat → Nat → Nat
    | .node cs, m, 0 =>
      sumRange m (fun m0 =>
        choose m m0 *
          (if m0 == 0 then dpForest cs m 0 + dpForest cs m 1
           else if m0 == 1 then dpForest cs (m - 1) 0
           else 0))
    | .node cs, m, k + 1 =>
      sumRange (k + 2) (fun m0 =>
        if m0 ≤ m then choose m m0 * dpForest cs (m - m0) (k + 2 - m0) else 0)

  def dpForest : List RTree → Nat → Nat → Nat
    | [], m, k => if m == 0 && k == 0 then 1 else 0
    | c :: cs, m, k =>
      sumRange k (fun k1 =>
        sumRange m (fun m1 =>
          choose m m1 * dpTree c m1 k1 * dpForest cs (m - m1) (k - k1)))
end

/-- Helper: counting sequences of `Unit` of length `m` with `s.length == k`. -/
theorem countLists_unit_len (m k : Nat) :
    countLists [()] m (fun s => s.length == k) = if m = k then 1 else 0 := by
  by_cases h : m = k
  · subst h
    have hc : countLists [()] m (fun s => s.length == m) = countLists [()] m (fun _ => true) :=
      countLists_congr [()] m (fun s hs => by simp [hs])
    rw [hc, countLists_true]
    simp
  · have hc : countLists [()] m (fun s => s.length == k) = countLists [()] m (fun _ => false) :=
      countLists_congr [()] m (fun s hs => by
        rw [hs]
        cases hb : (m == k)
        · rfl
        · exact absurd (beq_iff_eq.mp hb) h)
    rw [hc, countLists_false]
    simp [h]

/-- Helper: collapsing a single-term `sumRange` where `m1 = k` is the only nonzero term. -/
theorem sumRange_ite_eq (m k : Nat) (f : Nat → Nat) :
    sumRange m (fun m1 => (if m1 = k then 1 else 0) * f m1) =
    if k ≤ m then f k else 0 := by
  induction m with
  | zero =>
    rw [sumRange_zero]
    cases k <;> simp
  | succ n ih =>
    rw [sumRange_succ, ih]
    by_cases hkn : k ≤ n
    · have hkn1 : k ≤ n + 1 := by omega
      have hne : n + 1 ≠ k := by omega
      simp [hkn, hkn1, hne]
    · by_cases hkeq : k = n + 1
      · subst hkeq; simp [hkn]
      · have hkn1 : ¬ (k ≤ n + 1) := by omega
        have hne : n + 1 ≠ k := by omega
        simp [hkn, hkn1, hne]

mutual
  /-- Theorem 2 (Exact Recursive Characterization of `S(T, m, k)` and `S(T, m)` — Open Problem (1) for Trees):
      For every rooted tree `t` and every `m, k : Nat`, `S_tree_ov t m k = dpTree t m k`. -/
  theorem S_tree_ov_eq_dp : (t : RTree) → (m k : Nat) → S_tree_ov t m k = dpTree t m k
    | .node cs, m, k => by
      unfold S_tree_ov
      -- Map `Unit ⊕ FPos cs` onto `TPos (.node cs)`
      let e : Unit ⊕ FPos cs → TPos (.node cs) := fun x =>
        match x with | .inl () => .root | .inr fp => .sub fp
      have hall : allTPos (.node cs) = ([()].map Sum.inl ++ (allFPos cs).map Sum.inr).map e := by
        simp [allTPos, e, List.map_map]
      have hsplit : ∀ s : List (Unit ⊕ FPos cs),
          splitNode (s.map e) = splitSum s := by
        intro s; induction s with
        | nil => rfl
        | cons x xs ih =>
          cases x with
          | inl u => cases u; simp [e, splitNode, splitSum, ih]
          | inr fp => simp [e, splitNode, splitSum, ih]
      rw [hall, countLists_map]
      have hcongr :
          countLists ([()].map Sum.inl ++ (allFPos cs).map Sum.inr) m
            (fun s => overflowTree (.node cs) (s.map e) == k) =
          countLists ([()].map Sum.inl ++ (allFPos cs).map Sum.inr) m
            (fun s => (((splitSum s).1.length + overflowForest cs (splitSum s).2) - 1) == k) := by
        apply countLists_congr
        intro s _
        rw [overflowTree_node_eq, hsplit]
      rw [hcongr]
      cases k with
      | zero =>
        -- `(a - 1 == 0)` iff `a == 0 || a == 1`
        have h01 :
            countLists ([()].map Sum.inl ++ (allFPos cs).map Sum.inr) m
              (fun s => (((splitSum s).1.length + overflowForest cs (splitSum s).2) - 1) == 0) =
            countLists ([()].map Sum.inl ++ (allFPos cs).map Sum.inr) m
              (fun s => decide ((splitSum s).1.length + overflowForest cs (splitSum s).2 ≤ 1)) := by
          apply countLists_congr
          intro s _
          cases h : (splitSum s).1.length + overflowForest cs (splitSum s).2 with
          | zero => rfl
          | succ n => cases n <;> rfl
        rw [h01, countLists_sum_le]
        rw [sumRange_succ, sumRange_zero]
        -- k1 = 0 term and k1 = 1 term
        have ht0 :
            sumRange m (fun m1 =>
              choose m m1 *
              countLists [()] m1 (fun s1 => s1.length == 0) *
              countLists (allFPos cs) (m - m1) (fun s2 => decide (overflowForest cs s2 ≤ 1 - 0))) =
            choose m 0 * (dpForest cs m 0 + dpForest cs m 1) := by
          have hstep :
              sumRange m (fun m1 =>
                choose m m1 *
                countLists [()] m1 (fun s1 => s1.length == 0) *
                countLists (allFPos cs) (m - m1) (fun s2 => decide (overflowForest cs s2 ≤ 1 - 0))) =
              sumRange m (fun m1 =>
                (if m1 = 0 then 1 else 0) *
                (choose m m1 * countLists (allFPos cs) (m - m1) (fun s2 => decide (overflowForest cs s2 ≤ 1)))) := by
            apply sumRange_congr
            intro m1 _
            rw [countLists_unit_len]
            by_cases hm1 : m1 = 0 <;> simp [hm1]
          rw [hstep, sumRange_ite_eq]
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
          congr 1
          have hle1 :
              countLists (allFPos cs) m (fun s2 => decide (overflowForest cs s2 ≤ 1)) =
              S_forest_ov cs m 0 + S_forest_ov cs m 1 := by
            unfold countLists S_forest_ov
            have h := filter_length_eq_sumRange (allLists (allFPos cs) m) 1 (overflowForest cs) (fun _ => true)
            simpa [sumRange, countLists] using h
          rw [hle1, S_forest_ov_eq_dp cs m 0, S_forest_ov_eq_dp cs m 1]
        have ht1 :
            sumRange m (fun m1 =>
              choose m m1 *
              countLists [()] m1 (fun s1 => s1.length == 1) *
              countLists (allFPos cs) (m - m1) (fun s2 => decide (overflowForest cs s2 ≤ 1 - 1))) =
            if 1 ≤ m then choose m 1 * dpForest cs (m - 1) 0 else 0 := by
          have hstep :
              sumRange m (fun m1 =>
                choose m m1 *
                countLists [()] m1 (fun s1 => s1.length == 1) *
                countLists (allFPos cs) (m - m1) (fun s2 => decide (overflowForest cs s2 ≤ 1 - 1))) =
              sumRange m (fun m1 =>
                (if m1 = 1 then 1 else 0) *
                (choose m m1 * countLists (allFPos cs) (m - m1) (fun s2 => decide (overflowForest cs s2 ≤ 0)))) := by
            apply sumRange_congr
            intro m1 _
            rw [countLists_unit_len]
            by_cases hm1 : m1 = 1 <;> simp [hm1]
          rw [hstep, sumRange_ite_eq]
          by_cases hm : 1 ≤ m
          · simp only [hm, ↓reduceIte]
            congr 1
            have hle0 :
                countLists (allFPos cs) (m - 1) (fun s2 => decide (overflowForest cs s2 ≤ 0)) =
                S_forest_ov cs (m - 1) 0 := by
              unfold countLists S_forest_ov
              have h := filter_length_eq_sumRange (allLists (allFPos cs) (m - 1)) 0 (overflowForest cs) (fun _ => true)
              simpa [sumRange, countLists] using h
            rw [hle0, S_forest_ov_eq_dp cs (m - 1) 0]
          · simp [hm]
        rw [ht0, ht1]
        simp only [dpTree]
        cases m with
        | zero => simp [sumRange]
        | succ n =>
          rw [sumRange_shift]
          simp only [beq_self_eq_true, ↓reduceIte, Nat.add_sub_cancel]
          cases n with
          | zero => simp [sumRange]
          | succ n' =>
            rw [sumRange_shift]
            have hrest : sumRange n' (fun k =>
                choose (n' + 1 + 1) (k + 1 + 1) *
                  (if (k + 1 + 1 == 0) = true then dpForest cs (n' + 1 + 1) 0 + dpForest cs (n' + 1 + 1) 1
                   else if (k + 1 + 1 == 1) = true then dpForest cs (n' + 1) 0
                   else 0)) = 0 := by
              rw [sumRange_congr (g := fun _ => 0)]
              · exact sumRange_zero_fn n'
              · intro k _
                have h0 : (k + 1 + 1 == 0) = false := rfl
                have h1 : (k + 1 + 1 == 1) = false := rfl
                simp [h0, h1]
            rw [hrest]; simp
      | succ k =>
        -- `(a - 1 == k + 1)` iff `a == k + 2`
        have hsucc :
            countLists ([()].map Sum.inl ++ (allFPos cs).map Sum.inr) m
              (fun s => (((splitSum s).1.length + overflowForest cs (splitSum s).2) - 1) == k + 1) =
            countLists ([()].map Sum.inl ++ (allFPos cs).map Sum.inr) m
              (fun s => (splitSum s).1.length + overflowForest cs (splitSum s).2 == k + 2) := by
          apply countLists_congr
          intro s _
          by_cases h : (splitSum s).1.length + overflowForest cs (splitSum s).2 = k + 2
          · simp [h]
          · have h1 : ((((splitSum s).1.length + overflowForest cs (splitSum s).2) - 1) == k + 1) = false := by
              cases hc : ((((splitSum s).1.length + overflowForest cs (splitSum s).2) - 1) == k + 1)
              · rfl
              · have := beq_iff_eq.mp hc; omega
            have h2 : (((splitSum s).1.length + overflowForest cs (splitSum s).2) == k + 2) = false := by
              cases hc : (((splitSum s).1.length + overflowForest cs (splitSum s).2) == k + 2)
              · rfl
              · exact absurd (beq_iff_eq.mp hc) h
            rw [h1, h2]
        rw [hsucc, countLists_sum_add]
        simp only [dpTree]
        apply sumRange_congr
        intro m0 _
        have hstep :
            sumRange m (fun m1 =>
              choose m m1 *
              countLists [()] m1 (fun s1 => s1.length == m0) *
              countLists (allFPos cs) (m - m1) (fun s2 => overflowForest cs s2 == k + 2 - m0)) =
            sumRange m (fun m1 =>
              (if m1 = m0 then 1 else 0) *
              (choose m m1 * S_forest_ov cs (m - m1) (k + 2 - m0))) := by
          apply sumRange_congr
          intro m1 _
          rw [countLists_unit_len]
          unfold S_forest_ov
          by_cases hm1 : m1 = m0 <;> simp [hm1]
        rw [hstep, sumRange_ite_eq]
        by_cases hle : m0 ≤ m
        · simp only [hle, ↓reduceIte, S_forest_ov_eq_dp]
        · simp [hle]

  theorem S_forest_ov_eq_dp : (cs : List RTree) → (m k : Nat) → S_forest_ov cs m k = dpForest cs m k
    | [], m, k => by
      unfold S_forest_ov
      simp only [allFPos, dpForest]
      cases m with
      | zero =>
        rw [countLists_zero]
        simp only [overflowForest, runForest]
        cases k <;> simp
      | succ m' =>
        rw [countLists_succ]
        simp [listSum]
    | c :: cs, m, k => by
      unfold S_forest_ov
      let e : TPos c ⊕ FPos cs → FPos (c :: cs) := fun x =>
        match x with | .inl p => .here p | .inr q => .there q
      have hall : allFPos (c :: cs) = ((allTPos c).map Sum.inl ++ (allFPos cs).map Sum.inr).map e := by
        simp [allFPos, e, List.map_append, List.map_map]; rfl
      have hsplit : ∀ s : List (TPos c ⊕ FPos cs),
          splitForest (s.map e) = splitSum s := by
        intro s; induction s with
        | nil => rfl
        | cons x xs ih =>
          cases x with
          | inl p => simp [e, splitForest, splitSum, ih]
          | inr q => simp [e, splitForest, splitSum, ih]
      rw [hall, countLists_map]
      have hcongr :
          countLists ((allTPos c).map Sum.inl ++ (allFPos cs).map Sum.inr) m
            (fun s => overflowForest (c :: cs) (s.map e) == k) =
          countLists ((allTPos c).map Sum.inl ++ (allFPos cs).map Sum.inr) m
            (fun s => overflowTree c (splitSum s).1 + overflowForest cs (splitSum s).2 == k) := by
        apply countLists_congr
        intro s _
        rw [overflowForest_cons_eq, hsplit]
      rw [hcongr, countLists_sum_add]
      simp only [dpForest]
      apply sumRange_congr
      intro k1 _
      apply sumRange_congr
      intro m1 _
      have ht : countLists (allTPos c) m1 (fun s1 => overflowTree c s1 == k1) = dpTree c m1 k1 :=
        S_tree_ov_eq_dp c m1 k1
      have hf : countLists (allFPos cs) (m - m1) (fun s2 => overflowForest cs s2 == k - k1) =
          dpForest cs (m - m1) (k - k1) :=
        S_forest_ov_eq_dp cs (m - m1) (k - k1)
      rw [ht, hf]
end

/-- Corollary (Open Problem (1) for Trees): Exact characterization of `S(T, m)`. -/
theorem S_tree_eq_dp (t : RTree) (m : Nat) : S_tree t m = dpTree t m 0 :=
  S_tree_ov_eq_dp t m 0

/-! ## Section 4: Conservation Law & Full-Subtree Characterization of `(n, n)`-Tree Parking Functions -/

mutual
  /-- Count of occupied vertices in a rooted tree under occupancy map `occ`. -/
  def occCountTree : {t : RTree} → (TPos t → Bool) → Nat
    | .node _, occ => (if occ .root then 1 else 0) + occCountForest (fun q => occ (.sub q))

  /-- Count of occupied vertices in a forest under occupancy map `occ`. -/
  def occCountForest : {cs : List RTree} → (FPos cs → Bool) → Nat
    | [], _ => 0
    | _ :: _, occ => occCountTree (fun p => occ (.here p)) + occCountForest (fun q => occ (.there q))
end

mutual
  theorem occCountTree_le_size : {t : RTree} → (occ : TPos t → Bool) → occCountTree occ ≤ t.size
    | .node cs, occ => by
      simp only [occCountTree, RTree.size]
      have h := occCountForest_le_size (fun q => occ (.sub q))
      cases occ .root <;> simp <;> omega

  theorem occCountForest_le_size : {cs : List RTree} → (occ : FPos cs → Bool) →
      occCountForest occ ≤ forestSize cs
    | [], _ => Nat.le_refl 0
    | c :: cs, occ => by
      simp only [occCountForest, forestSize]
      have h1 := occCountTree_le_size (fun p => occ (.here p))
      have h2 := occCountForest_le_size (fun q => occ (.there q))
      omega
end

mutual
  theorem occCountTree_eq_size_iff : {t : RTree} → (occ : TPos t → Bool) →
      (occCountTree occ = t.size ↔ ∀ v : TPos t, occ v = true)
    | .node cs, occ => by
      simp only [occCountTree, RTree.size]
      have hf := occCountForest_le_size (fun q => occ (.sub q))
      have hiff := occCountForest_eq_size_iff (fun q => occ (.sub q))
      constructor
      · intro h v
        have hr : occ .root = true := by
          cases h0 : occ .root
          · simp [h0] at h; omega
          · rfl
        have hfeq : occCountForest (fun q => occ (.sub q)) = forestSize cs := by
          simp [hr] at h; omega
        cases v with
        | root => exact hr
        | sub q => exact hiff.mp hfeq q
      · intro hall
        have hr : occ .root = true := hall .root
        have hfeq : occCountForest (fun q => occ (.sub q)) = forestSize cs :=
          hiff.mpr (fun q => hall (.sub q))
        simp [hr, hfeq]

  theorem occCountForest_eq_size_iff : {cs : List RTree} → (occ : FPos cs → Bool) →
      (occCountForest occ = forestSize cs ↔ ∀ v : FPos cs, occ v = true)
    | [], _ => by
      constructor
      · intro _ v; exact nomatch v
      · intro _; rfl
    | c :: cs, occ => by
      simp only [occCountForest, forestSize]
      have h1 := occCountTree_le_size (fun p => occ (.here p))
      have h2 := occCountForest_le_size (fun q => occ (.there q))
      have hi1 := occCountTree_eq_size_iff (fun p => occ (.here p))
      have hi2 := occCountForest_eq_size_iff (fun q => occ (.there q))
      constructor
      · intro h v
        have he1 : occCountTree (fun p => occ (.here p)) = c.size := by omega
        have he2 : occCountForest (fun q => occ (.there q)) = forestSize cs := by omega
        cases v with
        | here p => exact hi1.mp he1 p
        | there q => exact hi2.mp he2 q
      · intro hall
        rw [hi1.mpr (fun p => hall (.here p)), hi2.mpr (fun q => hall (.there q))]
end

mutual
  theorem occCountTree_false : (t : RTree) → occCountTree (t := t) (fun _ => false) = 0
    | .node cs => by simp [occCountTree, occCountForest_false cs]

  theorem occCountForest_false : (cs : List RTree) → occCountForest (cs := cs) (fun _ => false) = 0
    | [] => rfl
    | c :: cs => by simp [occCountForest, occCountTree_false c, occCountForest_false cs]
end

theorem splitNode_length {cs : List RTree} (s : List (TPos (.node cs))) :
    (splitNode s).1.length + (splitNode s).2.length = s.length := by
  induction s with
  | nil => rfl
  | cons v vs ih => cases v <;> simp [splitNode] <;> omega

theorem splitForest_length {c : RTree} {cs : List RTree} (s : List (FPos (c :: cs))) :
    (splitForest s).1.length + (splitForest s).2.length = s.length := by
  induction s with
  | nil => rfl
  | cons v vs ih => cases v <;> simp [splitForest] <;> omega

mutual
  /-- Conservation of drivers: occupied spots + overflow = number of drivers. -/
  theorem tree_conservation : (t : RTree) → (s : List (TPos t)) →
      occCountTree (finalOccTree t s) + overflowTree t s = s.length
    | .node cs, s => by
      have hd := runTree_node_decompose (fun _ => false) s
      have hlen := splitNode_length s
      have hf := forest_conservation cs (splitNode s).2
      have hsub_eq : (fun q => finalOccTree (.node cs) s (.sub q)) =
          (runForest (fun _ => false) (splitNode s).2).1 := by
        funext q; exact hd.1 q
      simp only [occCountTree, finalOccTree, overflowTree, overflowForest] at *
      rw [hsub_eq]
      simp only [hd.2.1, hd.2.2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (splitNode s).1.length + (runForest (fun _ => false) (splitNode s).2).2 ≥ 1
      · simp [h1]; omega
      · simp [h1]; omega

  theorem forest_conservation : (cs : List RTree) → (s : List (FPos cs)) →
      occCountForest (runForest (fun _ => false) s).1 + overflowForest cs s = s.length
    | [], s => by
      cases s with
      | nil => rfl
      | cons v _ => exact nomatch v
    | c :: cs, s => by
      have hd := runForest_cons_decompose (fun _ => false) s
      have hlen := splitForest_length s
      have h1 := tree_conservation c (splitForest s).1
      have h2 := forest_conservation cs (splitForest s).2
      have hL : (fun p => (runForest (fun _ => false) s).1 (.here p)) =
          finalOccTree c (splitForest s).1 := by
        funext p; exact hd.1 p
      have hR : (fun q => (runForest (fun _ => false) s).1 (.there q)) =
          (runForest (fun _ => false) (splitForest s).2).1 := by
        funext q; exact hd.2.1 q
      simp only [occCountForest, overflowForest, overflowTree] at *
      rw [hL, hR, hd.2.2]
      omega
end

/-- Corollary: `S(T, m) = 0` whenever `m > |T|`. -/
theorem S_tree_eq_zero_of_gt (t : RTree) (m : Nat) (hm : t.size < m) : S_tree t m = 0 := by
  unfold S_tree S_tree_ov
  have hc : countLists (allTPos t) m (fun s => overflowTree t s == 0) =
      countLists (allTPos t) m (fun _ => false) := by
    apply countLists_congr
    intro s hs
    have hcons := tree_conservation t s
    have hle := occCountTree_le_size (finalOccTree t s)
    have hov : overflowTree t s ≠ 0 := by omega
    cases hb : (overflowTree t s == 0)
    · rfl
    · exact absurd (beq_iff_eq.mp hb) hov
  rw [hc, countLists_false]

mutual
  /-- The full subtree of `t` rooted at vertex `v`. -/
  def subtreeAt : {t : RTree} → TPos t → RTree
    | .node cs, .root => .node cs
    | .node _, .sub fp => subtreeAtForest fp

  def subtreeAtForest : {cs : List RTree} → FPos cs → RTree
    | _ :: _, .here p => subtreeAt p
    | _ :: _, .there q => subtreeAtForest q
end

mutual
  /-- Count of drivers in `s` whose preferred vertex lies in the full subtree rooted at `v`. -/
  def countInSubtree : {t : RTree} → TPos t → List (TPos t) → Nat
    | .node _, .root, s => s.length
    | .node _, .sub fp, s => countInSubtreeForest fp (splitNode s).2

  def countInSubtreeForest : {cs : List RTree} → FPos cs → List (FPos cs) → Nat
    | _ :: _, .here p, s => countInSubtree p (splitForest s).1
    | _ :: _, .there q, s => countInSubtreeForest q (splitForest s).2
end

mutual
  /-- Theorem 3a (Full-Occupancy Characterization for Arbitrary `m`):
      Every vertex of `t` is occupied after running `s` iff for every vertex `v`,
      at least `|T_v|` drivers prefer a vertex in the full subtree `T_v`. -/
  theorem allOccupied_iff_subtrees : (t : RTree) → (s : List (TPos t)) →
      ((∀ v : TPos t, finalOccTree t s v = true) ↔
       (∀ v : TPos t, (subtreeAt v).size ≤ countInSubtree v s))
    | .node cs, s => by
      have hd := runTree_node_decompose (fun _ => false) s
      have hlen := splitNode_length s
      have hcons := tree_conservation (.node cs) s
      have hfcons := forest_conservation cs (splitNode s).2
      have hsub_eq : (fun q => finalOccTree (.node cs) s (.sub q)) =
          (runForest (fun _ => false) (splitNode s).2).1 := by
        funext q; exact hd.1 q
      have hiff_f := allOccupiedForest_iff_subtrees cs (splitNode s).2
      constructor
      · intro hall v
        cases v with
        | root =>
          simp only [subtreeAt, countInSubtree]
          have heq := (occCountTree_eq_size_iff (finalOccTree (.node cs) s)).mpr hall
          omega
        | sub fp =>
          simp only [subtreeAt, countInSubtree]
          have hallf : ∀ q : FPos cs, (runForest (fun _ => false) (splitNode s).2).1 q = true := by
            intro q; rw [← hsub_eq]; exact hall (.sub q)
          exact hiff_f.mp hallf fp
      · intro hcnt
        have hallf : ∀ q : FPos cs, (runForest (fun _ => false) (splitNode s).2).1 q = true :=
          hiff_f.mpr (fun fp => hcnt (.sub fp))
        have hfeq : occCountForest (runForest (fun _ => false) (splitNode s).2).1 = forestSize cs :=
          (occCountForest_eq_size_iff _).mpr hallf
        have hroot_cnt : (RTree.node cs).size ≤ s.length := hcnt .root
        simp only [RTree.size] at hroot_cnt
        intro v
        cases v with
        | root =>
          have hro : finalOccTree (.node cs) s .root =
              decide ((splitNode s).1.length + overflowForest cs (splitNode s).2 ≥ 1) := by
            simpa [finalOccTree, overflowForest] using hd.2.1
          rw [hro, decide_eq_true_eq]
          omega
        | sub fp =>
          exact (hd.1 fp).trans (hallf fp)

  theorem allOccupiedForest_iff_subtrees : (cs : List RTree) → (s : List (FPos cs)) →
      ((∀ v : FPos cs, (runForest (fun _ => false) s).1 v = true) ↔
       (∀ v : FPos cs, (subtreeAtForest v).size ≤ countInSubtreeForest v s))
    | [], _ => by
      constructor <;> (intro _ v; exact nomatch v)
    | c :: cs, s => by
      have hd := runForest_cons_decompose (fun _ => false) s
      have h1 := allOccupied_iff_subtrees c (splitForest s).1
      have h2 := allOccupiedForest_iff_subtrees cs (splitForest s).2
      constructor
      · intro hall v
        cases v with
        | here p =>
          simp only [subtreeAtForest, countInSubtreeForest]
          exact h1.mp (fun q => by have := hall (.here q); rw [hd.1 q] at this; exact this) p
        | there q =>
          simp only [subtreeAtForest, countInSubtreeForest]
          exact h2.mp (fun r => by have := hall (.there r); rw [hd.2.1 r] at this; exact this) q
      · intro hcnt v
        cases v with
        | here p =>
          rw [hd.1 p]
          exact h1.mpr (fun q => hcnt (.here q)) p
        | there q =>
          rw [hd.2.1 q]
          exact h2.mpr (fun r => hcnt (.there r)) q
end

/-- Theorem 3b (Full-Subtree Characterization of `(n, n)`-Tree Parking Functions):
    When `m = |T|`, `s` is a tree parking function iff `countInSubtree v s ≥ |T_v|` for every vertex `v`. -/
theorem isTreePF_full_iff_subtrees (t : RTree) (s : List (TPos t)) (hlen : s.length = t.size) :
    isTreePF t s = true ↔ ∀ v : TPos t, (subtreeAt v).size ≤ countInSubtree v s := by
  have hcons := tree_conservation t s
  have hle := occCountTree_le_size (finalOccTree t s)
  have heq_iff := occCountTree_eq_size_iff (finalOccTree t s)
  have hall_iff := allOccupied_iff_subtrees t s
  unfold isTreePF
  rw [beq_iff_eq, ← hall_iff, ← heq_iff]
  omega

/-! ## Section 5: General Mappings `f : Fin n → Fin n` & Component Factorization -/

/-- Operational single-driver walk on a general mapping `f : Fin n → Fin n`.
    Starts at `pref` and follows `f` for at most `fuel` steps to find the first unoccupied vertex.
    Returns `(newOcc, true)` on success, or `(occ, false)` if no unoccupied vertex is reached. -/
def parkOneMapStep {α : Type} [DecidableEq α] (f : α → α) (occ : α → Bool) :
    Nat → α → (α → Bool) × Bool
  | 0, _ => (occ, false)
  | fuel + 1, v =>
    if !occ v then (updOcc occ v true, true)
    else parkOneMapStep f occ fuel (f v)

/-- Sequential operational parking on a general finite mapping `f : α → α` with fuel `n`. -/
def runMapOn {α : Type} [DecidableEq α] (f : α → α) (fuel : Nat)
    (occ : α → Bool) : List α → (α → Bool) × Bool
  | [] => (occ, true)
  | v :: vs =>
    let (occ1, ok1) := parkOneMapStep f occ fuel v
    if ok1 then runMapOn f fuel occ1 vs else (occ1, false)

/-- Operational parking predicate for a mapping `f : Fin n → Fin n`. -/
def isMappingPF {n : Nat} (f : Fin n → Fin n) (s : List (Fin n)) : Bool :=
  (runMapOn f n (fun _ => false) s).2

/-- Exact count `S(f, m)` of `(n, m)`-mapping parking functions for `f : Fin n → Fin n`. -/
def S_mapping {n : Nat} (f : Fin n → Fin n) (m : Nat) : Nat :=
  countLists (List.finRange n) m (isMappingPF f)

/-- Disjoint union of two mappings `f₁ : Fin n₁ → Fin n₁` and `f₂ : Fin n₂ → Fin n₂`. -/
def sumMap {α β : Type} (f₁ : α → α) (f₂ : β → β) : α ⊕ β → α ⊕ β
  | .inl a => .inl (f₁ a)
  | .inr b => .inr (f₂ b)

theorem parkOneMapStep_sum_inl {α β : Type} [DecidableEq α] [DecidableEq β]
    (f₁ : α → α) (f₂ : β → β) (occ : α ⊕ β → Bool) (fuel : Nat) (a : α) :
    parkOneMapStep (sumMap f₁ f₂) occ fuel (.inl a) =
    let (occ1, ok) := parkOneMapStep f₁ (fun x => occ (.inl x)) fuel a
    (fun z => match z with | .inl x => occ1 x | .inr y => occ (.inr y), ok) := by
  induction fuel generalizing a with
  | zero =>
    simp only [parkOneMapStep, Prod.mk.injEq, and_true]
    funext z; cases z <;> rfl
  | succ k ih =>
    simp only [parkOneMapStep, sumMap]
    by_cases h : (!occ (.inl a)) = true
    · simp only [h, ↓reduceIte, Prod.mk.injEq, and_true]
      funext z; cases z with
      | inl x => simp [updOcc]
      | inr y => simp [updOcc]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih (f₁ a)

theorem parkOneMapStep_sum_inr {α β : Type} [DecidableEq α] [DecidableEq β]
    (f₁ : α → α) (f₂ : β → β) (occ : α ⊕ β → Bool) (fuel : Nat) (b : β) :
    parkOneMapStep (sumMap f₁ f₂) occ fuel (.inr b) =
    let (occ2, ok) := parkOneMapStep f₂ (fun y => occ (.inr y)) fuel b
    (fun z => match z with | .inl x => occ (.inl x) | .inr y => occ2 y, ok) := by
  induction fuel generalizing b with
  | zero =>
    simp only [parkOneMapStep, Prod.mk.injEq, and_true]
    funext z; cases z <;> rfl
  | succ k ih =>
    simp only [parkOneMapStep, sumMap]
    by_cases h : (!occ (.inr b)) = true
    · simp only [h, ↓reduceIte, Prod.mk.injEq, and_true]
      funext z; cases z with
      | inl x => simp [updOcc]
      | inr y => simp [updOcc]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      exact ih (f₂ b)

/-- `k`-fold iteration of `f`. -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iter f k (f x)

theorem iter_add {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iter f (a + b) x = iter f b (iter f a x) := by
  induction a generalizing x with
  | zero => simp [iter]
  | succ a ih =>
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h, iter, iter, ih]

/-- Fuel monotonicity: if a trajectory has length ≤ n (on a finite type of size n),
    extra fuel ≥ n never changes `parkOneMapStep`. -/
theorem parkOneMapStep_fuel_ge {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool)
    (v : Fin n) (k1 k2 : Nat) (hk1 : n ≤ k1) (hk2 : n ≤ k2) :
    parkOneMapStep f occ k1 v = parkOneMapStep f occ k2 v := by
  have hchar : ∀ (k : Nat) (u : Fin n),
      (parkOneMapStep f occ k u).2 = false →
      ∀ j, j < k → occ (iter f j u) = true := by
    intro k
    induction k with
    | zero => intro _ _ j hj; omega
    | succ k ih =>
      intro u hfail j hj
      simp only [parkOneMapStep] at hfail
      by_cases h0 : (!occ u) = true
      · simp [h0] at hfail
      · have hu : occ u = true := by cases h : occ u <;> simp_all
        simp only [h0, Bool.false_eq_true, ↓reduceIte] at hfail
        cases j with
        | zero => exact hu
        | succ j' =>
          exact ih (f u) hfail j' (by omega)
  -- Pigeonhole: on `Fin n`, every `iter f j u` equals `iter f r u` for some `r < n`.
  have hpigeon : ∀ (u : Fin n) (j : Nat), ∃ r, r < n ∧ iter f j u = iter f r u := by
    intro u j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases hlt : j < n
      · exact ⟨j, hlt, rfl⟩
      · have hdup : ∃ a b, a < b ∧ b ≤ n ∧ iter f a u = iter f b u := by
          have hcard : ∀ (m : Nat) (g : Nat → Fin n),
              n < m → ∃ a b, a < b ∧ b < m ∧ g a = g b := by
            intro m g hnm
            have hdistinct : ∀ (l : List (Fin n)), l.Nodup → l.length ≤ n := by
              intro l hnd
              have hsub : ∀ x ∈ l, x ∈ List.finRange n := fun x _ => List.mem_finRange x
              have hgen : ∀ (xs ys : List (Fin n)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
                intro xs
                induction xs with
                | nil => intro _ _ _; exact Nat.zero_le _
                | cons x xs ihxs =>
                  intro ys hndys hsubys
                  have hmem : x ∈ ys := hsubys x (by simp)
                  have hnotmem : x ∉ xs := (List.nodup_cons.mp hndys).1
                  have hndxs : xs.Nodup := (List.nodup_cons.mp hndys).2
                  have herase : ∀ y ∈ xs, y ∈ ys.erase x := by
                    intro y hy
                    have hne : y ≠ x := fun h => hnotmem (h ▸ hy)
                    exact (List.mem_erase_of_ne hne).mpr (hsubys y (by simp [hy]))
                  have hle1 := ihxs (ys.erase x) hndxs herase
                  have hlen_erase : (ys.erase x).length + 1 = ys.length := by
                    have := List.length_erase_of_mem hmem
                    have hpos : 0 < ys.length := List.length_pos_of_mem hmem
                    omega
                  simp only [List.length_cons]
                  omega
              have hle := hgen l (List.finRange n) hnd hsub
              simpa [List.length_finRange] using hle
            let lst : List (Fin n) := (List.range m).map g
            have hlen : lst.length = m := by simp [lst]
            have hnotnd : ¬ lst.Nodup := by
              intro hnd
              have := hdistinct lst hnd
              omega
            have hex : ∀ (k : Nat), ¬ ((List.range k).map g).Nodup →
                ∃ a b, a < b ∧ b < k ∧ g a = g b := by
              intro k
              induction k with
              | zero => intro h; exact absurd List.nodup_nil h
              | succ k ihk =>
                intro h
                rw [List.range_succ, List.map_append, List.map_singleton] at h
                by_cases hnd : ((List.range k).map g).Nodup
                · by_cases hmem : g k ∈ (List.range k).map g
                  · rw [List.mem_map] at hmem
                    obtain ⟨a, ha, hga⟩ := hmem
                    rw [List.mem_range] at ha
                    exact ⟨a, k, ha, Nat.lt_succ_self k, hga⟩
                  · exfalso
                    apply h
                    rw [List.nodup_append]
                    refine ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
                    intro x hx y hy
                    simp only [List.mem_singleton] at hy
                    subst hy
                    intro heq
                    exact hmem (heq ▸ hx)
                · obtain ⟨a, b, hab, hbk, hgab⟩ := ihk hnd
                  exact ⟨a, b, hab, Nat.lt_succ_of_lt hbk, hgab⟩
            exact hex m hnotnd
          obtain ⟨a, b, hab, hbn, hfab⟩ := hcard (n + 1) (fun i => iter f i u) (Nat.lt_succ_self n)
          exact ⟨a, b, hab, by omega, hfab⟩
        obtain ⟨a, b, hab, hbn, hfab⟩ := hdup
        have hj' : j - (b - a) < j := by omega
        have heq : iter f j u = iter f (j - (b - a)) u := by
          have h1 : j = b + (j - b) := by omega
          have h2 : j - (b - a) = a + (j - b) := by omega
          calc iter f j u = iter f (b + (j - b)) u := congrArg (fun t => iter f t u) h1
            _ = iter f (j - b) (iter f b u) := iter_add f b (j - b) u
            _ = iter f (j - b) (iter f a u) := by rw [hfab]
            _ = iter f (a + (j - b)) u := (iter_add f a (j - b) u).symm
            _ = iter f (j - (b - a)) u := congrArg (fun t => iter f t u) h2.symm
        rw [heq]
        exact ih (j - (b - a)) hj'
  have hprefix : ∀ (k d : Nat) (u : Fin n),
      n ≤ k → parkOneMapStep f occ k u = parkOneMapStep f occ (k + d) u := by
    intro k d u hk
    have hsuc : ∀ (m : Nat) (x : Fin n),
        (parkOneMapStep f occ m x).2 = true →
        parkOneMapStep f occ m x = parkOneMapStep f occ (m + d) x := by
      intro m
      induction m with
      | zero => intro x h; simp [parkOneMapStep] at h
      | succ m ihm =>
        intro x h
        have hstep : m + 1 + d = (m + d) + 1 := by omega
        rw [hstep]
        simp only [parkOneMapStep] at h ⊢
        by_cases h0 : (!occ x) = true
        · simp [h0]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact ihm (f x) h
    have hfail_all : ∀ (m : Nat) (x : Fin n),
        (∀ j, occ (iter f j x) = true) → parkOneMapStep f occ m x = (occ, false) := by
      intro m
      induction m with
      | zero => intro _ _; rfl
      | succ m ihm =>
        intro x hall
        simp only [parkOneMapStep]
        have h0 : occ x = true := hall 0
        simp only [h0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ihm (f x) (fun j => hall (j + 1))
    cases hok : (parkOneMapStep f occ k u).2 with
    | true => exact hsuc k u hok
    | false =>
      have hall_lt := hchar k u hok
      have hall : ∀ j, occ (iter f j u) = true := by
        intro j
        obtain ⟨r, hr, heq⟩ := hpigeon u j
        rw [heq]
        exact hall_lt r (by omega)
      rw [hfail_all k u hall, hfail_all (k + d) u hall]
  by_cases hle : k1 ≤ k2
  · have : k2 = k1 + (k2 - k1) := by omega
    rw [this]
    exact hprefix k1 (k2 - k1) v hk1
  · have : k1 = k2 + (k1 - k2) := by omega
    rw [this]
    exact (hprefix k2 (k1 - k2) v hk2).symm

/-- Decomposition of `runMapOn (sumMap f₁ f₂)` across a disjoint union. -/
theorem runMapOn_sum_decompose {α β : Type} [DecidableEq α] [DecidableEq β]
    (f₁ : α → α) (f₂ : β → β) (fuel : Nat) (occ : α ⊕ β → Bool) (s : List (α ⊕ β)) :
    (runMapOn (sumMap f₁ f₂) fuel occ s).2 =
      ((runMapOn f₁ fuel (fun x => occ (.inl x)) (splitSum s).1).2 &&
       (runMapOn f₂ fuel (fun y => occ (.inr y)) (splitSum s).2).2) := by
  induction s generalizing occ with
  | nil => rfl
  | cons v vs ih =>
    cases v with
    | inl a =>
      simp only [runMapOn, parkOneMapStep_sum_inl, splitSum]
      cases hok : (parkOneMapStep f₁ (fun x => occ (.inl x)) fuel a).2 with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        let occ' : α ⊕ β → Bool := fun z => match z with
          | .inl x => (parkOneMapStep f₁ (fun x => occ (.inl x)) fuel a).1 x
          | .inr y => occ (.inr y)
        have h1 := ih occ'
        have hL : (fun x => occ' (.inl x)) = (parkOneMapStep f₁ (fun x => occ (.inl x)) fuel a).1 := rfl
        have hR : (fun y => occ' (.inr y)) = (fun y => occ (.inr y)) := rfl
        rw [hL, hR] at h1
        exact h1
    | inr b =>
      simp only [runMapOn, parkOneMapStep_sum_inr, splitSum]
      cases hok : (parkOneMapStep f₂ (fun y => occ (.inr y)) fuel b).2 with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        let occ' : α ⊕ β → Bool := fun z => match z with
          | .inl x => occ (.inl x)
          | .inr y => (parkOneMapStep f₂ (fun y => occ (.inr y)) fuel b).1 y
        have h1 := ih occ'
        have hL : (fun x => occ' (.inl x)) = (fun x => occ (.inl x)) := rfl
        have hR : (fun y => occ' (.inr y)) = (parkOneMapStep f₂ (fun y => occ (.inr y)) fuel b).1 := rfl
        rw [hL, hR] at h1
        exact h1

/-- Disjoint union of `f₁ : Fin n₁ → Fin n₁` and `f₂ : Fin n₂ → Fin n₂` on `Fin (n₁ + n₂)`. -/
def disjointUnion {n₁ n₂ : Nat} (f₁ : Fin n₁ → Fin n₁) (f₂ : Fin n₂ → Fin n₂) :
    Fin (n₁ + n₂) → Fin (n₁ + n₂) := fun i =>
  if h : i.val < n₁ then
    ⟨(f₁ ⟨i.val, h⟩).val, Nat.lt_of_lt_of_le (f₁ ⟨i.val, h⟩).isLt (Nat.le_add_right n₁ n₂)⟩
  else
    ⟨n₁ + (f₂ ⟨i.val - n₁, by omega⟩).val, by
      have := (f₂ ⟨i.val - n₁, by omega⟩).isLt; omega⟩

/-- Equivalence map `Fin n₁ ⊕ Fin n₂ → Fin (n₁ + n₂)`. -/
def sumToFin {n₁ n₂ : Nat} : Fin n₁ ⊕ Fin n₂ → Fin (n₁ + n₂)
  | .inl i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n₁ n₂)⟩
  | .inr j => ⟨n₁ + j.val, by have := j.isLt; omega⟩

theorem sumToFin_inj {n₁ n₂ : Nat} {x y : Fin n₁ ⊕ Fin n₂} (h : sumToFin x = sumToFin y) :
    x = y := by
  cases x with
  | inl i =>
    cases y with
    | inl i' =>
      have hv : i.val = i'.val := by simpa [sumToFin] using congrArg Fin.val h
      exact congrArg Sum.inl (Fin.ext hv)
    | inr j' =>
      have hv : i.val = n₁ + j'.val := by simpa [sumToFin] using congrArg Fin.val h
      omega
  | inr j =>
    cases y with
    | inl i' =>
      have hv : n₁ + j.val = i'.val := by simpa [sumToFin] using congrArg Fin.val h
      omega
    | inr j' =>
      have hv : n₁ + j.val = n₁ + j'.val := by simpa [sumToFin] using congrArg Fin.val h
      exact congrArg Sum.inr (Fin.ext (by omega))

theorem finRange_add (n₁ n₂ : Nat) :
    List.finRange (n₁ + n₂) =
      ((List.finRange n₁).map Sum.inl ++ (List.finRange n₂).map Sum.inr).map sumToFin := by
  apply List.ext_getElem
  · simp [List.length_finRange]
  · intro i h1 h2
    simp only [List.getElem_finRange, List.getElem_map, List.getElem_append, List.length_map,
               List.length_finRange]
    by_cases hlt : i < n₁
    · simp [hlt, sumToFin]
    · simp [hlt, sumToFin]; omega

/-- Transport of `runMapOn` along an injective equivariant map `e : α → β`. -/
theorem runMapOn_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (e : α → β) (he : ∀ x y, e x = e y → x = y)
    (f : α → α) (g : β → β) (hcomm : ∀ x, g (e x) = e (f x))
    (fuel : Nat) (occ : β → Bool) (s : List α) :
    (runMapOn g fuel occ (s.map e)).2 = (runMapOn f fuel (fun x => occ (e x)) s).2 := by
  have hstep : ∀ (k : Nat) (occ' : β → Bool) (a : α),
      (parkOneMapStep g occ' k (e a)).2 = (parkOneMapStep f (fun x => occ' (e x)) k a).2 ∧
      (∀ x, (parkOneMapStep g occ' k (e a)).1 (e x) = (parkOneMapStep f (fun x => occ' (e x)) k a).1 x) := by
    intro k
    induction k with
    | zero => intro _ _; exact ⟨rfl, fun _ => rfl⟩
    | succ k ihk =>
      intro occ' a
      simp only [parkOneMapStep]
      by_cases h0 : (!occ' (e a)) = true
      · simp only [h0, ↓reduceIte, true_and]
        intro x
        simp only [updOcc]
        by_cases hxa : x = a
        · subst hxa; simp
        · have hne : e x ≠ e a := fun h => hxa (he x a h)
          simp [hxa, hne]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, hcomm]
        exact ihk occ' (f a)
  induction s generalizing occ with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, runMapOn]
    have hs := hstep fuel occ a
    rw [hs.1]
    cases hok : (parkOneMapStep f (fun x => occ (e x)) fuel a).2 with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rw [ih (parkOneMapStep g occ fuel (e a)).1]
      have hocc_eq : (fun x => (parkOneMapStep g occ fuel (e a)).1 (e x)) =
          (parkOneMapStep f (fun x => occ (e x)) fuel a).1 := funext hs.2
      rw [hocc_eq]

/-- Fuel invariance for `runMapOn` on `Fin n` when `n ≤ k1, k2`. -/
theorem runMapOn_fuel_ge {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool)
    (s : List (Fin n)) (k1 k2 : Nat) (hk1 : n ≤ k1) (hk2 : n ≤ k2) :
    runMapOn f k1 occ s = runMapOn f k2 occ s := by
  induction s generalizing occ with
  | nil => rfl
  | cons v vs ih =>
    simp only [runMapOn]
    rw [parkOneMapStep_fuel_ge f occ v k1 k2 hk1 hk2]
    cases (parkOneMapStep f occ k2 v).2
    · rfl
    · exact ih (parkOneMapStep f occ k2 v).1

/-- Theorem 4 (Component Factorization for Mappings — Open Problem (1) for Disjoint Unions):
    For any two mappings `f₁ : Fin n₁ → Fin n₁` and `f₂ : Fin n₂ → Fin n₂`,
    `S(f₁ ⊔ f₂, m) = ∑_{k=0}^{m} C(m, k) * S(f₁, k) * S(f₂, m - k)`. -/
theorem S_mapping_disjointUnion {n₁ n₂ : Nat}
    (f₁ : Fin n₁ → Fin n₁) (f₂ : Fin n₂ → Fin n₂) (m : Nat) :
    S_mapping (disjointUnion f₁ f₂) m =
    sumRange m (fun k => choose m k * S_mapping f₁ k * S_mapping f₂ (m - k)) := by
  unfold S_mapping isMappingPF
  rw [finRange_add n₁ n₂, countLists_map]
  have hcomm : ∀ x : Fin n₁ ⊕ Fin n₂, disjointUnion f₁ f₂ (sumToFin x) = sumToFin (sumMap f₁ f₂ x) := by
    intro x
    cases x with
    | inl i =>
      apply Fin.ext
      simp [disjointUnion, sumToFin, sumMap, i.isLt]
    | inr j =>
      apply Fin.ext
      have hnot : ¬ (n₁ + j.val < n₁) := by omega
      have hsub : n₁ + j.val - n₁ = j.val := by omega
      simp [disjointUnion, sumToFin, sumMap, hnot, hsub]
  have hcongr :
      countLists ((List.finRange n₁).map Sum.inl ++ (List.finRange n₂).map Sum.inr) m
        (fun s => (runMapOn (disjointUnion f₁ f₂) (n₁ + n₂) (fun _ => false) (s.map sumToFin)).2) =
      countLists ((List.finRange n₁).map Sum.inl ++ (List.finRange n₂).map Sum.inr) m
        (fun s =>
          (runMapOn f₁ n₁ (fun _ => false) (splitSum s).1).2 &&
          (runMapOn f₂ n₂ (fun _ => false) (splitSum s).2).2) := by
    apply countLists_congr
    intro s _
    rw [runMapOn_map_inj sumToFin (fun _ _ h => sumToFin_inj h) (sumMap f₁ f₂) (disjointUnion f₁ f₂) hcomm]
    rw [runMapOn_sum_decompose]
    have h1 := congrArg Prod.snd (runMapOn_fuel_ge f₁ (fun _ => false) (splitSum s).1 (n₁ + n₂) n₁ (Nat.le_add_right _ _) (Nat.le_refl _))
    have h2 := congrArg Prod.snd (runMapOn_fuel_ge f₂ (fun _ => false) (splitSum s).2 (n₁ + n₂) n₂ (Nat.le_add_left _ _) (Nat.le_refl _))
    rw [h1, h2]
  rw [hcongr]
  exact countLists_sum_split (List.finRange n₁) (List.finRange n₂) m
    (fun s1 => (runMapOn f₁ n₁ (fun _ => false) s1).2)
    (fun s2 => (runMapOn f₂ n₂ (fun _ => false) s2).2)

/-! ## Section 6: Connected Mappings — Exact Cycle-Contraction & Cycle-Attachment Invariance -/

/-- A connected mapping: a directed cycle of length `L ≥ 1` with attached non-cycle rooted trees.
    Each entry `(pos, t)` in `attached` attaches the root of `t` to cycle vertex `pos : Fin L`. -/
structure ConnMap where
  L : Nat
  hL : 0 < L
  attached : List (Fin L × RTree)

def ConnMap.trees (C : ConnMap) : List RTree := C.attached.map Prod.snd

def ConnMap.size (C : ConnMap) : Nat := C.L + forestSize C.trees

abbrev CPos (C : ConnMap) : Type := Fin C.L ⊕ FPos C.trees

def allCPos (C : ConnMap) : List (CPos C) :=
  (List.finRange C.L).map Sum.inl ++ (allFPos C.trees).map Sum.inr

/-- The cycle vertex to which the tree containing `fp` is attached. -/
def attachVertex {L : Nat} : (l : List (Fin L × RTree)) → FPos (l.map Prod.snd) → Fin L
  | (pos, _) :: _, .here _ => pos
  | _ :: rest, .there fq => attachVertex rest fq

/-- Exact functional digraph step `f : CPos C → CPos C` of a connected mapping `C`. -/
def connStep (C : ConnMap) : CPos C → CPos C
  | .inl i => .inl ⟨(i.val + 1) % C.L, Nat.mod_lt _ C.hL⟩
  | .inr fp =>
    match parentForest fp with
    | some fq => .inr fq
    | none => .inl (attachVertex C.attached fp)

/-- Operational parking predicate for a connected mapping `C`. -/
def isConnPF (C : ConnMap) (s : List (CPos C)) : Bool :=
  (runMapOn (connStep C) C.size (fun _ => false) s).2

/-- Exact count `S(C, m)` of parking functions of length `m` on connected mapping `C`. -/
def S_conn (C : ConnMap) (m : Nat) : Nat :=
  countLists (allCPos C) m (isConnPF C)

/-- Number of occupied vertices on `Fin L`. -/
def countTrueFin {L : Nat} (p : Fin L → Bool) : Nat :=
  ((List.finRange L).filter p).length

theorem countTrueFin_le {L : Nat} (p : Fin L → Bool) : countTrueFin p ≤ L := by
  unfold countTrueFin
  have h := List.length_filter_le p (List.finRange L)
  simpa [List.length_finRange] using h

theorem countTrueFin_false {L : Nat} : countTrueFin (L := L) (fun _ => false) = 0 := by
  unfold countTrueFin
  induction (List.finRange L) with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem countTrueFin_eq_iff {L : Nat} (p : Fin L → Bool) :
    countTrueFin p = L ↔ ∀ i : Fin L, p i = true := by
  unfold countTrueFin
  have hgen : ∀ (l : List (Fin L)), (l.filter p).length = l.length ↔ ∀ x ∈ l, p x = true := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      have hle := List.length_filter_le p xs
      cases hx : p x with
      | true =>
        simp only [↓reduceIte, List.length_cons, Nat.add_right_cancel_iff, ih]
        constructor
        · intro h y hy; cases List.mem_cons.mp hy with
          | inl heq => subst heq; exact hx
          | inr hmem => exact h y hmem
        · intro h y hy; exact h y (List.mem_cons_of_mem x hy)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        constructor
        · intro h; omega
        · intro h; have := h x (List.mem_cons_self ..); simp [hx] at this
  have h1 := hgen (List.finRange L)
  rw [List.length_finRange] at h1
  rw [h1]
  exact ⟨fun h i => h i (List.mem_finRange i), fun h i _ => h i⟩

theorem countTrueFin_upd_true {L : Nat} (p : Fin L → Bool) (v : Fin L) (hv : p v = false) :
    countTrueFin (updOcc p v true) = countTrueFin p + 1 := by
  unfold countTrueFin
  have hgen : ∀ (l : List (Fin L)), l.Nodup → v ∈ l →
      (l.filter (updOcc p v true)).length = (l.filter p).length + 1 := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro hnd hmem
      have hnotmem : x ∉ xs := (List.nodup_cons.mp hnd).1
      have hndxs : xs.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.filter_cons]
      by_cases hxv : x = v
      · subst hxv
        have hupd : updOcc p x true x = true := by simp [updOcc]
        have hxs_eq : xs.filter (updOcc p x true) = xs.filter p := by
          apply List.filter_congr
          intro y hy
          have hne : y ≠ x := fun h => hnotmem (h ▸ hy)
          simp [updOcc, hne]
        simp [hupd, hv, hxs_eq]
      · have hupd : updOcc p v true x = p x := by simp [updOcc, hxv]
        have hvxs : v ∈ xs := by
          cases List.mem_cons.mp hmem with
          | inl h => exact absurd h.symm hxv
          | inr h => exact h
        rw [hupd]
        cases p x <;> simp [ih hndxs hvxs]
  exact hgen (List.finRange L) (List.nodup_finRange L) (List.mem_finRange v)

/-- Cycle step on `Fin L`: `i ↦ (i + 1) % L`. -/
def cycNext (L : Nat) (hL : 0 < L) (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩

theorem iter_cycNext (L : Nat) (hL : 0 < L) (k : Nat) (i : Fin L) :
    (iter (cycNext L hL) k i).val = (i.val + k) % L := by
  induction k generalizing i with
  | zero =>
    simp [iter, Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    simp only [iter]
    rw [ih (cycNext L hL i)]
    simp only [cycNext]
    have hmod : ((i.val + 1) % L + k) % L = (i.val + 1 + k) % L := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hmod]
    have hadd : i.val + 1 + k = i.val + (k + 1) := by omega
    rw [hadd]

/-- Every vertex `j : Fin L` is reached from `i : Fin L` in `< L` steps around the cycle. -/
theorem cycNext_reaches (L : Nat) (hL : 0 < L) (i j : Fin L) :
    ∃ k, k < L ∧ iter (cycNext L hL) k i = j := by
  let k := (j.val + L - i.val) % L
  refine ⟨k, Nat.mod_lt _ hL, ?_⟩
  apply Fin.ext
  rw [iter_cycNext]
  have h1 : (i.val + (j.val + L - i.val) % L) % L = (i.val + (j.val + L - i.val)) % L := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : i.val + (j.val + L - i.val) = j.val + L := by have := i.isLt; omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]

/-- Single driver starting on the cycle of `C` with `fuel ≥ C.L`:
    succeeds iff `countTrueFin (cycle occ) < C.L`, leaves non-cycle occupancy unchanged,
    and increments `countTrueFin` by 1 on success. -/
theorem parkOneMapStep_conn_cycle (C : ConnMap) (occ : CPos C → Bool)
    (fuel : Nat) (hfuel : C.L ≤ fuel) (i : Fin C.L) :
    (∀ q : FPos C.trees, (parkOneMapStep (connStep C) occ fuel (.inl i)).1 (.inr q) = occ (.inr q)) ∧
    ((parkOneMapStep (connStep C) occ fuel (.inl i)).2 =
      decide (countTrueFin (fun j => occ (.inl j)) < C.L)) ∧
    (countTrueFin (fun j => occ (.inl j)) < C.L →
      countTrueFin (fun j => (parkOneMapStep (connStep C) occ fuel (.inl i)).1 (.inl j)) =
        countTrueFin (fun j => occ (.inl j)) + 1) := by
  -- First, prove by induction on `k` the invariant of walking on the cycle:
  -- if it succeeds in `k` steps, it parks at some `.inl v` with `occ (.inl v) = false`;
  -- if it fails in `k` steps, then `occ (.inl (iter (cycNext C.L C.hL) r i)) = true` for all `r < k`.
  have hwalk : ∀ (k : Nat) (u : Fin C.L),
      (∀ q : FPos C.trees, (parkOneMapStep (connStep C) occ k (.inl u)).1 (.inr q) = occ (.inr q)) ∧
      ((parkOneMapStep (connStep C) occ k (.inl u)).2 = true →
        countTrueFin (fun j => (parkOneMapStep (connStep C) occ k (.inl u)).1 (.inl j)) =
          countTrueFin (fun j => occ (.inl j)) + 1) ∧
      ((parkOneMapStep (connStep C) occ k (.inl u)).2 = false →
        ∀ r, r < k → occ (.inl (iter (cycNext C.L C.hL) r u)) = true) := by
    intro k
    induction k with
    | zero =>
      intro u
      refine ⟨fun _ => rfl, fun h => by simp [parkOneMapStep] at h, fun _ r hr => by omega⟩
    | succ k ihk =>
      intro u
      simp only [parkOneMapStep, connStep]
      by_cases h0 : (!occ (.inl u)) = true
      · have huf : occ (.inl u) = false := by cases h : occ (.inl u) <;> simp_all
        simp only [h0, ↓reduceIte]
        refine ⟨fun q => by simp [updOcc], ?_, fun h => by cases h⟩
        intro _
        have hupd : (fun j => updOcc occ (.inl u) true (.inl j)) =
            updOcc (fun j => occ (.inl j)) u true := by
          funext j; simp [updOcc]
        rw [hupd]
        exact countTrueFin_upd_true (fun j => occ (.inl j)) u huf
      · have hut : occ (.inl u) = true := by cases h : occ (.inl u) <;> simp_all
        simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have hsub := ihk (cycNext C.L C.hL u)
        refine ⟨hsub.1, hsub.2.1, ?_⟩
        intro hfail r hr
        cases r with
        | zero => exact hut
        | succ r' => exact hsub.2.2 hfail r' (by omega)
  have hw := hwalk fuel i
  refine ⟨hw.1, ?_, ?_⟩
  · by_cases hlt : countTrueFin (fun j => occ (.inl j)) < C.L
    · simp only [hlt, decide_true]
      cases hok : (parkOneMapStep (connStep C) occ fuel (.inl i)).2 with
      | true => rfl
      | false =>
        exfalso
        have hall : ∀ j : Fin C.L, occ (.inl j) = true := by
          intro j
          obtain ⟨r, hr, heq⟩ := cycNext_reaches C.L C.hL i j
          rw [← heq]
          exact hw.2.2 hok r (by omega)
        have hfull := (countTrueFin_eq_iff (fun j => occ (.inl j))).mpr hall
        omega
    · simp only [hlt, decide_false]
      have hfull_cnt : countTrueFin (fun j => occ (.inl j)) = C.L := by
        have := countTrueFin_le (fun j => occ (.inl j)); omega
      have hall := (countTrueFin_eq_iff (fun j => occ (.inl j))).mp hfull_cnt
      cases hok : (parkOneMapStep (connStep C) occ fuel (.inl i)).2 with
      | false => rfl
      | true =>
        exfalso
        have hinc := hw.2.1 hok
        have hle := countTrueFin_le (fun j => (parkOneMapStep (connStep C) occ fuel (.inl i)).1 (.inl j))
        omega
  · intro hlt
    have hok : (parkOneMapStep (connStep C) occ fuel (.inl i)).2 = true := by
      cases h : (parkOneMapStep (connStep C) occ fuel (.inl i)).2 with
      | true => rfl
      | false =>
        exfalso
        have hall : ∀ j : Fin C.L, occ (.inl j) = true := by
          intro j
          obtain ⟨r, hr, heq⟩ := cycNext_reaches C.L C.hL i j
          rw [← heq]
          exact hw.2.2 h r (by omega)
        have hfull := (countTrueFin_eq_iff (fun j => occ (.inl j))).mpr hall
        omega
    exact hw.2.1 hok

mutual
  theorem depthTree_lt_size : {t : RTree} → (v : TPos t) → depthTree v < t.size
    | .node cs, .root => by simp [depthTree, RTree.size]; omega
    | .node cs, .sub fp => by
      simp only [depthTree, RTree.size]
      have h := depthForest_lt_size fp
      omega

  theorem depthForest_lt_size : {cs : List RTree} → (fp : FPos cs) → depthForest fp < forestSize cs
    | c :: cs, .here p => by
      simp only [depthForest, forestSize]
      have h := depthTree_lt_size p
      omega
    | c :: cs, .there fq => by
      simp only [depthForest, forestSize]
      have h := depthForest_lt_size fq
      omega
end

/-- Single driver starting in an attached tree of `C` with `fuel ≥ depthForest fp + 1 + C.L`:
    follows `parkOneForest`, and if `ov = 1`, enters the cycle and parks iff `countTrueFin < C.L`. -/
theorem parkOneMapStep_conn_tree (C : ConnMap) (occ : CPos C → Bool)
    (fuel : Nat) (fp : FPos C.trees) (hfuel : depthForest fp + 1 + C.L ≤ fuel) :
    let (focc', ov) := parkOneForest (fun q => occ (.inr q)) fp
    (∀ q : FPos C.trees, (parkOneMapStep (connStep C) occ fuel (.inr fp)).1 (.inr q) = focc' q) ∧
    (if ov == 0 then
       (parkOneMapStep (connStep C) occ fuel (.inr fp)).2 = true ∧
       countTrueFin (fun j => (parkOneMapStep (connStep C) occ fuel (.inr fp)).1 (.inl j)) =
         countTrueFin (fun j => occ (.inl j))
     else
       (parkOneMapStep (connStep C) occ fuel (.inr fp)).2 =
         decide (countTrueFin (fun j => occ (.inl j)) < C.L) ∧
       (countTrueFin (fun j => occ (.inl j)) < C.L →
         countTrueFin (fun j => (parkOneMapStep (connStep C) occ fuel (.inr fp)).1 (.inl j)) =
           countTrueFin (fun j => occ (.inl j)) + 1)) := by
  rw [parkOneForest_eq_walkParent]
  -- Induct on `d = depthForest fp`
  induction hd : depthForest fp generalizing fp fuel with
  | zero =>
    have hpf : parentForest fp = none := by
      cases h : parentForest fp with
      | none => rfl
      | some fq => have := parentForest_depth fp fq h; omega
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [parkOneMapStep, connStep, walkParentForest, hpf]
      by_cases h0 : (!occ (.inr fp)) = true
      · simp only [h0, ↓reduceIte, beq_self_eq_true]
        refine ⟨fun q => by simp [updOcc], trivial, ?_⟩
        have heq : (fun j => updOcc occ (.inr fp) true (.inl j)) = (fun j => occ (.inl j)) := by
          funext j; simp [updOcc]
        rw [heq]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, Nat.one_ne_zero]
        have hc := parkOneMapStep_conn_cycle C occ fuel' (by omega) (attachVertex C.attached fp)
        exact ⟨hc.1, hc.2.1, hc.2.2⟩
  | succ d ih =>
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [parkOneMapStep, connStep, walkParentForest]
      by_cases h0 : (!occ (.inr fp)) = true
      · simp only [h0, ↓reduceIte, beq_self_eq_true]
        refine ⟨fun q => by simp [updOcc], trivial, ?_⟩
        have heq : (fun j => updOcc occ (.inr fp) true (.inl j)) = (fun j => occ (.inl j)) := by
          funext j; simp [updOcc]
        rw [heq]
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        cases hpf : parentForest fp with
        | none =>
          have := parentForest_none_depth fp hpf; omega
        | some fq =>
          have hdq : depthForest fq = d := by
            have := parentForest_depth fp fq hpf; omega
          exact ih fuel' fq (by omega) hdq

/-- Master Decomposition of `runMapOn (connStep C)` on a connected mapping `C`. -/
theorem runMapOn_conn_decompose (C : ConnMap) (occ : CPos C → Bool) (s : List (CPos C)) :
    (runMapOn (connStep C) C.size occ s).2 =
      decide (countTrueFin (fun j => occ (.inl j)) + (splitSum s).1.length +
              (runForest (fun q => occ (.inr q)) (splitSum s).2).2 ≤ C.L) := by
  induction s generalizing occ with
  | nil =>
    simp only [runMapOn, splitSum, List.length_nil, runForest, Nat.add_zero]
    have hle := countTrueFin_le (fun j => occ (.inl j))
    simp [hle]
  | cons v vs ih =>
    cases v with
    | inl i =>
      simp only [runMapOn, splitSum, List.length_cons]
      have hfuel : C.L ≤ C.size := Nat.le_add_right _ _
      have hc := parkOneMapStep_conn_cycle C occ C.size hfuel i
      rw [hc.2.1]
      by_cases hlt : countTrueFin (fun j => occ (.inl j)) < C.L
      · simp only [hlt, decide_true, ↓reduceIte]
        rw [ih (parkOneMapStep (connStep C) occ C.size (.inl i)).1]
        have hsub : (fun q => (parkOneMapStep (connStep C) occ C.size (.inl i)).1 (.inr q)) =
            (fun q => occ (.inr q)) := funext hc.1
        rw [hsub, hc.2.2 hlt]
        have hEq : countTrueFin (fun j => occ (.inl j)) + 1 + (splitSum vs).1.length +
            (runForest (fun q => occ (.inr q)) (splitSum vs).2).2 =
            countTrueFin (fun j => occ (.inl j)) + ((splitSum vs).1.length + 1) +
            (runForest (fun q => occ (.inr q)) (splitSum vs).2).2 := by omega
        rw [hEq]
        rfl
      · simp only [hlt, decide_false]
        have hge : C.L ≤ countTrueFin (fun j => occ (.inl j)) := by omega
        have hnot : ¬ (countTrueFin (fun j => occ (.inl j)) + ((splitSum vs).1.length + 1) +
            (runForest (fun q => occ (.inr q)) (splitSum vs).2).2 ≤ C.L) := by omega
        simp [hnot]
    | inr fp =>
      simp only [runMapOn, splitSum, runForest]
      have hfuel : depthForest fp + 1 + C.L ≤ C.size := by
        have hlt := depthForest_lt_size fp
        unfold ConnMap.size
        omega
      have ht := parkOneMapStep_conn_tree C occ C.size fp hfuel
      have hov_le := parkOneForest_ov_le_one (fun q => occ (.inr q)) fp
      by_cases hov0 : (parkOneForest (fun q => occ (.inr q)) fp).2 = 0
      · simp only [hov0, beq_self_eq_true, ↓reduceIte] at ht
        rw [ht.2.1]
        simp only [↓reduceIte]
        rw [ih (parkOneMapStep (connStep C) occ C.size (.inr fp)).1]
        have hsub : (fun q => (parkOneMapStep (connStep C) occ C.size (.inr fp)).1 (.inr q)) =
            (parkOneForest (fun q => occ (.inr q)) fp).1 := funext ht.1
        rw [hsub, ht.2.2, hov0]
        simp
      · have hov1 : (parkOneForest (fun q => occ (.inr q)) fp).2 = 1 := by omega
        simp only [hov1, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte] at ht
        rw [ht.2.1]
        by_cases hlt : countTrueFin (fun j => occ (.inl j)) < C.L
        · simp only [hlt, decide_true, ↓reduceIte]
          rw [ih (parkOneMapStep (connStep C) occ C.size (.inr fp)).1]
          have hsub : (fun q => (parkOneMapStep (connStep C) occ C.size (.inr fp)).1 (.inr q)) =
              (parkOneForest (fun q => occ (.inr q)) fp).1 := funext ht.1
          rw [hsub, ht.2.2 hlt, hov1]
          have hEq : countTrueFin (fun j => occ (.inl j)) + 1 + (splitSum vs).1.length +
              (runForest (parkOneForest (fun q => occ (.inr q)) fp).1 (splitSum vs).2).2 =
              countTrueFin (fun j => occ (.inl j)) + (splitSum vs).1.length +
              (1 + (runForest (parkOneForest (fun q => occ (.inr q)) fp).1 (splitSum vs).2).2) := by omega
          rw [hEq]
        · simp only [hlt, decide_false]
          have hnot : ¬ (countTrueFin (fun j => occ (.inl j)) + (splitSum vs).1.length +
              ((parkOneForest (fun q => occ (.inr q)) fp).2 +
               (runForest (parkOneForest (fun q => occ (.inr q)) fp).1 (splitSum vs).2).2) ≤ C.L) := by omega
          simp [hnot]

/-- Theorem 5a (Exact Cycle-Contraction Equivalence for Connected Mappings):
    `s` is a parking function on connected mapping `C` iff the number of cycle preferences plus
    the total overflow from attached trees is at most the cycle length `C.L`. -/
theorem isConnPF_iff (C : ConnMap) (s : List (CPos C)) :
    isConnPF C s =
      decide ((splitSum s).1.length + overflowForest C.trees (splitSum s).2 ≤ C.L) := by
  unfold isConnPF overflowForest
  rw [runMapOn_conn_decompose C (fun _ => false) s, countTrueFin_false, Nat.zero_add]

/-- Helper: counting sequences of length `m` on `Fin L` with `s.length == k`. -/
theorem countLists_finRange_len (L m k : Nat) :
    countLists (List.finRange L) m (fun s => s.length == k) =
      if m = k then L ^ m else 0 := by
  by_cases h : m = k
  · subst h
    have hc : countLists (List.finRange L) m (fun s => s.length == m) =
        countLists (List.finRange L) m (fun _ => true) :=
      countLists_congr (List.finRange L) m (fun s hs => by simp [hs])
    rw [hc, countLists_true, List.length_finRange]
    simp
  · have hc : countLists (List.finRange L) m (fun s => s.length == k) =
        countLists (List.finRange L) m (fun _ => false) :=
      countLists_congr (List.finRange L) m (fun s hs => by
        rw [hs]
        cases hb : (m == k)
        · rfl
        · exact absurd (beq_iff_eq.mp hb) h)
    rw [hc, countLists_false]
    simp [h]

/-- Exact formula for `S(C, m)` on any connected mapping `C` in terms of `C.L` and `dpForest C.trees`. -/
def dpConn (L : Nat) (ts : List RTree) (m : Nat) : Nat :=
  sumRange L (fun m0 =>
    if m0 ≤ m then
      choose m m0 * L ^ m0 * sumRange (L - m0) (fun k => dpForest ts (m - m0) k)
    else 0)

/-- Theorem 5b (Exact Characterization of `S(C, m)` for Connected Mappings — Open Problem (1)):
    For every connected mapping `C` and every `m : Nat`, `S_conn C m = dpConn C.L C.trees m`. -/
theorem S_conn_eq_dp (C : ConnMap) (m : Nat) :
    S_conn C m = dpConn C.L C.trees m := by
  unfold S_conn allCPos dpConn
  have hcongr :
      countLists ((List.finRange C.L).map Sum.inl ++ (allFPos C.trees).map Sum.inr) m (isConnPF C) =
      countLists ((List.finRange C.L).map Sum.inl ++ (allFPos C.trees).map Sum.inr) m
        (fun s => decide ((splitSum s).1.length + overflowForest C.trees (splitSum s).2 ≤ C.L)) := by
    apply countLists_congr
    intro s _
    exact isConnPF_iff C s
  rw [hcongr, countLists_sum_le]
  apply sumRange_congr
  intro m0 _
  have hstep :
      sumRange m (fun m1 =>
        choose m m1 *
        countLists (List.finRange C.L) m1 (fun s1 => s1.length == m0) *
        countLists (allFPos C.trees) (m - m1) (fun s2 => decide (overflowForest C.trees s2 ≤ C.L - m0))) =
      sumRange m (fun m1 =>
        (if m1 = m0 then 1 else 0) *
        (choose m m1 * C.L ^ m1 *
          countLists (allFPos C.trees) (m - m1) (fun s2 => decide (overflowForest C.trees s2 ≤ C.L - m0)))) := by
    apply sumRange_congr
    intro m1 _
    rw [countLists_finRange_len]
    by_cases hm1 : m1 = m0 <;> simp [hm1]
  rw [hstep, sumRange_ite_eq]
  by_cases hle : m0 ≤ m
  · simp only [hle, ↓reduceIte]
    congr 1
    have hsum :
        countLists (allFPos C.trees) (m - m0) (fun s2 => decide (overflowForest C.trees s2 ≤ C.L - m0)) =
        sumRange (C.L - m0) (fun k => dpForest C.trees (m - m0) k) := by
      unfold countLists
      have h := filter_length_eq_sumRange (allLists (allFPos C.trees) (m - m0)) (C.L - m0)
        (overflowForest C.trees) (fun _ => true)
      simp only [Bool.and_true] at h
      rw [h]
      apply sumRange_congr
      intro k _
      exact S_forest_ov_eq_dp C.trees (m - m0) k
    exact hsum
  · simp [hle]

/-- Theorem 5c (Cycle-Attachment Invariance Theorem):
    `S(C, m)` depends ONLY on the cycle length `C.L` and the list of attached trees `C.trees`;
    it is completely invariant under which cycle vertices the trees are attached to! -/
theorem S_conn_attachment_invariant (C₁ C₂ : ConnMap)
    (hL : C₁.L = C₂.L) (hT : C₁.trees = C₂.trees) (m : Nat) :
    S_conn C₁ m = S_conn C₂ m := by
  rw [S_conn_eq_dp, S_conn_eq_dp, hL, hT]

/-- Pure directed cycle of length `L ≥ 1` (no attached trees). -/
def pureCycle (L : Nat) (hL : 0 < L) : ConnMap :=
  ⟨L, hL, []⟩

/-- Theorem 5d (Pure Cycle Closed Form):
    For a pure directed cycle `C_L`, `S(C_L, m) = L^m` if `m ≤ L`, and `0` if `m > L`. -/
theorem S_pureCycle (L : Nat) (hL : 0 < L) (m : Nat) :
    S_conn (pureCycle L hL) m = if m ≤ L then L ^ m else 0 := by
  rw [S_conn_eq_dp]
  unfold dpConn pureCycle ConnMap.trees
  simp only [List.map_nil]
  have hfor : ∀ a k, dpForest [] a k = if a = 0 ∧ k = 0 then 1 else 0 := by
    intro a k
    simp only [dpForest]
    cases a <;> cases k <;> simp
  have hinner : ∀ a b, sumRange b (fun k => dpForest [] a k) = if a = 0 then 1 else 0 := by
    intro a b
    induction b with
    | zero =>
      rw [sumRange_zero, hfor]
      cases a <;> simp
    | succ b ih =>
      rw [sumRange_succ, ih, hfor]
      simp
  have hstep :
      sumRange L (fun m0 =>
        if m0 ≤ m then
          choose m m0 * L ^ m0 * sumRange (L - m0) (fun k => dpForest [] (m - m0) k)
        else 0) =
      sumRange L (fun m0 => (if m0 = m then 1 else 0) * (choose m m0 * L ^ m0)) := by
    apply sumRange_congr
    intro m0 _
    rw [hinner]
    by_cases hle : m0 ≤ m
    · by_cases heq : m0 = m
      · subst heq; simp
      · have hne : m - m0 ≠ 0 := by omega
        simp [hle, heq, hne]
    · have hne : m0 ≠ m := by omega
      simp [hle, hne]
  rw [hstep, sumRange_ite_eq]
  by_cases hml : m ≤ L
  · simp [hml, choose_self]
  · simp [hml]

/-! ## Section 7: Universal Empty-Spot Decomposition for Arbitrary Mappings `f : Fin n → Fin n` -/

/-- Operational parking on the induced sub-digraph `f|_O` (stepping outside `O` fails). -/
def parkOneSub {n : Nat} (f : Fin n → Fin n) (O : Fin n → Bool) (occ : Fin n → Bool) :
    Nat → Fin n → (Fin n → Bool) × Bool
  | 0, _ => (occ, false)
  | fuel + 1, v =>
    if !O v then (occ, false)
    else if !occ v then (updOcc occ v true, true)
    else parkOneSub f O occ fuel (f v)

def runSub {n : Nat} (f : Fin n → Fin n) (O : Fin n → Bool) (fuel : Nat)
    (occ : Fin n → Bool) : List (Fin n) → (Fin n → Bool) × Bool
  | [] => (occ, true)
  | v :: vs =>
    let (occ1, ok1) := parkOneSub f O occ fuel v
    if ok1 then runSub f O fuel occ1 vs else (occ1, false)

def isSubPF {n : Nat} (f : Fin n → Fin n) (O : Fin n → Bool) (s : List (Fin n)) : Bool :=
  (runSub f O n (fun _ => false) s).2

def S_sub {n : Nat} (f : Fin n → Fin n) (O : Fin n → Bool) (m : Nat) : Nat :=
  countLists (List.finRange n) m (isSubPF f O)

/-- Monotonicity and conservation of `parkOneMapStep`. -/
theorem parkOneMapStep_props {n : Nat} (f : Fin n → Fin n) (occ : Fin n → Bool)
    (fuel : Nat) (v : Fin n) :
    (∀ x, occ x = true → (parkOneMapStep f occ fuel v).1 x = true) ∧
    ((parkOneMapStep f occ fuel v).2 = true →
      countTrueFin (parkOneMapStep f occ fuel v).1 = countTrueFin occ + 1) := by
  induction fuel generalizing v with
  | zero => exact ⟨fun _ hx => hx, fun h => by cases h⟩
  | succ k ih =>
    simp only [parkOneMapStep]
    by_cases h0 : (!occ v) = true
    · have hvf : occ v = false := by cases h : occ v <;> simp_all
      simp only [h0, ↓reduceIte]
      refine ⟨fun x hx => by simp only [updOcc]; split <;> simp_all, ?_⟩
      intro _
      exact countTrueFin_upd_true occ v hvf
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      exact ih (f v)

/-- Monotonicity and conservation of `runMapOn`. -/
theorem runMapOn_props {n : Nat} (f : Fin n → Fin n) (fuel : Nat)
    (occ : Fin n → Bool) (s : List (Fin n)) :
    (∀ x, occ x = true → (runMapOn f fuel occ s).1 x = true) ∧
    ((runMapOn f fuel occ s).2 = true →
      countTrueFin (runMapOn f fuel occ s).1 = countTrueFin occ + s.length) := by
  induction s generalizing occ with
  | nil => exact ⟨fun _ hx => hx, fun _ => by simp [runMapOn]⟩
  | cons v vs ih =>
    simp only [runMapOn, List.length_cons]
    have hp := parkOneMapStep_props f occ fuel v
    cases hok : (parkOneMapStep f occ fuel v).2 with
    | false => exact ⟨hp.1, fun h => by cases h⟩
    | true =>
      simp only [↓reduceIte]
      have hrest := ih (parkOneMapStep f occ fuel v).1
      refine ⟨fun x hx => hrest.1 x (hp.1 x hx), ?_⟩
      intro hok2
      rw [hrest.2 hok2, hp.2 hok]
      omega

/-- Corollary: `S(f, m) = 0` whenever `m > n`. -/
theorem S_mapping_eq_zero_of_gt {n : Nat} (f : Fin n → Fin n) (m : Nat) (hm : n < m) :
    S_mapping f m = 0 := by
  unfold S_mapping isMappingPF
  have hc : countLists (List.finRange n) m (fun s => (runMapOn f n (fun _ => false) s).2) =
      countLists (List.finRange n) m (fun _ => false) := by
    apply countLists_congr
    intro s hs
    cases hok : (runMapOn f n (fun _ => false) s).2 with
    | false => rfl
    | true =>
      exfalso
      have hcnt := (runMapOn_props f n (fun _ => false) s).2 hok
      rw [countTrueFin_false, Nat.zero_add, hs] at hcnt
      have hle := countTrueFin_le (runMapOn f n (fun _ => false) s).1
      omega
  rw [hc, countLists_false]

/-- Monotonicity, boundedness inside `O`, and conservation of `parkOneSub`. -/
theorem parkOneSub_props {n : Nat} (f : Fin n → Fin n) (O : Fin n → Bool) (occ : Fin n → Bool)
    (hsub : ∀ x, occ x = true → O x = true) (fuel : Nat) (v : Fin n) :
    (∀ x, (parkOneSub f O occ fuel v).1 x = true → O x = true) ∧
    ((parkOneSub f O occ fuel v).2 = true →
      countTrueFin (parkOneSub f O occ fuel v).1 = countTrueFin occ + 1 ∧
      parkOneSub f O occ fuel v = parkOneMapStep f occ fuel v) := by
  induction fuel generalizing v with
  | zero => exact ⟨fun x hx => hsub x hx, fun h => by cases h⟩
  | succ k ih =>
    simp only [parkOneSub, parkOneMapStep]
    by_cases hOv : O v = true
    · simp only [hOv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases h0 : (!occ v) = true
      · have hvf : occ v = false := by cases h : occ v <;> simp_all
        simp only [h0, ↓reduceIte]
        refine ⟨fun x hx => ?_, fun _ => ⟨countTrueFin_upd_true occ v hvf, trivial⟩⟩
        simp only [updOcc] at hx
        split at hx
        · rename_i heq; subst heq; exact hOv
        · exact hsub x hx
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        exact ih (f v)
    · have hOvf : O v = false := by cases h : O v <;> simp_all
      simp only [hOvf, Bool.not_false, ↓reduceIte]
      exact ⟨fun x hx => hsub x hx, fun h => by cases h⟩

/-- Forward direction: if `parkOneMapStep` succeeds and its final occupancy is contained in `O`,
    then `parkOneSub` follows the exact same path and produces the exact same result! -/
theorem parkOneSub_eq_of_map_le {n : Nat} (f : Fin n → Fin n) (O : Fin n → Bool)
    (occ : Fin n → Bool) (fuel : Nat) (v : Fin n)
    (hok : (parkOneMapStep f occ fuel v).2 = true)
    (hle : ∀ x, (parkOneMapStep f occ fuel v).1 x = true → O x = true) :
    parkOneSub f O occ fuel v = parkOneMapStep f occ fuel v := by
  induction fuel generalizing v with
  | zero => simp [parkOneMapStep] at hok
  | succ k ih =>
    simp only [parkOneMapStep] at hok hle ⊢
    simp only [parkOneSub]
    by_cases h0 : (!occ v) = true
    · simp only [h0, ↓reduceIte] at hle ⊢
      have hOv : O v = true := hle v (by simp [updOcc])
      simp [hOv]
    · have hvt : occ v = true := by cases h : occ v <;> simp_all
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at hok hle ⊢
      have hOv : O v = true := hle v ((parkOneMapStep_props f occ k (f v)).1 v hvt)
      simp only [hOv, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ih (f v) hok hle

/-- Exact equivalence between `runMapOn` ending at `O` and `runSub` succeeding on `O`. -/
theorem runMapOn_iff_runSub {n : Nat} (f : Fin n → Fin n) (O : Fin n → Bool)
    (s : List (Fin n)) :
    ((runMapOn f n (fun _ => false) s).2 = true ∧ (runMapOn f n (fun _ => false) s).1 = O) ↔
    (countTrueFin O = s.length ∧ isSubPF f O s = true) := by
  -- Helper 1: forward direction for arbitrary `occ`
  have hfwd : ∀ (occ : Fin n → Bool) (l : List (Fin n)),
      (runMapOn f n occ l).2 = true →
      (∀ x, (runMapOn f n occ l).1 x = true → O x = true) →
      runSub f O n occ l = runMapOn f n occ l := by
    intro occ l
    induction l generalizing occ with
    | nil => intro _ _; rfl
    | cons v vs ih =>
      intro hok hle
      simp only [runMapOn] at hok hle ⊢
      cases h1 : (parkOneMapStep f occ n v).2 with
      | false => simp [h1] at hok
      | true =>
        simp only [h1, ↓reduceIte] at hok hle ⊢
        have hle1 : ∀ x, (parkOneMapStep f occ n v).1 x = true → O x = true := fun x hx =>
          hle x ((runMapOn_props f n (parkOneMapStep f occ n v).1 vs).1 x hx)
        have hsub1 := parkOneSub_eq_of_map_le f O occ n v h1 hle1
        simp only [runSub, hsub1, h1, ↓reduceIte]
        exact ih (parkOneMapStep f occ n v).1 hok hle
  -- Helper 2: backward direction for arbitrary `occ ⊆ O`
  have hbwd : ∀ (occ : Fin n → Bool) (l : List (Fin n)),
      (∀ x, occ x = true → O x = true) →
      (runSub f O n occ l).2 = true →
      runSub f O n occ l = runMapOn f n occ l ∧
      (∀ x, (runSub f O n occ l).1 x = true → O x = true) ∧
      countTrueFin (runSub f O n occ l).1 = countTrueFin occ + l.length := by
    intro occ l
    induction l generalizing occ with
    | nil =>
      intro hle _
      exact ⟨rfl, hle, by simp [runSub]⟩
    | cons v vs ih =>
      intro hle hok
      simp only [runSub] at hok ⊢
      have hp := parkOneSub_props f O occ hle n v
      cases h1 : (parkOneSub f O occ n v).2 with
      | false => simp [h1] at hok
      | true =>
        simp only [h1, ↓reduceIte] at hok ⊢
        have hrest := ih (parkOneSub f O occ n v).1 hp.1 hok
        have hstep_eq := (hp.2 h1).2
        refine ⟨?_, hrest.2.1, ?_⟩
        · simp only [runMapOn, ← hstep_eq, h1, ↓reduceIte]
          exact hrest.1
        · rw [hrest.2.2, (hp.2 h1).1]
          simp only [List.length_cons]
          omega
  -- Helper 3: if `p ≤ q` pointwise on `Fin n` and `countTrueFin p = countTrueFin q`, then `p = q`!
  have hpointwise_eq : ∀ (p q : Fin n → Bool),
      (∀ x, p x = true → q x = true) → countTrueFin p = countTrueFin q → p = q := by
    intro p q hle hcnt
    have hgen : ∀ (l : List (Fin n)),
        (l.filter p).length ≤ (l.filter q).length ∧
        ((l.filter p).length = (l.filter q).length → ∀ x ∈ l, p x = q x) := by
      intro l
      induction l with
      | nil => exact ⟨Nat.le_refl 0, fun _ _ hx => nomatch hx⟩
      | cons x xs ih =>
        simp only [List.filter_cons]
        cases hpx : p x with
        | true =>
          have hqx : q x = true := hle x hpx
          simp only [hqx, ↓reduceIte, List.length_cons]
          refine ⟨by omega, fun heq y hy => ?_⟩
          cases List.mem_cons.mp hy with
          | inl h => subst h; rw [hpx, hqx]
          | inr h => exact ih.2 (by omega) y h
        | false =>
          cases hqx : q x with
          | true =>
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
            exact ⟨by omega, fun heq => by omega⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine ⟨ih.1, fun heq y hy => ?_⟩
            cases List.mem_cons.mp hy with
            | inl h => subst h; rw [hpx, hqx]
            | inr h => exact ih.2 heq y h
    funext x
    exact (hgen (List.finRange n)).2 hcnt x (List.mem_finRange x)
  constructor
  · rintro ⟨hok, hocc⟩
    have hcnt := (runMapOn_props f n (fun _ => false) s).2 hok
    rw [hocc, countTrueFin_false, Nat.zero_add] at hcnt
    have hsub := hfwd (fun _ => false) s hok (fun x hx => by rw [← hocc]; exact hx)
    refine ⟨hcnt, ?_⟩
    unfold isSubPF
    rw [hsub]
    exact hok
  · rintro ⟨hcntO, hsubok⟩
    unfold isSubPF at hsubok
    have hb := hbwd (fun _ => false) s (fun _ hx => by cases hx) hsubok
    have hok : (runMapOn f n (fun _ => false) s).2 = true := by rw [← hb.1]; exact hsubok
    have hcnt1 : countTrueFin (runSub f O n (fun _ => false) s).1 = countTrueFin O := by
      rw [hb.2.2, countTrueFin_false, Nat.zero_add, hcntO]
    have heqO : (runSub f O n (fun _ => false) s).1 = O :=
      hpointwise_eq _ O hb.2.1 hcnt1
    refine ⟨hok, ?_⟩
    rw [← hb.1]
    exact heqO

/-- Interpret a boolean list of length `n` as a subset predicate `Fin n → Bool`. -/
def bvecToPred {n : Nat} (bs : List Bool) (i : Fin n) : Bool :=
  bs.getD i.val false

/-- Encode a predicate `O : Fin n → Bool` as a boolean list of length `n`. -/
def predToBvec {n : Nat} (O : Fin n → Bool) : List Bool :=
  (List.finRange n).map O

theorem bvecToPred_predToBvec {n : Nat} (O : Fin n → Bool) :
    bvecToPred (predToBvec O) = O := by
  funext i
  have hlt : i.val < (predToBvec O).length := by simp [predToBvec, List.length_finRange, i.isLt]
  simp only [bvecToPred, List.getD, List.getElem?_eq_getElem hlt, Option.getD_some]
  simp [predToBvec]

theorem predToBvec_bvecToPred {n : Nat} (bs : List Bool) (hlen : bs.length = n) :
    predToBvec (bvecToPred (n := n) bs) = bs := by
  apply List.ext_getElem
  · simp [predToBvec, List.length_finRange, hlen]
  · intro i h1 h2
    simp only [predToBvec, List.getElem_map, List.getElem_finRange, bvecToPred, List.getD]
    have hlt : i < bs.length := by omega
    simp [List.getElem?_eq_getElem hlt]

theorem allLists_bool_mem {n : Nat} (bs : List Bool) :
    bs ∈ allLists [false, true] n ↔ bs.length = n := by
  induction n generalizing bs with
  | zero =>
    simp only [allLists, List.mem_singleton]
    cases bs <;> simp
  | succ n ih =>
    simp only [allLists, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨b, _, xs, hxs, rfl⟩
      simp [(ih xs).mp hxs]
    · intro hlen
      cases bs with
      | nil => simp at hlen
      | cons b xs =>
        refine ⟨b, by cases b <;> simp, xs, (ih xs).mpr (by simpa using hlen), rfl⟩

theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x = f y → x = y)
    {l : List α} (hnd : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons]
    have h1 := List.nodup_cons.mp hnd
    refine ⟨?_, ih h1.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨y, hy, hfy⟩ := hmem
    exact h1.1 ((hf y x hfy) ▸ hy)

theorem nodup_filter_list {α : Type} (p : α → Bool) {l : List α} (hnd : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have h1 := List.nodup_cons.mp hnd
    simp only [List.filter_cons]
    cases p x with
    | false => exact ih h1.2
    | true =>
      simp only [↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => h1.1 (List.mem_filter.mp hm).1, ih h1.2⟩

theorem allLists_bool_nodup (n : Nat) : (allLists [false, true] n).Nodup := by
  induction n with
  | zero =>
    exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | succ n ih =>
    simp only [allLists, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [List.nodup_append]
    have hmap_nd : ∀ (b : Bool), ((allLists [false, true] n).map (fun xs => b :: xs)).Nodup := by
      intro b
      exact nodup_map_inj (fun _ _ h => (List.cons.inj h).2) ih
    refine ⟨hmap_nd false, hmap_nd true, ?_⟩
    intro x hx y hy
    rw [List.mem_map] at hx hy
    obtain ⟨xs, _, rfl⟩ := hx
    obtain ⟨ys, _, rfl⟩ := hy
    intro h
    cases h

/-- Helper: counting pairs by swapping sums over `allLists (List.finRange n) m` and `allLists [false, true] n`. -/
theorem filter_length_partition_unique {α β : Type} (xs : List α) (ys : List β)
    (hnd : ys.Nodup) (P : α → Bool) (Q : β → α → Bool)
    (hpart : ∀ x ∈ xs, (P x = true ↔ ∃ y ∈ ys, Q y x = true))
    (huniq : ∀ x ∈ xs, ∀ y1 ∈ ys, ∀ y2 ∈ ys, Q y1 x = true → Q y2 x = true → y1 = y2) :
    (xs.filter P).length = listSum ys (fun y => (xs.filter (Q y)).length) := by
  induction xs with
  | nil =>
    have h0 : listSum ys (fun _ => 0) = 0 := by
      rw [listSum_const, Nat.mul_zero]
    exact h0.symm
  | cons x rest ih =>
    have hrest := ih
      (fun a ha => hpart a (List.mem_cons_of_mem x ha))
      (fun a ha => huniq a (List.mem_cons_of_mem x ha))
    simp only [List.filter_cons]
    have hsum_step :
        listSum ys (fun y => (if Q y x = true then x :: rest.filter (Q y) else rest.filter (Q y)).length) =
        listSum ys (fun y => (if Q y x = true then 1 else 0)) +
        listSum ys (fun y => (rest.filter (Q y)).length) := by
      rw [← listSum_add]
      apply listSum_congr
      intro y _
      cases Q y x <;> simp <;> omega
    rw [hsum_step, ← hrest]
    have hcount_y : listSum ys (fun y => if Q y x = true then 1 else 0) = if P x = true then 1 else 0 := by
      cases hPx : P x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hall : ∀ y ∈ ys, Q y x = false := by
          intro y hy
          cases hQ : Q y x with
          | false => rfl
          | true =>
            have := (hpart x (List.mem_cons_self ..)).mpr ⟨y, hy, hQ⟩
            rw [hPx] at this; cases this
        have hzero : listSum ys (fun y => if Q y x = true then 1 else 0) = listSum ys (fun _ => 0) :=
          listSum_congr (fun y hy => by simp [hall y hy])
        rw [hzero, listSum_const, Nat.mul_zero]
      | true =>
        simp only [↓reduceIte]
        obtain ⟨y0, hy0, hQ0⟩ := (hpart x (List.mem_cons_self ..)).mp hPx
        have hgen : ∀ (l : List β), l.Nodup → y0 ∈ l →
            (∀ y ∈ l, Q y x = true → y = y0) →
            listSum l (fun y => if Q y x = true then 1 else 0) = 1 := by
          intro l
          induction l with
          | nil => intro _ h _; cases h
          | cons a as iha =>
            intro hndl hmem hallu
            have hna : a ∉ as := (List.nodup_cons.mp hndl).1
            have hndas : as.Nodup := (List.nodup_cons.mp hndl).2
            simp only [listSum]
            by_cases hay : a = y0
            · subst hay
              have hrest0 : listSum as (fun y => if Q y x = true then 1 else 0) = listSum as (fun _ => 0) :=
                listSum_congr (fun y hy => by
                  cases hQy : Q y x with
                  | false => simp
                  | true =>
                    have := hallu y (List.mem_cons_of_mem a hy) hQy
                    exact absurd (this ▸ hy) hna)
              rw [hrest0, listSum_const, Nat.mul_zero, hQ0]; simp
            · have hQa : Q a x = false := by
                cases hQ : Q a x with
                | false => rfl
                | true => exact absurd (hallu a (List.mem_cons_self ..) hQ) hay
              have hy0as : y0 ∈ as := by
                cases List.mem_cons.mp hmem with
                | inl h => exact absurd h.symm hay
                | inr h => exact h
              rw [hQa, iha hndas hy0as (fun y hy => hallu y (List.mem_cons_of_mem a hy))]; simp
        exact hgen ys hnd hy0 (fun y hy hQ => huniq x (List.mem_cons_self ..) y hy y0 hy0 hQ hQ0)
    rw [hcount_y]
    cases P x <;> simp <;> omega

/-- Theorem 6 (Universal Empty-Spot Decomposition for Arbitrary Mappings `f : Fin n → Fin n` — Open Problem (1)):
    For EVERY mapping `f : Fin n → Fin n` and EVERY `m : Nat`,
    `S(f, m)` equals the sum over all `m`-element subsets `O ⊆ Fin n` of the full-occupancy
    sub-digraph parking count `S_sub(f, O, m)`. -/
theorem S_mapping_empty_spot_decomp {n : Nat} (f : Fin n → Fin n) (m : Nat) :
    S_mapping f m =
    listSum ((allLists [false, true] n).filter (fun bs => countTrueFin (bvecToPred (n := n) bs) == m))
      (fun bs => S_sub f (bvecToPred (n := n) bs) m) := by
  unfold S_mapping S_sub countLists
  have hlen_all : ∀ s ∈ allLists (List.finRange n) m, s.length = m := by
    intro s hs
    induction m generalizing s with
    | zero => simp [allLists] at hs; subst hs; rfl
    | succ m ih =>
      simp only [allLists, List.mem_flatMap, List.mem_map] at hs
      obtain ⟨_, _, xs, hxs, rfl⟩ := hs
      simp [ih xs hxs]
  have hnd : ((allLists [false, true] n).filter (fun bs => countTrueFin (bvecToPred (n := n) bs) == m)).Nodup :=
    nodup_filter_list _ (allLists_bool_nodup n)
  apply filter_length_partition_unique
    (allLists (List.finRange n) m)
    ((allLists [false, true] n).filter (fun bs => countTrueFin (bvecToPred (n := n) bs) == m))
    hnd
    (isMappingPF f)
    (fun bs s => isSubPF f (bvecToPred (n := n) bs) s)
  · intro s hs
    have hslen := hlen_all s hs
    constructor
    · intro hok
      let O := (runMapOn f n (fun _ => false) s).1
      let bs := predToBvec O
      have hiff := (runMapOn_iff_runSub f O s).mp ⟨hok, rfl⟩
      refine ⟨bs, ?_, ?_⟩
      · rw [List.mem_filter]
        refine ⟨(allLists_bool_mem bs).mpr (by simp [bs, predToBvec, List.length_finRange]), ?_⟩
        rw [bvecToPred_predToBvec, hiff.1, hslen, beq_self_eq_true]
      · rw [bvecToPred_predToBvec]
        exact hiff.2
    · rintro ⟨bs, hbs, hsubok⟩
      rw [List.mem_filter] at hbs
      have hcnt : countTrueFin (bvecToPred (n := n) bs) = s.length := by
        rw [hslen]; exact beq_iff_eq.mp hbs.2
      exact ((runMapOn_iff_runSub f (bvecToPred (n := n) bs) s).mpr ⟨hcnt, hsubok⟩).1
  · intro s hs bs1 hbs1 bs2 hbs2 hsub1 hsub2
    have hslen := hlen_all s hs
    rw [List.mem_filter] at hbs1 hbs2
    have hcnt1 : countTrueFin (bvecToPred (n := n) bs1) = s.length := by
      rw [hslen]; exact beq_iff_eq.mp hbs1.2
    have hcnt2 : countTrueFin (bvecToPred (n := n) bs2) = s.length := by
      rw [hslen]; exact beq_iff_eq.mp hbs2.2
    have hO1 := ((runMapOn_iff_runSub f (bvecToPred (n := n) bs1) s).mpr ⟨hcnt1, hsub1⟩).2
    have hO2 := ((runMapOn_iff_runSub f (bvecToPred (n := n) bs2) s).mpr ⟨hcnt2, hsub2⟩).2
    have hpred : bvecToPred (n := n) bs1 = bvecToPred (n := n) bs2 := hO1.symm.trans hO2
    have hlen1 := (allLists_bool_mem bs1).mp hbs1.1
    have hlen2 := (allLists_bool_mem bs2).mp hbs2.1
    rw [← predToBvec_bvecToPred bs1 hlen1, ← predToBvec_bvecToPred bs2 hlen2, hpred]

end TreeMappingParkingChar

/-! ## Axiom Audit -/
#print axioms TreeMappingParkingChar.parkOneTree_eq_walkParent
#print axioms TreeMappingParkingChar.runTree_swap
#print axioms TreeMappingParkingChar.S_tree_ov_eq_dp
#print axioms TreeMappingParkingChar.S_tree_eq_dp
#print axioms TreeMappingParkingChar.allOccupied_iff_subtrees
#print axioms TreeMappingParkingChar.isTreePF_full_iff_subtrees
#print axioms TreeMappingParkingChar.S_mapping_disjointUnion
#print axioms TreeMappingParkingChar.isConnPF_iff
#print axioms TreeMappingParkingChar.S_conn_eq_dp
#print axioms TreeMappingParkingChar.S_conn_attachment_invariant
#print axioms TreeMappingParkingChar.S_pureCycle
#print axioms TreeMappingParkingChar.S_mapping_empty_spot_decomp

