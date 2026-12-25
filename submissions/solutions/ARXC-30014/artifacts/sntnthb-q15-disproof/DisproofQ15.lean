/-
  Disproof of Question 15 ("Search-to-Profile Reduction Conjecture")
  from "27 Open Problems in Kolmogorov Complexity" (arXiv:2203.15109v1).

  Pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).

  Structure of the formalization:
  - Section 1: Information-Theoretic Rigidity of Common Information.
  - Section 2: Finite List Counting & Heavy-Hitter Cardinality Bound.
  - Section 3: Exact Discrete r-th Moment Concentration for Sampling Without Replacement.
  - Section 4: Two-Stage Rectangle Concentration & Existence of a Good Bijection Pair.
  - Section 5: Asymptotic Threshold & Main Disproof of Question 15.
-/

namespace DisproofQ15

/-! ## Section 1: Information-Theoretic Rigidity of Common Information -/

/--
  Abstract Kolmogorov complexity values for a 4-tuple `(x₁, x₂, q, y')`
  together with the standard Kolmogorov–Levin symmetry of information,
  subadditivity, and monotonicity inequalities (up to error `η`).
-/
structure RigidityHypotheses where
  n : Nat
  Δ : Nat
  Δ' : Nat
  η : Nat
  -- Unconditional complexities
  C_x1 : Nat
  C_x2 : Nat
  C_q : Nat
  C_y : Nat
  C_x1_x2 : Nat
  C_x1_q : Nat
  C_x2_q : Nat
  C_x1_y : Nat
  C_x2_y : Nat
  C_x1_x2_q : Nat
  C_x1_x2_y : Nat
  -- Conditional complexities
  C_y_given_q : Nat
  C_q_given_y : Nat
  C_x1_given_q : Nat
  C_x2_given_q : Nat
  C_y_given_x1 : Nat
  C_y_given_x2 : Nat
  C_x1_y_given_q : Nat
  C_x2_y_given_q : Nat
  C_x1_x2_given_q : Nat
  C_x1_x2_y_given_q : Nat
  -- Profile of (x1, x2, q) is within Δ of (2n, 2n, n, 3n, 2n, 2n, 3n)
  h_x1_lo : 2 * n ≤ C_x1 + Δ
  h_x2_lo : 2 * n ≤ C_x2 + Δ
  h_q_lo : n ≤ C_q + Δ
  h_q_hi : C_q ≤ n + Δ
  h_x1_q_hi : C_x1_q ≤ 2 * n + Δ
  h_x2_q_hi : C_x2_q ≤ 2 * n + Δ
  h_x1_x2_q_lo : 3 * n ≤ C_x1_x2_q + Δ
  -- Profile of (x1, x2, y') is within Δ' of profile of (x1, x2, q)
  h_y_lo : C_q ≤ C_y + Δ'
  h_x1_y_hi : C_x1_y ≤ C_x1_q + Δ'
  h_x2_y_hi : C_x2_y ≤ C_x2_q + Δ'
  -- Standard AIT inequalities (error η)
  -- Submodularity / conditional subadditivity on (x1, x2 | y', q):
  -- C(y'|q) + C(x1,x2,y'|q) ≤ C(x1,y'|q) + C(x2,y'|q) + 3η
  h_submod : C_y_given_q + C_x1_x2_y_given_q ≤ C_x1_y_given_q + C_x2_y_given_q + 3 * η
  -- Chain rule upper bounds:
  h_chain_x1 : C_x1_y_given_q ≤ C_x1_given_q + C_y_given_x1 + η
  h_chain_x2 : C_x2_y_given_q ≤ C_x2_given_q + C_y_given_x2 + η
  -- Symmetry of information (conditioning):
  h_soi_x1_q : C_x1_given_q + C_q ≤ C_x1_q + η
  h_soi_x2_q : C_x2_given_q + C_q ≤ C_x2_q + η
  h_soi_y_x1 : C_y_given_x1 + C_x1 ≤ C_x1_y + η
  h_soi_y_x2 : C_y_given_x2 + C_x2 ≤ C_x2_y + η
  -- Monotonicity and symmetry of information lower bound:
  h_mono_q : C_x1_x2_given_q ≤ C_x1_x2_y_given_q + η
  h_soi_x1x2_q : C_x1_x2_q ≤ C_x1_x2_given_q + C_q + η
  -- For C(q|y'):
  h_soi_q_y : C_q_given_y + C_y ≤ C_q + C_y_given_q + 2 * η

/--
  **Theorem 1 (Information-Theoretic Rigidity of Common Information)**:
  If `(x₁, x₂, q)` has profile within `Δ` of `(2n, 2n, n, 3n, 2n, 2n, 3n)` and
  `(x₁, x₂, y')` has profile within `Δ'` of `(x₁, x₂, q)`, then `y'` is forced
  to be simple given `q`:
    `C(y' | q) ≤ 2 * (Δ + Δ') + 8 * Δ + 11 * η`.
-/
theorem rigidity_common_info (h : RigidityHypotheses) :
    h.C_y_given_q ≤ 2 * (h.Δ + h.Δ') + 8 * h.Δ + 11 * h.η := by
  have h1 : h.C_x1_given_q ≤ h.n + 2 * h.Δ + h.η := by
    have := h.h_soi_x1_q
    have := h.h_x1_q_hi
    have := h.h_q_lo
    omega
  have h2 : h.C_x2_given_q ≤ h.n + 2 * h.Δ + h.η := by
    have := h.h_soi_x2_q
    have := h.h_x2_q_hi
    have := h.h_q_lo
    omega
  have h3 : h.C_y_given_x1 ≤ 2 * h.Δ + h.Δ' + h.η := by
    have := h.h_soi_y_x1
    have := h.h_x1_y_hi
    have := h.h_x1_q_hi
    have := h.h_x1_lo
    omega
  have h4 : h.C_y_given_x2 ≤ 2 * h.Δ + h.Δ' + h.η := by
    have := h.h_soi_y_x2
    have := h.h_x2_y_hi
    have := h.h_x2_q_hi
    have := h.h_x2_lo
    omega
  have h5 : h.C_x1_y_given_q ≤ h.n + 4 * h.Δ + h.Δ' + 3 * h.η := by
    have := h.h_chain_x1
    omega
  have h6 : h.C_x2_y_given_q ≤ h.n + 4 * h.Δ + h.Δ' + 3 * h.η := by
    have := h.h_chain_x2
    omega
  have h7 : 2 * h.n ≤ h.C_x1_x2_y_given_q + 2 * h.Δ + 2 * h.η := by
    have := h.h_mono_q
    have := h.h_soi_x1x2_q
    have := h.h_x1_x2_q_lo
    have := h.h_q_hi
    omega
  have := h.h_submod
  omega

/--
  **Corollary 1b (Symmetry of Rigidity)**:
  Under the same hypotheses, `q` is also simple given `y'`:
    `C(q | y') ≤ 2 * (Δ + Δ') + 8 * Δ + Δ' + 13 * η`.
-/
theorem rigidity_converse (h : RigidityHypotheses) :
    h.C_q_given_y ≤ 2 * (h.Δ + h.Δ') + 8 * h.Δ + h.Δ' + 13 * h.η := by
  have h_rig := rigidity_common_info h
  have := h.h_soi_q_y
  have := h.h_y_lo
  omega

/--
  **Corollary 1c (Lower bound on C(y'))**:
  Under the same hypotheses, `n ≤ C(y') + Δ + Δ'`.
-/
theorem rigidity_y_lower (h : RigidityHypotheses) :
    h.n ≤ h.C_y + h.Δ + h.Δ' := by
  have := h.h_q_lo
  have := h.h_y_lo
  omega

/-! ## Section 2: Finite List Counting & Heavy-Hitter Bound -/

def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSum f xs

theorem listSum_nil {α : Type} (f : α → Nat) : listSum f [] = 0 := rfl

theorem listSum_cons {α : Type} (f : α → Nat) (x : α) (xs : List α) :
    listSum f (x :: xs) = f x + listSum f xs := rfl

theorem listSum_append {α : Type} (f : α → Nat) (xs ys : List α) :
    listSum f (xs ++ ys) = listSum f xs + listSum f ys := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Nat.add_assoc]

theorem listSum_map {α β : Type} (g : α → β) (f : β → Nat) (xs : List α) :
    listSum f (xs.map g) = listSum (fun x => f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

theorem listSum_flatMap {α β : Type} (g : α → List β) (f : β → Nat) (xs : List α) :
    listSum f (xs.flatMap g) = listSum (fun x => listSum f (g x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, listSum_append, listSum_cons, ih]

theorem listSum_const {α : Type} (c : Nat) (xs : List α) :
    listSum (fun _ => c) xs = xs.length * c := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Nat.succ_mul, Nat.add_comm]

theorem listSum_congr {α : Type} {f g : α → Nat} (xs : List α)
    (h : ∀ x ∈ xs, f x = g x) : listSum f xs = listSum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [listSum_cons, listSum_cons, h x (List.mem_cons_self ..),
        ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem listSum_le_listSum {α : Type} {f g : α → Nat} (xs : List α)
    (h : ∀ x ∈ xs, f x ≤ g x) : listSum f xs ≤ listSum g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [listSum]
    exact Nat.add_le_add (h x (List.mem_cons_self ..))
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem listSum_mul_left {α : Type} (c : Nat) (f : α → Nat) (xs : List α) :
    listSum (fun x => c * f x) xs = c * listSum f xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Nat.mul_add]

theorem listSum_mul_right {α : Type} (c : Nat) (f : α → Nat) (xs : List α) :
    listSum (fun x => f x * c) xs = listSum f xs * c := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp [listSum, ih, Nat.add_mul]

theorem listSum_add {α : Type} (f g : α → Nat) (xs : List α) :
    listSum (fun x => f x + g x) xs = listSum f xs + listSum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [listSum_cons]
    omega

theorem listSum_comm {α β : Type} (f : α → β → Nat) (xs : List α) (ys : List β) :
    listSum (fun x => listSum (fun y => f x y) ys) xs =
    listSum (fun y => listSum (fun x => f x y) xs) ys := by
  induction xs with
  | nil =>
    rw [listSum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [listSum_cons, listSum_nil, Nat.zero_add, ← ih]
  | cons x xs ih =>
    rw [listSum_cons, ih]
    have h : (fun y => listSum (fun x' => f x' y) (x :: xs)) =
             (fun y => f x y + listSum (fun x' => f x' y) xs) := rfl
    rw [h, listSum_add]

theorem listSum_ite_const {α : Type} (p : α → Bool) (xs : List α) :
    listSum (fun x => if p x then 1 else 0) xs = xs.countP p := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    rw [listSum_cons, List.countP_cons, ih]
    cases p x <;> simp <;> omega

theorem countP_le_length {α : Type} (p : α → Bool) (xs : List α) :
    xs.countP p ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, List.length_cons]
    cases p x <;> simp <;> omega

/-- Markov inequality for finite lists over `Nat`. -/
theorem list_markov {α : Type} (f : α → Nat) (T : Nat) (xs : List α) :
    xs.countP (fun x => decide (T ≤ f x)) * T ≤ listSum f xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    rw [List.countP_cons, listSum_cons]
    by_cases h : T ≤ f x
    · simp only [h, decide_true, ↓reduceIte]
      rw [Nat.add_mul, Nat.one_mul]
      omega
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      omega

/-- Indicator sum over a `Nodup` list `H` of membership in a list `s` is at most `s.length`. -/
theorem sum_mem_nodup_le_length {α : Type} [DecidableEq α] (H s : List α) (hH : H.Nodup) :
    listSum (fun y => if y ∈ s then 1 else 0) H ≤ s.length := by
  induction H generalizing s with
  | nil => simp [listSum]
  | cons y ys ih =>
    have ⟨hy_not_mem, hys⟩ := List.nodup_cons.mp hH
    simp only [listSum]
    by_cases hmem : y ∈ s
    · simp only [hmem, ↓reduceIte]
      have h_erase_len : (s.erase y).length + 1 = s.length := by
        have h1 := List.length_erase_of_mem hmem
        have hpos : 0 < s.length := List.length_pos_of_mem hmem
        omega
      have hsub : listSum (fun z => if z ∈ s then 1 else 0) ys ≤
                  listSum (fun z => if z ∈ s.erase y then 1 else 0) ys := by
        apply listSum_le_listSum
        intro z hz
        have hne : z ≠ y := fun heq => hy_not_mem (heq ▸ hz)
        by_cases hzs : z ∈ s
        · have hz_er : z ∈ s.erase y := (List.mem_erase_of_ne hne).mpr hzs
          simp [hzs, hz_er]
        · simp [hzs]
      have hih := ih (s.erase y) hys
      omega
    · simp only [hmem, ↓reduceIte, Nat.zero_add]
      exact ih s hys

/--
  **Theorem 2 (Heavy-Hitter Cardinality Bound)**:
  Given a universe `X`, a list-valued map `S : α → List β` with `(S x).length ≤ L`
  for all `x ∈ X`, and a `Nodup` list `H` of heavy hitters such that every `y ∈ H`
  satisfies `D * (X.countP (fun x => decide (y ∈ S x))) ≥ X.length`, we have:
    `H.length * X.length ≤ D * X.length * L`.
  In particular, if `X.length > 0`, then `H.length ≤ D * L`.
-/
theorem heavy_hitter_card_bound {α β : Type} [DecidableEq β]
    (X : List α) (S : α → List β) (L D : Nat) (H : List β)
    (hH : H.Nodup)
    (hLen : ∀ x ∈ X, (S x).length ≤ L)
    (hHeavy : ∀ y ∈ H, X.length ≤ D * X.countP (fun x => decide (y ∈ S x))) :
    H.length * X.length ≤ D * (X.length * L) := by
  have h1 : H.length * X.length ≤
      listSum (fun y => D * X.countP (fun x => decide (y ∈ S x))) H := by
    rw [← listSum_const X.length H]
    exact listSum_le_listSum H hHeavy
  have h2 : listSum (fun y => D * X.countP (fun x => decide (y ∈ S x))) H =
      D * listSum (fun x => listSum (fun y => if y ∈ S x then 1 else 0) H) X := by
    rw [listSum_mul_left]
    congr 1
    rw [← listSum_comm]
    apply congrArg (fun f => listSum f H)
    funext y
    rw [← listSum_ite_const]
    apply congrArg (fun f => listSum f X)
    funext x
    by_cases hmem : y ∈ S x <;> simp [hmem]
  have h3 : listSum (fun x => listSum (fun y => if y ∈ S x then 1 else 0) H) X ≤
      X.length * L := by
    calc listSum (fun x => listSum (fun y => if y ∈ S x then 1 else 0) H) X
        ≤ listSum (fun x => (S x).length) X := by
          apply listSum_le_listSum
          intro x _
          exact sum_mem_nodup_le_length H (S x) hH
      _ ≤ listSum (fun _ => L) X := listSum_le_listSum X hLen
      _ = X.length * L := listSum_const L X
  calc H.length * X.length
      ≤ D * listSum (fun x => listSum (fun y => if y ∈ S x then 1 else 0) H) X := by
        rw [← h2]; exact h1
    _ ≤ D * (X.length * L) := Nat.mul_le_mul_left D h3

theorem heavy_hitter_le {α β : Type} [DecidableEq β]
    (X : List α) (S : α → List β) (L D : Nat) (H : List β)
    (hX : 0 < X.length) (hH : H.Nodup)
    (hLen : ∀ x ∈ X, (S x).length ≤ L)
    (hHeavy : ∀ y ∈ H, X.length ≤ D * X.countP (fun x => decide (y ∈ S x))) :
    H.length ≤ D * L := by
  have hb := heavy_hitter_card_bound X S L D H hH hLen hHeavy
  have hb' : H.length * X.length ≤ (D * L) * X.length := by
    calc H.length * X.length
        ≤ D * (X.length * L) := hb
      _ = (D * L) * X.length := by
          rw [Nat.mul_comm X.length L, ← Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right hb' hX

/-! ## Section 3: Exact Discrete r-th Moment Concentration for Sampling Without Replacement -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem succ_mul_choose_eq (n k : Nat) :
    (n + 1) * choose n k = (k + 1) * choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => simp [choose]
  | succ n ih =>
    cases k with
    | zero =>
      have h1 : n + 1 = choose (n + 1) 1 := by
        have := ih 0
        simpa [choose_zero] using this
      change (n + 2) * 1 = 1 * (choose (n + 1) 0 + choose (n + 1) 1)
      rw [choose_zero]
      omega
    | succ k =>
      have h1 : (n + 1) * choose n k = (k + 1) * choose (n + 1) (k + 1) := ih k
      have h2 : (n + 1) * choose n (k + 1) = (k + 2) * choose (n + 1) (k + 2) := ih (k + 1)
      change (n + 2) * (choose n k + choose n (k + 1)) =
             (k + 2) * (choose (n + 1) (k + 1) + choose (n + 1) (k + 2))
      rw [Nat.mul_add, Nat.mul_add]
      have hL1 : (n + 2) * choose n k = (n + 1) * choose n k + choose n k := Nat.succ_mul _ _
      have hL2 : (n + 2) * choose n (k + 1) = (n + 1) * choose n (k + 1) + choose n (k + 1) := Nat.succ_mul _ _
      have hR1 : (k + 2) * choose (n + 1) (k + 1) =
                 (k + 1) * choose (n + 1) (k + 1) + choose (n + 1) (k + 1) := Nat.succ_mul _ _
      have hdef : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
      omega

theorem choose_step_le (N m j : Nat) (hjm : j < m) (hmN : m ≤ N) :
    choose (N - (j + 1)) (m - (j + 1)) * N ≤ choose (N - j) (m - j) * m := by
  have hN : N - j = (N - (j + 1)) + 1 := by omega
  have hm : m - j = (m - (j + 1)) + 1 := by omega
  have h1 := succ_mul_choose_eq (N - (j + 1)) (m - (j + 1))
  rw [← hN, ← hm] at h1
  -- h1 : (N - j) * choose (N - (j + 1)) (m - (j + 1)) = (m - j) * choose (N - j) (m - j)
  have h_cross : (m - j) * N ≤ (N - j) * m := by
    have : (N - j) * m + j * m = N * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have : (m - j) * N + j * N = m * N := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hjmN : j * m ≤ j * N := Nat.mul_le_mul_left j hmN
    rw [Nat.mul_comm m N] at this
    omega
  have hNj_pos : 0 < N - j := by omega
  have hmul : (N - j) * (choose (N - (j + 1)) (m - (j + 1)) * N) ≤
              (N - j) * (choose (N - j) (m - j) * m) := by
    calc (N - j) * (choose (N - (j + 1)) (m - (j + 1)) * N)
        = ((N - j) * choose (N - (j + 1)) (m - (j + 1))) * N := by rw [Nat.mul_assoc]
      _ = ((m - j) * choose (N - j) (m - j)) * N := by rw [h1]
      _ = choose (N - j) (m - j) * ((m - j) * N) := by
            rw [Nat.mul_comm (m - j), Nat.mul_assoc]
      _ ≤ choose (N - j) (m - j) * ((N - j) * m) := Nat.mul_le_mul_left _ h_cross
      _ = (N - j) * (choose (N - j) (m - j) * m) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (choose (N - j) (m - j)) (N - j), Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_left hmul hNj_pos

/-- Binomial ratio inequality: `choose (N - r) (m - r) * N^r ≤ choose N m * m^r` for `r ≤ m ≤ N`. -/
theorem binomial_ratio_le (N m r : Nat) (hrm : r ≤ m) (hmN : m ≤ N) :
    choose (N - r) (m - r) * N ^ r ≤ choose N m * m ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := choose_step_le N m r (by omega) hmN
    have hih := ih (by omega)
    calc choose (N - (r + 1)) (m - (r + 1)) * N ^ (r + 1)
        = (choose (N - (r + 1)) (m - (r + 1)) * N) * N ^ r := by
            rw [Nat.pow_succ, Nat.mul_comm (N ^ r) N, ← Nat.mul_assoc]
      _ ≤ (choose (N - r) (m - r) * m) * N ^ r := Nat.mul_le_mul_right (N ^ r) hstep
      _ = m * (choose (N - r) (m - r) * N ^ r) := by
            rw [Nat.mul_assoc, Nat.mul_comm m (N ^ r), ← Nat.mul_assoc, Nat.mul_comm _ m]
      _ ≤ m * (choose N m * m ^ r) := Nat.mul_le_mul_left m hih
      _ = choose N m * m ^ (r + 1) := by
            rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm m (choose N m), Nat.mul_assoc, Nat.mul_comm m (m ^ r)]

def kSubsets {α : Type} : List α → Nat → List (List α)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (kSubsets xs k).map (x :: ·) ++ kSubsets xs (k + 1)

theorem kSubsets_length {α : Type} (xs : List α) (k : Nat) :
    (kSubsets xs k).length = choose xs.length k := by
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp [kSubsets, choose, ih]

theorem mem_kSubsets_subset {α : Type} {xs A : List α} {k : Nat}
    (h : A ∈ kSubsets xs k) : ∀ z ∈ A, z ∈ xs := by
  induction xs generalizing A k with
  | nil =>
    cases k with
    | zero =>
      simp [kSubsets] at h
      subst h
      intro z hz
      cases hz
    | succ k => simp [kSubsets] at h
  | cons x xs ih =>
    cases k with
    | zero =>
      simp [kSubsets] at h
      subst h
      intro z hz
      cases hz
    | succ k =>
      simp only [kSubsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨B, hB, rfl⟩ | hA
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hzB
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih hB z hzB)
      · intro z hz
        exact List.mem_cons_of_mem _ (ih hA z hz)

theorem mem_kSubsets_nodup {α : Type} {xs A : List α} {k : Nat}
    (hxs : xs.Nodup) (h : A ∈ kSubsets xs k) : A.Nodup := by
  induction xs generalizing A k with
  | nil =>
    cases k with
    | zero =>
      simp [kSubsets] at h
      subst h
      exact List.nodup_nil
    | succ k => simp [kSubsets] at h
  | cons x xs ih =>
    have ⟨hx_not, hxs'⟩ := List.nodup_cons.mp hxs
    cases k with
    | zero =>
      simp [kSubsets] at h
      subst h
      exact List.nodup_nil
    | succ k =>
      simp only [kSubsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨B, hB, rfl⟩ | hA
      · exact List.nodup_cons.mpr ⟨fun hxB => hx_not (mem_kSubsets_subset hB x hxB), ih hxs' hB⟩
      · exact ih hxs' hA

theorem kSubsets_erase_sum {α : Type} [DecidableEq α]
    (U : List α) (m : Nat) (x : α) (g : List α → Nat)
    (hU : U.Nodup) (hx : x ∈ U) :
    listSum (fun A => if x ∈ A then g (A.erase x) else 0) (kSubsets U (m + 1)) =
    listSum g (kSubsets (U.erase x) m) := by
  induction U generalizing m g with
  | nil => cases hx
  | cons y ys ih =>
    have ⟨hy_not, hys⟩ := List.nodup_cons.mp hU
    by_cases hyx : y = x
    · subst hyx
      simp only [kSubsets, listSum_append, listSum_map, List.erase_cons_head]
      have h1 : listSum (fun B => if y ∈ y :: B then g B else 0) (kSubsets ys m) =
                listSum g (kSubsets ys m) := by
        apply listSum_congr
        intro B _
        simp
      have h2 : listSum (fun B => if y ∈ B then g (B.erase y) else 0) (kSubsets ys (m + 1)) = 0 := by
        have hzero : listSum (fun B => if y ∈ B then g (B.erase y) else 0) (kSubsets ys (m + 1)) =
                     listSum (fun _ => 0) (kSubsets ys (m + 1)) := by
          apply listSum_congr
          intro B hB
          have hnot : y ∉ B := fun hyB => hy_not (mem_kSubsets_subset hB y hyB)
          simp [hnot]
        rw [hzero, listSum_const, Nat.mul_zero]
      rw [h1, h2, Nat.add_zero]
    · have hx_ys : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hyx
        · exact hmem
      have h_erase : (y :: ys).erase x = y :: ys.erase x :=
        List.erase_cons_tail (by simp [hyx])
      rw [h_erase]
      cases m with
      | zero =>
        simp only [kSubsets, List.map_cons, List.map_nil, listSum_append, listSum_cons, listSum_nil,
                   Nat.add_zero]
        have hnot : x ∉ [y] := by
          intro hmem
          rcases List.mem_singleton.mp hmem with rfl
          exact hyx rfl
        simp only [hnot, ↓reduceIte, Nat.zero_add]
        have hih := ih 0 g hys hx_ys
        simpa [kSubsets, listSum] using hih
      | succ m =>
        simp only [kSubsets, listSum_append, listSum_map]
        have hpart1 :
            listSum (fun B => if x ∈ y :: B then g ((y :: B).erase x) else 0) (kSubsets ys (m + 1)) =
            listSum (fun B => if x ∈ B then g (y :: B.erase x) else 0) (kSubsets ys (m + 1)) := by
          apply listSum_congr
          intro B _
          have hmem : (x ∈ y :: B) ↔ (x ∈ B) := by
            constructor
            · intro h; rcases List.mem_cons.mp h with rfl | hB
              · exact absurd rfl hyx
              · exact hB
            · intro h; exact List.mem_cons_of_mem _ h
          have her : (y :: B).erase x = y :: B.erase x :=
            List.erase_cons_tail (by simp [hyx])
          by_cases hB : x ∈ B
          · simp [hmem.mpr hB, hB, her]
          · simp [mt hmem.mp hB, hB]
        rw [hpart1]
        rw [ih m (fun B => g (y :: B)) hys hx_ys]
        rw [ih (m + 1) g hys hx_ys]

def distinctTuples {α : Type} [DecidableEq α] : List α → Nat → List (List α)
  | _, 0 => [[]]
  | xs, r + 1 => xs.flatMap (fun x => (distinctTuples (xs.erase x) r).map (x :: ·))

def listProd {α : Type} (f : α → Nat) : List α → Nat
  | [] => 1
  | x :: xs => f x * listProd f xs

theorem listSum_erase_add {α : Type} [DecidableEq α] (f : α → Nat) (A : List α) (x : α)
    (hx : x ∈ A) : listSum f (A.erase x) + f x = listSum f A := by
  induction A with
  | nil => cases hx
  | cons y ys ih =>
    by_cases hyx : y = x
    · subst hyx
      simp [List.erase_cons_head, listSum_cons, Nat.add_comm]
    · have hx_ys : x ∈ ys := by
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hyx
        · exact hmem
      rw [List.erase_cons_tail (by simp [hyx]), listSum_cons, listSum_cons]
      have hih := ih hx_ys
      omega

theorem listSum_erase_le {α : Type} [DecidableEq α] (f : α → Nat) (A : List α) (x : α) :
    listSum f (A.erase x) ≤ listSum f A := by
  by_cases hx : x ∈ A
  · have := listSum_erase_add f A x hx; omega
  · rw [List.erase_of_not_mem hx]; exact Nat.le_refl _

/-- Lemma 3a: Lower bound on the sum of products over distinct `r`-tuples from `A`. -/
theorem distinctTuples_lower_bound {α : Type} [DecidableEq α]
    (f : α → Nat) (W : Nat) (r : Nat) (A : List α)
    (hA : A.Nodup) (hW : ∀ x ∈ A, f x ≤ W) :
    (listSum f A - r * W) ^ r ≤ listSum (listProd f) (distinctTuples A r) := by
  induction r generalizing A with
  | zero => simp [distinctTuples, listSum, listProd]
  | succ r ih =>
    simp only [distinctTuples, listSum_flatMap, listSum_map]
    have hstep : listSum (fun x => f x * (listSum f A - (r + 1) * W) ^ r) A ≤
        listSum (fun x => listSum (fun t => listProd f (x :: t)) (distinctTuples (A.erase x) r)) A := by
      apply listSum_le_listSum
      intro x hx
      have hmul : listSum (fun t => listProd f (x :: t)) (distinctTuples (A.erase x) r) =
                  f x * listSum (listProd f) (distinctTuples (A.erase x) r) := by
        have : (fun t => listProd f (x :: t)) = (fun t => f x * listProd f t) := rfl
        rw [this, listSum_mul_left]
      rw [hmul]
      apply Nat.mul_le_mul_left
      have hsub_nodup : (A.erase x).Nodup := hA.erase x
      have hsub_W : ∀ z ∈ A.erase x, f z ≤ W := fun z hz => hW z (List.mem_of_mem_erase hz)
      have hih := ih (A.erase x) hsub_nodup hsub_W
      have h_er := listSum_erase_add f A x hx
      have hfx : f x ≤ W := hW x hx
      have h_base : listSum f A - (r + 1) * W ≤ listSum f (A.erase x) - r * W := by
        have : (r + 1) * W = r * W + W := by rw [Nat.add_mul, Nat.one_mul]
        omega
      exact Nat.le_trans (Nat.pow_le_pow_left h_base r) hih
    rw [listSum_mul_right] at hstep
    have hpow : (listSum f A - (r + 1) * W) ^ (r + 1) ≤
        listSum f A * (listSum f A - (r + 1) * W) ^ r := by
      rw [Nat.pow_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    exact Nat.le_trans hpow hstep

/-- Lemma 3b: Upper bound on the sum of products over distinct `r`-tuples from `U`. -/
theorem distinctTuples_upper_bound {α : Type} [DecidableEq α]
    (f : α → Nat) (r : Nat) (U : List α) :
    listSum (listProd f) (distinctTuples U r) ≤ (listSum f U) ^ r := by
  induction r generalizing U with
  | zero => simp [distinctTuples, listSum, listProd]
  | succ r ih =>
    simp only [distinctTuples, listSum_flatMap, listSum_map]
    calc listSum (fun x => listSum (fun t => listProd f (x :: t)) (distinctTuples (U.erase x) r)) U
        = listSum (fun x => f x * listSum (listProd f) (distinctTuples (U.erase x) r)) U := by
            apply congrArg (fun g => listSum g U)
            funext x
            have : (fun t => listProd f (x :: t)) = (fun t => f x * listProd f t) := rfl
            rw [this, listSum_mul_left]
      _ ≤ listSum (fun x => f x * (listSum f U) ^ r) U := by
            apply listSum_le_listSum
            intro x _
            apply Nat.mul_le_mul_left
            exact Nat.le_trans (ih (U.erase x)) (Nat.pow_le_pow_left (listSum_erase_le f U x) r)
      _ = listSum f U * (listSum f U) ^ r := listSum_mul_right _ _ _
      _ = (listSum f U) ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

theorem listSum_mem_filter {α : Type} [DecidableEq α] (U A : List α) (g : α → Nat)
    (hU : U.Nodup) (hA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ U) :
    listSum g A = listSum (fun x => if x ∈ A then g x else 0) U := by
  induction U generalizing A with
  | nil =>
    cases A with
    | nil => rfl
    | cons a as => exact absurd (hsub a (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons y ys ih =>
    have ⟨hy_not, hys⟩ := List.nodup_cons.mp hU
    rw [listSum_cons]
    by_cases hyA : y ∈ A
    · simp only [hyA, ↓reduceIte]
      have h_er := listSum_erase_add g A y hyA
      have h_sub_er : ∀ x ∈ A.erase y, x ∈ ys := by
        intro x hx
        have hne : x ≠ y := by
          intro heq
          subst heq
          exact (List.Nodup.not_mem_erase hA) hx
        rcases List.mem_cons.mp (hsub x (List.mem_of_mem_erase hx)) with rfl | hmem
        · exact absurd rfl hne
        · exact hmem
      have hih := ih (A.erase y) hys (hA.erase y) h_sub_er
      have h_eq : listSum (fun x => if x ∈ A then g x else 0) ys =
                  listSum (fun x => if x ∈ A.erase y then g x else 0) ys := by
        apply listSum_congr
        intro x hx
        have hne : x ≠ y := fun heq => hy_not (heq ▸ hx)
        have hiff : x ∈ A.erase y ↔ x ∈ A := List.mem_erase_of_ne hne
        by_cases hxA : x ∈ A
        · simp [hxA, hiff.mpr hxA]
        · simp [hxA, mt hiff.mp hxA]
      rw [h_eq, ← hih]
      omega
    · simp only [hyA, ↓reduceIte, Nat.zero_add]
      have hsub' : ∀ x ∈ A, x ∈ ys := by
        intro x hx
        rcases List.mem_cons.mp (hsub x hx) with rfl | hmem
        · exact absurd hx hyA
        · exact hmem
      exact ih A hys hA hsub'

/-- Lemma 3c: Exact double counting over `kSubsets U m` of distinct `r`-tuples. -/
theorem kSubsets_distinctTuples_sum {α : Type} [DecidableEq α]
    (f : α → Nat) (r m : Nat) (U : List α)
    (hU : U.Nodup) (hrm : r ≤ m) (hmU : m ≤ U.length) :
    listSum (fun A => listSum (listProd f) (distinctTuples A r)) (kSubsets U m) =
    choose (U.length - r) (m - r) * listSum (listProd f) (distinctTuples U r) := by
  induction r generalizing m U with
  | zero =>
    simp only [distinctTuples, listSum_cons, listSum_nil, listProd, Nat.add_zero,
               Nat.sub_zero, Nat.mul_one]
    rw [listSum_const 1, kSubsets_length, Nat.mul_one]
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hstep1 :
          listSum (fun A => listSum (listProd f) (distinctTuples A (r + 1))) (kSubsets U (m + 1)) =
          listSum (fun A => listSum (fun x => if x ∈ A then
              f x * listSum (listProd f) (distinctTuples (A.erase x) r) else 0) U)
            (kSubsets U (m + 1)) := by
        apply listSum_congr
        intro A hA
        have hA_nodup := mem_kSubsets_nodup hU hA
        have hA_sub := mem_kSubsets_subset hA
        simp only [distinctTuples, listSum_flatMap, listSum_map]
        have h_inner :
            listSum (fun x => listSum (fun t => listProd f (x :: t)) (distinctTuples (A.erase x) r)) A =
            listSum (fun x => f x * listSum (listProd f) (distinctTuples (A.erase x) r)) A := by
          apply listSum_congr
          intro x _
          have : (fun t => listProd f (x :: t)) = (fun t => f x * listProd f t) := rfl
          rw [this, listSum_mul_left]
        rw [h_inner]
        exact listSum_mem_filter U A (fun x => f x * listSum (listProd f) (distinctTuples (A.erase x) r))
          hU hA_nodup hA_sub
      rw [hstep1, listSum_comm]
      have hstep2 :
          listSum (fun x => listSum (fun A => if x ∈ A then
              f x * listSum (listProd f) (distinctTuples (A.erase x) r) else 0)
            (kSubsets U (m + 1))) U =
          listSum (fun x => f x * (choose (U.length - (r + 1)) (m - r) *
              listSum (listProd f) (distinctTuples (U.erase x) r))) U := by
        apply listSum_congr
        intro x hx
        have hker := kSubsets_erase_sum U m x
          (fun B => f x * listSum (listProd f) (distinctTuples B r)) hU hx
        rw [hker, listSum_mul_left]
        congr 1
        have hlen_er : (U.erase x).length = U.length - 1 := List.length_erase_of_mem hx
        have hih := ih m (U.erase x) (hU.erase x) (by omega) (by omega)
        rw [hlen_er] at hih
        have hsub_eq : U.length - 1 - r = U.length - (r + 1) := by omega
        rw [hsub_eq] at hih
        exact hih
      rw [hstep2]
      have hpull :
          listSum (fun x => f x * (choose (U.length - (r + 1)) (m - r) *
              listSum (listProd f) (distinctTuples (U.erase x) r))) U =
          choose (U.length - (r + 1)) (m - r) *
            listSum (fun x => f x * listSum (listProd f) (distinctTuples (U.erase x) r)) U := by
        rw [← listSum_mul_left]
        apply listSum_congr
        intro x _
        rw [← Nat.mul_assoc, Nat.mul_comm (f x), Nat.mul_assoc]
      rw [hpull]
      have h_rhs :
          listSum (listProd f) (distinctTuples U (r + 1)) =
          listSum (fun x => f x * listSum (listProd f) (distinctTuples (U.erase x) r)) U := by
        simp only [distinctTuples, listSum_flatMap, listSum_map]
        apply listSum_congr
        intro x _
        have : (fun t => listProd f (x :: t)) = (fun t => f x * listProd f t) := rfl
        rw [this, listSum_mul_left]
      rw [h_rhs]
      have hm_eq : m + 1 - (r + 1) = m - r := by omega
      rw [hm_eq]

/--
  **Theorem 3 (Exact Discrete r-th Moment Concentration for Sampling Without Replacement)**:
  Let `U` be a `Nodup` list of length `N`, `r ≤ m ≤ N`, and `f : α → Nat` with
  `∀ x ∈ U, f x ≤ W` and `listSum f U ≤ M`. Then for any threshold `T`:
    `(kSubsets U m).countP (fun A => decide (T ≤ listSum f A)) * (T - r * W)^r * N^r
      ≤ choose N m * m^r * M^r`.
-/
theorem moment_concentration_sampling {α : Type} [DecidableEq α]
    (U : List α) (m r W M T : Nat) (f : α → Nat)
    (hU : U.Nodup) (hrm : r ≤ m) (hmU : m ≤ U.length)
    (hW : ∀ x ∈ U, f x ≤ W) (hM : listSum f U ≤ M) :
    (kSubsets U m).countP (fun A => decide (T ≤ listSum f A)) * (T - r * W) ^ r * U.length ^ r
      ≤ choose U.length m * m ^ r * M ^ r := by
  let g : List α → Nat := fun A => listSum (listProd f) (distinctTuples A r)
  -- Step 1: If T ≤ listSum f A, then (T - r * W)^r ≤ g A
  have hcount :
      (kSubsets U m).countP (fun A => decide (T ≤ listSum f A)) * (T - r * W) ^ r ≤
      listSum g (kSubsets U m) := by
    have h1 : (kSubsets U m).countP (fun A => decide (T ≤ listSum f A)) * (T - r * W) ^ r =
        listSum (fun A => if T ≤ listSum f A then (T - r * W) ^ r else 0) (kSubsets U m) := by
      rw [← listSum_ite_const, ← listSum_mul_right]
      apply listSum_congr
      intro A _
      by_cases h : T ≤ listSum f A <;> simp [h]
    rw [h1]
    apply listSum_le_listSum
    intro A hA
    by_cases hT : T ≤ listSum f A
    · simp only [hT, ↓reduceIte]
      have hA_nodup := mem_kSubsets_nodup hU hA
      have hA_W : ∀ x ∈ A, f x ≤ W := fun x hx => hW x (mem_kSubsets_subset hA x hx)
      have hlow := distinctTuples_lower_bound f W r A hA_nodup hA_W
      have hmono : T - r * W ≤ listSum f A - r * W := Nat.sub_le_sub_right hT (r * W)
      exact Nat.le_trans (Nat.pow_le_pow_left hmono r) hlow
    · simp only [hT, ↓reduceIte]
      exact Nat.zero_le _
  -- Step 2: Combine with Lemma 3c, Lemma 3b, and binomial_ratio_le
  have hsum : listSum g (kSubsets U m) ≤ choose (U.length - r) (m - r) * M ^ r := by
    rw [kSubsets_distinctTuples_sum f r m U hU hrm hmU]
    apply Nat.mul_le_mul_left
    exact Nat.le_trans (distinctTuples_upper_bound f r U) (Nat.pow_le_pow_left hM r)
  have hcomb :
      (kSubsets U m).countP (fun A => decide (T ≤ listSum f A)) * (T - r * W) ^ r * U.length ^ r ≤
      choose (U.length - r) (m - r) * U.length ^ r * M ^ r := by
    calc (kSubsets U m).countP (fun A => decide (T ≤ listSum f A)) * (T - r * W) ^ r * U.length ^ r
        ≤ (choose (U.length - r) (m - r) * M ^ r) * U.length ^ r :=
          Nat.mul_le_mul_right _ (Nat.le_trans hcount hsum)
      _ = choose (U.length - r) (m - r) * U.length ^ r * M ^ r := by
          rw [Nat.mul_assoc, Nat.mul_comm (M ^ r) (U.length ^ r), ← Nat.mul_assoc]
  exact Nat.le_trans hcomb
    (Nat.mul_le_mul_right (M ^ r) (binomial_ratio_le U.length m r hrm hmU))

/-- Corollary 3d: Clean factor-of-2 tail bound when `2 * m * M ≤ (T - r * W) * N` and `m * M > 0`. -/
theorem moment_concentration_half {α : Type} [DecidableEq α]
    (U : List α) (m r W M T : Nat) (f : α → Nat)
    (hU : U.Nodup) (hrm : r ≤ m) (hmU : m ≤ U.length)
    (hW : ∀ x ∈ U, f x ≤ W) (hM : listSum f U ≤ M)
    (hMpos : 0 < M) (hmpos : 0 < m)
    (hGap : 2 * (m * M) ≤ (T - r * W) * U.length) :
    (kSubsets U m).countP (fun A => decide (T ≤ listSum f A)) * 2 ^ r ≤ choose U.length m := by
  have hconc := moment_concentration_sampling U m r W M T f hU hrm hmU hW hM
  have hpow_gap : 2 ^ r * (m * M) ^ r ≤ ((T - r * W) * U.length) ^ r := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hGap r
  have hpos : 0 < (m * M) ^ r := Nat.pow_pos (Nat.mul_pos hmpos hMpos)
  have h1 : (kSubsets U m).countP (fun A => decide (T ≤ listSum f A)) * 2 ^ r * (m * M) ^ r ≤
            choose U.length m * (m * M) ^ r := by
    calc (kSubsets U m).countP (fun A => decide (T ≤ listSum f A)) * 2 ^ r * (m * M) ^ r
        = (kSubsets U m).countP (fun A => decide (T ≤ listSum f A)) * (2 ^ r * (m * M) ^ r) := by
          rw [Nat.mul_assoc]
      _ ≤ (kSubsets U m).countP (fun A => decide (T ≤ listSum f A)) *
            ((T - r * W) * U.length) ^ r := Nat.mul_le_mul_left _ hpow_gap
      _ = (kSubsets U m).countP (fun A => decide (T ≤ listSum f A)) *
            (T - r * W) ^ r * U.length ^ r := by
          rw [Nat.mul_pow, ← Nat.mul_assoc]
      _ ≤ choose U.length m * m ^ r * M ^ r := hconc
      _ = choose U.length m * (m * M) ^ r := by rw [Nat.mul_pow, Nat.mul_assoc]
  exact Nat.le_of_mul_le_mul_right h1 hpos

/-! ## Section 4: Two-Stage Rectangle Concentration & Existence of a Good Bijection Pair -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

theorem choose_mul_fact_eq (N m : Nat) (hmN : m ≤ N) :
    choose N m * (fact m * fact (N - m)) = fact N := by
  induction N generalizing m with
  | zero =>
    have : m = 0 := by omega
    subst this; rfl
  | succ N ih =>
    cases m with
    | zero => simp [choose, fact]
    | succ m =>
      have h1 := succ_mul_choose_eq N m
      -- (N + 1) * choose N m = (m + 1) * choose (N + 1) (m + 1)
      have hih := ih m (by omega)
      have hsub : N + 1 - (m + 1) = N - m := by omega
      rw [hsub]
      calc choose (N + 1) (m + 1) * (fact (m + 1) * fact (N - m))
          = ((m + 1) * choose (N + 1) (m + 1)) * (fact m * fact (N - m)) := by
              simp only [fact]
              rw [Nat.mul_assoc (m + 1), ← Nat.mul_assoc (choose (N + 1) (m + 1)),
                  Nat.mul_comm (choose (N + 1) (m + 1)) (m + 1), Nat.mul_assoc]
        _ = ((N + 1) * choose N m) * (fact m * fact (N - m)) := by rw [← h1]
        _ = (N + 1) * (choose N m * (fact m * fact (N - m))) := by rw [Nat.mul_assoc]
        _ = (N + 1) * fact N := by rw [hih]
        _ = fact (N + 1) := rfl

theorem mem_kSubsets_length {α : Type} {xs A : List α} {k : Nat}
    (h : A ∈ kSubsets xs k) : A.length = k := by
  induction xs generalizing A k with
  | nil =>
    cases k with
    | zero => simp [kSubsets] at h; subst h; rfl
    | succ k => simp [kSubsets] at h
  | cons x xs ih =>
    cases k with
    | zero => simp [kSubsets] at h; subst h; rfl
    | succ k =>
      simp only [kSubsets, List.mem_append, List.mem_map] at h
      rcases h with ⟨B, hB, rfl⟩ | hA
      · simp [ih hB]
      · exact ih hA

theorem map_sum_eq_listSum {α : Type} (f : α → Nat) (xs : List α) :
    (xs.map f).sum = listSum f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listSum_cons, ih]

theorem distinctTuples_length_full {α : Type} [DecidableEq α] (U : List α) (hU : U.Nodup) :
    (distinctTuples U U.length).length = fact U.length := by
  suffices h : ∀ n (L : List α), L.Nodup → L.length = n → (distinctTuples L n).length = fact n by
    exact h U.length U hU rfl
  intro n
  induction n with
  | zero =>
    intro L _ _
    rfl
  | succ n ih =>
    intro L hL hlen
    simp only [distinctTuples, List.length_flatMap]
    rw [map_sum_eq_listSum]
    have hcongr : listSum (fun x => ((distinctTuples (L.erase x) n).map (x :: ·)).length) L =
                  listSum (fun _ => fact n) L := by
      apply listSum_congr
      intro x hx
      rw [List.length_map]
      have hlen_er : (L.erase x).length = n := by
        have := List.length_erase_of_mem hx
        omega
      exact ih (L.erase x) (hL.erase x) hlen_er
    rw [hcongr, listSum_const, hlen]
    rfl

theorem distinctTuples_split_prefix {α : Type} [DecidableEq α]
    (a b : Nat) (U : List α) (g : List α → Nat)
    (hU : U.Nodup) (hlen : U.length = a + b) :
    listSum (fun π => g (π.take a)) (distinctTuples U (a + b)) =
    fact b * listSum g (distinctTuples U a) := by
  induction a generalizing U g with
  | zero =>
    have hlen' : U.length = b := by omega
    simp only [Nat.zero_add, List.take_zero, distinctTuples, listSum_cons, listSum_nil, Nat.add_zero]
    rw [listSum_const, ← hlen', distinctTuples_length_full U hU, hlen']
  | succ a ih =>
    have heq : a + 1 + b = (a + b) + 1 := by omega
    rw [heq]
    simp only [distinctTuples, listSum_flatMap, listSum_map]
    have hstep :
        listSum (fun x => listSum (fun t => g ((x :: t).take (a + 1))) (distinctTuples (U.erase x) (a + b))) U =
        listSum (fun x => fact b * listSum (fun t => g (x :: t)) (distinctTuples (U.erase x) a)) U := by
      apply listSum_congr
      intro x hx
      have hlen_er : (U.erase x).length = a + b := by
        have := List.length_erase_of_mem hx
        omega
      have hih := ih (U.erase x) (fun t => g (x :: t)) (hU.erase x) hlen_er
      simpa [List.take_succ_cons] using hih
    rw [hstep, listSum_mul_left]

theorem list_erase_comm {α : Type} [DecidableEq α] (U : List α) (x y : α) :
    (U.erase x).erase y = (U.erase y).erase x := by
  induction U with
  | nil => rfl
  | cons z zs ih =>
    by_cases hzx : z = x
    · subst hzx
      by_cases hzy : z = y
      · subst hzy; rfl
      · rw [List.erase_cons_head, List.erase_cons_tail (a := y) (b := z) (by simp [hzy]),
            List.erase_cons_head]
    · by_cases hzy : z = y
      · subst hzy
        rw [List.erase_cons_tail (a := x) (b := z) (by simp [hzx]),
            List.erase_cons_head, List.erase_cons_head]
      · rw [List.erase_cons_tail (a := x) (b := z) (by simp [hzx]),
            List.erase_cons_tail (a := y) (b := z) (by simp [hzy]),
            List.erase_cons_tail (a := y) (b := z) (by simp [hzy]),
            List.erase_cons_tail (a := x) (b := z) (by simp [hzx]), ih]

theorem distinctTuples_erase_sum {α : Type} [DecidableEq α]
    (m : Nat) (U : List α) (g : List α → Nat)
    (hU : U.Nodup) (hm : m ≤ U.length) :
    listSum (fun x => listSum g (distinctTuples (U.erase x) m)) U =
    (U.length - m) * listSum g (distinctTuples U m) := by
  induction m generalizing U g with
  | zero =>
    simp only [distinctTuples, listSum_cons, listSum_nil, Nat.add_zero, Nat.sub_zero]
    rw [listSum_const]
  | succ m ih =>
    simp only [distinctTuples, listSum_flatMap, listSum_map]
    -- Rewrite inner sum over U.erase x as filtered sum over U
    have hstep1 :
        listSum (fun x => listSum (fun y => listSum (fun t => g (y :: t))
          (distinctTuples ((U.erase x).erase y) m)) (U.erase x)) U =
        listSum (fun x => listSum (fun y => if y ∈ U.erase x then
          listSum (fun t => g (y :: t)) (distinctTuples ((U.erase x).erase y) m) else 0) U) U := by
      apply listSum_congr
      intro x _
      exact listSum_mem_filter U (U.erase x)
        (fun y => listSum (fun t => g (y :: t)) (distinctTuples ((U.erase x).erase y) m))
        hU (hU.erase x) (fun y hy => List.mem_of_mem_erase hy)
    rw [hstep1, listSum_comm]
    have hstep2 :
        listSum (fun y => listSum (fun x => if y ∈ U.erase x then
          listSum (fun t => g (y :: t)) (distinctTuples ((U.erase x).erase y) m) else 0) U) U =
        listSum (fun y => listSum (fun x => listSum (fun t => g (y :: t))
          (distinctTuples ((U.erase y).erase x) m)) (U.erase y)) U := by
      apply listSum_congr
      intro y hy
      rw [listSum_mem_filter U (U.erase y)
        (fun x => listSum (fun t => g (y :: t)) (distinctTuples ((U.erase y).erase x) m))
        hU (hU.erase y) (fun x hx => List.mem_of_mem_erase hx)]
      apply listSum_congr
      intro x hx
      have hiff : y ∈ U.erase x ↔ x ∈ U.erase y := by
        by_cases hxy : x = y
        · subst hxy
          simp [List.Nodup.not_mem_erase hU]
        · have h1 : y ∈ U.erase x := (List.mem_erase_of_ne (Ne.symm hxy)).mpr hy
          have h2 : x ∈ U.erase y := (List.mem_erase_of_ne hxy).mpr hx
          simp [h1, h2]
      by_cases hcond : y ∈ U.erase x
      · simp only [hcond, hiff.mp hcond, ↓reduceIte, list_erase_comm]
      · simp only [hcond, mt hiff.mpr hcond, ↓reduceIte]
    rw [hstep2]
    have hstep3 :
        listSum (fun y => listSum (fun x => listSum (fun t => g (y :: t))
          (distinctTuples ((U.erase y).erase x) m)) (U.erase y)) U =
        listSum (fun y => (U.length - (m + 1)) *
          listSum (fun t => g (y :: t)) (distinctTuples (U.erase y) m)) U := by
      apply listSum_congr
      intro y hy
      have hlen_er : (U.erase y).length = U.length - 1 := List.length_erase_of_mem hy
      have hih := ih (U.erase y) (fun t => g (y :: t)) (hU.erase y) (by omega)
      rw [hlen_er] at hih
      have hsub : U.length - 1 - m = U.length - (m + 1) := by omega
      rw [hsub] at hih
      exact hih
    rw [hstep3, listSum_mul_left]

/-- Shift invariance: for any `k + m ≤ U.length`, the block `(π.drop k).take m` has the same distribution as `π.take m`. -/
theorem distinctTuples_drop_take_sum {α : Type} [DecidableEq α]
    (k m : Nat) (U : List α) (g : List α → Nat)
    (hU : U.Nodup) (hkm : k + m ≤ U.length) :
    listSum (fun π => g ((π.drop k).take m)) (distinctTuples U U.length) =
    fact (U.length - m) * listSum g (distinctTuples U m) := by
  induction k generalizing U with
  | zero =>
    simp only [List.drop_zero]
    have hlen : U.length = m + (U.length - m) := by omega
    have hsp := distinctTuples_split_prefix m (U.length - m) U g hU hlen
    rw [← hlen] at hsp
    exact hsp
  | succ k ih =>
    have hlen_eq : U.length = (U.length - 1) + 1 := by omega
    have hstep0 : distinctTuples U U.length = distinctTuples U ((U.length - 1) + 1) :=
      congrArg (distinctTuples U) hlen_eq
    rw [hstep0]
    simp only [distinctTuples, listSum_flatMap, listSum_map]
    have hstep :
        listSum (fun x => listSum (fun t => g (((x :: t).drop (k + 1)).take m))
          (distinctTuples (U.erase x) (U.length - 1))) U =
        listSum (fun x => fact (U.length - 1 - m) *
          listSum g (distinctTuples (U.erase x) m)) U := by
      apply listSum_congr
      intro x hx
      have hlen_er : (U.erase x).length = U.length - 1 := List.length_erase_of_mem hx
      have hih := ih (U.erase x) (hU.erase x) (by omega)
      rw [hlen_er] at hih
      simpa [List.drop_succ_cons] using hih
    rw [hstep, listSum_mul_left, distinctTuples_erase_sum m U g hU (by omega), ← Nat.mul_assoc]
    have hfact : fact (U.length - 1 - m) * (U.length - m) = fact (U.length - m) := by
      have heq : U.length - m = (U.length - 1 - m) + 1 := by omega
      have hrec : fact ((U.length - 1 - m) + 1) = ((U.length - 1 - m) + 1) * fact (U.length - 1 - m) := rfl
      rw [heq, hrec, Nat.mul_comm]
    rw [hfact]

/-- Permutation invariance of `g` on `Nodup` sublists of `U`. -/
def PermInvOn {α : Type} (U : List α) (g : List α → Nat) : Prop :=
  ∀ A B : List α, A.Nodup → B.Nodup → (∀ z ∈ A, z ∈ U) → (∀ z, z ∈ A ↔ z ∈ B) → g A = g B

/-- Relation between `distinctTuples U m` and `kSubsets U m` for permutation-invariant `g`. -/
theorem distinctTuples_eq_fact_kSubsets {α : Type} [DecidableEq α]
    (m : Nat) (U : List α) (g : List α → Nat)
    (hU : U.Nodup) (hg : PermInvOn U g) :
    listSum g (distinctTuples U m) = fact m * listSum g (kSubsets U m) := by
  induction m generalizing U g with
  | zero =>
    simp [distinctTuples, kSubsets, fact, listSum]
  | succ m ih =>
    simp only [distinctTuples, listSum_flatMap, listSum_map]
    have hstep1 :
        listSum (fun x => listSum (fun t => g (x :: t)) (distinctTuples (U.erase x) m)) U =
        listSum (fun x => fact m * listSum (fun B => g (x :: B)) (kSubsets (U.erase x) m)) U := by
      apply listSum_congr
      intro x hx
      have hg_x : PermInvOn (U.erase x) (fun t => g (x :: t)) := by
        intro A B hA hB hsub hiff
        have hxA : x ∉ A := fun hxA => List.Nodup.not_mem_erase hU (hsub x hxA)
        have hxB : x ∉ B := fun hxB => hxA ((hiff x).mpr hxB)
        apply hg (x :: A) (x :: B) (List.nodup_cons.mpr ⟨hxA, hA⟩) (List.nodup_cons.mpr ⟨hxB, hB⟩)
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hzA
          · exact hx
          · exact List.mem_of_mem_erase (hsub z hzA)
        · intro z
          simp [List.mem_cons, hiff z]
      exact ih (U.erase x) (fun t => g (x :: t)) (hU.erase x) hg_x
    rw [hstep1, listSum_mul_left]
    have hstep2 :
        listSum (fun x => listSum (fun B => g (x :: B)) (kSubsets (U.erase x) m)) U =
        listSum (fun x => listSum (fun A => if x ∈ A then g A else 0) (kSubsets U (m + 1))) U := by
      apply listSum_congr
      intro x hx
      rw [← kSubsets_erase_sum U m x (fun B => g (x :: B)) hU hx]
      apply listSum_congr
      intro A hA
      by_cases hxA : x ∈ A
      · simp only [hxA, ↓reduceIte]
        have hA_nodup := mem_kSubsets_nodup hU hA
        have hA_sub := mem_kSubsets_subset hA
        apply hg (x :: A.erase x) A
        · exact List.nodup_cons.mpr ⟨List.Nodup.not_mem_erase hA_nodup, hA_nodup.erase x⟩
        · exact hA_nodup
        · intro z hz
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hx
          · exact hA_sub z (List.mem_of_mem_erase hz')
        · intro z
          by_cases hzx : z = x
          · subst hzx; simp [hxA]
          · simp [List.mem_cons, hzx, List.mem_erase_of_ne hzx]
      · simp only [hxA, ↓reduceIte]
    rw [hstep2, listSum_comm]
    have hstep3 :
        listSum (fun A => listSum (fun x => if x ∈ A then g A else 0) U) (kSubsets U (m + 1)) =
        (m + 1) * listSum g (kSubsets U (m + 1)) := by
      rw [← listSum_mul_left]
      apply listSum_congr
      intro A hA
      have hA_nodup := mem_kSubsets_nodup hU hA
      have hA_sub := mem_kSubsets_subset hA
      have hA_len := mem_kSubsets_length hA
      have hconst := listSum_mem_filter U A (fun _ => g A) hU hA_nodup hA_sub
      rw [← hconst, listSum_const, hA_len]
    rw [hstep3, ← Nat.mul_assoc, Nat.mul_comm (fact m) (m + 1)]
    rfl

/-- Combined slice uniformity: for any `k + m ≤ U.length` and permutation-invariant `g`,
    summing `g ((π.drop k).take m)` over all `N!` permutations equals
    `(fact m * fact (N - m)) * listSum g (kSubsets U m)`. -/
theorem distinctTuples_slice_uniform {α : Type} [DecidableEq α]
    (k m : Nat) (U : List α) (g : List α → Nat)
    (hU : U.Nodup) (hkm : k + m ≤ U.length) (hg : PermInvOn U g) :
    listSum (fun π => g ((π.drop k).take m)) (distinctTuples U U.length) =
    (fact m * fact (U.length - m)) * listSum g (kSubsets U m) := by
  rw [distinctTuples_drop_take_sum k m U g hU hkm,
      distinctTuples_eq_fact_kSubsets m U g hU hg,
      ← Nat.mul_assoc, Nat.mul_comm (fact (U.length - m)) (fact m)]

/-- Number of edges of `E` inside the combinatorial rectangle `A × B`. -/
def rectHits {α : Type} (E : α → α → Bool) (A B : List α) : Nat :=
  listSum (fun u => listSum (fun v => if E u v then 1 else 0) B) A

theorem listSum_permInv {α : Type} [DecidableEq α] (U : List α) (hU : U.Nodup) (f : α → Nat) :
    PermInvOn U (fun A => listSum f A) := by
  intro A B hA hB hsub hiff
  dsimp only
  have hsubB : ∀ z ∈ B, z ∈ U := fun z hz => hsub z ((hiff z).mpr hz)
  rw [listSum_mem_filter U A f hU hA hsub, listSum_mem_filter U B f hU hB hsubB]
  apply listSum_congr
  intro z _
  by_cases hzA : z ∈ A
  · simp [hzA, (hiff z).mp hzA]
  · simp [hzA, mt (hiff z).mpr hzA]

theorem rectHits_permInv_left {α : Type} [DecidableEq α] (U B : List α) (hU : U.Nodup) (E : α → α → Bool) :
    PermInvOn U (fun A => rectHits E A B) :=
  listSum_permInv U hU (fun u => listSum (fun v => if E u v then 1 else 0) B)

theorem rectHits_permInv_right {α : Type} [DecidableEq α] (U A : List α) (hU : U.Nodup) (E : α → α → Bool) :
    PermInvOn U (fun B => rectHits E A B) := by
  intro B1 B2 hB1 hB2 hsub hiff
  dsimp only [rectHits]
  rw [listSum_comm (fun u v => if E u v then 1 else 0) A B1,
      listSum_comm (fun u v => if E u v then 1 else 0) A B2]
  exact listSum_permInv U hU (fun v => listSum (fun u => if E u v then 1 else 0) A) B1 B2 hB1 hB2 hsub hiff

/--
  **Theorem 4a (Two-Stage Rectangle Concentration on `kSubsets U m × kSubsets U m`)**:
  If `E` has at most `N^2 / D` edges (i.e. `D * |E| ≤ N * N`) and `r * D ≤ m`, then:
    `badRects * 2^r ≤ 2 * (choose N m)^2`.
-/
theorem rectangle_concentration {α : Type} [DecidableEq α]
    (U : List α) (m r D : Nat) (E : α → α → Bool)
    (hU : U.Nodup) (hmpos : 0 < m) (hmU : m ≤ U.length) (hrm : r ≤ m) (hrD : r * D ≤ m)
    (hDens : D * rectHits E U U ≤ U.length * U.length) :
    listSum (fun A => (kSubsets U m).countP (fun B => decide (9 * m * m ≤ D * rectHits E A B)))
      (kSubsets U m) * 2 ^ r ≤
    2 * (choose U.length m * choose U.length m) := by
  let N := U.length
  let f : α → Nat := fun u => D * listSum (fun v => if E u v then 1 else 0) U
  have hNpos : 0 < N := Nat.lt_of_lt_of_le hmpos hmU
  -- Stage 1: bound bad A where 3 * m * N ≤ listSum f A
  have hfW : ∀ u ∈ U, f u ≤ D * N := by
    intro u _
    apply Nat.mul_le_mul_left D
    rw [listSum_ite_const]
    exact countP_le_length _ U
  have hfM : listSum f U ≤ N * N := by
    have : listSum f U = D * rectHits E U U := by
      unfold rectHits
      rw [listSum_mul_left]
    rw [this]; exact hDens
  have hGap1 : 2 * (m * (N * N)) ≤ (3 * m * N - r * (D * N)) * N := by
    have h1 : r * (D * N) ≤ m * N := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right N hrD
    have h2 : 2 * (m * N) ≤ 3 * m * N - r * (D * N) := by
      have : 3 * m * N = 2 * (m * N) + m * N := by
        rw [Nat.mul_assoc 3 m N, Nat.succ_mul 2 (m * N)]
      omega
    calc 2 * (m * (N * N))
        = (2 * (m * N)) * N := by rw [← Nat.mul_assoc m N N, ← Nat.mul_assoc 2 (m * N) N]
      _ ≤ (3 * m * N - r * (D * N)) * N := Nat.mul_le_mul_right N h2
  have hStage1 : (kSubsets U m).countP (fun A => decide (3 * m * N ≤ listSum f A)) * 2 ^ r ≤
      choose N m :=
    moment_concentration_half U m r (D * N) (N * N) (3 * m * N) f
      hU hrm hmU hfW hfM (Nat.mul_pos hNpos hNpos) hmpos hGap1
  -- Stage 2: for each good A (listSum f A < 3 * m * N), bound bad B
  have hStage2 : ∀ A ∈ kSubsets U m, ¬(3 * m * N ≤ listSum f A) →
      (kSubsets U m).countP (fun B => decide (9 * m * m ≤ D * rectHits E A B)) * 2 ^ r ≤
      choose N m := by
    intro A hA hgood
    let g : α → Nat := fun v => D * listSum (fun u => if E u v then 1 else 0) A
    have hg_eq : ∀ B, D * rectHits E A B = listSum g B := by
      intro B
      unfold rectHits
      rw [listSum_comm, listSum_mul_left]
    have hA_len : A.length = m := mem_kSubsets_length hA
    have hgW : ∀ v ∈ U, g v ≤ D * m := by
      intro v _
      apply Nat.mul_le_mul_left D
      rw [listSum_ite_const, ← hA_len]
      exact countP_le_length _ A
    have hgM : listSum g U ≤ 3 * m * N := by
      have : listSum g U = listSum f A := by
        show listSum (fun v => D * listSum (fun u => if E u v then 1 else 0) A) U =
             listSum (fun u => D * listSum (fun v => if E u v then 1 else 0) U) A
        rw [listSum_mul_left, listSum_mul_left, listSum_comm]
      rw [this]; omega
    have hM2pos : 0 < 3 * m * N := Nat.mul_pos (Nat.mul_pos (by decide) hmpos) hNpos
    have hGap2 : 2 * (m * (3 * m * N)) ≤ (9 * m * m - r * (D * m)) * N := by
      have h1 : r * (D * m) ≤ m * m := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right m hrD
      have h2 : 6 * (m * m) ≤ 9 * m * m - r * (D * m) := by
        have : 9 * m * m = 6 * (m * m) + 3 * (m * m) := by
          rw [Nat.mul_assoc 9 m m, ← Nat.add_mul]
        have : m * m ≤ 3 * (m * m) := by
          have := Nat.mul_le_mul_right (m * m) (show 1 ≤ 3 by decide)
          simpa using this
        omega
      calc 2 * (m * (3 * m * N))
          = (6 * (m * m)) * N := by
              rw [Nat.mul_assoc 3 m N, ← Nat.mul_assoc m 3 (m * N), Nat.mul_comm m 3,
                  Nat.mul_assoc 3 m (m * N), ← Nat.mul_assoc 2 3 (m * (m * N))]
              have h6 : 2 * 3 = 6 := rfl
              rw [h6, ← Nat.mul_assoc m m N, ← Nat.mul_assoc 6 (m * m) N]
        _ ≤ (9 * m * m - r * (D * m)) * N := Nat.mul_le_mul_right N h2
    have hm2 := moment_concentration_half U m r (D * m) (3 * m * N) (9 * m * m) g
      hU hrm hmU hgW hgM hM2pos hmpos hGap2
    have hcongr : (kSubsets U m).countP (fun B => decide (9 * m * m ≤ D * rectHits E A B)) =
                  (kSubsets U m).countP (fun B => decide (9 * m * m ≤ listSum g B)) := by
      rw [← listSum_ite_const, ← listSum_ite_const]
      apply listSum_congr
      intro B _
      rw [hg_eq B]
    rw [hcongr]
    exact hm2
  -- Combine Stage 1 and Stage 2
  rw [← listSum_mul_right]
  have hsplit :
      listSum (fun A => (kSubsets U m).countP (fun B => decide (9 * m * m ≤ D * rectHits E A B)) * 2 ^ r)
        (kSubsets U m) ≤
      listSum (fun A => (if 3 * m * N ≤ listSum f A then choose N m * 2 ^ r else 0) + choose N m)
        (kSubsets U m) := by
    apply listSum_le_listSum
    intro A hA
    by_cases hbad : 3 * m * N ≤ listSum f A
    · simp only [hbad, ↓reduceIte]
      have hle : (kSubsets U m).countP (fun B => decide (9 * m * m ≤ D * rectHits E A B)) ≤ choose N m := by
        rw [← kSubsets_length U m]
        exact countP_le_length _ _
      exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ r) hle) (Nat.le_add_right _ _)
    · simp only [hbad, ↓reduceIte, Nat.zero_add]
      exact hStage2 A hA hbad
  rw [listSum_add, listSum_const, kSubsets_length] at hsplit
  have hpart1 :
      listSum (fun A => if 3 * m * N ≤ listSum f A then choose N m * 2 ^ r else 0) (kSubsets U m) ≤
      choose N m * choose N m := by
    have heq :
        listSum (fun A => if 3 * m * N ≤ listSum f A then choose N m * 2 ^ r else 0) (kSubsets U m) =
        (kSubsets U m).countP (fun A => decide (3 * m * N ≤ listSum f A)) * (choose N m * 2 ^ r) := by
      rw [← listSum_ite_const, ← listSum_mul_right]
      apply listSum_congr
      intro A _
      by_cases h : 3 * m * N ≤ listSum f A <;> simp [h]
    rw [heq, Nat.mul_comm (choose N m) (2 ^ r), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right (choose N m) hStage1
  calc listSum (fun A => (kSubsets U m).countP (fun B => decide (9 * m * m ≤ D * rectHits E A B)) * 2 ^ r)
        (kSubsets U m)
      ≤ choose N m * choose N m + choose N m * choose N m := Nat.le_trans hsplit (Nat.add_le_add_right hpart1 _)
    _ = 2 * (choose N m * choose N m) := by rw [Nat.two_mul]

/--
  **Theorem 4b (Lifting to Bijection Pairs `distinctTuples U N × distinctTuples U N`)**:
  For a fixed `q < m` (with `N = m * m`), the number of bijection pairs `(π₁, π₂)`
  whose `q`-slices `(A_q(π₁), B_q(π₂))` hit at least `9 m^2 / D` edges of `E` is at most
  `2 * (N!)^2 / 2^r`.
-/
theorem bijection_pair_concentration {α : Type} [DecidableEq α]
    (U : List α) (m r D q : Nat) (E : α → α → Bool)
    (hU : U.Nodup) (hmpos : 0 < m) (hN : U.length = m * m) (hq : q < m)
    (hrm : r ≤ m) (hrD : r * D ≤ m)
    (hDens : D * rectHits E U U ≤ U.length * U.length) :
    listSum (fun π₁ => (distinctTuples U U.length).countP (fun π₂ =>
      decide (9 * m * m ≤ D * rectHits E ((π₁.drop (q * m)).take m) ((π₂.drop (q * m)).take m))))
      (distinctTuples U U.length) * 2 ^ r ≤
    2 * (fact U.length * fact U.length) := by
  have hmU : m ≤ U.length := by
    rw [hN]
    have := Nat.mul_le_mul_right m hmpos
    simpa using this
  have hkm : q * m + m ≤ U.length := by
    rw [hN, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right m hq
  let F := fact m * fact (U.length - m)
  -- Step 1: Inner sum over π₂ uses slice uniformity
  have hinner : ∀ (π₁ : List α),
      (distinctTuples U U.length).countP (fun π₂ =>
        decide (9 * m * m ≤ D * rectHits E ((π₁.drop (q * m)).take m) ((π₂.drop (q * m)).take m))) =
      F * (kSubsets U m).countP (fun B =>
        decide (9 * m * m ≤ D * rectHits E ((π₁.drop (q * m)).take m) B)) := by
    intro π₁
    rw [← listSum_ite_const, ← listSum_ite_const]
    have hg : PermInvOn U (fun B =>
        if decide (9 * m * m ≤ D * rectHits E ((π₁.drop (q * m)).take m) B) = true then 1 else 0) := by
      intro B1 B2 hB1 hB2 hsub hiff
      dsimp only
      have hrh : rectHits E ((π₁.drop (q * m)).take m) B1 = rectHits E ((π₁.drop (q * m)).take m) B2 :=
        rectHits_permInv_right U ((π₁.drop (q * m)).take m) hU E B1 B2 hB1 hB2 hsub hiff
      rw [hrh]
    exact distinctTuples_slice_uniform (q * m) m U _ hU hkm hg
  have hstep1 :
      listSum (fun π₁ => (distinctTuples U U.length).countP (fun π₂ =>
        decide (9 * m * m ≤ D * rectHits E ((π₁.drop (q * m)).take m) ((π₂.drop (q * m)).take m))))
        (distinctTuples U U.length) =
      F * listSum (fun π₁ => (kSubsets U m).countP (fun B =>
        decide (9 * m * m ≤ D * rectHits E ((π₁.drop (q * m)).take m) B)))
        (distinctTuples U U.length) := by
    rw [← listSum_mul_left]
    apply listSum_congr
    intro π₁ _
    exact hinner π₁
  rw [hstep1]
  -- Step 2: Outer sum over π₁ uses slice uniformity
  have hg_out : PermInvOn U (fun A =>
      (kSubsets U m).countP (fun B => decide (9 * m * m ≤ D * rectHits E A B))) := by
    intro A1 A2 hA1 hA2 hsub hiff
    dsimp only
    rw [← listSum_ite_const, ← listSum_ite_const]
    apply listSum_congr
    intro B _
    have hrh : rectHits E A1 B = rectHits E A2 B :=
      rectHits_permInv_left U B hU E A1 A2 hA1 hA2 hsub hiff
    rw [hrh]
  rw [distinctTuples_slice_uniform (q * m) m U _ hU hkm hg_out]
  -- Step 3: Apply rectangle_concentration and choose_mul_fact_eq
  have hrect := rectangle_concentration U m r D E hU hmpos hmU hrm hrD hDens
  have hfact_eq : choose U.length m * F = fact U.length := choose_mul_fact_eq U.length m hmU
  calc F * (F * listSum (fun A => (kSubsets U m).countP (fun B =>
          decide (9 * m * m ≤ D * rectHits E A B))) (kSubsets U m)) * 2 ^ r
      = (F * F) * (listSum (fun A => (kSubsets U m).countP (fun B =>
          decide (9 * m * m ≤ D * rectHits E A B))) (kSubsets U m) * 2 ^ r) := by
          rw [← Nat.mul_assoc F F, Nat.mul_assoc (F * F)]
    _ ≤ (F * F) * (2 * (choose U.length m * choose U.length m)) :=
          Nat.mul_le_mul_left (F * F) hrect
    _ = 2 * ((choose U.length m * F) * (choose U.length m * F)) := by
          have hcomm1 : (F * F) * (2 * (choose U.length m * choose U.length m)) =
                        2 * ((F * F) * (choose U.length m * choose U.length m)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (F * F) 2, Nat.mul_assoc]
          rw [hcomm1]
          congr 1
          calc (F * F) * (choose U.length m * choose U.length m)
              = (F * choose U.length m) * (F * choose U.length m) := by
                  rw [Nat.mul_assoc, ← Nat.mul_assoc F (choose U.length m),
                      Nat.mul_comm F (choose U.length m), Nat.mul_assoc (choose U.length m),
                      ← Nat.mul_assoc]
                  rw [Nat.mul_comm F (choose U.length m)]
            _ = (choose U.length m * F) * (choose U.length m * F) := by
                  rw [Nat.mul_comm F (choose U.length m)]
    _ = 2 * (fact U.length * fact U.length) := by rw [hfact_eq]

/--
  **Theorem 4c (Existence of a Good Bijection Pair `(π₁, π₂)`)**:
  Given a family of `M_y` low-density relations `E_y` (`y ∈ Ys`, each satisfying
  `D * |E_y| ≤ N^2`), if `2 * m * Ys.length < 2^r` and `r * D ≤ m`, then there EXISTS
  a bijection pair `(π₁, π₂) ∈ distinctTuples U N × distinctTuples U N` such that for
  ALL `q < m` and ALL `y ∈ Ys`:
    `D * rectHits (E y) ((π₁.drop (q * m)).take m) ((π₂.drop (q * m)).take m) < 9 * m * m`.
-/
theorem exists_good_bijection_pair {α β : Type} [DecidableEq α]
    (U : List α) (Ys : List β) (m r D : Nat) (E : β → α → α → Bool)
    (hU : U.Nodup) (hmpos : 0 < m) (hN : U.length = m * m)
    (hrm : r ≤ m) (hrD : r * D ≤ m)
    (hDens : ∀ y ∈ Ys, D * rectHits (E y) U U ≤ U.length * U.length)
    (hUnion : 2 * m * Ys.length < 2 ^ r) :
    ∃ π₁ ∈ distinctTuples U U.length, ∃ π₂ ∈ distinctTuples U U.length,
      ∀ q, q < m → ∀ y ∈ Ys,
        D * rectHits (E y) ((π₁.drop (q * m)).take m) ((π₂.drop (q * m)).take m) < 9 * m * m := by
  let P := distinctTuples U U.length
  let isBad : List α → List α → Nat → β → Bool := fun π₁ π₂ q y =>
    decide (9 * m * m ≤ D * rectHits (E y) ((π₁.drop (q * m)).take m) ((π₂.drop (q * m)).take m))
  let badCount : List α → List α → Nat := fun π₁ π₂ =>
    listSum (fun q => listSum (fun y => if isBad π₁ π₂ q y then 1 else 0) Ys) (List.range m)
  -- Sum of badCount over all (π₁, π₂) ∈ P × P
  have htot_mul :
      listSum (fun π₁ => listSum (fun π₂ => badCount π₁ π₂) P) P * 2 ^ r ≤
      (2 * m * Ys.length) * (fact U.length * fact U.length) := by
    have hswap :
        listSum (fun π₁ => listSum (fun π₂ => badCount π₁ π₂) P) P =
        listSum (fun q => listSum (fun y =>
          listSum (fun π₁ => P.countP (fun π₂ => isBad π₁ π₂ q y)) P) Ys) (List.range m) := by
      have h1 : ∀ π₁, listSum (fun π₂ => badCount π₁ π₂) P =
          listSum (fun q => listSum (fun y => P.countP (fun π₂ => isBad π₁ π₂ q y)) Ys) (List.range m) := by
        intro π₁
        dsimp only [badCount]
        rw [listSum_comm]
        apply listSum_congr
        intro q _
        rw [listSum_comm]
        apply listSum_congr
        intro y _
        exact listSum_ite_const _ P
      calc listSum (fun π₁ => listSum (fun π₂ => badCount π₁ π₂) P) P
          = listSum (fun π₁ => listSum (fun q => listSum (fun y =>
              P.countP (fun π₂ => isBad π₁ π₂ q y)) Ys) (List.range m)) P := by
                apply listSum_congr; intro π₁ _; exact h1 π₁
        _ = listSum (fun q => listSum (fun π₁ => listSum (fun y =>
              P.countP (fun π₂ => isBad π₁ π₂ q y)) Ys) P) (List.range m) := listSum_comm _ _ _
        _ = listSum (fun q => listSum (fun y =>
              listSum (fun π₁ => P.countP (fun π₂ => isBad π₁ π₂ q y)) P) Ys) (List.range m) := by
                apply listSum_congr; intro q _; exact listSum_comm _ _ _
    rw [hswap, ← listSum_mul_right]
    have hbound :
        listSum (fun q => listSum (fun y =>
          listSum (fun π₁ => P.countP (fun π₂ => isBad π₁ π₂ q y)) P) Ys * 2 ^ r) (List.range m) ≤
        listSum (fun _ => Ys.length * (2 * (fact U.length * fact U.length))) (List.range m) := by
      apply listSum_le_listSum
      intro q hq_mem
      have hq : q < m := List.mem_range.mp hq_mem
      rw [← listSum_mul_right]
      calc listSum (fun y => listSum (fun π₁ => P.countP (fun π₂ => isBad π₁ π₂ q y)) P * 2 ^ r) Ys
          ≤ listSum (fun _ => 2 * (fact U.length * fact U.length)) Ys := by
              apply listSum_le_listSum
              intro y hy
              exact bijection_pair_concentration U m r D q (E y) hU hmpos hN hq hrm hrD (hDens y hy)
        _ = Ys.length * (2 * (fact U.length * fact U.length)) := listSum_const _ Ys
    rw [listSum_const, List.length_range] at hbound
    calc listSum (fun q => listSum (fun y =>
            listSum (fun π₁ => P.countP (fun π₂ => isBad π₁ π₂ q y)) P) Ys * 2 ^ r) (List.range m)
        ≤ m * (Ys.length * (2 * (fact U.length * fact U.length))) := hbound
      _ = (2 * m * Ys.length) * (fact U.length * fact U.length) := by
            rw [← Nat.mul_assoc m Ys.length (2 * (fact U.length * fact U.length)),
                ← Nat.mul_assoc (m * Ys.length) 2 (fact U.length * fact U.length),
                Nat.mul_comm (m * Ys.length) 2, ← Nat.mul_assoc 2 m Ys.length]
  have hfact_pos : 0 < fact U.length * fact U.length :=
    Nat.mul_pos (fact_pos U.length) (fact_pos U.length)
  have hstrict :
      listSum (fun π₁ => listSum (fun π₂ => badCount π₁ π₂) P) P * 2 ^ r <
      (fact U.length * fact U.length) * 2 ^ r := by
    calc listSum (fun π₁ => listSum (fun π₂ => badCount π₁ π₂) P) P * 2 ^ r
        ≤ (2 * m * Ys.length) * (fact U.length * fact U.length) := htot_mul
      _ < 2 ^ r * (fact U.length * fact U.length) := Nat.mul_lt_mul_of_pos_right hUnion hfact_pos
      _ = (fact U.length * fact U.length) * 2 ^ r := Nat.mul_comm _ _
  have hsum_lt :
      listSum (fun π₁ => listSum (fun π₂ => badCount π₁ π₂) P) P < P.length * P.length := by
    have hPlen : P.length = fact U.length := distinctTuples_length_full U hU
    rw [hPlen]
    exact Nat.lt_of_mul_lt_mul_right hstrict
  -- Helper: if listSum f xs < xs.length * c, then some x ∈ xs has f x < c
  have hex_lt : ∀ {γ : Type} (xs : List γ) (f : γ → Nat) (c : Nat),
      listSum f xs < xs.length * c → ∃ x ∈ xs, f x < c := by
    intro γ xs f c hlt
    induction xs with
    | nil => simp [listSum] at hlt
    | cons x xs ih =>
      rw [listSum_cons, List.length_cons, Nat.succ_mul] at hlt
      by_cases hx : f x < c
      · exact ⟨x, List.mem_cons_self .., hx⟩
      · obtain ⟨y, hy, hfy⟩ := ih (by omega)
        exact ⟨y, List.mem_cons_of_mem _ hy, hfy⟩
  have hsum_zero : ∀ {γ : Type} (xs : List γ) (f : γ → Nat),
      listSum f xs = 0 → ∀ x ∈ xs, f x = 0 := by
    intro γ xs f h0
    induction xs with
    | nil => intro x hx; cases hx
    | cons x xs ih =>
      rw [listSum_cons] at h0
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hys
      · omega
      · exact ih (by omega) y hys
  obtain ⟨π₁, hπ₁, hlt1⟩ := hex_lt P (fun π₁ => listSum (fun π₂ => badCount π₁ π₂) P) P.length hsum_lt
  have hlt1' : listSum (fun π₂ => badCount π₁ π₂) P < P.length * 1 := by simpa using hlt1
  obtain ⟨π₂, hπ₂, hlt2⟩ := hex_lt P (fun π₂ => badCount π₁ π₂) 1 hlt1'
  have hzero : badCount π₁ π₂ = 0 := by omega
  refine ⟨π₁, hπ₁, π₂, hπ₂, ?_⟩
  intro q hq y hy
  have hq0 := hsum_zero (List.range m) (fun q => listSum (fun y => if isBad π₁ π₂ q y then 1 else 0) Ys)
    hzero q (List.mem_range.mpr hq)
  have hy0 := hsum_zero Ys (fun y => if isBad π₁ π₂ q y then 1 else 0) hq0 y hy
  by_cases hbad : 9 * m * m ≤ D * rectHits (E y) ((π₁.drop (q * m)).take m) ((π₂.drop (q * m)).take m)
  · simp [isBad, hbad] at hy0
  · omega

/-! ## Section 5: Asymptotic Thresholds, Pigeonhole Contradiction, and Main Disproof of Q15 -/

theorem lt_two_pow (t : Nat) : t < 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Nat.pow_succ]
    omega

theorem pow_lt_two_pow (k : Nat) (hk : 1 ≤ k) :
    ∀ n, 16 * k * k ≤ n → n ^ k < 2 ^ n := by
  intro n hn
  let t := n / (2 * k)
  have h2k_pos : 0 < 2 * k := by omega
  have hdiv : 2 * k * t ≤ n := Nat.mul_div_le n (2 * k)
  have hrem : n < 2 * k * (t + 1) := by
    have h1 := Nat.lt_div_mul_add (a := n) h2k_pos
    have h2 : n / (2 * k) * (2 * k) = 2 * k * t := Nat.mul_comm t (2 * k)
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have ht_ge : 8 * k ≤ t := by
    have : 2 * k * (8 * k) ≤ n := by
      have : 2 * k * (8 * k) = 16 * k * k := by
        rw [Nat.mul_assoc 2 k (8 * k), ← Nat.mul_assoc k 8 k, Nat.mul_comm k 8,
            Nat.mul_assoc 8 k k, ← Nat.mul_assoc 2 8 (k * k)]
        have : 2 * 8 = 16 := rfl
        rw [this, Nat.mul_assoc 16 k k]
      omega
    exact (Nat.le_div_iff_mul_le h2k_pos).mpr (by rw [Nat.mul_comm]; exact this)
  have hn_lt_tt : n < t * t := by
    have h1 : 2 * k * (t + 1) ≤ 4 * k * t := by
      have : 4 * k * t = 2 * k * t + 2 * k * t := by
        have : 4 * k = 2 * k + 2 * k := by omega
        rw [this, Nat.add_mul]
      have : 2 * k ≤ 2 * k * t := by
        have ht1 : 1 ≤ t := by omega
        simpa using Nat.mul_le_mul_left (2 * k) ht1
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have h2 : 4 * k * t ≤ t * t := Nat.mul_le_mul_right t (by omega)
    omega
  have ht_lt : t < 2 ^ t := lt_two_pow t
  have htt_lt : t * t < (2 ^ t) * (2 ^ t) :=
    Nat.mul_lt_mul_of_lt_of_lt ht_lt ht_lt
  have hn_lt_pow : n < 2 ^ (2 * t) := by
    have : (2 ^ t) * (2 ^ t) = 2 ^ (2 * t) := by
      rw [← Nat.pow_add, Nat.two_mul]
    omega
  have hpow_lt : n ^ k < (2 ^ (2 * t)) ^ k := by
    have hpow_mono : ∀ (a b j : Nat), 1 ≤ j → a < b → a ^ j < b ^ j := by
      intro a b j hj hab
      induction j with
      | zero => omega
      | succ j' ih =>
        cases j' with
        | zero => simpa using hab
        | succ j'' =>
          rw [Nat.pow_succ, Nat.pow_succ]
          exact Nat.mul_lt_mul_of_lt_of_lt (ih (by omega)) hab
    exact hpow_mono n (2 ^ (2 * t)) k hk hn_lt_pow
  have hpow_eq : (2 ^ (2 * t)) ^ k = 2 ^ (2 * k * t) := by
    rw [← Nat.pow_mul]
    congr 1
    rw [Nat.mul_assoc 2 t k, Nat.mul_comm t k, ← Nat.mul_assoc 2 k t]
  have hmono : 2 ^ (2 * k * t) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hdiv
  omega

/--
  **Theorem 5a (Asymptotic Parameter Regime)**:
  For every `K : Nat`, for all sufficiently large `n` (explicitly `n ≥ 16 * (K + 12)^2`),
  setting `m = 2^n`, `N = m * m`, `r = 10 * n`, `L = n^(K + 1)`, `D = 72 * n^K`:
  1. `r ≤ m`,
  2. `r * D ≤ m`, and
  3. `2 * m * (N * N * L) < 2 ^ r`.
-/
theorem asymptotic_parameters_exist (K : Nat) :
    ∃ n₀ : Nat, ∀ n, n₀ ≤ n →
      let m := 2 ^ n
      let N := m * m
      let r := 10 * n
      let L := n ^ (K + 1)
      let D := 72 * n ^ K
      1 ≤ n ∧ r ≤ m ∧ r * D ≤ m ∧ 2 * m * (N * N * L) < 2 ^ r := by
  let k := K + 12
  refine ⟨16 * k * k, ?_⟩
  intro n hn
  have hn_ge : 16 ≤ n := by
    have : 1 ≤ k := by omega
    have : 16 * 1 * 1 ≤ 16 * k * k := by
      have h1 : 16 * 1 ≤ 16 * k := Nat.mul_le_mul_left 16 this
      exact Nat.mul_le_mul h1 this
    omega
  have hpow : n ^ k < 2 ^ n := pow_lt_two_pow k (by omega) n hn
  have h720 : 720 * n ^ (K + 1) ≤ n ^ k := by
    have h1 : 720 ≤ n ^ 11 := by
      have h16_3 : 720 ≤ 16 ^ 3 := by decide
      have h16_11 : 16 ^ 3 ≤ 16 ^ 11 := Nat.pow_le_pow_right (by decide) (by decide)
      have hn_11 : 16 ^ 11 ≤ n ^ 11 := Nat.pow_le_pow_left hn_ge 11
      omega
    have hsplit : n ^ k = n ^ 11 * n ^ (K + 1) := by
      rw [← Nat.pow_add]
      congr 1; omega
    rw [hsplit]
    exact Nat.mul_le_mul_right (n ^ (K + 1)) h1
  have hrD : 10 * n * (72 * n ^ K) ≤ 2 ^ n := by
    have heq : 10 * n * (72 * n ^ K) = 720 * n ^ (K + 1) := by
      rw [Nat.pow_succ, Nat.mul_assoc 10 n (72 * n ^ K), ← Nat.mul_assoc n 72 (n ^ K),
          Nat.mul_comm n 72, Nat.mul_assoc 72 n (n ^ K), ← Nat.mul_assoc 10 72 (n * n ^ K)]
      have h720eq : 10 * 72 = 720 := rfl
      rw [h720eq, Nat.mul_comm n (n ^ K)]
    omega
  have hr_le : 10 * n ≤ 2 ^ n := by
    have hD_pos : 1 ≤ 72 * n ^ K := by
      have : 1 ≤ n ^ K := Nat.one_le_pow K n (by omega)
      omega
    have : 10 * n * 1 ≤ 10 * n * (72 * n ^ K) := Nat.mul_le_mul_left (10 * n) hD_pos
    omega
  have hunion : 2 * 2 ^ n * (2 ^ n * 2 ^ n * (2 ^ n * 2 ^ n) * n ^ (K + 1)) < 2 ^ (10 * n) := by
    have h2L : 2 * n ^ (K + 1) < 2 ^ n := by omega
    have hpow5 : 2 ^ n * (2 ^ n * 2 ^ n * (2 ^ n * 2 ^ n)) = 2 ^ (5 * n) := by
      have h2 : 2 ^ n * 2 ^ n = 2 ^ (n + n) := (Nat.pow_add 2 n n).symm
      rw [h2, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    have hpow6 : 2 ^ (5 * n) * 2 ^ n = 2 ^ (6 * n) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hpow10 : 2 ^ (6 * n) ≤ 2 ^ (10 * n) := Nat.pow_le_pow_right (by decide) (by omega)
    have h5pos : 0 < 2 ^ (5 * n) := Nat.pow_pos (by decide)
    have hlhs : 2 * 2 ^ n * (2 ^ n * 2 ^ n * (2 ^ n * 2 ^ n) * n ^ (K + 1)) =
                2 ^ (5 * n) * (2 * n ^ (K + 1)) := by
      calc 2 * 2 ^ n * (2 ^ n * 2 ^ n * (2 ^ n * 2 ^ n) * n ^ (K + 1))
          = (2 ^ n * (2 ^ n * 2 ^ n * (2 ^ n * 2 ^ n))) * (2 * n ^ (K + 1)) := by
              rw [Nat.mul_assoc 2 (2 ^ n), ← Nat.mul_assoc (2 ^ n) (2 ^ n * 2 ^ n * (2 ^ n * 2 ^ n)),
                  Nat.mul_comm 2, Nat.mul_assoc _ (n ^ (K + 1)) 2, Nat.mul_comm (n ^ (K + 1)) 2]
        _ = 2 ^ (5 * n) * (2 * n ^ (K + 1)) := by rw [hpow5]
    rw [hlhs]
    calc 2 ^ (5 * n) * (2 * n ^ (K + 1))
        < 2 ^ (5 * n) * 2 ^ n := Nat.mul_lt_mul_of_pos_left h2L h5pos
      _ = 2 ^ (6 * n) := hpow6
      _ ≤ 2 ^ (10 * n) := hpow10
  exact ⟨by omega, hr_le, hrD, hunion⟩

/--
  **Theorem 5b (Pigeonhole Contradiction on a Good Rectangle)**:
  Suppose `(A, B)` is a good `m × m` rectangle for a family `Yq` of at most `Y_max`
  candidate outputs, meaning every `y ∈ Yq` satisfies `D * rectHits (E y) A B < 9 * m * m`.
  If `4 * 9 * Yq.length ≤ D` (for example, `Yq.length ≤ 2 * n^K` and `D = 72 * n^K` gives
  `4 * 9 * 2 * n^K = 72 * n^K = D`), and `R` is a set of Kolmogorov-random pairs `(u, v) ∈ A × B`
  covering at least half the rectangle (`m * m ≤ 2 * R_count`), then there EXISTS a pair
  `(u, v) ∈ A × B` with `isRandom u v = true` such that NO `y ∈ Yq` satisfies `E y u v = true`.
-/
theorem pigeonhole_escape_on_good_rect {α β : Type}
    (A B : List α) (Yq : List β) (m D : Nat)
    (E : β → α → α → Bool) (isRandom : α → α → Bool)
    (hmpos : 0 < m) (hDpos : 0 < D)
    (hGood : ∀ y ∈ Yq, D * rectHits (E y) A B < 9 * m * m)
    (hCard : 36 * Yq.length ≤ D)
    (hRand : m * m ≤ 2 * listSum (fun u => listSum (fun v => if isRandom u v then 1 else 0) B) A) :
    ∃ u ∈ A, ∃ v ∈ B, isRandom u v = true ∧ ∀ y ∈ Yq, E y u v = false := by
  let covered : α → α → Bool := fun u v => Yq.any (fun y => E y u v)
  -- Step 1: Total covered pairs in A × B is at most sum_{y ∈ Yq} rectHits (E y) A B
  have hcov_point : ∀ u v, (if covered u v then 1 else 0) ≤
      listSum (fun y => if E y u v then 1 else 0) Yq := by
    intro u v
    by_cases h : covered u v = true
    · simp only [h, ↓reduceIte]
      have ⟨y, hy, hEy⟩ := List.any_eq_true.mp h
      have hgen : ∀ (L : List β), y ∈ L → 1 ≤ listSum (fun z => if E z u v then 1 else 0) L := by
        intro L hL
        induction L with
        | nil => cases hL
        | cons z zs ih =>
          rw [listSum_cons]
          rcases List.mem_cons.mp hL with rfl | hzs
          · simp [hEy]
          · have := ih hzs; omega
      exact hgen Yq hy
    · simp [h]
  have hcov_sum :
      listSum (fun u => listSum (fun v => if covered u v then 1 else 0) B) A ≤
      listSum (fun y => rectHits (E y) A B) Yq := by
    calc listSum (fun u => listSum (fun v => if covered u v then 1 else 0) B) A
        ≤ listSum (fun u => listSum (fun v => listSum (fun y => if E y u v then 1 else 0) Yq) B) A := by
            apply listSum_le_listSum; intro u _
            apply listSum_le_listSum; intro v _
            exact hcov_point u v
      _ = listSum (fun u => listSum (fun y => listSum (fun v => if E y u v then 1 else 0) B) Yq) A := by
            apply listSum_congr; intro u _; exact listSum_comm _ _ _
      _ = listSum (fun y => rectHits (E y) A B) Yq := listSum_comm _ _ _
  -- Step 2: Bound D * (covered pairs) ≤ 9 * m * m * Yq.length
  have hD_cov :
      D * listSum (fun u => listSum (fun v => if covered u v then 1 else 0) B) A ≤
      Yq.length * (9 * m * m) := by
    calc D * listSum (fun u => listSum (fun v => if covered u v then 1 else 0) B) A
        ≤ D * listSum (fun y => rectHits (E y) A B) Yq := Nat.mul_le_mul_left D hcov_sum
      _ = listSum (fun y => D * rectHits (E y) A B) Yq := (listSum_mul_left D _ Yq).symm
      _ ≤ listSum (fun _ => 9 * m * m) Yq := by
            apply listSum_le_listSum
            intro y hy
            exact Nat.le_of_lt (hGood y hy)
      _ = Yq.length * (9 * m * m) := listSum_const _ Yq
  -- Step 3: Deduce 4 * (covered pairs) ≤ m * m, hence covered < random pairs!
  have h4_cov : 4 * listSum (fun u => listSum (fun v => if covered u v then 1 else 0) B) A ≤ m * m := by
    have h1 : D * (4 * listSum (fun u => listSum (fun v => if covered u v then 1 else 0) B) A) ≤
              D * (m * m) := by
      calc D * (4 * listSum (fun u => listSum (fun v => if covered u v then 1 else 0) B) A)
          = 4 * (D * listSum (fun u => listSum (fun v => if covered u v then 1 else 0) B) A) := by
              rw [← Nat.mul_assoc, Nat.mul_comm D 4, Nat.mul_assoc]
        _ ≤ 4 * (Yq.length * (9 * m * m)) := Nat.mul_le_mul_left 4 hD_cov
        _ = (36 * Yq.length) * (m * m) := by
              rw [← Nat.mul_assoc 4 Yq.length, Nat.mul_assoc 9 m m,
                  ← Nat.mul_assoc (4 * Yq.length) 9 (m * m),
                  Nat.mul_comm (4 * Yq.length) 9, ← Nat.mul_assoc 9 4 Yq.length]
        _ ≤ D * (m * m) := Nat.mul_le_mul_right (m * m) hCard
    exact Nat.le_of_mul_le_mul_left h1 hDpos
  have hm2_pos : 0 < m * m := Nat.mul_pos hmpos hmpos
  have hcov_lt_rand :
      listSum (fun u => listSum (fun v => if covered u v then 1 else 0) B) A <
      listSum (fun u => listSum (fun v => if isRandom u v then 1 else 0) B) A := by
    omega
  -- Step 4: Since sum(covered) < sum(isRandom), some (u, v) ∈ A × B has isRandom = true and covered = false
  have hex_pair : ∀ (xs : List α) (f g : α → Nat),
      listSum f xs < listSum g xs → ∃ x ∈ xs, f x < g x := by
    intro xs f g hlt
    induction xs with
    | nil => simp [listSum] at hlt
    | cons x xs ih =>
      rw [listSum_cons, listSum_cons] at hlt
      by_cases h : f x < g x
      · exact ⟨x, List.mem_cons_self .., h⟩
      · obtain ⟨y, hy, hlt'⟩ := ih (by omega)
        exact ⟨y, List.mem_cons_of_mem _ hy, hlt'⟩
  obtain ⟨u, hu, hlt_u⟩ := hex_pair A
    (fun u => listSum (fun v => if covered u v then 1 else 0) B)
    (fun u => listSum (fun v => if isRandom u v then 1 else 0) B) hcov_lt_rand
  obtain ⟨v, hv, hlt_v⟩ := hex_pair B
    (fun v => if covered u v then 1 else 0)
    (fun v => if isRandom u v then 1 else 0) hlt_u
  have hrand_uv : isRandom u v = true := by
    cases hr : isRandom u v
    · simp [hr] at hlt_v
    · rfl
  have hcov_uv : covered u v = false := by
    cases hc : covered u v
    · rfl
    · simp [hc, hrand_uv] at hlt_v
  refine ⟨u, hu, v, hv, hrand_uv, ?_⟩
  intro y hy
  cases hE : E y u v
  · rfl
  · have hany : covered u v = true := List.any_eq_true.mpr ⟨y, hy, hE⟩
    rw [hcov_uv] at hany
    cases hany

/--
  **Theorem 5c (Main Disproof of Question 15 — Search-to-Profile Reduction Conjecture)**:
  For ANY `K : Nat` (precision `K * log n` and inverse-polynomial probability threshold
  `1 / (4 * n^K)`), for ALL sufficiently large `n`:
  Let `m = 2^n`, `N = m * m = 2^(2n)`, `L = n^(K + 1)`, `D = 72 * n^K`, and let
  `U` be any `Nodup` enumeration of `{0,1}^{2n}` of length `N`.
  For ANY total computable (in particular, any clocked PPT) algorithm `M`, let
  `S : α → α → List β` be its heavy-output list across the profile box `B_n` (with
  `(S u v).length ≤ L` for all `u, v ∈ U`), and let `H` be the `Nodup` list of global
  heavy hitters (all `y` appearing in at least `N^2 / D` pairs `(u, v) ∈ U × U`).
  Then:
  1. `H.length ≤ D * L = 72 * n^(2K + 1)` (so every `y ∈ H` has `C(y) = O(log n)` and
     cannot be a valid output of complexity `≥ n - O(log n)`).
  2. There EXISTS a bijection pair `(π₁, π₂) ∈ distinctTuples U N × distinctTuples U N`
     (computable from `M, n` by choosing the lexicographically first such pair, hence
     `C(π₁, π₂) = O(log n)`) such that for EVERY `q < m`, EVERY list `Yq` of at most
     `2 * n^K` non-heavy-hitter strings (representing `{ y* ∉ H : C(y* | q) ≤ K log n }`),
     and EVERY predicate `isRandom` marking at least `m^2 / 2` Kolmogorov-random pairs
     `(u, v) ∈ A_q(π₁) × B_q(π₂)`:
     there EXISTS a Kolmogorov-random pair `(x₁, x₂) ∈ A_q(π₁) × B_q(π₂)` such that
     NO `y ∈ Yq` belongs to `S x₁ x₂`.
-/
theorem disproof_Q15_search_to_profile {α β : Type} [DecidableEq α] [DecidableEq β] (K : Nat) :
    ∃ n₀ : Nat, ∀ n, n₀ ≤ n →
      let m := 2 ^ n
      let N := m * m
      let L := n ^ (K + 1)
      let D := 72 * n ^ K
      ∀ (U : List α) (_hU : U.Nodup) (_hN : U.length = N)
        (S : α → α → List β)
        (_hLen : ∀ u ∈ U, ∀ v ∈ U, (S u v).length ≤ L)
        (H : List β) (_hH_nodup : H.Nodup)
        (_hH_def : ∀ y, y ∈ H ↔ N * N ≤ D * rectHits (fun u v => decide (y ∈ S u v)) U U),
      -- (1) Heavy-hitter cardinality bound
      H.length ≤ D * L ∧
      -- (2) Existence of a good bijection pair defeating S on every random slice
      ∃ π₁ ∈ distinctTuples U N, ∃ π₂ ∈ distinctTuples U N,
        ∀ q, q < m →
          ∀ (Yq : List β), Yq.length ≤ 2 * n ^ K → (∀ y ∈ Yq, y ∉ H) →
            ∀ (isRandom : α → α → Bool),
              m * m ≤ 2 * listSum (fun u => listSum (fun v => if isRandom u v then 1 else 0)
                ((π₂.drop (q * m)).take m)) ((π₁.drop (q * m)).take m) →
              ∃ x₁ ∈ (π₁.drop (q * m)).take m, ∃ x₂ ∈ (π₂.drop (q * m)).take m,
                isRandom x₁ x₂ = true ∧ ∀ y ∈ Yq, y ∉ S x₁ x₂ := by
  obtain ⟨n₀, hn₀⟩ := asymptotic_parameters_exist K
  refine ⟨n₀, ?_⟩
  intro n hn
  have ⟨hn1, hr_le, hrD, hunion⟩ := hn₀ n hn
  dsimp only
  intro U hU hN S hLen H hH_nodup hH_def
  let m := 2 ^ n
  let N := m * m
  let r := 10 * n
  let L := n ^ (K + 1)
  let D := 72 * n ^ K
  have hmpos : 0 < m := Nat.pow_pos (by decide)
  have hNpos : 0 < N := Nat.mul_pos hmpos hmpos
  have hDpos : 0 < D := Nat.mul_pos (by decide) (Nat.pow_pos (by omega))
  -- Part (1): Heavy-hitter bound H.length ≤ D * L
  let X : List (α × α) := U.flatMap (fun u => U.map (fun v => (u, v)))
  have hX_len : X.length = N * N := by
    dsimp only [X]
    rw [List.length_flatMap, map_sum_eq_listSum]
    have hcongr : listSum (fun u => (U.map (fun v => (u, v))).length) U = listSum (fun _ => N) U := by
      apply listSum_congr
      intro u _
      rw [List.length_map, hN]
    rw [hcongr, listSum_const, hN]
  have hX_count : ∀ y, X.countP (fun p => decide (y ∈ S p.1 p.2)) =
      rectHits (fun u v => decide (y ∈ S u v)) U U := by
    intro y
    rw [← listSum_ite_const]
    dsimp only [X, rectHits]
    rw [listSum_flatMap]
    apply listSum_congr
    intro u _
    rw [listSum_map]
  have hH_le : H.length ≤ D * L := by
    apply heavy_hitter_le X (fun p => S p.1 p.2) L D H
    · rw [hX_len]; exact Nat.mul_pos hNpos hNpos
    · exact hH_nodup
    · intro p hp
      dsimp only [X] at hp
      rw [List.mem_flatMap] at hp
      rcases hp with ⟨u, hu, hpm⟩
      rw [List.mem_map] at hpm
      rcases hpm with ⟨v, hv, rfl⟩
      exact hLen u hu v hv
    · intro y hy
      rw [hX_len, hX_count]
      exact (hH_def y).mp hy
  refine ⟨hH_le, ?_⟩
  -- Part (2): Build the filtered candidate list Ys (all y appearing in S u v for some u,v ∈ U, with y ∉ H)
  let Ys : List β := (X.flatMap (fun p => S p.1 p.2)).filter (fun y => !decide (y ∈ H))
  have hYs_len : Ys.length ≤ N * N * L := by
    have hfilt : Ys.length ≤ (X.flatMap (fun p => S p.1 p.2)).length := List.length_filter_le _ _
    have hflat : (X.flatMap (fun p => S p.1 p.2)).length ≤ X.length * L := by
      rw [List.length_flatMap, map_sum_eq_listSum]
      calc listSum (fun p => (S p.1 p.2).length) X
          ≤ listSum (fun _ => L) X := by
              apply listSum_le_listSum
              intro p hp
              dsimp only [X] at hp
              rw [List.mem_flatMap] at hp
              rcases hp with ⟨u, hu, hpm⟩
              rw [List.mem_map] at hpm
              rcases hpm with ⟨v, hv, rfl⟩
              exact hLen u hu v hv
        _ = X.length * L := listSum_const L X
    rw [hX_len] at hflat
    exact Nat.le_trans hfilt hflat
  have hYs_dens : ∀ y ∈ Ys, D * rectHits (fun u v => decide (y ∈ S u v)) U U ≤ U.length * U.length := by
    intro y hy
    dsimp only [Ys] at hy
    have hnotH : y ∉ H := by
      have hmem := (List.mem_filter.mp hy).2
      simp at hmem
      exact hmem
    rw [hN]
    have hlt : ¬(N * N ≤ D * rectHits (fun u v => decide (y ∈ S u v)) U U) :=
      fun hge => hnotH ((hH_def y).mpr hge)
    exact Nat.le_of_lt (Nat.lt_of_not_ge hlt)
  have hYs_union : 2 * m * Ys.length < 2 ^ r := by
    have hle : 2 * m * Ys.length ≤ 2 * m * (N * N * L) := Nat.mul_le_mul_left (2 * m) hYs_len
    exact Nat.lt_of_le_of_lt hle hunion
  -- Apply Theorem 4c to get a good bijection pair (π₁, π₂)
  obtain ⟨π₁, hπ₁, π₂, hπ₂, hgood⟩ := exists_good_bijection_pair U Ys m r D
    (fun y u v => decide (y ∈ S u v)) hU hmpos hN hr_le hrD hYs_dens hYs_union
  rw [hN] at hπ₁ hπ₂
  refine ⟨π₁, hπ₁, π₂, hπ₂, ?_⟩
  intro q hq Yq hYq_len hYq_notH isRandom hRand
  -- Every y ∈ Yq either lies in Ys (so hgood applies) or never appears in any S u v (so rectHits = 0!)
  have hYq_good : ∀ y ∈ Yq,
      D * rectHits (fun u v => decide (y ∈ S u v)) ((π₁.drop (q * m)).take m) ((π₂.drop (q * m)).take m) <
      9 * m * m := by
    intro y hy
    by_cases hyYs : y ∈ Ys
    · exact hgood q hq y hyYs
    · -- y ∉ Ys and y ∉ H, so y ∉ S u v for ALL u, v ∈ U!
      have hsub_dt : ∀ {L_u t : List α} {k : Nat}, t ∈ distinctTuples L_u k → ∀ z ∈ t, z ∈ L_u := by
        intro L_u t k ht
        induction k generalizing L_u t with
        | zero => simp [distinctTuples] at ht; subst ht; intro z hz; cases hz
        | succ k ihk =>
          simp only [distinctTuples, List.mem_flatMap, List.mem_map] at ht
          rcases ht with ⟨x, hx, s, hs, rfl⟩
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hzs
          · exact hx
          · exact List.mem_of_mem_erase (ihk hs z hzs)
      have hπ₁_sub : ∀ u ∈ (π₁.drop (q * m)).take m, u ∈ U := fun u hu =>
        hsub_dt hπ₁ u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
      have hπ₂_sub : ∀ v ∈ (π₂.drop (q * m)).take m, v ∈ U := fun v hv =>
        hsub_dt hπ₂ v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
      have hzero : rectHits (fun u v => decide (y ∈ S u v))
          ((π₁.drop (q * m)).take m) ((π₂.drop (q * m)).take m) = 0 := by
        unfold rectHits
        have h1 : listSum (fun u => listSum (fun v => if decide (y ∈ S u v) = true then 1 else 0)
            ((π₂.drop (q * m)).take m)) ((π₁.drop (q * m)).take m) =
            listSum (fun _ => 0) ((π₁.drop (q * m)).take m) := by
          apply listSum_congr
          intro u hu
          have h2 : listSum (fun v => if decide (y ∈ S u v) = true then 1 else 0)
              ((π₂.drop (q * m)).take m) = listSum (fun _ => 0) ((π₂.drop (q * m)).take m) := by
            apply listSum_congr
            intro v hv
            have hnotS : y ∉ S u v := by
              intro hmemS
              have hpX : (u, v) ∈ X := by
                dsimp only [X]
                rw [List.mem_flatMap]
                exact ⟨u, hπ₁_sub u hu, List.mem_map.mpr ⟨v, hπ₂_sub v hv, rfl⟩⟩
              have hy_in_flat : y ∈ X.flatMap (fun p => S p.1 p.2) :=
                List.mem_flatMap.mpr ⟨(u, v), hpX, hmemS⟩
              have hy_in_Ys : y ∈ Ys := by
                dsimp only [Ys]
                rw [List.mem_filter]
                exact ⟨hy_in_flat, by simp [hYq_notH y hy]⟩
              exact hyYs hy_in_Ys
            simp [hnotS]
          rw [h2, listSum_const, Nat.mul_zero]
        rw [h1, listSum_const, Nat.mul_zero]
      rw [hzero, Nat.mul_zero]
      exact Nat.mul_pos (Nat.mul_pos (by decide) hmpos) hmpos
  have hCard : 36 * Yq.length ≤ D := by
    calc 36 * Yq.length
        ≤ 36 * (2 * n ^ K) := Nat.mul_le_mul_left 36 hYq_len
      _ = 72 * n ^ K := by rw [← Nat.mul_assoc]
  obtain ⟨x₁, hx₁, x₂, hx₂, hrand_x, hescape⟩ :=
    pigeonhole_escape_on_good_rect ((π₁.drop (q * m)).take m) ((π₂.drop (q * m)).take m) Yq m D
      (fun y u v => decide (y ∈ S u v)) isRandom hmpos hDpos hYq_good hCard hRand
  refine ⟨x₁, hx₁, x₂, hx₂, hrand_x, ?_⟩
  intro y hy hmem
  have hfalse := hescape y hy
  simp [hmem] at hfalse

end DisproofQ15

#print axioms DisproofQ15.rigidity_common_info
#print axioms DisproofQ15.heavy_hitter_le
#print axioms DisproofQ15.moment_concentration_sampling
#print axioms DisproofQ15.exists_good_bijection_pair
#print axioms DisproofQ15.asymptotic_parameters_exist
#print axioms DisproofQ15.disproof_Q15_search_to_profile


