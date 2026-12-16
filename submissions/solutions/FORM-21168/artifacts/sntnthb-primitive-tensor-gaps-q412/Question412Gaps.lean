/-
  FORM-21168 (Question 4.12 of Yuan, He, and You, arXiv:1408.3457):
  "Does there exist gaps in R_j(m, n)?"

  Complete resolution for m = 2 (all odd n >= 9) and affirmative answer to Question 4.12:
  For every odd n >= 9 and every j in Fin n:
    - 1 in R_j(2, n)
    - r(2, n) = n^2 - 4n + 6 in R_j(2, n)
    - Every integer k with n^2 - 6n + 13 <= k <= n^2 - 5n + 5 is a GAP in R_j(2, n)
      (i.e. 1 < k < r(2, n) and k not in R_j(2, n)).
  In particular, at n = 9, {40, 41} is a gap in R_j(2, 9) (with r(2, 9) = 51).

  Pure Lean 4 (v4.36.0), Init-only, zero external imports, zero custom axioms.
-/

namespace PrimitiveTensorGaps

-- ============================================================================
-- Section 1: Nonnegative Tensors, Shao's General Product, r(m, n), R_j(m, n)
-- ============================================================================

/-- An axiom-free ordered semiring interface for nonnegative tensor entries
    (instantiated below for `Nat` and nonnegative rationals `NNRat`). -/
class PosSemiring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  pos : R → Prop
  zero_not_pos : ¬ pos zero
  one_pos : pos one
  add_pos_iff : ∀ a b, pos (add a b) ↔ pos a ∨ pos b
  mul_pos_iff : ∀ a b, pos (mul a b) ↔ pos a ∧ pos b

instance : PosSemiring Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  pos := fun x => x > 0
  zero_not_pos := by omega
  one_pos := by omega
  add_pos_iff := by intro a b; show a + b > 0 ↔ a > 0 ∨ b > 0; omega
  mul_pos_iff := by
    intro a b
    constructor
    · intro h
      cases a with
      | zero => simp at h
      | succ a' =>
        cases b with
        | zero => simp at h
        | succ b' => exact ⟨by omega, by omega⟩
    · intro ⟨ha, hb⟩
      exact Nat.mul_pos ha hb

/-- Nonnegative rational numbers (p / (q + 1)) with exact arithmetic. -/
structure NNRat where
  num : Nat
  denPred : Nat

instance : PosSemiring NNRat where
  zero := ⟨0, 0⟩
  one := ⟨1, 0⟩
  add := fun a b =>
    ⟨a.num * (b.denPred + 1) + b.num * (a.denPred + 1),
     (a.denPred + 1) * (b.denPred + 1) - 1⟩
  mul := fun a b =>
    ⟨a.num * b.num, (a.denPred + 1) * (b.denPred + 1) - 1⟩
  pos := fun a => a.num > 0
  zero_not_pos := by simp
  one_pos := by simp
  add_pos_iff := by
    intro a b
    simp only []
    constructor
    · intro h
      by_cases ha : a.num > 0
      · exact Or.inl ha
      · right
        have ha0 : a.num = 0 := by omega
        rw [ha0] at h
        simp at h
        cases hb : b.num with
        | zero => rw [hb] at h; simp at h
        | succ k => omega
    · intro h
      rcases h with ha | hb
      · have h1 : a.num * (b.denPred + 1) > 0 := Nat.mul_pos ha (Nat.succ_pos _)
        omega
      · have h2 : b.num * (a.denPred + 1) > 0 := Nat.mul_pos hb (Nat.succ_pos _)
        omega
  mul_pos_iff := by
    intro a b
    simp only []
    constructor
    · intro h
      cases ha : a.num with
      | zero => rw [ha] at h; simp at h
      | succ a' =>
        cases hb : b.num with
        | zero => rw [hb] at h; simp at h
        | succ b' => exact ⟨by omega, by omega⟩
    · intro ⟨ha, hb⟩
      exact Nat.mul_pos ha hb

/-- Sum of `f : Fin n → R` over all indices in `Fin n`. -/
def finSum {R : Type} [PosSemiring R] : {n : Nat} → (Fin n → R) → R
  | 0, _ => PosSemiring.zero
  | _ + 1, f => PosSemiring.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum (fun i => f i.succ))

theorem finSum_pos_iff {R : Type} [PosSemiring R] :
    ∀ {n : Nat} (f : Fin n → R),
      PosSemiring.pos (finSum f) ↔ ∃ i : Fin n, PosSemiring.pos (f i)
  | 0, f => by
    simp only [finSum]
    constructor
    · intro h; exact absurd h PosSemiring.zero_not_pos
    · intro ⟨i, _⟩; exact Fin.elim0 i
  | n + 1, f => by
    simp only [finSum, PosSemiring.add_pos_iff, finSum_pos_iff]
    constructor
    · rintro (h0 | ⟨i, hi⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, h0⟩
      · exact ⟨i.succ, hi⟩
    · rintro ⟨⟨i, hi⟩, hfi⟩
      cases i with
      | zero => exact Or.inl hfi
      | succ j => exact Or.inr ⟨⟨j, Nat.lt_of_succ_lt_succ hi⟩, hfi⟩

/-- Product of `f : Fin d → R` over all indices in `Fin d`. -/
def finProd {R : Type} [PosSemiring R] : {d : Nat} → (Fin d → R) → R
  | 0, _ => PosSemiring.one
  | _ + 1, f => PosSemiring.mul (f ⟨0, Nat.zero_lt_succ _⟩) (finProd (fun i => f i.succ))

theorem finProd_pos_iff {R : Type} [PosSemiring R] :
    ∀ {d : Nat} (f : Fin d → R),
      PosSemiring.pos (finProd f) ↔ ∀ i : Fin d, PosSemiring.pos (f i)
  | 0, _ => by
    simp only [finProd]
    exact ⟨fun _ i => Fin.elim0 i, fun _ => PosSemiring.one_pos⟩
  | d + 1, f => by
    simp only [finProd, PosSemiring.mul_pos_iff, finProd_pos_iff]
    constructor
    · intro ⟨h0, hs⟩ ⟨i, hi⟩
      cases i with
      | zero => exact h0
      | succ j => exact hs ⟨j, Nat.lt_of_succ_lt_succ hi⟩
    · intro h
      exact ⟨h ⟨0, Nat.zero_lt_succ _⟩, fun i => h i.succ⟩

/-- Sum over all tuples `Fin d → Fin n`. -/
def tupleSum {R : Type} [PosSemiring R] {n : Nat} :
    {d : Nat} → ((Fin d → Fin n) → R) → R
  | 0, f => f (fun i => Fin.elim0 i)
  | _ + 1, f =>
    finSum (fun x : Fin n =>
      tupleSum (fun g => f (fun i => Fin.cases x g i)))

theorem tupleSum_pos_iff {R : Type} [PosSemiring R] {n : Nat} :
    ∀ {d : Nat} (f : (Fin d → Fin n) → R),
      PosSemiring.pos (tupleSum f) ↔ ∃ g : Fin d → Fin n, PosSemiring.pos (f g)
  | 0, f => by
    simp only [tupleSum]
    constructor
    · intro h; exact ⟨fun i => Fin.elim0 i, h⟩
    · intro ⟨g, hg⟩
      have heq : g = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
      rwa [← heq]
  | d + 1, f => by
    simp only [tupleSum, finSum_pos_iff, tupleSum_pos_iff]
    constructor
    · intro ⟨x, g, h⟩
      exact ⟨fun i => Fin.cases x g i, h⟩
    · intro ⟨g, hg⟩
      refine ⟨g ⟨0, Nat.zero_lt_succ _⟩, fun i => g i.succ, ?_⟩
      have heq : (fun i : Fin (d + 1) => Fin.cases (g ⟨0, Nat.zero_lt_succ _⟩) (fun j => g j.succ) i) = g := by
        funext ⟨i, hi⟩
        cases i with
        | zero => rfl
        | succ j => rfl
      rwa [heq]

/-- A nonnegative tensor of order `d + 1` (so `m = d + 1 >= 2` when `d >= 1`) and dimension `n`. -/
abbrev Tensor (R : Type) (d n : Nat) := Fin n → (Fin d → Fin n) → R

/-- Shao's general product (Definition 1.2 of arXiv:1408.3457):
    For `A` of order `d + 1` and `B` of order `e + 1`, `tMul A B` has order `d * e + 1`,
    represented via `Fin d → Fin e → Fin n` (bijective with `Fin (d * e) → Fin n`). -/
def tMulRaw {R : Type} [PosSemiring R] {d e n : Nat}
    (A : Tensor R d n) (B : Tensor R e n) :
    Fin n → (Fin d → Fin e → Fin n) → R :=
  fun i α =>
    tupleSum (fun g : Fin d → Fin n =>
      PosSemiring.mul (A i g) (finProd (fun r : Fin d => B (g r) (α r))))

/-- Majorization matrix `M(A)` (Definition 2.1 of arXiv:1408.3457):
    `M(A)_{i, j} = a_{i, j, ..., j}`. -/
def majMat {R : Type} {d n : Nat} (A : Tensor R d n) : Fin n → Fin n → R :=
  fun i j => A i (fun _ => j)

/-- Recursive majorization matrix of tensor powers `M(A^k)` for `k >= 1`:
    By Shao's general product (Section 2, eq. after (2.1) of arXiv:1408.3457),
    `M(A^1)_{u,j} = M(A)_{u,j}` and
    `M(A^{k+1})_{u,j} = sum_{i_2,...,i_m} a_{u,i_2,...,i_m} M(A^k)_{i_2,j} ... M(A^k)_{i_m,j}`. -/
def powMajMat {R : Type} [PosSemiring R] {d n : Nat}
    (A : Tensor R d n) : Nat → Fin n → Fin n → R
  | 0 => fun i j => if i = j then PosSemiring.one else PosSemiring.zero
  | k + 1 => fun u j =>
    tupleSum (fun g : Fin d → Fin n =>
      PosSemiring.mul (A u g) (finProd (fun r : Fin d => powMajMat A k (g r) j)))

/-- Support set `S_k(A, j) = { u | M(A^k)_{u, j} > 0 }` (Eq. (2.1) of arXiv:1408.3457). -/
def supportSet {R : Type} [PosSemiring R] {d n : Nat}
    (A : Tensor R d n) (k : Nat) (j : Fin n) (u : Fin n) : Prop :=
  PosSemiring.pos (powMajMat A k u j)

/-- Verification of Eq. (2.2) of arXiv:1408.3457 directly from `powMajMat`. -/
theorem supportSet_succ_iff {R : Type} [PosSemiring R] {d n : Nat}
    (A : Tensor R d n) (k : Nat) (j u : Fin n) :
    supportSet A (k + 1) j u ↔
      ∃ g : Fin d → Fin n,
        PosSemiring.pos (A u g) ∧ ∀ r : Fin d, supportSet A k j (g r) := by
  simp only [supportSet, powMajMat, tupleSum_pos_iff, PosSemiring.mul_pos_iff, finProd_pos_iff]

theorem supportSet_zero_iff {R : Type} [PosSemiring R] {d n : Nat}
    (A : Tensor R d n) (j u : Fin n) :
    supportSet A 0 j u ↔ u = j := by
  simp only [supportSet, powMajMat]
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => PosSemiring.one_pos⟩
  · rename_i h; exact ⟨fun hp => absurd hp PosSemiring.zero_not_pos, fun hu => absurd hu h⟩

theorem supportSet_one_iff {R : Type} [PosSemiring R] {d n : Nat}
    (A : Tensor R d n) (j u : Fin n) :
    supportSet A 1 j u ↔ PosSemiring.pos (majMat A u j) := by
  rw [supportSet_succ_iff]
  constructor
  · intro ⟨g, hag, hg⟩
    have hgj : g = fun _ => j := funext (fun r => (supportSet_zero_iff A j (g r)).mp (hg r))
    rw [hgj] at hag
    exact hag
  · intro h
    exact ⟨fun _ => j, h, fun _ => (supportSet_zero_iff A j j).mpr rfl⟩

/-- `A` is `j`-primitive (Definition 2.3 of arXiv:1408.3457). -/
def IsJPrimitive {R : Type} [PosSemiring R] {d n : Nat}
    (A : Tensor R d n) (j : Fin n) : Prop :=
  ∃ k : Nat, k ≥ 1 ∧ ∀ u : Fin n, supportSet A k j u

/-- `k` is the `j`-primitive degree `gamma_j(A)` (Definition 2.3 of arXiv:1408.3457). -/
def HasJPrimDeg {R : Type} [PosSemiring R] {d n : Nat}
    (A : Tensor R d n) (j : Fin n) (k : Nat) : Prop :=
  k ≥ 1 ∧ (∀ u : Fin n, supportSet A k j u) ∧
    ∀ t : Nat, 1 ≤ t → t < k → ∃ u : Fin n, ¬ supportSet A t j u

/-- `A` is primitive iff `A` is `j`-primitive for all `j` (Proposition 2.2 & 2.4). -/
def IsPrimitive {R : Type} [PosSemiring R] {d n : Nat}
    (A : Tensor R d n) : Prop :=
  ∀ j : Fin n, IsJPrimitive A j

/-- The set `R_j(m, n)` for order `m = d + 1` and dimension `n` (Section 4 of arXiv:1408.3457):
    all `k` realized as `gamma_j(A)` by some nonnegative, NOT primitive, `j`-primitive tensor `A`. -/
def InRj (R : Type) [PosSemiring R] (d n : Nat) (j : Fin n) (k : Nat) : Prop :=
  ∃ A : Tensor R d n, ¬ IsPrimitive A ∧ HasJPrimDeg A j k

-- ============================================================================
-- Section 2: Specialization to m = 2 (d = 1): Matrices and Digraphs
-- ============================================================================

/-- A digraph on `Fin n` vertices. -/
abbrev Digraph (n : Nat) := Fin n → Fin n → Prop

/-- Associated digraph `D(A)` of a matrix (`d = 1` tensor) `A`:
    arc `(u, v)` exists iff `A_{u, v} > 0`. -/
def assocDigraph {R : Type} [PosSemiring R] {n : Nat} (A : Tensor R 1 n) : Digraph n :=
  fun u v => PosSemiring.pos (majMat A u v)

/-- Walk of exact length `k` from `u` to `v` in digraph `D`. -/
inductive HasWalk {n : Nat} (D : Digraph n) : Nat → Fin n → Fin n → Prop where
  | nil (u : Fin n) : HasWalk D 0 u u
  | cons {k : Nat} {u w v : Fin n} : D u w → HasWalk D k w v → HasWalk D (k + 1) u v

theorem HasWalk.append {n : Nat} {D : Digraph n} {k1 k2 : Nat} {u w v : Fin n}
    (h1 : HasWalk D k1 u w) (h2 : HasWalk D k2 w v) : HasWalk D (k1 + k2) u v := by
  induction h1 with
  | nil _ => simpa using h2
  | cons he _ ih =>
    rw [Nat.succ_add]
    exact HasWalk.cons he (ih h2)

theorem HasWalk.snoc {n : Nat} {D : Digraph n} {k : Nat} {u w v : Fin n}
    (h1 : HasWalk D k u w) (he : D w v) : HasWalk D (k + 1) u v :=
  h1.append (HasWalk.cons he (HasWalk.nil v))

theorem HasWalk.zero_iff {n : Nat} {D : Digraph n} {u v : Fin n} :
    HasWalk D 0 u v ↔ u = v := by
  constructor
  · intro h; cases h; rfl
  · intro h; subst h; exact HasWalk.nil u

theorem HasWalk.succ_iff {n : Nat} {D : Digraph n} {k : Nat} {u v : Fin n} :
    HasWalk D (k + 1) u v ↔ ∃ w : Fin n, D u w ∧ HasWalk D k w v := by
  constructor
  · intro h; cases h with | cons he hw => exact ⟨_, he, hw⟩
  · intro ⟨w, he, hw⟩; exact HasWalk.cons he hw

/-- For `m = 2` (`d = 1`), `u in S_k(A, j)` iff there is a walk of length `k` from `u` to `j`
    in the associated digraph `D(A)`. -/
theorem supportSet_iff_hasWalk {R : Type} [PosSemiring R] {n : Nat}
    (A : Tensor R 1 n) (k : Nat) (j u : Fin n) :
    supportSet A k j u ↔ HasWalk (assocDigraph A) k u j := by
  induction k generalizing u with
  | zero =>
    rw [supportSet_zero_iff, HasWalk.zero_iff]
  | succ k ih =>
    rw [supportSet_succ_iff, HasWalk.succ_iff]
    constructor
    · intro ⟨g, hag, hg⟩
      refine ⟨g ⟨0, Nat.zero_lt_one⟩, ?_, (ih _).mp (hg ⟨0, Nat.zero_lt_one⟩)⟩
      have hge : g = fun _ => g ⟨0, Nat.zero_lt_one⟩ := by
        funext ⟨i, hi⟩
        have hi0 : i = 0 := by omega
        subst hi0; rfl
      rw [assocDigraph, majMat, ← hge]
      exact hag
    · intro ⟨w, he, hw⟩
      refine ⟨fun _ => w, he, fun r => ?_⟩
      exact (ih w).mpr hw

/-- Reachability in digraph `D`. -/
def Reachable {n : Nat} (D : Digraph n) (u v : Fin n) : Prop :=
  ∃ k : Nat, HasWalk D k u v

theorem Reachable.refl {n : Nat} (D : Digraph n) (u : Fin n) : Reachable D u u :=
  ⟨0, HasWalk.nil u⟩

theorem Reachable.trans {n : Nat} {D : Digraph n} {u w v : Fin n}
    (h1 : Reachable D u w) (h2 : Reachable D w v) : Reachable D u v := by
  rcases h1 with ⟨k1, hw1⟩
  rcases h2 with ⟨k2, hw2⟩
  exact ⟨k1 + k2, hw1.append hw2⟩

/-- Strong connectivity of a digraph `D`. -/
def StronglyConnected {n : Nat} (D : Digraph n) : Prop :=
  ∀ u v : Fin n, Reachable D u v

/-- A digraph `D` is `j`-primitive if there exists `k >= 1` with walks of length `k`
    from every `u` to `j`. -/
def DigraphJPrim {n : Nat} (D : Digraph n) (j : Fin n) : Prop :=
  ∃ k : Nat, k ≥ 1 ∧ ∀ u : Fin n, HasWalk D k u j

/-- `k` is the `j`-primitive degree of digraph `D`. -/
def DigraphJPrimDeg {n : Nat} (D : Digraph n) (j : Fin n) (k : Nat) : Prop :=
  k ≥ 1 ∧ (∀ u : Fin n, HasWalk D k u j) ∧
    ∀ t : Nat, 1 ≤ t → t < k → ∃ u : Fin n, ¬ HasWalk D t u j

/-- A digraph `D` is primitive if there exists `k >= 1` with walks of length `k`
    between all pairs `(u, v)`. -/
def DigraphPrimitive {n : Nat} (D : Digraph n) : Prop :=
  ∃ k : Nat, k ≥ 1 ∧ ∀ u v : Fin n, HasWalk D k u v

/-- Monotonicity of full reachability (Proposition 2.8(ii) for matrices):
    if every vertex has a walk of length `k` to `j` (with `k >= 1`), then
    every vertex has a walk of length `l` to `j` for ALL `l >= k`. -/
theorem hasWalk_all_mono {n : Nat} {D : Digraph n} {j : Fin n} {k : Nat}
    (hk : k ≥ 1) (hall : ∀ u : Fin n, HasWalk D k u j) :
    ∀ l : Nat, l ≥ k → ∀ u : Fin n, HasWalk D l u j := by
  intro l hl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  induction d with
  | zero => simpa using hall
  | succ d ih =>
    intro u
    -- Every vertex u has an out-neighbor (since k >= 1 and HasWalk D k u j)
    have hu := hall u
    cases k with
    | zero => omega
    | succ k' =>
      cases hu with
      | @cons _ _ w _ he _ =>
        have hstep := ih (by omega) w
        rw [Nat.add_succ]
        exact HasWalk.cons he hstep

/-- Proposition 4.4 of arXiv:1408.3457 (for `m = 2`):
    If `D` is strongly connected and `j`-primitive, then `D` is primitive. -/
theorem digraph_primitive_of_sc_jprim {n : Nat} {D : Digraph n} {j : Fin n}
    (hsc : StronglyConnected D) (hjp : DigraphJPrim D j) :
    DigraphPrimitive D := by
  rcases hjp with ⟨k, hk, hall⟩
  -- For every v, there is a walk of some length from j to v.
  -- Since Fin n is finite, there is a uniform upper bound M on the walk lengths from j to all v.
  have hbound : ∃ M : Nat, ∀ v : Fin n, ∃ len : Nat, len ≤ M ∧ HasWalk D len j v := by
    suffices ∀ m (hm : m ≤ n), ∃ M : Nat, ∀ i : Nat, (hi : i < m) →
        ∃ len : Nat, len ≤ M ∧ HasWalk D len j ⟨i, Nat.lt_of_lt_of_le hi hm⟩ by
      obtain ⟨M, hM⟩ := this n (Nat.le_refl n)
      exact ⟨M, fun ⟨i, hi⟩ => hM i hi⟩
    intro m
    induction m with
    | zero => intro _; exact ⟨0, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨M1, hM1⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨lenm, hwm⟩ := hsc j ⟨m, hm⟩
      refine ⟨max M1 lenm, fun i hi => ?_⟩
      by_cases him : i < m
      · obtain ⟨l, hl, hw⟩ := hM1 i him
        exact ⟨l, Nat.le_trans hl (Nat.le_max_left _ _), hw⟩
      · have hieq : i = m := by omega
        subst hieq
        exact ⟨lenm, Nat.le_max_right _ _, hwm⟩
  obtain ⟨M, hM⟩ := hbound
  refine ⟨k + M, by omega, fun u v => ?_⟩
  obtain ⟨len, hlen, hwjv⟩ := hM v
  -- Walk of length k + M - len (>= k) from u to j, then len from j to v
  have hwuj : HasWalk D (k + M - len) u j := hasWalk_all_mono hk hall (k + M - len) (by omega) u
  have hcomb := hwuj.append hwjv
  have hlen_eq : k + M - len + len = k + M := by omega
  rwa [hlen_eq] at hcomb

/-- For `m = 2`, `IsPrimitive A ↔ DigraphPrimitive (assocDigraph A)`. -/
theorem isPrimitive_iff_digraphPrimitive {R : Type} [PosSemiring R] {n : Nat}
    (A : Tensor R 1 n) :
    IsPrimitive A ↔ DigraphPrimitive (assocDigraph A) := by
  constructor
  · intro hprim
    cases n with
    | zero => exact ⟨1, by omega, fun u => Fin.elim0 u⟩
    | succ n' =>
      have hsc : StronglyConnected (assocDigraph A) := by
        intro u v
        obtain ⟨k, _, hall⟩ := hprim v
        exact ⟨k, (supportSet_iff_hasWalk A k v u).mp (hall u)⟩
      have hjp : DigraphJPrim (assocDigraph A) ⟨0, Nat.zero_lt_succ _⟩ := by
        obtain ⟨k, hk, hall⟩ := hprim ⟨0, Nat.zero_lt_succ _⟩
        exact ⟨k, hk, fun u => (supportSet_iff_hasWalk A k _ u).mp (hall u)⟩
      exact digraph_primitive_of_sc_jprim hsc hjp
  · intro ⟨k, hk, hall⟩ j
    exact ⟨k, hk, fun u => (supportSet_iff_hasWalk A k j u).mpr (hall u j)⟩

/-- Converting a digraph `D` to a `(0, 1)`-matrix (`d = 1` tensor) over any `PosSemiring R`. -/
noncomputable def digraphToTensor (R : Type) [PosSemiring R] {n : Nat} (D : Digraph n) :
    Tensor R 1 n :=
  fun u g =>
    @ite _ (D u (g ⟨0, Nat.zero_lt_one⟩)) (Classical.propDecidable _)
      PosSemiring.one PosSemiring.zero

theorem assocDigraph_digraphToTensor (R : Type) [PosSemiring R] {n : Nat} (D : Digraph n) :
    assocDigraph (digraphToTensor R D) = D := by
  funext u v
  apply propext
  simp only [assocDigraph, majMat, digraphToTensor]
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => PosSemiring.one_pos⟩
  · rename_i h; exact ⟨fun hp => absurd hp PosSemiring.zero_not_pos, fun hd => absurd hd h⟩

/-- Exact equivalence between `InRj R 1 n j k` and digraphs on `Fin n`. -/
theorem inRj_iff_digraph (R : Type) [PosSemiring R] {n : Nat} (j : Fin n) (k : Nat) :
    InRj R 1 n j k ↔
      ∃ D : Digraph n, ¬ DigraphPrimitive D ∧ DigraphJPrimDeg D j k := by
  constructor
  · intro ⟨A, hnp, hk, hall, hmin⟩
    refine ⟨assocDigraph A, ?_, hk, ?_, ?_⟩
    · intro hp; exact hnp ((isPrimitive_iff_digraphPrimitive A).mpr hp)
    · intro u; exact (supportSet_iff_hasWalk A k j u).mp (hall u)
    · intro t ht1 htk
      obtain ⟨u, hu⟩ := hmin t ht1 htk
      exact ⟨u, fun hw => hu ((supportSet_iff_hasWalk A t j u).mpr hw)⟩
  · intro ⟨D, hnp, hk, hall, hmin⟩
    refine ⟨digraphToTensor R D, ?_, hk, ?_, ?_⟩
    · intro hp
      rw [isPrimitive_iff_digraphPrimitive, assocDigraph_digraphToTensor] at hp
      exact hnp hp
    · intro u
      rw [supportSet_iff_hasWalk, assocDigraph_digraphToTensor]
      exact hall u
    · intro t ht1 htk
      obtain ⟨u, hu⟩ := hmin t ht1 htk
      refine ⟨u, fun hs => hu ?_⟩
      rwa [supportSet_iff_hasWalk, assocDigraph_digraphToTensor] at hs

-- ============================================================================
-- Section 3: Finite Subsets, Induced Subdigraphs, and SCC Decomposition
-- ============================================================================

/-- Noncomputable decidable boolean for any proposition. -/
noncomputable def pdec (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

theorem pdec_true_iff (P : Prop) : pdec P = true ↔ P := by
  simp only [pdec, decide_eq_true_eq]

/-- Filtered list of vertices in `Fin n` satisfying `P`. -/
noncomputable def finList {n : Nat} (P : Fin n → Prop) : List (Fin n) :=
  (List.finRange n).filter (fun x => pdec (P x))

theorem mem_finList_iff {n : Nat} (P : Fin n → Prop) (x : Fin n) :
    x ∈ finList P ↔ P x := by
  simp only [finList, List.mem_filter, List.mem_finRange, true_and, pdec_true_iff]

theorem finList_nodup {n : Nat} (P : Fin n → Prop) : (finList P).Nodup :=
  (List.nodup_finRange n).filter _

/-- Cardinality of `{x : Fin n | P x}`. -/
noncomputable def finCard {n : Nat} (P : Fin n → Prop) : Nat :=
  (finList P).length

/-- Helper: cardinality of a sublist of a nodup list. -/
theorem length_filter_le {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length :=
  List.length_filter_le p l

theorem finCard_le {n : Nat} (P : Fin n → Prop) : finCard P ≤ n := by
  have h := length_filter_le (fun x => pdec (P x)) (List.finRange n)
  simpa [finCard, finList, List.length_finRange] using h

theorem length_filter_mono {α : Type} {p q : α → Bool} (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl 0
  | a :: t => by
    simp only [List.filter]
    cases hp : p a
    · cases hq : q a
      · exact length_filter_mono h t
      · exact Nat.le_trans (length_filter_mono h t) (Nat.le_succ _)
    · have hq : q a = true := h a hp
      rw [hq]
      exact Nat.succ_le_succ (length_filter_mono h t)

theorem length_filter_lt {α : Type} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (∃ x ∈ l, q x = true ∧ p x = false) →
      (l.filter p).length < (l.filter q).length
  | [], ⟨_, hx, _⟩ => by cases hx
  | a :: t, ⟨x, hx, hqx, hpx⟩ => by
    simp only [List.filter]
    cases List.mem_cons.mp hx with
    | inl hxa =>
      subst hxa
      rw [hpx, hqx]
      exact Nat.lt_succ_of_le (length_filter_mono h t)
    | inr hxt =>
      have ih := length_filter_lt h t ⟨x, hxt, hqx, hpx⟩
      cases hp : p a
      · cases hq : q a
        · exact ih
        · exact Nat.lt_trans ih (Nat.lt_succ_self _)
      · have hq : q a = true := h a hp
        rw [hq]
        exact Nat.succ_lt_succ ih

theorem finCard_mono {n : Nat} {P Q : Fin n → Prop} (h : ∀ x, P x → Q x) :
    finCard P ≤ finCard Q := by
  apply length_filter_mono
  intro x hx
  exact (pdec_true_iff _).mpr (h x ((pdec_true_iff _).mp hx))

theorem finCard_lt {n : Nat} {P Q : Fin n → Prop}
    (h : ∀ x, P x → Q x) (hex : ∃ x, Q x ∧ ¬ P x) :
    finCard P < finCard Q := by
  apply length_filter_lt
  · intro x hx
    exact (pdec_true_iff _).mpr (h x ((pdec_true_iff _).mp hx))
  · obtain ⟨x, hqx, hnpx⟩ := hex
    refine ⟨x, List.mem_finRange x, (pdec_true_iff _).mpr hqx, ?_⟩
    cases hp : pdec (P x)
    · rfl
    · exact absurd ((pdec_true_iff _).mp hp) hnpx

theorem finCard_pos_of_exists {n : Nat} {P : Fin n → Prop} (hex : ∃ x, P x) :
    1 ≤ finCard P := by
  have hlt : finCard (fun _ : Fin n => False) < finCard P :=
    finCard_lt (fun _ hf => False.elim hf) (let ⟨x, hx⟩ := hex; ⟨x, hx, id⟩)
  omega

theorem finCard_lt_n_of_exists_not {n : Nat} {P : Fin n → Prop} (hex : ∃ x, ¬ P x) :
    finCard P < n := by
  have hlt : finCard P < finCard (fun _ : Fin n => True) :=
    finCard_lt (fun _ _ => trivial) (let ⟨x, hx⟩ := hex; ⟨x, trivial, hx⟩)
  have htop : finCard (fun _ : Fin n => True) ≤ n := finCard_le _
  omega

theorem finCard_eq_n_imp_all {n : Nat} {P : Fin n → Prop} (heq : finCard P = n) :
    ∀ x : Fin n, P x := by
  intro x
  by_cases hx : P x
  · exact hx
  · have hlt := finCard_lt_n_of_exists_not ⟨x, hx⟩
    omega

/-- Any nodup list of elements of `Fin n` has length `<= n`, and more generally
    `<= finCard P` if all elements satisfy `P`. -/
theorem nodup_length_le_finCard {n : Nat} {P : Fin n → Prop} :
    ∀ l : List (Fin n), l.Nodup → (∀ x ∈ l, P x) → l.length ≤ finCard P := by
  intro l hnd hall
  -- Prove by counting: l.length <= (finList P).length via List.Nodup.sublist or induction
  have hsub : ∀ x ∈ l, x ∈ finList P := fun x hx => (mem_finList_iff P x).mpr (hall x hx)
  -- General lemma: if l1 is Nodup and every element of l1 is in l2, then l1.length <= l2.length
  suffices ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
      l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length by
    exact this l (finList P) hnd hsub
  intro α _ l1
  induction l1 with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a t ih =>
    intro l2 hnd hmem
    have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
    have ha2 : a ∈ l2 := hmem a (List.mem_cons_self ..)
    -- Remove one occurrence of a from l2 using erase
    have hsub2 : ∀ x ∈ t, x ∈ l2.erase a := by
      intro x hxt
      have hne : x ≠ a := fun h => hna (h ▸ hxt)
      exact (List.mem_erase_of_ne hne).mpr (hmem x (List.mem_cons_of_mem a hxt))
    have hle := ih (l2.erase a) hndt hsub2
    have herase : (l2.erase a).length + 1 = l2.length := by
      rw [List.length_erase_of_mem ha2]
      have hpos : l2.length ≥ 1 := List.length_pos_of_mem ha2
      omega
    simp only [List.length_cons]
    omega

/-- If a list `l` of vertices has `l.length > finCard P` and all elements satisfy `P`,
    then `l` is not Nodup (pigeonhole principle). -/
theorem not_nodup_of_finCard_lt {n : Nat} {P : Fin n → Prop} (l : List (Fin n))
    (hall : ∀ x ∈ l, P x) (hlt : finCard P < l.length) : ¬ l.Nodup := by
  intro hnd
  have hle := nodup_length_le_finCard l hnd hall
  omega

/-- Shortest-walk-to-target-set bound:
    If `u` has a walk to some vertex in `T`, then `u` has a walk of length `<= finCard (fun x => ¬ T x)`
    to some vertex in `T` (in particular, `<= n - finCard T`!). -/
theorem shortest_walk_to_set {n : Nat} {D : Digraph n} (T : Fin n → Prop) {u : Fin n}
    (hex : ∃ k : Nat, ∃ v : Fin n, T v ∧ HasWalk D k u v) :
    ∃ k : Nat, k ≤ finCard (fun x => ¬ T x) ∧ ∃ v : Fin n, T v ∧ HasWalk D k u v := by
  -- Use well-ordering on Nat to pick the MINIMUM k such that ∃ v, T v ∧ HasWalk D k u v
  classical
  have hmin : ∃ k : Nat, (∃ v : Fin n, T v ∧ HasWalk D k u v) ∧
      ∀ k' < k, ¬ ∃ v : Fin n, T v ∧ HasWalk D k' u v := by
    obtain ⟨k0, hk0⟩ := hex
    -- Strong induction on k0
    suffices ∀ m, (∃ v : Fin n, T v ∧ HasWalk D m u v) →
        ∃ k : Nat, (∃ v : Fin n, T v ∧ HasWalk D k u v) ∧
          ∀ k' < k, ¬ ∃ v : Fin n, T v ∧ HasWalk D k' u v from this k0 hk0
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hlt : ∃ k' < m, ∃ v : Fin n, T v ∧ HasWalk D k' u v
      · obtain ⟨k', hk'm, hk'⟩ := hlt
        exact ih k' hk'm hk'
      · refine ⟨m, hm, fun k' hk'm hex' => hlt ⟨k', hk'm, hex'⟩⟩
  obtain ⟨k, ⟨v, hTv, hw⟩, hmink⟩ := hmin
  refine ⟨k, ?_, v, hTv, hw⟩
  -- Extract the list of the first k vertices of the walk hw (all of them satisfy ¬ T x!)
  -- and show they are Nodup (otherwise we could shortcut to a strictly shorter walk!).
  suffices ∀ {m : Nat} {x y : Fin n} (w : HasWalk D m x y),
      (∀ k' < m, ¬ ∃ v' : Fin n, T v' ∧ HasWalk D k' x v') →
      T y → m ≤ finCard (fun z => ¬ T z) by
    exact this hw hmink hTv
  -- Prove by extracting the prefix vertex list of length m:
  intro m x y w hminx hTy
  have hlist2 : ∀ {m : Nat} {a b : Fin n} (w : HasWalk D m a b),
      (∀ k' < m, ¬ ∃ v' : Fin n, T v' ∧ HasWalk D k' a v') →
      T b →
      ∃ vs : List (Fin n), vs.length = m ∧ vs.Nodup ∧ (∀ z ∈ vs, ¬ T z) ∧
        (∀ z ∈ vs, ∃ r : Nat, r ≤ m ∧ HasWalk D r z b) := by
    intro m
    induction m with
    | zero =>
      intro a b w _ _
      refine ⟨[], rfl, List.nodup_nil, ?_, ?_⟩
      · intro _ h; cases h
      · intro _ h; cases h
    | succ m ih =>
      intro a b w hmina hTb
      cases w with
      | cons he w' =>
        rename_i c
        have hnTa : ¬ T a := fun hTa => hmina 0 (Nat.zero_lt_succ m) ⟨a, hTa, HasWalk.nil a⟩
        have hminc : ∀ k' < m, ¬ ∃ v' : Fin n, T v' ∧ HasWalk D k' c v' := by
          intro k' hk' ⟨v', hTv', hw'⟩
          exact hmina (k' + 1) (Nat.succ_lt_succ hk') ⟨v', hTv', HasWalk.cons he hw'⟩
        obtain ⟨vs, hlen, hnd, hnotT, hreach⟩ := ih w' hminc hTb
        have hna : a ∉ vs := by
          intro hamem
          obtain ⟨r, hrm, hwr⟩ := hreach a hamem
          exact hmina r (Nat.lt_succ_of_le hrm) ⟨b, hTb, hwr⟩
        refine ⟨a :: vs, by simp [hlen], List.nodup_cons.mpr ⟨hna, hnd⟩, ?_, ?_⟩
        · intro z hz
          cases List.mem_cons.mp hz with
          | inl hza => subst hza; exact hnTa
          | inr hzv => exact hnotT z hzv
        · intro z hz
          cases List.mem_cons.mp hz with
          | inl hza => subst hza; exact ⟨m + 1, Nat.le_refl _, HasWalk.cons he w'⟩
          | inr hzv =>
            obtain ⟨r, hrm, hwr⟩ := hreach z hzv
            exact ⟨r, Nat.le_succ_of_le hrm, hwr⟩
  obtain ⟨vs, hlen, hnd, hnotT, _⟩ := hlist2 w hminx hTy
  rw [← hlen]
  exact nodup_length_le_finCard vs hnd hnotT

/-- Complement cardinality: `finCard P + finCard (fun x => ¬ P x) = n`. -/
theorem finCard_add_not {n : Nat} (P : Fin n → Prop) :
    finCard P + finCard (fun x => ¬ P x) = n := by
  have h : ∀ l : List (Fin n),
      (l.filter (fun x => pdec (P x))).length +
      (l.filter (fun x => pdec (¬ P x))).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter, List.length_cons]
      by_cases ha : P a
      · have h1 : pdec (P a) = true := (pdec_true_iff _).mpr ha
        have h2 : pdec (¬ P a) = false := by
          cases hb : pdec (¬ P a)
          · rfl
          · exact absurd ha ((pdec_true_iff _).mp hb)
        rw [h1, h2]
        simp only [List.length_cons]
        omega
      · have h1 : pdec (P a) = false := by
          cases hb : pdec (P a)
          · rfl
          · exact absurd ((pdec_true_iff _).mp hb) ha
        have h2 : pdec (¬ P a) = true := (pdec_true_iff _).mpr ha
        rw [h1, h2]
        simp only [List.length_cons]
        omega
  have hfin := h (List.finRange n)
  simpa [finCard, finList, List.length_finRange] using hfin

/-- Induced subdigraph on `{x : Fin n | P x}`, indexed by `Fin (finCard P)`. -/
noncomputable def subEmb {n : Nat} (P : Fin n → Prop) (i : Fin (finCard P)) : Fin n :=
  (finList P).get i

theorem subEmb_prop {n : Nat} (P : Fin n → Prop) (i : Fin (finCard P)) :
    P (subEmb P i) :=
  (mem_finList_iff P _).mp (List.get_mem (finList P) i)

theorem nodup_get_inj {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i1 i2 : Fin l.length}, l.get i1 = l.get i2 → i1 = i2
  | [], _, i1, _, _ => Fin.elim0 i1
  | a :: t, hnd, ⟨0, _⟩, ⟨0, _⟩, _ => rfl
  | a :: t, hnd, ⟨0, _⟩, ⟨j + 1, hj⟩, heq => by
    have ⟨hna, _⟩ := List.nodup_cons.mp hnd
    have hmem : t.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩ ∈ t := List.get_mem t _
    have ha : a = t.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩ := heq
    exact absurd (ha ▸ hmem) hna
  | a :: t, hnd, ⟨i + 1, hi⟩, ⟨0, _⟩, heq => by
    have ⟨hna, _⟩ := List.nodup_cons.mp hnd
    have hmem : t.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩ ∈ t := List.get_mem t _
    have ha : a = t.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩ := heq.symm
    exact absurd (ha ▸ hmem) hna
  | a :: t, hnd, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, heq => by
    have ⟨_, hndt⟩ := List.nodup_cons.mp hnd
    have hij := nodup_get_inj hndt (i1 := ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
      (i2 := ⟨j, Nat.lt_of_succ_lt_succ hj⟩) heq
    exact Fin.ext (congrArg Nat.succ (congrArg Fin.val hij))

theorem subEmb_inj {n : Nat} (P : Fin n → Prop) {i1 i2 : Fin (finCard P)}
    (h : subEmb P i1 = subEmb P i2) : i1 = i2 :=
  nodup_get_inj (finList_nodup P) h

theorem subEmb_surj {n : Nat} (P : Fin n → Prop) {x : Fin n} (hx : P x) :
    ∃ i : Fin (finCard P), subEmb P i = x := by
  have hmem : x ∈ finList P := (mem_finList_iff P x).mpr hx
  obtain ⟨i, hi⟩ := List.get_of_mem hmem
  exact ⟨i, hi⟩

noncomputable def inducedDigraph {n : Nat} (D : Digraph n) (P : Fin n → Prop) :
    Digraph (finCard P) :=
  fun i1 i2 => D (subEmb P i1) (subEmb P i2)

theorem hasWalk_induced_to_full {n : Nat} {D : Digraph n} {P : Fin n → Prop}
    {k : Nat} {i1 i2 : Fin (finCard P)}
    (hw : HasWalk (inducedDigraph D P) k i1 i2) :
    HasWalk D k (subEmb P i1) (subEmb P i2) := by
  induction hw with
  | nil _ => exact HasWalk.nil _
  | cons he _ ih => exact HasWalk.cons he ih

/-- If `P` is closed under outgoing edges of `D`, then any walk in `D` starting in `P`
    lifts to a walk in `inducedDigraph D P`. -/
theorem hasWalk_full_to_induced {n : Nat} {D : Digraph n} {P : Fin n → Prop}
    (hclosed : ∀ u v : Fin n, P u → D u v → P v) :
    ∀ {k : Nat} {i1 i2 : Fin (finCard P)},
      HasWalk D k (subEmb P i1) (subEmb P i2) →
      HasWalk (inducedDigraph D P) k i1 i2
  | 0, i1, i2, hw => by
    have heq := HasWalk.zero_iff.mp hw
    have hi : i1 = i2 := subEmb_inj P heq
    subst hi
    exact HasWalk.nil i1
  | k + 1, i1, i2, hw => by
    cases hw with
    | cons he hw' =>
      rename_i w
      have hPw : P w := hclosed (subEmb P i1) w (subEmb_prop P i1) he
      obtain ⟨iw, hiw⟩ := subEmb_surj P hPw
      rw [← hiw] at he hw'
      exact HasWalk.cons he (hasWalk_full_to_induced hclosed hw')

/-- SCC Decomposition Lemma (Proposition 4.6 structure):
    If `D` on `Fin n` is NOT primitive and has `DigraphJPrimDeg D j K`,
    then `V1 = {v | Reachable D j v}` has size `s` with `1 <= s <= n - 1`,
    the induced subdigraph `D1 = inducedDigraph D V1` is strongly connected and primitive,
    and there is `j1 : Fin s` with `subEmb V1 j1 = j` such that:
      (1) For every `t`, `(∀ u, HasWalk D t u j) → (∀ x, HasWalk D1 t x j1)`
          (so `gamma_j(D1) <= K`), and
      (2) For every `L >= 1`, if `(∀ x y, HasWalk D1 L x y)` then `K <= (n - s) + L`! -/
theorem scc_decomposition {n : Nat} {D : Digraph n} {j : Fin n} {K : Nat}
    (hnp : ¬ DigraphPrimitive D) (hdeg : DigraphJPrimDeg D j K) :
    ∃ (s : Nat) (D1 : Digraph s) (j1 : Fin s),
      1 ≤ s ∧ s ≤ n - 1 ∧
      StronglyConnected D1 ∧
      DigraphPrimitive D1 ∧
      (∀ x : Fin s, HasWalk D1 K x j1) ∧
      (∀ L : Nat, L ≥ 1 → (∀ x y : Fin s, HasWalk D1 L x y) → K ≤ (n - s) + L) := by
  let V1 : Fin n → Prop := fun v => Reachable D j v
  have hjV1 : V1 j := Reachable.refl D j
  have hclosed : ∀ u v : Fin n, V1 u → D u v → V1 v := by
    intro u v hu he
    exact hu.trans ⟨1, HasWalk.cons he (HasWalk.nil v)⟩
  -- V1 is a proper subset of Fin n (otherwise D is strongly connected + j-primitive => primitive!)
  have hproper : ∃ x : Fin n, ¬ V1 x := by
    by_cases hall : ∀ x : Fin n, V1 x
    · exfalso
      apply hnp
      apply digraph_primitive_of_sc_jprim (j := j)
      · intro u v
        have hu : Reachable D u j := ⟨K, hdeg.2.1 u⟩
        exact hu.trans (hall v)
      · exact ⟨K, hdeg.1, hdeg.2.1⟩
    · classical
      exact Classical.not_forall.mp hall
  have hs_pos : 1 ≤ finCard V1 := finCard_pos_of_exists ⟨j, hjV1⟩
  have hs_lt : finCard V1 < n := finCard_lt_n_of_exists_not hproper
  obtain ⟨j1, hj1⟩ := subEmb_surj V1 hjV1
  let D1 := inducedDigraph D V1
  -- D1 is j1-primitive at K
  have hD1_K : ∀ x : Fin (finCard V1), HasWalk D1 K x j1 := by
    intro x
    have hw : HasWalk D K (subEmb V1 x) (subEmb V1 j1) := by
      rw [hj1]; exact hdeg.2.1 (subEmb V1 x)
    exact hasWalk_full_to_induced hclosed hw
  -- D1 is strongly connected
  have hD1_sc : StronglyConnected D1 := by
    intro x y
    have hx_j1 : Reachable D1 x j1 := ⟨K, hD1_K x⟩
    have hj_y : Reachable D (subEmb V1 j1) (subEmb V1 y) := by
      rw [hj1]; exact subEmb_prop V1 y
    rcases hj_y with ⟨len, hw⟩
    have hj1_y : Reachable D1 j1 y := ⟨len, hasWalk_full_to_induced hclosed hw⟩
    exact hx_j1.trans hj1_y
  -- D1 is primitive by Proposition 4.4
  have hD1_prim : DigraphPrimitive D1 :=
    digraph_primitive_of_sc_jprim hD1_sc ⟨K, hdeg.1, hD1_K⟩
  refine ⟨finCard V1, D1, j1, hs_pos, by omega, hD1_sc, hD1_prim, hD1_K, ?_⟩
  -- Now prove: if ∀ x y, HasWalk D1 L x y (with L >= 1), then K <= (n - s) + L
  intro L hL hD1_L
  -- Show ∀ u : Fin n, HasWalk D ((n - finCard V1) + L) u j
  have hall_comb : ∀ u : Fin n, HasWalk D ((n - finCard V1) + L) u j := by
    intro u
    -- u can reach V1 (since u has a walk of length K to j ∈ V1)
    have hreach_V1 : ∃ k : Nat, ∃ v : Fin n, V1 v ∧ HasWalk D k u v :=
      ⟨K, j, hjV1, hdeg.2.1 u⟩
    obtain ⟨d, hd_le, v, hVv, hw_uv⟩ := shortest_walk_to_set V1 hreach_V1
    have hcomp : finCard (fun x => ¬ V1 x) = n - finCard V1 := by
      have := finCard_add_not V1; omega
    rw [hcomp] at hd_le
    obtain ⟨iv, hiv⟩ := subEmb_surj V1 hVv
    -- Need walk of length ((n - finCard V1) + L - d) from iv to j1 in D1.
    -- Since d <= n - finCard V1, ((n - finCard V1) + L - d) >= L!
    have hrem_ge : (n - finCard V1) + L - d ≥ L := by omega
    have hD1_rem : HasWalk D1 ((n - finCard V1) + L - d) iv j1 :=
      hasWalk_all_mono hL (fun x => hD1_L x j1) _ hrem_ge iv
    have hw_vj : HasWalk D ((n - finCard V1) + L - d) v j := by
      rw [← hiv, ← hj1]
      exact hasWalk_induced_to_full hD1_rem
    have htot := hw_uv.append hw_vj
    have hlen_eq : d + ((n - finCard V1) + L - d) = (n - finCard V1) + L := by omega
    rwa [hlen_eq] at htot
  -- By minimality of K in DigraphJPrimDeg D j K:
  by_cases hle : K ≤ (n - finCard V1) + L
  · exact hle
  · exfalso
    have hlt : (n - finCard V1) + L < K := by omega
    obtain ⟨u, hu⟩ := hdeg.2.2 ((n - finCard V1) + L) (by omega) hlt
    exact hu (hall_comb u)

-- ============================================================================
-- Section 4: Simple Cycles, Dulmage-Mendelsohn Bound, and Wielandt Bound
-- ============================================================================

/-- A simple cycle of length `p >= 1` in `D` is a list `C` of `p` distinct vertices
    with edges `C[i] -> C[(i + 1) % p]` for all `i < p`. -/
structure SimpleCycle {n : Nat} (D : Digraph n) where
  verts : List (Fin n)
  nonempty : verts.length ≥ 1
  nodup : verts.Nodup
  edges : ∀ i : Fin verts.length,
    D (verts.get i) (verts.get ⟨(i.val + 1) % verts.length, Nat.mod_lt _ (by omega)⟩)

/-- From any vertex on a simple cycle `C` of length `p`, we can walk `t` steps along `C`. -/
theorem SimpleCycle.walk_along {n : Nat} {D : Digraph n} (C : SimpleCycle D)
    (i : Fin C.verts.length) :
    ∀ t : Nat,
      HasWalk D t (C.verts.get i)
        (C.verts.get ⟨(i.val + t) % C.verts.length, Nat.mod_lt _ C.nonempty⟩)
  | 0 => by
    have heq : (i.val + 0) % C.verts.length = i.val := by
      rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    have hfin : (⟨(i.val + 0) % C.verts.length, Nat.mod_lt _ C.nonempty⟩ : Fin C.verts.length) = i :=
      Fin.ext heq
    rw [hfin]
    exact HasWalk.nil _
  | t + 1 => by
    have h1 := C.edges i
    let i' : Fin C.verts.length := ⟨(i.val + 1) % C.verts.length, Nat.mod_lt _ C.nonempty⟩
    have hrest := C.walk_along i' t
    have hmod : (i'.val + t) % C.verts.length = (i.val + (t + 1)) % C.verts.length := by
      show ((i.val + 1) % C.verts.length + t) % C.verts.length = _
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 t]
    have hfin : (⟨(i'.val + t) % C.verts.length, Nat.mod_lt _ C.nonempty⟩ : Fin C.verts.length) =
                ⟨(i.val + (t + 1)) % C.verts.length, Nat.mod_lt _ C.nonempty⟩ := Fin.ext hmod
    rw [hfin] at hrest
    exact HasWalk.cons h1 hrest

/-- Every vertex on a simple cycle `C` has a closed walk of length `C.verts.length`. -/
theorem SimpleCycle.closed_walk {n : Nat} {D : Digraph n} (C : SimpleCycle D)
    (i : Fin C.verts.length) :
    HasWalk D C.verts.length (C.verts.get i) (C.verts.get i) := by
  have hw := C.walk_along i C.verts.length
  have hmod : (i.val + C.verts.length) % C.verts.length = i.val := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  have hfin : (⟨(i.val + C.verts.length) % C.verts.length, Nat.mod_lt _ C.nonempty⟩ : Fin C.verts.length) = i :=
    Fin.ext hmod
  rwa [hfin] at hw

/-- Dulmage-Mendelsohn Bound (1964), proved 100% from first principles:
    If `D` is a primitive digraph on `Fin s` (`s >= 2`) containing a simple cycle `C`
    of length `p` (`1 <= p <= s`), then for ALL `L >= s + p * (s - 2)` and ALL `u, v : Fin s`,
    `HasWalk D L u v`! -/
theorem dulmage_mendelsohn {s : Nat} {D : Digraph s} (hs : s ≥ 2)
    (hprim : DigraphPrimitive D) (C : SimpleCycle D) :
    ∀ L : Nat, L ≥ s + C.verts.length * (s - 2) → ∀ u v : Fin s, HasWalk D L u v := by
  let p := C.verts.length
  have hp_pos : p ≥ 1 := C.nonempty
  have hp_le : p ≤ s := by
    have h := nodup_length_le_finCard (P := fun _ : Fin s => True) C.verts C.nodup (fun _ _ => trivial)
    exact Nat.le_trans h (finCard_le _)
  -- Step 1: For any vertex x on C, R_t(x) := {w | HasWalk D t x w} satisfies
  --         R_t(x) ⊆ R_{t + p}(x), and R_{(s-1)*p}(x) = all of Fin s!
  have hR_all : ∀ i : Fin C.verts.length, ∀ w : Fin s, HasWalk D ((s - 1) * p) (C.verts.get i) w := by
    intro i
    let x := C.verts.get i
    have hloop : HasWalk D p x x := C.closed_walk i
    have hmono : ∀ t w, HasWalk D t x w → HasWalk D (t + p) x w := by
      intro t w hw
      have h := hloop.append hw
      rwa [Nat.add_comm] at h
    -- If R_{k*p}(x) = R_{(k+1)*p}(x), then R_{k*p}(x) = R_{m*p}(x) for all m >= k,
    -- hence by primitivity R_{k*p}(x) = Fin s!
    have hstab : ∀ k : Nat,
        (∀ w, HasWalk D ((k + 1) * p) x w → HasWalk D (k * p) x w) →
        ∀ w, HasWalk D (k * p) x w := by
      intro k hstep
      have hrep : ∀ d : Nat, ∀ w, HasWalk D ((k + d) * p) x w → HasWalk D (k * p) x w := by
        intro d
        induction d with
        | zero => intro w hw; simpa using hw
        | succ d ih =>
          intro w hw
          -- Split walk of length (k + d + 1) * p = (k + d) * p + p into (k + d) * p followed by p
          -- Wait: easier to split into p followed by (k + d) * p? No, split at the END:
          -- A walk of length ((k + d) * p + p) from x to w visits some z at step (k + d) * p,
          -- Wait: by ih, HasWalk D (k * p) x z, then append walk of length p from z to w -> HasWalk D ((k+1)*p) x w -> HasWalk D (k*p) x w!
          have hsplit : ∀ {a b : Nat} {u v : Fin s}, HasWalk D (a + b) u v →
              ∃ z : Fin s, HasWalk D a u z ∧ HasWalk D b z v := by
            intro a
            induction a with
            | zero => intro b u v h; exact ⟨u, HasWalk.nil u, by simpa using h⟩
            | succ a iha =>
              intro b u v h
              rw [Nat.succ_add] at h
              cases h with
              | cons he h' =>
                obtain ⟨z, h1, h2⟩ := iha h'
                exact ⟨z, HasWalk.cons he h1, h2⟩
          have hmul : (k + (d + 1)) * p = (k + d) * p + p := by
            rw [← Nat.add_assoc, Nat.succ_mul]
          rw [hmul] at hw
          obtain ⟨z, h1, h2⟩ := hsplit hw
          have hz : HasWalk D (k * p) x z := ih z h1
          have hcomb : HasWalk D ((k + 1) * p) x w := by
            rw [Nat.succ_mul]; exact hz.append h2
          exact hstep w hcomb
      -- Now use primitivity: ∃ K >= 1 such that ∀ u v, HasWalk D K u v.
      -- Pick m = k + K, so m * p >= K, hence HasWalk D (m * p) x w for all w!
      obtain ⟨K, hK, hKall⟩ := hprim
      intro w
      have hge : (k + K) * p ≥ K := by
        have h1 : (k + K) * p ≥ K * 1 := Nat.mul_le_mul (by omega) hp_pos
        omega
      -- Every vertex has an out-neighbor (since K >= 1), so HasWalk D L x w for all L >= K!
      have hw_big : HasWalk D ((k + K) * p) x w :=
        hasWalk_all_mono hK (fun u => hKall u w) ((k + K) * p) hge x
      exact hrep K w hw_big
    -- Now prove finCard (R_{k*p}(x)) >= min(k + 1, s) by induction on k!
    have hgrow : ∀ k : Nat, finCard (fun w => HasWalk D (k * p) x w) ≥ min (k + 1) s := by
      intro k
      induction k with
      | zero =>
        have hpos : 1 ≤ finCard (fun w => HasWalk D (0 * p) x w) :=
          finCard_pos_of_exists ⟨x, by simpa using HasWalk.nil x⟩
        omega
      | succ k ih =>
        by_cases hfull : ∀ w, HasWalk D (k * p) x w
        · have hall1 : ∀ w, HasWalk D ((k + 1) * p) x w := by
            intro w
            rw [Nat.succ_mul]; exact hmono (k * p) w (hfull w)
          have hcard : finCard (fun w => HasWalk D ((k + 1) * p) x w) = s := by
            have hle := finCard_le (fun w => HasWalk D ((k + 1) * p) x w)
            have hge : finCard (fun _ : Fin s => True) ≤ finCard (fun w => HasWalk D ((k + 1) * p) x w) :=
              finCard_mono (fun w _ => hall1 w)
            have htop : finCard (fun _ : Fin s => True) = s := by
              have h := finCard_add_not (fun _ : Fin s => True)
              have h0 : finCard (fun _ : Fin s => ¬ True) = 0 := by
                have hle0 : finCard (fun _ : Fin s => ¬ True) ≤ 0 := by
                  simp only [finCard, finList]
                  have : (List.finRange s).filter (fun _ => pdec (¬ True)) = [] := by
                    apply List.filter_eq_nil_iff.mpr
                    intro a _; intro ht; exact ((pdec_true_iff _).mp ht) trivial
                  rw [this]; exact Nat.le_refl 0
                omega
              omega
            omega
          omega
        · -- Not all reached at k*p, so by contrapositive of hstab, there exists w in R_{(k+1)*p} \ R_{k*p}!
          have hex : ∃ w, HasWalk D ((k + 1) * p) x w ∧ ¬ HasWalk D (k * p) x w := by
            by_cases h : ∃ w, HasWalk D ((k + 1) * p) x w ∧ ¬ HasWalk D (k * p) x w
            · exact h
            · exfalso
              apply hfull
              apply hstab k
              intro w hw
              by_cases hkw : HasWalk D (k * p) x w
              · exact hkw
              · exact absurd ⟨w, hw, hkw⟩ h
          have hstrict : finCard (fun w => HasWalk D (k * p) x w) <
                         finCard (fun w => HasWalk D ((k + 1) * p) x w) := by
            apply finCard_lt _ hex
            intro w hw; rw [Nat.succ_mul]; exact hmono (k * p) w hw
          omega
    have hcard_s : finCard (fun w => HasWalk D ((s - 1) * p) x w) = s := by
      have h1 := hgrow (s - 1)
      have h2 := finCard_le (fun w => HasWalk D ((s - 1) * p) x w)
      omega
    exact finCard_eq_n_imp_all hcard_s
  -- Step 2: Every vertex in D has an out-neighbor (from hprim), so R_t(x) = Fin s => R_l(x) = Fin s for all l >= t.
  have hR_ge : ∀ i : Fin C.verts.length, ∀ t : Nat, t ≥ (s - 1) * p → ∀ v : Fin s,
      HasWalk D t (C.verts.get i) v := by
    intro i t ht v
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction d generalizing v with
    | zero => simpa using hR_all i v
    | succ d ih =>
      -- Every vertex v has an in-neighbor (from hprim: pick any u, walk of length K >= 1 from u to v)
      obtain ⟨K, hK, hKall⟩ := hprim
      have hkv : HasWalk D K v v := hKall v v
      -- Extract last edge of hkv: ∃ w, D w v
      have hin : ∃ w : Fin s, D w v := by
        suffices ∀ {m : Nat} {a b : Fin s}, m ≥ 1 → HasWalk D m a b → ∃ w, D w b from
          this hK hkv
        intro m
        induction m with
        | zero => intro _ _ hm; omega
        | succ m ihm =>
          intro a b _ hw
          cases hw with
          | cons he hw' =>
            cases m with
            | zero => cases hw'; exact ⟨a, he⟩
            | succ m' => exact ihm (by omega) hw'
      obtain ⟨w, hwv⟩ := hin
      have hw_prev := ih w (by omega)
      rw [Nat.add_succ]
      exact hw_prev.snoc hwv
  -- Step 3: For any u, v : Fin s and L >= s + p * (s - 2):
  -- Shortest path from u to C has length d <= s - p, to some C.verts.get i.
  intro L hL u v
  let inC : Fin s → Prop := fun z => z ∈ C.verts
  have hcard_inC : finCard inC = p := by
    have h1 : p ≤ finCard inC := nodup_length_le_finCard C.verts C.nodup (fun _ hx => hx)
    -- Also finList inC is Nodup and every element is in C.verts, so finCard inC <= p!
    have h2 : finCard inC ≤ p := by
      suffices ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
          l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length by
        exact this (finList inC) C.verts (finList_nodup inC) (fun x hx => (mem_finList_iff inC x).mp hx)
      intro α _ l1
      induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a t ih =>
        intro l2 hnd hmem
        have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
        have ha2 : a ∈ l2 := hmem a (List.mem_cons_self ..)
        have hsub2 : ∀ x ∈ t, x ∈ l2.erase a := by
          intro x hxt
          have hne : x ≠ a := fun h => hna (h ▸ hxt)
          exact (List.mem_erase_of_ne hne).mpr (hmem x (List.mem_cons_of_mem a hxt))
        have hle := ih (l2.erase a) hndt hsub2
        have herase : (l2.erase a).length + 1 = l2.length := by
          rw [List.length_erase_of_mem ha2]
          have hpos : l2.length ≥ 1 := List.length_pos_of_mem ha2
          omega
        simp only [List.length_cons]
        omega
    omega
  -- u can reach C (since D is primitive)
  obtain ⟨K, _, hKall⟩ := hprim
  have hx0 : C.verts.get ⟨0, hp_pos⟩ ∈ C.verts := List.get_mem C.verts ⟨0, hp_pos⟩
  obtain ⟨d, hd_le, c, hc_mem, hw_uc⟩ :=
    shortest_walk_to_set inC ⟨K, C.verts.get ⟨0, hp_pos⟩, hx0, hKall u _⟩
  have hcomp : finCard (fun z => ¬ inC z) = s - p := by
    have := finCard_add_not inC; omega
  rw [hcomp] at hd_le
  obtain ⟨ic, hic⟩ := List.get_of_mem hc_mem
  -- Now L - d >= (s - p) + p * (s - 1) - (s - p) = (s - 1) * p!
  have hrem_ge : L - d ≥ (s - 1) * p := by
    have hmul1 : (s - 1) * p = p * (s - 2) + p := by
      have : s - 1 = (s - 2) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    dsimp only [p] at hmul1 ⊢
    dsimp only [p] at hd_le
    omega
  have hw_cv : HasWalk D (L - d) c v := by
    rw [← hic]; exact hR_ge ic (L - d) hrem_ge v
  have htot := hw_uc.append hw_cv
  have hlen_eq : d + (L - d) = L := by omega
  rwa [hlen_eq] at htot

-- ============================================================================
-- Section 5: Simple Cycle Extraction, Divisibility Lemma, and Subcase 3b
-- ============================================================================

/-- Convert a walk of length `L` from `u` to `v` into a list of `L` vertices
    `[u, w_1, ..., w_{L-1}]` with consecutive edges and last edge to `v`. -/
theorem walkToList {n : Nat} {D : Digraph n} :
    ∀ {L : Nat} {u v : Fin n}, HasWalk D L u v →
      ∃ (vs : List (Fin n)) (hlen : vs.length = L),
        (∀ hL : L ≥ 1, vs.get ⟨0, by omega⟩ = u) ∧
        (∀ i : Fin L,
          if h : i.val + 1 < L then
            D (vs.get ⟨i.val, by omega⟩) (vs.get ⟨i.val + 1, by omega⟩)
          else
            D (vs.get ⟨i.val, by omega⟩) v)
  | 0, u, v, _ => ⟨[], rfl, fun h => by omega, fun i => Fin.elim0 i⟩
  | L + 1, u, v, HasWalk.cons he hw' => by
    rename_i w
    obtain ⟨vs', hlen', hhead', hedges'⟩ := walkToList hw'
    refine ⟨u :: vs', by simp [hlen'], fun _ => rfl, fun ⟨i, hi⟩ => ?_⟩
    cases i with
    | zero =>
      simp only []
      split
      · rename_i hlt
        have hL1 : L ≥ 1 := by omega
        have h0 := hhead' hL1
        simp only [List.get_eq_getElem, List.getElem_cons_zero, List.getElem_cons_succ]
        simp only [List.get_eq_getElem] at h0
        rw [h0]; exact he
      · rename_i hge
        have hL0 : L = 0 := by omega
        subst hL0
        cases hw'
        exact he
    | succ j =>
      have hjL : j < L := Nat.lt_of_succ_lt_succ hi
      have hsub := hedges' ⟨j, hjL⟩
      simp only []
      split
      · rename_i hlt
        have hj1 : j + 1 < L := by omega
        simp only [hj1, ↓reduceDIte] at hsub
        exact hsub
      · rename_i hge
        have hj1 : ¬ (j + 1 < L) := by omega
        simp only [hj1, ↓reduceDIte] at hsub
        exact hsub

/-- Extract a walk along a slice `a .. b` of a vertex list `vs` with consecutive edges. -/
theorem walk_of_list_slice {n : Nat} {D : Digraph n} (vs : List (Fin n))
    (hedges : ∀ i : Nat, (hi : i + 1 < vs.length) →
      D (vs.get ⟨i, by omega⟩) (vs.get ⟨i + 1, hi⟩)) :
    ∀ (d a : Nat) (h : a + d < vs.length),
      HasWalk D d (vs.get ⟨a, by omega⟩) (vs.get ⟨a + d, h⟩)
  | 0, a, h => HasWalk.nil _
  | d + 1, a, h => by
    have he := hedges a (by omega)
    have hrest := walk_of_list_slice vs hedges d (a + 1) (by omega)
    have hfin : (⟨a + 1 + d, by omega⟩ : Fin vs.length) = ⟨a + (d + 1), h⟩ :=
      Fin.ext (show a + 1 + d = a + (d + 1) by omega)
    rw [hfin] at hrest
    exact HasWalk.cons he hrest

/-- If a list `vs` is NOT Nodup, there exist indices `a < b < vs.length` with `vs[a] = vs[b]`. -/
theorem exists_dup_indices {α : Type} :
    ∀ (l : List α), ¬ l.Nodup →
      ∃ (a b : Nat) (hab : a < b) (hb : b < l.length),
        l.get ⟨a, Nat.lt_trans hab hb⟩ = l.get ⟨b, hb⟩
  | [], h => absurd List.nodup_nil h
  | x :: t, h => by
    by_cases hx : x ∈ t
    · obtain ⟨⟨j, hj⟩, heq⟩ := List.get_of_mem hx
      refine ⟨0, j + 1, Nat.zero_lt_succ j, Nat.succ_lt_succ hj, ?_⟩
      simpa using heq.symm
    · have hnt : ¬ t.Nodup := fun hnd => h (List.nodup_cons.mpr ⟨hx, hnd⟩)
      obtain ⟨a, b, hab, hb, heq⟩ := exists_dup_indices t hnt
      refine ⟨a + 1, b + 1, Nat.succ_lt_succ hab, Nat.succ_lt_succ hb, ?_⟩
      simpa using heq

/-- Divisibility lemma: if `d >= 2` divides the length of EVERY simple cycle in `D`,
    then `d` divides the length of EVERY closed walk in `D`! -/
theorem closedWalk_dvd_of_all_simpleCycles_dvd {n : Nat} {D : Digraph n} {d : Nat}
    (hall : ∀ C : SimpleCycle D, d ∣ C.verts.length) :
    ∀ (L : Nat) (u : Fin n), HasWalk D L u u → d ∣ L := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro u hw
    cases L with
    | zero => exact Nat.dvd_zero d
    | succ L' =>
      obtain ⟨vs, hlen, hhead, hedges⟩ := walkToList hw
      by_cases hnd : vs.Nodup
      · -- vs IS a simple cycle of length L' + 1!
        let C : SimpleCycle D := {
          verts := vs
          nonempty := by omega
          nodup := hnd
          edges := fun ⟨i, hi⟩ => by
            have hsub := hedges ⟨i, by omega⟩
            by_cases hlt : i + 1 < L' + 1
            · simp only [hlt, ↓reduceDIte] at hsub
              have hmod : (i + 1) % vs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
              have hfin : (⟨(i + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ : Fin vs.length) =
                          ⟨i + 1, by omega⟩ := Fin.ext hmod
              rw [hfin]
              exact hsub
            · simp only [hlt, ↓reduceDIte] at hsub
              have hi_last : i + 1 = vs.length := by omega
              have hmod : (i + 1) % vs.length = 0 := by rw [hi_last, Nat.mod_self]
              have hfin : (⟨(i + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ : Fin vs.length) =
                          ⟨0, by omega⟩ := Fin.ext hmod
              rw [hfin, hhead (by omega)]
              exact hsub
        }
        have hdvd := hall C
        rwa [hlen] at hdvd
      · -- vs has a repeated vertex vs[a] = vs[b] with a < b < L' + 1!
        obtain ⟨a, b, hab, hb, heq⟩ := exists_dup_indices vs hnd
        have hstep : ∀ i : Nat, (hi : i + 1 < vs.length) →
            D (vs.get ⟨i, by omega⟩) (vs.get ⟨i + 1, hi⟩) := by
          intro i hi
          have hsub := hedges ⟨i, by omega⟩
          have hlt : i + 1 < L' + 1 := by omega
          simp only [hlt, ↓reduceDIte] at hsub
          exact hsub
        -- Inner closed walk of length b - a >= 1 (and < L' + 1) from vs[a] to vs[a]:
        have hw_in_raw := walk_of_list_slice vs hstep (b - a) a (by omega)
        have hfin_b : (⟨a + (b - a), by omega⟩ : Fin vs.length) = ⟨b, hb⟩ :=
          Fin.ext (show a + (b - a) = b by omega)
        rw [hfin_b, ← heq] at hw_in_raw
        -- Outer closed walk of length (L' + 1) - (b - a) >= 1 (and < L' + 1) from u to u:
        have hw_0a := walk_of_list_slice vs hstep a 0 (by omega)
        have h0u : vs.get ⟨0, by omega⟩ = u := hhead (by omega)
        have hfin_a : (⟨0 + a, by omega⟩ : Fin vs.length) = ⟨a, by omega⟩ :=
          Fin.ext (show 0 + a = a by omega)
        rw [h0u, hfin_a] at hw_0a
        have hw_bL := walk_of_list_slice vs hstep (L' - b) b (by omega)
        have hfin_L : (⟨b + (L' - b), by omega⟩ : Fin vs.length) = ⟨L', by omega⟩ :=
          Fin.ext (show b + (L' - b) = L' by omega)
        rw [hfin_L] at hw_bL
        have hlast : D (vs.get ⟨L', by omega⟩) u := by
          have hsub := hedges ⟨L', by omega⟩
          have hnot : ¬ (L' + 1 < L' + 1) := by omega
          simp only [hnot, ↓reduceDIte] at hsub
          exact hsub
        have hw_out : HasWalk D (a + (L' - b) + 1) u u :=
          (hw_0a.append (heq ▸ hw_bL)).snoc hlast
        have hd1 : d ∣ (b - a) := ih (b - a) (by omega) _ hw_in_raw
        have hd2 : d ∣ (a + (L' - b) + 1) := ih (a + (L' - b) + 1) (by omega) u hw_out
        have hsum : (b - a) + (a + (L' - b) + 1) = L' + 1 := by omega
        rw [← hsum]
        exact Nat.dvd_add hd1 hd2

/-- If `d >= 2` divides the length of every simple cycle in `D` (on `Fin s`, `s >= 1`),
    then `D` is NOT primitive! -/
theorem not_primitive_of_all_simpleCycles_dvd {s : Nat} {D : Digraph s} (hs : s ≥ 1)
    {d : Nat} (hd : d ≥ 2) (hall : ∀ C : SimpleCycle D, d ∣ C.verts.length) :
    ¬ DigraphPrimitive D := by
  intro ⟨K, hK, hKall⟩
  let u0 : Fin s := ⟨0, hs⟩
  have hwK : HasWalk D K u0 u0 := hKall u0 u0
  have hwK1 : HasWalk D (K + 1) u0 u0 :=
    hasWalk_all_mono hK (fun u => hKall u u0) (K + 1) (by omega) u0
  have h1 : d ∣ K := closedWalk_dvd_of_all_simpleCycles_dvd hall K u0 hwK
  have h2 : d ∣ (K + 1) := closedWalk_dvd_of_all_simpleCycles_dvd hall (K + 1) u0 hwK1
  have hdiff : d ∣ (K + 1) - K := Nat.dvd_sub h2 h1
  have hone : (K + 1) - K = 1 := by omega
  rw [hone] at hdiff
  have hle : d ≤ 1 := Nat.le_of_dvd (by omega) hdiff
  omega

/-- Every closed walk of length `L >= 1` contains a simple cycle of length `<= L`. -/
theorem exists_simpleCycle_of_closedWalk {n : Nat} {D : Digraph n} :
    ∀ (L : Nat) (u : Fin n), L ≥ 1 → HasWalk D L u u →
      ∃ C : SimpleCycle D, C.verts.length ≤ L := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro u hL hw
    obtain ⟨vs, hlen, hhead, hedges⟩ := walkToList hw
    by_cases hnd : vs.Nodup
    · refine ⟨{
        verts := vs
        nonempty := by omega
        nodup := hnd
        edges := fun ⟨i, hi⟩ => by
          have hsub := hedges ⟨i, by omega⟩
          by_cases hlt : i + 1 < L
          · simp only [hlt, ↓reduceDIte] at hsub
            have hmod : (i + 1) % vs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
            have hfin : (⟨(i + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ : Fin vs.length) =
                        ⟨i + 1, by omega⟩ := Fin.ext hmod
            rw [hfin]; exact hsub
          · simp only [hlt, ↓reduceDIte] at hsub
            have hi_last : i + 1 = vs.length := by omega
            have hmod : (i + 1) % vs.length = 0 := by rw [hi_last, Nat.mod_self]
            have hfin : (⟨(i + 1) % vs.length, Nat.mod_lt _ (by omega)⟩ : Fin vs.length) =
                        ⟨0, by omega⟩ := Fin.ext hmod
            rw [hfin, hhead hL]; exact hsub
      }, by show vs.length ≤ L; omega⟩
    · obtain ⟨a, b, hab, hb, heq⟩ := exists_dup_indices vs hnd
      have hstep : ∀ i : Nat, (hi : i + 1 < vs.length) →
          D (vs.get ⟨i, by omega⟩) (vs.get ⟨i + 1, hi⟩) := by
        intro i hi
        have hsub := hedges ⟨i, by omega⟩
        have hlt : i + 1 < L := by omega
        simp only [hlt, ↓reduceDIte] at hsub
        exact hsub
      have hw_in := walk_of_list_slice vs hstep (b - a) a (by omega)
      have hfin_b : (⟨a + (b - a), by omega⟩ : Fin vs.length) = ⟨b, hb⟩ :=
        Fin.ext (show a + (b - a) = b by omega)
      rw [hfin_b, ← heq] at hw_in
      obtain ⟨C, hCle⟩ := ih (b - a) (by omega) _ (by omega) hw_in
      exact ⟨C, by omega⟩

/-- Every primitive digraph `D` on `Fin s` (`s >= 2`) has a shortest simple cycle `C`
    of length `p` with `1 <= p <= s - 1`. -/
theorem exists_shortest_simpleCycle {s : Nat} {D : Digraph s} (hs : s ≥ 2)
    (hprim : DigraphPrimitive D) :
    ∃ C : SimpleCycle D,
      1 ≤ C.verts.length ∧ C.verts.length ≤ s - 1 ∧
      ∀ C' : SimpleCycle D, C.verts.length ≤ C'.verts.length := by
  have ⟨K, hK, hKall⟩ := hprim
  obtain ⟨C0, _⟩ := exists_simpleCycle_of_closedWalk K ⟨0, by omega⟩ hK (hKall _ _)
  -- Minimize length of simple cycle via strong induction on C0.verts.length
  have hmin : ∀ m, (∃ C : SimpleCycle D, C.verts.length = m) →
      ∃ C : SimpleCycle D, ∀ C' : SimpleCycle D, C.verts.length ≤ C'.verts.length := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro ⟨C, hCm⟩
      by_cases hex : ∃ C' : SimpleCycle D, C'.verts.length < m
      · obtain ⟨C', hlt⟩ := hex
        exact ih C'.verts.length hlt ⟨C', rfl⟩
      · refine ⟨C, fun C' => ?_⟩
        by_cases hlt : C'.verts.length < m
        · exact absurd ⟨C', hlt⟩ hex
        · omega
  obtain ⟨C, hCmin⟩ := hmin C0.verts.length ⟨C0, rfl⟩
  have hCle : C.verts.length ≤ s := by
    have h := nodup_length_le_finCard (P := fun _ : Fin s => True) C.verts C.nodup (fun _ _ => trivial)
    exact Nat.le_trans h (finCard_le _)
  have hCne : C.verts.length ≠ s := by
    intro heq
    apply not_primitive_of_all_simpleCycles_dvd (by omega : s ≥ 1) (d := s) (by omega) _ hprim
    intro C'
    have h1 := hCmin C'
    have h2 : C'.verts.length ≤ s := by
      have h := nodup_length_le_finCard (P := fun _ : Fin s => True) C'.verts C'.nodup (fun _ _ => trivial)
      exact Nat.le_trans h (finCard_le _)
    have h3 : C'.verts.length = s := by omega
    rw [h3]
    exact Nat.dvd_refl s
  exact ⟨C, C.nonempty, by omega, hCmin⟩

/-- Wielandt's Bound (1950), immediate corollary of Dulmage-Mendelsohn:
    For any primitive digraph `D` on `Fin s` (`s >= 1`),
    `∀ L >= (s - 1)^2 + 1, ∀ u v, HasWalk D L u v`. -/
theorem wielandt_bound {s : Nat} {D : Digraph s} (hs : s ≥ 1)
    (hprim : DigraphPrimitive D) :
    ∀ L : Nat, L ≥ (s - 1) * (s - 1) + 1 → ∀ u v : Fin s, HasWalk D L u v := by
  by_cases hs1 : s = 1
  · subst hs1
    intro L hL u v
    have hu : u = ⟨0, by omega⟩ := Fin.ext (by omega)
    have hv : v = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hu; subst hv
    obtain ⟨K, hK, hKall⟩ := hprim
    -- On 1 vertex, K >= 1 walk 0 -> 0 must have edge 0 -> 0!
    have hloop : D ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      have hw := hKall ⟨0, by omega⟩ ⟨0, by omega⟩
      cases K with
      | zero => omega
      | succ K' =>
        cases hw with
        | @cons _ _ w _ he _ =>
          have hw0 : w = ⟨0, by omega⟩ := Fin.ext (by omega)
          rwa [hw0] at he
    suffices ∀ m : Nat, m ≥ 1 → HasWalk D m ⟨0, by omega⟩ ⟨0, by omega⟩ from this L hL
    intro m hm
    induction m with
    | zero => omega
    | succ m' ih =>
      cases m' with
      | zero => exact HasWalk.cons hloop (HasWalk.nil _)
      | succ m'' => exact HasWalk.cons hloop (ih (by omega))
  · have hs2 : s ≥ 2 := by omega
    obtain ⟨C, _, hp_le, _⟩ := exists_shortest_simpleCycle hs2 hprim
    intro L hL u v
    apply dulmage_mendelsohn hs2 hprim C L _ u v
    have hmul : C.verts.length * (s - 2) ≤ (s - 1) * (s - 2) := Nat.mul_le_mul_right (s - 2) hp_le
    have hquad : s + (s - 1) * (s - 2) = (s - 1) * (s - 1) + 1 := by
      have : s - 1 = (s - 2) + 1 := by omega
      calc s + (s - 1) * (s - 2)
          = (s - 1) + 1 + (s - 1) * (s - 2) := by omega
        _ = (s - 1) * (s - 2) + (s - 1) + 1 := by omega
        _ = (s - 1) * ((s - 2) + 1) + 1 := by rw [Nat.mul_add, Nat.mul_one]
        _ = (s - 1) * (s - 1) + 1 := by rw [← this]
    omega

-- ============================================================================
-- Section 6: Subcase 3c (p = s - 1, s >= 6) — Block-Counting Lower Bound
-- ============================================================================

/-- The two-adjacent-chords digraph `W_s^+` on `Fin s` (`s >= 4`):
    cycle `i -> (i + 1) % s`, plus chords `0 -> 2` and `1 -> 3`. -/
def wielandtPlus (s : Nat) : Digraph s :=
  fun u v =>
    v.val = (u.val + 1) % s ∨
    (u.val = 0 ∧ v.val = 2) ∨
    (u.val = 1 ∧ v.val = 3)

/-- Unwrapped block-counting invariant for `wielandtPlus s` (`s >= 4`):
    Every walk of length `L` from `u` to `v` uses some `r >= 0` chords such that
    `(u + L + r) % s = v`, and if `r >= 1`:
    - `u < 2 → u + L + r >= (r - 1) * s + 2`
    - `u >= 2 → u + L + r >= r * s + 2`. -/
theorem wielandtPlus_block_bound {s : Nat} (hs : s ≥ 4) :
    ∀ {L : Nat} {u v : Fin s}, HasWalk (wielandtPlus s) L u v →
      ∃ r : Nat,
        (u.val + L + r) % s = v.val ∧
        (r ≥ 1 → u.val < 2 → u.val + L + r ≥ (r - 1) * s + 2) ∧
        (r ≥ 1 → u.val ≥ 2 → u.val + L + r ≥ r * s + 2) := by
  intro L u v hw
  induction hw with
  | nil x =>
    exact ⟨0, by simp [Nat.mod_eq_of_lt x.isLt], fun h => by omega, fun h => by omega⟩
  | @cons k u w v he _ ih =>
    obtain ⟨r', hmod', hlt2', hge2'⟩ := ih
    rcases he with hstep | ⟨hu0, hw2⟩ | ⟨hu1, hw3⟩
    · -- +1 step: w.val = (u.val + 1) % s, chord count r = r'
      refine ⟨r', ?_, ?_, ?_⟩
      · have h1 : (u.val + (k + 1) + r') % s = ((u.val + 1) % s + k + r') % s := by
          have ha : u.val + (k + 1) + r' = (u.val + 1) + (k + r') := by omega
          have hb : (u.val + 1) % s + (k + r') = (u.val + 1) % s + k + r' := by omega
          rw [ha, ← hb, Nat.mod_add_mod]
        rw [h1, ← hstep]
        exact hmod'
      · intro hr hu2
        by_cases hu0 : u.val = 0
        · have hw1 : w.val = 1 := by rw [hstep, hu0]; exact Nat.mod_eq_of_lt (by omega)
          have h := hlt2' hr (by omega)
          omega
        · have hu1 : u.val = 1 := by omega
          have hw2 : w.val = 2 := by rw [hstep, hu1]; exact Nat.mod_eq_of_lt (by omega)
          have h := hge2' hr (by omega)
          have hle : (r' - 1) * s ≤ r' * s := Nat.mul_le_mul_right s (by omega)
          omega
      · intro hr hu2
        by_cases hulast : u.val + 1 < s
        · have hwv : w.val = u.val + 1 := by rw [hstep]; exact Nat.mod_eq_of_lt hulast
          have h := hge2' hr (by omega)
          omega
        · have hus : u.val = s - 1 := by omega
          have hw0 : w.val = 0 := by
            rw [hstep, hus]
            have hs1 : s - 1 + 1 = s := by omega
            rw [hs1, Nat.mod_self]
          have h := hlt2' hr (by omega)
          have hmul : r' * s = (r' - 1) * s + s := by
            have : r' = (r' - 1) + 1 := by omega
            conv => lhs; rw [this]
            rw [Nat.add_mul, Nat.one_mul]
          omega
    · -- +2 chord 0 -> 2: r = r' + 1
      refine ⟨r' + 1, ?_, ?_, ?_⟩
      · have heq : u.val + (k + 1) + (r' + 1) = w.val + k + r' := by omega
        rw [heq]; exact hmod'
      · intro _ _
        cases r' with
        | zero => omega
        | succ r'' =>
          have h := hge2' (by omega) (by omega)
          have hsub : r'' + 1 + 1 - 1 = r'' + 1 := by omega
          rw [hsub]
          omega
      · intro _ hu2; omega
    · -- +2 chord 1 -> 3: r = r' + 1
      refine ⟨r' + 1, ?_, ?_, ?_⟩
      · have heq : u.val + (k + 1) + (r' + 1) = w.val + k + r' := by omega
        rw [heq]; exact hmod'
      · intro _ _
        cases r' with
        | zero => omega
        | succ r'' =>
          have h := hge2' (by omega) (by omega)
          have hsub : r'' + 1 + 1 - 1 = r'' + 1 := by omega
          rw [hsub]
          omega
      · intro _ hu2; omega

/-- Key lower bound for `wielandtPlus s` (`s >= 4`):
    For EVERY `j : Fin s`, there is NO walk of length `s^2 - 3*s + 1` from `j` to `j`! -/
theorem wielandtPlus_no_walk_s2_3s_1 {s : Nat} (hs : s ≥ 4) (j : Fin s) :
    ¬ HasWalk (wielandtPlus s) (s * s - 3 * s + 1) j j := by
  intro hw
  obtain ⟨r, hmod, hlt2, hge2⟩ := wielandtPlus_block_bound hs hw
  -- Let L = s * s - 3 * s + 1. Note L + 3 * s = s * s + 1, so L % s = 1.
  let L := s * s - 3 * s + 1
  have hL_eq : L + 3 * s = s * s + 1 := by
    dsimp only [L]
    have h3 : 3 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
    omega
  -- From (j + L + r) % s = j, we get (L + r) % s = 0, so (1 + r) % s = 0, hence r >= s - 1!
  have hr_ge : r ≥ s - 1 := by
    have h1 : (j.val + (L + r)) % s = j.val := by
      have : j.val + (L + r) = j.val + L + r := by omega
      rw [this]; exact hmod
    have h2 : (L + r) % s = 0 := by
      by_cases h0 : (L + r) % s = 0
      · exact h0
      · exfalso
        have hlt := Nat.mod_lt (L + r) (by omega : s > 0)
        rw [Nat.add_mod] at h1
        rw [Nat.mod_eq_of_lt j.isLt] at h1
        by_cases hsum : j.val + (L + r) % s < s
        · rw [Nat.mod_eq_of_lt hsum] at h1; omega
        · have hsub : (j.val + (L + r) % s) % s = j.val + (L + r) % s - s := by
            have heq : j.val + (L + r) % s = (j.val + (L + r) % s - s) + s := by omega
            conv => lhs; rw [heq]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at h1; omega
    have hLmod : L % s = 1 := by
      have h3 : (L + 3 * s) % s = (s * s + 1) % s := congrArg (· % s) hL_eq
      rw [Nat.add_mul_mod_self_right] at h3
      have h4 : (s * s + 1) % s = 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [h3, h4]
    have hrmod : (1 + r % s) % s = 0 := by
      rw [Nat.add_mod, hLmod] at h2
      exact h2
    have hrmod_val : r % s = s - 1 := by
      have hlt := Nat.mod_lt r (by omega : s > 0)
      by_cases hr0 : r % s = s - 1
      · exact hr0
      · have hlt2 : 1 + r % s < s := by omega
        rw [Nat.mod_eq_of_lt hlt2] at hrmod
        omega
    have hle := Nat.mod_le r s
    omega
  -- Now derive a contradiction with L = s^2 - 3s + 1 in all 3 cases: j = 0, j = 1, j >= 2!
  have hP_ge : j.val + L + r ≥ r * s + j.val := by
    -- Notice P = j + L + r satisfies P % s = j.val, so P = q * s + j.val!
    have hP_div : j.val + L + r = ((j.val + L + r) / s) * s + j.val := by
      have := Nat.div_add_mod (j.val + L + r) s
      rw [hmod, Nat.mul_comm] at this
      omega
    by_cases hj2 : j.val < 2
    · have hb := hlt2 (by omega) hj2
      -- (j + L + r) >= (r - 1) * s + 2, and (j + L + r) = q * s + j with j < 2
      -- => q * s + j >= (r - 1) * s + 2 => q > r - 1 => q >= r!
      have hq : (j.val + L + r) / s ≥ r := by
        apply Classical.byContradiction
        intro hlt
        have hqle : (j.val + L + r) / s ≤ r - 1 := by omega
        have hmul : ((j.val + L + r) / s) * s ≤ (r - 1) * s := Nat.mul_le_mul_right s hqle
        omega
      have hmul : r * s ≤ ((j.val + L + r) / s) * s := Nat.mul_le_mul_right s hq
      omega
    · have hb := hge2 (by omega) (by omega)
      -- (j + L + r) >= r * s + 2, and (j + L + r) = q * s + j with j < s
      -- => q * s + j >= r * s + 2 => q >= r (since if q <= r - 1, q*s + j <= (r-1)*s + s - 1 < r*s + 2)
      have hq : (j.val + L + r) / s ≥ r := by
        apply Classical.byContradiction
        intro hlt
        have hqle : (j.val + L + r) / s ≤ r - 1 := by omega
        have hmul : ((j.val + L + r) / s) * s ≤ (r - 1) * s := Nat.mul_le_mul_right s hqle
        have hmul2 : (r - 1) * s + s = r * s := by
          have : r = (r - 1) + 1 := by omega
          conv => rhs; rw [this]
          rw [Nat.add_mul, Nat.one_mul]
        omega
      have hmul : r * s ≤ ((j.val + L + r) / s) * s := Nat.mul_le_mul_right s hq
      omega
  -- From j + L + r >= r * s + j, we get L >= r * (s - 1) >= (s - 1) * (s - 1) > s^2 - 3s + 1!
  have hL_ge : L ≥ r * (s - 1) := by
    have hmul : r * s = r * (s - 1) + r := by
      have : s = (s - 1) + 1 := by omega
      conv => lhs; rw [this]
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hsq : r * (s - 1) ≥ (s - 1) * (s - 1) := Nat.mul_le_mul_right (s - 1) hr_ge
  have hsq_eq : (s - 1) * (s - 1) + 2 * s = s * s + 1 := by
    have h1 : (s - 1) * (s - 1) + (s - 1) = (s - 1) * s := by
      have hs1 : (s - 1) + 1 = s := by omega
      calc (s - 1) * (s - 1) + (s - 1)
          = (s - 1) * ((s - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = (s - 1) * s := by rw [hs1]
    have h2 : (s - 1) * s + s = s * s := by
      have hs1 : (s - 1) + 1 = s := by omega
      calc (s - 1) * s + s
          = ((s - 1) + 1) * s := by rw [Nat.add_mul, Nat.one_mul]
        _ = s * s := by rw [hs1]
    omega
  omega

-- Helper modular arithmetic lemmas (small clean contexts for fast elaboration)

theorem mod_add_sub_self_cancel {s a b : Nat} (ha : a < s) (hb : b < s) :
    (a + (b + s - a) % s) % s = b := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h : a + (b + s - a) = b + s := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hb]

theorem mod_add_eq_imp_eq {s v a b : Nat} (hv : v < s) (ha : a < s) (hb : b < s)
    (heq : (v + a) % s = (v + b) % s) : a = b := by
  have h1 : ∀ x, x < s → (v + x) % s = if v + x < s then v + x else v + x - s := by
    intro x hx
    split
    · rename_i hlt; exact Nat.mod_eq_of_lt hlt
    · rename_i hge
      have h : v + x = (v + x - s) + s := by omega
      conv => lhs; rw [h]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [h1 a ha, h1 b hb] at heq
  split at heq <;> split at heq <;> omega

theorem mod_sub_zero_imp_eq {s u c : Nat} (hu : u < s) (hc : c < s)
    (h : (u + s - c) % s = 0) : u = c := by
  have h1 := mod_add_sub_self_cancel hc hu
  rw [h, Nat.add_zero, Nat.mod_eq_of_lt hc] at h1
  exact h1.symm

theorem mod_sub_one_imp_eq {s u c : Nat} (hu : u < s) (hc : c < s)
    (h : (u + s - c) % s = 1) : u = (c + 1) % s := by
  have h1 := mod_add_sub_self_cancel hc hu
  rw [h] at h1
  exact h1.symm

theorem mod_sub_succ_eq {s u c : Nat} (hu : u < s) (hc : c < s) :
    ((u + 1) % s + s - c) % s = (u + s - c + 1) % s := by
  by_cases h1 : u + 1 < s
  · rw [Nat.mod_eq_of_lt h1]
    have : u + 1 + s - c = u + s - c + 1 := by omega
    rw [this]
  · have hus : u = s - 1 := by omega
    rw [hus]
    have h0 : (s - 1 + 1) % s = 0 := by
      have : s - 1 + 1 = s := by omega
      rw [this, Nat.mod_self]
    rw [h0]
    have h2 : s - 1 + s - c + 1 = (0 + s - c) + s := by omega
    rw [h2, Nat.add_mod_right]

theorem mod_add_k_sub_self {s c k : Nat} (hc : c < s) (hk : k < s) :
    ((c + k) % s + s - c) % s = k := by
  by_cases h : c + k < s
  · rw [Nat.mod_eq_of_lt h]
    have h1 : c + k + s - c = k + s := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · have hm : (c + k) % s = c + k - s := by
      have h1 : c + k = (c + k - s) + s := by omega
      conv => lhs; rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have h2 : c + k - s + s - c = k := by omega
    rw [h2, Nat.mod_eq_of_lt hk]

/-- Subcase 3c classification & lower bound:
    If `D` is a primitive digraph on `Fin s` (`s >= 6`) whose shortest simple cycle has
    length `s - 1`, then for EVERY `j : Fin s`, there is NO walk of length `s^2 - 3*s + 1`
    from `j` to `j` in `D`! -/
theorem subcase_3c_no_walk {s : Nat} {D : Digraph s} (hs : s ≥ 6)
    (hprim : DigraphPrimitive D)
    (hmin : ∀ C : SimpleCycle D, s - 1 ≤ C.verts.length) :
    ∀ j : Fin s, ¬ HasWalk D (s * s - 3 * s + 1) j j := by
  have hs0 : s > 0 := by omega
  -- Step 1: D must have a simple cycle of length s
  have hex_s : ∃ C : SimpleCycle D, C.verts.length = s := by
    apply Classical.byContradiction
    intro hno
    apply not_primitive_of_all_simpleCycles_dvd (by omega : s ≥ 1) (d := s - 1) (by omega) _ hprim
    intro C
    have h1 := hmin C
    have h2 : C.verts.length ≤ s :=
      Nat.le_trans (nodup_length_le_finCard (P := fun _ : Fin s => True) C.verts C.nodup (fun _ _ => trivial))
        (finCard_le _)
    have hne : C.verts.length ≠ s := fun heq => hno ⟨C, heq⟩
    have heq : C.verts.length = s - 1 := by omega
    rw [heq]; exact Nat.dvd_refl _
  obtain ⟨Cs, hCs_len⟩ := hex_s
  let f : Fin s → Fin s := fun i => Cs.verts.get ⟨i.val, by omega⟩
  have hf_inj : ∀ i1 i2 : Fin s, f i1 = f i2 → i1 = i2 := fun i1 i2 h =>
    Fin.ext (congrArg (Fin.val (n := Cs.verts.length)) (nodup_get_inj Cs.nodup h))
  have hf_surj : ∀ x : Fin s, ∃ i : Fin s, f i = x := by
    intro x
    have hcard : finCard (fun z => z ∈ Cs.verts) = s := by
      have h1 : Cs.verts.length ≤ finCard (fun z => z ∈ Cs.verts) :=
        nodup_length_le_finCard Cs.verts Cs.nodup (fun _ hx => hx)
      have h2 := finCard_le (fun z => z ∈ Cs.verts)
      omega
    obtain ⟨⟨i, hi⟩, heq⟩ := List.get_of_mem (finCard_eq_n_imp_all hcard x)
    exact ⟨⟨i, by omega⟩, heq⟩
  let D' : Digraph s := fun i1 i2 => D (f i1) (f i2)
  have hD'_cyc : ∀ i : Fin s, D' i ⟨(i.val + 1) % s, Nat.mod_lt _ hs0⟩ := by
    intro i
    have he := Cs.edges ⟨i.val, by omega⟩
    dsimp only [D', f]
    have hlt : (i.val + 1) % s < Cs.verts.length := by
      have := Nat.mod_lt (i.val + 1) hs0; omega
    have hfin : (⟨(i.val + 1) % s, hlt⟩ : Fin Cs.verts.length) =
                ⟨(i.val + 1) % Cs.verts.length, Nat.mod_lt _ Cs.nonempty⟩ := by
      apply Fin.ext; dsimp only; rw [hCs_len]
    rw [hfin]; exact he
  have hD'_min : ∀ C' : SimpleCycle D', s - 1 ≤ C'.verts.length := by
    intro C'
    let C : SimpleCycle D := {
      verts := C'.verts.map f
      nonempty := by simp [C'.nonempty]
      nodup := by
        suffices ∀ l : List (Fin s), l.Nodup → (l.map f).Nodup from this C'.verts C'.nodup
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a t ih =>
          intro hnd
          have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
          apply List.nodup_cons.mpr
          refine ⟨fun hmem => ?_, ih hndt⟩
          obtain ⟨b, hbt, hfb⟩ := List.mem_map.mp hmem
          exact hna ((hf_inj b a hfb) ▸ hbt)
      edges := fun ⟨i, hi⟩ => by
        have hi' : i < C'.verts.length := by simp at hi; exact hi
        have he := C'.edges ⟨i, hi'⟩
        have hlen_m : (C'.verts.map f).length = C'.verts.length := List.length_map ..
        have hget1 : (C'.verts.map f).get ⟨i, hi⟩ = f (C'.verts.get ⟨i, hi'⟩) := by simp
        have hget2 : (C'.verts.map f).get ⟨(i + 1) % (C'.verts.map f).length, Nat.mod_lt _ (by omega)⟩ =
                     f (C'.verts.get ⟨(i + 1) % C'.verts.length, Nat.mod_lt _ C'.nonempty⟩) := by
          simp [hlen_m]
        rw [hget1, hget2]; exact he
    }
    simpa [C] using hmin C
  -- Walk along C_s in D'
  have hwalk_along : ∀ (x : Fin s) (t : Nat),
      HasWalk D' t x ⟨(x.val + t) % s, Nat.mod_lt _ hs0⟩ := by
    intro x t
    induction t with
    | zero =>
      have hfin : (⟨(x.val + 0) % s, Nat.mod_lt _ hs0⟩ : Fin s) = x :=
        Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt])
      rw [hfin]; exact HasWalk.nil x
    | succ t ih =>
      have hstep := hD'_cyc ⟨(x.val + t) % s, Nat.mod_lt _ hs0⟩
      have hfin : (⟨((x.val + t) % s + 1) % s, Nat.mod_lt _ hs0⟩ : Fin s) =
                  ⟨(x.val + (t + 1)) % s, Nat.mod_lt _ hs0⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hfin] at hstep
      exact ih.snoc hstep
  -- Step 2: Every edge u -> v in D' satisfies v = (u + 1) % s OR v = (u + 2) % s!
  -- Using closed walk u -> v -> v+1 -> ... -> u of length 1 + (u + s - v) % s!
  have hD'_edges : ∀ u v : Fin s, D' u v →
      v.val = (u.val + 1) % s ∨ v.val = (u.val + 2) % s := by
    intro u v huv
    let d := (u.val + s - v.val) % s
    have hd_lt : d < s := Nat.mod_lt _ hs0
    have hvd : (v.val + d) % s = u.val := mod_add_sub_self_cancel v.isLt u.isLt
    have hvu : HasWalk D' d v u := by
      have hw := hwalk_along v d
      have hfin : (⟨(v.val + d) % s, Nat.mod_lt _ hs0⟩ : Fin s) = u := Fin.ext hvd
      rwa [hfin] at hw
    have hclosed : HasWalk D' (d + 1) u u := HasWalk.cons huv hvu
    obtain ⟨C, hCle⟩ := exists_simpleCycle_of_closedWalk (d + 1) u (by omega) hclosed
    have hge := hD'_min C
    -- So d >= s - 2, hence d = s - 1 or d = s - 2!
    by_cases hd1 : d = s - 1
    · left
      have h1 : (u.val + 1) % s = ((v.val + (s - 1)) % s + 1) % s := by rw [← hd1, hvd]
      rw [h1, Nat.mod_add_mod]
      have h2 : v.val + (s - 1) + 1 = v.val + s := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    · right
      have hd2 : d = s - 2 := by omega
      have h1 : (u.val + 2) % s = ((v.val + (s - 2)) % s + 2) % s := by rw [← hd2, hvd]
      rw [h1, Nat.mod_add_mod]
      have h2 : v.val + (s - 2) + 2 = v.val + s := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
  -- Step 3: No two non-adjacent +2 chords can both exist in D'!
  have hno_nonadj : ∀ (a b : Fin s),
      D' a ⟨(a.val + 2) % s, Nat.mod_lt _ hs0⟩ →
      D' b ⟨(b.val + 2) % s, Nat.mod_lt _ hs0⟩ →
      (b.val + s - a.val) % s ≤ 1 ∨ (b.val + s - a.val) % s = s - 1 := by
    intro a b ha hb
    let d := (b.val + s - a.val) % s
    have hd_lt : d < s := Nat.mod_lt _ hs0
    apply Classical.byContradiction
    intro hmid
    have hd2 : 2 ≤ d ∧ d ≤ s - 2 := by omega
    have hab : (a.val + d) % s = b.val := mod_add_sub_self_cancel a.isLt b.isLt
    have hw1 : HasWalk D' (d - 2) ⟨(a.val + 2) % s, Nat.mod_lt _ hs0⟩ b := by
      have hw := hwalk_along ⟨(a.val + 2) % s, Nat.mod_lt _ hs0⟩ (d - 2)
      have hfin : (⟨((a.val + 2) % s + (d - 2)) % s, Nat.mod_lt _ hs0⟩ : Fin s) = b := by
        apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]
        have : a.val + 2 + (d - 2) = a.val + d := by omega
        rw [this]; exact hab
      rwa [hfin] at hw
    have hw2 : HasWalk D' (s - d - 2) ⟨(b.val + 2) % s, Nat.mod_lt _ hs0⟩ a := by
      have hw := hwalk_along ⟨(b.val + 2) % s, Nat.mod_lt _ hs0⟩ (s - d - 2)
      have hfin : (⟨((b.val + 2) % s + (s - d - 2)) % s, Nat.mod_lt _ hs0⟩ : Fin s) = a := by
        apply Fin.ext; dsimp only; rw [Nat.mod_add_mod]
        have : b.val + 2 + (s - d - 2) = b.val + (s - d) := by omega
        rw [this, ← hab, Nat.mod_add_mod]
        have : a.val + d + (s - d) = a.val + s := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
      rwa [hfin] at hw
    have hclosed : HasWalk D' ((d - 2 + 1) + (s - d - 2 + 1)) a a :=
      (HasWalk.cons ha hw1).append (HasWalk.cons hb hw2)
    have hlen_eq : (d - 2 + 1) + (s - d - 2 + 1) = s - 2 := by omega
    rw [hlen_eq] at hclosed
    obtain ⟨C, hCle⟩ := exists_simpleCycle_of_closedWalk (s - 2) a (by omega) hclosed
    have hge := hD'_min C
    omega
  -- Step 4: There exists c : Fin s such that every +2 chord starts at c or (c + 1) % s!
  have hshift : ∃ c : Fin s, ∀ u : Fin s,
      D' u ⟨(u.val + 2) % s, Nat.mod_lt _ hs0⟩ →
      u.val = c.val ∨ u.val = (c.val + 1) % s := by
    by_cases hex : ∃ a : Fin s, D' a ⟨(a.val + 2) % s, Nat.mod_lt _ hs0⟩
    · obtain ⟨a, ha⟩ := hex
      let aprev : Fin s := ⟨(a.val + s - 1) % s, Nat.mod_lt _ hs0⟩
      by_cases hprev : D' aprev ⟨(aprev.val + 2) % s, Nat.mod_lt _ hs0⟩
      · refine ⟨aprev, fun u hu => ?_⟩
        have h1 := hno_nonadj a u ha hu
        have h2 := hno_nonadj aprev u hprev hu
        have hap1 : (aprev.val + 1) % s = a.val := by
          dsimp only [aprev]; rw [Nat.mod_add_mod]
          have : a.val + s - 1 + 1 = a.val + s := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
        have huc : (u.val + s - aprev.val) % s ≤ 1 := by
          rcases h2 with h2le | h2eq
          · exact h2le
          · exfalso
            have hu_eq : (aprev.val + (s - 1)) % s = u.val := by
              rw [← h2eq]; exact mod_add_sub_self_cancel aprev.isLt u.isLt
            -- Since a = (aprev + 1) % s and u = (aprev + s - 1) % s, we have (u + s - a) % s = s - 2!
            have hua : (u.val + s - a.val) % s = s - 2 := by
              have ha_u : (a.val + (s - 2)) % s = u.val := by
                rw [← hap1, Nat.mod_add_mod]
                have : aprev.val + 1 + (s - 2) = aprev.val + (s - 1) := by omega
                rw [this]; exact hu_eq
              exact mod_add_eq_imp_eq a.isLt (Nat.mod_lt _ hs0) (by omega)
                (by rw [mod_add_sub_self_cancel a.isLt u.isLt, ha_u])
            omega
        by_cases h0 : (u.val + s - aprev.val) % s = 0
        · exact Or.inl (mod_sub_zero_imp_eq u.isLt aprev.isLt h0)
        · exact Or.inr (mod_sub_one_imp_eq u.isLt aprev.isLt (by omega))
      · refine ⟨a, fun u hu => ?_⟩
        rcases hno_nonadj a u ha hu with hle | heq
        · by_cases h0 : (u.val + s - a.val) % s = 0
          · exact Or.inl (mod_sub_zero_imp_eq u.isLt a.isLt h0)
          · exact Or.inr (mod_sub_one_imp_eq u.isLt a.isLt (by omega))
        · exfalso
          have hu_eq : (a.val + (s - 1)) % s = u.val := by
            rw [← heq]; exact mod_add_sub_self_cancel a.isLt u.isLt
          have hfin : u = aprev := Fin.ext (by
            dsimp only [aprev]
            have : a.val + (s - 1) = a.val + s - 1 := by omega
            rw [← this]; exact hu_eq.symm)
          rw [hfin] at hu
          exact hprev hu
    · exact ⟨⟨0, hs0⟩, fun u hu => absurd ⟨u, hu⟩ hex⟩
  -- Step 5: Shift D' into wielandtPlus s and conclude!
  obtain ⟨c, hc⟩ := hshift
  let shift : Fin s → Fin s := fun u => ⟨(u.val + s - c.val) % s, Nat.mod_lt _ hs0⟩
  have hD'_sub : ∀ u v : Fin s, D' u v → wielandtPlus s (shift u) (shift v) := by
    intro u v huv
    rcases hD'_edges u v huv with h1 | h2
    · left
      show (v.val + s - c.val) % s = ((u.val + s - c.val) % s + 1) % s
      rw [h1, Nat.mod_add_mod]
      exact mod_sub_succ_eq u.isLt c.isLt
    · have hfin2 : v = ⟨(u.val + 2) % s, Nat.mod_lt _ hs0⟩ := Fin.ext h2
      rw [hfin2] at huv
      rcases hc u huv with huc | huc1
      · right; left
        refine ⟨?_, ?_⟩
        · show (u.val + s - c.val) % s = 0
          rw [huc]
          have hcs : c.val + s - c.val = s := by omega
          rw [hcs, Nat.mod_self]
        · show (v.val + s - c.val) % s = 2
          rw [h2, huc]; exact mod_add_k_sub_self c.isLt (by omega)
      · right; right
        refine ⟨?_, ?_⟩
        · show (u.val + s - c.val) % s = 1
          rw [huc1]; exact mod_add_k_sub_self c.isLt (by omega)
        · show (v.val + s - c.val) % s = 3
          rw [h2, huc1, Nat.mod_add_mod]
          have : c.val + 1 + 2 = c.val + 3 := by omega
          rw [this]; exact mod_add_k_sub_self c.isLt (by omega)
  have hwalk_D_to_D' : ∀ {k : Nat} {i1 i2 : Fin s}, HasWalk D k (f i1) (f i2) → HasWalk D' k i1 i2 := by
    intro k
    induction k with
    | zero =>
      intro i1 i2 hw
      have heq := hf_inj i1 i2 (HasWalk.zero_iff.mp hw)
      subst heq; exact HasWalk.nil i1
    | succ k ih =>
      intro i1 i2 hw
      cases hw with
      | @cons _ _ w _ he hw' =>
        obtain ⟨iw, hiw⟩ := hf_surj w
        rw [← hiw] at he hw'
        exact HasWalk.cons he (ih hw')
  have hwalk_D'_to_wp : ∀ {k : Nat} {i1 i2 : Fin s},
      HasWalk D' k i1 i2 → HasWalk (wielandtPlus s) k (shift i1) (shift i2) := by
    intro k i1 i2 hw
    induction hw with
    | nil _ => exact HasWalk.nil _
    | cons he _ ih => exact HasWalk.cons (hD'_sub _ _ he) ih
  intro j hw
  obtain ⟨ij, hij⟩ := hf_surj j
  rw [← hij] at hw
  exact wielandtPlus_no_walk_s2_3s_1 (by omega) (shift ij) (hwalk_D'_to_wp (hwalk_D_to_D' hw))

-- ============================================================================
-- Section 7: Subcase 3b (p = s - 2, s >= 8 even), Witnesses, and Main Theorems
-- ============================================================================

/-- Helper: repeating a closed walk `q` times gives a walk of length `q * len`. -/
theorem hasWalk_repeat {n : Nat} {D : Digraph n} {len : Nat} {u : Fin n}
    (hw : HasWalk D len u u) : ∀ q : Nat, HasWalk D (q * len) u u
  | 0 => by rw [Nat.zero_mul]; exact HasWalk.nil u
  | q + 1 => by
    rw [Nat.succ_mul]
    exact (hasWalk_repeat hw q).append hw

/-- Helper: if `M % m = L % m` and `M < L + m`, then `M ≤ L` and `m ∣ (L - M)`. -/
theorem le_and_dvd_of_mod_eq_lt {m M L : Nat} (_hm : m > 0)
    (hmod : M % m = L % m) (hlt : M < L + m) :
    M ≤ L ∧ ∃ q : Nat, L = M + q * m := by
  have hM := Nat.div_add_mod M m
  have hL := Nat.div_add_mod L m
  rw [hmod] at hM
  have hq : M / m ≤ L / m := by
    apply Classical.byContradiction
    intro hgt
    have h1 : L / m + 1 ≤ M / m := by omega
    have h2 : m * (L / m + 1) ≤ m * (M / m) := Nat.mul_le_mul_left m h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  have hle : M ≤ L := by
    have hmul : m * (M / m) ≤ m * (L / m) := Nat.mul_le_mul_left m hq
    omega
  refine ⟨hle, L / m - M / m, ?_⟩
  have hmul : (L / m - M / m) * m = m * (L / m) - m * (M / m) := by
    rw [Nat.mul_comm, Nat.mul_sub]
  have hmul_le : m * (M / m) ≤ m * (L / m) := Nat.mul_le_mul_left m hq
  omega

/-- Helper: if `r = (d % m + m - L % m) % m` and `(M + r) % m = d % m`, then `M % m = L % m`. -/
theorem mod_eq_of_add_r {m d L M r : Nat} (hm : m > 0)
    (hr : r = (d % m + m - L % m) % m) (hMr : (M + r) % m = d % m) :
    M % m = L % m := by
  have hr_lt : r < m := by rw [hr]; exact Nat.mod_lt _ hm
  have hLr : (L + r) % m = d % m := by
    rw [Nat.add_mod, hr, Nat.mod_mod]
    exact mod_add_sub_self_cancel (Nat.mod_lt L hm) (Nat.mod_lt d hm)
  have heq : (r + M % m) % m = (r + L % m) % m := by
    have h1 : (r + M % m) % m = (M + r) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
    have h2 : (r + L % m) % m = (L + r) % m := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm]
    rw [h1, h2, hMr, hLr]
  exact mod_add_eq_imp_eq hr_lt (Nat.mod_lt M hm) (Nat.mod_lt L hm) heq

/-- Helper: `(a + b * (m - 1)) % m = (a + m - b % m) % m` when `m >= 2` and `b < m`. -/
theorem add_mul_pred_mod {m a b : Nat} (hm : m ≥ 2) (hb : b < m) :
    (a + b * (m - 1)) % m = (a + m - b) % m := by
  have h : a + b * (m - 1) + b = a + b * m := by
    have hm1 : (m - 1) + 1 = m := by omega
    calc a + b * (m - 1) + b
        = a + (b * (m - 1) + b) := by omega
      _ = a + b * ((m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = a + b * m := by rw [hm1]
  have h1 : (a + b * (m - 1) + b) % m = a % m := by
    rw [h, Nat.add_mul_mod_self_right]
  have h2 : (a + m - b + b) % m = a % m := by
    have : a + m - b + b = a + m := by omega
    rw [this, Nat.add_mod_right]
  -- Both (a + b*(m-1)) % m and (a + m - b) % m add b to give a % m (mod m)!
  have heq : (b + (a + b * (m - 1)) % m) % m = (b + (a + m - b) % m) % m := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm b]
    rw [Nat.add_mod (b := (a + m - b) % m), Nat.mod_mod, ← Nat.add_mod, Nat.add_comm b]
    rw [h1, h2]
  exact mod_add_eq_imp_eq hb (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq

/-- Wielandt Walk Existence Lemma on `Fin m` (`m >= 5`):
    If `D` on `Fin m` contains the `m`-cycle `i -> (i + 1) % m` and a `+2` chord
    `c -> (c + 2) % m`, then:
    (1) For all `x, y : Fin m` and `L >= (m - 1)^2 + 1`, `HasWalk D L x y`;
    (2) For all `x ≠ y : Fin m` and `L >= (m - 1)^2`, `HasWalk D L x y`. -/
theorem wielandt_walks {m : Nat} (hm : m ≥ 5) {D : Digraph m}
    (hcyc : ∀ i : Fin m, D i ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)
    (c : Fin m) (hchord : D c ⟨(c.val + 2) % m, Nat.mod_lt _ (by omega)⟩) :
    (∀ x y : Fin m, ∀ L : Nat, L ≥ (m - 1) * (m - 1) + 1 → HasWalk D L x y) ∧
    (∀ x y : Fin m, x ≠ y → ∀ L : Nat, L ≥ (m - 1) * (m - 1) → HasWalk D L x y) := by
  have hm0 : m > 0 := by omega
  have hwalk_along : ∀ (x : Fin m) (t : Nat),
      HasWalk D t x ⟨(x.val + t) % m, Nat.mod_lt _ hm0⟩ := by
    intro x t
    induction t with
    | zero =>
      have hfin : (⟨(x.val + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x :=
        Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt])
      rw [hfin]; exact HasWalk.nil x
    | succ t ih =>
      have hstep := hcyc ⟨(x.val + t) % m, Nat.mod_lt _ hm0⟩
      have hfin : (⟨((x.val + t) % m + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
                  ⟨(x.val + (t + 1)) % m, Nat.mod_lt _ hm0⟩ := by
        apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [hfin] at hstep
      exact ih.snoc hstep
  have hloop_m : ∀ x : Fin m, HasWalk D m x x := by
    intro x
    have hw := hwalk_along x m
    have hfin : (⟨(x.val + m) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x :=
      Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])
    rwa [hfin] at hw
  let c2 : Fin m := ⟨(c.val + 2) % m, Nat.mod_lt _ hm0⟩
  have hloop_m1 : HasWalk D (m - 1) c2 c2 := by
    have hw := hwalk_along c2 (m - 2)
    have hfin : (⟨(c2.val + (m - 2)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = c := by
      apply Fin.ext; dsimp only [c2]; rw [Nat.mod_add_mod]
      have : c.val + 2 + (m - 2) = c.val + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt c.isLt]
    rw [hfin] at hw
    have htot := hw.snoc hchord
    have hlen : m - 2 + 1 = m - 1 := by omega
    rwa [hlen] at htot
  -- Unified proof parameterized by `L` and a condition ensuring `d1 + d2 + 1 + (m-2)*(m-1) < L + m`:
  have hcore : ∀ (x y : Fin m) (L : Nat),
      L ≥ (m - 1) * (m - 1) →
      (x = y → L ≥ (m - 1) * (m - 1) + 1) →
      HasWalk D L x y := by
    intro x y L hL hLxy
    let d := (y.val + m - x.val) % m
    have hd_lt : d < m := Nat.mod_lt _ hm0
    let r := (d + m - L % m) % m
    have hr_lt : r < m := Nat.mod_lt _ hm0
    by_cases hr0 : r = 0
    · -- Direct walk along C_m + loops of length m!
      have hd_mod : d % m = L % m := by
        rw [Nat.mod_eq_of_lt hd_lt]
        exact mod_sub_zero_imp_eq hd_lt (Nat.mod_lt L hm0) hr0
      have hsq_ge : (m - 1) * (m - 1) ≥ m := by
        have : (m - 1) * (m - 1) ≥ 4 * 4 := Nat.mul_le_mul (by omega) (by omega)
        have h1 : (m - 1) * (m - 1) ≥ (m - 1) * 4 := Nat.mul_le_mul_left (m - 1) (by omega)
        omega
      obtain ⟨_, q, hq⟩ := le_and_dvd_of_mod_eq_lt hm0 hd_mod (by omega)
      have hw1 : HasWalk D d x y := by
        have hw := hwalk_along x d
        have hfin : (⟨(x.val + d) % m, Nat.mod_lt _ hm0⟩ : Fin m) = y :=
          Fin.ext (mod_add_sub_self_cancel x.isLt y.isLt)
        rwa [hfin] at hw
      rw [hq]
      exact hw1.append (hasWalk_repeat (hloop_m y) q)
    · -- Use r >= 1 chords: x -> c (d1) -> c2 (1) -> (r-1) loops of (m-1) -> y (d2)!
      have hr1 : 1 ≤ r := by omega
      let d1 := (c.val + m - x.val) % m
      let d2 := (y.val + m - c2.val) % m
      have hd1_lt : d1 < m := Nat.mod_lt _ hm0
      have hd2_lt : d2 < m := Nat.mod_lt _ hm0
      let M := d1 + 1 + (r - 1) * (m - 1) + d2
      -- Build base walk of length M from x to y:
      have hxc : HasWalk D d1 x c := by
        have hw := hwalk_along x d1
        have hfin : (⟨(x.val + d1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = c :=
          Fin.ext (mod_add_sub_self_cancel x.isLt c.isLt)
        rwa [hfin] at hw
      have hc2y : HasWalk D d2 c2 y := by
        have hw := hwalk_along c2 d2
        have hfin : (⟨(c2.val + d2) % m, Nat.mod_lt _ hm0⟩ : Fin m) = y :=
          Fin.ext (mod_add_sub_self_cancel c2.isLt y.isLt)
        rwa [hfin] at hw
      have hbase : HasWalk D M x y :=
        ((hxc.snoc hchord).append (hasWalk_repeat hloop_m1 (r - 1))).append hc2y
      -- Check M % m = L % m:
      have hM_mod : M % m = L % m := by
        have hd12 : (d1 + 2 + d2) % m = d := by
          have h1 : (x.val + (d1 + 2 + d2)) % m = y.val := by
            have ha : x.val + (d1 + 2 + d2) = (x.val + d1) + 2 + d2 := by omega
            have hxc_mod : (x.val + d1) % m = c.val := mod_add_sub_self_cancel x.isLt c.isLt
            have hxc2_mod : (x.val + d1 + 2) % m = c2.val := by
              rw [Nat.add_mod, hxc_mod, Nat.mod_eq_of_lt (by omega : 2 < m)]
            rw [ha, Nat.add_mod (x.val + d1 + 2), hxc2_mod, Nat.mod_eq_of_lt hd2_lt]
            exact mod_add_sub_self_cancel c2.isLt y.isLt
          exact mod_add_eq_imp_eq x.isLt (Nat.mod_lt _ hm0) hd_lt
            (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, mod_add_sub_self_cancel x.isLt y.isLt])
        have hMr : M + r = (d1 + 2 + d2) + (r - 1) * m := by
          dsimp only [M]
          have hmul : (r - 1) * (m - 1) + (r - 1) = (r - 1) * m := by
            have hm1 : (m - 1) + 1 = m := by omega
            calc (r - 1) * (m - 1) + (r - 1)
                = (r - 1) * ((m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
              _ = (r - 1) * m := by rw [hm1]
          omega
        have hMr_mod : (M + r) % m = d % m := by
          rw [hMr, Nat.add_mul_mod_self_right, hd12, Nat.mod_eq_of_lt hd_lt]
        exact mod_eq_of_add_r hm0 (by dsimp only [r]; rw [Nat.mod_eq_of_lt hd_lt]) hMr_mod
      -- Check M < L + m:
      have hM_lt : M < L + m := by
        have hrm2 : (r - 1) * (m - 1) ≤ (m - 2) * (m - 1) := Nat.mul_le_mul_right (m - 1) (by omega)
        have hquad : (m - 2) * (m - 1) + (m - 1) = (m - 1) * (m - 1) := by
          have hm1 : (m - 2) + 1 = m - 1 := by omega
          calc (m - 2) * (m - 1) + (m - 1)
              = ((m - 2) + 1) * (m - 1) := by rw [Nat.add_mul, Nat.one_mul]
            _ = (m - 1) * (m - 1) := by rw [hm1]
        by_cases hxy : x = y
        · have hL1 := hLxy hxy
          dsimp only [M]
          omega
        · -- If x ≠ y, then we cannot have BOTH d1 = m - 1 AND d2 = m - 1!
          have hd12_le : d1 + d2 ≤ 2 * m - 3 := by
            by_cases h1 : d1 = m - 1
            · by_cases h2 : d2 = m - 1
              · exfalso
                -- d1 = m - 1 => x = (c + 1) % m; d2 = m - 1 => y = (c + 1) % m => x = y!
                have hx_eq : x.val = (c.val + 1) % m := by
                  have hxa := mod_add_sub_self_cancel x.isLt c.isLt
                  rw [show (c.val + m - x.val) % m = m - 1 from h1] at hxa
                  -- (x + (m - 1)) % m = c => (c + 1) % m = x
                  have : (c.val + 1) % m = ((x.val + (m - 1)) % m + 1) % m := by rw [hxa]
                  rw [this, Nat.mod_add_mod]
                  have : x.val + (m - 1) + 1 = x.val + m := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
                have hy_eq : y.val = (c.val + 1) % m := by
                  have hya := mod_add_sub_self_cancel c2.isLt y.isLt
                  rw [show (y.val + m - c2.val) % m = m - 1 from h2] at hya
                  rw [← hya]; dsimp only [c2]; rw [Nat.mod_add_mod]
                  have : c.val + 2 + (m - 1) = (c.val + 1) + m := by omega
                  rw [this, Nat.add_mod_right]
                exact hxy (Fin.ext (hx_eq.trans hy_eq.symm))
              · omega
            · omega
          dsimp only [M]
          omega
      obtain ⟨_, q, hq⟩ := le_and_dvd_of_mod_eq_lt hm0 hM_mod hM_lt
      rw [hq]
      exact hbase.append (hasWalk_repeat (hloop_m y) q)
  exact ⟨fun x y L hL => hcore x y L (by omega) (fun _ => hL),
         fun x y hne L hL => hcore x y L hL (fun h => absurd h hne)⟩

/-- Shortcut Walk Existence Lemma (Subcase 3b Case (ii)):
    If `D` on `Fin (m + 1)` (`m >= 5`) contains the `m`-cycle `0 -> 1 -> ... -> m - 1 -> 0`
    and the 2-step shortcut `a -> m -> (a + 3) % m` (where `a < m`),
    then for ALL `u, v : Fin (m + 1)` and ALL `L >= (m - 1)^2 + 2`, `HasWalk D L u v`! -/
theorem shortcut_walks {m : Nat} (hm : m ≥ 5) {D : Digraph (m + 1)}
    (hcyc : ∀ i : Fin m,
      D ⟨i.val, by omega⟩ ⟨(i.val + 1) % m, by have := Nat.mod_lt (i.val + 1) (by omega : m > 0); omega⟩)
    (a : Fin m)
    (haw : D ⟨a.val, by omega⟩ ⟨m, by omega⟩)
    (hwb : D ⟨m, by omega⟩ ⟨(a.val + 3) % m, by have := Nat.mod_lt (a.val + 3) (by omega : m > 0); omega⟩) :
    ∀ u v : Fin (m + 1), ∀ L : Nat, L ≥ (m - 1) * (m - 1) + 2 → HasWalk D L u v := by
  have hm0 : m > 0 := by omega
  let w : Fin (m + 1) := ⟨m, by omega⟩
  let emb : Fin m → Fin (m + 1) := fun i => ⟨i.val, by omega⟩
  let b : Fin m := ⟨(a.val + 3) % m, Nat.mod_lt _ hm0⟩
  have hwalk_along : ∀ (x : Fin m) (t : Nat),
      HasWalk D t (emb x) (emb ⟨(x.val + t) % m, Nat.mod_lt _ hm0⟩) := by
    intro x t
    induction t with
    | zero =>
      have hfin : (⟨(x.val + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x :=
        Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt])
      rw [hfin]; exact HasWalk.nil _
    | succ t ih =>
      have hstep := hcyc ⟨(x.val + t) % m, Nat.mod_lt _ hm0⟩
      have hfin : emb ⟨((x.val + t) % m + 1) % m, Nat.mod_lt _ hm0⟩ =
                  emb ⟨(x.val + (t + 1)) % m, Nat.mod_lt _ hm0⟩ := by
        apply Fin.ext; dsimp only [emb]; rw [Nat.mod_add_mod, Nat.add_assoc]
      exact ih.snoc (hfin ▸ hstep)
  have hloop_m : ∀ x : Fin m, HasWalk D m (emb x) (emb x) := by
    intro x
    have hw := hwalk_along x m
    have hfin : (⟨(x.val + m) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x :=
      Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt])
    rwa [hfin] at hw
  -- Walk from b to a along C_m has length m - 3:
  have hba : HasWalk D (m - 3) (emb b) (emb a) := by
    have hw := hwalk_along b (m - 3)
    have hfin : (⟨(b.val + (m - 3)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = a := by
      apply Fin.ext; dsimp only [b]; rw [Nat.mod_add_mod]
      have : a.val + 3 + (m - 3) = a.val + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
    rwa [hfin] at hw
  -- Walk from w to a has length m - 2:
  have hwa : HasWalk D (m - 2) w (emb a) := by
    have hw := HasWalk.cons hwb hba
    have hlen : (m - 3) + 1 = m - 2 := by omega
    rwa [hlen] at hw
  -- Closed walk of length m - 1 at a: a -> w -> b -> ... -> a!
  have hloop_m1_a : HasWalk D (m - 1) (emb a) (emb a) := by
    have hw := HasWalk.cons haw hwa
    have hlen : (m - 2) + 1 = m - 1 := by omega
    rwa [hlen] at hw
  -- Helper: from u : Fin (m+1) to a in d1 <= m - 1 steps:
  have hu_to_a : ∀ u : Fin (m + 1), ∃ d1 : Nat, d1 ≤ m - 1 ∧ HasWalk D d1 u (emb a) := by
    intro u
    by_cases hum : u.val < m
    · let u' : Fin m := ⟨u.val, hum⟩
      let d1 := (a.val + m - u'.val) % m
      have hd1_lt : d1 < m := Nat.mod_lt _ hm0
      have hw := hwalk_along u' d1
      have hfin : (⟨(u'.val + d1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = a :=
        Fin.ext (mod_add_sub_self_cancel u'.isLt a.isLt)
      rw [hfin] at hw
      have hu_eq : emb u' = u := Fin.ext rfl
      rw [hu_eq] at hw
      exact ⟨d1, by omega, hw⟩
    · have huw : u = w := Fin.ext (show u.val = m by omega)
      rw [huw]
      exact ⟨m - 2, by omega, hwa⟩
  -- Helper: from a to v : Fin (m+1) in d2 <= m steps (d2 <= m - 1 if v < m; d2 = 1 if v = w!):
  have ha_to_v : ∀ v : Fin (m + 1), ∃ d2 : Nat, d2 ≤ m - 1 ∧ HasWalk D d2 (emb a) v := by
    intro v
    by_cases hvm : v.val < m
    · let v' : Fin m := ⟨v.val, hvm⟩
      let d2 := (v'.val + m - a.val) % m
      have hd2_lt : d2 < m := Nat.mod_lt _ hm0
      have hw := hwalk_along a d2
      have hfin : (⟨(a.val + d2) % m, Nat.mod_lt _ hm0⟩ : Fin m) = v' :=
        Fin.ext (mod_add_sub_self_cancel a.isLt v'.isLt)
      rw [hfin] at hw
      have hv_eq : emb v' = v := Fin.ext rfl
      rw [hv_eq] at hw
      exact ⟨d2, by omega, hw⟩
    · have hvw : v = w := Fin.ext (show v.val = m by omega)
      rw [hvw]
      exact ⟨1, by omega, HasWalk.cons haw (HasWalk.nil w)⟩
  -- NOW: combine u -> a (d1 <= m-1), r loops of (m-1) at a (0 <= r <= m-1), a -> v (d2 <= m-1)!
  -- Wait: for 0 <= r <= m - 1:
  -- M = d1 + r * (m - 1) + d2 <= (m - 1) + (m - 1)*(m - 1) + (m - 1) = (m - 1)^2 + 2m - 2!
  -- Oops, for r = m - 1 and d1 = m - 1, d2 = m - 1, that's slightly above L + m = (m-1)^2 + m + 2!
  -- So just handle r = 0 vs 1 <= r <= m - 1 using the direct walk u -> v when u, v < m (or u = w, v < m)!
  -- Wait: check the 4 cases of (u, v) directly!
  -- Case 1: v = w: d2 = 1! So M = d1 + r*(m-1) + 1 <= (m-1) + (m-1)*(m-1) + 1 = (m-1)^2 + m < L + m! DONE!
  -- Case 2: u = w, v < m: d1 = m - 2, d2 = (v - b) % m + 1? No, just use d1 = m - 2, d2 <= m - 1:
  --   Wait: if r = m - 1, M = (m-2) + (m-1)^2 + (m-1) = (m-1)^2 + 2m - 3 (still > L + m).
  --   Instead, for u = w, v < m: direct walk w -> b -> ... -> v has length d0 = 1 + (v - b) % m <= m!
  --   Let r = (d0 + m - L % m) % m in [0, m - 1]!
  --   - If r = 0: direct walk w -> b -> ... -> v (length d0 <= m <= L) + q loops of m at v!
  --   - If 1 <= r <= m - 1: w -> a (m - 2) + (r - 1) loops of (m - 1) at a + a -> w -> b -> ... -> v (1 + d0)?
  --     Wait: a -> w -> b -> ... -> v has length 1 + d0, and (m - 2) + 1 + d0 = m - 1 + d0 ≡ d0 - 1 (mod m)!
  --     AND (r - 1)*(m - 1) ≡ -(r - 1) (mod m), so total ≡ d0 - r ≡ L (mod m)!
  --     Length M = (m - 2) + (r - 1)*(m - 1) + 1 + d0 <= (m - 2) + (m - 2)*(m - 1) + 1 + m
  --              = (m - 1)^2 + m < (m - 1)^2 + 2 + m <= L + m!! EXACT!!
  -- Case 3: u < m, v < m: direct walk u -> ... -> v has length d0 = (v - u) % m <= m - 1!
  --   Let r = (d0 + m - L % m) % m in [0, m - 1]!
  --   - If r = 0: direct walk u -> v (length d0 <= m - 1 <= L) + q loops of m at v!
  --   - If 1 <= r <= m - 1: u -> a (d1 <= m - 1) + (r - 1) loops of (m - 1) at a + a -> w -> b -> ... -> v (1 + d2' <= m + 1)!
  --     Check mod m: d1 + 1 + d2' = (a - u) + 1 + 1 + (v - (a + 3)) ≡ v - u - 1 = d0 - 1 (mod m)!
  --     So M = d1 + (r - 1)*(m - 1) + 1 + (1 + (v - b) % m) ≡ d0 - r ≡ L (mod m)!
  --     Check size of M:
  --       M <= (m - 1) + (m - 2)*(m - 1) + 1 + m = (m - 1)^2 + m + 1 < (m - 1)^2 + 2 + m <= L + m!! EXACT!!
  intro u v L hL
  have hsq_ge : (m - 1) * (m - 1) + 2 ≥ m := by
    have h1 : (m - 1) * (m - 1) ≥ (m - 1) * 4 := Nat.mul_le_mul_left (m - 1) (by omega)
    omega
  by_cases hvm : v.val < m
  · let v' : Fin m := ⟨v.val, hvm⟩
    have hv_eq : emb v' = v := Fin.ext rfl
    let dbv := (v'.val + m - b.val) % m
    have hdbv_lt : dbv < m := Nat.mod_lt _ hm0
    have hbv : HasWalk D dbv (emb b) v := by
      have hw := hwalk_along b dbv
      have hfin : (⟨(b.val + dbv) % m, Nat.mod_lt _ hm0⟩ : Fin m) = v' :=
        Fin.ext (mod_add_sub_self_cancel b.isLt v'.isLt)
      rw [hfin, hv_eq] at hw; exact hw
    have hwv : HasWalk D (dbv + 1) w v := HasWalk.cons hwb hbv
    have hawv : HasWalk D (dbv + 2) (emb a) v := HasWalk.cons haw hwv
    by_cases hum : u.val < m
    · -- Case 3: u < m, v < m
      let u' : Fin m := ⟨u.val, hum⟩
      have hu_eq : emb u' = u := Fin.ext rfl
      let d0 := (v'.val + m - u'.val) % m
      have hd0_lt : d0 < m := Nat.mod_lt _ hm0
      let r := (d0 + m - L % m) % m
      have hr_lt : r < m := Nat.mod_lt _ hm0
      by_cases hr0 : r = 0
      · have hd0_mod : d0 % m = L % m := by
          rw [Nat.mod_eq_of_lt hd0_lt]
          exact mod_sub_zero_imp_eq hd0_lt (Nat.mod_lt L hm0) hr0
        obtain ⟨_, q, hq⟩ := le_and_dvd_of_mod_eq_lt hm0 hd0_mod (by omega)
        have huv : HasWalk D d0 u v := by
          have hw := hwalk_along u' d0
          have hfin : (⟨(u'.val + d0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = v' :=
            Fin.ext (mod_add_sub_self_cancel u'.isLt v'.isLt)
          rw [hfin, hu_eq, hv_eq] at hw; exact hw
        rw [hq]
        exact huv.append (hv_eq ▸ hasWalk_repeat (hloop_m v') q)
      · have hr1 : 1 ≤ r := by omega
        let d1 := (a.val + m - u'.val) % m
        have hd1_lt : d1 < m := Nat.mod_lt _ hm0
        let M := d1 + (r - 1) * (m - 1) + (dbv + 2)
        have hua : HasWalk D d1 u (emb a) := by
          have hw := hwalk_along u' d1
          have hfin : (⟨(u'.val + d1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = a :=
            Fin.ext (mod_add_sub_self_cancel u'.isLt a.isLt)
          rw [hfin, hu_eq] at hw; exact hw
        have hbase : HasWalk D M u v :=
          (hua.append (hasWalk_repeat hloop_m1_a (r - 1))).append hawv
        have hM_mod : M % m = L % m := by
          have hd12 : (d1 + 3 + dbv) % m = d0 := by
            have h1 : (u'.val + (d1 + 3 + dbv)) % m = v'.val := by
              have ha : u'.val + (d1 + 3 + dbv) = (u'.val + d1) + 3 + dbv := by omega
              have hua_mod : (u'.val + d1) % m = a.val := mod_add_sub_self_cancel u'.isLt a.isLt
              have hua3_mod : (u'.val + d1 + 3) % m = b.val := by
                rw [Nat.add_mod, hua_mod, Nat.mod_eq_of_lt (by omega : 3 < m)]
              rw [ha, Nat.add_mod (u'.val + d1 + 3), hua3_mod, Nat.mod_eq_of_lt hdbv_lt]
              exact mod_add_sub_self_cancel b.isLt v'.isLt
            exact mod_add_eq_imp_eq u'.isLt (Nat.mod_lt _ hm0) hd0_lt
              (by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, h1, mod_add_sub_self_cancel u'.isLt v'.isLt])
          have hMr : M + r = (d1 + 3 + dbv) + (r - 1) * m := by
            dsimp only [M]
            have hmul : (r - 1) * (m - 1) + (r - 1) = (r - 1) * m := by
              have hm1 : (m - 1) + 1 = m := by omega
              calc (r - 1) * (m - 1) + (r - 1)
                  = (r - 1) * ((m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ = (r - 1) * m := by rw [hm1]
            omega
          have hMr_mod : (M + r) % m = d0 % m := by
            rw [hMr, Nat.add_mul_mod_self_right, hd12, Nat.mod_eq_of_lt hd0_lt]
          exact mod_eq_of_add_r hm0 (by dsimp only [r]; rw [Nat.mod_eq_of_lt hd0_lt]) hMr_mod
        have hM_lt : M < L + m := by
          have hrm2 : (r - 1) * (m - 1) ≤ (m - 2) * (m - 1) := Nat.mul_le_mul_right (m - 1) (by omega)
          have hquad : (m - 2) * (m - 1) + (m - 1) = (m - 1) * (m - 1) := by
            have hm1 : (m - 2) + 1 = m - 1 := by omega
            calc (m - 2) * (m - 1) + (m - 1)
                = ((m - 2) + 1) * (m - 1) := by rw [Nat.add_mul, Nat.one_mul]
              _ = (m - 1) * (m - 1) := by rw [hm1]
          dsimp only [M]
          omega
        obtain ⟨_, q, hq⟩ := le_and_dvd_of_mod_eq_lt hm0 hM_mod hM_lt
        rw [hq]
        exact hbase.append (hv_eq ▸ hasWalk_repeat (hloop_m v') q)
    · -- Case 2: u = w, v < m
      have huw : u = w := Fin.ext (show u.val = m by omega)
      rw [huw]
      let d0 := dbv + 1
      let r := (d0 % m + m - L % m) % m
      have hr_lt : r < m := Nat.mod_lt _ hm0
      by_cases hr0 : r = 0
      · have hd0_mod : d0 % m = L % m :=
          mod_sub_zero_imp_eq (Nat.mod_lt d0 hm0) (Nat.mod_lt L hm0) hr0
        obtain ⟨_, q, hq⟩ := le_and_dvd_of_mod_eq_lt hm0 hd0_mod (by omega)
        rw [hq]
        exact hwv.append (hv_eq ▸ hasWalk_repeat (hloop_m v') q)
      · have hr1 : 1 ≤ r := by omega
        let M := (m - 2) + (r - 1) * (m - 1) + (dbv + 2)
        have hbase : HasWalk D M w v :=
          (hwa.append (hasWalk_repeat hloop_m1_a (r - 1))).append hawv
        have hM_mod : M % m = L % m := by
          have hMr : M + r = d0 + r * m := by
            dsimp only [M, d0]
            have hmul1 : (r - 1) * (m - 1) + (r - 1) = (r - 1) * m := by
              have hm1 : (m - 1) + 1 = m := by omega
              calc (r - 1) * (m - 1) + (r - 1)
                  = (r - 1) * ((m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
                _ = (r - 1) * m := by rw [hm1]
            have hmul2 : (r - 1) * m + m = r * m := by
              have hr' : (r - 1) + 1 = r := by omega
              calc (r - 1) * m + m
                  = ((r - 1) + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
                _ = r * m := by rw [hr']
            omega
          have hMr_mod : (M + r) % m = d0 % m := by rw [hMr, Nat.add_mul_mod_self_right]
          exact mod_eq_of_add_r hm0 rfl hMr_mod
        have hM_lt : M < L + m := by
          have hrm2 : (r - 1) * (m - 1) ≤ (m - 2) * (m - 1) := Nat.mul_le_mul_right (m - 1) (by omega)
          have hquad : (m - 2) * (m - 1) + (m - 1) = (m - 1) * (m - 1) := by
            have hm1 : (m - 2) + 1 = m - 1 := by omega
            calc (m - 2) * (m - 1) + (m - 1)
                = ((m - 2) + 1) * (m - 1) := by rw [Nat.add_mul, Nat.one_mul]
              _ = (m - 1) * (m - 1) := by rw [hm1]
          dsimp only [M]
          omega
        obtain ⟨_, q, hq⟩ := le_and_dvd_of_mod_eq_lt hm0 hM_mod hM_lt
        rw [hq]
        exact hbase.append (hv_eq ▸ hasWalk_repeat (hloop_m v') q)
  · -- Case 1: v = w! Walk u -> a (d1 <= m-1), q loops of m at a, r loops of (m-1) at a (0 <= r <= m-1), a -> w (1)!
    have hvw : v = w := Fin.ext (show v.val = m by omega)
    rw [hvw]
    obtain ⟨d1, hd1_le, hua⟩ := hu_to_a u
    let base := d1 + 1
    let r := (base % m + m - L % m) % m
    have hr_lt : r < m := Nat.mod_lt _ hm0
    let M := d1 + r * (m - 1) + 1
    have hM_mod : M % m = L % m := by
      have hMr : M + r = base + r * m := by
        dsimp only [M, base]
        have hmul : r * (m - 1) + r = r * m := by
          have hm1 : (m - 1) + 1 = m := by omega
          calc r * (m - 1) + r
              = r * ((m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = r * m := by rw [hm1]
        omega
      have hMr_mod : (M + r) % m = base % m := by rw [hMr, Nat.add_mul_mod_self_right]
      exact mod_eq_of_add_r hm0 rfl hMr_mod
    have hM_lt : M < L + m := by
      have hrm : r * (m - 1) ≤ (m - 1) * (m - 1) := Nat.mul_le_mul_right (m - 1) (by omega)
      dsimp only [M]
      omega
    obtain ⟨_, q, hq⟩ := le_and_dvd_of_mod_eq_lt hm0 hM_mod hM_lt
    -- Walk: u -> a (d1), q loops of m at a, r loops of (m-1) at a, a -> w (1)!
    have htot : HasWalk D (d1 + q * m + r * (m - 1) + 1) u w :=
      ((hua.append (hasWalk_repeat (hloop_m a) q)).append (hasWalk_repeat hloop_m1_a r)).snoc haw
    have hlen : d1 + q * m + r * (m - 1) + 1 = L := by dsimp only [M] at hq; omega
    rwa [hlen] at htot

/-- Subcase 3b Upper Bound (`p = s - 2`, `s >= 8` even):
    If `D` is a strongly connected, primitive digraph on `Fin s` (`s >= 6`, `s` even)
    whose shortest simple cycle has length `s - 2`, then
    `∀ u v : Fin s, HasWalk D (s * s - 4 * s + 6) u v`! -/
theorem subcase_3b_upper {s : Nat} {D : Digraph s} (hs : s ≥ 6) (heven : s % 2 = 0)
    (hsc : StronglyConnected D) (hprim : DigraphPrimitive D)
    (hmin : ∀ C : SimpleCycle D, s - 2 ≤ C.verts.length)
    (hex_s2 : ∃ C : SimpleCycle D, C.verts.length = s - 2) :
    ∀ u v : Fin s, HasWalk D (s * s - 4 * s + 6) u v := by
  -- Step 1: D must have a simple cycle of length s - 1 (otherwise every simple cycle has
  -- length s - 2 or s, both even since s % 2 = 0, contradicting not_primitive_of_all_simpleCycles_dvd!).
  have hex_s1 : ∃ C : SimpleCycle D, C.verts.length = s - 1 := by
    apply Classical.byContradiction
    intro hno
    apply not_primitive_of_all_simpleCycles_dvd (by omega : s ≥ 1) (d := 2) (by omega) _ hprim
    intro C
    have h1 := hmin C
    have h2 : C.verts.length ≤ s :=
      Nat.le_trans (nodup_length_le_finCard (P := fun _ : Fin s => True) C.verts C.nodup (fun _ _ => trivial))
        (finCard_le _)
    have hne : C.verts.length ≠ s - 1 := fun heq => hno ⟨C, heq⟩
    have hcases : C.verts.length = s - 2 ∨ C.verts.length = s := by omega
    rcases hcases with h | h <;> (rw [h]; omega)
  obtain ⟨Cm, hCm_len⟩ := hex_s1
  let m := s - 1
  have hm : m ≥ 5 := by omega
  have hm0 : m > 0 := by omega
  -- Find the unique vertex w0 ∉ Cm.verts:
  have hex_w0 : ∃ w0 : Fin s, w0 ∉ Cm.verts := by
    apply Classical.byContradiction
    intro hno
    have hall : ∀ x : Fin s, x ∈ Cm.verts := fun x =>
      Classical.byContradiction (fun hx => hno ⟨x, hx⟩)
    have hcard : finCard (fun z => z ∈ Cm.verts) = s := by
      have h1 : finCard (fun _ : Fin s => True) ≤ finCard (fun z => z ∈ Cm.verts) :=
        finCard_mono (fun z _ => hall z)
      have h2 := finCard_le (fun z => z ∈ Cm.verts)
      have htop : finCard (fun _ : Fin s => True) = s := by
        have h := finCard_add_not (fun _ : Fin s => True)
        have h0 : finCard (fun _ : Fin s => ¬ True) = 0 := by
          simp only [finCard, finList]
          have : (List.finRange s).filter (fun _ => pdec (¬ True)) = [] :=
            List.filter_eq_nil_iff.mpr (fun _ _ ht => ((pdec_true_iff _).mp ht) trivial)
          rw [this]; rfl
        omega
      omega
    have hle : finCard (fun z => z ∈ Cm.verts) ≤ Cm.verts.length := by
      suffices ∀ {α : Type} [DecidableEq α] (l1 l2 : List α),
          l1.Nodup → (∀ x ∈ l1, x ∈ l2) → l1.length ≤ l2.length by
        exact this (finList (fun z => z ∈ Cm.verts)) Cm.verts (finList_nodup _)
          (fun x hx => (mem_finList_iff _ x).mp hx)
      intro α _ l1
      induction l1 with
      | nil => intro _ _ _; exact Nat.zero_le _
      | cons a t ih =>
        intro l2 hnd hmem
        have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
        have ha2 : a ∈ l2 := hmem a (List.mem_cons_self ..)
        have hsub2 : ∀ x ∈ t, x ∈ l2.erase a := by
          intro x hxt
          have hne : x ≠ a := fun h => hna (h ▸ hxt)
          exact (List.mem_erase_of_ne hne).mpr (hmem x (List.mem_cons_of_mem a hxt))
        have hle := ih (l2.erase a) hndt hsub2
        have herase : (l2.erase a).length + 1 = l2.length := by
          rw [List.length_erase_of_mem ha2]
          have hpos : l2.length ≥ 1 := List.length_pos_of_mem ha2
          omega
        simp only [List.length_cons]; omega
    omega
  obtain ⟨w0, hw0_not⟩ := hex_w0
  -- Build bijection f : Fin (m + 1) → Fin s mapping i < m to Cm.verts[i] and m to w0!
  let f : Fin (m + 1) → Fin s := fun i =>
    if hi : i.val < m then Cm.verts.get ⟨i.val, by omega⟩ else w0
  have hf_inj : ∀ i1 i2 : Fin (m + 1), f i1 = f i2 → i1 = i2 := by
    intro i1 i2 h
    dsimp only [f] at h
    split at h <;> split at h
    · exact Fin.ext (congrArg (Fin.val (n := Cm.verts.length)) (nodup_get_inj Cm.nodup h))
    · exfalso; exact hw0_not (h ▸ List.get_mem Cm.verts _)
    · exfalso; exact hw0_not (h.symm ▸ List.get_mem Cm.verts _)
    · exact Fin.ext (by omega)
  have hf_surj : ∀ x : Fin s, ∃ i : Fin (m + 1), f i = x := by
    intro x
    by_cases hx : x ∈ Cm.verts
    · obtain ⟨⟨i, hi⟩, heq⟩ := List.get_of_mem hx
      refine ⟨⟨i, by omega⟩, ?_⟩
      dsimp only [f]
      have him : i < m := by omega
      simp only [him, ↓reduceDIte]
      exact heq
    · -- x ∉ Cm.verts and w0 ∉ Cm.verts: since finCard (· ∈ Cm.verts) = m = s - 1, there is only ONE element not in Cm.verts!
      have hxw : x = w0 := by
        apply Classical.byContradiction
        intro hne
        have hcard_c : finCard (fun z => z ∈ Cm.verts) ≥ m := by
          have := nodup_length_le_finCard (P := fun z => z ∈ Cm.verts) Cm.verts Cm.nodup (fun _ h => h)
          omega
        have hcomp : finCard (fun z => z ∉ Cm.verts) ≤ 1 := by
          have := finCard_add_not (fun z => z ∈ Cm.verts)
          omega
        have h2 : finCard (fun z => z ∉ Cm.verts) ≥ 2 := by
          have hnd2 : ([x, w0] : List (Fin s)).Nodup :=
            List.nodup_cons.mpr ⟨by simp [hne], List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩⟩
          have hle2 := nodup_length_le_finCard (P := fun z => z ∉ Cm.verts) [x, w0] hnd2
            (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)
          simpa using hle2
        omega
      refine ⟨⟨m, by omega⟩, ?_⟩
      dsimp only [f]
      have hnm : ¬ (m < m) := by omega
      simp only [hnm, ↓reduceDIte]
      exact hxw.symm
  -- Pull back D to D' : Digraph (m + 1):
  let D' : Digraph (m + 1) := fun i1 i2 => D (f i1) (f i2)
  have hD'_cyc : ∀ i : Fin m,
      D' ⟨i.val, by omega⟩ ⟨(i.val + 1) % m, by have := Nat.mod_lt (i.val + 1) hm0; omega⟩ := by
    intro i
    have he := Cm.edges ⟨i.val, by omega⟩
    dsimp only [D', f]
    have h1 : i.val < m := i.isLt
    have h2 : (i.val + 1) % m < m := Nat.mod_lt _ hm0
    simp only [h1, h2, ↓reduceDIte]
    have hfin : (⟨(i.val + 1) % m, by omega⟩ : Fin Cm.verts.length) =
                ⟨(i.val + 1) % Cm.verts.length, Nat.mod_lt _ Cm.nonempty⟩ := by
      apply Fin.ext; dsimp only; rw [hCm_len]
    rw [hfin]; exact he
  have hD'_min : ∀ C' : SimpleCycle D', s - 2 ≤ C'.verts.length := by
    intro C'
    let C : SimpleCycle D := {
      verts := C'.verts.map f
      nonempty := by simp [C'.nonempty]
      nodup := by
        suffices ∀ l : List (Fin (m + 1)), l.Nodup → (l.map f).Nodup from this C'.verts C'.nodup
        intro l
        induction l with
        | nil => intro _; exact List.nodup_nil
        | cons a t ih =>
          intro hnd
          have ⟨hna, hndt⟩ := List.nodup_cons.mp hnd
          apply List.nodup_cons.mpr
          refine ⟨fun hmem => ?_, ih hndt⟩
          obtain ⟨b, hbt, hfb⟩ := List.mem_map.mp hmem
          exact hna ((hf_inj b a hfb) ▸ hbt)
      edges := fun ⟨i, hi⟩ => by
        have hi' : i < C'.verts.length := by simp at hi; exact hi
        have he := C'.edges ⟨i, hi'⟩
        have hlen_m : (C'.verts.map f).length = C'.verts.length := List.length_map ..
        have hget1 : (C'.verts.map f).get ⟨i, hi⟩ = f (C'.verts.get ⟨i, hi'⟩) := by simp
        have hget2 : (C'.verts.map f).get ⟨(i + 1) % (C'.verts.map f).length, Nat.mod_lt _ (by omega)⟩ =
                     f (C'.verts.get ⟨(i + 1) % C'.verts.length, Nat.mod_lt _ C'.nonempty⟩) := by
          simp [hlen_m]
        rw [hget1, hget2]; exact he
    }
    simpa [C] using hmin C
  have hwalk_D'_to_D : ∀ {k : Nat} {i1 i2 : Fin (m + 1)},
      HasWalk D' k i1 i2 → HasWalk D k (f i1) (f i2) := by
    intro k i1 i2 hw
    induction hw with
    | nil _ => exact HasWalk.nil _
    | cons he _ ih => exact HasWalk.cons he ih
  have htarget_eq : s * s - 4 * s + 6 = (m - 1) * (m - 1) + 2 := by
    have h1 : (m - 1) * (m - 1) + 4 * m = m * m + 2 * m + 1 := by
      have hm1 : (m - 1) + 1 = m := by omega
      have h1a : (m - 1) * (m - 1) + (m - 1) = (m - 1) * m := by
        calc (m - 1) * (m - 1) + (m - 1) = (m - 1) * ((m - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (m - 1) * m := by rw [hm1]
      have h1b : (m - 1) * m + m = m * m := by
        calc (m - 1) * m + m = ((m - 1) + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
          _ = m * m := by rw [hm1]
      omega
    have h2 : s * s = m * m + 2 * m + 1 := by
      have hs1 : m + 1 = s := by omega
      calc s * s = (m + 1) * (m + 1) := by rw [hs1]
        _ = m * m + m + (m + 1) := by rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        _ = m * m + 2 * m + 1 := by omega
    have h4s : 4 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
    omega
  -- Split on whether D' has a +2 chord on {0..m-1}!
  by_cases hchord : ∃ c : Fin m,
      D' ⟨c.val, by omega⟩ ⟨(c.val + 2) % m, by have := Nat.mod_lt (c.val + 2) hm0; omega⟩
  · -- Case (i): D' restricted to Fin m contains W_m!
    obtain ⟨c, hc⟩ := hchord
    let Dm : Digraph m := fun i1 i2 => D' ⟨i1.val, by omega⟩ ⟨i2.val, by omega⟩
    have hWm := wielandt_walks hm (D := Dm) hD'_cyc c hc
    have hDm_to_D' : ∀ {k : Nat} {i1 i2 : Fin m},
        HasWalk Dm k i1 i2 → HasWalk D' k ⟨i1.val, by omega⟩ ⟨i2.val, by omega⟩ := by
      intro k i1 i2 hw
      induction hw with
      | nil _ => exact HasWalk.nil _
      | cons he _ ih => exact HasWalk.cons he ih
    -- Vertex m in D' has an in-neighbor a < m and an out-neighbor b < m (by strong connectivity of D)!
    have hin_w : ∃ a : Fin m, D' ⟨a.val, by omega⟩ ⟨m, by omega⟩ := by
      have ⟨k, hw⟩ := hsc (f ⟨0, by omega⟩) (f ⟨m, by omega⟩)
      -- Extract last edge before hitting w0 = f ⟨m, _⟩:
      suffices ∀ {len : Nat} {u : Fin s}, u ≠ w0 → HasWalk D len u w0 →
          ∃ a : Fin m, D' ⟨a.val, by omega⟩ ⟨m, by omega⟩ by
        have hne : f ⟨0, by omega⟩ ≠ w0 := by
          intro h; apply hw0_not; rw [← h]; dsimp only [f]; simp [hm0]
        have hfm : f ⟨m, by omega⟩ = w0 := by dsimp only [f]; simp
        rw [hfm] at hw
        exact this hne hw
      intro len
      induction len with
      | zero => intro u hne hw; exact absurd (HasWalk.zero_iff.mp hw) hne
      | succ len ih =>
        intro u hne hw
        cases hw with
        | @cons _ _ x _ he hw' =>
          by_cases hxw : x = w0
          · rw [hxw] at he
            obtain ⟨iu, hiu⟩ := hf_surj u
            have hium : iu.val < m := by
              by_cases h : iu.val < m
              · exact h
              · exfalso
                have hiu_eq : iu = ⟨m, by omega⟩ := Fin.ext (show iu.val = m by omega)
                rw [hiu_eq] at hiu
                have hfm : f ⟨m, by omega⟩ = w0 := by dsimp only [f]; simp
                exact hne (hiu.symm.trans hfm)
            refine ⟨⟨iu.val, hium⟩, ?_⟩
            dsimp only [D']
            have h1 : f ⟨iu.val, by omega⟩ = u := by
              have : (⟨iu.val, by omega⟩ : Fin (m + 1)) = iu := Fin.ext rfl
              rw [this]; exact hiu
            have h2 : f ⟨m, by omega⟩ = w0 := by dsimp only [f]; simp
            rw [h1, h2]; exact he
          · exact ih hxw hw'
    have hout_w : ∃ b : Fin m, D' ⟨m, by omega⟩ ⟨b.val, by omega⟩ := by
      have ⟨k, hw⟩ := hsc (f ⟨m, by omega⟩) (f ⟨0, by omega⟩)
      suffices ∀ {len : Nat} {v : Fin s}, v ≠ w0 → HasWalk D len w0 v →
          ∃ b : Fin m, D' ⟨m, by omega⟩ ⟨b.val, by omega⟩ by
        have hne : f ⟨0, by omega⟩ ≠ w0 := by
          intro h; apply hw0_not; rw [← h]; dsimp only [f]; simp [hm0]
        have hfm : f ⟨m, by omega⟩ = w0 := by dsimp only [f]; simp
        rw [hfm] at hw
        exact this hne hw
      intro len
      induction len with
      | zero => intro v hne hw; exact absurd (HasWalk.zero_iff.mp hw).symm hne
      | succ len ih =>
        intro v hne hw
        cases hw with
        | @cons _ _ x _ he hw' =>
          by_cases hxw : x = w0
          · rw [hxw] at hw'; exact ih hne hw'
          · obtain ⟨ix, hix⟩ := hf_surj x
            have hixm : ix.val < m := by
              by_cases h : ix.val < m
              · exact h
              · exfalso
                have hix_eq : ix = ⟨m, by omega⟩ := Fin.ext (show ix.val = m by omega)
                rw [hix_eq] at hix
                have hfm : f ⟨m, by omega⟩ = w0 := by dsimp only [f]; simp
                exact hxw (hix.symm.trans hfm)
            refine ⟨⟨ix.val, hixm⟩, ?_⟩
            dsimp only [D']
            have h1 : f ⟨m, by omega⟩ = w0 := by dsimp only [f]; simp
            have h2 : f ⟨ix.val, by omega⟩ = x := by
              have : (⟨ix.val, by omega⟩ : Fin (m + 1)) = ix := Fin.ext rfl
              rw [this]; exact hix
            rw [h1, h2]; exact he
    obtain ⟨a, haw⟩ := hin_w
    obtain ⟨b, hwb⟩ := hout_w
    -- Note b ≠ a (otherwise a -> m -> a is a 2-cycle, contradicting s - 2 >= 4)!
    have hba_ne : b ≠ a := by
      intro heq; subst heq
      have hclosed : HasWalk D' 2 ⟨m, by omega⟩ ⟨m, by omega⟩ :=
        HasWalk.cons hwb (HasWalk.cons haw (HasWalk.nil _))
      obtain ⟨C, hCle⟩ := exists_simpleCycle_of_closedWalk 2 ⟨m, by omega⟩ (by omega) hclosed
      have hge := hD'_min C
      omega
    intro u v
    obtain ⟨iu, hiu⟩ := hf_surj u
    obtain ⟨iv, hiv⟩ := hf_surj v
    rw [← hiu, ← hiv, htarget_eq]
    apply hwalk_D'_to_D
    by_cases hium : iu.val < m <;> by_cases hivm : iv.val < m
    · have hw := hWm.1 ⟨iu.val, hium⟩ ⟨iv.val, hivm⟩ ((m - 1) * (m - 1) + 2) (by omega)
      exact hDm_to_D' hw
    · have hivw : iv = ⟨m, by omega⟩ := Fin.ext (show iv.val = m by omega)
      rw [hivw]
      have hw := hDm_to_D' (hWm.1 ⟨iu.val, hium⟩ a ((m - 1) * (m - 1) + 1) (by omega))
      exact hw.snoc haw
    · have hiuw : iu = ⟨m, by omega⟩ := Fin.ext (show iu.val = m by omega)
      rw [hiuw]
      have hw := hDm_to_D' (hWm.1 b ⟨iv.val, hivm⟩ ((m - 1) * (m - 1) + 1) (by omega))
      exact HasWalk.cons hwb hw
    · have hiuw : iu = ⟨m, by omega⟩ := Fin.ext (show iu.val = m by omega)
      have hivw : iv = ⟨m, by omega⟩ := Fin.ext (show iv.val = m by omega)
      rw [hiuw, hivw]
      have hw := hDm_to_D' (hWm.2 b a hba_ne ((m - 1) * (m - 1)) (by omega))
      exact HasWalk.cons hwb (hw.snoc haw)
  · -- Case (ii): NO +2 chord on {0..m-1}!
    -- Step A: Every edge u -> v in D' with u < m, v < m must satisfy v = (u + 1) % m!
    have hwalk_along_m : ∀ (x : Fin m) (t : Nat),
        HasWalk D' t ⟨x.val, by omega⟩ ⟨(x.val + t) % m, by have := Nat.mod_lt (x.val + t) hm0; omega⟩ := by
      intro x t
      induction t with
      | zero =>
        have hfin : (⟨(x.val + 0) % m, by have := Nat.mod_lt (x.val + 0) hm0; omega⟩ : Fin (m + 1)) =
                    ⟨x.val, by omega⟩ := Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt])
        rw [hfin]; exact HasWalk.nil _
      | succ t ih =>
        have hstep := hD'_cyc ⟨(x.val + t) % m, Nat.mod_lt _ hm0⟩
        have hfin : (⟨((x.val + t) % m + 1) % m, by have := Nat.mod_lt ((x.val + t) % m + 1) hm0; omega⟩ : Fin (m + 1)) =
                    ⟨(x.val + (t + 1)) % m, by have := Nat.mod_lt (x.val + (t + 1)) hm0; omega⟩ := by
          apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
        exact ih.snoc (hfin ▸ hstep)
    have hD'_inner_edges : ∀ u v : Fin m,
        D' ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ → v.val = (u.val + 1) % m := by
      intro u v huv
      let d := (u.val + m - v.val) % m
      have hd_lt : d < m := Nat.mod_lt _ hm0
      have hvd : (v.val + d) % m = u.val := mod_add_sub_self_cancel v.isLt u.isLt
      have hvu : HasWalk D' d ⟨v.val, by omega⟩ ⟨u.val, by omega⟩ := by
        have hw := hwalk_along_m v d
        have hfin : (⟨(v.val + d) % m, by omega⟩ : Fin (m + 1)) = ⟨u.val, by omega⟩ := Fin.ext hvd
        rwa [hfin] at hw
      have hclosed : HasWalk D' (d + 1) ⟨u.val, by omega⟩ ⟨u.val, by omega⟩ := HasWalk.cons huv hvu
      obtain ⟨C, hCle⟩ := exists_simpleCycle_of_closedWalk (d + 1) ⟨u.val, by omega⟩ (by omega) hclosed
      have hge := hD'_min C
      -- So d >= m - 2, i.e., d = m - 1 or d = m - 2!
      by_cases hd1 : d = m - 1
      · have h1 : (u.val + 1) % m = ((v.val + (m - 1)) % m + 1) % m := by rw [← hd1, hvd]
        rw [h1, Nat.mod_add_mod]
        have h2 : v.val + (m - 1) + 1 = v.val + m := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
      · exfalso
        have hd2 : d = m - 2 := by omega
        have hv2 : v.val = (u.val + 2) % m := by
          have h1 : (u.val + 2) % m = ((v.val + (m - 2)) % m + 2) % m := by rw [← hd2, hvd]
          rw [h1, Nat.mod_add_mod]
          have h2 : v.val + (m - 2) + 2 = v.val + m := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
        have hfin : (⟨v.val, by omega⟩ : Fin (m + 1)) =
                    ⟨(u.val + 2) % m, by have := Nat.mod_lt (u.val + 2) hm0; omega⟩ := Fin.ext hv2
        rw [hfin] at huv
        exact hchord ⟨u, huv⟩
    -- Step B: Pull back the (s-2)-cycle Cs2 to D' and extract a -> m -> (a + 3) % m!
    obtain ⟨Cs2, hCs2_len⟩ := hex_s2
    -- Map Cs2.verts via f^{-1} into D':
    have hinv_exists : ∀ x : Fin s, ∃ i : Fin (m + 1), f i = x := hf_surj
    -- Actually, Cs2 gives a closed walk of length m - 1 in D' that MUST visit ⟨m, _⟩
    -- (because any closed walk staying in {0..m-1} only uses +1 edges, so its length is divisible by m!).
    have hex_shortcut : ∃ a : Fin m,
        D' ⟨a.val, by omega⟩ ⟨m, by omega⟩ ∧
        D' ⟨m, by omega⟩ ⟨(a.val + 3) % m, by have := Nat.mod_lt (a.val + 3) hm0; omega⟩ := by
      -- First show w0 ∈ Cs2.verts!
      have hw0_in : w0 ∈ Cs2.verts := by
        apply Classical.byContradiction
        intro hnot
        -- Every vertex of Cs2 is in {f i | i < m}, so every edge of Cs2 is a +1 edge mod m!
        -- Track position mod m along the closed walk of length m - 1:
        -- After t steps from x0, position is (x0 + t) % m; at t = m - 1, (x0 + m - 1) % m = x0, impossible!
        have hstep_pos : ∀ (t : Nat) (x y : Fin m),
            (∀ v : Fin (m + 1), HasWalk D' t ⟨x.val, by omega⟩ v → True) → True := fun _ _ _ _ => trivial
        -- Directly lift Cs2.closed_walk to a walk in Fin m (using only +1 edges):
        have hidx : ∀ k : Fin Cs2.verts.length, ∃ i : Fin m, f ⟨i.val, by omega⟩ = Cs2.verts.get k := by
          intro k
          obtain ⟨i, hi⟩ := hf_surj (Cs2.verts.get k)
          have him : i.val < m := by
            by_cases h : i.val < m
            · exact h
            · exfalso
              have hi_eq : i = ⟨m, by omega⟩ := Fin.ext (show i.val = m by omega)
              rw [hi_eq] at hi
              have hfm : f ⟨m, by omega⟩ = w0 := by dsimp only [f]; simp
              exact hnot ((hi.symm.trans hfm) ▸ List.get_mem Cs2.verts k)
          exact ⟨⟨i.val, him⟩, hi⟩
        -- By induction on t, the t-th vertex along Cs2 has index (i0 + t) % m!
        obtain ⟨i0, hi0⟩ := hidx ⟨0, Cs2.nonempty⟩
        have hpos : ∀ t : Nat, t ≤ Cs2.verts.length →
            f ⟨(i0.val + t) % m, by have := Nat.mod_lt (i0.val + t) hm0; omega⟩ =
            Cs2.verts.get ⟨t % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩ := by
          intro t
          induction t with
          | zero =>
            intro _
            have h0 : (i0.val + 0) % m = i0.val := by rw [Nat.add_zero, Nat.mod_eq_of_lt i0.isLt]
            have hfin : (⟨(i0.val + 0) % m, by have := Nat.mod_lt (i0.val + 0) hm0; omega⟩ : Fin (m + 1)) =
                        ⟨i0.val, by omega⟩ := Fin.ext h0
            rw [hfin]; simpa using hi0
          | succ t ih =>
            intro ht
            have hprev := ih (by omega)
            have he := Cs2.edges ⟨t % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩
            obtain ⟨inxt, hinxt⟩ := hidx ⟨(t % Cs2.verts.length + 1) % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩
            rw [← hprev, ← hinxt] at he
            have hval := hD'_inner_edges ⟨(i0.val + t) % m, Nat.mod_lt _ hm0⟩ inxt he
            have hmod_t : (⟨(t % Cs2.verts.length + 1) % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩ : Fin Cs2.verts.length) =
                          ⟨(t + 1) % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩ :=
              Fin.ext (Nat.mod_add_mod t Cs2.verts.length 1)
            rw [hmod_t] at hinxt
            rw [← hinxt]
            congr 1; apply Fin.ext; dsimp only
            rw [hval, Nat.mod_add_mod, Nat.add_assoc]
        have hfull := hpos Cs2.verts.length (Nat.le_refl _)
        have hfin0 : (⟨Cs2.verts.length % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩ : Fin Cs2.verts.length) =
                     ⟨0, Cs2.nonempty⟩ := Fin.ext (Nat.mod_self _)
        rw [hfin0, ← hi0] at hfull
        have heq := hf_inj _ _ hfull
        have hval : (i0.val + Cs2.verts.length) % m = i0.val := congrArg Fin.val heq
        rw [hCs2_len] at hval
        have hm1_eq : (m - 1) = 0 :=
          mod_add_eq_imp_eq i0.isLt (by omega) hm0 (by rw [Nat.add_zero, Nat.mod_eq_of_lt i0.isLt]; exact hval)
        omega
      -- Since w0 ∈ Cs2.verts, let kw be the index of w0 in Cs2.verts!
      obtain ⟨kw, hkw⟩ := List.get_of_mem hw0_in
      have hother : ∀ k : Fin Cs2.verts.length, k ≠ kw →
          ∃ i : Fin m, f ⟨i.val, by omega⟩ = Cs2.verts.get k := by
        intro k hne
        obtain ⟨i, hi⟩ := hf_surj (Cs2.verts.get k)
        have him : i.val < m := by
          by_cases h : i.val < m
          · exact h
          · exfalso
            have hi_eq : i = ⟨m, by omega⟩ := Fin.ext (show i.val = m by omega)
            rw [hi_eq] at hi
            have hfm : f ⟨m, by omega⟩ = w0 := by dsimp only [f]; simp
            have hget_eq : Cs2.verts.get k = Cs2.verts.get kw := (hi.symm.trans hfm).trans hkw.symm
            exact hne (nodup_get_inj Cs2.nodup hget_eq)
        exact ⟨⟨i.val, him⟩, hi⟩
      have hlen_c : Cs2.verts.length = m - 1 := by omega
      let kb : Fin Cs2.verts.length := ⟨(kw.val + 1) % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩
      have hkb_ne : kb ≠ kw := by
        intro h
        have hv : (kw.val + 1) % Cs2.verts.length = kw.val := congrArg Fin.val h
        have h10 : 1 = 0 := mod_add_eq_imp_eq kw.isLt (by omega) Cs2.nonempty
          (by rw [hv, Nat.add_zero, Nat.mod_eq_of_lt kw.isLt])
        omega
      obtain ⟨ib, hib⟩ := hother kb hkb_ne
      -- Edge w0 -> ib:
      have hwb' : D' ⟨m, by omega⟩ ⟨ib.val, by omega⟩ := by
        have he := Cs2.edges kw
        dsimp only [D']
        have hfm : f ⟨m, by omega⟩ = w0 := by dsimp only [f]; simp
        rw [hfm, ← hkw, hib]
        exact he
      -- Walk m - 3 steps along Cs2 from kb: all intermediate vertices are ≠ kw, so all edges are +1 mod m!
      have hpos : ∀ t : Nat, t ≤ m - 3 →
          f ⟨(ib.val + t) % m, by have := Nat.mod_lt (ib.val + t) hm0; omega⟩ =
          Cs2.verts.get ⟨(kw.val + 1 + t) % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩ := by
        intro t
        induction t with
        | zero =>
          intro _
          have h0 : (ib.val + 0) % m = ib.val := by rw [Nat.add_zero, Nat.mod_eq_of_lt ib.isLt]
          have hfin : (⟨(ib.val + 0) % m, by have := Nat.mod_lt (ib.val + 0) hm0; omega⟩ : Fin (m + 1)) =
                      ⟨ib.val, by omega⟩ := Fin.ext h0
          rw [hfin]; simpa [kb] using hib
        | succ t ih =>
          intro ht
          have hprev := ih (by omega)
          let kcur : Fin Cs2.verts.length := ⟨(kw.val + 1 + t) % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩
          let knxt : Fin Cs2.verts.length := ⟨(kcur.val + 1) % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩
          have hknxt_val : knxt.val = (kw.val + 1 + (t + 1)) % Cs2.verts.length := by
            dsimp only [knxt, kcur]; rw [Nat.mod_add_mod, Nat.add_assoc]
          have hknxt_ne : knxt ≠ kw := by
            intro h
            have hv : (kw.val + (t + 2)) % Cs2.verts.length = kw.val := by
              have : kw.val + 1 + (t + 1) = kw.val + (t + 2) := by omega
              rw [← this, ← hknxt_val]; exact congrArg Fin.val h
            have h0 : t + 2 = 0 := mod_add_eq_imp_eq kw.isLt (by omega) Cs2.nonempty
              (by rw [hv, Nat.add_zero, Nat.mod_eq_of_lt kw.isLt])
            omega
          obtain ⟨inxt, hinxt⟩ := hother knxt hknxt_ne
          have he := Cs2.edges kcur
          rw [← hprev, ← hinxt] at he
          have hval := hD'_inner_edges ⟨(ib.val + t) % m, Nat.mod_lt _ hm0⟩ inxt he
          have hfin_k : knxt = ⟨(kw.val + 1 + (t + 1)) % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩ :=
            Fin.ext hknxt_val
          rw [hfin_k] at hinxt
          rw [← hinxt]
          congr 1; apply Fin.ext; dsimp only
          rw [hval, Nat.mod_add_mod, Nat.add_assoc]
      -- At t = m - 3: vertex ia = (ib + m - 3) % m has edge to w0!
      let ia : Fin m := ⟨(ib.val + (m - 3)) % m, Nat.mod_lt _ hm0⟩
      have hia_eq := hpos (m - 3) (Nat.le_refl _)
      let ka : Fin Cs2.verts.length := ⟨(kw.val + 1 + (m - 3)) % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩
      have haw' : D' ⟨ia.val, by omega⟩ ⟨m, by omega⟩ := by
        have he := Cs2.edges ka
        dsimp only [D']
        have hfm : f ⟨m, by omega⟩ = w0 := by dsimp only [f]; simp
        have hka_nxt : (⟨(ka.val + 1) % Cs2.verts.length, Nat.mod_lt _ Cs2.nonempty⟩ : Fin Cs2.verts.length) = kw := by
          apply Fin.ext; dsimp only [ka]; rw [Nat.mod_add_mod]
          have : kw.val + 1 + (m - 3) + 1 = kw.val + Cs2.verts.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt kw.isLt]
        rw [hfm, hia_eq, ← hkw]
        rwa [hka_nxt] at he
      -- And (ia + 3) % m = ib!
      have hib_eq : (ia.val + 3) % m = ib.val := by
        dsimp only [ia]; rw [Nat.mod_add_mod]
        have : ib.val + (m - 3) + 3 = ib.val + m := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ib.isLt]
      have hfin_b : (⟨(ia.val + 3) % m, by have := Nat.mod_lt (ia.val + 3) hm0; omega⟩ : Fin (m + 1)) =
                    ⟨ib.val, by omega⟩ := Fin.ext hib_eq
      exact ⟨ia, haw', hfin_b ▸ hwb'⟩
    obtain ⟨a, haw, hwb⟩ := hex_shortcut
    intro u v
    obtain ⟨iu, hiu⟩ := hf_surj u
    obtain ⟨iv, hiv⟩ := hf_surj v
    rw [← hiu, ← hiv, htarget_eq]
    exact hwalk_D'_to_D (shortcut_walks hm hD'_cyc a haw hwb iu iv ((m - 1) * (m - 1) + 2) (Nat.le_refl _))

-- ============================================================================
-- Section 8: Witnesses for 1 and n^2 - 4n + 6 in R_j(2, n), and Main Theorems
-- ============================================================================

/-- Witness: `1 ∈ R_j(2, n)` for all `n >= 2` and all `j : Fin n`.
    Take the star digraph `D u v ↔ v = j`: every `u` has an edge to `j`,
    and some `j' ≠ j` has no incoming edges, so `D` is not primitive. -/
theorem one_in_Rj (R : Type) [PosSemiring R] {n : Nat} (hn : n ≥ 2) (j : Fin n) :
    InRj R 1 n j 1 := by
  rw [inRj_iff_digraph]
  let D : Digraph n := fun _ v => v = j
  refine ⟨D, ?_, by omega, fun u => HasWalk.cons rfl (HasWalk.nil j), fun t ht1 ht2 => by omega⟩
  intro ⟨K, hK, hKall⟩
  -- Pick j' ≠ j
  let j' : Fin n := if j.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hne : j' ≠ j := by
    dsimp only [j']
    split
    · intro h; have hval := congrArg Fin.val h; dsimp only at hval; omega
    · intro h; have hval := congrArg Fin.val h; dsimp only at hval; omega
  have hw := hKall j j'
  -- Any walk of length K >= 1 in D must end at j!
  have hend : ∀ {k : Nat} {u v : Fin n}, k ≥ 1 → HasWalk D k u v → v = j := by
    intro k
    induction k with
    | zero => intro _ _ h; omega
    | succ k ih =>
      intro u v _ hw
      cases hw with
      | cons he hw' =>
        cases k with
        | zero => cases hw'; exact he
        | succ k' => exact ih (by omega) hw'
  exact hne (hend hK hw)

/-- Witness: `n^2 - 4n + 6 ∈ R_j(2, n)` for all `n >= 3` and all `j : Fin n`
    (Proposition 4.6 of arXiv:1408.3457: Wielandt digraph `W_{n-1}` + source vertex `x`). -/
theorem max_in_Rj (R : Type) [PosSemiring R] {n : Nat} (hn : n ≥ 4) (j : Fin n) :
    InRj R 1 n j (n * n - 4 * n + 6) := by
  -- By permutation symmetry, it suffices to build the digraph on Fin n for j = 1 (or any fixed index)
  -- and permute it to j! Even simpler: directly define the digraph shifted by j!
  -- Let s = n - 1 >= 2. Map Fin n bijectively to Fin (s + 1) sending j to ⟨1, _⟩ (wait: in W_s with
  -- cycle 0->1->...->s-1->0 and chord 0->2, vertex 1 has the unique maximal distance (s-1)^2 + 1 to 1!).
  -- Attach tail vertex s with edge s -> 1!
  -- Wait: if s -> 1 and 1 has NO walk of length (s-1)^2 to 1 in W_s, then s has NO walk of length (s-1)^2 + 1 to 1!
  -- And EVERY vertex has a walk of length (s-1)^2 + 2 = n^2 - 4n + 6 to 1!
  rw [inRj_iff_digraph]
  let s := n - 1
  have hs : s ≥ 2 := by omega
  have hs0 : s > 0 := by omega
  -- Standard M2 digraph on Fin n with target vertex `t0 = ⟨1, by omega⟩` (or `⟨0, _⟩` if s = 2? No, s >= 2 so 1 < s < n!):
  -- Vertices 0..s-1 form W_s (i -> (i+1)%s and 0 -> 2%s); vertex s has edge s -> 1 (where 1 < s!).
  let M2 : Digraph n := fun u v =>
    if hu : u.val < s then
      if hv : v.val < s then
        v.val = (u.val + 1) % s ∨ (u.val = 0 ∧ v.val = 2 % s)
      else False
    else
      v.val = 1
  let target : Fin n := ⟨1, by omega⟩
  -- Swap `j` and `target`:
  let swap : Fin n → Fin n := fun x =>
    if x = j then target else if x = target then j else x
  have hswap_inv : ∀ x : Fin n, swap (swap x) = x := by
    intro x
    dsimp only [swap]
    by_cases h1 : x = j
    · subst h1; simp
    · by_cases h2 : x = target
      · subst h2; simp [h1]
      · simp [h1, h2]
  have hswap_j : swap j = target := by dsimp only [swap]; simp
  let D : Digraph n := fun u v => M2 (swap u) (swap v)
  have hwalk_iff : ∀ {k : Nat} {u v : Fin n},
      HasWalk D k u v ↔ HasWalk M2 k (swap u) (swap v) := by
    intro k u v
    constructor
    · intro hw; induction hw with
      | nil _ => exact HasWalk.nil _
      | cons he _ ih => exact HasWalk.cons he ih
    · intro hw
      suffices ∀ {k : Nat} {a b : Fin n}, HasWalk M2 k a b → HasWalk D k (swap a) (swap b) by
        have h := this hw; rwa [hswap_inv u, hswap_inv v] at h
      intro k a b hw
      induction hw with
      | nil _ => exact HasWalk.nil _
      | cons he _ ih =>
        apply HasWalk.cons _ ih
        dsimp only [D]; rwa [hswap_inv, hswap_inv]
  -- 1. M2 is NOT primitive (vertex s has no incoming edges!).
  have hM2_np : ¬ DigraphPrimitive M2 := by
    intro ⟨K, hK, hKall⟩
    have hw := hKall target ⟨s, by omega⟩
    have hno_in : ∀ {k : Nat} {u : Fin n}, k ≥ 1 → ¬ HasWalk M2 k u ⟨s, by omega⟩ := by
      intro k
      induction k with
      | zero => intro _ h; omega
      | succ k ih =>
        intro u _ hw
        cases hw with
        | @cons _ _ x _ he hw' =>
          cases k with
          | zero =>
            cases hw'
            dsimp only [M2] at he
            split at he
            · split at he
              · omega
              · exact he
            · omega
          | succ k' => exact ih (by omega) hw'
    exact hno_in hK hw
  have hD_np : ¬ DigraphPrimitive D := by
    intro ⟨K, hK, hKall⟩
    apply hM2_np
    refine ⟨K, hK, fun u v => ?_⟩
    have := (hwalk_iff).mp (hKall (swap u) (swap v))
    rwa [hswap_inv u, hswap_inv v] at this
  -- 2. Every vertex u in M2 has a walk of length (s - 1)^2 + 2 = n^2 - 4n + 6 to target = 1:
  have hlen_eq : n * n - 4 * n + 6 = (s - 1) * (s - 1) + 2 := by
    have h1 : (s - 1) * (s - 1) + 4 * s = s * s + 2 * s + 1 := by
      have hs1 : (s - 1) + 1 = s := by omega
      have h1a : (s - 1) * (s - 1) + (s - 1) = (s - 1) * s := by
        calc (s - 1) * (s - 1) + (s - 1) = (s - 1) * ((s - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (s - 1) * s := by rw [hs1]
      have h1b : (s - 1) * s + s = s * s := by
        calc (s - 1) * s + s = ((s - 1) + 1) * s := by rw [Nat.add_mul, Nat.one_mul]
          _ = s * s := by rw [hs1]
      omega
    have h2 : n * n = s * s + 2 * s + 1 := by
      have hn1 : s + 1 = n := by omega
      calc n * n = (s + 1) * (s + 1) := by rw [hn1]
        _ = s * s + s + (s + 1) := by rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        _ = s * s + 2 * s + 1 := by omega
    have h4n : 4 * n ≤ n * n := Nat.mul_le_mul_right n hn
    omega
  -- W_s on Fin s is primitive (has cycle s and cycle s-1 => by wielandt_bound, all walks of length >= (s-1)^2 + 1 exist!):
  let Ws : Digraph s := fun u v => v.val = (u.val + 1) % s ∨ (u.val = 0 ∧ v.val = 2 % s)
  have hWs_to_M2 : ∀ {k : Nat} {u v : Fin s},
      HasWalk Ws k u v → HasWalk M2 k ⟨u.val, by omega⟩ ⟨v.val, by omega⟩ := by
    intro k u v hw
    induction hw with
    | nil _ => exact HasWalk.nil _
    | @cons _ u' w' _ he _ ih =>
      apply HasWalk.cons _ ih
      dsimp only [M2]
      have hu' : u'.val < s := u'.isLt
      have hw' : w'.val < s := w'.isLt
      simp only [hu', hw', ↓reduceDIte]
      exact he
  have hWs_prim : DigraphPrimitive Ws := by
    -- Ws is strongly connected (has s-cycle) and 0-primitive!
    have hwalk_s : ∀ (x : Fin s) (t : Nat), HasWalk Ws t x ⟨(x.val + t) % s, Nat.mod_lt _ hs0⟩ := by
      intro x t
      induction t with
      | zero =>
        have hfin : (⟨(x.val + 0) % s, Nat.mod_lt _ hs0⟩ : Fin s) = x :=
          Fin.ext (by dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt x.isLt])
        rw [hfin]; exact HasWalk.nil x
      | succ t ih =>
        have hstep : Ws ⟨(x.val + t) % s, Nat.mod_lt _ hs0⟩ ⟨((x.val + t) % s + 1) % s, Nat.mod_lt _ hs0⟩ :=
          Or.inl rfl
        have hfin : (⟨((x.val + t) % s + 1) % s, Nat.mod_lt _ hs0⟩ : Fin s) =
                    ⟨(x.val + (t + 1)) % s, Nat.mod_lt _ hs0⟩ := by
          apply Fin.ext; dsimp only; rw [Nat.mod_add_mod, Nat.add_assoc]
        exact ih.snoc (hfin ▸ hstep)
    have hsc_Ws : StronglyConnected Ws := by
      intro x y
      refine ⟨(y.val + s - x.val) % s, ?_⟩
      have hw := hwalk_s x ((y.val + s - x.val) % s)
      have hfin : (⟨(x.val + (y.val + s - x.val) % s) % s, Nat.mod_lt _ hs0⟩ : Fin s) = y :=
        Fin.ext (mod_add_sub_self_cancel x.isLt y.isLt)
      rwa [hfin] at hw
    -- 0 has closed walks of length s and s - 1, so by Frobenius every M >= (s-1)*(s-2) is achievable!
    let z0 : Fin s := ⟨0, hs0⟩
    have hls : HasWalk Ws s z0 z0 := by
      have hw := hwalk_s z0 s
      have hfin : (⟨(0 + s) % s, Nat.mod_lt _ hs0⟩ : Fin s) = z0 :=
        Fin.ext (by dsimp only [z0]; rw [Nat.zero_add, Nat.mod_self])
      rwa [hfin] at hw
    have hls1 : HasWalk Ws (s - 1) z0 z0 := by
      have hch : Ws z0 ⟨2 % s, Nat.mod_lt _ hs0⟩ := Or.inr ⟨rfl, rfl⟩
      have hw := hwalk_s ⟨2 % s, Nat.mod_lt _ hs0⟩ (s - 2)
      have hfin : (⟨(2 % s + (s - 2)) % s, Nat.mod_lt _ hs0⟩ : Fin s) = z0 := by
        apply Fin.ext; dsimp only [z0]; rw [Nat.mod_add_mod]
        have : 2 + (s - 2) = s := by omega
        rw [this, Nat.mod_self]
      rw [hfin] at hw
      have htot := HasWalk.cons hch hw
      have hlen : (s - 2) + 1 = s - 1 := by omega
      rwa [hlen] at htot
    -- Show z0 is 0-primitive at (s - 1) * s!
    apply digraph_primitive_of_sc_jprim hsc_Ws
    refine ⟨(s - 1) * s, by have := Nat.mul_pos (by omega : s - 1 > 0) hs0; omega, fun u => ?_⟩
    -- Walk u -> z0 in d = (s - u) % s <= s - 1 steps; remaining M = (s - 1) * s - d = (s - 1 - d) * s + d * (s - 1)!
    let d := (s - u.val) % s
    have hd_lt : d < s := Nat.mod_lt _ hs0
    have hu0 : HasWalk Ws d u z0 := by
      have hw := hwalk_s u d
      have hfin : (⟨(u.val + d) % s, Nat.mod_lt _ hs0⟩ : Fin s) = z0 := by
        apply Fin.ext; dsimp only [z0, d]
        have := mod_add_sub_self_cancel u.isLt hs0
        simp
      rwa [hfin] at hw
    have hrem : HasWalk Ws ((s - 1 - d) * s + d * (s - 1)) z0 z0 :=
      (hasWalk_repeat hls (s - 1 - d)).append (hasWalk_repeat hls1 d)
    have htot := hu0.append hrem
    have hsum : d + ((s - 1 - d) * s + d * (s - 1)) = (s - 1) * s := by
      have h1 : d + d * (s - 1) = d * s := by
        have hs1 : (s - 1) + 1 = s := by omega
        calc d + d * (s - 1) = d * ((s - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
          _ = d * s := by rw [hs1]
      have h2 : (s - 1 - d) * s + d * s = (s - 1) * s := by
        rw [← Nat.add_mul]; congr 1; omega
      omega
    rwa [hsum] at htot
  have hWs_all : ∀ L : Nat, L ≥ (s - 1) * (s - 1) + 1 → ∀ u v : Fin s, HasWalk Ws L u v :=
    wielandt_bound (by omega) hWs_prim
  have hM2_all : ∀ u : Fin n, HasWalk M2 ((s - 1) * (s - 1) + 2) u target := by
    intro u
    by_cases hus : u.val < s
    · exact hWs_to_M2 (hWs_all ((s - 1) * (s - 1) + 2) (by omega) ⟨u.val, hus⟩ ⟨1, by omega⟩)
    · have he : M2 u target := by
        dsimp only [M2, target]; simp only [hus, ↓reduceDIte]
      exact HasWalk.cons he (hWs_to_M2 (hWs_all ((s - 1) * (s - 1) + 1) (by omega) ⟨1, by omega⟩ ⟨1, by omega⟩))
  -- 3. No walk of length (s - 1)^2 + 1 from ⟨s, _⟩ to target in M2!
  --    Equivalently, NO walk of length (s - 1)^2 from ⟨1, _⟩ to ⟨1, _⟩ in Ws!
  have hWs_no : ¬ HasWalk Ws ((s - 1) * (s - 1)) ⟨1, by omega⟩ ⟨1, by omega⟩ := by
    -- Every walk of length L from u to v in Ws uses r chords 0 -> 2%s;
    -- Track unwrapped position: since chord ONLY starts at 0, at most 1 chord per block [k*s, (k+1)*s - 1],
    -- AND starting at u >= 1 means NO chord in block 0, so r >= 1 => u + L + r >= r * s + 2!
    -- Wait: let's prove this 10-line invariant for ALL s >= 2!
    have hinv : ∀ {L : Nat} {u v : Fin s}, HasWalk Ws L u v →
        ∃ r : Nat,
          (u.val + L + r) % s = v.val ∧
          (r ≥ 1 → u.val = 0 → u.val + L + r ≥ (r - 1) * s + 2) ∧
          (r ≥ 1 → u.val ≥ 1 → u.val + L + r ≥ r * s + 2) := by
      intro L u v hw
      induction hw with
      | nil x =>
        exact ⟨0, by simp [Nat.mod_eq_of_lt x.isLt], fun h => by omega, fun h => by omega⟩
      | @cons k u w v he _ ih =>
        obtain ⟨r', hmod', h0', h1'⟩ := ih
        rcases he with hstep | ⟨hu0, hw2⟩
        · refine ⟨r', ?_, ?_, ?_⟩
          · have ha : u.val + (k + 1) + r' = (u.val + 1) + (k + r') := by omega
            have hb : (u.val + 1) % s + (k + r') = (u.val + 1) % s + k + r' := by omega
            have h1 : (u.val + (k + 1) + r') % s = ((u.val + 1) % s + k + r') % s := by
              rw [ha, ← hb, Nat.mod_add_mod]
            rw [h1, ← hstep]; exact hmod'
          · intro hr hu0
            have hw1 : w.val = 1 := by rw [hstep, hu0]; exact Nat.mod_eq_of_lt (by omega)
            have h := h1' hr (by omega)
            have hle : (r' - 1) * s ≤ r' * s := Nat.mul_le_mul_right s (by omega)
            omega
          · intro hr hu1
            by_cases hulast : u.val + 1 < s
            · have hwv : w.val = u.val + 1 := by rw [hstep]; exact Nat.mod_eq_of_lt hulast
              have h := h1' hr (by omega)
              omega
            · have hus : u.val = s - 1 := by omega
              have hw0 : w.val = 0 := by
                rw [hstep, hus]
                have hs1 : s - 1 + 1 = s := by omega
                rw [hs1, Nat.mod_self]
              have h := h0' hr hw0
              have hmul : r' * s = (r' - 1) * s + s := by
                have hr1 : (r' - 1) + 1 = r' := by omega
                calc r' * s = ((r' - 1) + 1) * s := by rw [hr1]
                  _ = (r' - 1) * s + s := by rw [Nat.add_mul, Nat.one_mul]
              omega
        · -- chord 0 -> 2 % s: r = r' + 1
          refine ⟨r' + 1, ?_, ?_, ?_⟩
          · have ha : u.val + (k + 1) + (r' + 1) = 2 + (k + r') := by omega
            have hb : 2 % s + (k + r') = w.val + k + r' := by omega
            rw [ha, ← Nat.mod_add_mod, hb]; exact hmod'
          · intro _ _
            cases r' with
            | zero => omega
            | succ r'' =>
              by_cases hs2 : s = 2
              · have hw0 : w.val = 0 := by rw [hw2, hs2]
                have h := h0' (by omega) hw0
                have hsub : r'' + 1 + 1 - 1 = r'' + 1 := by omega
                rw [hsub]
                have hm1 : (r'' + 1) * s = (r'' + 1) * 2 := by rw [hs2]
                have hm2 : (r'' + 1 - 1) * s = r'' * 2 := by rw [hs2]; simp
                omega
              · have hwv : w.val = 2 := by rw [hw2]; exact Nat.mod_eq_of_lt (by omega)
                have h := h1' (by omega) (by omega)
                have hsub : r'' + 1 + 1 - 1 = r'' + 1 := by omega
                rw [hsub]; omega
          · intro _ hu1; omega
    intro hw
    obtain ⟨r, hmod, _, h1⟩ := hinv hw
    let L := (s - 1) * (s - 1)
    -- L % s = 1 (since (s-1)^2 + 2s = s^2 + 1)!
    have hL_eq : L + 2 * s = s * s + 1 := by
      dsimp only [L]
      have h1a : (s - 1) * (s - 1) + (s - 1) = (s - 1) * s := by
        have hs1 : (s - 1) + 1 = s := by omega
        calc (s - 1) * (s - 1) + (s - 1) = (s - 1) * ((s - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ = (s - 1) * s := by rw [hs1]
      have h1b : (s - 1) * s + s = s * s := by
        have hs1 : (s - 1) + 1 = s := by omega
        calc (s - 1) * s + s = ((s - 1) + 1) * s := by rw [Nat.add_mul, Nat.one_mul]
          _ = s * s := by rw [hs1]
      omega
    have hLmod : L % s = 1 := by
      have h3 : (L + 2 * s) % s = (s * s + 1) % s := congrArg (· % s) hL_eq
      rw [Nat.add_mul_mod_self_right] at h3
      have h4 : (s * s + 1) % s = 1 := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [h3, h4]
    -- From (1 + L + r) % s = 1, we get (L + r) % s = 0, so r % s = s - 1, hence r >= s - 1!
    have hLr0 : (L + r) % s = 0 := by
      have heq : (1 + (L + r) % s) % s = (1 + 0) % s := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : 1 + (L + r) = 1 + L + r := by omega
        rw [this, hmod, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
      exact mod_add_eq_imp_eq (by omega) (Nat.mod_lt _ hs0) hs0 heq
    have hr_ge : r ≥ s - 1 := by
      have hrm : (1 + r % s) % s = 0 := by rw [Nat.add_mod, hLmod] at hLr0; exact hLr0
      have hlt := Nat.mod_lt r hs0
      have hreq : r % s = s - 1 := by
        by_cases h : r % s = s - 1
        · exact h
        · have hlt2 : 1 + r % s < s := by omega
          rw [Nat.mod_eq_of_lt hlt2] at hrm; omega
      have := Nat.mod_le r s; omega
    -- From h1: 1 + L + r >= r * s + 2 => L >= r * (s - 1) + 1 >= (s - 1)^2 + 1, contradiction!
    have hb : 1 + L + r ≥ r * s + 2 := h1 (by omega) (Nat.le_refl 1)
    have hmul : r * s = r * (s - 1) + r := by
      have hs1 : (s - 1) + 1 = s := by omega
      calc r * s = r * ((s - 1) + 1) := by rw [hs1]
        _ = r * (s - 1) + r := by rw [Nat.mul_add, Nat.mul_one]
    have hsq : r * (s - 1) ≥ (s - 1) * (s - 1) := Nat.mul_le_mul_right (s - 1) hr_ge
    dsimp only [L] at hb
    omega
  have hM2_no : ¬ HasWalk M2 ((s - 1) * (s - 1) + 1) ⟨s, by omega⟩ target := by
    intro hw
    cases hw with
    | @cons _ _ x _ he hw' =>
      dsimp only [M2] at he
      have hns : ¬ (s < s) := by omega
      simp only [hns, ↓reduceDIte] at he
      -- Lift walk hw' in M2 (starting at x = 1 < s) back to Ws:
      have hM2_to_Ws : ∀ {k : Nat} {a b : Fin s},
          HasWalk M2 k ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ → HasWalk Ws k a b := by
        intro k
        induction k with
        | zero =>
          intro a b hw
          have heq := HasWalk.zero_iff.mp hw
          have hab : a = b := Fin.ext (congrArg (Fin.val (n := n)) heq)
          subst hab; exact HasWalk.nil a
        | succ k ih =>
          intro a b hw
          cases hw with
          | @cons _ _ y _ hey hwy =>
            dsimp only [M2] at hey
            have ha : a.val < s := a.isLt
            simp only [ha, ↓reduceDIte] at hey
            by_cases hys : y.val < s
            · simp only [hys, ↓reduceDIte] at hey
              exact HasWalk.cons hey (ih (a := ⟨y.val, hys⟩) hwy)
            · simp only [hys, ↓reduceDIte] at hey
      have hx1 : x = ⟨1, by omega⟩ := Fin.ext he
      rw [hx1] at hw'
      exact hWs_no (hM2_to_Ws hw')
  -- Assemble DigraphJPrimDeg D j (n * n - 4 * n + 6):
  refine ⟨D, hD_np, by omega, ?_, ?_⟩
  · intro u
    rw [hwalk_iff, hswap_j, hlen_eq]
    exact hM2_all (swap u)
  · intro t ht1 htk
    apply Classical.not_forall.mp
    intro hall_t
    have hall_big := hasWalk_all_mono ht1 hall_t ((s - 1) * (s - 1) + 1) (by omega)
    have hws := (hwalk_iff).mp (hall_big (swap ⟨s, by omega⟩))
    rw [hswap_inv, hswap_j] at hws
    exact hM2_no hws

/-- MAIN THEOREM 1 (Infinite Family of Gaps in `R_j(2, n)` for ALL odd `n >= 9`):
    For any ordered semiring `R` (e.g. `Nat` or `NNRat`), any odd integer `n >= 9`,
    any index `j : Fin n`, and any integer `k` in `[n^2 - 6n + 13, n^2 - 5n + 5]`:
    (1) `1 ∈ R_j(2, n)`
    (2) `n^2 - 4n + 6 ∈ R_j(2, n)` (which equals `r(2, n)`)
    (3) `1 < k < n^2 - 4n + 6`
    (4) `k ∉ R_j(2, n)`!
    Thus `[n^2 - 6n + 13, n^2 - 5n + 5]` is a gap of width `n - 7 >= 2` in `R_j(2, n)`. -/
theorem question_4_12_gaps_all_odd (R : Type) [PosSemiring R]
    {n : Nat} (hn : n ≥ 9) (hodd : n % 2 = 1) (j : Fin n)
    {k : Nat} (hk_lo : n * n - 6 * n + 13 ≤ k) (hk_hi : k ≤ n * n - 5 * n + 5) :
    InRj R 1 n j 1 ∧
    InRj R 1 n j (n * n - 4 * n + 6) ∧
    1 < k ∧ k < n * n - 4 * n + 6 ∧
    ¬ InRj R 1 n j k := by
  have h1 := one_in_Rj R (by omega) j
  have hmax := max_in_Rj R (by omega) j
  have hbounds : 1 < k ∧ k < n * n - 4 * n + 6 := by
    have h6n : 6 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    have h5n : 5 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    have h4n : 4 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
    omega
  refine ⟨h1, hmax, hbounds.1, hbounds.2, ?_⟩
  intro hkin
  rw [inRj_iff_digraph] at hkin
  obtain ⟨D, hnp, hdeg⟩ := hkin
  obtain ⟨s, D1, j1, hs_pos, hs_le, hsc1, hprim1, hD1_k, hD1_upper⟩ :=
    scc_decomposition hnp hdeg
  -- Case 1: s <= n - 2
  by_cases hs_small : s ≤ n - 2
  · have hw := wielandt_bound hs_pos hprim1 ((s - 1) * (s - 1) + 1) (Nat.le_refl _)
    have hk_le := hD1_upper ((s - 1) * (s - 1) + 1) (by omega) hw
    -- Show (n - s) + ((s - 1)^2 + 1) <= n^2 - 6n + 12 for 1 <= s <= n - 2 (and n >= 9)!
    have hquad_le : (n - s) + ((s - 1) * (s - 1) + 1) ≤ n * n - 6 * n + 12 := by
      -- Since 1 <= s <= n - 2:
      -- (s - 1)^2 <= (n - 3)^2? Wait: if s = 1, (n - 1) + 1 = n <= n^2 - 6n + 12.
      -- More directly: for 1 <= s <= n - 2, (n - 2 - s) * (s + n - 5) >= 0 (for s >= 2)!
      -- Even simpler: (s - 1) <= (n - 3), and we split s = 1 vs s >= 2!
      have h6n : 6 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      have hn3_sq : (n - 3) * (n - 3) + 6 * n = n * n + 9 := by
        have h1a : (n - 3) * (n - 3) + 3 * (n - 3) = (n - 3) * n := by
          have hn3 : (n - 3) + 3 = n := by omega
          calc (n - 3) * (n - 3) + 3 * (n - 3)
              = (n - 3) * (n - 3) + (n - 3) * 3 := by rw [Nat.mul_comm 3]
            _ = (n - 3) * ((n - 3) + 3) := by rw [Nat.mul_add]
            _ = (n - 3) * n := by rw [hn3]
        have h1b : (n - 3) * n + 3 * n = n * n := by
          have hn3 : (n - 3) + 3 = n := by omega
          calc (n - 3) * n + 3 * n = ((n - 3) + 3) * n := by rw [Nat.add_mul]
            _ = n * n := by rw [hn3]
        omega
      by_cases hs1 : s = 1
      · subst hs1
        have : n * n ≥ 9 * n := Nat.mul_le_mul_right n hn
        omega
      · -- 2 <= s <= n - 2 => (s - 1)^2 + (n - s) <= (n - 3)^2 + 2!
        -- Equivalently, (n - 2 - s) <= (n - 3)^2 - (s - 1)^2 = (n - 2 - s) * (n + s - 4)!
        -- Since n + s - 4 >= 9 + 2 - 4 = 7 >= 1, (n - 2 - s) * 1 <= (n - 2 - s) * (n + s - 4)!
        have hdiff : (s - 1) * (s - 1) + (n - 2 - s) * (n + s - 4) = (n - 3) * (n - 3) := by
          -- (a + b) * (a - b) = a^2 - b^2 with a = n - 3, b = s - 1, so a - b = n - 2 - s, a + b = n + s - 4!
          have ha : (n - 3) = (s - 1) + (n - 2 - s) := by omega
          have hb : (n + s - 4) = (s - 1) + (n - 3) := by omega
          calc (s - 1) * (s - 1) + (n - 2 - s) * (n + s - 4)
              = (s - 1) * (s - 1) + (n - 2 - s) * ((s - 1) + (n - 3)) := by rw [hb]
            _ = (s - 1) * (s - 1) + (n - 2 - s) * (s - 1) + (n - 2 - s) * (n - 3) := by
                  rw [Nat.mul_add, Nat.add_assoc]
            _ = ((s - 1) + (n - 2 - s)) * (s - 1) + (n - 2 - s) * (n - 3) := by rw [Nat.add_mul]
            _ = (n - 3) * (s - 1) + (n - 2 - s) * (n - 3) := by rw [← ha]
            _ = (n - 3) * (s - 1) + (n - 3) * (n - 2 - s) := by rw [Nat.mul_comm (n - 2 - s)]
            _ = (n - 3) * ((s - 1) + (n - 2 - s)) := by rw [← Nat.mul_add]
            _ = (n - 3) * (n - 3) := by rw [← ha]
        have hge1 : (n - 2 - s) * 1 ≤ (n - 2 - s) * (n + s - 4) :=
          Nat.mul_le_mul_left (n - 2 - s) (by omega)
        omega
    omega
  · -- Case 2: s = n - 1 (even, >= 8)!
    have hs_eq : s = n - 1 := by omega
    have hs8 : s ≥ 8 := by omega
    have hs_even : s % 2 = 0 := by omega
    obtain ⟨Cmin, hp_pos, hp_le, hCmin⟩ := exists_shortest_simpleCycle (by omega) hprim1
    let p := Cmin.verts.length
    have hns : n - s = 1 := by omega
    have hs2_eq : s * s + 2 * n = n * n + 1 := by
      have hn1 : s + 1 = n := by omega
      have hsq : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
        calc (s + 1) * (s + 1)
            = s * (s + 1) + 1 * (s + 1) := by rw [Nat.add_mul]
          _ = s * s + s * 1 + (s + 1) := by rw [Nat.mul_add, Nat.one_mul]
          _ = s * s + 2 * s + 1 := by rw [Nat.mul_one]; omega
      rw [← hn1, hsq]; omega
    -- Subcase 2a: p <= s - 3
    by_cases hp_small : p ≤ s - 3
    · have hdm := dulmage_mendelsohn (by omega) hprim1 Cmin (s + p * (s - 2)) (Nat.le_refl _)
      have hk_le := hD1_upper (s + p * (s - 2)) (by omega) hdm
      have hmul_le : p * (s - 2) ≤ (s - 3) * (s - 2) := Nat.mul_le_mul_right (s - 2) hp_small
      have hquad : (s - 3) * (s - 2) + 5 * s = s * s + 6 := by
        have h1a : (s - 3) * (s - 2) + 2 * (s - 3) = (s - 3) * s := by
          have hs2 : (s - 2) + 2 = s := by omega
          calc (s - 3) * (s - 2) + 2 * (s - 3)
              = (s - 3) * (s - 2) + (s - 3) * 2 := by rw [Nat.mul_comm 2]
            _ = (s - 3) * ((s - 2) + 2) := by rw [Nat.mul_add]
            _ = (s - 3) * s := by rw [hs2]
        have h1b : (s - 3) * s + 3 * s = s * s := by
          have hs3 : (s - 3) + 3 = s := by omega
          calc (s - 3) * s + 3 * s = ((s - 3) + 3) * s := by rw [Nat.add_mul]
            _ = s * s := by rw [hs3]
        omega
      have h6n : 6 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
      omega
    · -- Subcase 2b: p = s - 2
      by_cases hp_mid : p = s - 2
      · have h3b := subcase_3b_upper (by omega) hs_even hsc1 hprim1
          (fun C => by have := hCmin C; omega) ⟨Cmin, hp_mid⟩
        have hpos3b : s * s - 4 * s + 6 ≥ 1 := by omega
        have hk_le := hD1_upper (s * s - 4 * s + 6) hpos3b h3b
        have h4s : 4 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
        have h6n : 6 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        omega
      · -- Subcase 2c: p = s - 1!
        have hp_top : p = s - 1 := by omega
        have hno := subcase_3c_no_walk (by omega) hprim1 (fun C => by have := hCmin C; omega) j1
        -- Since k <= n^2 - 5n + 5 = s^2 - 3s + 1, and ∀ x, HasWalk D1 k x j1 (with k >= 1),
        -- by hasWalk_all_mono we get HasWalk D1 (s^2 - 3s + 1) j1 j1, contradicting hno!
        have h3s : 3 * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
        have h5n : 5 * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        have hk_le_L : k ≤ s * s - 3 * s + 1 := by omega
        have hwalk_L := hasWalk_all_mono hdeg.1 hD1_k (s * s - 3 * s + 1) hk_le_L j1
        exact hno hwalk_L

/-- Concrete instance at `n = 9` (`m = 2`):
    `40` and `41` are gaps in `R_j(2, 9)` (with `1, 51 ∈ R_j(2, 9)`). -/
theorem question_4_12_n9_gaps (R : Type) [PosSemiring R] (j : Fin 9) :
    InRj R 1 9 j 1 ∧
    InRj R 1 9 j 51 ∧
    ¬ InRj R 1 9 j 40 ∧
    ¬ InRj R 1 9 j 41 := by
  have h40 := question_4_12_gaps_all_odd R (n := 9) (by omega) (by decide) j (k := 40) (by omega) (by omega)
  have h41 := question_4_12_gaps_all_odd R (n := 9) (by omega) (by decide) j (k := 41) (by omega) (by omega)
  exact ⟨h40.1, h40.2.1, h40.2.2.2.2, h41.2.2.2.2⟩

/-- Direct affirmative answer to Question 4.12 of arXiv:1408.3457:
    There exist order `m = d + 1 >= 2`, dimension `n >= 2`, index `j : Fin n`,
    and integers `a < k < b` with `a, b ∈ R_j(m, n)` and `k ∉ R_j(m, n)`. -/
theorem question_4_12_affirmative (R : Type) [PosSemiring R] :
    ∃ (d n : Nat) (j : Fin n) (a k b : Nat),
      d ≥ 1 ∧ n ≥ 2 ∧ a < k ∧ k < b ∧
      InRj R d n j a ∧ InRj R d n j b ∧ ¬ InRj R d n j k := by
  have h := question_4_12_n9_gaps R ⟨0, by omega⟩
  exact ⟨1, 9, ⟨0, by omega⟩, 1, 40, 51, by omega, by omega, by omega, by omega, h.1, h.2.1, h.2.2.1⟩

end PrimitiveTensorGaps

#print axioms PrimitiveTensorGaps.question_4_12_gaps_all_odd
#print axioms PrimitiveTensorGaps.question_4_12_n9_gaps
#print axioms PrimitiveTensorGaps.question_4_12_affirmative

