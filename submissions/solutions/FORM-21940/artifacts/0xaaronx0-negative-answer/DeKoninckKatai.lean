/-!
# A negative answer to the De Koninck–Kátai question (FORM-21940)

J.-M. De Koninck and I. Kátai, "On an open question regarding generalized number systems
in Euclidean spaces", Annales Univ. Sci. Budapest. Sect. Comp. 52 (2021) 93–96, ask, for a
diagonal expanding matrix `M = diag(m_1, …, m_k)` and a complete residue system
`A = {a_0 = 0, a_1, …, a_{t-1}}` modulo `M`, whether the necessary condition
`GCD(a_1^(j), …, a_{t-1}^(j)) = 1` for every coordinate `j` is sufficient for `(A, M)` to be a
just touching covering system (JTCS). By the theorem they quote from Indlekofer–Kátai–Racskó
(Acta Sci. Math. (Szeged) 57 (1993)), `(A, M)` is a JTCS iff every `n ∈ ℤ^k` can be written as
`n = Σ_{j=0}^{h} M^j d_j` with `d_j ∈ A - A`.

Counterexample: `k = 2`, `M = diag(2, 5)` (two distinct eigenvalues of distinct modulus,
both `> 1`, as the paper requires), `A = {(b, b) : 0 ≤ b ≤ 9}`.

This file proves, using only the Lean core (no Mathlib):
* `A` is a complete residue system modulo `M` (`crs_exists`, `crs_unique`) and contains `0`;
* the coordinate gcd condition holds, because the digit `(1, 1)` lies in `A` (`gcd_condition`);
* `(1, 0)` is **not** of the form `Σ M^j d_j` with `d_j ∈ A - A` (`not_representable`).

Hence, by the quoted criterion, `(A, M)` is not a JTCS, and the condition is not sufficient.
The reason: every difference of digits lies in the lattice `L = {(x, y) : x ≡ y (mod 3)}`,
and `M L ⊆ L` because `2 ≡ 5 (mod 3)`.
-/

namespace DeKoninckKatai

/-- The diagonal matrix `M = diag(2, 5)` acting on `ℤ²`. -/
def M (v : Int × Int) : Int × Int := (2 * v.1, 5 * v.2)

/-- Componentwise addition and subtraction on `ℤ²` (defined here to stay within the Lean core). -/
def vadd (v w : Int × Int) : Int × Int := (v.1 + w.1, v.2 + w.2)
def vsub (v w : Int × Int) : Int × Int := (v.1 - w.1, v.2 - w.2)

/-- The digit `a_b = (b, b)` for `b ∈ {0, …, 9}`. -/
def digit (b : Nat) : Int × Int := ((b : Int), (b : Int))

/-- The digit set `A = {(b, b) : b < 10}`. -/
def InA (v : Int × Int) : Prop := ∃ b : Nat, b < 10 ∧ v = digit b

/-- `v ≡ w (mod M ℤ²)`, i.e. `v - w ∈ M ℤ²`. -/
def ModM (v w : Int × Int) : Prop :=
  ∃ x y : Int, v.1 - w.1 = 2 * x ∧ v.2 - w.2 = 5 * y

/-- Every `v ∈ ℤ²` is congruent modulo `M` to some digit of `A`. -/
theorem crs_exists (v : Int × Int) : ∃ b : Nat, b < 10 ∧ ModM v (digit b) := by
  let r : Int := (5 * v.1 + 6 * v.2) % 10
  have hr0 : 0 ≤ r := by omega
  have hr1 : r < 10 := by omega
  refine ⟨r.toNat, by omega, ?_⟩
  have hc : ((r.toNat : Nat) : Int) = r := Int.toNat_of_nonneg hr0
  refine ⟨(v.1 - r) / 2, (v.2 - r) / 5, ?_, ?_⟩
  · simp only [digit, hc]; omega
  · simp only [digit, hc]; omega

/-- Two digits of `A` that are congruent modulo `M` are equal. -/
theorem crs_unique (b c : Nat) (hb : b < 10) (hc : c < 10)
    (h : ModM (digit b) (digit c)) : b = c := by
  obtain ⟨x, y, h1, h2⟩ := h
  simp only [digit] at h1 h2
  omega

/-- `0 ∈ A`. -/
theorem zero_mem : InA (0, 0) := ⟨0, by decide, rfl⟩

/-- The coordinate gcd condition: the digit `(1, 1)` lies in `A`, so for each coordinate the
gcd of the nonzero digits' coordinates is `1` (it divides `1`). -/
theorem gcd_condition : InA (1, 1) := ⟨1, by decide, rfl⟩

/-- The sublattice `L = {(x, y) : x ≡ y (mod 3)}` of index 3. -/
def InL (v : Int × Int) : Prop := (v.1 - v.2) % 3 = 0

/-- Differences of digits lie in `L`. -/
theorem diff_mem_L (b c : Nat) : InL (vsub (digit b) (digit c)) := by
  simp only [InL, digit, vsub]
  omega

/-- `L` is invariant under `M` (since `2 ≡ 5 mod 3`). -/
theorem M_mem_L (v : Int × Int) (h : InL v) : InL (M v) := by
  simp only [InL, M] at *
  omega

/-- `L` is closed under addition. -/
theorem add_mem_L (v w : Int × Int) (hv : InL v) (hw : InL w) : InL (vadd v w) := by
  simp only [InL, vadd] at *
  omega

/-- A finite expansion `Σ_{j=0}^{h} M^j d_j`, written in Horner form
`d_0 + M (d_1 + M (d_2 + ⋯))`, where each `d_j = a_{b_j} - a_{c_j}` is given by a pair of
digit indices `(b_j, c_j)`. -/
def eval : List (Nat × Nat) → Int × Int
  | [] => (0, 0)
  | (b, c) :: ds => vadd (vsub (digit b) (digit c)) (M (eval ds))

/-- Every expansion with digit differences in `A - A` lies in `L`. -/
theorem eval_mem_L : ∀ ds : List (Nat × Nat), InL (eval ds)
  | [] => by simp [eval, InL]
  | (b, c) :: ds => add_mem_L _ _ (diff_mem_L b c) (M_mem_L _ (eval_mem_L ds))

/-- `(1, 0)` cannot be written as `Σ M^j d_j` with `d_j ∈ A - A` (digit indices in `{0,…,9}`,
or indeed any natural numbers). By the Indlekofer–Kátai–Racskó criterion quoted by
De Koninck and Kátai, `(A, M)` is therefore not a just touching covering system. -/
theorem not_representable (ds : List (Nat × Nat)) : eval ds ≠ (1, 0) := by
  intro h
  have hL := eval_mem_L ds
  rw [h] at hL
  simp [InL] at hL

end DeKoninckKatai
