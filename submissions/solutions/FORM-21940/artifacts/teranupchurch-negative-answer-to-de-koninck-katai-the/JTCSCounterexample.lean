import Mathlib

/-!
# FORM-21940: the coordinate-gcd condition is not sufficient for a just touching covering system

Source: J.-M. De Koninck, I. Kátai, *On an open question regarding generalized number systems in Euclidean
spaces*, Annales Univ. Sci. Budapest., Sect. Comp. 52 (2021) 93–96.

Setting of the paper (Section 2). `M` is a `k × k` integer matrix with `k` distinct eigenvalues
`|λ₁| > ⋯ > |λ_k| > 1`, `t = |det M|`, and `A = {a₀ = 0, a₁, …, a_{t-1}}` is a complete residue system modulo
`L = M ℤᵏ`. With `B = A - A`, the paper recalls (from Indlekofer–Kátai–Racskó) that `(A, M)` is a
*just touching covering system* (JTCS) **iff** every `n ∈ ℤᵏ` can be written as
`n = ∑_{j=0}^{h} M^j d_j` with `d_j ∈ B` (its formula (2.1)). For diagonal `M = diag(m₁, …, m_k)` it shows
that a JTCS must satisfy `gcd(a₁^{(j)}, …, a_{t-1}^{(j)}) = 1` for every coordinate `j`, and asks:
**"Is this condition sufficient?"**

Answer: **no.** Take `k = 2`, `M = diag(5, 2)` (eigenvalues `5 > 2 > 1`, `t = 10`) and the ten digits
`(0,0), (6,0), (12,0), (3,0), (9,0), (10,1), (1,1), (7,1), (13,1), (4,1)`.
They form a complete residue system modulo `M ℤ²` containing `0`, and both coordinate gcds are `1`.
But every digit satisfies `x ≡ y (mod 3)`, hence so does every difference in `B`; since `5 ≡ 2 (mod 3)`,
`(M^j d)₁ - (M^j d)₂ = 5^j d₁ - 2^j d₂ ≡ 2^j (d₁ - d₂) ≡ 0 (mod 3)`. So every vector of the form (2.1) has
`x ≡ y (mod 3)`, and `(1, 0)` is not of that form: `(A, M)` is not a JTCS.
-/

open Matrix Finset

namespace JTCS

/-- `M = diag(5, 2)`. -/
def M : Matrix (Fin 2) (Fin 2) ℤ := Matrix.diagonal ![5, 2]

/-- The digit set `A` (a complete residue system modulo `M ℤ²`, with `a₀ = 0`). -/
def A : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![6, 0], ![12, 0], ![3, 0], ![9, 0], ![10, 1], ![1, 1], ![7, 1], ![13, 1], ![4, 1]}

/-- `B = A - A`. -/
def B : Finset (Fin 2 → ℤ) := (A ×ˢ A).image fun p => p.1 - p.2

/-- The paper's formula (2.1): `n = ∑_{j=0}^{h} M^j d_j` with every `d_j ∈ B`. By the result quoted in the
paper, `(A, M)` is a JTCS iff every `n ∈ ℤ²` is representable. -/
def Representable (n : Fin 2 → ℤ) : Prop :=
  ∃ h : ℕ, ∃ d : ℕ → Fin 2 → ℤ, (∀ j ∈ range (h + 1), d j ∈ B) ∧
    n = ∑ j ∈ range (h + 1), (M ^ j) *ᵥ d j

def IsJTCS : Prop := ∀ n : Fin 2 → ℤ, Representable n

/-! ### The hypotheses of the paper's question hold -/

theorem M_diag : M = Matrix.diagonal ![5, 2] := rfl

/-- `|det M| = 10 = |A|`. -/
theorem det_M : M.det = 10 := by simp [M, Matrix.det_diagonal, Fin.prod_univ_two]

theorem card_A : A.card = 10 := by decide

theorem zero_mem_A : (0 : Fin 2 → ℤ) ∈ A := by
  have : (0 : Fin 2 → ℤ) = ![0, 0] := by ext i; fin_cases i <;> rfl
  rw [this]; decide

/-- `v ∈ M ℤ²` iff `5 ∣ v₀` and `2 ∣ v₁`. -/
theorem mem_lattice_iff (v : Fin 2 → ℤ) : (∃ w, v = M *ᵥ w) ↔ (5 ∣ v 0 ∧ 2 ∣ v 1) := by
  constructor
  · rintro ⟨w, rfl⟩
    simp [M, Matrix.mulVec_diagonal]
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨![a, b], ?_⟩
    ext i; fin_cases i <;> simp [M, Matrix.mulVec_diagonal, ha, hb]

/-- The ten digits are pairwise incongruent modulo `M ℤ²`; with `|A| = |det M| = 10 = [ℤ² : M ℤ²]` this
makes `A` a complete residue system modulo `M ℤ²`. -/
theorem A_incongruent : ∀ a ∈ A, ∀ b ∈ A, (∃ w, a - b = M *ᵥ w) → a = b := by
  intro a ha b hb h
  rw [mem_lattice_iff] at h
  revert h
  revert a b
  decide

/-- Every residue class modulo `M ℤ²` is represented (explicitly: by `(r, s) ↦` the digit with
`x ≡ r (mod 5)`, `y ≡ s (mod 2)`). -/
theorem A_complete (v : Fin 2 → ℤ) : ∃ a ∈ A, ∃ w, v - a = M *ᵥ w := by
  have key : ∀ r : Fin 5, ∀ s : Fin 2, ∃ a ∈ A, a 0 % 5 = (r : ℤ) ∧ a 1 % 2 = (s : ℤ) := by decide
  obtain ⟨a, ha, h0, h1⟩ := key ⟨(v 0 % 5).toNat, by omega⟩ ⟨(v 1 % 2).toNat, by omega⟩
  refine ⟨a, ha, (mem_lattice_iff _).mpr ⟨?_, ?_⟩⟩
  · simp only [Pi.sub_apply]
    have : ((⟨(v 0 % 5).toNat, by omega⟩ : Fin 5) : ℤ) = v 0 % 5 := by
      simp; omega
    omega
  · simp only [Pi.sub_apply]
    have : ((⟨(v 1 % 2).toNat, by omega⟩ : Fin 2) : ℤ) = v 1 % 2 := by
      simp; omega
    omega

/-- The coordinate-gcd condition of the paper holds: `gcd` of the first coordinates and `gcd` of the second
coordinates of the nonzero digits are both `1` (each set contains `1`). -/
theorem gcd_condition :
    (A.erase 0).gcd (fun a => a 0) = 1 ∧ (A.erase 0).gcd (fun a => a 1) = 1 := by
  have h1 : ![1, 1] ∈ A.erase 0 := by
    rw [Finset.mem_erase]
    exact ⟨by decide, by decide⟩
  constructor
  · have hd : (A.erase 0).gcd (fun a => a 0) ∣ 1 := by
      have := Finset.gcd_dvd (f := fun a : Fin 2 → ℤ => a 0) h1; simpa using this
    have hn := Finset.normalize_gcd (s := A.erase 0) (f := fun a : Fin 2 → ℤ => a 0)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with h | h
    · exact h
    · rw [h] at hn; revert hn; decide
  · have hd : (A.erase 0).gcd (fun a => a 1) ∣ 1 := by
      have := Finset.gcd_dvd (f := fun a : Fin 2 → ℤ => a 1) h1; simpa using this
    have hn := Finset.normalize_gcd (s := A.erase 0) (f := fun a : Fin 2 → ℤ => a 1)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with h | h
    · exact h
    · rw [h] at hn; revert hn; decide

/-! ### …but `(A, M)` is not a JTCS -/

theorem B_mod3 : ∀ d ∈ B, (3 : ℤ) ∣ d 0 - d 1 := by
  have key : ∀ a ∈ A, ∀ b ∈ A, (3 : ℤ) ∣ (a 0 - b 0) - (a 1 - b 1) := by decide
  intro d hd
  simp only [B, Finset.mem_image, Finset.mem_product] at hd
  obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hd
  simpa only [Pi.sub_apply] using key a ha b hb

theorem term_mod3 (j : ℕ) (d : Fin 2 → ℤ) (hd : (3 : ℤ) ∣ d 0 - d 1) :
    (3 : ℤ) ∣ ((M ^ j) *ᵥ d) 0 - ((M ^ j) *ᵥ d) 1 := by
  have e : ((M ^ j) *ᵥ d) 0 - ((M ^ j) *ᵥ d) 1 = (5 ^ j - 2 ^ j) * d 0 + 2 ^ j * (d 0 - d 1) := by
    simp [M, Matrix.diagonal_pow, Matrix.mulVec_diagonal]; ring
  rw [e]
  have h3 : (3 : ℤ) ∣ 5 ^ j - 2 ^ j := by
    have := sub_dvd_pow_sub_pow (5 : ℤ) 2 j; norm_num at this; exact this
  exact dvd_add (dvd_mul_of_dvd_left h3 _) (dvd_mul_of_dvd_right hd _)

/-- Every representable vector satisfies `x ≡ y (mod 3)`. -/
theorem representable_mod3 (n : Fin 2 → ℤ) (h : Representable n) : (3 : ℤ) ∣ n 0 - n 1 := by
  obtain ⟨hh, d, hd, rfl⟩ := h
  rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun j hj => term_mod3 j (d j) (B_mod3 _ (hd j hj))

theorem not_representable_one_zero : ¬ Representable ![1, 0] := by
  intro h
  have := representable_mod3 _ h
  simp at this

/-- **Answer to the question of De Koninck and Kátai: no.** There is a diagonal `M` with distinct eigenvalues
`5 > 2 > 1` and a complete residue system `A ∋ 0` modulo `M ℤ²` satisfying the coordinate-gcd condition,
for which `(A, M)` is not a just touching covering system. -/
theorem gcd_condition_not_sufficient :
    M = Matrix.diagonal ![5, 2] ∧ M.det = 10 ∧ A.card = 10 ∧ (0 : Fin 2 → ℤ) ∈ A ∧
    (∀ a ∈ A, ∀ b ∈ A, (∃ w, a - b = M *ᵥ w) → a = b) ∧
    (∀ v : Fin 2 → ℤ, ∃ a ∈ A, ∃ w, v - a = M *ᵥ w) ∧
    ((A.erase 0).gcd (fun a => a 0) = 1 ∧ (A.erase 0).gcd (fun a => a 1) = 1) ∧
    ¬ IsJTCS :=
  ⟨rfl, det_M, card_A, zero_mem_A, A_incongruent, A_complete, gcd_condition,
    fun h => not_representable_one_zero (h _)⟩

end JTCS
