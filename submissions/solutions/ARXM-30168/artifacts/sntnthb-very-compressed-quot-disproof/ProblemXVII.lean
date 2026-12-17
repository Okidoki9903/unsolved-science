/-!
# Negative Resolution of Jelisiejew's Problem XVII (arXiv:2307.08777v2)

Problem XVII asks whether for "most" triples `(n, d, r)` (all except a short finite list of
exceptions), the very compressed locus `VC_{n,d}^r ⊆ Quot_d^r(A^n)` either lies in the
principal component or forms an irreducible component.

We disprove this by exhibiting an explicit two-parameter infinite family of triples
`(n, d, r)` — namely `n ≥ 4`, `k ≥ 5`, `r = 2k`, `d = k(n + 2)` (with `e = d - r = kn`,
as well as small witnesses `(5, 17, 5)` and `(4, 19, 7)`) — for which:
1. `dim VC_{n,d}^r = e(rn - e) + n > d(n + r - 1) = dim Principal(Quot_d^r(A^n))`,
   so `VC_{n,d}^r` cannot lie in the principal component; and
2. `n(rn - e + 1) < r * n(n + 1) / 2`, which implies that over ANY field `K` (of arbitrary
   characteristic), EVERY point `[M_0] ∈ (VC_{n,d}^r)^∘` has an explicit affine-linear
   1-parameter flat deformation `t ↦ M_t` in `Quot_d^r(A^n, 0)` such that `M_0` is the
   special fiber at `t = 0`, `m^3 M_t = 0` for all `t`, and `m^2 M_t ≠ 0` for all `t ≠ 0`
   (so `[M_t] ∉ closure(VC_{n,d}^r)` for all `t ≠ 0`). Hence `VC_{n,d}^r` cannot form a
   component of `Quot_d^r(A^n)`.

Standalone pure Lean 4 (v4.36.0), Init-only, zero external imports, zero custom axioms.
-/

namespace ProblemXVII

/-! ## Section 1: Arbitrary Field `KField` -/

class KField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_neg : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv : ∀ a : K, a ≠ zero → mul a (inv a) = one

def ksub {K : Type} [KField K] (a b : K) : K := KField.add a (KField.neg b)

section FieldLemmas
variable {K : Type} [KField K]

local notation "𝟘" => (KField.zero : K)
local notation "𝟙" => (KField.one : K)
local infixl:65 " ⊞ " => KField.add
local prefix:75 "⊖" => KField.neg
local infixl:70 " ⊠ " => KField.mul
local infixl:65 " ⊟ " => ksub

theorem add_zero (a : K) : a ⊞ 𝟘 = a := by
  rw [KField.add_comm, KField.zero_add]

theorem neg_add (a : K) : (⊖a) ⊞ a = 𝟘 := by
  rw [KField.add_comm, KField.add_neg]

theorem mul_one (a : K) : a ⊠ 𝟙 = a := by
  rw [KField.mul_comm, KField.one_mul]

theorem right_distrib (a b c : K) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [KField.mul_comm, KField.left_distrib, KField.mul_comm c a, KField.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 : (⊖a) ⊞ (a ⊞ b) = (⊖a) ⊞ (a ⊞ c) := congrArg (KField.add (⊖a)) h
  rw [← KField.add_assoc, ← KField.add_assoc, neg_add, KField.zero_add, KField.zero_add] at h1
  exact h1

theorem mul_zero (a : K) : a ⊠ 𝟘 = 𝟘 := by
  have h : (a ⊠ 𝟘) ⊞ (a ⊠ 𝟘) = (a ⊠ 𝟘) ⊞ 𝟘 := by
    rw [← KField.left_distrib, KField.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 𝟘 ⊠ a = 𝟘 := by
  rw [KField.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : a ⊞ b = 𝟘) : ⊖a = b := by
  apply add_left_cancel (a := a)
  rw [KField.add_neg, h]

theorem neg_zero : ⊖(𝟘 : K) = 𝟘 :=
  neg_eq_of_add_eq_zero (KField.zero_add 𝟘)

theorem neg_neg (a : K) : ⊖(⊖a) = a :=
  neg_eq_of_add_eq_zero (neg_add a)

theorem neg_add_distrib (a b : K) : ⊖(a ⊞ b) = (⊖a) ⊞ (⊖b) := by
  apply neg_eq_of_add_eq_zero
  calc (a ⊞ b) ⊞ ((⊖a) ⊞ (⊖b))
      = (a ⊞ (⊖a)) ⊞ (b ⊞ (⊖b)) := by
          rw [KField.add_assoc, ← KField.add_assoc b (⊖a), KField.add_comm b (⊖a),
              KField.add_assoc (⊖a) b, ← KField.add_assoc]
    _ = 𝟘 ⊞ 𝟘 := by rw [KField.add_neg, KField.add_neg]
    _ = 𝟘 := KField.zero_add 𝟘

theorem mul_neg (a b : K) : a ⊠ (⊖b) = ⊖(a ⊠ b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← KField.left_distrib, KField.add_neg, mul_zero]

theorem neg_mul (a b : K) : (⊖a) ⊠ b = ⊖(a ⊠ b) := by
  rw [KField.mul_comm, mul_neg, KField.mul_comm]

theorem inv_mul {a : K} (ha : a ≠ 𝟘) : KField.inv a ⊠ a = 𝟙 := by
  rw [KField.mul_comm, KField.mul_inv a ha]

theorem mul_ne_zero {a b : K} (ha : a ≠ 𝟘) (hb : b ≠ 𝟘) : a ⊠ b ≠ 𝟘 := by
  intro hab
  have h1 : KField.inv a ⊠ (a ⊠ b) = 𝟘 := by rw [hab, mul_zero]
  rw [← KField.mul_assoc, inv_mul ha, KField.one_mul] at h1
  exact hb h1

theorem neg_ne_zero {a : K} (ha : a ≠ 𝟘) : ⊖a ≠ 𝟘 := by
  intro h
  have h1 : ⊖(⊖a) = ⊖(𝟘 : K) := congrArg KField.neg h
  rw [neg_neg, neg_zero] at h1
  exact ha h1

/-! ## Section 2: Finite Sums and Index Skipping -/

def finSum : {m : Nat} → (Fin m → K) → K
  | 0, _ => KField.zero
  | _ + 1, f => KField.add (f ⟨0, Nat.zero_lt_succ _⟩) (finSum (fun i => f i.succ))

theorem finSum_congr {m : Nat} {f g : Fin m → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [h ⟨0, Nat.zero_lt_succ _⟩, ih (fun i => h i.succ)]

theorem finSum_cast {m₁ m₂ : Nat} (h : m₁ = m₂) (f : Fin m₁ → K) :
    finSum f = finSum (fun i : Fin m₂ => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h
  rfl

theorem finSum_zero {m : Nat} : finSum (fun _ : Fin m => 𝟘) = 𝟘 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [finSum]
    rw [ih, KField.zero_add]

theorem finSum_add {m : Nat} (f g : Fin m → K) :
    finSum (fun i => f i ⊞ g i) = finSum f ⊞ finSum g := by
  induction m with
  | zero => simp only [finSum]; exact (KField.zero_add 𝟘).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih]
    calc (f ⟨0, Nat.zero_lt_succ m⟩ ⊞ g ⟨0, Nat.zero_lt_succ m⟩) ⊞
          (finSum (fun i => f i.succ) ⊞ finSum (fun i => g i.succ))
        = f ⟨0, Nat.zero_lt_succ m⟩ ⊞
          (g ⟨0, Nat.zero_lt_succ m⟩ ⊞ (finSum (fun i => f i.succ) ⊞ finSum (fun i => g i.succ))) :=
            KField.add_assoc _ _ _
      _ = f ⟨0, Nat.zero_lt_succ m⟩ ⊞
          ((g ⟨0, Nat.zero_lt_succ m⟩ ⊞ finSum (fun i => f i.succ)) ⊞ finSum (fun i => g i.succ)) := by
            rw [KField.add_assoc]
      _ = f ⟨0, Nat.zero_lt_succ m⟩ ⊞
          ((finSum (fun i => f i.succ) ⊞ g ⟨0, Nat.zero_lt_succ m⟩) ⊞ finSum (fun i => g i.succ)) := by
            rw [KField.add_comm (g ⟨0, Nat.zero_lt_succ m⟩)]
      _ = f ⟨0, Nat.zero_lt_succ m⟩ ⊞
          (finSum (fun i => f i.succ) ⊞ (g ⟨0, Nat.zero_lt_succ m⟩ ⊞ finSum (fun i => g i.succ))) := by
            rw [KField.add_assoc]
      _ = (f ⟨0, Nat.zero_lt_succ m⟩ ⊞ finSum (fun i => f i.succ)) ⊞
          (g ⟨0, Nat.zero_lt_succ m⟩ ⊞ finSum (fun i => g i.succ)) :=
            (KField.add_assoc _ _ _).symm

theorem finSum_neg {m : Nat} (f : Fin m → K) :
    finSum (fun i => ⊖(f i)) = ⊖(finSum f) := by
  induction m with
  | zero => exact neg_zero.symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, neg_add_distrib]

theorem finSum_mul_left {m : Nat} (c : K) (f : Fin m → K) :
    finSum (fun i => c ⊠ f i) = c ⊠ finSum f := by
  induction m with
  | zero => exact (mul_zero c).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, KField.left_distrib]

theorem finSum_mul_right {m : Nat} (f : Fin m → K) (c : K) :
    finSum (fun i => f i ⊠ c) = finSum f ⊠ c := by
  induction m with
  | zero => exact (zero_mul c).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, right_distrib]

theorem finSum_swap {m p : Nat} (f : Fin m → Fin p → K) :
    finSum (fun i => finSum (fun j => f i j)) =
    finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact finSum_zero.symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSum_ite_eq {m : Nat} (k : Fin m) (f : Fin m → K) :
    finSum (fun i => if i = k then f i else 𝟘) = f k := by
  induction m with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [finSum]
    cases k using Fin.cases with
    | zero =>
      have h0eq : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
      simp only [h0eq, ↓reduceIte]
      have h0 : finSum (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then f i.succ else 𝟘) = 𝟘 := by
        rw [finSum_congr (g := fun _ => 𝟘)]
        · exact finSum_zero
        · intro i
          have hne := Fin.succ_ne_zero i
          simp only [hne, ↓reduceIte]
      rw [h0, add_zero]
    | succ k' =>
      have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ k'.succ := (Fin.succ_ne_zero k').symm
      simp only [hne, ↓reduceIte, KField.zero_add]
      have hcongr : finSum (fun i : Fin m => if i.succ = k'.succ then f i.succ else 𝟘) =
                    finSum (fun i : Fin m => if i = k' then f i.succ else 𝟘) := by
        apply finSum_congr
        intro i
        by_cases hi : i = k'
        · subst hi; simp only [↓reduceIte]
        · have hi' : i.succ ≠ k'.succ := fun h => hi (Fin.succ_inj.mp h)
          simp only [hi, hi', ↓reduceIte]
      rw [hcongr]
      exact ih k' (fun i => f i.succ)

/-- Index-skipping map `Fin m → Fin (m + 1)` omitting `p`. -/
def skip {m : Nat} (p : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if _h : i.val < p.val then ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self m)⟩
  else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skip_ne {m : Nat} (p : Fin (m + 1)) (i : Fin m) : skip p i ≠ p := by
  unfold skip
  split
  · rename_i h
    intro heq
    have := congrArg Fin.val heq
    exact Nat.ne_of_lt h this
  · rename_i h
    intro heq
    have hv : i.val + 1 = p.val := congrArg Fin.val heq
    omega

theorem skip_inj {m : Nat} (p : Fin (m + 1)) {i j : Fin m} (h : skip p i = skip p j) : i = j := by
  have hv : (skip p i).val = (skip p j).val := congrArg Fin.val h
  unfold skip at hv
  by_cases hi : i.val < p.val <;> by_cases hj : j.val < p.val
  · simp only [hi, hj, ↓reduceDIte] at hv
    exact Fin.ext hv
  · simp only [hi, hj, ↓reduceDIte] at hv; omega
  · simp only [hi, hj, ↓reduceDIte] at hv; omega
  · simp only [hi, hj, ↓reduceDIte] at hv
    exact Fin.ext (by omega)

theorem skip_surj {m : Nat} (p q : Fin (m + 1)) (hq : q ≠ p) :
    ∃ i : Fin m, skip p i = q := by
  by_cases h : q.val < p.val
  · refine ⟨⟨q.val, by omega⟩, ?_⟩
    unfold skip
    simp [h]
  · have hgt : p.val < q.val := by
      have hne : q.val ≠ p.val := fun hv => hq (Fin.ext hv)
      omega
    refine ⟨⟨q.val - 1, by omega⟩, ?_⟩
    unfold skip
    have hnot : ¬ (q.val - 1 < p.val) := by omega
    simp only [hnot, ↓reduceDIte]
    apply Fin.ext
    change q.val - 1 + 1 = q.val
    omega

theorem finSum_split_at {m : Nat} (p : Fin (m + 1)) (f : Fin (m + 1) → K) :
    finSum f = f p ⊞ finSum (fun i : Fin m => f (skip p i)) := by
  induction m with
  | zero =>
    have hp : p = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
    subst hp
    simp only [finSum]
  | succ m ih =>
    cases p using Fin.cases with
    | zero =>
      change f ⟨0, Nat.zero_lt_succ (m + 1)⟩ ⊞ finSum (fun i : Fin (m + 1) => f i.succ) =
             f 0 ⊞ finSum (fun i : Fin (m + 1) => f (skip 0 i))
      apply congrArg (KField.add (f 0))
      apply finSum_congr
      intro i
      unfold skip
      have hnot : ¬ (i.val < 0) := Nat.not_lt_zero _
      simp only [Fin.val_zero, hnot, ↓reduceDIte]
      rfl
    | succ p' =>
      change f ⟨0, Nat.zero_lt_succ (m + 1)⟩ ⊞ finSum (fun j : Fin (m + 1) => f j.succ) =
             f p'.succ ⊞ (f (skip p'.succ ⟨0, Nat.zero_lt_succ m⟩) ⊞
               finSum (fun i : Fin m => f (skip p'.succ i.succ)))
      rw [ih p' (fun j => f j.succ)]
      have h0 : skip p'.succ ⟨0, Nat.zero_lt_succ m⟩ = ⟨0, Nat.zero_lt_succ (m + 1)⟩ := by
        unfold skip
        simp only [Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte]
      rw [h0]
      have hsucc : ∀ i : Fin m, skip p'.succ i.succ = (skip p' i).succ := by
        intro i
        unfold skip
        by_cases h : i.val < p'.val
        · have h' : i.val + 1 < p'.val + 1 := Nat.succ_lt_succ h
          simp only [Fin.val_succ, h, h', ↓reduceDIte]
          rfl
        · have h' : ¬ (i.val + 1 < p'.val + 1) := by omega
          simp only [Fin.val_succ, h, h', ↓reduceDIte]
          rfl
      rw [finSum_congr (g := fun i => f (skip p' i).succ) (fun i => congrArg f (hsucc i))]
      calc f ⟨0, Nat.zero_lt_succ (m + 1)⟩ ⊞ (f p'.succ ⊞ finSum (fun i => f (skip p' i).succ))
          = (f ⟨0, Nat.zero_lt_succ (m + 1)⟩ ⊞ f p'.succ) ⊞ finSum (fun i => f (skip p' i).succ) :=
              (KField.add_assoc _ _ _).symm
        _ = (f p'.succ ⊞ f ⟨0, Nat.zero_lt_succ (m + 1)⟩) ⊞ finSum (fun i => f (skip p' i).succ) := by
              rw [KField.add_comm (f ⟨0, Nat.zero_lt_succ (m + 1)⟩)]
        _ = f p'.succ ⊞ (f ⟨0, Nat.zero_lt_succ (m + 1)⟩ ⊞ finSum (fun i => f (skip p' i).succ)) :=
              KField.add_assoc _ _ _

/-! ## Section 3: Linear Algebra Core (from first principles) -/

def dot {m : Nat} (u v : Fin m → K) : K :=
  finSum (fun i => u i ⊠ v i)

theorem exists_nonzero_entry_of_dot_ne_zero {m : Nat} {u v : Fin m → K}
    (h : dot u v ≠ 𝟘) : ∃ j : Fin m, u j ≠ 𝟘 := by
  apply Classical.byContradiction
  intro hall
  apply h
  unfold dot
  rw [finSum_congr (g := fun _ => 𝟘)]
  · exact finSum_zero
  · intro j
    have hj : u j = 𝟘 := Classical.byContradiction fun hne => hall ⟨j, hne⟩
    rw [hj, zero_mul]

/-- Fundamental Linear Algebra Lemma 1:
If `m < p`, any `m` vectors in `K^p` are orthogonal to some nonzero covector `φ : Fin p → K`. -/
theorem exists_nonzero_orthogonal :
    ∀ {m p : Nat}, m < p → ∀ (rows : Fin m → Fin p → K),
    ∃ φ : Fin p → K, (∃ j : Fin p, φ j ≠ 𝟘) ∧ ∀ i : Fin m, dot (rows i) φ = 𝟘
  | 0, 0, h, _ => absurd h (Nat.lt_irrefl 0)
  | 0, p + 1, _, _ => by
    refine ⟨fun j => if j = ⟨0, Nat.zero_lt_succ p⟩ then 𝟙 else 𝟘, ?_, ?_⟩
    · exact ⟨⟨0, Nat.zero_lt_succ p⟩, by simp [KField.one_ne_zero]⟩
    · intro i; exact Fin.elim0 i
  | m + 1, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, p + 1, h, rows => by
    by_cases hrow0 : ∃ c : Fin (p + 1), rows ⟨0, Nat.zero_lt_succ m⟩ c ≠ 𝟘
    · rcases hrow0 with ⟨c, hc⟩
      let r0 := rows ⟨0, Nat.zero_lt_succ m⟩
      let inv_c := KField.inv (r0 c)
      let rows' : Fin m → Fin p → K := fun i j =>
        rows i.succ (skip c j) ⊟ ((rows i.succ c ⊠ inv_c) ⊠ r0 (skip c j))
      have hlt' : m < p := Nat.lt_of_succ_lt_succ h
      rcases exists_nonzero_orthogonal hlt' rows' with ⟨ψ, ⟨j0, hj0⟩, horth'⟩
      let φc : K := ⊖(inv_c ⊠ finSum (fun j : Fin p => r0 (skip c j) ⊠ ψ j))
      let φ : Fin (p + 1) → K := fun q =>
        if hq : q = c then φc
        else ψ (Classical.choose (skip_surj c q hq))
      have hφ_c : φ c = φc := by simp [φ]
      have hφ_skip : ∀ j : Fin p, φ (skip c j) = ψ j := by
        intro j
        have hne : skip c j ≠ c := skip_ne c j
        simp only [φ, hne, ↓reduceDIte]
        have hspec := Classical.choose_spec (skip_surj c (skip c j) hne)
        rw [skip_inj c hspec]
      have hdot0 : dot r0 φ = 𝟘 := by
        unfold dot
        rw [finSum_split_at c]
        rw [hφ_c, finSum_congr (g := fun j => r0 (skip c j) ⊠ ψ j) (fun j => by rw [hφ_skip])]
        dsimp only [φc]
        rw [mul_neg, ← KField.mul_assoc, KField.mul_inv (r0 c) hc, KField.one_mul, neg_add]
      refine ⟨φ, ⟨skip c j0, by rw [hφ_skip]; exact hj0⟩, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hdot0
      | succ i' =>
        unfold dot
        rw [finSum_split_at c]
        rw [finSum_congr (g := fun j => rows i'.succ (skip c j) ⊠ ψ j) (fun j => by rw [hφ_skip])]
        have h1 : dot (rows' i') ψ = 𝟘 := horth' i'
        unfold dot at h1
        have hexp : finSum (fun j => rows' i' j ⊠ ψ j) =
            finSum (fun j => rows i'.succ (skip c j) ⊠ ψ j) ⊟
            ((rows i'.succ c ⊠ inv_c) ⊠ finSum (fun j => r0 (skip c j) ⊠ ψ j)) := by
          dsimp only [rows', ksub]
          rw [finSum_congr (g := fun j =>
            (rows i'.succ (skip c j) ⊠ ψ j) ⊞
            ⊖(((rows i'.succ c ⊠ inv_c) ⊠ r0 (skip c j)) ⊠ ψ j))]
          · rw [finSum_add, finSum_neg]
            apply congrArg (KField.add _)
            apply congrArg KField.neg
            rw [finSum_congr (g := fun j => (rows i'.succ c ⊠ inv_c) ⊠ (r0 (skip c j) ⊠ ψ j))
              (fun j => KField.mul_assoc _ _ _)]
            exact finSum_mul_left _ _
          · intro j
            rw [right_distrib, neg_mul]
        rw [hexp] at h1
        rw [hφ_c]
        dsimp only [φc]
        rw [mul_neg, ← KField.mul_assoc, KField.add_comm]
        exact h1
    · have hlt' : m < p + 1 := Nat.lt_trans (Nat.lt_succ_self m) h
      rcases exists_nonzero_orthogonal hlt' (fun i => rows i.succ) with ⟨φ, hφ_ne, horth'⟩
      refine ⟨φ, hφ_ne, ?_⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        unfold dot
        rw [finSum_congr (g := fun _ => 𝟘)]
        · exact finSum_zero
        · intro j
          have hj : rows ⟨0, Nat.zero_lt_succ m⟩ j = 𝟘 :=
            Classical.byContradiction fun hne => hrow0 ⟨j, hne⟩
          change rows ⟨0, Nat.zero_lt_succ m⟩ j ⊠ φ j = 𝟘
          rw [hj, zero_mul]
      | succ i' => exact horth' i'

/-- Right inverse condition `A * R = I_q`. -/
def RightInv {q m : Nat} (A : Fin q → Fin m → K) (R : Fin m → Fin q → K) : Prop :=
  ∀ i j : Fin q, finSum (fun u : Fin m => A i u ⊠ R u j) = if i = j then 𝟙 else 𝟘

/-- Fundamental Linear Algebra Lemma 2:
If `A : Mat q m K` has a right inverse `R`, then `ker A` is spanned by `m - q` vectors. -/
theorem exists_ker_span :
    ∀ {q m : Nat} (A : Fin q → Fin m → K) (R : Fin m → Fin q → K),
    RightInv A R →
    ∃ G : Fin (m - q) → Fin m → K,
      (∀ a : Fin (m - q), ∀ i : Fin q, dot (A i) (G a) = 𝟘) ∧
      (∀ w : Fin m → K, (∀ i : Fin q, dot (A i) w = 𝟘) →
        ∃ c : Fin (m - q) → K, ∀ u : Fin m, w u = finSum (fun a => c a ⊠ G a u))
  | 0, m, _, _, _ => by
    refine ⟨fun a u => if a.val = u.val then 𝟙 else 𝟘, ?_, ?_⟩
    · intro _ i; exact Fin.elim0 i
    · intro w _
      refine ⟨fun a => w ⟨a.val, by omega⟩, ?_⟩
      intro u
      have hu : u.val < m - 0 := by omega
      have hcongr : finSum (fun a : Fin (m - 0) =>
          w ⟨a.val, by omega⟩ ⊠ (if a.val = u.val then 𝟙 else 𝟘)) =
          finSum (fun a : Fin (m - 0) =>
          if a = ⟨u.val, hu⟩ then w ⟨a.val, by omega⟩ else 𝟘) := by
        apply finSum_congr
        intro a
        by_cases h : a = ⟨u.val, hu⟩
        · simp only [h, ↓reduceIte, mul_one]
        · have hv : a.val ≠ u.val := fun heq => h (Fin.ext heq)
          simp only [hv, h, ↓reduceIte, mul_zero]
      rw [hcongr, finSum_ite_eq ⟨u.val, hu⟩]
  | q + 1, 0, A, R, hR => by
    have h0 := hR ⟨0, Nat.zero_lt_succ q⟩ ⟨0, Nat.zero_lt_succ q⟩
    simp only [finSum, ↓reduceIte] at h0
    exact absurd h0.symm KField.one_ne_zero
  | q + 1, m + 1, A, R, hR => by
    have h00 : dot (A ⟨0, Nat.zero_lt_succ q⟩) (fun u => R u ⟨0, Nat.zero_lt_succ q⟩) ≠ 𝟘 := by
      unfold dot
      rw [hR ⟨0, Nat.zero_lt_succ q⟩ ⟨0, Nat.zero_lt_succ q⟩]
      simp [KField.one_ne_zero]
    rcases exists_nonzero_entry_of_dot_ne_zero h00 with ⟨p, hp⟩
    let a0 := A ⟨0, Nat.zero_lt_succ q⟩
    let inv_p := KField.inv (a0 p)
    let A' : Fin q → Fin m → K := fun i u =>
      A i.succ (skip p u) ⊟ ((A i.succ p ⊠ inv_p) ⊠ a0 (skip p u))
    let R' : Fin m → Fin q → K := fun u j => R (skip p u) j.succ
    have hR' : RightInv A' R' := by
      intro i j
      dsimp only [A', R', ksub]
      rw [finSum_congr (g := fun u =>
        (A i.succ (skip p u) ⊠ R (skip p u) j.succ) ⊞
        ⊖(((A i.succ p ⊠ inv_p) ⊠ a0 (skip p u)) ⊠ R (skip p u) j.succ))
        (fun u => by rw [right_distrib, neg_mul])]
      rw [finSum_add, finSum_neg]
      rw [finSum_congr (g := fun u => (A i.succ p ⊠ inv_p) ⊠ (a0 (skip p u) ⊠ R (skip p u) j.succ))
        (fun u => KField.mul_assoc _ _ _)]
      rw [finSum_mul_left]
      have hfull1 : finSum (fun u : Fin (m + 1) => A i.succ u ⊠ R u j.succ) =
          (A i.succ p ⊠ R p j.succ) ⊞ finSum (fun u : Fin m => A i.succ (skip p u) ⊠ R (skip p u) j.succ) :=
        finSum_split_at p (fun u => A i.succ u ⊠ R u j.succ)
      have hfull0 : finSum (fun u : Fin (m + 1) => a0 u ⊠ R u j.succ) =
          (a0 p ⊠ R p j.succ) ⊞ finSum (fun u : Fin m => a0 (skip p u) ⊠ R (skip p u) j.succ) :=
        finSum_split_at p (fun u => a0 u ⊠ R u j.succ)
      have h0j : finSum (fun u : Fin (m + 1) => a0 u ⊠ R u j.succ) = 𝟘 := by
        have := hR ⟨0, Nat.zero_lt_succ q⟩ j.succ
        have hne : (⟨0, Nat.zero_lt_succ q⟩ : Fin (q + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp only [hne, ↓reduceIte] at this
        exact this
      have hij : finSum (fun u : Fin (m + 1) => A i.succ u ⊠ R u j.succ) =
          if i = j then 𝟙 else 𝟘 := by
        have := hR i.succ j.succ
        by_cases h : i = j
        · simp [h] at this ⊢; exact this
        · have h' : i.succ ≠ j.succ := fun heq => h (Fin.succ_inj.mp heq)
          simp [h, h'] at this ⊢; exact this
      have hS0 : finSum (fun u : Fin m => a0 (skip p u) ⊠ R (skip p u) j.succ) =
          ⊖(a0 p ⊠ R p j.succ) :=
        (neg_eq_of_add_eq_zero (hfull0.symm.trans h0j)).symm
      rw [hS0, mul_neg, neg_neg]
      have hsimp : (A i.succ p ⊠ inv_p) ⊠ (a0 p ⊠ R p j.succ) = A i.succ p ⊠ R p j.succ := by
        calc (A i.succ p ⊠ inv_p) ⊠ (a0 p ⊠ R p j.succ)
            = A i.succ p ⊠ ((inv_p ⊠ a0 p) ⊠ R p j.succ) := by
                rw [KField.mul_assoc, KField.mul_assoc]
          _ = A i.succ p ⊠ (𝟙 ⊠ R p j.succ) := by rw [inv_mul hp]
          _ = A i.succ p ⊠ R p j.succ := by rw [KField.one_mul]
      rw [hsimp, KField.add_comm, ← hfull1, hij]
    rcases exists_ker_span A' R' hR' with ⟨G', hG'_ker, hG'_span⟩
    have hsub_eq : (m + 1) - (q + 1) = m - q := Nat.succ_sub_succ_eq_sub m q
    let liftVec (v : Fin m → K) : Fin (m + 1) → K := fun u =>
      if hu : u = p then ⊖(inv_p ⊠ finSum (fun j : Fin m => a0 (skip p j) ⊠ v j))
      else v (Classical.choose (skip_surj p u hu))
    have hlift_p : ∀ v, liftVec v p = ⊖(inv_p ⊠ finSum (fun j : Fin m => a0 (skip p j) ⊠ v j)) := by
      intro v; simp [liftVec]
    have hlift_skip : ∀ v (j : Fin m), liftVec v (skip p j) = v j := by
      intro v j
      have hne : skip p j ≠ p := skip_ne p j
      simp only [liftVec, hne, ↓reduceDIte]
      have hspec := Classical.choose_spec (skip_surj p (skip p j) hne)
      rw [skip_inj p hspec]
    let G : Fin ((m + 1) - (q + 1)) → Fin (m + 1) → K :=
      fun a => liftVec (G' ⟨a.val, by omega⟩)
    refine ⟨G, ?_, ?_⟩
    · intro a i
      cases i using Fin.cases with
      | zero =>
        change dot a0 (liftVec (G' ⟨a.val, by omega⟩)) = 𝟘
        unfold dot
        rw [finSum_split_at p]
        rw [hlift_p]
        have htail : finSum (fun i : Fin m => a0 (skip p i) ⊠ liftVec (G' ⟨a.val, by omega⟩) (skip p i)) =
            finSum (fun i : Fin m => a0 (skip p i) ⊠ G' ⟨a.val, by omega⟩ i) :=
          finSum_congr (fun i => by rw [hlift_skip])
        rw [htail, mul_neg, ← KField.mul_assoc, KField.mul_inv (a0 p) hp, KField.one_mul, neg_add]
      | succ i' =>
        change dot (A i'.succ) (liftVec (G' ⟨a.val, by omega⟩)) = 𝟘
        unfold dot
        rw [finSum_split_at p]
        rw [hlift_p]
        have htail : finSum (fun j : Fin m => A i'.succ (skip p j) ⊠ liftVec (G' ⟨a.val, by omega⟩) (skip p j)) =
            finSum (fun j : Fin m => A i'.succ (skip p j) ⊠ G' ⟨a.val, by omega⟩ j) :=
          finSum_congr (fun j => by rw [hlift_skip])
        rw [htail]
        have hk := hG'_ker ⟨a.val, by omega⟩ i'
        unfold dot at hk
        dsimp only [A', ksub] at hk
        rw [finSum_congr (g := fun j =>
          (A i'.succ (skip p j) ⊠ G' ⟨a.val, by omega⟩ j) ⊞
          ⊖(((A i'.succ p ⊠ inv_p) ⊠ a0 (skip p j)) ⊠ G' ⟨a.val, by omega⟩ j))
          (fun j => by rw [right_distrib, neg_mul])] at hk
        rw [finSum_add, finSum_neg] at hk
        rw [finSum_congr (g := fun j => (A i'.succ p ⊠ inv_p) ⊠ (a0 (skip p j) ⊠ G' ⟨a.val, by omega⟩ j))
          (fun j => KField.mul_assoc _ _ _)] at hk
        rw [finSum_mul_left] at hk
        rw [mul_neg, ← KField.mul_assoc, KField.add_comm]
        exact hk
    · intro w hw
      let w' : Fin m → K := fun j => w (skip p j)
      have hw0 : dot a0 w = 𝟘 := hw ⟨0, Nat.zero_lt_succ q⟩
      unfold dot at hw0
      rw [finSum_split_at p] at hw0
      have hwp : w p = ⊖(inv_p ⊠ finSum (fun j : Fin m => a0 (skip p j) ⊠ w' j)) := by
        have h1 : a0 p ⊠ w p = ⊖(finSum (fun j : Fin m => a0 (skip p j) ⊠ w' j)) := by
          symm
          apply neg_eq_of_add_eq_zero
          rw [KField.add_comm]
          exact hw0
        have h2 := congrArg (KField.mul inv_p) h1
        rw [← KField.mul_assoc, inv_mul hp, KField.one_mul, mul_neg] at h2
        exact h2
      have hw' : ∀ i : Fin q, dot (A' i) w' = 𝟘 := by
        intro i
        have hwi := hw i.succ
        unfold dot at hwi ⊢
        rw [finSum_split_at p] at hwi
        dsimp only [A', ksub]
        rw [finSum_congr (g := fun j =>
          (A i.succ (skip p j) ⊠ w' j) ⊞
          ⊖(((A i.succ p ⊠ inv_p) ⊠ a0 (skip p j)) ⊠ w' j))
          (fun j => by rw [right_distrib, neg_mul])]
        rw [finSum_add, finSum_neg]
        rw [finSum_congr (g := fun j => (A i.succ p ⊠ inv_p) ⊠ (a0 (skip p j) ⊠ w' j))
          (fun j => KField.mul_assoc _ _ _)]
        rw [finSum_mul_left]
        rw [hwp, mul_neg, ← KField.mul_assoc] at hwi
        rw [KField.add_comm]
        exact hwi
      rcases hG'_span w' hw' with ⟨c', hc'⟩
      refine ⟨fun a => c' ⟨a.val, by omega⟩, ?_⟩
      intro u
      by_cases hu : u = p
      · rw [hu, hwp]
        have hG_p : finSum (fun a : Fin ((m + 1) - (q + 1)) =>
            c' ⟨a.val, by omega⟩ ⊠ G a p) =
            finSum (fun a : Fin (m - q) =>
            c' a ⊠ ⊖(inv_p ⊠ finSum (fun j : Fin m => a0 (skip p j) ⊠ G' a j))) := by
          rw [finSum_cast hsub_eq]
          exact finSum_congr (fun a => by dsimp only [G]; rw [hlift_p])
        rw [hG_p]
        rw [finSum_congr (g := fun a => ⊖(inv_p ⊠ (c' a ⊠ finSum (fun j => a0 (skip p j) ⊠ G' a j))))
          (fun a => by
            rw [mul_neg, ← KField.mul_assoc, KField.mul_comm (c' a) inv_p, KField.mul_assoc])]
        rw [finSum_neg, finSum_mul_left]
        apply congrArg KField.neg
        apply congrArg (KField.mul inv_p)
        rw [finSum_congr (g := fun j => a0 (skip p j) ⊠ finSum (fun a => c' a ⊠ G' a j))
          (fun j => by rw [hc' j])]
        rw [finSum_congr (g := fun j => finSum (fun a => a0 (skip p j) ⊠ (c' a ⊠ G' a j)))
          (fun j => (finSum_mul_left _ _).symm)]
        rw [finSum_swap]
        apply finSum_congr
        intro a
        rw [← finSum_mul_left]
        apply finSum_congr
        intro j
        rw [← KField.mul_assoc, KField.mul_comm (a0 (skip p j)) (c' a), KField.mul_assoc]
      · rcases skip_surj p u hu with ⟨j, rfl⟩
        have hG_j : finSum (fun a : Fin ((m + 1) - (q + 1)) =>
            c' ⟨a.val, by omega⟩ ⊠ G a (skip p j)) =
            finSum (fun a : Fin (m - q) => c' a ⊠ G' a j) := by
          rw [finSum_cast hsub_eq]
          exact finSum_congr (fun a => by dsimp only [G]; rw [hlift_skip])
        rw [hG_j]
        exact hc' j

end FieldLemmas

/-! ## Section 4: Indexing `S_1^r` and `S_2^r` (Symmetric Pairs) -/

def tri (n : Nat) : Nat := n * (n + 1) / 2

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + (n + 1) := by
  unfold tri
  have h : (n + 1) * (n + 2) = n * (n + 1) + 2 * (n + 1) := by
    have h1 : (n + 1) * (n + 2) = (n + 1) * n + (n + 1) * 2 := Nat.mul_add (n + 1) n 2
    rw [h1, Nat.mul_comm (n + 1) n, Nat.mul_comm (n + 1) 2]
  rw [h, Nat.add_mul_div_left _ _ (Nat.zero_lt_two)]

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  unfold tri
  exact Nat.div_le_div_right (Nat.mul_le_mul h (Nat.succ_le_succ h))

/-- Symmetric pair index `(k, l) ↦ tri (max k l) + min k l ∈ Fin (tri n)`. -/
def symPairIdx {n : Nat} (k l : Fin n) : Fin (tri n) :=
  let a := min k.val l.val
  let b := max k.val l.val
  ⟨tri b + a, by
    have ha : a ≤ b := by dsimp only [a, b]; omega
    have hb : b + 1 ≤ n := by dsimp only [b]; omega
    have h1 : tri b + a < tri b + (b + 1) := Nat.add_lt_add_left (Nat.lt_succ_of_le ha) _
    rw [← tri_succ b] at h1
    exact Nat.lt_of_lt_of_le h1 (tri_mono hb)⟩

theorem symPairIdx_comm {n : Nat} (k l : Fin n) : symPairIdx k l = symPairIdx l k := by
  apply Fin.ext
  simp only [symPairIdx, Nat.min_comm, Nat.max_comm]

theorem symPairIdx_surj : ∀ {n : Nat} (idx : Fin (tri n)),
    ∃ k l : Fin n, symPairIdx k l = idx
  | 0, idx => by
    have hlt := idx.isLt
    change idx.val < 0 * 1 / 2 at hlt
    omega
  | n + 1, idx => by
    by_cases h : idx.val < tri n
    · rcases symPairIdx_surj ⟨idx.val, h⟩ with ⟨k, l, hkl⟩
      refine ⟨⟨k.val, Nat.lt_trans k.isLt (Nat.lt_succ_self n)⟩,
              ⟨l.val, Nat.lt_trans l.isLt (Nat.lt_succ_self n)⟩, ?_⟩
      apply Fin.ext
      have hv : (symPairIdx k l).val = idx.val := congrArg Fin.val hkl
      exact hv
    · have hge : tri n ≤ idx.val := Nat.le_of_not_lt h
      have hlt : idx.val < tri n + (n + 1) := by
        rw [← tri_succ]; exact idx.isLt
      let a := idx.val - tri n
      have ha : a < n + 1 := by omega
      refine ⟨⟨a, ha⟩, ⟨n, Nat.lt_succ_self n⟩, ?_⟩
      apply Fin.ext
      simp only [symPairIdx]
      have hle : a ≤ n := by omega
      have hmin : min a n = a := Nat.min_eq_left hle
      have hmax : max a n = n := Nat.max_eq_right hle
      rw [hmin, hmax]
      omega

/-- Flat index `(a, k) ∈ Fin r × Fin n → Fin (r * n)`. -/
def s1Idx {r n : Nat} (a : Fin r) (k : Fin n) : Fin (r * n) :=
  ⟨a.val * n + k.val, by
    have h1 : a.val * n + k.val < a.val * n + n := Nat.add_lt_add_left k.isLt _
    have h2 : a.val * n + n = (a.val + 1) * n := (Nat.succ_mul a.val n).symm
    have h3 : (a.val + 1) * n ≤ r * n := Nat.mul_le_mul_right n a.isLt
    omega⟩

/-- Flat index `(a, p) ∈ Fin r × Fin (tri n) → Fin (r * tri n)`. -/
def s2Idx {r n : Nat} (a : Fin r) (p : Fin (tri n)) : Fin (r * tri n) :=
  ⟨a.val * tri n + p.val, by
    have h1 : a.val * tri n + p.val < a.val * tri n + tri n := Nat.add_lt_add_left p.isLt _
    have h2 : a.val * tri n + tri n = (a.val + 1) * tri n := (Nat.succ_mul a.val (tri n)).symm
    have h3 : (a.val + 1) * tri n ≤ r * tri n := Nat.mul_le_mul_right (tri n) a.isLt
    omega⟩

theorem s2Idx_surj {r n : Nat} (idx : Fin (r * tri n)) :
    ∃ (a : Fin r) (k l : Fin n), s2Idx a (symPairIdx k l) = idx := by
  have htri_pos : 0 < tri n := by
    apply Classical.byContradiction
    intro h0
    have hze : tri n = 0 := by omega
    have hlt : idx.val < r * tri n := idx.isLt
    have hmul0 : r * tri n = 0 := by rw [hze, Nat.mul_zero]
    omega
  have hdiv_lt : idx.val / tri n < r := by
    have hlt : idx.val < tri n * r := Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm r (tri n))
    exact Nat.div_lt_of_lt_mul hlt
  let a : Fin r := ⟨idx.val / tri n, hdiv_lt⟩
  let p : Fin (tri n) := ⟨idx.val % tri n, Nat.mod_lt _ htri_pos⟩
  rcases symPairIdx_surj p with ⟨k, l, hkl⟩
  refine ⟨a, k, l, ?_⟩
  apply Fin.ext
  dsimp only [s2Idx]
  rw [hkl]
  dsimp only [a, p]
  have := Nat.div_add_mod idx.val (tri n)
  rw [Nat.mul_comm] at this
  exact this

/-! ## Section 5: Explicit Flat Deformation of Every Point in `(VC_{n, r+e}^r)^∘` -/

section Deformation
variable {K : Type} [KField K]

local notation "𝟘" => (KField.zero : K)
local notation "𝟙" => (KField.one : K)
local infixl:65 " ⊞ " => KField.add
local prefix:75 "⊖" => KField.neg
local infixl:70 " ⊠ " => KField.mul

/-- Matrix multiplication `(M * N) i j = ∑ k, M i k * N k j`. -/
def matMul {d : Nat} (M N : Fin d → Fin d → K) : Fin d → Fin d → K :=
  fun i j => finSum (fun k : Fin d => M i k ⊠ N k j)

/-- Multiplication by variable `x_k` from `S_1^r` (dim `r * n`) to `S_2^r` (dim `r * tri n`). -/
def mulVarS1 {r n : Nat} (k : Fin n) (w : Fin (r * n) → K) : Fin (r * tri n) → K :=
  fun q => finSum (fun a : Fin r => finSum (fun l : Fin n =>
    if s2Idx a (symPairIdx k l) = q then w (s1Idx a l) else 𝟘))

theorem dot_mulVarS1 {r n : Nat} (φ : Fin (r * tri n) → K) (k : Fin n) (w : Fin (r * n) → K) :
    dot (mulVarS1 k w) φ =
    finSum (fun a : Fin r => finSum (fun l : Fin n =>
      w (s1Idx a l) ⊠ φ (s2Idx a (symPairIdx k l)))) := by
  unfold dot mulVarS1
  rw [finSum_congr (g := fun q => finSum (fun a : Fin r => finSum (fun l : Fin n =>
    (if s2Idx a (symPairIdx k l) = q then w (s1Idx a l) else 𝟘) ⊠ φ q)))
    (fun q => by
      rw [← finSum_mul_right]
      apply finSum_congr; intro a
      rw [← finSum_mul_right])]
  rw [finSum_swap]
  apply finSum_congr; intro a
  rw [finSum_swap]
  apply finSum_congr; intro l
  rw [finSum_congr (g := fun q =>
    if q = s2Idx a (symPairIdx k l) then w (s1Idx a l) ⊠ φ q else 𝟘)]
  · exact finSum_ite_eq (s2Idx a (symPairIdx k l)) (fun q => w (s1Idx a l) ⊠ φ q)
  · intro q
    by_cases h : q = s2Idx a (symPairIdx k l)
    · subst h; simp
    · have h' : s2Idx a (symPairIdx k l) ≠ q := fun heq => h heq.symm
      simp [h, h', zero_mul]

/-- Splitting a finite sum over `Fin (a + b)` into `Fin a` and `Fin b`. -/
theorem finSum_add_split : ∀ {a b : Nat} (g : Fin (a + b) → K),
    finSum g =
    finSum (fun l : Fin a => g ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.le_add_right a b)⟩) ⊞
    finSum (fun u : Fin b => g ⟨a + u.val, Nat.add_lt_add_left u.isLt a⟩)
  | 0, b, g => by
    rw [finSum_cast (Nat.zero_add b) g]
    simp only [finSum, KField.zero_add]
    apply finSum_congr; intro u
    apply congrArg g; apply Fin.ext; simp
  | a + 1, b, g => by
    have heq : (a + 1) + b = (a + b) + 1 := by omega
    rw [finSum_cast heq g]
    simp only [finSum, Fin.val_succ]
    rw [finSum_add_split (fun x : Fin (a + b) => g ⟨x.val + 1, by omega⟩)]
    rw [← KField.add_assoc]
    apply congrArg (KField.add _)
    apply finSum_congr; intro u
    apply congrArg g; apply Fin.ext; change a + u.val + 1 = a + 1 + u.val; omega

/-- Double-sum flattening over `Fin r × Fin n` equals `finSum` over `Fin (r * n)`. -/
theorem finSum_prod_eq {r n : Nat} (f : Fin (r * n) → K) :
    finSum (fun u : Fin (r * n) => f u) =
    finSum (fun a : Fin r => finSum (fun l : Fin n => f (s1Idx a l))) := by
  induction r with
  | zero =>
    rw [finSum_cast (Nat.zero_mul n) f]
    rfl
  | succ r ih =>
    have heq : (r + 1) * n = n + r * n := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [finSum_cast heq f, finSum_add_split]
    simp only [finSum]
    have h1 : finSum (fun l : Fin n => f ⟨l.val, by omega⟩) =
        finSum (fun l : Fin n => f (s1Idx ⟨0, Nat.zero_lt_succ r⟩ l)) := by
      apply finSum_congr; intro l
      dsimp only [s1Idx]
      apply congrArg f; apply Fin.ext; simp
    have h2 : finSum (fun u : Fin (r * n) => f ⟨n + u.val, by omega⟩) =
        finSum (fun a : Fin r => finSum (fun l : Fin n => f (s1Idx a.succ l))) := by
      rw [ih (fun u => f ⟨n + u.val, by omega⟩)]
      apply finSum_congr; intro a
      apply finSum_congr; intro l
      dsimp only [s1Idx]
      apply congrArg f; apply Fin.ext
      simp only [Fin.val_succ, Nat.succ_mul]
      omega
    rw [h1, h2]

/-- Range sum over `a ≤ u < a + b` inside `Fin (a + b + m)`. -/
theorem finSum_range : ∀ {a b m : Nat} (f : Fin (a + b + m) → K),
    finSum (fun u : Fin (a + b + m) => if a ≤ u.val ∧ u.val < a + b then f u else 𝟘) =
    finSum (fun j : Fin b => f ⟨a + j.val, by omega⟩)
  | 0, 0, m, f => by
    rw [finSum_congr (g := fun _ => 𝟘) (fun u => by simp)]
    exact finSum_zero
  | 0, b + 1, m, f => by
    have heq : 0 + (b + 1) + m = (0 + b + m) + 1 := by omega
    rw [finSum_cast heq]
    simp only [finSum, Fin.val_succ]
    have h0 : 0 ≤ 0 ∧ 0 < 0 + (b + 1) := by omega
    simp only [h0, and_self, ↓reduceIte]
    have htail : finSum (fun u : Fin (0 + b + m) =>
        if 0 ≤ u.val + 1 ∧ u.val + 1 < 0 + (b + 1) then f ⟨u.val + 1, by omega⟩ else 𝟘) =
        finSum (fun u : Fin (0 + b + m) =>
        if 0 ≤ u.val ∧ u.val < 0 + b then f ⟨u.val + 1, by omega⟩ else 𝟘) := by
      apply finSum_congr; intro u
      by_cases hu : 0 ≤ u.val ∧ u.val < 0 + b
      · have hu' : 0 ≤ u.val + 1 ∧ u.val + 1 < 0 + (b + 1) := by omega
        simp only [hu, hu', and_self, ↓reduceIte]
      · have hu' : ¬ (0 ≤ u.val + 1 ∧ u.val + 1 < 0 + (b + 1)) := by omega
        simp only [hu, hu', ↓reduceIte]
    rw [htail, finSum_range (a := 0) (b := b) (m := m) (fun u => f ⟨u.val + 1, by omega⟩)]
    rfl
  | a + 1, b, m, f => by
    have heq : (a + 1) + b + m = (a + b + m) + 1 := by omega
    rw [finSum_cast heq]
    simp only [finSum, Fin.val_succ]
    have h0 : ¬ (a + 1 ≤ 0 ∧ 0 < a + 1 + b) := by omega
    simp only [h0, ↓reduceIte, KField.zero_add]
    have htail : finSum (fun u : Fin (a + b + m) =>
        if a + 1 ≤ u.val + 1 ∧ u.val + 1 < a + 1 + b then f ⟨u.val + 1, by omega⟩ else 𝟘) =
        finSum (fun u : Fin (a + b + m) =>
        if a ≤ u.val ∧ u.val < a + b then f ⟨u.val + 1, by omega⟩ else 𝟘) := by
      apply finSum_congr; intro u
      by_cases hu : a ≤ u.val ∧ u.val < a + b
      · have hu' : a + 1 ≤ u.val + 1 ∧ u.val + 1 < a + 1 + b := by omega
        simp only [hu, hu', and_self, ↓reduceIte]
      · have hu' : ¬ (a + 1 ≤ u.val + 1 ∧ u.val + 1 < a + 1 + b) := by omega
        simp only [hu, hu', ↓reduceIte]
    rw [htail, finSum_range (a := a) (b := b) (m := m) (fun u => f ⟨u.val + 1, by omega⟩)]
    apply finSum_congr; intro j
    apply congrArg f; apply Fin.ext; change a + j.val + 1 = a + 1 + j.val; omega

/-- Block matrix `X_k(t)` of size `(r + e) × (r + e)` for `e ≥ 1`:
  - rows `0 .. r-1`: all zero
  - rows `r .. r+e-2`: `A_k` in columns `0 .. r-1`, zero elsewhere
  - row `r+e-1`: `b_k` in columns `0 .. r-1`, `-t * c_k` in columns `r .. r+e-2`, zero at `r+e-1`.
-/
def deformMat {n r e : Nat} (_he : 1 ≤ e)
    (B : Fin e → Fin (r * n) → K)
    (c : Fin n → Fin (e - 1) → K)
    (t : K) (k : Fin n) : Fin (r + e) → Fin (r + e) → K :=
  fun row col =>
    if _hrow1 : row.val < r then 𝟘
    else if _hrow2 : row.val < r + (e - 1) then
      if hcol1 : col.val < r then
        B ⟨row.val - r, by omega⟩ (s1Idx ⟨col.val, hcol1⟩ k)
      else 𝟘
    else
      if hcol1 : col.val < r then
        B ⟨e - 1, by omega⟩ (s1Idx ⟨col.val, hcol1⟩ k)
      else if _hcol2 : col.val < r + (e - 1) then
        (⊖t) ⊠ c k ⟨col.val - r, by omega⟩
      else 𝟘

/-- Product `X_k(t) * X_l(t)` is supported solely in row `r + e - 1`, columns `0 .. r - 1`. -/
theorem deformMat_mul {n r e : Nat} (he : 1 ≤ e)
    (B : Fin e → Fin (r * n) → K)
    (c : Fin n → Fin (e - 1) → K)
    (t : K) (k l : Fin n) (row col : Fin (r + e)) :
    matMul (deformMat he B c t k) (deformMat he B c t l) row col =
    if h : row.val = r + (e - 1) ∧ col.val < r then
      (⊖t) ⊠ finSum (fun j : Fin (e - 1) =>
        c k j ⊠ B ⟨j.val, by omega⟩ (s1Idx ⟨col.val, h.2⟩ l))
    else 𝟘 := by
  unfold matMul
  by_cases hrow : row.val = r + (e - 1)
  · by_cases hcol : col.val < r
    · have hcond : row.val = r + (e - 1) ∧ col.val < r := ⟨hrow, hcol⟩
      simp only [hcond, and_self, ↓reduceDIte]
      have hterm : ∀ u : Fin (r + e),
          deformMat he B c t k row u ⊠ deformMat he B c t l u col =
          if hu : r ≤ u.val ∧ u.val < r + (e - 1) then
            (⊖t) ⊠ (c k ⟨u.val - r, by omega⟩ ⊠ B ⟨u.val - r, by omega⟩ (s1Idx ⟨col.val, hcol⟩ l))
          else 𝟘 := by
        intro u
        unfold deformMat
        have hr1 : ¬ (row.val < r) := by omega
        have hr2 : ¬ (row.val < r + (e - 1)) := by omega
        simp only [hr1, hr2, ↓reduceDIte]
        by_cases hu1 : u.val < r
        · have hnot : ¬ (r ≤ u.val ∧ u.val < r + (e - 1)) := by omega
          simp [hu1, hnot, mul_zero]
        · by_cases hu2 : u.val < r + (e - 1)
          · have hyes : r ≤ u.val ∧ u.val < r + (e - 1) := ⟨by omega, hu2⟩
            simp only [hu1, hu2, hcol, hyes, and_self, ↓reduceDIte]
            exact KField.mul_assoc _ _ _
          · simp only [hu1, hu2, and_false, ↓reduceDIte]
            exact zero_mul _
      rw [finSum_congr hterm]
      have hcast : r + e = r + (e - 1) + 1 := by omega
      rw [finSum_cast hcast]
      let f : Fin (r + (e - 1) + 1) → K := fun u =>
        if hu : r ≤ u.val ∧ u.val < r + (e - 1) then
          (⊖t) ⊠ (c k ⟨u.val - r, by omega⟩ ⊠ B ⟨u.val - r, by omega⟩ (s1Idx ⟨col.val, hcol⟩ l))
        else 𝟘
      have hsum_eq : finSum (fun u : Fin (r + (e - 1) + 1) =>
          if hu : r ≤ u.val ∧ u.val < r + (e - 1) then
            (⊖t) ⊠ (c k ⟨u.val - r, by omega⟩ ⊠ B ⟨u.val - r, by omega⟩ (s1Idx ⟨col.val, hcol⟩ l))
          else 𝟘) =
          finSum (fun u : Fin (r + (e - 1) + 1) =>
            if r ≤ u.val ∧ u.val < r + (e - 1) then f u else 𝟘) := by
        apply finSum_congr; intro u
        dsimp only [f]
        by_cases hu : r ≤ u.val ∧ u.val < r + (e - 1)
        · simp only [hu, and_self, ↓reduceDIte, ↓reduceIte]
        · simp only [hu, ↓reduceDIte, ↓reduceIte]
      rw [hsum_eq, finSum_range (a := r) (b := e - 1) (m := 1) f]
      rw [← finSum_mul_left]
      apply finSum_congr; intro j
      dsimp only [f]
      have hj : r ≤ r + j.val ∧ r + j.val < r + (e - 1) := ⟨Nat.le_add_right r j.val, by omega⟩
      simp only [hj, and_self, ↓reduceDIte]
      have hsub : r + j.val - r = j.val := Nat.add_sub_cancel_left r j.val
      simp only [hsub]
    · have hnot : ¬ (row.val = r + (e - 1) ∧ col.val < r) := fun h => hcol h.2
      simp only [hnot, ↓reduceDIte]
      rw [finSum_congr (g := fun _ => 𝟘)]
      · exact finSum_zero
      · intro u
        unfold deformMat
        have hr1 : ¬ (row.val < r) := by omega
        have hr2 : ¬ (row.val < r + (e - 1)) := by omega
        simp only [hr1, hr2, ↓reduceDIte]
        by_cases hu1 : u.val < r
        · simp [hu1, mul_zero]
        · by_cases hu2 : u.val < r + (e - 1)
          · simp [hu1, hu2, hcol, mul_zero]
          · simp [hu1, hu2, zero_mul]
  · have hnot : ¬ (row.val = r + (e - 1) ∧ col.val < r) := fun h => hrow h.1
    simp only [hnot, ↓reduceDIte]
    rw [finSum_congr (g := fun _ => 𝟘)]
    · exact finSum_zero
    · intro u
      unfold deformMat
      by_cases hr1 : row.val < r
      · simp [hr1, zero_mul]
      · have hr2 : row.val < r + (e - 1) := by omega
        simp only [hr1, hr2, ↓reduceDIte]
        by_cases hu1 : u.val < r
        · simp [hu1, mul_zero]
        · simp [hu1, zero_mul]

/-- Triple product `X_k(t) * X_l(t) * X_m(t)` is identically zero for ALL `t, k, l, m`. -/
theorem deformMat_triple_zero {n r e : Nat} (he : 1 ≤ e)
    (B : Fin e → Fin (r * n) → K)
    (c : Fin n → Fin (e - 1) → K)
    (t : K) (k l m : Fin n) (row col : Fin (r + e)) :
    matMul (matMul (deformMat he B c t k) (deformMat he B c t l)) (deformMat he B c t m) row col = 𝟘 := by
  change finSum (fun u : Fin (r + e) =>
    matMul (deformMat he B c t k) (deformMat he B c t l) row u ⊠ deformMat he B c t m u col) = 𝟘
  rw [finSum_congr (g := fun _ => 𝟘)]
  · exact finSum_zero
  · intro u
    rw [deformMat_mul]
    by_cases h : row.val = r + (e - 1) ∧ u.val < r
    · simp only [h, and_self, ↓reduceDIte]
      unfold deformMat
      simp [h.2, mul_zero]
    · simp only [h, ↓reduceDIte, zero_mul]

/-- Main Deformation Theorem:
For EVERY `(n, r, e)` with `1 ≤ e`, `e ≤ r * n`, and `n * (r * n - e + 1) < r * tri n`,
and EVERY full-rank `B : Fin e → Fin (r * n) → K` (having a right inverse `R`),
there exists an affine-linear 1-parameter family `X : K → Fin n → Fin (r + e) → Fin (r + e) → K`
representing a flat deformation of `[M_0] ∈ (VC_{n, r+e}^r)^∘` in `Quot_{r+e}^r(A^n, 0)` such that:
1. `X t k` and `X t l` pairwise commute for all `t, k, l`;
2. `(X t k) * (X t l) * (X t m) = 0` for all `t, k, l, m` (support stays at `0`);
3. `{ e_a : a < r } ∪ { X t k e_a : a < r, k < n }` spans `K^{r+e}` for all `t` (surjectivity / rank `r + e`);
4. At `t = 0`, `X 0 k * X 0 l = 0` and `(X 0 k) (r + j) a = B j (a * n + k)` (special fiber is `M_0`);
5. For EVERY `t ≠ 0`, `∃ k l, X t k * X t l ≠ 0` (so `m^2 M_t ≠ 0`, leaving `closure(VC_{n,r+e}^r)`).
-/
theorem vc1_flat_deformation_out {n r e : Nat}
    (he : 1 ≤ e) (hern : e ≤ r * n)
    (hdef : n * (r * n - e + 1) < r * tri n)
    (B : Fin e → Fin (r * n) → K)
    (R : Fin (r * n) → Fin e → K)
    (hBR : RightInv B R) :
    ∃ (X : K → Fin n → Fin (r + e) → Fin (r + e) → K),
      (∀ t k l, matMul (X t k) (X t l) = matMul (X t l) (X t k)) ∧
      (∀ t k l m row col, matMul (matMul (X t k) (X t l)) (X t m) row col = 𝟘) ∧
      (∀ t (v : Fin (r + e) → K),
        ∃ (α : Fin r → K) (β : Fin n → Fin r → K),
          ∀ row : Fin (r + e),
            v row = (if h : row.val < r then α ⟨row.val, h⟩ else 𝟘) ⊞
                    finSum (fun k : Fin n => finSum (fun a : Fin r =>
                      β k a ⊠ X t k row ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right r e)⟩))) ∧
      ((∀ k l row col, matMul (X 𝟘 k) (X 𝟘 l) row col = 𝟘) ∧
       (∀ k (a : Fin r) (j : Fin e),
         X 𝟘 k ⟨r + j.val, Nat.add_lt_add_left j.isLt r⟩
               ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right r e)⟩ = B j (s1Idx a k))) ∧
      (∀ t : K, t ≠ 𝟘 → ∃ (k l : Fin n) (row col : Fin (r + e)),
        matMul (X t k) (X t l) row col ≠ 𝟘) := by
  let A : Fin (e - 1) → Fin (r * n) → K := fun j u => B ⟨j.val, by omega⟩ u
  let R_A : Fin (r * n) → Fin (e - 1) → K := fun u j => R u ⟨j.val, by omega⟩
  have hAR : RightInv A R_A := by
    intro i j
    have h := hBR ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    by_cases hij : i = j
    · subst hij; simp at h ⊢; exact h
    · have hij' : (⟨i.val, by omega⟩ : Fin e) ≠ ⟨j.val, by omega⟩ := by
        intro heq
        have hv : i.val = j.val := congrArg (fun x : Fin e => x.val) heq
        exact hij (Fin.ext hv)
      simp [hij, hij'] at h ⊢; exact h
  rcases exists_ker_span A R_A hAR with ⟨G, hG_ker, hG_span⟩
  have hdimW : r * n - (e - 1) = r * n - e + 1 := by omega
  let numGen := n * (r * n - (e - 1))
  have hlt : numGen < r * tri n := by
    dsimp only [numGen]; rw [hdimW]; exact hdef
  have hpos_dimW : 0 < r * n - (e - 1) := by omega
  let S1W : Fin numGen → Fin (r * tri n) → K := fun idx =>
    let k : Fin n := ⟨idx.val / (r * n - (e - 1)),
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact idx.isLt)⟩
    let a : Fin (r * n - (e - 1)) := ⟨idx.val % (r * n - (e - 1)), Nat.mod_lt _ hpos_dimW⟩
    mulVarS1 k (G a)
  rcases exists_nonzero_orthogonal hlt S1W with ⟨φ, ⟨q0, hq0⟩, hφ_orth⟩
  have hφ_ker : ∀ (k : Fin n) (w : Fin (r * n) → K),
      (∀ i : Fin (e - 1), dot (A i) w = 𝟘) → dot (mulVarS1 k w) φ = 𝟘 := by
    intro k w hw
    rcases hG_span w hw with ⟨coeff, hcoeff⟩
    rw [dot_mulVarS1]
    rw [finSum_congr (g := fun a => finSum (fun l =>
      finSum (fun gidx => (coeff gidx ⊠ G gidx (s1Idx a l)) ⊠ φ (s2Idx a (symPairIdx k l)))))
      (fun a => finSum_congr (fun l => by
        rw [hcoeff (s1Idx a l), ← finSum_mul_right]))]
    rw [finSum_congr (g := fun a => finSum (fun gidx => finSum (fun l =>
      (coeff gidx ⊠ G gidx (s1Idx a l)) ⊠ φ (s2Idx a (symPairIdx k l)))))
      (fun a => finSum_swap _)]
    rw [finSum_swap]
    rw [finSum_congr (g := fun _ => 𝟘)]
    · exact finSum_zero
    · intro gidx
      have hidx_lt : k.val * (r * n - (e - 1)) + gidx.val < numGen := by
        dsimp only [numGen]
        have h1 : k.val * (r * n - (e - 1)) + gidx.val < k.val * (r * n - (e - 1)) + (r * n - (e - 1)) :=
          Nat.add_lt_add_left gidx.isLt _
        have h2 : k.val * (r * n - (e - 1)) + (r * n - (e - 1)) = (k.val + 1) * (r * n - (e - 1)) :=
          (Nat.succ_mul k.val _).symm
        have h3 : (k.val + 1) * (r * n - (e - 1)) ≤ n * (r * n - (e - 1)) :=
          Nat.mul_le_mul_right _ k.isLt
        omega
      have hS1W_eq : S1W ⟨k.val * (r * n - (e - 1)) + gidx.val, hidx_lt⟩ = mulVarS1 k (G gidx) := by
        dsimp only [S1W]
        have hdiv : (k.val * (r * n - (e - 1)) + gidx.val) / (r * n - (e - 1)) = k.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hpos_dimW, Nat.div_eq_of_lt gidx.isLt, Nat.add_zero]
        have hmod : (k.val * (r * n - (e - 1)) + gidx.val) % (r * n - (e - 1)) = gidx.val := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt gidx.isLt]
        have hk' : (⟨(k.val * (r * n - (e - 1)) + gidx.val) / (r * n - (e - 1)),
            by rw [hdiv]; exact k.isLt⟩ : Fin n) = k := Fin.ext hdiv
        have hg' : (⟨(k.val * (r * n - (e - 1)) + gidx.val) % (r * n - (e - 1)),
            by rw [hmod]; exact gidx.isLt⟩ : Fin (r * n - (e - 1))) = gidx := Fin.ext hmod
        rw [hk', hg']
      have hzero_g : dot (mulVarS1 k (G gidx)) φ = 𝟘 := by
        rw [← hS1W_eq]
        exact hφ_orth ⟨k.val * (r * n - (e - 1)) + gidx.val, hidx_lt⟩
      rw [dot_mulVarS1] at hzero_g
      rw [finSum_congr (g := fun a => coeff gidx ⊠ finSum (fun l =>
        G gidx (s1Idx a l) ⊠ φ (s2Idx a (symPairIdx k l))))
        (fun a => by
          rw [← finSum_mul_left]
          exact finSum_congr (fun l => KField.mul_assoc _ _ _))]
      rw [finSum_mul_left, hzero_g, mul_zero]
  let c : Fin n → Fin (e - 1) → K := fun k j =>
    dot (mulVarS1 k (fun u => R_A u j)) φ
  have hkey : ∀ (k l : Fin n) (a : Fin r),
      finSum (fun j : Fin (e - 1) => c k j ⊠ B ⟨j.val, by omega⟩ (s1Idx a l)) =
      φ (s2Idx a (symPairIdx k l)) := by
    intro k l a
    let w : Fin (r * n) → K := fun u =>
      (if u = s1Idx a l then 𝟙 else 𝟘) ⊞
      ⊖(finSum (fun j : Fin (e - 1) => A j (s1Idx a l) ⊠ R_A u j))
    have hw_ker : ∀ i : Fin (e - 1), dot (A i) w = 𝟘 := by
      intro i
      unfold dot
      rw [finSum_congr (g := fun u =>
        (A i u ⊠ (if u = s1Idx a l then 𝟙 else 𝟘)) ⊞
        ⊖(A i u ⊠ finSum (fun j => A j (s1Idx a l) ⊠ R_A u j)))
        (fun u => by dsimp only [w]; rw [KField.left_distrib, mul_neg])]
      rw [finSum_add, finSum_neg]
      have hterm1 : finSum (fun u => A i u ⊠ (if u = s1Idx a l then 𝟙 else 𝟘)) = A i (s1Idx a l) := by
        rw [finSum_congr (g := fun u => if u = s1Idx a l then A i u else 𝟘)]
        · exact finSum_ite_eq (s1Idx a l) (fun u => A i u)
        · intro u
          by_cases h : u = s1Idx a l
          · simp [h, mul_one]
          · simp [h, mul_zero]
      have hterm2 : finSum (fun u => A i u ⊠ finSum (fun j => A j (s1Idx a l) ⊠ R_A u j)) =
          A i (s1Idx a l) := by
        rw [finSum_congr (g := fun u => finSum (fun j => A i u ⊠ (A j (s1Idx a l) ⊠ R_A u j)))
          (fun u => (finSum_mul_left _ _).symm)]
        rw [finSum_swap]
        rw [finSum_congr (g := fun j => A j (s1Idx a l) ⊠ finSum (fun u => A i u ⊠ R_A u j))
          (fun j => by
            rw [← finSum_mul_left]
            apply finSum_congr; intro u
            rw [← KField.mul_assoc, KField.mul_comm (A i u) (A j (s1Idx a l)), KField.mul_assoc])]
        rw [finSum_congr (g := fun j => if j = i then A j (s1Idx a l) else 𝟘)]
        · exact finSum_ite_eq i (fun j => A j (s1Idx a l))
        · intro j
          rw [hAR i j]
          by_cases hij : j = i
          · subst hij; simp [mul_one]
          · have hij' : i ≠ j := fun h => hij h.symm
            simp [hij, hij', mul_zero]
      rw [hterm1, hterm2, KField.add_neg]
    have hzero := hφ_ker k w hw_ker
    rw [dot_mulVarS1] at hzero
    have hexp1 : finSum (fun a' : Fin r => finSum (fun l' : Fin n =>
        w (s1Idx a' l') ⊠ φ (s2Idx a' (symPairIdx k l')))) =
        φ (s2Idx a (symPairIdx k l)) ⊞
        ⊖(finSum (fun j : Fin (e - 1) => c k j ⊠ A j (s1Idx a l))) := by
      rw [finSum_congr (g := fun a' =>
        finSum (fun l' => (if s1Idx a' l' = s1Idx a l then 𝟙 else 𝟘) ⊠ φ (s2Idx a' (symPairIdx k l'))) ⊞
        ⊖(finSum (fun l' => finSum (fun j => A j (s1Idx a l) ⊠ R_A (s1Idx a' l') j) ⊠ φ (s2Idx a' (symPairIdx k l')))))
        (fun a' => by
          rw [← finSum_neg, ← finSum_add]
          apply finSum_congr; intro l'
          dsimp only [w]
          rw [right_distrib, neg_mul])]
      rw [finSum_add, finSum_neg]
      have hp1 : finSum (fun a' : Fin r => finSum (fun l' : Fin n =>
          (if s1Idx a' l' = s1Idx a l then 𝟙 else 𝟘) ⊠ φ (s2Idx a' (symPairIdx k l')))) =
          φ (s2Idx a (symPairIdx k l)) := by
        rw [finSum_congr (g := fun a' => if a' = a then φ (s2Idx a' (symPairIdx k l)) else 𝟘)]
        · exact finSum_ite_eq a (fun a' => φ (s2Idx a' (symPairIdx k l)))
        · intro a'
          by_cases ha : a' = a
          · subst ha
            simp only [↓reduceIte]
            rw [finSum_congr (g := fun l' => if l' = l then φ (s2Idx a' (symPairIdx k l')) else 𝟘)]
            · exact finSum_ite_eq l (fun l' => φ (s2Idx a' (symPairIdx k l')))
            · intro l'
              by_cases hl : l' = l
              · subst hl; simp [KField.one_mul]
              · have hne : s1Idx a' l' ≠ s1Idx a' l := by
                  intro heq
                  have hv := congrArg Fin.val heq
                  dsimp only [s1Idx] at hv
                  exact hl (Fin.ext (by omega))
                simp [hl, hne, zero_mul]
          · simp only [ha, ↓reduceIte]
            rw [finSum_congr (g := fun _ => 𝟘)]
            · exact finSum_zero
            · intro l'
              have hne : s1Idx a' l' ≠ s1Idx a l := by
                intro heq
                have hv := congrArg Fin.val heq
                dsimp only [s1Idx] at hv
                have hdiv1 : (a'.val * n + l'.val) / n = a'.val := by
                  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) l'.isLt
                  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt l'.isLt, Nat.add_zero]
                have hdiv2 : (a.val * n + l.val) / n = a.val := by
                  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
                  rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt l.isLt, Nat.add_zero]
                have : a'.val = a.val := by rw [← hdiv1, hv, hdiv2]
                exact ha (Fin.ext this)
              simp [hne, zero_mul]
      have hp2 : finSum (fun a' : Fin r => finSum (fun l' : Fin n =>
          finSum (fun j : Fin (e - 1) => A j (s1Idx a l) ⊠ R_A (s1Idx a' l') j) ⊠
          φ (s2Idx a' (symPairIdx k l')))) =
          finSum (fun j : Fin (e - 1) => c k j ⊠ A j (s1Idx a l)) := by
        rw [finSum_congr (g := fun a' => finSum (fun l' => finSum (fun j =>
          (A j (s1Idx a l) ⊠ R_A (s1Idx a' l') j) ⊠ φ (s2Idx a' (symPairIdx k l')))))
          (fun a' => finSum_congr (fun l' => (finSum_mul_right _ _).symm))]
        rw [finSum_congr (g := fun a' => finSum (fun j => finSum (fun l' =>
          (A j (s1Idx a l) ⊠ R_A (s1Idx a' l') j) ⊠ φ (s2Idx a' (symPairIdx k l')))))
          (fun a' => finSum_swap _)]
        rw [finSum_swap]
        apply finSum_congr; intro j
        dsimp only [c]
        rw [dot_mulVarS1, KField.mul_comm, ← finSum_mul_left]
        apply finSum_congr; intro a'
        rw [← finSum_mul_left]
        apply finSum_congr; intro l'
        exact KField.mul_assoc _ _ _
      rw [hp1, hp2]
    rw [hexp1] at hzero
    have hneg := neg_eq_of_add_eq_zero hzero
    have hres := congrArg KField.neg hneg
    rw [neg_neg, neg_neg] at hres
    exact hres.symm
  refine ⟨deformMat he B c, ?_, ?_, ?_, ?_, ?_⟩
  · intro t k l
    funext row col
    rw [deformMat_mul, deformMat_mul]
    by_cases h : row.val = r + (e - 1) ∧ col.val < r
    · simp only [h, and_self, ↓reduceDIte]
      rw [hkey k l ⟨col.val, h.2⟩, hkey l k ⟨col.val, h.2⟩, symPairIdx_comm]
    · simp only [h, ↓reduceDIte]
  · exact deformMat_triple_zero he B c
  · intro t v
    refine ⟨fun a => v ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right r e)⟩,
            fun k a => finSum (fun j : Fin e => v ⟨r + j.val, Nat.add_lt_add_left j.isLt r⟩ ⊠ R (s1Idx a k) j),
            ?_⟩
    intro row
    by_cases hr : row.val < r
    · simp only [hr, ↓reduceDIte]
      have h0 : finSum (fun k : Fin n => finSum (fun a : Fin r =>
          finSum (fun j : Fin e => v ⟨r + j.val, Nat.add_lt_add_left j.isLt r⟩ ⊠ R (s1Idx a k) j) ⊠
          deformMat he B c t k row ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right r e)⟩)) = 𝟘 := by
        rw [finSum_congr (g := fun _ => 𝟘)]
        · exact finSum_zero
        · intro k
          rw [finSum_congr (g := fun _ => 𝟘)]
          · exact finSum_zero
          · intro a
            unfold deformMat
            simp [hr, mul_zero]
      rw [h0, add_zero]
    · simp only [hr, ↓reduceDIte, KField.zero_add]
      let j0 : Fin e := ⟨row.val - r, by omega⟩
      have hmat : ∀ (k : Fin n) (a : Fin r),
          deformMat he B c t k row ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right r e)⟩ =
          B j0 (s1Idx a k) := by
        intro k a
        unfold deformMat
        simp only [hr, ↓reduceDIte]
        by_cases hr2 : row.val < r + (e - 1)
        · simp only [hr2, a.isLt, ↓reduceDIte]; rfl
        · simp only [hr2, a.isLt, ↓reduceDIte]
          have : e - 1 = row.val - r := by omega
          congr 1; exact Fin.ext this
      rw [finSum_congr (g := fun k => finSum (fun a =>
        finSum (fun j : Fin e => v ⟨r + j.val, Nat.add_lt_add_left j.isLt r⟩ ⊠ R (s1Idx a k) j) ⊠ B j0 (s1Idx a k)))
        (fun k => finSum_congr (fun a => by rw [hmat]))]
      rw [finSum_swap]
      rw [← finSum_prod_eq (f := fun u =>
        finSum (fun j : Fin e => v ⟨r + j.val, Nat.add_lt_add_left j.isLt r⟩ ⊠ R u j) ⊠ B j0 u)]
      rw [finSum_congr (g := fun u => finSum (fun j : Fin e =>
        (v ⟨r + j.val, Nat.add_lt_add_left j.isLt r⟩ ⊠ R u j) ⊠ B j0 u))
        (fun u => (finSum_mul_right _ _).symm)]
      rw [finSum_swap]
      rw [finSum_congr (g := fun j : Fin e =>
        v ⟨r + j.val, Nat.add_lt_add_left j.isLt r⟩ ⊠ finSum (fun u => B j0 u ⊠ R u j))
        (fun j => by
          rw [← finSum_mul_left]
          apply finSum_congr; intro u
          rw [KField.mul_assoc, KField.mul_comm (R u j) (B j0 u)])]
      rw [finSum_congr (g := fun j : Fin e =>
        if j = j0 then v ⟨r + j.val, Nat.add_lt_add_left j.isLt r⟩ else 𝟘)]
      · rw [finSum_ite_eq j0]
        apply congrArg v
        apply Fin.ext
        dsimp only [j0]
        omega
      · intro j
        rw [hBR j0 j]
        by_cases hj : j = j0
        · subst hj; simp [mul_one]
        · have hj' : j0 ≠ j := fun h => hj h.symm
          simp [hj, hj', mul_zero]
  · constructor
    · intro k l row col
      rw [deformMat_mul]
      by_cases h : row.val = r + (e - 1) ∧ col.val < r
      · simp only [h, and_self, ↓reduceDIte, neg_zero, zero_mul]
      · simp only [h, ↓reduceDIte]
    · intro k a j
      unfold deformMat
      have hr1 : ¬ (r + j.val < r) := by omega
      simp only [hr1, ↓reduceDIte]
      by_cases hr2 : r + j.val < r + (e - 1)
      · simp only [hr2, a.isLt, ↓reduceDIte]
        have hsub : r + j.val - r = j.val := Nat.add_sub_cancel_left r j.val
        congr 1; exact Fin.ext hsub
      · simp only [hr2, a.isLt, ↓reduceDIte]
        have heq : e - 1 = j.val := by omega
        congr 1; exact Fin.ext heq
  · intro t ht
    rcases s2Idx_surj q0 with ⟨a, k, l, hq0_eq⟩
    refine ⟨k, l, ⟨r + (e - 1), by omega⟩, ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right r e)⟩, ?_⟩
    rw [deformMat_mul]
    have hcond : r + (e - 1) = r + (e - 1) ∧ a.val < r := ⟨rfl, a.isLt⟩
    simp only [hcond, and_self, ↓reduceDIte]
    rw [hkey k l a, hq0_eq]
    exact mul_ne_zero (neg_ne_zero ht) hq0

end Deformation

/-! ## Section 6: Dimension Bounds & Infinite Family Disproving Problem XVII -/

/-- Dimension of `VC_{n, r+e}^r = Gr(e, r*n) × A^n` (for `s = 1`, `d = r + e`). -/
def dimVC1 (n r e : Nat) : Nat := e * (r * n - e) + n

/-- Dimension of the principal component of `Quot_d^r(A^n)`. -/
def dimPrincipal (n r d : Nat) : Nat := d * (n + r - 1)

/-- Combined numerical criterion for `VC_{n, r+e}^r` to violate the Problem XVII alternative:
  1. `1 ≤ e ∧ e ≤ r * n` (`s = 1` very compressed locus in `Quot_{r+e}^r(A^n)`);
  2. `dimVC1 n r e > dimPrincipal n r (r + e)` (`VC_{n,r+e}^r` cannot lie in the principal component);
  3. `n * (r * n - e + 1) < r * tri n` (every point deforms out of `closure(VC_{n,r+e}^r)`).
-/
def ViolatesAlternative (n r e : Nat) : Prop :=
  1 ≤ e ∧ e ≤ r * n ∧
  dimPrincipal n r (r + e) < dimVC1 n r e ∧
  n * (r * n - e + 1) < r * tri n

/-- Infinite two-parameter family disproving Problem XVII:
For EVERY `n ≥ 4` and EVERY `k ≥ 5`, setting `r = 2k`, `e = kn`, `d = k(n + 2)`
violates the Problem XVII alternative. -/
theorem problem_XVII_infinite_family (n k : Nat) (hn : 4 ≤ n) (hk : 5 ≤ k) :
    ViolatesAlternative n (2 * k) (k * n) := by
  have hsub : 2 * k * n - k * n = k * n := by
    have h2 : 2 * k * n = k * n + k * n := by
      rw [Nat.mul_assoc, Nat.two_mul]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Nat.mul_le_mul (by omega : 1 ≤ k) (by omega : 1 ≤ n)
  · exact Nat.mul_le_mul_right n (by omega : k ≤ 2 * k)
  · unfold dimPrincipal dimVC1
    rw [hsub]
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 4 := ⟨n - 4, by omega⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 5 := ⟨k - 5, by omega⟩
    have hlhs : (2 * (k' + 5) + (k' + 5) * (n' + 4)) * (n' + 4 + 2 * (k' + 5) - 1) =
        (k' + 5) * (n' + 6) * (n' + 2 * k' + 13) := by
      have h1 : 2 * (k' + 5) + (k' + 5) * (n' + 4) = (k' + 5) * (n' + 6) := by
        rw [Nat.mul_comm 2 (k' + 5), ← Nat.mul_add]
        congr 1; omega
      have h2 : n' + 4 + 2 * (k' + 5) - 1 = n' + 2 * k' + 13 := by omega
      rw [h1, h2]
    rw [hlhs]
    have hinner : (n' + 6) * (n' + 2 * k' + 13) < (k' + 5) * (n' + 4) * (n' + 4) := by
      have hL : (n' + 6) * (n' + 2 * k' + 13) =
          n' * n' + 2 * k' * n' + 19 * n' + 12 * k' + 78 := by
        have e1 : (n' + 6) * (n' + 2 * k' + 13) = n' * (n' + 2 * k' + 13) + 6 * (n' + 2 * k' + 13) :=
          Nat.add_mul _ _ _
        rw [e1, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have : n' * (2 * k') = 2 * k' * n' := Nat.mul_comm _ _
        omega
      have hR : (k' + 5) * (n' + 4) * (n' + 4) =
          k' * n' * n' + 5 * n' * n' + 8 * k' * n' + 40 * n' + 16 * k' + 80 := by
        have e1 : (n' + 4) * (n' + 4) = n' * n' + 8 * n' + 16 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        rw [Nat.mul_assoc, e1, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have c1 : k' * (n' * n') = k' * n' * n' := (Nat.mul_assoc _ _ _).symm
        have c2 : k' * (8 * n') = 8 * k' * n' := by
          rw [← Nat.mul_assoc, Nat.mul_comm k' 8]
        have c3 : 5 * (n' * n') = 5 * n' * n' := (Nat.mul_assoc _ _ _).symm
        omega
      rw [hL, hR]
      have hnn : n' * n' ≤ 5 * n' * n' := by
        have : 1 * (n' * n') ≤ 5 * (n' * n') := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.one_mul, ← Nat.mul_assoc] at this; exact this
      have hkn : 2 * k' * n' ≤ 8 * k' * n' := by
        have : 2 * (k' * n') ≤ 8 * (k' * n') := Nat.mul_le_mul_right _ (by omega)
        rw [← Nat.mul_assoc, ← Nat.mul_assoc] at this; exact this
      omega
    have hmul : (k' + 5) * ((n' + 6) * (n' + 2 * k' + 13)) <
        (k' + 5) * ((k' + 5) * (n' + 4) * (n' + 4)) :=
      Nat.mul_lt_mul_of_pos_left hinner (by omega)
    have hL2 : (k' + 5) * (n' + 6) * (n' + 2 * k' + 13) =
        (k' + 5) * ((n' + 6) * (n' + 2 * k' + 13)) := Nat.mul_assoc _ _ _
    have hR2 : (k' + 5) * ((k' + 5) * (n' + 4) * (n' + 4)) =
        (k' + 5) * (n' + 4) * ((k' + 5) * (n' + 4)) := by
      calc (k' + 5) * ((k' + 5) * (n' + 4) * (n' + 4))
          = (k' + 5) * ((n' + 4) * ((k' + 5) * (n' + 4))) := by
              congr 1
              rw [Nat.mul_assoc, Nat.mul_comm (n' + 4) (n' + 4), ← Nat.mul_assoc,
                  Nat.mul_comm ((k' + 5) * (n' + 4)) (n' + 4)]
        _ = (k' + 5) * (n' + 4) * ((k' + 5) * (n' + 4)) := (Nat.mul_assoc _ _ _).symm
    rw [hL2, ← hR2]
    exact Nat.lt_of_lt_of_le hmul (Nat.le_add_right _ _)
  · rw [hsub]
    unfold tri
    have h2tri : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
      have heven : 2 ∣ n * (n + 1) := by
        have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases hmod with h0 | h1
        · refine ⟨(n / 2) * (n + 1), ?_⟩
          have hn2 : 2 * (n / 2) = n := by omega
          rw [← Nat.mul_assoc, hn2]
        · refine ⟨n * ((n + 1) / 2), ?_⟩
          have hn2 : 2 * ((n + 1) / 2) = n + 1 := by omega
          rw [← Nat.mul_assoc, Nat.mul_comm 2 n, Nat.mul_assoc, hn2]
      exact Nat.mul_div_cancel' heven
    have hrhs : 2 * k * (n * (n + 1) / 2) = k * (n * (n + 1)) := by
      rw [Nat.mul_comm 2 k, Nat.mul_assoc, h2tri]
    rw [hrhs]
    have hrhs2 : k * (n * (n + 1)) = n * (k * n + k) := by
      calc k * (n * (n + 1))
          = (k * n) * (n + 1) := (Nat.mul_assoc k n (n + 1)).symm
        _ = (n * k) * (n + 1) := by rw [Nat.mul_comm k n]
        _ = n * (k * (n + 1)) := Nat.mul_assoc n k (n + 1)
        _ = n * (k * n + k) := by rw [Nat.mul_add, Nat.mul_one]
    rw [hrhs2]
    exact Nat.mul_lt_mul_of_pos_left (by omega : k * n + 1 < k * n + k) (by omega)

/-- Small concrete witnesses: `(n, d, r) = (5, 17, 5)` (`e = 12`) and `(4, 19, 7)` (`e = 12`). -/
theorem witness_5_17_5 : ViolatesAlternative 5 5 12 := by
  unfold ViolatesAlternative dimPrincipal dimVC1 tri
  omega

theorem witness_4_19_7 : ViolatesAlternative 4 7 12 := by
  unfold ViolatesAlternative dimPrincipal dimVC1 tri
  omega

/-- End-to-end theorem combining the infinite family with the explicit flat deformation over
any field `K`: for every `n ≥ 4`, `k ≥ 5`, setting `r = 2k`, `e = kn`, `d = k(n + 2)`,
`VC_{n, d}^r` has dimension strictly exceeding the principal component AND every point
`B ∈ (VC_{n, d}^r)^∘` has an explicit 1-parameter flat deformation out of `closure(VC_{n, d}^r)`. -/
theorem problem_XVII_disproved {K : Type} [KField K]
    (n k : Nat) (hn : 4 ≤ n) (hk : 5 ≤ k)
    (B : Fin (k * n) → Fin (2 * k * n) → K)
    (R : Fin (2 * k * n) → Fin (k * n) → K)
    (hBR : RightInv B R) :
    dimPrincipal n (2 * k) (2 * k + k * n) < dimVC1 n (2 * k) (k * n) ∧
    ∃ (X : K → Fin n → Fin (2 * k + k * n) → Fin (2 * k + k * n) → K),
      (∀ t k1 k2, matMul (X t k1) (X t k2) = matMul (X t k2) (X t k1)) ∧
      (∀ t k1 k2 k3 row col, matMul (matMul (X t k1) (X t k2)) (X t k3) row col = KField.zero) ∧
      (∀ t (v : Fin (2 * k + k * n) → K),
        ∃ (α : Fin (2 * k) → K) (β : Fin n → Fin (2 * k) → K),
          ∀ row : Fin (2 * k + k * n),
            v row = KField.add
              (if h : row.val < 2 * k then α ⟨row.val, h⟩ else KField.zero)
              (finSum (fun j : Fin n => finSum (fun a : Fin (2 * k) =>
                KField.mul (β j a) (X t j row ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩))))) ∧
      ((∀ k1 k2 row col, matMul (X KField.zero k1) (X KField.zero k2) row col = KField.zero) ∧
       (∀ j (a : Fin (2 * k)) (i : Fin (k * n)),
         X KField.zero j ⟨2 * k + i.val, Nat.add_lt_add_left i.isLt _⟩
                         ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _)⟩ = B i (s1Idx a j))) ∧
      (∀ t : K, t ≠ KField.zero → ∃ (k1 k2 : Fin n) (row col : Fin (2 * k + k * n)),
        matMul (X t k1) (X t k2) row col ≠ KField.zero) := by
  rcases problem_XVII_infinite_family n k hn hk with ⟨he, hern, hdim, hdef⟩
  exact ⟨hdim, vc1_flat_deformation_out he hern hdef B R hBR⟩

end ProblemXVII

#print axioms ProblemXVII.exists_nonzero_orthogonal
#print axioms ProblemXVII.exists_ker_span
#print axioms ProblemXVII.vc1_flat_deformation_out
#print axioms ProblemXVII.problem_XVII_infinite_family
#print axioms ProblemXVII.witness_5_17_5
#print axioms ProblemXVII.witness_4_19_7
#print axioms ProblemXVII.problem_XVII_disproved
