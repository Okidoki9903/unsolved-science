/-
  FORM-20857 (Part 9): Complete Resolution of Question 15 (Nil versus nilpotent)
  from I. Kaygorodov, C. Martín González, and A. Viruel,
  "Evolution algebras: a survey of results and a list of open problems",
  arXiv:2610.22248 (October 2026).

  Main results proved from first principles in pure Lean 4 (Init-only, zero imports):
    1. Theorem 1 (`nil_iff_acyclic`, `nil_iff_acyclic_field`):
       For any evolution algebra `A` of arbitrary dimension (indexed by any `I : Type u`)
       over any integral domain (in particular, any field) `K`,
       `A` is nil with respect to principal powers if and only if its associated
       directed graph `Γ(A, B)` contains no oriented cycles.
       Moreover, when `Γ(A, B)` is acyclic, every element supported on `s` basis vectors
       satisfies `x ^ (s + 2) = 0`.
    2. Theorem 2 (`nilOfIndex_tfae`, `nilOfBoundedIndex_iff_nilpotent`,
       `nilOfIndex_implies_full_nilpotent`):
       For any `m ≥ 1`, `A` is nil of bounded principal index `≤ m`
       if and only if `Γ(A, B)` has no directed walk of length `m - 1`,
       if and only if `A` is right (principal) nilpotent of index `≤ m`.
       Consequently, `A` is nil of bounded principal index if and only if `A` is nilpotent,
       with sharp quantitative bound `A ^ (2^(m-2) + 1) = 0` for `m ≥ 2` (and `A^1 = 0` for `m = 1`).
       In particular, every (finitely generated or arbitrary-dimensional) evolution algebra
       over any field which is nil of bounded principal index is nilpotent.
    3. Companion Theorems:
       - Necessity of bounded index (`rayAlg_*`): The infinite-dimensional 1-generated
         ray algebra `e_n^2 = e_{n+1}` is nil (with respect to principal powers),
         yet neither nil of bounded index nor nilpotent.
       - Sharpness of `2^(m-2) + 1` (`chainAlg_*`): For every `n ≥ 1` (`m = n + 1`),
         the `n`-dimensional chain algebra has principal nil index `≤ n + 1`,
         satisfies `A ^ (2^(n-1) + 1) = 0`, and satisfies `A ^ (2^(n-1)) ≠ 0`.
-/

namespace EvolutionNil

universe u v

/-! ### Section 1: Commutative Rings, Integral Domains, and Fields -/

class CommRing (K : Type v) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)

instance [CommRing K] : OfNat K 0 := ⟨CommRing.zero⟩
instance [CommRing K] : OfNat K 1 := ⟨CommRing.one⟩
instance [CommRing K] : Add K := ⟨CommRing.add⟩
instance [CommRing K] : Neg K := ⟨CommRing.neg⟩
instance [CommRing K] : Mul K := ⟨CommRing.mul⟩

section RingLemmas
variable {K : Type v} [CommRing K]

theorem r_add_assoc (a b c : K) : (a + b) + c = a + (b + c) := CommRing.add_assoc a b c
theorem r_add_comm (a b : K) : a + b = b + a := CommRing.add_comm a b
theorem r_zero_add (a : K) : (0 : K) + a = a := CommRing.zero_add a
theorem r_add_zero (a : K) : a + (0 : K) = a := by rw [r_add_comm, r_zero_add]
theorem r_add_left_neg (a : K) : (-a) + a = (0 : K) := CommRing.add_left_neg a
theorem r_add_right_neg (a : K) : a + (-a) = (0 : K) := by rw [r_add_comm, r_add_left_neg]
theorem r_mul_assoc (a b c : K) : (a * b) * c = a * (b * c) := CommRing.mul_assoc a b c
theorem r_mul_comm (a b : K) : a * b = b * a := CommRing.mul_comm a b
theorem r_one_mul (a : K) : (1 : K) * a = a := CommRing.one_mul a
theorem r_mul_one (a : K) : a * (1 : K) = a := by rw [r_mul_comm, r_one_mul]
theorem r_left_distrib (a b c : K) : a * (b + c) = a * b + a * c := CommRing.left_distrib a b c
theorem r_right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [r_mul_comm, r_left_distrib, r_mul_comm c a, r_mul_comm c b]

theorem r_add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 : (-a) + (a + b) = (-a) + (a + c) := congrArg (fun t => (-a) + t) h
  rw [← r_add_assoc, ← r_add_assoc, r_add_left_neg, r_zero_add, r_zero_add] at h1
  exact h1

theorem r_mul_zero (a : K) : a * (0 : K) = (0 : K) := by
  have h : a * (0 : K) + a * (0 : K) = a * (0 : K) + (0 : K) := by
    rw [← r_left_distrib, r_zero_add, r_add_zero]
  exact r_add_left_cancel h

theorem r_zero_mul (a : K) : (0 : K) * a = (0 : K) := by
  rw [r_mul_comm, r_mul_zero]

end RingLemmas

class IntegralDomain (K : Type v) extends CommRing K where
  one_ne_zero : (1 : K) ≠ (0 : K)
  mul_eq_zero : ∀ a b : K, a * b = (0 : K) → a = (0 : K) ∨ b = (0 : K)

theorem id_mul_ne_zero {K : Type v} [IntegralDomain K] {a b : K}
    (ha : a ≠ (0 : K)) (hb : b ≠ (0 : K)) : a * b ≠ (0 : K) := by
  intro h
  rcases IntegralDomain.mul_eq_zero a b h with rfl | rfl
  · exact ha rfl
  · exact hb rfl

class Field (K : Type v) extends CommRing K where
  one_ne_zero : (1 : K) ≠ (0 : K)
  inv : K → K
  mul_inv_cancel : ∀ a : K, a ≠ (0 : K) → a * inv a = (1 : K)

instance Field.toIntegralDomain (K : Type v) [Field K] : IntegralDomain K where
  one_ne_zero := Field.one_ne_zero
  mul_eq_zero a b hab := by
    by_cases ha : a = (0 : K)
    · exact Or.inl ha
    · right
      have h1 : Field.inv a * (a * b) = Field.inv a * (0 : K) := congrArg (fun t => Field.inv a * t) hab
      rw [← r_mul_assoc, r_mul_comm (Field.inv a) a, Field.mul_inv_cancel a ha,
          r_one_mul, r_mul_zero] at h1
      exact h1

/-! ### Section 2: Finite Sums over `List` and `Nodup` Independence -/

inductive Nodup {α : Type u} : List α → Prop where
  | nil : Nodup []
  | cons {a : α} {l : List α} : a ∉ l → Nodup l → Nodup (a :: l)

noncomputable def dedup {α : Type u} : List α → List α
  | [] => []
  | a :: l =>
      let d := dedup l
      @ite (List α) (a ∈ d) (Classical.propDecidable _) d (a :: d)

theorem mem_dedup {α : Type u} {a : α} : ∀ {l : List α}, a ∈ dedup l ↔ a ∈ l
  | [] => Iff.rfl
  | b :: l => by
    simp only [dedup]
    by_cases h : b ∈ dedup l
    · simp only [h, ↓reduceIte]
      constructor
      · intro ha; exact List.mem_cons_of_mem b ((mem_dedup).mp ha)
      · intro ha
        cases ha with
        | head => exact h
        | tail _ ha' => exact (mem_dedup).mpr ha'
    · simp only [h, ↓reduceIte]
      constructor
      · intro ha
        cases ha with
        | head => exact List.Mem.head l
        | tail _ ha' => exact List.mem_cons_of_mem b ((mem_dedup).mp ha')
      · intro ha
        cases ha with
        | head => exact List.Mem.head _
        | tail _ ha' => exact List.mem_cons_of_mem b ((mem_dedup).mpr ha')

theorem nodup_dedup {α : Type u} : ∀ (l : List α), Nodup (dedup l)
  | [] => Nodup.nil
  | a :: l => by
    simp only [dedup]
    by_cases h : a ∈ dedup l
    · simp only [h, ↓reduceIte]; exact nodup_dedup l
    · simp only [h, ↓reduceIte]; exact Nodup.cons h (nodup_dedup l)

noncomputable def removeOne {α : Type u} (x : α) : List α → List α
  | [] => []
  | a :: l => @ite (List α) (a = x) (Classical.propDecidable _) l (a :: removeOne x l)

theorem mem_removeOne {α : Type u} {x y : α} :
    ∀ {l : List α}, Nodup l → (y ∈ removeOne x l ↔ y ∈ l ∧ y ≠ x)
  | [], _ => by simp [removeOne]
  | a :: l, Nodup.cons hna hnd => by
    simp only [removeOne]
    by_cases hax : a = x
    · simp only [hax, ↓reduceIte]
      subst hax
      constructor
      · intro hy
        refine ⟨List.mem_cons_of_mem a hy, ?_⟩
        intro hya; subst hya; exact hna hy
      · rintro ⟨hy, hya⟩
        cases hy with
        | head => exact absurd rfl hya
        | tail _ hy' => exact hy'
    · simp only [hax, ↓reduceIte]
      constructor
      · intro hy
        cases hy with
        | head => exact ⟨List.Mem.head l, hax⟩
        | tail _ hy' =>
          have ⟨h1, h2⟩ := (mem_removeOne hnd).mp hy'
          exact ⟨List.mem_cons_of_mem a h1, h2⟩
      · rintro ⟨hy, hyx⟩
        cases hy with
        | head => exact List.Mem.head _
        | tail _ hy' => exact List.mem_cons_of_mem a ((mem_removeOne hnd).mpr ⟨hy', hyx⟩)

theorem nodup_removeOne {α : Type u} (x : α) :
    ∀ {l : List α}, Nodup l → Nodup (removeOne x l)
  | [], _ => Nodup.nil
  | a :: l, Nodup.cons hna hnd => by
    simp only [removeOne]
    by_cases hax : a = x
    · simp only [hax, ↓reduceIte]; exact hnd
    · simp only [hax, ↓reduceIte]
      apply Nodup.cons
      · intro ha
        exact hna ((mem_removeOne hnd).mp ha).1
      · exact nodup_removeOne x hnd

def listSum {α : Type u} {K : Type v} [CommRing K] (f : α → K) : List α → K
  | [] => 0
  | a :: l => f a + listSum f l

section ListSumLemmas
variable {α : Type u} {K : Type v} [CommRing K]

theorem listSum_zero {f : α → K} : ∀ {l : List α}, (∀ a ∈ l, f a = 0) → listSum f l = 0
  | [], _ => rfl
  | a :: l, h => by
    simp only [listSum]
    rw [h a (List.Mem.head l), listSum_zero (fun b hb => h b (List.mem_cons_of_mem a hb)), r_zero_add]

theorem listSum_congr {f g : α → K} :
    ∀ {l : List α}, (∀ a ∈ l, f a = g a) → listSum f l = listSum g l
  | [], _ => rfl
  | a :: l, h => by
    simp only [listSum]
    rw [h a (List.Mem.head l), listSum_congr (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem listSum_add (f g : α → K) :
    ∀ (l : List α), listSum (fun a => f a + g a) l = listSum f l + listSum g l
  | [] => by simp [listSum, r_zero_add]
  | a :: l => by
    simp only [listSum]
    rw [listSum_add f g l]
    rw [r_add_assoc, r_add_assoc]
    apply congrArg (fun t => f a + t)
    rw [← r_add_assoc, r_add_comm (g a) (listSum f l), r_add_assoc]

theorem listSum_smul (c : K) (f : α → K) :
    ∀ (l : List α), listSum (fun a => c * f a) l = c * listSum f l
  | [] => by simp [listSum, r_mul_zero]
  | a :: l => by
    simp only [listSum]
    rw [listSum_smul c f l, r_left_distrib]

theorem listSum_ne_zero {f : α → K} :
    ∀ {l : List α}, listSum f l ≠ 0 → ∃ a ∈ l, f a ≠ 0
  | [], h => absurd rfl h
  | a :: l, h => by
    by_cases ha : f a = 0
    · simp only [listSum, ha, r_zero_add] at h
      rcases listSum_ne_zero h with ⟨b, hb, hfb⟩
      exact ⟨b, List.mem_cons_of_mem a hb, hfb⟩
    · exact ⟨a, List.Mem.head l, ha⟩

theorem listSum_removeOne {f : α → K} (x : α) :
    ∀ {l : List α}, Nodup l → x ∈ l → listSum f l = f x + listSum f (removeOne x l)
  | [], _, hx => by cases hx
  | a :: l, Nodup.cons hna hnd, hx => by
    simp only [listSum, removeOne]
    by_cases hax : a = x
    · simp only [hax, ↓reduceIte]
    · simp only [hax, ↓reduceIte]
      have hxl : x ∈ l := by
        cases hx with
        | head => exact absurd rfl hax
        | tail _ h => exact h
      rw [listSum_removeOne x hnd hxl]
      simp only [listSum]
      rw [← r_add_assoc, r_add_comm (f a) (f x), r_add_assoc]

theorem listSum_eq_single {f : α → K} {a : α} {l : List α}
    (hnd : Nodup l) (ha : a ∈ l) (h0 : ∀ b ∈ l, b ≠ a → f b = 0) :
    listSum f l = f a := by
  rw [listSum_removeOne a hnd ha]
  have hz : listSum f (removeOne a l) = 0 := by
    apply listSum_zero
    intro b hb
    have ⟨hbl, hba⟩ := (mem_removeOne hnd).mp hb
    exact h0 b hbl hba
  rw [hz, r_add_zero]

theorem listSum_subset_eq {f : α → K} :
    ∀ {l₁ l₂ : List α}, Nodup l₁ → Nodup l₂ →
      (∀ a ∈ l₁, a ∈ l₂) → (∀ a ∈ l₂, a ∉ l₁ → f a = 0) →
      listSum f l₁ = listSum f l₂
  | [], l₂, _, _, _, h0 => by
    simp only [listSum]
    symm
    apply listSum_zero
    intro a ha
    exact h0 a ha (by intro h; cases h)
  | a :: t, l₂, Nodup.cons hna hnd₁, hnd₂, hsub, h0 => by
    have ha₂ : a ∈ l₂ := hsub a (List.Mem.head t)
    rw [listSum_removeOne a hnd₂ ha₂]
    simp only [listSum]
    apply congrArg (fun s => f a + s)
    apply listSum_subset_eq hnd₁ (nodup_removeOne a hnd₂)
    · intro b hb
      apply (mem_removeOne hnd₂).mpr
      refine ⟨hsub b (List.mem_cons_of_mem a hb), ?_⟩
      intro hba; subst hba; exact hna hb
    · intro b hb hbt
      have ⟨hbl₂, hba⟩ := (mem_removeOne hnd₂).mp hb
      apply h0 b hbl₂
      intro hbat
      cases hbat with
      | head => exact hba rfl
      | tail _ h => exact hbt h

theorem listSum_nodup_eq {f : α → K} {l₁ l₂ : List α}
    (hnd₁ : Nodup l₁) (hnd₂ : Nodup l₂)
    (hs₁ : ∀ a, f a ≠ 0 → a ∈ l₁) (hs₂ : ∀ a, f a ≠ 0 → a ∈ l₂) :
    listSum f l₁ = listSum f l₂ := by
  let u := dedup (l₁ ++ l₂)
  have hndu : Nodup u := nodup_dedup (l₁ ++ l₂)
  have h1 : listSum f l₁ = listSum f u := by
    apply listSum_subset_eq hnd₁ hndu
    · intro a ha; exact mem_dedup.mpr (List.mem_append_left l₂ ha)
    · intro a _ hnot
      by_cases hfa : f a = 0
      · exact hfa
      · exact absurd (hs₁ a hfa) hnot
  have h2 : listSum f l₂ = listSum f u := by
    apply listSum_subset_eq hnd₂ hndu
    · intro a ha; exact mem_dedup.mpr (List.mem_append_right l₁ ha)
    · intro a _ hnot
      by_cases hfa : f a = 0
      · exact hfa
      · exact absurd (hs₂ a hfa) hnot
  rw [h1, h2]

end ListSumLemmas

/-! ### Section 3: Arbitrary-Dimensional Evolution Algebras -/

structure EvoElem (I : Type u) (K : Type v) [CommRing K] where
  coeff : I → K
  finite_support : ∃ s : List I, ∀ i, coeff i ≠ 0 → i ∈ s

namespace EvoElem
variable {I : Type u} {K : Type v} [CommRing K]

theorem ext {x y : EvoElem I K} (h : ∀ i, x.coeff i = y.coeff i) : x = y := by
  cases x; cases y
  simp only [mk.injEq]
  exact funext h

def zero : EvoElem I K where
  coeff := fun _ => 0
  finite_support := ⟨[], fun _ h => absurd rfl h⟩

instance : OfNat (EvoElem I K) 0 := ⟨EvoElem.zero⟩

@[simp] theorem zero_coeff (i : I) : (0 : EvoElem I K).coeff i = 0 := rfl

def add (x y : EvoElem I K) : EvoElem I K where
  coeff := fun i => x.coeff i + y.coeff i
  finite_support := by
    rcases x.finite_support with ⟨sx, hsx⟩
    rcases y.finite_support with ⟨sy, hsy⟩
    refine ⟨sx ++ sy, fun i hi => ?_⟩
    by_cases hx : x.coeff i = 0
    · by_cases hy : y.coeff i = 0
      · rw [hx, hy, r_zero_add] at hi; exact absurd rfl hi
      · exact List.mem_append_right sx (hsy i hy)
    · exact List.mem_append_left sy (hsx i hx)

instance : Add (EvoElem I K) := ⟨EvoElem.add⟩

@[simp] theorem add_coeff (x y : EvoElem I K) (i : I) :
    (x + y).coeff i = x.coeff i + y.coeff i := rfl

def smul (c : K) (x : EvoElem I K) : EvoElem I K where
  coeff := fun i => c * x.coeff i
  finite_support := by
    rcases x.finite_support with ⟨sx, hsx⟩
    refine ⟨sx, fun i hi => hsx i ?_⟩
    intro hx; rw [hx, r_mul_zero] at hi; exact hi rfl

@[simp] theorem smul_coeff (c : K) (x : EvoElem I K) (i : I) :
    (smul c x).coeff i = c * x.coeff i := rfl

noncomputable def basis (i : I) : EvoElem I K where
  coeff := fun j => @ite K (j = i) (Classical.propDecidable _) 1 0
  finite_support := ⟨[i], fun j hj => by
    by_cases hji : j = i
    · subst hji; exact List.Mem.head []
    · simp [hji] at hj⟩

theorem basis_coeff_self (i : I) : (basis (K := K) i).coeff i = 1 := by
  simp [basis]

theorem basis_coeff_ne {i j : I} (h : j ≠ i) : (basis (K := K) i).coeff j = 0 := by
  simp [basis, h]

noncomputable def sumBasis : List I → EvoElem I K
  | [] => 0
  | i :: l => basis i + sumBasis l

theorem sumBasis_coeff_not_mem :
    ∀ {l : List I} {j : I}, j ∉ l → (sumBasis (K := K) l).coeff j = 0
  | [], _, _ => rfl
  | a :: t, j, hj => by
    simp only [sumBasis, add_coeff]
    have hja : j ≠ a := fun h => hj (h ▸ List.Mem.head t)
    rw [basis_coeff_ne hja, r_zero_add]
    exact sumBasis_coeff_not_mem (fun h => hj (List.mem_cons_of_mem a h))

theorem sumBasis_coeff_mem {l : List I} (hnd : Nodup l) {j : I} (hj : j ∈ l) :
    (sumBasis (K := K) l).coeff j = 1 := by
  induction l with
  | nil => cases hj
  | cons a t ih =>
    cases hnd with
    | cons hna hndt =>
      simp only [sumBasis, add_coeff]
      by_cases hja : j = a
      · subst hja
        rw [basis_coeff_self, sumBasis_coeff_not_mem hna, r_add_zero]
      · rw [basis_coeff_ne hja, r_zero_add]
        have hjt : j ∈ t := by
          cases hj with
          | head => exact absurd rfl hja
          | tail _ h => exact h
        exact ih hndt hjt

theorem sumBasis_support (l : List I) :
    ∀ i, (sumBasis (K := K) l).coeff i ≠ 0 → i ∈ l := by
  intro i hi
  by_cases him : i ∈ l
  · exact him
  · exact absurd (sumBasis_coeff_not_mem him) hi

end EvoElem

structure EvoAlg (I : Type u) (K : Type v) [CommRing K] where
  ω : I → I → K
  row_fin : ∀ i : I, ∃ s : List I, ∀ j : I, ω i j ≠ 0 → j ∈ s

namespace EvoAlg
variable {I : Type u} {K : Type v} [CommRing K]

noncomputable def mul (A : EvoAlg I K) (x y : EvoElem I K) : EvoElem I K where
  coeff := fun j =>
    listSum (fun i => x.coeff i * y.coeff i * A.ω i j)
      (dedup (Classical.choose x.finite_support))
  finite_support := by
    let sx := dedup (Classical.choose x.finite_support)
    let supp := sx.flatMap (fun i => Classical.choose (A.row_fin i))
    refine ⟨supp, fun j hj => ?_⟩
    rcases listSum_ne_zero hj with ⟨i, hi, hterm⟩
    have hwij : A.ω i j ≠ 0 := by
      intro h; rw [h, r_mul_zero] at hterm; exact hterm rfl
    have hjrow : j ∈ Classical.choose (A.row_fin i) :=
      Classical.choose_spec (A.row_fin i) j hwij
    exact List.mem_flatMap.mpr ⟨i, hi, hjrow⟩

theorem mul_coeff_eq_of_support_left (A : EvoAlg I K) (x y : EvoElem I K) (j : I)
    {s : List I} (hnd : Nodup s) (hs : ∀ i, x.coeff i ≠ 0 → i ∈ s) :
    (A.mul x y).coeff j = listSum (fun i => x.coeff i * y.coeff i * A.ω i j) s := by
  simp only [mul]
  apply listSum_nodup_eq (nodup_dedup _) hnd
  · intro i hi
    apply mem_dedup.mpr
    apply Classical.choose_spec x.finite_support
    intro hx; rw [hx, r_zero_mul, r_zero_mul] at hi; exact hi rfl
  · intro i hi
    apply hs
    intro hx; rw [hx, r_zero_mul, r_zero_mul] at hi; exact hi rfl

theorem mul_coeff_eq_of_support_right (A : EvoAlg I K) (x y : EvoElem I K) (j : I)
    {s : List I} (hnd : Nodup s) (hs : ∀ i, y.coeff i ≠ 0 → i ∈ s) :
    (A.mul x y).coeff j = listSum (fun i => x.coeff i * y.coeff i * A.ω i j) s := by
  simp only [mul]
  apply listSum_nodup_eq (nodup_dedup _) hnd
  · intro i hi
    apply mem_dedup.mpr
    apply Classical.choose_spec x.finite_support
    intro hx; rw [hx, r_zero_mul, r_zero_mul] at hi; exact hi rfl
  · intro i hi
    apply hs
    intro hy; rw [hy, r_mul_zero, r_zero_mul] at hi; exact hi rfl

theorem mul_comm (A : EvoAlg I K) (x y : EvoElem I K) : A.mul x y = A.mul y x := by
  apply EvoElem.ext
  intro j
  let s := dedup (Classical.choose x.finite_support)
  have hnd : Nodup s := nodup_dedup _
  have hs : ∀ i, x.coeff i ≠ 0 → i ∈ s :=
    fun i hi => mem_dedup.mpr (Classical.choose_spec x.finite_support i hi)
  rw [A.mul_coeff_eq_of_support_left x y j hnd hs]
  rw [A.mul_coeff_eq_of_support_right y x j hnd hs]
  apply listSum_congr
  intro i _
  rw [r_mul_comm (x.coeff i) (y.coeff i)]

theorem mul_zero (A : EvoAlg I K) (x : EvoElem I K) : A.mul x 0 = 0 := by
  apply EvoElem.ext
  intro j
  rw [A.mul_coeff_eq_of_support_right x 0 j Nodup.nil (fun _ h => absurd rfl h)]
  rfl

theorem zero_mul (A : EvoAlg I K) (x : EvoElem I K) : A.mul 0 x = 0 := by
  rw [A.mul_comm, A.mul_zero]

theorem mul_basis_ne (A : EvoAlg I K) {i j : I} (h : i ≠ j) :
    A.mul (EvoElem.basis i) (EvoElem.basis j) = 0 := by
  apply EvoElem.ext
  intro k
  have hnd : Nodup [i] := Nodup.cons (by intro hm; cases hm) Nodup.nil
  have hs : ∀ t, (EvoElem.basis (K := K) i).coeff t ≠ 0 → t ∈ [i] := by
    intro t ht
    by_cases hti : t = i
    · subst hti; exact List.Mem.head []
    · exact absurd (EvoElem.basis_coeff_ne hti) ht
  rw [A.mul_coeff_eq_of_support_left _ _ k hnd hs]
  simp only [listSum, EvoElem.basis_coeff_self, EvoElem.basis_coeff_ne h,
             r_mul_zero, r_zero_mul, r_zero_add]
  rfl

theorem mul_basis_self_coeff (A : EvoAlg I K) (i j : I) :
    (A.mul (EvoElem.basis i) (EvoElem.basis i)).coeff j = A.ω i j := by
  have hnd : Nodup [i] := Nodup.cons (by intro hm; cases hm) Nodup.nil
  have hs : ∀ t, (EvoElem.basis (K := K) i).coeff t ≠ 0 → t ∈ [i] := by
    intro t ht
    by_cases hti : t = i
    · subst hti; exact List.Mem.head []
    · exact absurd (EvoElem.basis_coeff_ne hti) ht
  rw [A.mul_coeff_eq_of_support_left _ _ j hnd hs]
  simp only [listSum, EvoElem.basis_coeff_self, r_one_mul, r_add_zero]

theorem mul_coeff_ne_zero (A : EvoAlg I K) {x y : EvoElem I K} {j : I}
    (h : (A.mul x y).coeff j ≠ 0) :
    ∃ i : I, x.coeff i ≠ 0 ∧ y.coeff i ≠ 0 ∧ A.ω i j ≠ 0 := by
  simp only [mul] at h
  rcases listSum_ne_zero h with ⟨i, _, hterm⟩
  refine ⟨i, ?_, ?_, ?_⟩
  · intro hx; rw [hx, r_zero_mul, r_zero_mul] at hterm; exact hterm rfl
  · intro hy; rw [hy, r_mul_zero, r_zero_mul] at hterm; exact hterm rfl
  · intro hw; rw [hw, r_mul_zero] at hterm; exact hterm rfl

/-! ### Section 4: Associated Directed Graph, Walks, Cycles, and Powers -/

def edge (A : EvoAlg I K) (i j : I) : Prop := A.ω i j ≠ 0

inductive Walk (A : EvoAlg I K) : I → I → Nat → Prop where
  | nil (v : I) : Walk A v v 0
  | cons {u v w : I} {n : Nat} : A.edge u v → Walk A v w n → Walk A u w (n + 1)

theorem Walk.snoc {A : EvoAlg I K} {u v w : I} {n : Nat}
    (hw : A.Walk u v n) (he : A.edge v w) : A.Walk u w (n + 1) := by
  induction hw with
  | nil _ => exact Walk.cons he (Walk.nil w)
  | cons h1 _ ih => exact Walk.cons h1 (ih he)

theorem Walk.append {A : EvoAlg I K} {u v w : I} {m n : Nat}
    (h1 : A.Walk u v m) (h2 : A.Walk v w n) : A.Walk u w (m + n) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons he _ ih =>
    have hstep := Walk.cons he (ih h2)
    rwa [Nat.succ_add]

def HasCycle (A : EvoAlg I K) : Prop :=
  ∃ v : I, ∃ n : Nat, 0 < n ∧ A.Walk v v n

def HasWalkOfLen (A : EvoAlg I K) (n : Nat) : Prop :=
  ∃ u v : I, A.Walk u v n

/-- A walk of length `n` represented explicitly as a vertex sequence `Fin (n + 1) → I`. -/
structure WalkSeq (A : EvoAlg I K) (n : Nat) where
  vert : Fin (n + 1) → I
  step : ∀ t : Fin n, A.edge (vert ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩)
                             (vert ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩)

theorem Walk.toSeq {A : EvoAlg I K} {u v : I} {n : Nat} (hw : A.Walk u v n) :
    ∃ ws : A.WalkSeq n,
      ws.vert ⟨0, Nat.zero_lt_succ n⟩ = u ∧
      ws.vert ⟨n, Nat.lt_succ_self n⟩ = v := by
  induction hw with
  | nil x =>
    refine ⟨⟨fun _ => x, fun t => absurd t.isLt (Nat.not_lt_zero _)⟩, rfl, rfl⟩
  | @cons a b c m hab _ ih =>
    rcases ih with ⟨ws, h0, hm⟩
    let vert' : Fin (m + 2) → I := fun t =>
      if h : t.val = 0 then a else ws.vert ⟨t.val - 1, by omega⟩
    refine ⟨⟨vert', ?_⟩, rfl, ?_⟩
    · intro t
      by_cases ht : t.val = 0
      · simp only [vert', ht, ↓reduceDIte]
        have hsub : (⟨0 + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := rfl
        rw [hsub, h0]
        exact hab
      · have hne : t.val + 1 ≠ 0 := Nat.succ_ne_zero _
        simp only [vert', ht, hne, ↓reduceDIte]
        have hk : t.val - 1 < m := by omega
        have h1 : (⟨t.val - 1, by omega⟩ : Fin (m + 1)) = ⟨(t.val - 1), Nat.lt_succ_of_lt hk⟩ := rfl
        have h2 : (⟨t.val + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨(t.val - 1) + 1, Nat.succ_lt_succ hk⟩ :=
          Fin.ext (by simp; omega)
        rw [h1, h2]
        exact ws.step ⟨t.val - 1, hk⟩
    · simp only [vert', Nat.succ_ne_zero, ↓reduceDIte]
      have hsub : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (by simp)
      rw [hsub]
      exact hm

theorem WalkSeq.subwalk {A : EvoAlg I K} {n : Nat} (ws : A.WalkSeq n)
    (a b : Nat) (hab : a ≤ b) (hb : b ≤ n) :
    A.Walk (ws.vert ⟨a, Nat.lt_succ_of_le (Nat.le_trans hab hb)⟩)
           (ws.vert ⟨b, Nat.lt_succ_of_le hb⟩) (b - a) := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    subst ha
    exact Walk.nil _
  | succ b' ih =>
    by_cases h : a = b' + 1
    · subst h
      rw [Nat.sub_self]
      exact Walk.nil _
    · have hab' : a ≤ b' := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hab h)
      have hb' : b' < n := Nat.lt_of_succ_le hb
      have hsub : b' + 1 - a = (b' - a) + 1 := Nat.succ_sub hab'
      rw [hsub]
      exact Walk.snoc (ih hab' (Nat.le_of_lt hb')) (ws.step ⟨b', hb'⟩)

/-- Principal powers: `ppow A x 1 = x`, `ppow A x (k + 1) = (ppow A x k) * x`. -/
noncomputable def ppow (A : EvoAlg I K) (x : EvoElem I K) : Nat → EvoElem I K
  | 0 => 0
  | 1 => x
  | k + 2 => A.mul (ppow A x (k + 1)) x

theorem ppow_one (A : EvoAlg I K) (x : EvoElem I K) : A.ppow x 1 = x := rfl

theorem ppow_succ (A : EvoAlg I K) (x : EvoElem I K) {k : Nat} (hk : 1 ≤ k) :
    A.ppow x (k + 1) = A.mul (A.ppow x k) x := by
  cases k with
  | zero => cases hk
  | succ k' => rfl

def IsNil (A : EvoAlg I K) : Prop :=
  ∀ x : EvoElem I K, ∃ m : Nat, 1 ≤ m ∧ A.ppow x m = 0

def IsNilOfIndex (A : EvoAlg I K) (m : Nat) : Prop :=
  ∀ x : EvoElem I K, A.ppow x m = 0

/-- Membership in the `k`-th right (principal) power `A^{\langle k \rangle}`. -/
inductive InRightPow (A : EvoAlg I K) : Nat → EvoElem I K → Prop where
  | base (x : EvoElem I K) : InRightPow A 1 x
  | zero (k : Nat) : InRightPow A k 0
  | add {k : Nat} {x y : EvoElem I K} :
      InRightPow A k x → InRightPow A k y → InRightPow A k (x + y)
  | smul {k : Nat} (c : K) {x : EvoElem I K} :
      InRightPow A k x → InRightPow A k (EvoElem.smul c x)
  | step {k : Nat} {x y : EvoElem I K} :
      1 ≤ k → InRightPow A k x → InRightPow A (k + 1) (A.mul x y)

def IsRightNilpotentOfIndex (A : EvoAlg I K) (m : Nat) : Prop :=
  ∀ x : EvoElem I K, A.InRightPow m x → x = 0

/-- Membership in the `k`-th full (lower) power `A^k = \sum_{a+b=k} A^a A^b`. -/
inductive InFullPow (A : EvoAlg I K) : Nat → EvoElem I K → Prop where
  | base (x : EvoElem I K) : InFullPow A 1 x
  | zero (k : Nat) : InFullPow A k 0
  | add {k : Nat} {x y : EvoElem I K} :
      InFullPow A k x → InFullPow A k y → InFullPow A k (x + y)
  | smul {k : Nat} (c : K) {x : EvoElem I K} :
      InFullPow A k x → InFullPow A k (EvoElem.smul c x)
  | mul {a b : Nat} {x y : EvoElem I K} :
      1 ≤ a → 1 ≤ b → InFullPow A a x → InFullPow A b y →
      InFullPow A (a + b) (A.mul x y)

def IsNilpotentOfIndex (A : EvoAlg I K) (m : Nat) : Prop :=
  ∀ x : EvoElem I K, A.InFullPow m x → x = 0

def IsNilpotent (A : EvoAlg I K) : Prop :=
  ∃ m : Nat, 1 ≤ m ∧ A.IsNilpotentOfIndex m

theorem ppow_mem_rightPow (A : EvoAlg I K) (x : EvoElem I K) :
    ∀ {k : Nat}, 1 ≤ k → A.InRightPow k (A.ppow x k)
  | 0, hk => absurd hk (by decide)
  | 1, _ => InRightPow.base x
  | k + 2, _ => by
    rw [ppow_succ A x (Nat.succ_le_succ (Nat.zero_le k))]
    exact InRightPow.step (Nat.succ_le_succ (Nat.zero_le k))
      (ppow_mem_rightPow A x (Nat.succ_le_succ (Nat.zero_le k)))

theorem rightPow_subset_fullPow (A : EvoAlg I K) {k : Nat} {x : EvoElem I K}
    (h : A.InRightPow k x) : A.InFullPow k x := by
  induction h with
  | base x => exact InFullPow.base x
  | zero k => exact InFullPow.zero k
  | add _ _ ih1 ih2 => exact InFullPow.add ih1 ih2
  | smul c _ ih => exact InFullPow.smul c ih
  | step hk _ ih => exact InFullPow.mul hk (Nat.le_refl 1) ih (InFullPow.base _)

/-! ### Section 5: Theorem 1 — Combinatorial Characterization of Nil Evolution Algebras -/

/-- Pigeonhole principle on lists: any map `Fin n → α` landing in a list of length `< n`
    repeats a value. -/
theorem pigeonhole_list {α : Type u} :
    ∀ (s : List α) {n : Nat} (f : Fin n → α),
      (∀ t : Fin n, f t ∈ s) → s.length < n →
      ∃ a b : Fin n, a.val < b.val ∧ f a = f b
  | [], n, f, hf, hlt => by
    have h0 : 0 < n := hlt
    exact absurd (hf ⟨0, h0⟩) (by intro h; cases h)
  | x :: t, n, f, hf, hlt => by
    by_cases htwo : ∃ a b : Fin n, a.val < b.val ∧ f a = x ∧ f b = x
    · rcases htwo with ⟨a, b, hab, ha, hb⟩
      exact ⟨a, b, hab, ha.trans hb.symm⟩
    · by_cases hone : ∃ c : Fin n, f c = x
      · rcases hone with ⟨c, hc⟩
        cases n with
        | zero => exact absurd hlt (Nat.not_lt_zero _)
        | succ m =>
          let emb : Fin m → Fin (m + 1) := fun i =>
            if h : i.val < c.val then ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
            else ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
          have hemb_ne : ∀ i : Fin m, emb i ≠ c := by
            intro i h
            simp only [emb] at h
            by_cases hi : i.val < c.val
            · simp only [hi, ↓reduceDIte] at h
              have hv : i.val = c.val := congrArg Fin.val h
              exact Nat.ne_of_lt hi hv
            · simp only [hi, ↓reduceDIte] at h
              have hv : i.val + 1 = c.val := congrArg Fin.val h
              have hge : c.val ≤ i.val := Nat.le_of_not_lt hi
              omega
          have hemb_lt : ∀ i j : Fin m, i.val < j.val → (emb i).val < (emb j).val := by
            intro i j hij
            simp only [emb]
            by_cases hi : i.val < c.val <;> by_cases hj : j.val < c.val
            · simp only [hi, hj, ↓reduceDIte]; exact hij
            · simp only [hi, hj, ↓reduceDIte]; omega
            · simp only [hi, hj, ↓reduceDIte]; omega
            · simp only [hi, hj, ↓reduceDIte]; omega
          have hft : ∀ i : Fin m, f (emb i) ∈ t := by
            intro i
            cases hf (emb i) with
            | head =>
              exfalso
              have hne : (emb i).val ≠ c.val := fun hv => hemb_ne i (Fin.ext hv)
              by_cases hlt' : (emb i).val < c.val
              · exact htwo ⟨emb i, c, hlt', rfl, hc⟩
              · have hgt' : c.val < (emb i).val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt') (Ne.symm hne)
                exact htwo ⟨c, emb i, hgt', hc, rfl⟩
            | tail _ hm => exact hm
          have hlt' : t.length < m := by
            simp only [List.length] at hlt
            omega
          rcases pigeonhole_list t (fun i => f (emb i)) hft hlt' with ⟨a, b, hab, hfab⟩
          exact ⟨emb a, emb b, hemb_lt a b hab, hfab⟩
      · have hft : ∀ i : Fin n, f i ∈ t := by
          intro i
          cases hf i with
          | head => exact absurd ⟨i, rfl⟩ hone
          | tail _ hm => exact hm
        have hlt' : t.length < n := by
          simp only [List.length] at hlt
          omega
        exact pigeonhole_list t f hft hlt'

/-- Every nonzero coordinate of `x^k` witnesses a directed walk of length `k - 1`
    whose first `k - 1` vertices lie in any support list of `x`. -/
theorem ppow_coeff_ne_zero_walk (A : EvoAlg I K) (x : EvoElem I K) (s : List I)
    (hs : ∀ i, x.coeff i ≠ 0 → i ∈ s) :
    ∀ (k : Nat) (j : I), (A.ppow x (k + 1)).coeff j ≠ 0 →
      ∃ ws : A.WalkSeq k,
        ws.vert ⟨k, Nat.lt_succ_self k⟩ = j ∧
        ∀ t : Fin k, ws.vert ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩ ∈ s
  | 0, j, _ =>
    ⟨⟨fun _ => j, fun t => absurd t.isLt (Nat.not_lt_zero _)⟩, rfl,
     fun t => absurd t.isLt (Nat.not_lt_zero _)⟩
  | k + 1, j, hj => by
    rw [ppow_succ A x (Nat.succ_le_succ (Nat.zero_le k))] at hj
    rcases A.mul_coeff_ne_zero hj with ⟨i, hpi, hxi, hwij⟩
    rcases ppow_coeff_ne_zero_walk A x s hs k i hpi with ⟨ws, hlast, hmem⟩
    let vert' : Fin (k + 2) → I := fun t =>
      if h : t.val < k + 1 then ws.vert ⟨t.val, h⟩ else j
    refine ⟨⟨vert', ?_⟩, ?_, ?_⟩
    · intro t
      by_cases htk : t.val < k
      · have h1 : t.val < k + 1 := Nat.lt_succ_of_lt htk
        have h2 : t.val + 1 < k + 1 := Nat.succ_lt_succ htk
        simp only [vert', h1, h2, ↓reduceDIte]
        exact ws.step ⟨t.val, htk⟩
      · have hteq : t.val = k := by omega
        have h1 : t.val < k + 1 := t.isLt
        have h2 : ¬ (t.val + 1 < k + 1) := by omega
        simp only [vert', h1, h2, ↓reduceDIte]
        have hveq : ws.vert ⟨t.val, h1⟩ = i := by
          have : (⟨t.val, h1⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hteq
          rw [this, hlast]
        rw [hveq]
        exact hwij
    · simp only [vert', Nat.lt_irrefl (k + 1), ↓reduceDIte]
    · intro t
      have h1 : t.val < k + 1 := t.isLt
      simp only [vert', h1, ↓reduceDIte]
      by_cases htk : t.val < k
      · exact hmem ⟨t.val, htk⟩
      · have hteq : t.val = k := by omega
        have : (⟨t.val, h1⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hteq
        rw [this, hlast]
        exact hs i hxi

/-- Quantitative acyclicity-to-nil bound: if `Γ(A, B)` has no oriented cycles and `x` is
    supported on a list `s`, then `x ^ (s.length + 2) = 0`. -/
theorem acyclic_ppow_support_bound (A : EvoAlg I K) (hacyc : ¬ A.HasCycle)
    (x : EvoElem I K) (s : List I) (hs : ∀ i, x.coeff i ≠ 0 → i ∈ s) :
    A.ppow x (s.length + 2) = 0 := by
  apply EvoElem.ext
  intro j
  rw [EvoElem.zero_coeff]
  by_cases hj : (A.ppow x (s.length + 2)).coeff j = 0
  · exact hj
  · exfalso
    rcases ppow_coeff_ne_zero_walk A x s hs (s.length + 1) j hj with ⟨ws, _, hmem⟩
    let f : Fin (s.length + 1) → I := fun t => ws.vert ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
    rcases pigeonhole_list s f hmem (Nat.lt_succ_self s.length) with ⟨a, b, hab, hfab⟩
    have hwalk := ws.subwalk a.val b.val (Nat.le_of_lt hab) (Nat.le_of_lt b.isLt)
    have hveq : ws.vert ⟨a.val, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt hab) (Nat.le_of_lt b.isLt))⟩ =
                ws.vert ⟨b.val, Nat.lt_succ_of_le (Nat.le_of_lt b.isLt)⟩ := hfab
    rw [hveq] at hwalk
    exact hacyc ⟨_, b.val - a.val, Nat.sub_pos_of_lt hab, hwalk⟩

theorem acyclic_implies_nil (A : EvoAlg I K) (hacyc : ¬ A.HasCycle) : A.IsNil := by
  intro x
  rcases x.finite_support with ⟨s, hs⟩
  exact ⟨s.length + 2, by omega, acyclic_ppow_support_bound A hacyc x s hs⟩

/-- Well-ordering principle on `Nat`: any nonempty predicate has a minimum. -/
theorem nat_exists_min {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  rcases h with ⟨n, hn⟩
  suffices ∀ bound, ∀ m ≤ bound, P m → ∃ r, P r ∧ ∀ k < r, ¬ P k by
    exact this n n (Nat.le_refl n) hn
  intro bound
  induction bound with
  | zero =>
    intro m hm hpm
    have h0 : m = 0 := Nat.eq_zero_of_le_zero hm
    subst h0
    exact ⟨0, hpm, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ b ih =>
    intro m hm hpm
    by_cases hlt : ∃ k ≤ b, P k
    · rcases hlt with ⟨k, hkb, hpk⟩
      exact ih k hkb hpk
    · refine ⟨m, hpm, fun k hk => ?_⟩
      have hkb : k ≤ b := by omega
      intro hpk
      exact hlt ⟨k, hkb, hpk⟩

/-- Helper: `List.ofFn` from `Fin r → I`. -/
def finList {α : Type u} : ∀ {r : Nat}, (Fin r → α) → List α
  | 0, _ => []
  | r + 1, f => f ⟨0, Nat.zero_lt_succ r⟩ :: finList (fun i : Fin r => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem mem_finList {α : Type u} :
    ∀ {r : Nat} (f : Fin r → α) (x : α), x ∈ finList f ↔ ∃ t : Fin r, f t = x
  | 0, _, _ => by
    constructor
    · intro h; cases h
    · rintro ⟨t, _⟩; exact absurd t.isLt (Nat.not_lt_zero _)
  | r + 1, f, x => by
    simp only [finList]
    constructor
    · intro h
      cases h with
      | head => exact ⟨⟨0, Nat.zero_lt_succ r⟩, rfl⟩
      | tail _ ht =>
        rcases (mem_finList _ _).mp ht with ⟨i, hi⟩
        exact ⟨⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩, hi⟩
    · rintro ⟨t, rfl⟩
      cases ht : t.val with
      | zero =>
        have : t = ⟨0, Nat.zero_lt_succ r⟩ := Fin.ext ht
        rw [this]; exact List.Mem.head _
      | succ k =>
        apply List.mem_cons_of_mem
        apply (mem_finList _ _).mpr
        have hk : k < r := by omega
        refine ⟨⟨k, hk⟩, ?_⟩
        congr 1
        exact Fin.ext (by simp [ht])

theorem nodup_finList {α : Type u} :
    ∀ {r : Nat} (f : Fin r → α), (∀ a b : Fin r, f a = f b → a = b) → Nodup (finList f)
  | 0, _, _ => Nodup.nil
  | r + 1, f, hinj => by
    simp only [finList]
    apply Nodup.cons
    · intro hm
      rcases (mem_finList _ _).mp hm with ⟨i, hi⟩
      have heq := hinj ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ ⟨0, Nat.zero_lt_succ r⟩ hi
      have hv : i.val + 1 = 0 := congrArg Fin.val heq
      exact Nat.succ_ne_zero i.val hv
    · apply nodup_finList
      intro a b hab
      have heq := hinj ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩ ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩ hab
      have hv : a.val + 1 = b.val + 1 := congrArg Fin.val heq
      exact Fin.ext (Nat.succ.inj hv)

/-- Direction 2 of Theorem 1: If `Γ(A, B)` contains an oriented cycle, then `A` is not nil
    (constructed explicitly via the sum of basis vectors along a shortest cycle). -/
theorem cycle_implies_not_nil {K : Type v} [IntegralDomain K] (A : EvoAlg I K)
    (hcyc : A.HasCycle) : ¬ A.IsNil := by
  intro hnil
  have hex : ∃ r : Nat, 0 < r ∧ ∃ v : I, A.Walk v v r := by
    rcases hcyc with ⟨v, r, hr, hw⟩
    exact ⟨r, hr, v, hw⟩
  rcases nat_exists_min hex with ⟨r, ⟨hrpos, v0, hw0⟩, hmin⟩
  rcases hw0.toSeq with ⟨ws, hws0, hwsr⟩
  let g : Fin r → I := fun t => ws.vert ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
  -- (a) `g` is injective by minimality of `r`.
  have hginj : ∀ a b : Fin r, g a = g b → a = b := by
    intro a b hab
    by_cases hne : a.val = b.val
    · exact Fin.ext hne
    · exfalso
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hsw := ws.subwalk a.val b.val (Nat.le_of_lt hlt) (Nat.le_of_lt b.isLt)
        have hveq : ws.vert ⟨a.val, _⟩ = ws.vert ⟨b.val, _⟩ := hab
        rw [hveq] at hsw
        exact hmin (b.val - a.val) (by omega) ⟨by omega, _, hsw⟩
      · have hsw := ws.subwalk b.val a.val (Nat.le_of_lt hgt) (Nat.le_of_lt a.isLt)
        have hveq : ws.vert ⟨b.val, _⟩ = ws.vert ⟨a.val, _⟩ := hab.symm
        rw [hveq] at hsw
        exact hmin (a.val - b.val) (by omega) ⟨by omega, _, hsw⟩
  -- Helper: cycle edge from `t` to `(t + 1) % r`.
  have hcyc_edge : ∀ t : Fin r, A.edge (g t) (g ⟨(t.val + 1) % r, Nat.mod_lt _ hrpos⟩) := by
    intro t
    have hstep := ws.step t
    by_cases hlast : t.val + 1 < r
    · have hmod : (t.val + 1) % r = t.val + 1 := Nat.mod_eq_of_lt hlast
      simpa [g, hmod] using hstep
    · have hteq : t.val + 1 = r := by omega
      have hmod : (t.val + 1) % r = 0 := by rw [hteq, Nat.mod_self]
      have hv1 : ws.vert ⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ = ws.vert ⟨0, Nat.zero_lt_succ r⟩ := by
        have : (⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hteq
        rw [this, hwsr, hws0]
      simpa [g, hmod, hv1] using hstep
  -- (b) Chordlessness: the only edge among `g` vertices is `a → (a + 1) % r`.
  have hchord : ∀ a b : Fin r, A.edge (g a) (g b) → b.val = (a.val + 1) % r := by
    intro a b hab
    by_cases heq : b.val = (a.val + 1) % r
    · exact heq
    · exfalso
      by_cases hba : b.val ≤ a.val
      · -- Edge `g a → g b` plus walk `g b → ... → g a` gives a cycle of length `1 + (a - b) < r`?
        -- Wait: if `b = 0` and `a = r - 1`, then `b = (a + 1) % r`, already excluded!
        have hlen : (a.val - b.val) + 1 < r := by
          by_cases hfull : b.val = 0 ∧ a.val + 1 = r
          · rcases hfull with ⟨hb0, har⟩
            exfalso; apply heq; rw [hb0, har, Nat.mod_self]
          · omega
        have hsw := ws.subwalk b.val a.val hba (Nat.le_of_lt a.isLt)
        have hwalk : A.Walk (g b) (g b) ((a.val - b.val) + 1) := Walk.snoc hsw hab
        exact hmin ((a.val - b.val) + 1) hlen ⟨Nat.succ_pos _, g b, hwalk⟩
      · -- Here `a.val < b.val`, and since `b.val ≠ (a.val + 1) % r = a.val + 1`, we have `a.val + 2 ≤ b.val`.
        have hlt2 : a.val + 2 ≤ b.val := by
          have hmod : (a.val + 1) % r = a.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at heq
          omega
        -- Walk: `g a → g b → ... → g r (= g 0) → ... → g a` of length `1 + (r - b) + a < r`.
        have h1 : A.Walk (g b) (ws.vert ⟨r, Nat.lt_succ_self r⟩) (r - b.val) :=
          ws.subwalk b.val r (Nat.le_of_lt b.isLt) (Nat.le_refl r)
        have h2 : A.Walk (ws.vert ⟨0, Nat.zero_lt_succ r⟩) (g a) a.val := by
          have := ws.subwalk 0 a.val (Nat.zero_le a.val) (Nat.le_of_lt a.isLt)
          simpa using this
        rw [hwsr, ← hws0] at h1
        have h12 : A.Walk (g b) (g a) ((r - b.val) + a.val) := Walk.append h1 h2
        have hcyc' : A.Walk (g a) (g a) (((r - b.val) + a.val) + 1) := Walk.cons hab h12
        exact hmin (((r - b.val) + a.val) + 1) (by omega) ⟨Nat.succ_pos _, g a, hcyc'⟩
  -- Define the witness `x = ∑_{t : Fin r} e_{g t}`.
  let L := finList g
  have hndL : Nodup L := nodup_finList g hginj
  let x : EvoElem I K := EvoElem.sumBasis L
  -- Prove by induction on `k` that `(A.ppow x (k + 1)).coeff (g t) ≠ 0` for all `t : Fin r`.
  have hnonzero : ∀ (k : Nat) (t : Fin r), (A.ppow x (k + 1)).coeff (g t) ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro t
      rw [ppow_one, EvoElem.sumBasis_coeff_mem hndL ((mem_finList g (g t)).mpr ⟨t, rfl⟩)]
      exact IntegralDomain.one_ne_zero
    | succ k ih =>
      intro t
      rw [ppow_succ A x (Nat.succ_le_succ (Nat.zero_le k))]
      rw [A.mul_coeff_eq_of_support_right _ x (g t) hndL (EvoElem.sumBasis_support L)]
      -- Only the unique predecessor `p` of `t` on the cycle can contribute.
      let p : Fin r := ⟨(t.val + r - 1) % r, Nat.mod_lt _ hrpos⟩
      have hp_succ : (p.val + 1) % r = t.val := by
        simp only [p]
        by_cases ht0 : t.val = 0
        · rw [ht0]
          have h1 : (0 + r - 1) % r = r - 1 := by
            rw [Nat.zero_add]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : r - 1 + 1 = r := by omega
          rw [h2, Nat.mod_self]
        · have h1 : (t.val + r - 1) % r = t.val - 1 := by
            have : t.val + r - 1 = (t.val - 1) + r := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : t.val - 1 + 1 = t.val := by omega
          rw [h2, Nat.mod_eq_of_lt t.isLt]
      have hp_mem : g p ∈ L := (mem_finList g (g p)).mpr ⟨p, rfl⟩
      rw [listSum_eq_single hndL hp_mem]
      · rw [EvoElem.sumBasis_coeff_mem hndL hp_mem, r_mul_one]
        have hedge : A.ω (g p) (g t) ≠ 0 := by
          have := hcyc_edge p
          have heq : (⟨(p.val + 1) % r, Nat.mod_lt _ hrpos⟩ : Fin r) = t := Fin.ext hp_succ
          rw [heq] at this
          exact this
        exact id_mul_ne_zero (ih p) hedge
      · intro b hbL hbp
        rcases (mem_finList g b).mp hbL with ⟨q, rfl⟩
        by_cases hqw : A.ω (g q) (g t) = 0
        · rw [hqw, r_mul_zero]
        · exfalso
          have hqt : t.val = (q.val + 1) % r := hchord q t hqw
          have hqp : q = p := by
            apply Fin.ext
            simp only [p]
            by_cases hql : q.val + 1 < r
            · rw [Nat.mod_eq_of_lt hql] at hqt
              rw [hqt]
              have : q.val + 1 + r - 1 = q.val + r := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt q.isLt]
            · have hqeq : q.val + 1 = r := by omega
              rw [hqeq, Nat.mod_self] at hqt
              rw [hqt]
              have : 0 + r - 1 = q.val := by omega
              rw [this, Nat.mod_eq_of_lt q.isLt]
          exact hbp (congrArg g hqp)
  -- Contradiction with `hnil x`.
  rcases hnil x with ⟨m, hm1, hxm⟩
  cases m with
  | zero => exact absurd hm1 (by decide)
  | succ k =>
    have h0 : (A.ppow x (k + 1)).coeff (g ⟨0, hrpos⟩) = 0 := by
      rw [hxm, EvoElem.zero_coeff]
    exact hnonzero k ⟨0, hrpos⟩ h0

/-- **Theorem 1 (Complete Resolution of Question 15, Part 1 — Integral Domains):**
    An evolution algebra of arbitrary dimension over any integral domain is nil
    (with respect to principal powers) if and only if its associated directed graph
    contains no oriented cycles. -/
theorem nil_iff_acyclic {K : Type v} [IntegralDomain K] (A : EvoAlg I K) :
    A.IsNil ↔ ¬ A.HasCycle :=
  ⟨fun hnil hcyc => cycle_implies_not_nil A hcyc hnil, acyclic_implies_nil A⟩

/-- **Corollary (Question 15, Part 1 — Arbitrary Fields):** -/
theorem nil_iff_acyclic_field {K : Type v} [Field K] (A : EvoAlg I K) :
    A.IsNil ↔ ¬ A.HasCycle :=
  nil_iff_acyclic A

/-! ### Section 6: Theorem 2 — Bounded-Index Nil, Right Nilpotency, and Full Nilpotency -/

/-- If `A` is nil of bounded principal index `m ≥ 1`, then `Γ(A, B)` has no directed walk
    of length `m - 1`. -/
theorem nilOfIndex_implies_no_walk {K : Type v} [IntegralDomain K] (A : EvoAlg I K)
    {m : Nat} (hm : 1 ≤ m) (hidx : A.IsNilOfIndex m) : ¬ A.HasWalkOfLen (m - 1) := by
  have hnil : A.IsNil := fun x => ⟨m, hm, hidx x⟩
  have hacyc : ¬ A.HasCycle := (nil_iff_acyclic A).mp hnil
  intro ⟨u, v, hw⟩
  cases m with
  | zero => exact absurd hm (by decide)
  | succ n =>
    simp only [Nat.succ_sub_one] at hw
    cases n with
    | zero =>
      -- `m = 1`, `u : I` exists, yet `ppow (basis u) 1 = basis u ≠ 0`.
      have h0 : (A.ppow (EvoElem.basis u) 1).coeff u = 0 := by
        rw [hidx (EvoElem.basis u), EvoElem.zero_coeff]
      rw [ppow_one, EvoElem.basis_coeff_self] at h0
      exact IntegralDomain.one_ne_zero h0
    | succ d =>
      -- `m = d + 2`, walk `u → ... → v` of length `d + 1`.
      rcases hw.toSeq with ⟨ws, _, _⟩
      -- By acyclicity, `ws.vert` is injective and has no backward or loop edges.
      have hvinj : ∀ a b : Fin (d + 2), ws.vert a = ws.vert b → a = b := by
        intro a b hab
        by_cases hne : a.val = b.val
        · exact Fin.ext hne
        · exfalso
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have hsw := ws.subwalk a.val b.val (Nat.le_of_lt hlt) (Nat.le_of_lt_succ b.isLt)
            have hveq : ws.vert ⟨a.val, _⟩ = ws.vert ⟨b.val, _⟩ := hab
            rw [hveq] at hsw
            exact hacyc ⟨_, b.val - a.val, Nat.sub_pos_of_lt hlt, hsw⟩
          · have hsw := ws.subwalk b.val a.val (Nat.le_of_lt hgt) (Nat.le_of_lt_succ a.isLt)
            have hveq : ws.vert ⟨b.val, _⟩ = ws.vert ⟨a.val, _⟩ := hab.symm
            rw [hveq] at hsw
            exact hacyc ⟨_, a.val - b.val, Nat.sub_pos_of_lt hgt, hsw⟩
      have hnoback : ∀ a b : Fin (d + 2), b.val ≤ a.val → A.ω (ws.vert a) (ws.vert b) = 0 := by
        intro a b hba
        by_cases hw0 : A.ω (ws.vert a) (ws.vert b) = 0
        · exact hw0
        · exfalso
          have hsw := ws.subwalk b.val a.val hba (Nat.le_of_lt_succ a.isLt)
          have hcyc' : A.Walk (ws.vert b) (ws.vert b) ((a.val - b.val) + 1) :=
            Walk.snoc hsw hw0
          exact hacyc ⟨ws.vert b, (a.val - b.val) + 1, Nat.succ_pos _, hcyc'⟩
      -- Define `x = ∑_{t : Fin (d + 1)} e_{ws.vert t}`.
      let g : Fin (d + 1) → I := fun t => ws.vert ⟨t.val, Nat.lt_succ_of_lt t.isLt⟩
      have hginj : ∀ a b : Fin (d + 1), g a = g b → a = b := by
        intro a b hab
        have h := hvinj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ hab
        have hv : a.val = b.val := congrArg (@Fin.val (d + 2)) h
        exact Fin.ext hv
      let L := finList g
      have hndL : Nodup L := nodup_finList g hginj
      let x : EvoElem I K := EvoElem.sumBasis L
      -- Inductive invariant for `0 ≤ k ≤ d + 1`:
      --   (1) `(ppow x (k + 1)).coeff (ws.vert j) = 0` for all `j < k`,
      --   (2) `(ppow x (k + 1)).coeff (ws.vert k) ≠ 0`.
      have hinv : ∀ (k : Nat) (hk : k < d + 2),
          (∀ j : Fin (d + 2), j.val < k → (A.ppow x (k + 1)).coeff (ws.vert j) = 0) ∧
          (A.ppow x (k + 1)).coeff (ws.vert ⟨k, hk⟩) ≠ 0 := by
        intro k
        induction k with
        | zero =>
          intro hk
          refine ⟨fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
          rw [ppow_one]
          have hmem : ws.vert ⟨0, hk⟩ ∈ L :=
            (mem_finList g _).mpr ⟨⟨0, Nat.zero_lt_succ d⟩, rfl⟩
          rw [EvoElem.sumBasis_coeff_mem hndL hmem]
          exact IntegralDomain.one_ne_zero
        | succ k ih =>
          intro hk
          have hk' : k < d + 2 := Nat.lt_of_succ_lt hk
          have ⟨ih_zero, ih_nz⟩ := ih hk'
          have hstep_eq : ∀ j : Fin (d + 2),
              (A.ppow x (k + 2)).coeff (ws.vert j) =
                listSum (fun i => (A.ppow x (k + 1)).coeff i * x.coeff i * A.ω i (ws.vert j)) L := by
            intro j
            rw [ppow_succ A x (Nat.succ_le_succ (Nat.zero_le k))]
            exact A.mul_coeff_eq_of_support_right _ x (ws.vert j) hndL (EvoElem.sumBasis_support L)
          constructor
          · intro j hj
            rw [hstep_eq j]
            apply listSum_zero
            intro i hiL
            rcases (mem_finList g i).mp hiL with ⟨q, rfl⟩
            by_cases hqk : q.val < k
            · rw [ih_zero ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ hqk, r_zero_mul, r_zero_mul]
            · have hqj : j.val ≤ q.val := by omega
              rw [hnoback ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ j hqj, r_mul_zero]
          · rw [hstep_eq ⟨k + 1, hk⟩]
            have hkd : k < d + 1 := Nat.lt_of_succ_lt_succ hk
            have hk_mem : g ⟨k, hkd⟩ ∈ L := (mem_finList g _).mpr ⟨⟨k, hkd⟩, rfl⟩
            rw [listSum_eq_single hndL hk_mem]
            · rw [EvoElem.sumBasis_coeff_mem hndL hk_mem, r_mul_one]
              exact id_mul_ne_zero ih_nz (ws.step ⟨k, hkd⟩)
            · intro i hiL hik
              rcases (mem_finList g i).mp hiL with ⟨q, rfl⟩
              by_cases hqk : q.val < k
              · rw [ih_zero ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ hqk, r_zero_mul, r_zero_mul]
              · have hqne : q.val ≠ k := fun hv => hik (congrArg g (Fin.ext hv))
                have hqge : k + 1 ≤ q.val := by omega
                rw [hnoback ⟨q.val, Nat.lt_succ_of_lt q.isLt⟩ ⟨k + 1, hk⟩ hqge, r_mul_zero]
      -- Plug in `k = d + 1` to contradict `A.ppow x (d + 2) = 0`.
      have hnz := (hinv (d + 1) (Nat.lt_succ_self (d + 1))).2
      have h0 : (A.ppow x (d + 2)).coeff (ws.vert ⟨d + 1, Nat.lt_succ_self (d + 1)⟩) = 0 := by
        rw [hidx x, EvoElem.zero_coeff]
      exact hnz h0

/-- Every nonzero coordinate of an element in `A^{\langle k \rangle}` witnesses a walk of length `k - 1`. -/
theorem rightPow_coeff_ne_zero_walk (A : EvoAlg I K) {k : Nat} {x : EvoElem I K}
    (hx : A.InRightPow k x) :
    ∀ j : I, x.coeff j ≠ 0 → ∃ u : I, A.Walk u j (k - 1) := by
  induction hx with
  | base x =>
    intro j _
    exact ⟨j, Walk.nil j⟩
  | zero k =>
    intro j hj
    exact absurd rfl hj
  | @add k x y _ _ ih1 ih2 =>
    intro j hj
    rw [EvoElem.add_coeff] at hj
    by_cases hx0 : x.coeff j = 0
    · rw [hx0, r_zero_add] at hj
      exact ih2 j hj
    · exact ih1 j hx0
  | @smul k c x _ ih =>
    intro j hj
    rw [EvoElem.smul_coeff] at hj
    apply ih j
    intro hx0; rw [hx0, r_mul_zero] at hj; exact hj rfl
  | @step k x y hk _ ih =>
    intro j hj
    rcases A.mul_coeff_ne_zero hj with ⟨i, hxi, _, hwij⟩
    rcases ih i hxi with ⟨u, hwalk⟩
    have hsub : k + 1 - 1 = (k - 1) + 1 := by omega
    rw [hsub]
    exact ⟨u, Walk.snoc hwalk hwij⟩

theorem no_walk_implies_rightNilpotent (A : EvoAlg I K) {m : Nat}
    (hnowalk : ¬ A.HasWalkOfLen (m - 1)) : A.IsRightNilpotentOfIndex m := by
  intro x hx
  apply EvoElem.ext
  intro j
  rw [EvoElem.zero_coeff]
  by_cases hj : x.coeff j = 0
  · exact hj
  · exfalso
    rcases rightPow_coeff_ne_zero_walk A hx j hj with ⟨u, hwalk⟩
    exact hnowalk ⟨u, j, hwalk⟩

theorem rightNilpotent_implies_nilOfIndex (A : EvoAlg I K) {m : Nat} (hm : 1 ≤ m)
    (hrn : A.IsRightNilpotentOfIndex m) : A.IsNilOfIndex m :=
  fun x => hrn (A.ppow x m) (ppow_mem_rightPow A x hm)

/-- Key full-nilpotency invariant: for every `r ≥ 0` and every `k ≥ 2^r + 1`,
    any nonzero coordinate of an element in `A^k` witnesses a walk of length `r + 1`. -/
theorem fullPow_coeff_ne_zero_walk (A : EvoAlg I K) :
    ∀ (r : Nat) {k : Nat} {x : EvoElem I K},
      2 ^ r + 1 ≤ k → A.InFullPow k x →
      ∀ j : I, x.coeff j ≠ 0 → ∃ u : I, A.Walk u j (r + 1)
  | 0, k, x, hk, hx => by
    induction hx with
    | base _ => omega
    | zero _ => intro j hj; exact absurd rfl hj
    | @add k u v _ _ ih1 ih2 =>
      intro j hj
      rw [EvoElem.add_coeff] at hj
      by_cases hu0 : u.coeff j = 0
      · rw [hu0, r_zero_add] at hj; exact ih2 hk j hj
      · exact ih1 hk j hu0
    | smul c _ ih =>
      intro j hj
      rw [EvoElem.smul_coeff] at hj
      apply ih hk j
      intro hx0; rw [hx0, r_mul_zero] at hj; exact hj rfl
    | mul _ _ _ _ =>
      intro j hj
      rcases A.mul_coeff_ne_zero hj with ⟨i, _, _, hwij⟩
      exact ⟨i, Walk.cons hwij (Walk.nil j)⟩
  | r + 1, k, x, hk, hx => by
    induction hx with
    | base _ =>
      have : 2 ^ (r + 1) ≥ 1 := Nat.one_le_two_pow
      omega
    | zero _ => intro j hj; exact absurd rfl hj
    | @add k u v _ _ ih1 ih2 =>
      intro j hj
      rw [EvoElem.add_coeff] at hj
      by_cases hu0 : u.coeff j = 0
      · rw [hu0, r_zero_add] at hj; exact ih2 hk j hj
      · exact ih1 hk j hu0
    | smul c _ ih =>
      intro j hj
      rw [EvoElem.smul_coeff] at hj
      apply ih hk j
      intro hx0; rw [hx0, r_mul_zero] at hj; exact hj rfl
    | @mul a b u v _ _ hu hv =>
      intro j hj
      rcases A.mul_coeff_ne_zero hj with ⟨i, hui, hvi, hwij⟩
      have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by
        rw [Nat.pow_succ, Nat.mul_two]
      have hsplit : 2 ^ r + 1 ≤ a ∨ 2 ^ r + 1 ≤ b := by omega
      rcases hsplit with ha | hb
      · rcases fullPow_coeff_ne_zero_walk A r ha hu i hui with ⟨w, hwalk⟩
        exact ⟨w, Walk.snoc hwalk hwij⟩
      · rcases fullPow_coeff_ne_zero_walk A r hb hv i hvi with ⟨w, hwalk⟩
        exact ⟨w, Walk.snoc hwalk hwij⟩

theorem no_walk_implies_full_nilpotent (A : EvoAlg I K) {m : Nat} (hm : 2 ≤ m)
    (hnowalk : ¬ A.HasWalkOfLen (m - 1)) :
    A.IsNilpotentOfIndex (2 ^ (m - 2) + 1) := by
  intro x hx
  apply EvoElem.ext
  intro j
  rw [EvoElem.zero_coeff]
  by_cases hj : x.coeff j = 0
  · exact hj
  · exfalso
    rcases fullPow_coeff_ne_zero_walk A (m - 2) (Nat.le_refl _) hx j hj with ⟨u, hwalk⟩
    have hlen : (m - 2) + 1 = m - 1 := by omega
    rw [hlen] at hwalk
    exact hnowalk ⟨u, j, hwalk⟩

theorem no_walk_zero_implies_nilpotent_one (A : EvoAlg I K)
    (hnowalk : ¬ A.HasWalkOfLen 0) : A.IsNilpotentOfIndex 1 := by
  intro x _
  apply EvoElem.ext
  intro j
  exact absurd ⟨j, j, Walk.nil j⟩ hnowalk

/-- **Theorem 2 (Three-Way Equivalence for Bounded Principal Nil Index `m ≥ 1`):** -/
theorem nilOfIndex_tfae {K : Type v} [IntegralDomain K] (A : EvoAlg I K)
    {m : Nat} (hm : 1 ≤ m) :
    (A.IsNilOfIndex m ↔ ¬ A.HasWalkOfLen (m - 1)) ∧
    (¬ A.HasWalkOfLen (m - 1) ↔ A.IsRightNilpotentOfIndex m) :=
  ⟨⟨nilOfIndex_implies_no_walk A hm,
    fun h => rightNilpotent_implies_nilOfIndex A hm (no_walk_implies_rightNilpotent A h)⟩,
   ⟨no_walk_implies_rightNilpotent A,
    fun hrn => nilOfIndex_implies_no_walk A hm (rightNilpotent_implies_nilOfIndex A hm hrn)⟩⟩

/-- **Quantitative Nilpotency Bound (Question 15, Part 2):**
    If `x^m = 0` for all `x ∈ A` with `m ≥ 2`, then `A ^ (2^(m-2) + 1) = 0`. -/
theorem nilOfIndex_implies_full_nilpotent {K : Type v} [IntegralDomain K] (A : EvoAlg I K)
    {m : Nat} (hm : 2 ≤ m) (hidx : A.IsNilOfIndex m) :
    A.IsNilpotentOfIndex (2 ^ (m - 2) + 1) :=
  no_walk_implies_full_nilpotent A hm (nilOfIndex_implies_no_walk A (by omega) hidx)

/-- **Theorem 3 (Complete Resolution of Question 15, Part 2 — Integral Domains):**
    An evolution algebra of arbitrary dimension over any integral domain is nil of bounded
    principal index if and only if it is nilpotent. (No finite-generation hypothesis is needed.) -/
theorem nilOfBoundedIndex_iff_nilpotent {K : Type v} [IntegralDomain K] (A : EvoAlg I K) :
    (∃ m : Nat, 1 ≤ m ∧ A.IsNilOfIndex m) ↔ A.IsNilpotent := by
  constructor
  · rintro ⟨m, hm, hidx⟩
    by_cases hm2 : 2 ≤ m
    · exact ⟨2 ^ (m - 2) + 1, Nat.succ_le_succ (Nat.zero_le _), nilOfIndex_implies_full_nilpotent A hm2 hidx⟩
    · have hm1 : m = 1 := by omega
      subst hm1
      have hnw := nilOfIndex_implies_no_walk A (Nat.le_refl 1) hidx
      exact ⟨1, Nat.le_refl 1, no_walk_zero_implies_nilpotent_one A hnw⟩
  · rintro ⟨m, hm, hnilp⟩
    refine ⟨m, hm, fun x => hnilp (A.ppow x m) (rightPow_subset_fullPow A (ppow_mem_rightPow A x hm))⟩

/-- **Corollary (Question 15, Part 2 — Arbitrary Fields):** -/
theorem nilOfBoundedIndex_iff_nilpotent_field {K : Type v} [Field K] (A : EvoAlg I K) :
    (∃ m : Nat, 1 ≤ m ∧ A.IsNilOfIndex m) ↔ A.IsNilpotent :=
  nilOfBoundedIndex_iff_nilpotent A

/-! ### Section 7: Companion Theorems — Necessity of Bounded Index & Sharpness of `2^(m-2) + 1` -/

/-- Subalgebra generated by a single element `g`. -/
inductive InSubalgGen (A : EvoAlg I K) (g : EvoElem I K) : EvoElem I K → Prop where
  | gen : InSubalgGen A g g
  | zero : InSubalgGen A g 0
  | add {x y : EvoElem I K} : InSubalgGen A g x → InSubalgGen A g y → InSubalgGen A g (x + y)
  | smul (c : K) {x : EvoElem I K} : InSubalgGen A g x → InSubalgGen A g (EvoElem.smul c x)
  | mul {x y : EvoElem I K} : InSubalgGen A g x → InSubalgGen A g y → InSubalgGen A g (A.mul x y)

/-- The infinite-dimensional ray evolution algebra `e_n^2 = e_{n+1}` on `I = Nat`. -/
def rayAlg (K : Type v) [CommRing K] : EvoAlg Nat K where
  ω := fun i j => if j = i + 1 then 1 else 0
  row_fin := fun i => ⟨[i + 1], fun j hj => by
    by_cases h : j = i + 1
    · subst h; exact List.Mem.head []
    · simp [h] at hj⟩

theorem rayAlg_mul_basis_self (K : Type v) [CommRing K] (n : Nat) :
    (rayAlg K).mul (EvoElem.basis n) (EvoElem.basis n) = EvoElem.basis (n + 1) := by
  apply EvoElem.ext
  intro j
  rw [(rayAlg K).mul_basis_self_coeff n j]
  by_cases h : j = n + 1
  · subst h; simp [rayAlg, EvoElem.basis_coeff_self]
  · simp [rayAlg, h, EvoElem.basis_coeff_ne h]

theorem rayAlg_basis_in_gen (K : Type v) [CommRing K] :
    ∀ n : Nat, (rayAlg K).InSubalgGen (EvoElem.basis 0) (EvoElem.basis n)
  | 0 => InSubalgGen.gen
  | n + 1 => by
    rw [← rayAlg_mul_basis_self K n]
    exact InSubalgGen.mul (rayAlg_basis_in_gen K n) (rayAlg_basis_in_gen K n)

/-- Every element of `rayAlg K` belongs to the subalgebra generated by `e_0` (1-generated!). -/
theorem rayAlg_one_generated (K : Type v) [CommRing K] (x : EvoElem Nat K) :
    (rayAlg K).InSubalgGen (EvoElem.basis 0) x := by
  rcases x.finite_support with ⟨s, hs⟩
  let d := dedup s
  have hnd : Nodup d := nodup_dedup s
  have hsd : ∀ i, x.coeff i ≠ 0 → i ∈ d := fun i hi => mem_dedup.mpr (hs i hi)
  -- Express `x` as a finite linear combination of basis elements over `d`.
  have hrep : ∀ (l : List Nat), Nodup l →
      ∃ y : EvoElem Nat K, (rayAlg K).InSubalgGen (EvoElem.basis 0) y ∧
        ∀ j, y.coeff j = if j ∈ l then x.coeff j else 0 := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨0, InSubalgGen.zero, fun _ => by simp⟩
    | cons a t ih =>
      intro hndt
      cases hndt with
      | cons hna hnd' =>
        rcases ih hnd' with ⟨y, hygen, hycoeff⟩
        refine ⟨EvoElem.smul (x.coeff a) (EvoElem.basis a) + y,
                InSubalgGen.add (InSubalgGen.smul _ (rayAlg_basis_in_gen K a)) hygen,
                fun j => ?_⟩
        rw [EvoElem.add_coeff, EvoElem.smul_coeff, hycoeff j]
        by_cases hja : j = a
        · subst hja
          have hhead : j ∈ j :: t := List.Mem.head t
          rw [EvoElem.basis_coeff_self, r_mul_one]
          simp only [hna, hhead, ↓reduceIte, r_add_zero]
        · rw [EvoElem.basis_coeff_ne hja, r_mul_zero, r_zero_add]
          by_cases hjt : j ∈ t
          · have hmem : j ∈ a :: t := List.mem_cons_of_mem a hjt
            simp only [hjt, hmem, ↓reduceIte]
          · have hnmem : j ∉ a :: t := by
              intro hm; cases hm with | head => exact hja rfl | tail _ h => exact hjt h
            simp only [hjt, hnmem, ↓reduceIte]
  rcases hrep d hnd with ⟨y, hygen, hycoeff⟩
  have hxy : y = x := by
    apply EvoElem.ext
    intro j
    rw [hycoeff j]
    by_cases hjd : j ∈ d
    · simp only [hjd, ↓reduceIte]
    · simp only [hjd, ↓reduceIte]
      by_cases hxj : x.coeff j = 0
      · exact hxj.symm
      · exact absurd (hsd j hxj) hjd
  rw [← hxy]
  exact hygen

theorem rayAlg_walk_eq (K : Type v) [CommRing K] :
    ∀ {u v n : Nat}, (rayAlg K).Walk u v n → v = u + n
  | u, _, 0, Walk.nil _ => (Nat.add_zero u).symm
  | u, v, n + 1, @Walk.cons _ _ _ _ _ w _ _ he hw => by
    have huv : w = u + 1 := by
      by_cases h : w = u + 1
      · exact h
      · exfalso; apply he; simp [rayAlg, h]
    have hrest := rayAlg_walk_eq K hw
    omega

theorem rayAlg_acyclic (K : Type v) [CommRing K] : ¬ (rayAlg K).HasCycle := by
  rintro ⟨v, n, hn, hw⟩
  have h := rayAlg_walk_eq K hw
  omega

theorem rayAlg_hasWalk (K : Type v) [IntegralDomain K] :
    ∀ n : Nat, (rayAlg K).HasWalkOfLen n := by
  intro n
  refine ⟨0, n, ?_⟩
  induction n with
  | zero => exact Walk.nil 0
  | succ k ih =>
    apply Walk.snoc ih
    show (if k + 1 = k + 1 then (1 : K) else 0) ≠ 0
    simp [IntegralDomain.one_ne_zero]

/-- Companion Theorem A: `rayAlg K` is 1-generated and nil, yet neither nil of bounded index
    nor nilpotent (proving the necessity of the bounded-index hypothesis in Question 15). -/
theorem rayAlg_isNil (K : Type v) [IntegralDomain K] : (rayAlg K).IsNil :=
  (nil_iff_acyclic (rayAlg K)).mpr (rayAlg_acyclic K)

theorem rayAlg_not_nilOfIndex (K : Type v) [IntegralDomain K] {m : Nat} (hm : 1 ≤ m) :
    ¬ (rayAlg K).IsNilOfIndex m := by
  intro hidx
  exact nilOfIndex_implies_no_walk (rayAlg K) hm hidx (rayAlg_hasWalk K (m - 1))

theorem rayAlg_not_nilpotent (K : Type v) [IntegralDomain K] : ¬ (rayAlg K).IsNilpotent := by
  intro hnilp
  rcases (nilOfBoundedIndex_iff_nilpotent (rayAlg K)).mpr hnilp with ⟨m, hm, hidx⟩
  exact rayAlg_not_nilOfIndex K hm hidx

/-- The `n`-dimensional chain evolution algebra `e_i^2 = e_{i+1}` (`0 ≤ i < n - 1`), `e_{n-1}^2 = 0`. -/
def chainAlg (K : Type v) [CommRing K] (n : Nat) : EvoAlg (Fin n) K where
  ω := fun i j => if j.val = i.val + 1 then 1 else 0
  row_fin := fun i =>
    if h : i.val + 1 < n then
      ⟨[⟨i.val + 1, h⟩], fun j hj => by
        by_cases heq : j.val = i.val + 1
        · have : j = ⟨i.val + 1, h⟩ := Fin.ext heq
          rw [this]; exact List.Mem.head []
        · simp [heq] at hj⟩
    else
      ⟨[], fun j hj => by
        have hne : j.val ≠ i.val + 1 := by omega
        simp [hne] at hj⟩

theorem chainAlg_walk_eq (K : Type v) [CommRing K] (n : Nat) :
    ∀ {u v : Fin n} {len : Nat}, (chainAlg K n).Walk u v len → v.val = u.val + len
  | u, _, 0, Walk.nil _ => (Nat.add_zero u.val).symm
  | u, v, len + 1, @Walk.cons _ _ _ _ _ w _ _ he hw => by
    have huv : w.val = u.val + 1 := by
      by_cases h : w.val = u.val + 1
      · exact h
      · exfalso; apply he; simp [chainAlg, h]
    have hrest := chainAlg_walk_eq K n hw
    omega

theorem chainAlg_no_walk (K : Type v) [CommRing K] (n : Nat) :
    ¬ (chainAlg K n).HasWalkOfLen n := by
  rintro ⟨u, v, hw⟩
  have h := chainAlg_walk_eq K n hw
  omega

theorem chainAlg_mul_basis_self (K : Type v) [CommRing K] {n k : Nat} (hk : k + 1 < n) :
    (chainAlg K n).mul (EvoElem.basis ⟨k, Nat.lt_of_succ_lt hk⟩)
                       (EvoElem.basis ⟨k, Nat.lt_of_succ_lt hk⟩) =
      EvoElem.basis ⟨k + 1, hk⟩ := by
  apply EvoElem.ext
  intro j
  rw [(chainAlg K n).mul_basis_self_coeff]
  by_cases h : j.val = k + 1
  · have hj : j = ⟨k + 1, hk⟩ := Fin.ext h
    rw [hj, EvoElem.basis_coeff_self]
    simp [chainAlg]
  · have hj : j ≠ ⟨k + 1, hk⟩ := fun heq => h (congrArg Fin.val heq)
    rw [EvoElem.basis_coeff_ne hj]
    simp [chainAlg, h]

theorem chainAlg_basis_in_fullPow (K : Type v) [CommRing K] (n : Nat) :
    ∀ (k : Nat) (hk : k < n),
      (chainAlg K n).InFullPow (2 ^ k) (EvoElem.basis ⟨k, hk⟩)
  | 0, hk => by
    simp only [Nat.pow_zero]
    exact InFullPow.base _
  | k + 1, hk => by
    have ih := chainAlg_basis_in_fullPow K n k (Nat.lt_of_succ_lt hk)
    rw [← chainAlg_mul_basis_self K hk]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow]
    exact InFullPow.mul Nat.one_le_two_pow Nat.one_le_two_pow ih ih

/-- Companion Theorem B (Sharpness of `2^(m-2) + 1`):
    For `n ≥ 1` (`m = n + 1 ≥ 2`), `chainAlg K n` has principal nil index `≤ n + 1`,
    satisfies `A ^ (2^(n-1) + 1) = 0`, and satisfies `A ^ (2^(n-1)) ≠ 0`. -/
theorem chainAlg_nilOfIndex (K : Type v) [CommRing K] (n : Nat) :
    (chainAlg K n).IsNilOfIndex (n + 1) :=
  rightNilpotent_implies_nilOfIndex (chainAlg K n) (Nat.succ_le_succ (Nat.zero_le n))
    (no_walk_implies_rightNilpotent (chainAlg K n) (by simpa using chainAlg_no_walk K n))

theorem chainAlg_nilpotentOfIndex (K : Type v) [CommRing K] {n : Nat} (hn : 1 ≤ n) :
    (chainAlg K n).IsNilpotentOfIndex (2 ^ (n - 1) + 1) := by
  have hm : 2 ≤ n + 1 := by omega
  have hnw : ¬ (chainAlg K n).HasWalkOfLen ((n + 1) - 1) := by
    simpa using chainAlg_no_walk K n
  simpa using no_walk_implies_full_nilpotent (chainAlg K n) hm hnw

theorem chainAlg_not_nilpotentOfIndex (K : Type v) [IntegralDomain K] {n : Nat} (hn : 1 ≤ n) :
    ¬ (chainAlg K n).IsNilpotentOfIndex (2 ^ (n - 1)) := by
  intro hnilp
  have hmem := chainAlg_basis_in_fullPow K n (n - 1) (by omega)
  have h0 : (EvoElem.basis (K := K) (⟨n - 1, by omega⟩ : Fin n)).coeff ⟨n - 1, by omega⟩ = 0 := by
    rw [hnilp _ hmem, EvoElem.zero_coeff]
  rw [EvoElem.basis_coeff_self] at h0
  exact IntegralDomain.one_ne_zero h0

end EvoAlg
end EvolutionNil

#print axioms EvolutionNil.EvoAlg.nil_iff_acyclic
#print axioms EvolutionNil.EvoAlg.nil_iff_acyclic_field
#print axioms EvolutionNil.EvoAlg.nilOfIndex_tfae
#print axioms EvolutionNil.EvoAlg.nilOfIndex_implies_full_nilpotent
#print axioms EvolutionNil.EvoAlg.nilOfBoundedIndex_iff_nilpotent
#print axioms EvolutionNil.EvoAlg.nilOfBoundedIndex_iff_nilpotent_field
#print axioms EvolutionNil.EvoAlg.rayAlg_one_generated
#print axioms EvolutionNil.EvoAlg.rayAlg_isNil
#print axioms EvolutionNil.EvoAlg.rayAlg_not_nilOfIndex
#print axioms EvolutionNil.EvoAlg.rayAlg_not_nilpotent
#print axioms EvolutionNil.EvoAlg.chainAlg_nilOfIndex
#print axioms EvolutionNil.EvoAlg.chainAlg_nilpotentOfIndex
#print axioms EvolutionNil.EvoAlg.chainAlg_not_nilpotentOfIndex
