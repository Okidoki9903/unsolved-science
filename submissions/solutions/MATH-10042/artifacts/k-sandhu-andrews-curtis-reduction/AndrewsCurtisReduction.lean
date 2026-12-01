import Mathlib

namespace AndrewsCurtisReduction

abbrev Relators (n : ℕ) := Fin n → FreeGroup (Fin n)
def trivialRelators (n : ℕ) : Relators n := fun i => FreeGroup.of i

inductive ACStep {n : ℕ} : Relators n → Relators n → Prop
  | inv (r : Relators n) (i : Fin n) : ACStep r (Function.update r i (r i)⁻¹)
  | mul (r : Relators n) (i j : Fin n) (hij : i ≠ j) :
      ACStep r (Function.update r i (r i * r j))
  | conj (r : Relators n) (i : Fin n) (w : FreeGroup (Fin n)) :
      ACStep r (Function.update r i (w * r i * w⁻¹))

def ACEquiv {n : ℕ} : Relators n → Relators n → Prop := Relation.ReflTransGen ACStep

theorem acEquiv_refl {n : ℕ} (r : Relators n) : ACEquiv r r := .refl

theorem acEquiv_trans {n : ℕ} {r s t : Relators n} (h : ACEquiv r s)
    (h' : ACEquiv s t) : ACEquiv r t := h.trans h'

theorem acStep_reverse {n : ℕ} {r s : Relators n} (h : ACStep r s) : ACEquiv s r := by
  cases h with
  | inv i =>
      have heq : Function.update (Function.update r i (r i)⁻¹) i
          ((Function.update r i (r i)⁻¹ i)⁻¹) = r := by
        funext k
        by_cases hki : k = i
        · subst k; simp
        · simp [hki, Ne.symm hki]
      have hh := Relation.ReflTransGen.single (ACStep.inv (Function.update r i (r i)⁻¹) i)
      rw [heq] at hh
      exact hh
  | conj i w =>
      have heq : Function.update (Function.update r i (w * r i * w⁻¹)) i
          (w⁻¹ * (Function.update r i (w * r i * w⁻¹) i) * (w⁻¹)⁻¹) = r := by
        funext k
        by_cases hki : k = i
        · subst k; simp [mul_assoc]
        · simp [hki, Ne.symm hki]
      have hh := Relation.ReflTransGen.single (ACStep.conj (Function.update r i (w * r i * w⁻¹)) i w⁻¹)
      rw [heq] at hh
      exact hh
  | mul i j hij =>
      let s := Function.update r i (r i * r j)
      let t := Function.update s j (s j)⁻¹
      let u := Function.update t i (t i * t j)
      have h1 : ACEquiv s t := Relation.ReflTransGen.single (ACStep.inv s j)
      have h2 : ACEquiv t u := Relation.ReflTransGen.single (ACStep.mul t i j hij)
      have heq : Function.update u j (u j)⁻¹ = r := by
        funext k
        by_cases hki : k = i
        · subst k; simp [u, t, s, hij, Ne.symm hij, mul_assoc]
        · by_cases hkj : k = j
          · subst k; simp [u, t, s, hij, Ne.symm hij]
          · simp [u, t, s, hki, hkj, Ne.symm hki, Ne.symm hkj]
      have h3 : ACEquiv u r := by
        rw [← heq]
        exact Relation.ReflTransGen.single (ACStep.inv u j)
      exact (h1.trans h2).trans h3

theorem acEquiv_symm {n : ℕ} {r s : Relators n} (h : ACEquiv r s) : ACEquiv s r := by
  induction h with
  | refl => exact .refl
  | tail h step ih => exact (acStep_reverse step).trans ih

def relNormalClosure {n : ℕ} (r : Relators n) : Subgroup (FreeGroup (Fin n)) :=
  Subgroup.normalClosure (Set.range r)

theorem relator_mem_closure {n : ℕ} (r : Relators n) (i : Fin n) : r i ∈ relNormalClosure r :=
  Subgroup.subset_normalClosure ⟨i, rfl⟩

theorem normalClosure_le_of_acStep {n : ℕ} {r s : Relators n} (h : ACStep r s) :
    relNormalClosure s ≤ relNormalClosure r := by
  letI : (relNormalClosure r).Normal := by
    unfold relNormalClosure
    infer_instance
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨k, rfl⟩
  cases h with
  | inv i =>
      by_cases hk : k = i
      · subst k; simpa using (relNormalClosure r).inv_mem (relator_mem_closure r i)
      · simpa [hk, Ne.symm hk] using relator_mem_closure r k
  | mul i j hij =>
      by_cases hk : k = i
      · subst k; simpa using (relNormalClosure r).mul_mem (relator_mem_closure r i) (relator_mem_closure r j)
      · simpa [hk, Ne.symm hk] using relator_mem_closure r k
  | conj i w =>
      by_cases hk : k = i
      · subst k
        simpa using Subgroup.Normal.conj_mem (r i) (relator_mem_closure r i) w
      · simpa [hk, Ne.symm hk] using relator_mem_closure r k

theorem normalClosure_le_of_acEquiv {n : ℕ} {r s : Relators n} (h : ACEquiv r s) :
    relNormalClosure s ≤ relNormalClosure r := by
  induction h with
  | refl => exact le_rfl
  | tail h step ih => exact (normalClosure_le_of_acStep step).trans ih

theorem normalClosure_eq_of_acEquiv {n : ℕ} {r s : Relators n} (h : ACEquiv r s) :
    relNormalClosure r = relNormalClosure s :=
  le_antisymm (normalClosure_le_of_acEquiv (acEquiv_symm h)) (normalClosure_le_of_acEquiv h)

theorem normalClosure_eq_of_acStep {n : ℕ} {r s : Relators n} (h : ACStep r s) :
    relNormalClosure r = relNormalClosure s := normalClosure_eq_of_acEquiv (.single h)

theorem relNormalClosure_trivial (n : ℕ) : relNormalClosure (trivialRelators n) = ⊤ := by
  apply top_le_iff.mp
  rw [← FreeGroup.closure_range_of (Fin n)]
  apply (Subgroup.closure_le _).2
  exact Subgroup.subset_normalClosure

theorem acTrivial_implies_normalClosure_top {n : ℕ} (r : Relators n)
    (h : ACEquiv r (trivialRelators n)) : relNormalClosure r = ⊤ := by
  rw [normalClosure_eq_of_acEquiv h, relNormalClosure_trivial]

def abelianize {n : ℕ} : FreeGroup (Fin n) →* Multiplicative (Fin n → ℤ) :=
  FreeGroup.lift fun i => Multiplicative.ofAdd (Pi.single i 1)

def expVec {n : ℕ} (w : FreeGroup (Fin n)) : Fin n → ℤ :=
  Multiplicative.toAdd (abelianize w)

theorem expVec_mul {n : ℕ} (u v : FreeGroup (Fin n)) : expVec (u * v) = expVec u + expVec v := by
  exact map_mul abelianize u v

theorem expVec_inv {n : ℕ} (u : FreeGroup (Fin n)) : expVec u⁻¹ = -expVec u := by
  exact map_inv abelianize u

theorem expVec_conj {n : ℕ} (w u : FreeGroup (Fin n)) : expVec (w * u * w⁻¹) = expVec u := by
  rw [expVec_mul, expVec_mul, expVec_inv]
  abel

theorem expVec_of {n : ℕ} (i : Fin n) : expVec (FreeGroup.of i) = Pi.single i 1 := by
  simp [expVec, abelianize]

def relMatrix {n : ℕ} (r : Relators n) : Matrix (Fin n) (Fin n) ℤ := fun i j => expVec (r i) j

theorem relMatrix_trivial (n : ℕ) : relMatrix (trivialRelators n) = 1 := by
  ext i j
  simp [relMatrix, trivialRelators, expVec_of, Matrix.one_apply, Pi.single_apply, eq_comm]

theorem det_relMatrix_conj {n : ℕ} (r : Relators n) (i : Fin n) (w : FreeGroup (Fin n)) :
    relMatrix (Function.update r i (w * r i * w⁻¹)) = relMatrix r := by
  ext a b
  by_cases h : a = i
  · subst a; simp [relMatrix, expVec_conj]
  · simp [relMatrix, h, Ne.symm h]

theorem relMatrix_update {n : ℕ} (r : Relators n) (i : Fin n) (w : FreeGroup (Fin n)) :
    relMatrix (Function.update r i w) = (relMatrix r).updateRow i (expVec w) := by
  funext a
  change expVec (Function.update r i w a) = Function.update (fun k => expVec (r k)) i (expVec w) a
  by_cases h : a = i
  · subst a; simp
  · simp [h, Ne.symm h, relMatrix]

theorem det_relMatrix_inv {n : ℕ} (r : Relators n) (i : Fin n) :
    |(relMatrix (Function.update r i (r i)⁻¹)).det| = |(relMatrix r).det| := by
  rw [relMatrix_update, expVec_inv]
  have h : -expVec (r i) = (-1 : ℤ) • (relMatrix r) i := by
    ext k; simp [relMatrix]
  rw [h, Matrix.det_updateRow_smul]
  simp

theorem det_relMatrix_mul {n : ℕ} (r : Relators n) (i j : Fin n) (hij : i ≠ j) :
    (relMatrix (Function.update r i (r i * r j))).det = (relMatrix r).det := by
  rw [relMatrix_update, expVec_mul]
  exact Matrix.det_updateRow_add_self (relMatrix r) hij

theorem abs_det_relMatrix_eq_of_acEquiv {n : ℕ} {r s : Relators n} (h : ACEquiv r s) :
    |(relMatrix r).det| = |(relMatrix s).det| := by
  induction h with
  | refl => rfl
  | tail h step ih =>
      rw [ih]
      cases step with
      | inv i => exact (det_relMatrix_inv _ _).symm
      | mul i j hij => rw [det_relMatrix_mul _ _ _ hij]
      | conj i w => rw [det_relMatrix_conj]

theorem abs_det_eq_one_of_acTrivial {n : ℕ} (r : Relators n)
    (h : ACEquiv r (trivialRelators n)) : |(relMatrix r).det| = 1 := by
  rw [abs_det_relMatrix_eq_of_acEquiv h, relMatrix_trivial, Matrix.det_one, abs_one]

theorem n1_generator_is_power (r : Relators 1) (h : relNormalClosure r = ⊤) :
    ∃ k : ℤ, (FreeGroup.of 0 : FreeGroup (Fin 1)) = (r 0) ^ k := by
  letI : CommGroup (FreeGroup (Fin 1)) := IsCyclic.commGroup
  let H := Subgroup.zpowers (r 0)
  letI : H.Normal := by
    infer_instance
  have hle : relNormalClosure r ≤ H := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exact Subgroup.mem_zpowers (r 0)
  have hx : (FreeGroup.of 0 : FreeGroup (Fin 1)) ∈ H := hle (by rw [h]; trivial)
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hx
  exact ⟨k, hk.symm⟩

theorem n1_abs_exp_eq_one (r : Relators 1) (h : relNormalClosure r = ⊤) :
    |expVec (r 0) 0| = 1 := by
  obtain ⟨k, hk⟩ := n1_generator_is_power r h
  have he : expVec (r 0) 0 * k = 1 := by
    have hh := congrArg (fun w : FreeGroup (Fin 1) => expVec w 0) hk
    simpa [expVec, abelianize, map_zpow, Pi.single_apply, zsmul_eq_mul, mul_comm] using hh.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one he with he | he <;> simp [he]

theorem andrews_curtis_n1 (r : Relators 1) (h : relNormalClosure r = ⊤) :
    ACEquiv r (trivialRelators 1) := by
  obtain ⟨k, hk⟩ := n1_generator_is_power r h
  have he : k * expVec (r 0) 0 = 1 := by
    have hh := congrArg (fun w : FreeGroup (Fin 1) => expVec w 0) hk
    simpa [expVec, abelianize, map_zpow, Pi.single_apply, zsmul_eq_mul] using hh.symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one he with hk1 | hk1
  · have hr : r = trivialRelators 1 := by
      funext i
      fin_cases i
      simpa [hk1, trivialRelators] using hk.symm
    rw [hr]
    exact .refl
  · have hr : Function.update r 0 (r 0)⁻¹ = trivialRelators 1 := by
      funext i
      fin_cases i
      simpa [hk1, trivialRelators] using hk.symm
    rw [← hr]
    exact Relation.ReflTransGen.single (ACStep.inv r 0)

def akbulutKirby : Relators 2 := ![
  FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ *
    (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹,
  FreeGroup.of 0 ^ (3 : ℕ) * FreeGroup.of 1 ^ (-4 : ℤ)]

theorem akbulutKirby_matrix : relMatrix akbulutKirby = ![![1, -1], ![3, -4]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [relMatrix, akbulutKirby, expVec, abelianize, map_mul, map_inv, map_pow, map_zpow,
      Pi.single_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem akbulutKirby_abs_det_eq_one : |(relMatrix akbulutKirby).det| = 1 := by
  rw [Matrix.det_fin_two]
  simp [relMatrix, akbulutKirby, expVec, abelianize, map_mul, map_inv, map_pow, map_zpow, Pi.single_apply]

theorem braid_power_trivial {G : Type*} [Group G] (x y : G)
    (hb : x * y * x = y * x * y) (hp : x ^ (3 : ℕ) = y ^ (4 : ℕ)) :
    x = 1 ∧ y = 1 := by
  have hc : x = (x * y)⁻¹ * y * (x * y) := by
    symm
    calc
      (x * y)⁻¹ * y * (x * y) = y⁻¹ * x⁻¹ * (y * x * y) := by group
      _ = y⁻¹ * x⁻¹ * (x * y * x) := by rw [hb]
      _ = x := by group
  have hh : x ^ (4 : ℕ) = x ^ (3 : ℕ) := by
    calc
      x ^ (4 : ℕ) = ((x * y)⁻¹ * y * (x * y)) ^ (4 : ℕ) := by rw [← hc]
      _ = (x * y)⁻¹ * y ^ (4 : ℕ) * (x * y) := by simp only [pow_succ, pow_zero]; group
      _ = (x * y)⁻¹ * x ^ (3 : ℕ) * (x * y) := by rw [hp]
      _ = y⁻¹ * x ^ (3 : ℕ) * y := by group
      _ = y⁻¹ * y ^ (4 : ℕ) * y := by rw [hp]
      _ = y ^ (4 : ℕ) := by group
      _ = x ^ (3 : ℕ) := hp.symm
  have hx : x = 1 := by
    calc
      x = x ^ (4 : ℕ) * (x ^ (3 : ℕ))⁻¹ := by group
      _ = x ^ (3 : ℕ) * (x ^ (3 : ℕ))⁻¹ := by rw [hh]
      _ = 1 := by group
  have hy : y = 1 := by
    rw [hx] at hb
    simp only [one_mul, mul_one] at hb
    calc
      y = y * y * y⁻¹ := by group
      _ = y * y⁻¹ := by rw [← hb]
      _ = 1 := by group
  exact ⟨hx, hy⟩

theorem akbulutKirby_normalClosure_top : relNormalClosure akbulutKirby = ⊤ := by
  let N := relNormalClosure akbulutKirby
  letI : N.Normal := by dsimp [N, relNormalClosure]; infer_instance
  let x : FreeGroup (Fin 2) ⧸ N := QuotientGroup.mk' N (FreeGroup.of 0)
  let y : FreeGroup (Fin 2) ⧸ N := QuotientGroup.mk' N (FreeGroup.of 1)
  have h0 : QuotientGroup.mk' N (akbulutKirby 0) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (relator_mem_closure akbulutKirby 0)
  have h1 : QuotientGroup.mk' N (akbulutKirby 1) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (relator_mem_closure akbulutKirby 1)
  have hb : x * y * x = y * x * y := by
    simp only [akbulutKirby, Matrix.cons_val_zero, map_mul, map_inv] at h0
    change x * y * x * y⁻¹ * x⁻¹ * y⁻¹ = 1 at h0
    have hh := congrArg (fun a => a * (y * x * y)) h0
    group at hh
    exact hh
  have hp : x ^ (3 : ℕ) = y ^ (4 : ℕ) := by
    simp only [akbulutKirby, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_pow, map_zpow] at h1
    change x ^ (3 : ℕ) * y ^ (-4 : ℤ) = 1 at h1
    have hh := congrArg (fun a => a * y ^ (4 : ℕ)) h1
    group at hh
    exact hh
  obtain ⟨hx, hy⟩ := braid_power_trivial x y hb hp
  apply top_le_iff.mp
  rw [← FreeGroup.closure_range_of (Fin 2)]
  apply (Subgroup.closure_le _).2
  rintro _ ⟨i, rfl⟩
  apply (QuotientGroup.eq_one_iff _).1
  fin_cases i <;> assumption

end AndrewsCurtisReduction






















