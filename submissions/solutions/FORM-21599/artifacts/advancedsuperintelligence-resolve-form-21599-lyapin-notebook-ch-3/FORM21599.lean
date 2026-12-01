import Mathlib.Tactic

namespace FORM21599

/-- Endomorphism predicate for a multiplicative structure `(S, mul)`. -/
def IsEndo {S : Type*} (mul : S → S → S) (f : S → S) : Prop :=
  ∀ x y : S, f (mul x y) = mul (f x) (f y)

/-- A commutative idempotent semigroup (semilattice). -/
structure FinSemilattice where
  carrier : Type
  [fintype : Fintype carrier]
  [decEq : DecidableEq carrier]
  mul : carrier → carrier → carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  mul_idem : ∀ x, mul x x = x

attribute [instance] FinSemilattice.fintype FinSemilattice.decEq

lemma const_isEndo_of_idem {S : Type*} (mul : S → S → S) (hidem : ∀ x, mul x x = x) (c : S) :
    IsEndo mul (fun _ => c) := by
  intro x y
  exact (hidem c).symm

lemma id_isEndo {S : Type*} (mul : S → S → S) : IsEndo mul id := by
  intro x y
  rfl

/-- Every finite semilattice of cardinality `n ≥ 2` has at least `n + 1` endomorphisms:
the `n` constant maps plus the identity map, which is not constant when `n ≥ 2`.
Hence for the commutative endomorphic variety `SL` of semilattices, `f_SL(n) ≥ n + 1 > n`
for all `n ≥ 2`, refuting `f_K(n) = n` (Kublanovsky's Problem on endomorphic functions). -/
theorem semilattice_endo_card_ge_succ (L : FinSemilattice)
    (hcard : 2 ≤ Fintype.card L.carrier) :
    Fintype.card L.carrier + 1 ≤
      @Fintype.card { f : L.carrier → L.carrier // IsEndo L.mul f }
        (@Subtype.fintype _ _ (Classical.decPred _) _) := by
  classical
  letI : DecidablePred (IsEndo L.mul) := Classical.decPred _
  let constMap : L.carrier → { f : L.carrier → L.carrier // IsEndo L.mul f } :=
    fun c => ⟨fun _ => c, const_isEndo_of_idem L.mul L.mul_idem c⟩
  let idMap : { f : L.carrier → L.carrier // IsEndo L.mul f } :=
    ⟨id, id_isEndo L.mul⟩
  have hconst_inj : Function.Injective constMap := by
    intro a b hab
    have hfun : (fun _ : L.carrier => a) = (fun _ : L.carrier => b) := congrArg Subtype.val hab
    have hne : Nonempty L.carrier := Fintype.card_pos_iff.mp (by omega)
    exact congrFun hfun (Classical.arbitrary L.carrier)
  have hid_not_mem : idMap ∉ Finset.univ.image constMap := by
    rw [Finset.mem_image]
    rintro ⟨c, _, hc⟩
    have hfun : (fun _ : L.carrier => c) = id := congrArg Subtype.val hc
    have hex : ∃ x : L.carrier, x ≠ c := by
      by_contra hnone
      push_neg at hnone
      have hle : Fintype.card L.carrier ≤ 1 := by
        rw [Fintype.card_le_one_iff]
        intro a b
        rw [hnone a, hnone b]
      omega
    rcases hex with ⟨x, hxc⟩
    have hx := congrFun hfun x
    exact hxc hx.symm
  have hsub : insert idMap (Finset.univ.image constMap) ⊆ Finset.univ := Finset.subset_univ _
  have hcard_ins : (insert idMap (Finset.univ.image constMap)).card =
      Fintype.card L.carrier + 1 := by
    rw [Finset.card_insert_of_notMem hid_not_mem, Finset.card_image_of_injective _ hconst_inj,
      Finset.card_univ]
  calc
    Fintype.card L.carrier + 1 = (insert idMap (Finset.univ.image constMap)).card := hcard_ins.symm
    _ ≤ (Finset.univ : Finset { f : L.carrier → L.carrier // IsEndo L.mul f }).card :=
        Finset.card_le_card hsub
    _ = Fintype.card { f : L.carrier → L.carrier // IsEndo L.mul f } := Finset.card_univ

/-- In a zero semigroup `(Fin n, fun _ _ => 0)` (which forms a commutative variety `Z`
defined by `x * y = z * w`), every map fixing `0` is an endomorphism, giving at least
`n ^ (n - 1)` endomorphisms for every `n ≥ 1` (exponentially above `n`). -/
def zeroMul (n : ℕ) [NeZero n] : Fin n → Fin n → Fin n := fun _ _ => 0

lemma zeroMul_assoc (n : ℕ) [NeZero n] (x y z : Fin n) :
    zeroMul n (zeroMul n x y) z = zeroMul n x (zeroMul n y z) := rfl

lemma zeroMul_comm (n : ℕ) [NeZero n] (x y : Fin n) :
    zeroMul n x y = zeroMul n y x := rfl

lemma fixZero_isEndo (n : ℕ) [NeZero n] (f : Fin n → Fin n) (hf : f 0 = 0) :
    IsEndo (zeroMul n) f := by
  intro x y
  simpa [zeroMul] using hf

theorem zeroSemigroup_endo_card_ge (n : ℕ) [NeZero n] :
    n ^ (n - 1) ≤
      @Fintype.card { f : Fin n → Fin n // IsEndo (zeroMul n) f }
        (@Subtype.fintype _ _ (Classical.decPred _) _) := by
  classical
  letI : DecidablePred (IsEndo (zeroMul n)) := Classical.decPred _
  let emb : ({ x : Fin n // x ≠ 0 } → Fin n) →
      { f : Fin n → Fin n // IsEndo (zeroMul n) f } :=
    fun g => ⟨fun x => if hx : x = 0 then 0 else g ⟨x, hx⟩,
      fixZero_isEndo n _ (by simp)⟩
  have hemb_inj : Function.Injective emb := by
    intro g₁ g₂ h
    funext ⟨x, hx⟩
    have hv := congrFun (congrArg Subtype.val h) x
    simpa [emb, hx] using hv
  have hcard_dom : Fintype.card { x : Fin n // x ≠ 0 } = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have h0 : Fintype.card { x : Fin n // x = 0 } = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨⟨0, rfl⟩, fun ⟨x, hx⟩ => Subtype.ext hx⟩
    rw [h0]
  have hcard_fn : Fintype.card ({ x : Fin n // x ≠ 0 } → Fin n) = n ^ (n - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, hcard_dom]
  rw [← hcard_fn]
  exact Fintype.card_le_of_injective emb hemb_inj

/-- Concrete 2-element commutative semigroup `Z_2` (`0 * _ = 0`) has exactly 2 endomorphisms,
showing `f_Comm(2) = 2` whereas `f_SL(2) ≥ 3` by `semilattice_endo_card_ge_succ`. -/
lemma isEndo_zeroMul2_iff (f : Fin 2 → Fin 2) : IsEndo (zeroMul 2) f ↔ f 0 = 0 := by
  constructor
  · intro hf; exact hf 0 0
  · intro h0 x y; exact h0

theorem zeroMul2_card_eq_two :
    Fintype.card { f : Fin 2 → Fin 2 // ∀ x y : Fin 2, f (zeroMul 2 x y) = zeroMul 2 (f x) (f y) } = 2 := by
  decide

end FORM21599
