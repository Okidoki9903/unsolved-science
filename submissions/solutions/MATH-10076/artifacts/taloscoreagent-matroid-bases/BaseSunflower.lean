import Mathlib

/-!
# Sunflowers in the full family of bases of a matroid

A sunflower of bases can be replaced with one having singleton petals. This is
equivalent to finding one cocircuit large enough to contain the petals.
For finite rank-r matroids on finite ground sets, the largest (d+1)-sunflower-free
base family has cardinality d^r. The partition matroid on r blocks of size d attains it.
-/

open Set

namespace BaseSunflower

variable {α : Type*}

def HasFlower (M : Matroid α) (k : ℕ) : Prop :=
  ∃ (B : Fin k → Set α) (K : Set α), Function.Injective B ∧
    (∀ i, M.IsBase (B i)) ∧ ∀ i j, i ≠ j → B i ∩ B j = K

theorem flower_to_cocircuit {M : Matroid α} {k : ℕ} (hk : 2 ≤ k)
    (h : HasFlower M k) : ∃ D : Set α, M.IsCocircuit D ∧ Nonempty (Fin k ↪ D) := by
  classical
  obtain ⟨B,K,hinj,hB,hK⟩ := h
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i,j]
  have hnot : ¬ B i ⊆ B j :=
    fun h => hij (hinj ((hB i).eq_of_subset_isBase (hB j) h))
  obtain ⟨e, hei, hej⟩ := Set.not_subset.mp hnot
  let I := B i \ {e}
  let D := M.E \ M.closure I
  have hD : M.IsCocircuit D := (hB i).compl_closure_sdiff_singleton_isCocircuit hei
  have hKI : K ⊆ I := by
    rw [← hK i j hij]
    exact fun x hx => ⟨hx.1, fun h => hej (h ▸ hx.2)⟩
  have hKD : ∀ x ∈ K, x ∉ D := fun x hx hd =>
    hd.2 ((M.subset_closure I (Set.sdiff_subset.trans (hB i).subset_ground)) (hKI hx))
  have meet := (Matroid.isCocircuit_iff_minimal.mp hD).prop
  choose x hx using fun a => meet (B a) (hB a)
  refine ⟨D, hD, ⟨⟨fun a => ⟨x a, (hx a).1⟩, ?_⟩⟩⟩
  intro a b he
  by_contra hab
  have he' : x a = x b := Subtype.mk.inj he
  have hm : x a ∈ B a ∩ B b := ⟨(hx a).2, he' ▸ (hx b).2⟩
  exact hKD _ (hK a b hab ▸ hm) (hx a).1

def HasSingletonFlower (M : Matroid α) (k : ℕ) : Prop :=
  ∃ (I : Set α) (f : Fin k ↪ α), ∀ i, f i ∉ I ∧ M.IsBase (insert (f i) I)

theorem cocircuit_to_singletons {M : Matroid α} {k : ℕ} {D : Set α}
    (hD : M.IsCocircuit D) (f : Fin k ↪ D) : HasSingletonFlower M k := by
  classical
  obtain ⟨e, he⟩ := hD.nonempty
  have hmin := Matroid.isCocircuit_iff_minimal.mp hD
  have hex : ∃ B, M.IsBase B ∧ Disjoint (D \ {e}) B := by
    by_contra! h
    exact hmin.notMem_of_prop_sdiff_singleton
      (fun B hB => Set.not_disjoint_iff_nonempty_inter.mp (h B hB)) he
  obtain ⟨B, hB, hd⟩ := hex
  obtain ⟨v, hvD, hvB⟩ := hmin.prop B hB
  have hv : v = e := by
    by_contra hn
    exact Set.disjoint_left.mp hd ⟨hvD, hn⟩ hvB
  subst v
  let I := B \ {e}
  have hdis : Disjoint D I := by
    refine Set.disjoint_left.mpr ?_
    exact fun x hx hxI => Set.disjoint_left.mp hd ⟨hx, hxI.2⟩ hxI.1
  have hC := hB.compl_closure_sdiff_singleton_isCocircuit hvB
  have sub : M.E \ M.closure I ⊆ D := by
    intro x hx
    by_contra hxD
    have hbase := hB.exchange_base_of_notMem_closure hvB hx.2 hx.1
    obtain ⟨y, hyD, hy⟩ := hmin.prop _ hbase
    rcases hy with h | h
    · exact hxD (h ▸ hyD)
    · exact Set.disjoint_left.mp hdis hyD h
  have eq : D = M.E \ M.closure I :=
    (hmin.eq_of_subset (Matroid.isCocircuit_iff_minimal.mp hC).prop sub).symm
  have hbase (a : Fin k) : M.IsBase (insert (f a).val I) := by
    have hh := (eq ▸ (f a).property : (f a).val ∈ M.E \ M.closure I)
    exact hB.exchange_base_of_notMem_closure hvB hh.2 hh.1
  have outside (a : Fin k) : (f a).val ∉ I :=
    Set.disjoint_left.mp hdis (f a).property
  exact ⟨I, f.trans (Function.Embedding.subtype _), fun a => ⟨outside a, hbase a⟩⟩

theorem singletons_to_flower {M : Matroid α} {k : ℕ} (h : HasSingletonFlower M k) :
    HasFlower M k := by
  obtain ⟨I,f,hf⟩ := h
  have outside := fun a => (hf a).1
  refine ⟨fun a => insert (f a) I, I, ?_, fun a => (hf a).2, ?_⟩
  · intro a b h
    apply f.injective
    have hh : f a ∈ insert (f b) I := by
      change insert (f a) I = insert (f b) I at h
      rw [← h]
      exact Set.mem_insert _ _
    exact hh.elim id (fun ha => False.elim (outside a ha))
  · intro a b hab
    ext x
    have hne : f a ≠ f b := fun he => hab (f.injective he)
    simp only [Set.mem_inter_iff, Set.mem_insert_iff]
    aesop

theorem criterion {M : Matroid α} {k : ℕ} (hk : 2 ≤ k) :
    HasFlower M k ↔ ∃ D : Set α, M.IsCocircuit D ∧ Nonempty (Fin k ↪ D) := by
  refine ⟨flower_to_cocircuit hk, ?_⟩
  rintro ⟨D,hD,⟨f⟩⟩
  exact singletons_to_flower (cocircuit_to_singletons hD f)

theorem singleton_criterion {M : Matroid α} {k : ℕ} (hk : 2 ≤ k) :
    HasFlower M k ↔ HasSingletonFlower M k := by
  refine ⟨fun h => ?_, singletons_to_flower⟩
  obtain ⟨D,hD,⟨f⟩⟩ := flower_to_cocircuit hk h
  exact cocircuit_to_singletons hD f

noncomputable def completions [Fintype α] (M : Matroid α) (S : Finset α) :
    Finset (Finset α) := by
  classical
  exact Finset.univ.filter fun B : Finset α => M.IsBase (B : Set α) ∧ S ⊆ B

theorem base_count [Fintype α] {M : Matroid α} {d : ℕ} (hd : 1 ≤ d)
    (hfree : ¬ HasFlower M (d + 1)) {R : Finset α} (hR : M.IsBase (R : Set α)) :
    (completions M ∅).card ≤ d ^ R.card := by
  classical
  have mem {S B : Finset α} : B ∈ completions M S ↔ M.IsBase (B : Set α) ∧ S ⊆ B := by
    simp [completions]
  have size {B : Finset α} (hB : M.IsBase (B : Set α)) : B.card = R.card := by
    simpa using hB.ncard_eq_ncard_of_isBase hR
  have cap {D : Set α} (hD : M.IsCocircuit D) : D.toFinset.card ≤ d := by
    by_contra! h
    have h' : d + 1 ≤ Fintype.card D := by simpa using h
    exact hfree ((criterion (by omega)).2 ⟨D,hD,
      ⟨(Fin.castLEEmb h').trans (Fintype.equivFin D).symm.toEmbedding⟩⟩)
  have bound (l : ℕ) (S : Finset α) (hS : S.card + l = R.card) :
      (completions M S).card ≤ d^l := by
    induction l generalizing S with
    | zero =>
      rw [pow_zero, Finset.card_le_one_iff]
      have only (B : Finset α) (hb : B ∈ completions M S) : S = B := by
        obtain ⟨hB, hSB⟩ := mem.mp hb
        exact Finset.eq_of_subset_of_card_le hSB (by rw [size hB, ← hS, Nat.add_zero])
      intro X Y hX hY
      exact (only _ hX).symm.trans (only _ hY)
    | succ l ih =>
      rcases (completions M S).eq_empty_or_nonempty with h | ⟨B,hb⟩
      · simp [h]
      obtain ⟨hB,hSB⟩ := mem.mp hb
      obtain ⟨e,he,heS⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show S.card < B.card by rw [size hB, ← hS]; omega)
      let D := M.E \ M.closure ((B : Set α) \ {e})
      have hD : M.IsCocircuit D := hB.compl_closure_sdiff_singleton_isCocircuit he
      have avoids {x : α} (hx : x ∈ D.toFinset) : x ∉ S := by
        have hh : x ∈ D := Set.mem_toFinset.mp hx
        exact fun hs => hh.2 ((M.subset_closure _
          (Set.sdiff_subset.trans hB.subset_ground)) ⟨hSB hs, fun h => heS (h ▸ hs)⟩)
      let child (x : α) := completions M (insert x S)
      have cover : completions M S ⊆ D.toFinset.biUnion child := by
        intro X hX
        obtain ⟨hbX,hsX⟩ := mem.mp hX
        obtain ⟨x,hxD,hxX⟩ := (Matroid.isCocircuit_iff_minimal.mp hD).prop X hbX
        exact Finset.mem_biUnion.mpr ⟨x,Set.mem_toFinset.mpr hxD,
          mem.mpr ⟨hbX,Finset.insert_subset hxX hsX⟩⟩
      calc
        (completions M S).card ≤ (D.toFinset.biUnion child).card := Finset.card_le_card cover
        _ ≤ ∑ x ∈ D.toFinset, (child x).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ D.toFinset, d^l := Finset.sum_le_sum fun x hx => ih (insert x S)
          (by rw [Finset.card_insert_of_notMem (avoids hx)]; omega)
        _ = D.toFinset.card * d^l := Finset.sum_const_nat (fun _ _ => rfl)
        _ ≤ d * d^l := by
          apply Nat.mul_le_mul_right
          simpa only [Set.toFinset_card, ← Nat.card_eq_fintype_card] using (cap hD)
        _ = d^(l+1) := by rw [pow_succ, Nat.mul_comm]
  exact bound R.card ∅ (by simp)

noncomputable def grid (r d : ℕ) : Matroid (Fin r × Fin d) :=
  (Matroid.freeOn (univ : Set (Fin r))).comapOn univ Prod.fst

theorem grid_base {r d : ℕ} (hd : 0 < d) {B : Set (Fin r × Fin d)} :
    (grid r d).IsBase B ↔ ∃ f : Fin r → Fin d, B = univ.graphOn f := by
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hs : Set.SurjOn (Prod.fst : Fin r × Fin d → Fin r) univ
      (Matroid.freeOn (univ : Set (Fin r))).E := fun x _ => ⟨(x,⟨0,hd⟩), trivial, rfl⟩
  rw [grid, Matroid.comapOn_isBase_iff_of_surjOn hs]
  simp only [Matroid.freeOn_isBase_iff, subset_univ, and_true]
  constructor
  · rintro ⟨h,hf⟩
    simpa only [h] using Set.exists_eq_graphOn_image_fst.mpr hf
  · rintro ⟨f,rfl⟩
    exact ⟨Set.image_fst_graphOn _ _, Set.fst_injOn_graph⟩

theorem grid_base_size {r d : ℕ} (hd : 0 < d) {B : Set (Fin r × Fin d)}
    (hB : (grid r d).IsBase B) : B.ncard = r := by
  obtain ⟨f,rfl⟩ := (grid_base hd).mp hB
  simp

theorem grid_count {r d : ℕ} (hd : 0 < d) :
    Nat.card {B : Set (Fin r × Fin d) // (grid r d).IsBase B} = d^r := by
  let g (f : Fin r → Fin d) : {B : Set (Fin r × Fin d) // (grid r d).IsBase B} :=
    ⟨univ.graphOn f, (grid_base hd).mpr ⟨f,rfl⟩⟩
  have bij : Function.Bijective g := by
    refine ⟨fun a b h => Set.graphOn_univ_injective (congrArg Subtype.val h), ?_⟩
    intro B
    obtain ⟨f,hf⟩ := (grid_base hd).mp B.property
    exact ⟨f, Subtype.ext hf.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective g bij), Nat.card_eq_fintype_card]
  simp

theorem grid_free (r d : ℕ) (hd : 0 < d) : ¬ HasFlower (grid r d) (d+1) := by
  rintro ⟨B,K,hinj,hB,hK⟩
  choose f hf using fun i => (grid_base hd).mp (hB i)
  let i : Fin (d+1) := ⟨0,by omega⟩
  let j : Fin (d+1) := ⟨1,by omega⟩
  have hcore (a : Fin (d+1)) : K ⊆ B a := by
    by_cases h : a = i
    · subst a
      exact (hK i j (by simp [i,j])).symm.subset.trans Set.inter_subset_left
    · exact (hK a i h).symm.subset.trans Set.inter_subset_left
  suffices h : f i = f j by
    exact (show i ≠ j by simp [i,j]) (hinj (by rw [hf i, hf j, h]))
  funext t
  obtain ⟨u,v,huv,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a => f a t) (by simp)
  have hu : (t, f u t) ∈ B u := by simp [hf u]
  have hv : (t, f u t) ∈ B v := by simp [hf v, heq]
  have hmem : (t, f u t) ∈ K := (hK u v huv) ▸ (show _ ∈ B u ∩ B v from ⟨hu,hv⟩)
  have hi := hcore i hmem
  have hj := hcore j hmem
  simp only [hf, Set.mem_graphOn, mem_univ, true_and] at hi hj
  exact hi.trans hj.symm

end BaseSunflower
