import Mathlib

/-!
# The first half of the Mennink–Preneel sum-capture conjecture is false

Source entry: E. Andreeva, B. Mennink, B. Preneel, *Open problems in hash function security*,
Des. Codes Cryptogr. 77 (2015), Sect. 5 "Sum-Capture Problem".  The exact statement formalized is
Conjecture 5.3.2 of B. Mennink, *Provable Security of Cryptographic Hash Functions* (PhD thesis,
KU Leuven, 2013), for the CRYPTO 2012 paper "Hash functions based on three permutations":

> Let `q ≤ 2^n`, and let `Z` be a set of `q` elements taken uniformly at random from `Z_2^n`.  Let
> `β = max_{|X₁| = |X₂| = q} |{(x₁, x₂, z) ∈ X₁ × X₂ × Z : x₁ ⊕ x₂ = z}|`.  There exists a constant
> `d₁` such that `Pr(β > d₁ q log q) → 0` for `n → ∞` and `q < 2^{n/2}`.  [...]

The second half (`d₂ q^{3/2}`, `q < 2^{2n/3}`) is not considered here.  The first half was recorded
as open by J. Steinberger, *The sum-capture problem for abelian groups* (arXiv:1309.5582).

We prove it is false, in a strong deterministic way: for `q = 2^⌊(n-1)/2⌋ < 2^{n/2}`, for every
constant `d` and all large `n`, **every** set `Z` of `q` vectors has `β > d q log₂ q`
(`every_set_badQ`).  Reason (`dense_subspace`): every such `Z` has `≥ C k` points (`q = 2^k`, any
constant `C`, large `k`) in some `k`-dimensional subspace `W`; then take `X₁ = X₂ = W`.
-/

open Finset Module

namespace SumCapture

section algebra
variable {Q : Type} [AddCommGroup Q] [Module (ZMod 2) Q]

lemma add_self' (x : Q) : x + x = 0 := by
  have : (2 : ZMod 2) • x = 0 := by
    rw [show (2 : ZMod 2) = 0 from rfl, zero_smul]
  rwa [two_smul] at this

lemma mem_span_one {c x : Q} (h : x ∈ Submodule.span (ZMod 2) {c}) : x = 0 ∨ x = c := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  fin_cases a
  · left; exact zero_smul _ _
  · right; exact one_smul _ _

variable [Fintype Q]

/-- A finite `ZMod 2`-space has `2 ^ finrank` elements. -/
lemma card_two : Fintype.card Q = 2 ^ finrank (ZMod 2) Q := by
  have := Module.card_eq_pow_finrank (K := ZMod 2) (V := Q)
  simpa [ZMod.card] using this

lemma finrank_comap_mkQ (W : Submodule (ZMod 2) Q) (U : Submodule (ZMod 2) (Q ⧸ W)) :
    finrank (ZMod 2) (U.comap W.mkQ) = finrank (ZMod 2) U + finrank (ZMod 2) W := by
  have hle : W ≤ U.comap W.mkQ := by
    intro x hx
    simp [Submodule.mem_comap, (Submodule.Quotient.mk_eq_zero W).2 hx]
  have h := LinearMap.finrank_range_add_finrank_ker (W.mkQ.domRestrict (U.comap W.mkQ))
  have h1 : LinearMap.range (W.mkQ.domRestrict (U.comap W.mkQ)) = U := by
    rw [LinearMap.range_domRestrict]
    exact Submodule.map_comap_eq_of_surjective W.mkQ_surjective U
  have h2 : LinearMap.ker (W.mkQ.domRestrict (U.comap W.mkQ))
      = W.comap (U.comap W.mkQ).subtype := by
    ext x
    simp [LinearMap.mem_ker, Submodule.mem_comap]
  rw [h1, h2, (Submodule.comapSubtypeEquivOfLe hle).finrank_eq] at h
  exact h.symm

/-- Subspaces can be enlarged to any intermediate dimension. -/
lemma enlarge (W : Submodule (ZMod 2) Q) (d : ℕ) (h1 : finrank (ZMod 2) W ≤ d)
    (h2 : d ≤ finrank (ZMod 2) Q) :
    ∃ W' : Submodule (ZMod 2) Q, W ≤ W' ∧ finrank (ZMod 2) W' = d := by
  induction d, h1 using Nat.le_induction with
  | base => exact ⟨W, le_rfl, rfl⟩
  | succ d _ ih =>
    obtain ⟨W', hW, hd⟩ := ih (by omega)
    have hne : W' ≠ ⊤ := by
      rintro rfl
      rw [finrank_top] at hd
      omega
    obtain ⟨x, hx⟩ : ∃ x, x ∉ W' := by
      by_contra hcon
      push Not at hcon
      exact hne (eq_top_iff.2 fun x _ => hcon x)
    refine ⟨W' ⊔ Submodule.span (ZMod 2) {x}, hW.trans le_sup_left, ?_⟩
    have hlt : W' < W' ⊔ Submodule.span (ZMod 2) {x} :=
      lt_of_le_of_ne le_sup_left fun he => hx (by
        rw [he]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
    have a := Submodule.finrank_lt_finrank_of_lt hlt
    have b := Submodule.finrank_add_le_finrank_add_finrank W' (Submodule.span (ZMod 2) {x})
    have c : finrank (ZMod 2) (Submodule.span (ZMod 2) {x}) ≤ 1 := by
      have := finrank_span_finset_le_card (R := ZMod 2) ({x} : Finset Q)
      rw [coe_singleton, card_singleton] at this
      exact this
    omega

end algebra

open Classical in
/-- Popular-difference step. -/
lemma popular (Q : Type) [AddCommGroup Q] [Module (ZMod 2) Q] [Fintype Q] (A : Finset Q)
    (h : 2 ≤ A.card) :
    ∃ c : Q, c ≠ 0 ∧ A.card * (A.card - 1)
      ≤ 2 ^ finrank (ZMod 2) Q * (A.filter fun a => a + c ∈ A).card := by
  have hX : A.offDiag.card = A.card * (A.card - 1) := by
    rw [offDiag_card, Nat.mul_sub, mul_one]
  have hpos : 0 < A.card * (A.card - 1) := Nat.mul_pos (by omega) (by omega)
  have hsum : A.offDiag.card
      = ∑ c : Q, (A.offDiag.filter fun p => p.1 + p.2 = c).card :=
    card_eq_sum_card_fiberwise (f := fun p : Q × Q => p.1 + p.2) (t := univ) (by simp)
  have hex : ∃ c ∈ (univ : Finset Q), A.offDiag.card
      ≤ 2 ^ finrank (ZMod 2) Q * (A.offDiag.filter fun p => p.1 + p.2 = c).card := by
    apply exists_le_of_sum_le univ_nonempty
    rw [← mul_sum, ← hsum, sum_const, card_univ, card_two, smul_eq_mul]
  obtain ⟨c, -, hc⟩ := hex
  have hne : (A.offDiag.filter fun p => p.1 + p.2 = c).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro he
    rw [he, hX, card_empty, mul_zero] at hc
    omega
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    obtain ⟨p, hp⟩ := hne
    simp only [mem_filter, mem_offDiag] at hp
    apply hp.1.2.2
    have h3 := congrArg (· + p.2) hp.2
    simpa [add_assoc, add_self'] using h3
  · rw [← hX]
    refine hc.trans (Nat.mul_le_mul_left _ ?_)
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      simp only [coe_filter, mem_offDiag, Set.mem_ofPred_eq] at hp ⊢
      refine ⟨hp.1.1, ?_⟩
      rw [← hp.2, ← add_assoc, add_self', zero_add]
      exact hp.1.2.1
    · rintro ⟨a, b⟩ hp ⟨a', b'⟩ hp' he
      simp only [coe_filter, Set.mem_ofPred_eq] at hp hp' he
      subst he
      have := add_left_cancel (hp.2.trans hp'.2.symm)
      simp [this]

open Classical in
lemma cube (s : ℕ) : ∀ (Q : Type) [AddCommGroup Q] [Module (ZMod 2) Q] [Fintype Q]
    (A : Finset Q) (b g : ℕ), (0 : Q) ∉ A →
    2 ^ finrank (ZMod 2) Q ≤ A.card * 2 ^ b →
    g * 2 ^ (2 ^ s * (b + 1) + s) ≤ 2 ^ finrank (ZMod 2) Q →
    ∃ U : Submodule (ZMod 2) Q, finrank (ZMod 2) U ≤ g + s ∧
      2 ^ s * g ≤ (A.filter (· ∈ U)).card := by
  induction s with
  | zero =>
    intro Q _ _ _ A b g h0 hd hg
    have hgA : g ≤ A.card := by
      have h1 : g * 2 ^ (b + 1) ≤ A.card * 2 ^ b := by
        simpa using hg.trans hd
      have h2 : 0 < 2 ^ b := by positivity
      rw [pow_succ] at h1
      nlinarith
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq hgA
    refine ⟨Submodule.span (ZMod 2) (S : Set Q), ?_, ?_⟩
    · have := finrank_span_finset_le_card (R := ZMod 2) S
      simp only [Set.finrank] at this
      omega
    · rw [pow_zero, one_mul, ← hcard]
      apply card_le_card
      intro x hx
      exact mem_filter.2 ⟨hS hx, Submodule.subset_span hx⟩
  | succ s ih =>
    intro Q _ _ _ A b g h0 hd hg
    rcases Nat.eq_zero_or_pos g with rfl | hgpos
    · exact ⟨⊥, by simp, by simp⟩
    have hA2 : 2 ≤ A.card := by
      have h1 : 2 ^ (b + 1) ≤ 2 ^ (2 ^ (s + 1) * (b + 1) + (s + 1)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        have : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
        nlinarith
      have h2 : 2 ^ (b + 1) ≤ A.card * 2 ^ b := by
        calc 2 ^ (b + 1) ≤ 2 ^ (2 ^ (s + 1) * (b + 1) + (s + 1)) := h1
          _ ≤ g * 2 ^ (2 ^ (s + 1) * (b + 1) + (s + 1)) := Nat.le_mul_of_pos_left _ hgpos
          _ ≤ _ := hg.trans hd
      have h3 : 0 < 2 ^ b := by positivity
      rw [pow_succ] at h2
      nlinarith
    obtain ⟨c, hc0, hc⟩ := popular Q A hA2
    set B := A.filter fun a => a + c ∈ A with hB
    set L := Submodule.span (ZMod 2) {c} with hL
    have hLr : finrank (ZMod 2) L = 1 := finrank_span_singleton hc0
    let _ : Fintype (Q ⧸ L) := Fintype.ofFinite _
    set A1 : Finset (Q ⧸ L) := B.image L.mkQ with hA1
    have hmk : ∀ x y : Q, L.mkQ x = L.mkQ y → x = y ∨ x = y + c := by
      intro x y hxy
      have : x - y ∈ L := (Submodule.Quotient.eq L).1 hxy
      rcases mem_span_one this with h | h
      · left; exact sub_eq_zero.1 h
      · right; rw [← h]; abel
    have hD : finrank (ZMod 2) (Q ⧸ L) + 1 = finrank (ZMod 2) Q := by
      rw [← hLr]; exact Submodule.finrank_quotient_add_finrank L
    have hB2 : B.card ≤ 2 * A1.card := by
      apply card_le_mul_card_image
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      calc (B.filter fun a => L.mkQ a = L.mkQ x).card ≤ ({x, x + c} : Finset Q).card := by
            apply card_le_card
            intro z hz
            rcases hmk z x (mem_filter.1 hz).2 with h | h <;> simp [h]
        _ ≤ 2 := card_le_two
    have hdens : 2 ^ finrank (ZMod 2) (Q ⧸ L) ≤ A1.card * 2 ^ (2 * b + 1) := by
      set D := finrank (ZMod 2) (Q ⧸ L)
      rw [← hD] at hc hd
      have e1 : A.card * A.card ≤ 2 * (A.card * (A.card - 1)) := by
        obtain ⟨t, ht⟩ : ∃ t, A.card = t + 2 := ⟨A.card - 2, by omega⟩
        rw [ht, show t + 2 - 1 = t + 1 from rfl]
        nlinarith
      have e2 : A.card * A.card ≤ 4 * (2 ^ (D + 1) * A1.card) := by
        have := Nat.mul_le_mul_left (2 ^ (D + 1)) hB2
        nlinarith
      have e3 : 2 ^ (D + 1) * 2 ^ (D + 1) ≤ (A.card * A.card) * (2 ^ b * 2 ^ b) := by
        calc _ ≤ (A.card * 2 ^ b) * (A.card * 2 ^ b) := Nat.mul_le_mul hd hd
          _ = _ := by ring
      have e4 : 2 ^ (D + 1) * 2 ^ (D + 1)
          ≤ 2 ^ (D + 1) * (4 * A1.card * (2 ^ b * 2 ^ b)) := by
        calc _ ≤ (A.card * A.card) * (2 ^ b * 2 ^ b) := e3
          _ ≤ (4 * (2 ^ (D + 1) * A1.card)) * (2 ^ b * 2 ^ b) := Nat.mul_le_mul_right _ e2
          _ = _ := by ring
      have e5 := Nat.le_of_mul_le_mul_left e4 (by positivity)
      have e6 : (2 : ℕ) ^ (2 * b + 1) = 2 * (2 ^ b * 2 ^ b) := by ring
      rw [e6]
      rw [pow_succ] at e5
      nlinarith
    have h01 : (0 : Q ⧸ L) ∉ A1 := by
      intro h
      obtain ⟨x, hx, hx0⟩ := mem_image.1 h
      have hxL : x ∈ L := (Submodule.Quotient.mk_eq_zero L).1 hx0
      obtain ⟨hxA, hxc⟩ := mem_filter.1 hx
      rcases mem_span_one hxL with h | h
      · exact h0 (h ▸ hxA)
      · rw [h, add_self'] at hxc
        exact h0 hxc
    have hg1 : g * 2 ^ (2 ^ s * (2 * b + 1 + 1) + s) ≤ 2 ^ finrank (ZMod 2) (Q ⧸ L) := by
      rw [← hD] at hg
      have e : 2 ^ (s + 1) * (b + 1) + (s + 1) = (2 ^ s * (2 * b + 1 + 1) + s) + 1 := by ring
      rw [e, pow_succ, pow_succ, ← mul_assoc] at hg
      exact Nat.le_of_mul_le_mul_right hg (by norm_num)
    obtain ⟨U1, hU1, hU1c⟩ := ih (Q ⧸ L) A1 (2 * b + 1) g h01 hdens hg1
    refine ⟨U1.comap L.mkQ, ?_, ?_⟩
    · rw [finrank_comap_mkQ, hLr]; omega
    · set S := (A.filter (· ∈ U1.comap L.mkQ)).filter (fun x => L.mkQ x ∈ A1) with hS
      have hfib := card_eq_sum_card_fiberwise (f := L.mkQ) (s := S)
        (t := A1.filter (· ∈ U1)) (by
          intro x hx
          simp only [hS, mem_coe, mem_filter, Submodule.mem_comap] at hx
          simp only [mem_coe, mem_filter]
          exact ⟨hx.2, hx.1.2⟩)
      have hge : (A1.filter (· ∈ U1)).card * 2 ≤ S.card := by
        rw [hfib]
        have := card_nsmul_le_sum (A1.filter (· ∈ U1))
          (fun y => (S.filter fun x => L.mkQ x = y).card) 2 (by
            intro y hy
            obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
            obtain ⟨x, hx, rfl⟩ := mem_image.1 hy1
            obtain ⟨hxA, hxc⟩ := mem_filter.1 hx
            have hcL : L.mkQ c = 0 :=
              (Submodule.Quotient.mk_eq_zero L).2 (Submodule.mem_span_singleton_self c)
            have hxc' : L.mkQ (x + c) = L.mkQ x := by rw [map_add, hcL, add_zero]
            have hpair : ({x, x + c} : Finset Q) ⊆ S.filter fun z => L.mkQ z = L.mkQ x := by
              intro z hz
              rw [mem_insert, mem_singleton] at hz
              simp only [hS, mem_filter, Submodule.mem_comap]
              rcases hz with rfl | rfl
              · exact ⟨⟨⟨hxA, hy2⟩, hy1⟩, rfl⟩
              · rw [hxc']; exact ⟨⟨⟨hxc, hy2⟩, hy1⟩, rfl⟩
            calc 2 = ({x, x + c} : Finset Q).card := by
                  rw [card_pair]; intro he; exact hc0 (by simpa using he.symm)
              _ ≤ _ := card_le_card hpair)
        simpa using this
      have hSle : S.card ≤ (A.filter (· ∈ U1.comap L.mkQ)).card := card_le_card (filter_subset _ _)
      calc 2 ^ (s + 1) * g = (2 ^ s * g) * 2 := by ring
        _ ≤ _ := (Nat.mul_le_mul_right 2 hU1c).trans (hge.trans hSle)

open Classical in
/-- One stage: grow a subspace `W` by `g + s` dimensions, gaining `2 ^ s * g` points of `Z`. -/
lemma stage (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Z : Finset V) (k p s g : ℕ) (hZ : 2 ^ k ≤ Z.card) (hpk : p < k)
    (W : Submodule (ZMod 2) V)
    (hT : ∀ V' : Submodule (ZMod 2) V, finrank (ZMod 2) V' ≤ finrank (ZMod 2) W + 1 →
      (Z.filter (· ∈ V')).card ≤ 2 ^ p)
    (b : ℕ) (hb : finrank (ZMod 2) V + p + 1 ≤ k + b + finrank (ZMod 2) W)
    (hg : g * 2 ^ (2 ^ s * (b + 1) + s) * 2 ^ finrank (ZMod 2) W ≤ 2 ^ finrank (ZMod 2) V) :
    ∃ U : Submodule (ZMod 2) V, finrank (ZMod 2) U ≤ finrank (ZMod 2) W + g + s ∧
      (Z.filter (· ∈ W)).card + 2 ^ s * g ≤ (Z.filter (· ∈ U)).card := by
  let _ : Fintype (V ⧸ W) := Fintype.ofFinite _
  set A0 : Finset (V ⧸ W) := Z.image W.mkQ with hA0
  set A := A0.erase 0 with hA
  have hD : finrank (ZMod 2) (V ⧸ W) + finrank (ZMod 2) W = finrank (ZMod 2) V :=
    Submodule.finrank_quotient_add_finrank W
  have hZ0 : Z.card ≤ 2 ^ p * A0.card := by
    apply card_le_mul_card_image
    intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.1 hy
    refine le_trans (card_le_card ?_) (hT (W ⊔ Submodule.span (ZMod 2) {x}) ?_)
    · intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      refine mem_filter.2 ⟨hz1, ?_⟩
      have : z - x ∈ W := (Submodule.Quotient.eq W).1 hz2
      have h2 : z = (z - x) + x := by abel
      rw [h2]
      exact add_mem (Submodule.mem_sup_left this)
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
    · have h1 := Submodule.finrank_add_le_finrank_add_finrank W (Submodule.span (ZMod 2) {x})
      have h2 : finrank (ZMod 2) (Submodule.span (ZMod 2) {x}) ≤ 1 := by
        have := finrank_span_finset_le_card (R := ZMod 2) ({x} : Finset V)
        rw [coe_singleton, card_singleton] at this
        exact this
      omega
  have hA01 : A0.card ≤ A.card + 1 := by
    have := pred_card_le_card_erase (s := A0) (a := 0)
    rw [← hA] at this
    omega
  have hAk : 2 ^ k ≤ A.card * 2 ^ (p + 1) := by
    have h1 : 2 ^ k ≤ 2 ^ p * (A.card + 1) :=
      (hZ.trans hZ0).trans (Nat.mul_le_mul_left _ hA01)
    have h2 : 2 ^ p * 2 ≤ 2 ^ k := by
      rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hpk
    rw [pow_succ]
    nlinarith
  have hdens : 2 ^ finrank (ZMod 2) (V ⧸ W) ≤ A.card * 2 ^ b := by
    have h1 : 2 ^ finrank (ZMod 2) (V ⧸ W) * 2 ^ (p + 1) ≤ (2 ^ k * 2 ^ b : ℕ) := by
      rw [← pow_add, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ finrank (ZMod 2) (V ⧸ W) * 2 ^ (p + 1) ≤ A.card * 2 ^ b * 2 ^ (p + 1) := by
      calc _ ≤ 2 ^ k * 2 ^ b := h1
        _ ≤ (A.card * 2 ^ (p + 1)) * 2 ^ b := Nat.mul_le_mul_right _ hAk
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_right h2 (by positivity)
  have hg' : g * 2 ^ (2 ^ s * (b + 1) + s) ≤ 2 ^ finrank (ZMod 2) (V ⧸ W) := by
    rw [← hD, pow_add 2 (finrank (ZMod 2) (V ⧸ W))] at hg
    exact Nat.le_of_mul_le_mul_right hg (by positivity)
  obtain ⟨U1, hU1, hc⟩ := cube s (V ⧸ W) A b g (by simp [hA]) hdens hg'
  refine ⟨U1.comap W.mkQ, by rw [finrank_comap_mkQ]; omega, ?_⟩
  have hWU : W ≤ U1.comap W.mkQ := by
    intro x hx
    have h0 : W.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero W).2 hx
    rw [Submodule.mem_comap, h0]
    exact zero_mem _
  set S := (Z.filter (· ∈ U1.comap W.mkQ)).filter (· ∉ W) with hS
  have hSc : (A.filter (· ∈ U1)).card ≤ S.card := by
    refine le_trans (card_le_card ?_) (card_image_le (s := S) (f := W.mkQ))
    intro y hy
    obtain ⟨hyA, hyU⟩ := mem_filter.1 hy
    obtain ⟨hy0, hyA0⟩ := mem_erase.1 hyA
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hyA0
    refine mem_image.2 ⟨x, ?_, rfl⟩
    simp only [hS, mem_filter, Submodule.mem_comap]
    exact ⟨⟨hx, hyU⟩, fun h => hy0 ((Submodule.Quotient.mk_eq_zero W).2 h)⟩
  have hsplit : (Z.filter (· ∈ W)).card + S.card ≤ (Z.filter (· ∈ U1.comap W.mkQ)).card := by
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro x hx
      rcases mem_union.1 hx with h | h
      · exact mem_filter.2 ⟨(mem_filter.1 h).1, hWU (mem_filter.1 h).2⟩
      · exact (mem_filter.1 h).1
    · rw [disjoint_left]
      intro x h1 h2
      exact (mem_filter.1 h2).2 (mem_filter.1 h1).2
  omega

open Classical in
/-- Iterating the stages through the scales `2 ^ (N - i) * u`. -/
lemma scales (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (Z : Finset V) (k m p u N : ℕ) (hZ : 2 ^ k ≤ Z.card)
    (hV : finrank (ZMod 2) V = 2 * k + m)
    (hu : 2 ^ (N + 1) * u ≤ k) (hu1 : 1 ≤ u) (huN : N ≤ u) (hkp : k ≤ 2 ^ p)
    (hbig : 2 * (p + 2 ^ N * (m + p + 2) + N) ≤ k)
    (hT : ∀ V' : Submodule (ZMod 2) V, finrank (ZMod 2) V' ≤ k →
      (Z.filter (· ∈ V')).card ≤ 2 ^ p) :
    ∀ i ≤ N, ∃ W : Submodule (ZMod 2) V, finrank (ZMod 2) W + 2 ^ (N - i) * u = k ∧
      i * (2 ^ N * u) ≤ 2 * (Z.filter (· ∈ W)).card + 2 * (i * (N * 2 ^ N)) := by
  intro i
  induction i with
  | zero =>
    intro _
    have h1 : 2 ^ N * u ≤ k := by rw [pow_succ] at hu; nlinarith
    obtain ⟨W, -, hW⟩ := enlarge (⊥ : Submodule (ZMod 2) V) (k - 2 ^ N * u) (by simp)
      (by rw [hV]; omega)
    exact ⟨W, by rw [hW, Nat.sub_zero]; omega, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨W, hW, hWc⟩ := ih (by omega)
    obtain ⟨j, hj⟩ : ∃ j, N = i + 1 + j := ⟨N - (i + 1), by omega⟩
    have hNi : N - i = j + 1 := by omega
    have hNi1 : N - (i + 1) = j := by omega
    rw [hNi] at hW
    rw [hNi1]
    have hju : u ≤ 2 ^ j * u := Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨g, hg⟩ : ∃ g, 2 ^ j * u = g + i := ⟨2 ^ j * u - i, by omega⟩
    have hR : 2 ^ (j + 1) * u = 2 * (g + i) := by rw [← hg]; ring
    have hNu : 2 ^ i * (2 ^ (j + 1) * u) = 2 ^ N * u := by rw [hj]; ring
    have hNk : 2 * (2 ^ N * u) ≤ k := by
      calc 2 * (2 ^ N * u) = 2 ^ (N + 1) * u := by ring
        _ ≤ k := hu
    have h2i : 2 ^ i ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
    obtain ⟨U, hU, hUc⟩ := stage V Z k p i g hZ (by omega) W
      (fun V' hV' => hT V' (by omega)) (m + p + 1 + 2 ^ (j + 1) * u)
      (by rw [hV]; omega)
      (by
        rw [hV]
        have hgk : g ≤ 2 ^ p := le_trans (by omega) hkp
        have e1 : 2 ^ i * (m + p + 1 + 2 ^ (j + 1) * u + 1)
            = 2 ^ i * (m + p + 2) + 2 ^ N * u := by
          rw [← hNu]; ring
        have e2 : 2 ^ i * (m + p + 2) ≤ 2 ^ N * (m + p + 2) := Nat.mul_le_mul_right _ h2i
        calc g * 2 ^ (2 ^ i * (m + p + 1 + 2 ^ (j + 1) * u + 1) + i) * 2 ^ finrank (ZMod 2) W
            ≤ 2 ^ p * 2 ^ (2 ^ i * (m + p + 1 + 2 ^ (j + 1) * u + 1) + i)
                * 2 ^ finrank (ZMod 2) W :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hgk)
          _ = 2 ^ (p + (2 ^ i * (m + p + 1 + 2 ^ (j + 1) * u + 1) + i)
                + finrank (ZMod 2) W) := by rw [pow_add 2 (p + _), pow_add 2 p]
          _ ≤ 2 ^ (2 * k + m) := Nat.pow_le_pow_right (by norm_num) (by rw [e1]; omega))
    obtain ⟨W', hWW', hW'⟩ := enlarge U (k - 2 ^ j * u) (by omega) (by rw [hV]; omega)
    refine ⟨W', by omega, ?_⟩
    have hmono : (Z.filter (· ∈ U)).card ≤ (Z.filter (· ∈ W')).card := by
      apply card_le_card
      intro x hx
      exact mem_filter.2 ⟨(mem_filter.1 hx).1, hWW' (mem_filter.1 hx).2⟩
    have hgain : 2 ^ N * u = 2 * (2 ^ i * g) + 2 * (2 ^ i * i) := by
      rw [← hNu, hR]; ring
    have hii : 2 ^ i * i ≤ N * 2 ^ N := by
      rw [mul_comm]; exact Nat.mul_le_mul (by omega) h2i
    have x1 : (i + 1) * (2 ^ N * u) = i * (2 ^ N * u) + 2 ^ N * u := by ring
    have x2 : (i + 1) * (N * 2 ^ N) = i * (N * 2 ^ N) + N * 2 ^ N := by ring
    rw [x1, x2]
    omega

open Classical in
/-- **Dense subspace theorem.**  For all constants `C, m` and all large `k`, *every* set of at
least `2 ^ k` vectors in a `ZMod 2`-space of dimension `2 k + m` has at least `C * k` members in
some subspace of dimension `k`. -/
theorem dense_subspace (C m : ℕ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ (V : Type) [AddCommGroup V]
    [Module (ZMod 2) V] [Fintype V], finrank (ZMod 2) V = 2 * k + m →
    ∀ Z : Finset V, 2 ^ k ≤ Z.card →
    ∃ W : Submodule (ZMod 2) V, finrank (ZMod 2) W = k ∧
      C * k ≤ (Z.filter (· ∈ W)).card := by
  set N := 8 * (C + 1) with hN
  set M := 2 ^ N with hM
  set L := 8 * (M + 1) with hL
  have hMpos : 1 ≤ M := Nat.one_le_two_pow
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ℕ, ∀ j ≥ j₀, (C + 1) * (L * (j + 1)) ≤ 2 ^ j := by
    have h1 : Filter.Tendsto (fun j : ℕ => (j : ℝ) ^ 1 / 2 ^ j) Filter.atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num)
    have hc : (0 : ℝ) < 1 / (2 * ((C + 1) * L)) := by
      have : (0 : ℝ) < L := by
        have : 0 < L := by omega
        exact_mod_cast this
      positivity
    obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds hc))
    refine ⟨a + 1, fun j hj => ?_⟩
    have h2 := ha j (by omega)
    have hLr : (0 : ℝ) < L := by
      have : 0 < L := by omega
      exact_mod_cast this
    rw [pow_one, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h2
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    have h3 : ((C : ℝ) + 1) * (L * (j + 1)) ≤ 2 ^ j := by
      have : ((C : ℝ) + 1) * (L * (j + 1)) ≤ j * (2 * ((C + 1) * L)) := by
        have h5 : (0 : ℝ) ≤ ((C : ℝ) + 1) * L := by positivity
        nlinarith
      linarith
    exact_mod_cast h3
  refine ⟨L * (j₀ + 1) + 8 * (M * (m + 2) + N) + 2 * M * (N + 1) + 8 * (N * N * M + N * M)
    + 8 * M * N, ?_⟩
  intro k hk V _ _ _ hV Z hZ
  set p := k / L with hp
  have hLpos : 0 < L := by omega
  have hpL : L * p ≤ k := Nat.mul_div_le k L
  have hkL : k < L * (p + 1) := Nat.lt_mul_div_succ k hLpos
  have hpj : j₀ ≤ p := by
    rw [hp, Nat.le_div_iff_mul_le hLpos]
    nlinarith
  have hCk : (C + 1) * k ≤ 2 ^ p :=
    (Nat.mul_le_mul_left _ hkL.le).trans (hj₀ p hpj)
  by_contra hcon
  push Not at hcon
  have hT : ∀ V' : Submodule (ZMod 2) V, finrank (ZMod 2) V' ≤ k →
      (Z.filter (· ∈ V')).card < C * k := by
    intro V' hV'
    obtain ⟨W', h1, h2⟩ := enlarge V' k hV' (by rw [hV]; omega)
    refine lt_of_le_of_lt (card_le_card ?_) (hcon W' h2)
    intro x hx
    exact mem_filter.2 ⟨(mem_filter.1 hx).1, h1 (mem_filter.1 hx).2⟩
  set u := k / (2 * M) with hu
  have huk : 2 * M * u ≤ k := Nat.mul_div_le k (2 * M)
  have huk' : k < 2 * M * (u + 1) := Nat.lt_mul_div_succ k (by omega)
  have huN : N + 1 ≤ u := by
    rw [hu, Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  obtain ⟨W, hW, hWc⟩ := scales V Z k m p u N hZ hV
    (by rw [pow_succ, ← hM]; linarith) (by omega) (by omega)
    (by nlinarith)
    (by
      rw [← hM]
      have h1 : 8 * ((M + 1) * p) ≤ k := by rw [hL] at hpL; linarith
      have h2 : 8 * (M * (m + 2) + N) ≤ k := by omega
      have h3 : 2 * (p + M * (m + p + 2) + N)
          = 2 * ((M + 1) * p) + 2 * (M * (m + 2) + N) := by ring
      rw [h3]; omega)
    (fun V' hV' => by
      have := hT V' hV'
      nlinarith) N le_rfl
  have hfin := hT W (by omega)
  rw [← hM] at hWc
  -- N * (M u) ≤ 2 |Z ∩ W| + 2 N (N M)
  have h1 : 8 * (C + 1) * (M * u) ≤ 2 * (Z.filter (· ∈ W)).card + 2 * (N * (N * M)) := by
    rw [← hN]; exact hWc
  have h2 : (C + 1) * k ≤ (C + 1) * (2 * M * (u + 1)) := Nat.mul_le_mul_left _ huk'.le
  have h3 : 8 * (N * N * M + N * M) ≤ k := by omega
  have h4 : N * M = 8 * ((C + 1) * M) := by rw [hN]; ring
  nlinarith

/-! ## The Mennink–Preneel sum-capture conjecture -/

/-- `Z_2^n`, with bitwise XOR as addition. -/
abbrev Bits (n : ℕ) : Type := Fin n → ZMod 2

/-- The number of `(x₁, x₂, z) ∈ X₁ × X₂ × Z` with `x₁ ⊕ x₂ = z`. -/
def hits {n : ℕ} (X₁ X₂ Z : Finset (Bits n)) : ℕ :=
  ((X₁ ×ˢ X₂ ×ˢ Z).filter fun t => t.1 + t.2.1 = t.2.2).card

/-- `β = max_{|X₁| = |X₂| = q} hits X₁ X₂ Z`. -/
def beta {n : ℕ} (q : ℕ) (Z : Finset (Bits n)) : ℕ :=
  ((univ.powersetCard q) ×ˢ (univ.powersetCard q)).sup fun X => hits X.1 X.2 Z

open Classical in
/-- `Pr(β > d q log q)` when `Z` is a uniformly random `q`-element subset of `Z_2^n`. -/
noncomputable def probSubset (n q : ℕ) (d : ℝ) : ℝ :=
  (((univ : Finset (Bits n)).powersetCard q).filter fun Z =>
      d * (q * Real.logb 2 q) < beta q Z).card / ((univ : Finset (Bits n)).powersetCard q).card

open Classical in
/-- `Pr(β > d q log q)` when `Z = {z₁, …, z_q}` for independent uniform `z_i ∈ Z_2^n`.
Repeated values are counted once in `β`; counting them with multiplicity only makes `β` larger. -/
noncomputable def probIID (n q : ℕ) (d : ℝ) : ℝ :=
  ((univ : Finset (Fin q → Bits n)).filter fun z =>
      d * (q * Real.logb 2 q) < beta q (univ.image z)).card
    / (univ : Finset (Fin q → Bits n)).card

/-- First half of the Mennink–Preneel conjecture: there is a constant `d₁` with
`Pr(β > d₁ q log q) → 0` for `n → ∞` and `q < 2^{n/2}`; `Z` is a random `q`-subset. -/
def ConjectureSubset : Prop :=
  ∃ d : ℝ, ∀ q : ℕ → ℕ, (∀ n, (q n : ℝ) < 2 ^ ((n : ℝ) / 2)) →
    Filter.Tendsto (fun n => probSubset n (q n) d) Filter.atTop (nhds 0)

/-- The same conjecture when the `q` elements of `Z` are drawn independently. -/
def ConjectureIID : Prop :=
  ∃ d : ℝ, ∀ q : ℕ → ℕ, (∀ n, (q n : ℝ) < 2 ^ ((n : ℝ) / 2)) →
    Filter.Tendsto (fun n => probIID n (q n) d) Filter.atTop (nhds 0)

open Classical in
/-- A `k`-dimensional subspace `W` gives `β ≥ 2^k |Z ∩ W|` for `q = 2^k` (take `X₁ = X₂ = W`). -/
lemma beta_ge_subspace {n k : ℕ} (Z : Finset (Bits n)) (W : Submodule (ZMod 2) (Bits n))
    (hW : finrank (ZMod 2) W = k) :
    2 ^ k * (Z.filter (· ∈ W)).card ≤ beta (2 ^ k) Z := by
  set X : Finset (Bits n) := univ.filter (· ∈ W) with hX
  have hXc : X.card = 2 ^ k := by
    have h := card_two (Q := W)
    rw [hW] at h
    rw [← h, hX, Fintype.card_subtype]
  have hle : hits X X Z ≤ beta (2 ^ k) Z :=
    le_sup (f := fun X : Finset (Bits n) × Finset (Bits n) => hits X.1 X.2 Z)
      (b := (X, X)) (by simp [mem_powersetCard, hXc])
  refine le_trans ?_ hle
  rw [← hXc, ← card_product]
  apply card_le_card_of_injOn fun p => (p.1, p.1 + p.2, p.2)
  · rintro ⟨x, z⟩ hp
    simp only [coe_product, Set.mem_prod, mem_coe, hX, mem_filter, mem_univ, true_and] at hp
    simp only [mem_coe, mem_filter, mem_product, hX, mem_univ, true_and]
    refine ⟨⟨hp.1, add_mem hp.1 hp.2.2, hp.2.1⟩, ?_⟩
    rw [← add_assoc, add_self', zero_add]
  · rintro ⟨x, z⟩ _ ⟨x', z'⟩ _ h
    simp only [Prod.mk.injEq] at h
    simp [h.1, h.2.2]

/-- Deterministic form: for `n = 2 k + m`, `q = 2^k` and `k` large, **every** `q`-element set `Z`
satisfies `β > d q log₂ q`. -/
theorem every_set (m : ℕ) (d : ℝ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ Z : Finset (Bits (2 * k + m)),
    Z.card = 2 ^ k →
    d * (((2 ^ k : ℕ) : ℝ) * Real.logb 2 ((2 ^ k : ℕ) : ℝ)) < beta (2 ^ k) Z := by
  classical
  obtain ⟨C, hC⟩ := exists_nat_gt d
  obtain ⟨k₀, h⟩ := dense_subspace C m
  refine ⟨k₀ + 1, fun k hk Z hZ => ?_⟩
  obtain ⟨W, hW, hWc⟩ := h k (by omega) (Bits (2 * k + m)) (by simp) Z hZ.ge
  have h1 := beta_ge_subspace Z W hW
  have h2 : ((2 ^ k * (C * k) : ℕ) : ℝ) ≤ beta (2 ^ k) Z := by
    exact_mod_cast (Nat.mul_le_mul_left _ hWc).trans h1
  refine lt_of_lt_of_le ?_ h2
  have hlog : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
    push_cast
    rw [Real.logb_pow]
    simp
  rw [hlog]
  push_cast
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h3 : (0 : ℝ) < 2 ^ k * k := by positivity
  nlinarith

/-- The query sequence `q(n) = 2^⌊(n-1)/2⌋ < 2^{n/2}` used to refute the conjecture. -/
def badQ (n : ℕ) : ℕ := if n = 0 then 0 else 2 ^ ((n - 1) / 2)

lemma badQ_lt (n : ℕ) : (badQ n : ℝ) < 2 ^ ((n : ℝ) / 2) := by
  unfold badQ
  split_ifs with h
  · subst h; norm_num
  · push_cast
    rw [← Real.rpow_natCast]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    have : 2 * ((n - 1) / 2) < n := by omega
    have : (2 : ℝ) * (((n - 1) / 2 : ℕ) : ℝ) < n := by exact_mod_cast this
    linarith

/-- For every constant `d` and every large `n` (even or odd), **every** set of `badQ n` elements
of `Z_2^n` violates the conjectured bound. -/
theorem every_set_badQ (d : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ Z : Finset (Bits n), Z.card = badQ n →
    d * ((badQ n : ℝ) * Real.logb 2 (badQ n)) < beta (badQ n) Z := by
  obtain ⟨a, ha⟩ := every_set 1 d
  obtain ⟨b, hb⟩ := every_set 2 d
  refine ⟨2 * a + 2 * b + 3, fun n hn => ?_⟩
  have hq : badQ n = 2 ^ ((n - 1) / 2) := by rw [badQ, ite_eq_right (by omega)]
  rw [hq]
  rcases (show n = 2 * ((n - 1) / 2) + 1 ∨ n = 2 * ((n - 1) / 2) + 2 by omega) with h | h
  · generalize (n - 1) / 2 = k at h
    subst h
    exact ha k (by omega)
  · generalize (n - 1) / 2 = k at h
    subst h
    exact hb k (by omega)

lemma badQ_le (n : ℕ) : badQ n ≤ 2 ^ n := by
  unfold badQ
  split_ifs
  · exact Nat.zero_le _
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma card_Bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by
  simp [Bits, ZMod.card]

/-- In the subset model the failure probability is *equal to one* for all large `n`. -/
theorem probSubset_eq_one (d : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, probSubset n (badQ n) d = 1 := by
  obtain ⟨n₀, h⟩ := every_set_badQ d
  refine ⟨n₀, fun n hn => ?_⟩
  unfold probSubset
  rw [filter_true_of_mem fun Z hZ => h n hn Z (mem_powersetCard.1 hZ).2]
  apply div_self
  rw [card_powersetCard, card_univ, card_Bits]
  exact_mod_cast (Nat.choose_pos (badQ_le n)).ne'

/-- In the independent model the failure probability is at least `1/2` for all large `n`. -/
theorem probIID_ge_half (d : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 / 2 ≤ probIID n (badQ n) d := by
  classical
  obtain ⟨n₀, h⟩ := every_set_badQ d
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  set q := badQ n with hq
  have hq2 : 2 * (q * q) ≤ 2 ^ n := by
    rw [hq, badQ, ite_eq_right (by omega), ← pow_add]
    calc 2 * 2 ^ ((n - 1) / 2 + (n - 1) / 2) = 2 ^ ((n - 1) / 2 + (n - 1) / 2 + 1) := by
          rw [pow_succ, mul_comm]
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  set S := (univ : Finset (Fin q → Bits n)).filter fun z =>
      d * (q * Real.logb 2 q) < beta q (univ.image z) with hS
  have hinj : (univ.filter fun z : Fin q → Bits n => Function.Injective z).card
      = (2 ^ n).descFactorial q := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, card_Bits, Fintype.card_fin]
  have hsub : (univ.filter fun z : Fin q → Bits n => Function.Injective z) ⊆ S := by
    intro z hz
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    apply h n (by omega)
    rw [card_image_of_injective _ (mem_filter.1 hz).2, card_univ, Fintype.card_fin]
  have hSc : (2 ^ n).descFactorial q ≤ S.card := hinj ▸ card_le_card hsub
  have hqn : q ≤ 2 ^ n := badQ_le n
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hdf : ((2 : ℝ) ^ n) ^ q ≤ 2 * ((2 ^ n).descFactorial q : ℕ) := by
    have h1 : ((2 ^ n + 1 - q) ^ q : ℕ) ≤ (2 ^ n).descFactorial q :=
      Nat.pow_sub_le_descFactorial _ _
    have h2 : (((2 ^ n - q : ℕ) : ℝ)) ^ q ≤ ((2 ^ n).descFactorial q : ℕ) := by
      exact_mod_cast (Nat.pow_le_pow_left (by omega) q).trans h1
    have h3 : (((2 ^ n - q : ℕ) : ℝ)) = 2 ^ n * (1 + -((q : ℝ) / 2 ^ n)) := by
      rw [Nat.cast_sub hqn]; push_cast; field_simp; ring
    have hqq : (2 : ℝ) * (q * q) ≤ 2 ^ n := by exact_mod_cast hq2
    have hq1 : (q : ℝ) / 2 ^ n ≤ 1 := by
      rw [div_le_one hN]; exact_mod_cast hqn
    have h4 : 1 + (q : ℝ) * -((q : ℝ) / 2 ^ n) ≤ (1 + -((q : ℝ) / 2 ^ n)) ^ q :=
      one_add_mul_le_pow (by linarith) q
    have h5 : (q : ℝ) * ((q : ℝ) / 2 ^ n) ≤ 1 / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hN]; linarith
    rw [h3, mul_pow] at h2
    have h6 : (0 : ℝ) < ((2 : ℝ) ^ n) ^ q := by positivity
    nlinarith
  unfold probIID
  rw [card_univ, Fintype.card_fun, card_Bits, Fintype.card_fin]
  push_cast
  rw [le_div_iff₀ (by positivity)]
  have hSc' : (((2 ^ n).descFactorial q : ℕ) : ℝ) ≤ S.card := by exact_mod_cast hSc
  have : (1 / 2 : ℝ) * (2 ^ n) ^ q ≤ S.card := by linarith
  exact this

/-- **Main theorem (subset model).** The first half of the Mennink–Preneel sum-capture
conjecture (Conjecture 5.3.2 of Mennink's thesis) is false. -/
theorem not_conjectureSubset : ¬ ConjectureSubset := by
  rintro ⟨d, hd⟩
  have ht := hd badQ badQ_lt
  obtain ⟨n₀, h⟩ := probSubset_eq_one d
  have he : ∀ᶠ n in Filter.atTop, probSubset n (badQ n) d < 1 :=
    ht.eventually (gt_mem_nhds one_pos)
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 he
  have h1 := ha (max a n₀) (le_max_left _ _)
  rw [h _ (le_max_right _ _)] at h1
  exact lt_irrefl _ h1

/-- **Main theorem (independent model).** -/
theorem not_conjectureIID : ¬ ConjectureIID := by
  rintro ⟨d, hd⟩
  have ht := hd badQ badQ_lt
  obtain ⟨n₀, h⟩ := probIID_ge_half d
  have he : ∀ᶠ n in Filter.atTop, probIID n (badQ n) d < 1 / 2 :=
    ht.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 he
  have h1 := ha (max a n₀) (le_max_left _ _)
  exact absurd (h _ (le_max_right _ _)) (not_le.2 h1)

/-- Steinberger's formulation at the endpoint `α = 1/2`: in `G = Z_2^{2k}`, for every constant `C`
and all large `k`, **every** `A ⊆ G` with `|A| = |G|^{1/2} = 2^k` has `μ(A) > C |A| log |G|`. -/
theorem steinberger_endpoint (C : ℝ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ A : Finset (Bits (2 * k)),
    A.card = 2 ^ k →
    C * ((A.card : ℝ) * Real.log (Fintype.card (Bits (2 * k)))) < beta A.card A := by
  obtain ⟨k₀, h⟩ := every_set 0 (max C 0 * 2)
  refine ⟨k₀, fun k hk A hA => ?_⟩
  have h1 := h k hk A hA
  rw [hA, card_Bits]
  refine lt_of_le_of_lt ?_ h1
  have e1 : Real.logb 2 ((2 ^ k : ℕ) : ℝ) = k := by
    push_cast
    rw [Real.logb_pow]
    simp
  have e2 : Real.log ((2 ^ (2 * k) : ℕ) : ℝ) = 2 * k * Real.log 2 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  rw [e1, e2]
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hb : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) * (2 * k) := by positivity
  have hm : (0 : ℝ) ≤ max C 0 := le_max_right _ _
  calc C * (((2 ^ k : ℕ) : ℝ) * (2 * k * Real.log 2))
      = C * (((2 ^ k : ℕ) : ℝ) * (2 * k)) * Real.log 2 := by ring
    _ ≤ max C 0 * (((2 ^ k : ℕ) : ℝ) * (2 * k)) * Real.log 2 := by
        apply mul_le_mul_of_nonneg_right _ hl0
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hb
    _ ≤ max C 0 * (((2 ^ k : ℕ) : ℝ) * (2 * k)) * 1 :=
        mul_le_mul_of_nonneg_left hl (by positivity)
    _ = max C 0 * 2 * (((2 ^ k : ℕ) : ℝ) * k) := by ring

end SumCapture
