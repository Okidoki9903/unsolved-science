import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.NumberTheory.Divisors
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators
open Subgroup

namespace ExponentCount

theorem strict_noncyclic_bound (G : Type*) [Group G] [Fintype G] [Fintype (Subgroup G)]
    (hn : ¬ IsCyclic G) :
    2 * Monoid.exponent G < ∑ H : Subgroup G, Monoid.exponent H := by
  classical
  let C := {H : Subgroup G // IsCyclic H}
  let : Fintype C := Fintype.ofFinite C
  let (H : C) : Fintype H.1 := Fintype.ofFinite H.1
  let f (x : G) : Σ H : C, H.1 :=
    ⟨⟨zpowers x, Subgroup.isCyclic_zpowers x⟩, ⟨x, mem_zpowers x⟩⟩
  have hf : Function.Injective f := by
    intro x y eq
    exact congrArg (fun p : Σ H : C, H.1 => p.2.1) eq
  have : Nontrivial G := by
    rcases subsingleton_or_nontrivial G with h | h
    · exact (hn isCyclic_of_subsingleton).elim
    · exact h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let H₀ : C := ⟨zpowers g, Subgroup.isCyclic_zpowers g⟩
  let missed : Σ H : C, H.1 := ⟨H₀, ⟨1, H₀.1.one_mem⟩⟩
  have not_surj : ¬ Function.Surjective f := by
    intro surj
    obtain ⟨x, hx⟩ := surj missed
    have h1 : x = 1 := congrArg (fun p : Σ H : C, H.1 => p.2.1) hx
    have hH : zpowers (1 : G) = zpowers g := by
      subst x
      exact congrArg (fun p : Σ H : C, H.1 => p.1.1) hx
    exact (zpowers_ne_bot.mpr hg) (hH.symm.trans zpowers_one_eq_bot)
  have strict := Fintype.card_lt_of_injective_not_surjective f hf not_surj
  rw [Fintype.card_sigma] at strict
  have exp_sum : (∑ H : C, Monoid.exponent H.1) = ∑ H : C, Fintype.card H.1 := by
    apply Finset.sum_congr rfl
    intro H _
    have : IsCyclic H.1 := H.2
    rw [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card]
  rw [← exp_sum] at strict
  have e_le : Monoid.exponent G ≤ Fintype.card G :=
    Nat.le_of_dvd Fintype.card_pos Group.exponent_dvd_card
  have not_cyclic_top : ¬ IsCyclic (⊤ : Subgroup G) := by
    intro h
    exact hn ((Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).isCyclic.mp h)
  let P : Subgroup G → Prop := fun H => IsCyclic H
  have connect : (∑ H : C, Monoid.exponent H.1) =
      ∑ H ∈ Finset.univ.filter P, Monoid.exponent H :=
    (Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun x => by simp) (fun H : Subgroup G => Monoid.exponent H)).symm
  have top_not : (⊤ : Subgroup G) ∉ Finset.univ.filter P := by simpa [P] using not_cyclic_top
  have sum_more :
      Monoid.exponent (⊤ : Subgroup G) + (∑ H ∈ Finset.univ.filter P, Monoid.exponent H) ≤
        ∑ H : Subgroup G, Monoid.exponent H := by
    rw [← Finset.sum_insert (f := fun H : Subgroup G => Monoid.exponent H) top_not]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [← connect, Monoid.exponent_eq_of_mulEquiv (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G)] at sum_more
  omega

@[instance_reducible] noncomputable def subgroupFintype (G : Type*) [Group G] [Fintype G] : Fintype (Subgroup G) := by
  classical
  exact Fintype.ofInjective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective

theorem sum_exponents_of_cyclic (G : Type*) [Group G] [Fintype G] [Fintype (Subgroup G)]
    [IsCyclic G] :
    (∑ H : Subgroup G, Monoid.exponent H) = ∑ d ∈ (Nat.card G).divisors, d := by
  classical
  apply Finset.sum_bij (f := fun H : Subgroup G => Monoid.exponent H)
    (g := fun d : ℕ => d) (fun H _ => Nat.card H)
  · intro H _
    exact Nat.mem_divisors.mpr ⟨H.card_subgroup_dvd_card, Nat.card_pos.ne'⟩
  · intro H _ K _ same
    exact IsCyclic.subgroup_eq_iff_card_eq.mpr same
  · intro d hd
    obtain ⟨divides, nonzero⟩ := Nat.mem_divisors.mp hd
    obtain ⟨g, gen⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
    refine ⟨zpowers (g ^ (Nat.card G / d)), Finset.mem_univ _, ?_⟩
    rw [Nat.card_zpowers, orderOf_pow, gen, Nat.gcd_eq_right (Nat.div_dvd_of_dvd divides),
      Nat.div_div_self divides nonzero]
  · intro H _
    exact IsCyclic.exponent_eq_card

theorem classification (G : Type*) [Group G] [Fintype G] :
    letI := subgroupFintype G
    (∑ H : Subgroup G, Monoid.exponent H) ≤ 2 * Monoid.exponent G ↔
      IsCyclic G ∧ (∑ d ∈ (Nat.card G).divisors, d) ≤ 2 * Nat.card G := by
  classical
  let : Fintype (Subgroup G) := subgroupFintype G
  change (∑ H : Subgroup G, Monoid.exponent H) ≤ 2 * Monoid.exponent G ↔ _
  constructor
  · intro h
    have cyc : IsCyclic G := by
      by_contra hn
      exact (not_lt_of_ge h) (strict_noncyclic_bound G hn)
    rw [sum_exponents_of_cyclic, IsCyclic.exponent_eq_card] at h
    exact ⟨cyc, h⟩
  · rintro ⟨cyc, h⟩
    rwa [sum_exponents_of_cyclic, IsCyclic.exponent_eq_card]

theorem divisor_sum_bound_of_dvd {m n : ℕ} (hn : n ≠ 0) (divides : m ∣ n)
    (h : (∑ d ∈ n.divisors, d) ≤ 2*n) : (∑ d ∈ m.divisors, d) ≤ 2*m := by
  obtain ⟨k, hk⟩ := divides
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by intro h0; simp [h0] at hk; exact hn hk)
  have inj : Function.Injective (fun d : ℕ => k*d) := fun _ _ hEq => Nat.eq_of_mul_eq_mul_left hk0 hEq
  have incl : m.divisors.image (fun d => k*d) ⊆ n.divisors := by
    rintro _ hmem
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hmem
    refine Nat.mem_divisors.mpr ⟨?_, hn⟩
    rw [hk, Nat.mul_comm m k]
    exact Nat.mul_dvd_mul_left k (Nat.mem_divisors.mp hd).1
  have hsum : k * (∑ d ∈ m.divisors, d) ≤ ∑ d ∈ n.divisors, d := by
    rw [Finset.mul_sum, ← Finset.sum_image (f := fun n : ℕ => n) inj.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_left _ hk0
  calc
    k * (∑ d ∈ m.divisors, d) ≤ 2*n := hsum.trans h
    _ = k * (2*m) := by rw [hk]; ac_rfl


/-- Membership in the class asked about in both printed problems. -/
noncomputable def InClass (G : Type*) [Group G] [Finite G] : Prop :=
  letI := Fintype.ofFinite G
  letI := subgroupFintype G
  (∑ H : Subgroup G, Monoid.exponent H) ≤ 2 * Monoid.exponent G

theorem inClass_iff (G : Type*) [Group G] [Finite G] :
    InClass G ↔ IsCyclic G ∧ (∑ d ∈ (Nat.card G).divisors, d) ≤ 2 * Nat.card G := by
  let := Fintype.ofFinite G
  exact classification G

/-- Explicit subgroup half of the closure question. -/
theorem closed_subgroups (G : Type*) [Group G] [Finite G] (hG : InClass G)
    (H : Subgroup G) : InClass H := by
  obtain ⟨hcyc, hsum⟩ := (inClass_iff G).mp hG
  let := hcyc
  apply (inClass_iff H).mpr
  exact ⟨inferInstance, divisor_sum_bound_of_dvd (Nat.card_pos (α := G)).ne'
    (Subgroup.card_subgroup_dvd_card H) hsum⟩

/-- Every finite homomorphic image of a member also belongs to the class. -/
theorem closed_images (G K : Type*) [Group G] [Group K] [Finite G] [Finite K]
    (hG : InClass G) (f : G →* K) (hf : Function.Surjective f) : InClass K := by
  obtain ⟨hcyc, hsum⟩ := (inClass_iff G).mp hG
  let := hcyc
  apply (inClass_iff K).mpr
  exact ⟨isCyclic_of_surjective f hf, divisor_sum_bound_of_dvd (Nat.card_pos (α := G)).ne'
    (Subgroup.card_dvd_of_surjective hf) hsum⟩

/-- Explicit quotient half of the closure question. -/
theorem closed_quotients (G : Type*) [Group G] [Finite G] (hG : InClass G)
    (H : Subgroup G) [H.Normal] : InClass (G ⧸ H) :=
  closed_images G (G ⧸ H) hG (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)

end ExponentCount
