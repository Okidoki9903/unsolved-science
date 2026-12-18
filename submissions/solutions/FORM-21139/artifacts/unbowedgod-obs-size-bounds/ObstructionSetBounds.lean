import Mathlib.FieldTheory.Cardinality
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# The size of the obstruction sets `OBS_c` for rectangle-free grid colorings

Source: W. Gasarch, "Open Problems About Grid Coloring and The Complexity of Grid Colorings",
SIGACT News 47(3) (2016), Section 3, problem 2:
"We know that 2√c(1 - o(1)) ≤ |OBS_c| ≤ 2c². Bring these bounds closer together."
-/

namespace GridOBS

/-- No rectangle has all four corners of the same color. -/
def RectFree {R K C : Type*} (χ : R → K → C) : Prop :=
  ∀ i i' j j', i ≠ i' → j ≠ j' → ¬ (χ i j = χ i' j ∧ χ i j = χ i j' ∧ χ i j = χ i' j')

/-- `G_{n,m}` is `c`-colorable (Def 1.2). -/
def Colorable (c n m : ℕ) : Prop := ∃ χ : Fin n → Fin m → Fin c, RectFree χ

/-- The obstruction set (Def 1.4): `G_{n,m}` is not `c`-colorable, but every grid properly
contained in it is. -/
def OBS (c : ℕ) : Set (ℕ × ℕ) :=
  {p | ¬ Colorable c p.1 p.2 ∧
    ∀ n m, n ≤ p.1 → m ≤ p.2 → (n, m) ≠ p → Colorable c n m}

/-! ## Basic facts -/

lemma colorable_of {R K C : Type*} [Fintype R] [Fintype K] [Fintype C] {c n m : ℕ}
    (χ : R → K → C) (h : RectFree χ) (hn : n ≤ Fintype.card R) (hm : m ≤ Fintype.card K)
    (hc : Fintype.card C ≤ c) : Colorable c n m := by
  obtain ⟨f⟩ : Nonempty (Fin n ↪ R) := Function.Embedding.nonempty_of_card_le (by simpa using hn)
  obtain ⟨g⟩ : Nonempty (Fin m ↪ K) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  obtain ⟨k⟩ : Nonempty (C ↪ Fin c) := Function.Embedding.nonempty_of_card_le (by simpa using hc)
  refine ⟨fun i j => k (χ (f i) (g j)), ?_⟩
  rintro i i' j j' hi hj ⟨h1, h2, h3⟩
  exact h (f i) (f i') (g j) (g j') (f.injective.ne hi) (g.injective.ne hj)
    ⟨k.injective h1, k.injective h2, k.injective h3⟩

lemma Colorable.mono {c c' n n' m m' : ℕ} (h : Colorable c n m) (hc : c ≤ c') (hn : n' ≤ n)
    (hm : m' ≤ m) : Colorable c' n' m' := by
  obtain ⟨χ, hχ⟩ := h
  exact colorable_of χ hχ (by simpa using hn) (by simpa using hm) (by simpa using hc)

lemma Colorable.symm {c n m : ℕ} (h : Colorable c n m) : Colorable c m n := by
  obtain ⟨χ, hχ⟩ := h
  exact ⟨fun j i => χ i j, fun j j' i i' hj hi ⟨h1, h2, h3⟩ => hχ i i' j j' hi hj ⟨h2, h1, h3⟩⟩

lemma colorable_small {c n : ℕ} (h : n ≤ c) (m : ℕ) : Colorable c n m :=
  colorable_of (R := Fin n) (K := Fin m) (C := Fin n) (fun i _ => i)
    (fun _ _ _ _ hi _ ⟨h1, _, _⟩ => hi h1) (by simp) (by simp) (by simpa using h)

lemma OBS_symm {c : ℕ} {n m : ℕ} (h : (n, m) ∈ OBS c) : (m, n) ∈ OBS c :=
  ⟨fun hc => h.1 hc.symm, fun a b ha hb hne => (h.2 b a hb ha (by
    rintro ⟨⟩; exact hne rfl)).symm⟩

lemma OBS_antichain {c n m n' m' : ℕ} (h : (n, m) ∈ OBS c) (h' : (n', m') ∈ OBS c)
    (hn : n ≤ n') (hm : m ≤ m') : n = n' ∧ m = m' := by
  by_contra hne
  exact h.1 (h'.2 n m hn hm (by rintro ⟨⟩; exact hne ⟨rfl, rfl⟩))

lemma OBS_lt {c n m : ℕ} (h : (n, m) ∈ OBS c) : c < n := by
  by_contra hcon
  exact h.1 (colorable_small (not_lt.1 hcon) m)

/-! ## The counting bound -/

/-- Double counting of pairs of equally colored cells in a column, with the tangent line of
`d ↦ d(d-1)` at `t`. -/
lemma count_bound {c n m : ℕ} (h : Colorable c n m) (t : ℕ) :
    (m : ℤ) * (2 * t * n - t * (t + 1) * c) ≤ c * (n * n - n) := by
  classical
  obtain ⟨χ, hχ⟩ := h
  set T : Finset (Fin m × Fin n × Fin n) :=
    Finset.univ.filter fun p => p.2.1 ≠ p.2.2 ∧ χ p.2.1 p.1 = χ p.2.2 p.1 with hT
  have hup : T.card ≤ c * (n * n - n) := by
    have : T.card ≤ ((Finset.univ : Finset (Fin c)) ×ˢ
        (Finset.univ : Finset (Fin n)).offDiag).card := by
      refine Finset.card_le_card_of_injOn (fun p => (χ p.2.1 p.1, p.2)) ?_ ?_
      · intro p hp
        have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
        simp [hp'.1]
      · rintro ⟨j, i, i'⟩ hp ⟨j', k, k'⟩ hq heq
        have hp' := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
        have hq' := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2
        simp only [Prod.mk.injEq] at heq hp' hq'
        obtain ⟨h1, rfl, rfl⟩ := heq
        by_contra hne
        have hj : j ≠ j' := by rintro rfl; exact hne rfl
        exact hχ i i' j j' hp'.1 hj ⟨hp'.2, h1, h1.trans hq'.2⟩
    simpa [Finset.card_product, Finset.offDiag_card] using this
  set d : Fin m → Fin c → ℕ := fun j a => (Finset.univ.filter fun i => χ i j = a).card with hd
  have hlow : ∑ j, ∑ a, (d j a * d j a - d j a) ≤ T.card := by
    have h1 : T.card = ∑ x : Fin m × Fin c, (T.filter fun p : Fin m × Fin n × Fin n =>
        (p.1, χ p.2.1 p.1) = x).card :=
      Finset.card_eq_sum_card_fiberwise (f := fun p : Fin m × Fin n × Fin n => (p.1, χ p.2.1 p.1))
        (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [h1, ← Finset.univ_product_univ, Finset.sum_product]
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
    rw [hd, ← Finset.offDiag_card]
    refine Finset.card_le_card_of_injOn (fun p => (j, p)) ?_ ?_
    · rintro ⟨i, i'⟩ hp
      simp only [Finset.coe_offDiag, Set.mem_offDiag, Finset.coe_filter, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq] at hp
      simp [hT, hp.1, hp.2.1, hp.2.2]
    · intro p _ q _ hpq
      simpa using hpq
  have hsum : ∀ j, ∑ a, d j a = n := by
    intro j
    have := Finset.card_eq_sum_card_fiberwise (f := fun i => χ i j)
      (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    simpa [hd] using this.symm
  have hcell : ∀ x : ℕ, (2 * t * x - t * (t + 1) : ℤ) ≤ ((x * x - x : ℕ) : ℤ) := by
    intro x
    have hx : x ≤ x * x := Nat.le_mul_self x
    rw [Nat.cast_sub hx]
    push_cast
    have : (0:ℤ) ≤ ((x:ℤ) - t) * ((x:ℤ) - t - 1) := by
      rcases le_or_gt (x:ℤ) t with hle | hgt
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · exact mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hcol : ∀ j, (2 * t * n - t * (t + 1) * c : ℤ) ≤
      ((∑ a, (d j a * d j a - d j a) : ℕ) : ℤ) := by
    intro j
    push_cast [Nat.cast_sum]
    calc (2 * t * n - t * (t + 1) * c : ℤ)
        = ∑ a : Fin c, (2 * t * (d j a : ℤ) - t * (t + 1)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, hsum j]
          simp; ring
      _ ≤ _ := Finset.sum_le_sum fun a _ => hcell (d j a)
  have hfin : (m : ℤ) * (2 * t * n - t * (t + 1) * c) ≤
      ((∑ j, ∑ a, (d j a * d j a - d j a) : ℕ) : ℤ) := by
    rw [Nat.cast_sum]
    calc (m : ℤ) * (2 * t * n - t * (t + 1) * c)
        = ∑ _j : Fin m, (2 * t * n - t * (t + 1) * c : ℤ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ => hcol j
  have hn : n ≤ n * n := Nat.le_mul_self n
  calc (m : ℤ) * (2 * t * n - t * (t + 1) * c) ≤ (T.card : ℤ) :=
        hfin.trans (by exact_mod_cast hlow)
    _ ≤ ((c * (n * n - n) : ℕ) : ℤ) := by exact_mod_cast hup
    _ = c * (n * n - n) := by rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_mul]

/-! ## Upper bounds on `|OBS_c|` -/

lemma col_bound {c s m : ℕ} (hc : 1 ≤ c) (hs : 1 ≤ s) (h : Colorable c ((s + 1) * c) m) :
    m ≤ c ^ 2 + c * (c - 1) / s := by
  have h1 := count_bound h s
  have h2 : (m : ℤ) * s ≤ c * ((s + 1) * c - 1) := by
    have hpos : (0:ℤ) < (s + 1) * c := by positivity
    push_cast at h1
    refine le_of_mul_le_mul_right ?_ hpos
    nlinarith
  obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
  have h3 : (m - (e + 1) ^ 2) * s ≤ (e + 1) * (e + 1 - 1) := by
    rcases le_total m ((e + 1) ^ 2) with hle | hle
    · rw [Nat.sub_eq_zero_of_le hle]; simp
    · zify [hle]
      push_cast at h2
      simp only [Nat.add_sub_cancel]
      push_cast
      nlinarith
  have h4 := (Nat.le_div_iff_mul_le (by omega : 0 < s)).2 h3
  omega

/-- The general upper bound: if `G_{Q,Q}` is `c`-colorable then `OBS_c` is finite and
`|OBS_c| ≤ 2 (s c + (c² + c(c-1)/s + 1 - Q))` for every `s ≥ 1`. -/
theorem obs_upper_general {c s Q : ℕ} (hc : 1 ≤ c) (hs : 1 ≤ s) (hQ : Colorable c Q Q) :
    (OBS c).Finite ∧
      (OBS c).ncard ≤ 2 * (s * c + (c ^ 2 + c * (c - 1) / s + 1 - Q)) := by
  set k := (s + 1) * c with hk
  set M := c ^ 2 + c * (c - 1) / s with hM
  -- facts about members with `n ≤ m`
  have big : ∀ {n m : ℕ}, (n, m) ∈ OBS c → n ≤ m → Q < m := by
    intro n m h hnm
    by_contra hcon
    exact h.1 (hQ.mono le_rfl (hnm.trans (not_lt.1 hcon)) (not_lt.1 hcon))
  have small : ∀ {n m : ℕ}, (n, m) ∈ OBS c → k < n → m ≤ M + 1 := by
    intro n m h hn
    by_contra hcon
    have h1 := h.2 k (M + 1) hn.le (by omega) (by rintro ⟨⟩; omega)
    have h2 := col_bound hc hs h1
    omega
  set T : Finset (ℕ × ℕ) :=
    ((({0, 1} : Finset ℕ) ×ˢ Finset.Ioc c k) ∪ (({2, 3} : Finset ℕ) ×ˢ Finset.Ioc Q (M + 1)))
    with hT
  set f : ℕ × ℕ → ℕ × ℕ := fun p =>
    if p.1 ≤ p.2 then (if p.1 ≤ k then (0, p.1) else (2, p.2))
    else (if p.2 ≤ k then (1, p.2) else (3, p.1)) with hf
  have hmaps : Set.MapsTo f (OBS c) (T : Set (ℕ × ℕ)) := by
    rintro ⟨n, m⟩ h
    have h' := OBS_symm h
    have e1 := OBS_lt h
    have e2 := OBS_lt h'
    simp only [hf]
    split_ifs with a b b
    · simp [hT, e1, b]
    · have := big h a; have := small h (not_le.1 b)
      simp [hT]; omega
    · simp [hT, e2, b]
    · have := big h' (not_le.1 a).le; have := small h' (not_le.1 b)
      simp [hT]; omega
  have hinj : Set.InjOn f (OBS c) := by
    rintro ⟨n, m⟩ h ⟨n', m'⟩ h' heq
    have key1 : n = n' → (n, m) = (n', m') := by
      rintro rfl
      rcases le_total m m' with hm | hm
      · rw [(OBS_antichain h h' le_rfl hm).2]
      · rw [(OBS_antichain h' h le_rfl hm).2]
    have key2 : m = m' → (n, m) = (n', m') := by
      rintro rfl
      rcases le_total n n' with hn | hn
      · rw [(OBS_antichain h h' hn le_rfl).1]
      · rw [(OBS_antichain h' h hn le_rfl).1]
    simp only [hf] at heq
    split_ifs at heq <;> simp only [Prod.mk.injEq] at heq <;>
      first
        | exact key1 heq.2
        | exact key2 heq.2
        | (exfalso; omega)
  have hfin : (T : Set (ℕ × ℕ)).Finite := T.finite_toSet
  refine ⟨Set.Finite.of_injOn hmaps hinj hfin, ?_⟩
  have h1 := Set.ncard_le_ncard_of_injOn f hmaps hinj hfin
  rw [Set.ncard_coe_finset] at h1
  have h2 : T.card ≤ 2 * (s * c) + 2 * (M + 1 - Q) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_product, Nat.card_Ioc, Nat.card_Ioc]
    have e1 : k - c = s * c := by rw [hk, add_mul, one_mul, Nat.add_sub_cancel]
    rw [e1]
    simp
  omega

theorem obs_finite {c : ℕ} (hc : 1 ≤ c) : (OBS c).Finite :=
  (obs_upper_general (s := 1) (Q := 0) hc le_rfl (colorable_small (Nat.zero_le c) 0)).1

/-- The affine plane coloring over a finite field. -/
lemma colorable_field {F : Type*} [Field F] [Fintype F] {c : ℕ} (hc : Fintype.card F ≤ c) :
    Colorable c (Fintype.card F ^ 2) (Fintype.card F ^ 2) := by
  refine colorable_of (R := F × F) (K := F × F) (C := F)
    (fun p l => p.2 - l.1 * p.1 - l.2) ?_ (by simp [sq]) (by simp [sq]) hc
  rintro ⟨x, y⟩ ⟨x', y'⟩ ⟨a, b⟩ ⟨a', b'⟩ hi hj ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  have h4 : (a - a') * (x - x') = 0 := by linear_combination h3 - h1 - h2
  rcases mul_eq_zero.1 h4 with h | h
  · have ha : a = a' := sub_eq_zero.1 h
    subst ha
    exact hj (by rw [show b = b' by linear_combination -h2])
  · have hx : x = x' := sub_eq_zero.1 h
    subst hx
    exact hi (by rw [show y = y' by linear_combination h1])

/-- The affine plane coloring: for a prime power `q ≤ c`, `G_{q²,q²}` is `c`-colorable
(known: Fenner, Gasarch, Glover, Purewal). -/
lemma colorable_primePow {c q : ℕ} (hq : IsPrimePow q) (hqc : q ≤ c) :
    Colorable c (q ^ 2) (q ^ 2) := by
  obtain ⟨F⟩ : Nonempty (Field (Fin q)) := Fintype.nonempty_field_iff.2 (by simpa using hq)
  simpa using @colorable_field (Fin q) F _ c (by simpa using hqc)

/-- **Upper bound.**  For every prime power `q ≤ c` and every `s ≥ 1`,
`|OBS_c| ≤ 2 (s c + ⌊c(c-1)/s⌋ + 1 + (c² - q²))`. -/
theorem obs_upper {c q s : ℕ} (hq : IsPrimePow q) (hqc : q ≤ c) (hs : 1 ≤ s) :
    (OBS c).ncard ≤ 2 * (s * c + c * (c - 1) / s + 1 + (c ^ 2 - q ^ 2)) := by
  have hc : 1 ≤ c := hq.pos.trans_le hqc
  have h := (obs_upper_general hc hs (colorable_primePow hq hqc)).2
  have h2 : q ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hqc 2
  generalize c * (c - 1) / s = K at h ⊢
  omega

/-- The choice `s = ⌊√c⌋`. -/
lemma obs_upper_sqrt {c q : ℕ} (hq : IsPrimePow q) (hqc : q ≤ c) :
    (OBS c).ncard ≤ 4 * c * (Nat.sqrt c + 1) + 2 * (c ^ 2 - q ^ 2) := by
  have hc : 1 ≤ c := hq.pos.trans_le hqc
  set s := Nat.sqrt c with hs
  have hs1 : 1 ≤ s := Nat.sqrt_pos.2 hc
  have h := obs_upper hq hqc hs1
  have h1 : c ≤ s * s + s + s := Nat.sqrt_le_add c
  have h2 : c * (c - 1) / s ≤ (s + 2) * (c - 1) := by
    refine Nat.div_le_of_le_mul ?_
    calc c * (c - 1) ≤ (s * (s + 2)) * (c - 1) := Nat.mul_le_mul_right _ (by nlinarith)
      _ = s * ((s + 2) * (c - 1)) := by ring
  have h3 : (s + 2) * (c - 1) + 1 ≤ (s + 2) * c := by
    obtain ⟨e, rfl⟩ : ∃ e, c = e + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; nlinarith
  have h4 : s * c + (s + 2) * c = 2 * c * (s + 1) := by ring
  calc (OBS c).ncard ≤ 2 * (s * c + c * (c - 1) / s + 1 + (c ^ 2 - q ^ 2)) := h
    _ ≤ 2 * (s * c + (s + 2) * c + (c ^ 2 - q ^ 2)) := by
        generalize c * (c - 1) / s = K at h2 ⊢
        omega
    _ = 4 * c * (s + 1) + 2 * (c ^ 2 - q ^ 2) := by rw [h4]; ring

/-- **Prime powers.**  If `c` is a prime power then `|OBS_c| ≤ 4 c (⌊√c⌋ + 1)`. -/
theorem obs_upper_primePow {c : ℕ} (hc : IsPrimePow c) :
    (OBS c).ncard ≤ 4 * c * (Nat.sqrt c + 1) := by
  simpa using obs_upper_sqrt hc le_rfl

/-- **All `c`.**  `2 |OBS_c| ≤ 3 c² + 8 c (⌊√c⌋ + 1)`, i.e. `|OBS_c| ≤ (3/2 + o(1)) c²`. -/
theorem obs_upper_all {c : ℕ} (hc : 2 ≤ c) :
    2 * (OBS c).ncard ≤ 3 * c ^ 2 + 8 * c * (Nat.sqrt c + 1) := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (c / 2) (by omega)
  have h := obs_upper_sqrt (c := c) hp.isPrimePow (by omega)
  have h3 : c ≤ 2 * p := by omega
  have h4 : c ^ 2 ≤ 4 * p ^ 2 := by nlinarith
  have h5 : 4 * c * (Nat.sqrt c + 1) * 2 = 8 * c * (Nat.sqrt c + 1) := by ring
  omega

/-- **Conditional on prime gaps.**  If for all large `c` there is a prime in `[c - c^θ, c]`, where
`1/2 ≤ θ`, then `|OBS_c| ≤ 12 c^(1+θ)` for all large `c`.  (The case `θ = 0.525` is the
theorem of Baker, Harman and Pintz; it is not formalized here.) -/
theorem obs_upper_of_prime_gaps {θ : ℝ} (hθ : 1 / 2 ≤ θ)
    (hgap : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∃ p : ℕ, p.Prime ∧ p ≤ c ∧ (c : ℝ) - (c : ℝ) ^ θ ≤ p) :
    ∃ c₁ : ℕ, ∀ c : ℕ, c₁ ≤ c → ((OBS c).ncard : ℝ) ≤ 12 * (c : ℝ) ^ (1 + θ) := by
  obtain ⟨c₀, h₀⟩ := hgap
  refine ⟨max c₀ 1, fun c hc => ?_⟩
  obtain ⟨p, hp, hpc, hgap⟩ := h₀ c ((le_max_left _ _).trans hc)
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc1' : (1:ℝ) ≤ c := by exact_mod_cast hc1
  have h := obs_upper_sqrt (c := c) hp.isPrimePow hpc
  have hp2 : p ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hpc 2
  have h' : ((OBS c).ncard : ℝ) ≤ 4 * c * ((Nat.sqrt c : ℕ) + 1) + 2 * ((c:ℝ) ^ 2 - (p:ℝ) ^ 2) := by
    have : ((OBS c).ncard : ℝ) ≤ ((4 * c * (Nat.sqrt c + 1) + 2 * (c ^ 2 - p ^ 2) : ℕ) : ℝ) := by
      exact_mod_cast h
    refine this.trans (le_of_eq ?_)
    push_cast [Nat.cast_sub hp2]; ring
  have hX : (1:ℝ) ≤ (c:ℝ) ^ θ := Real.one_le_rpow hc1' (by linarith)
  have hs : ((Nat.sqrt c : ℕ) : ℝ) ≤ (c:ℝ) ^ θ := by
    have h1 : ((Nat.sqrt c : ℕ) : ℝ) ≤ Real.sqrt c := Real.nat_sqrt_le_real_sqrt
    have h2 : Real.sqrt c ≤ (c:ℝ) ^ θ := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hc1' hθ
    exact h1.trans h2
  have hpow : (c:ℝ) ^ (1 + θ) = c * (c:ℝ) ^ θ := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  rw [hpow]
  set X := (c:ℝ) ^ θ
  have hpc' : (p:ℝ) ≤ c := by exact_mod_cast hpc
  have hd : (c:ℝ) ^ 2 - (p:ℝ) ^ 2 ≤ X * (2 * c) := by
    have e : (c:ℝ) ^ 2 - (p:ℝ) ^ 2 = (c - p) * (c + p) := by ring
    rw [e]
    have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg p
    exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h4 : 4 * (c:ℝ) * ((Nat.sqrt c : ℕ) + 1) ≤ 4 * c * (2 * X) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-! ## The exact criterion for `G_{c+r,m}`, `1 ≤ r ≤ c - 1` -/

/-- A column of the construction: `r` disjoint pairs of rows get `r` distinct colors, and the
remaining `c - r` rows get the remaining `c - r` colors injectively. -/
lemma exists_column {c r : ℕ} {V : Type*} [Fintype V] (hV : Fintype.card V = c + r)
    (hrc : r ≤ c) (u v : Fin r → V) (a : Fin r → Fin c)
    (huv : ∀ i i', u i ≠ v i') (hu : Function.Injective u) (hv : Function.Injective v)
    (ha : Function.Injective a) :
    ∃ f : V → Fin c, ∀ x y, x ≠ y → f x = f y → ∃ i, f x = a i ∧ s(x, y) = s(u i, v i) := by
  classical
  set g : Fin r ⊕ Fin r → V := Sum.elim u v with hg
  have hginj : Function.Injective g :=
    hu.sumElim hv huv
  have card1 : Fintype.card {x : V // ¬ ∃ p, g p = x} = c - r := by
    rw [Fintype.card_subtype_compl]
    have : Fintype.card {x : V // ∃ p, g p = x} = r + r := by
      have h := Set.card_range_of_injective hginj
      simp only [Fintype.card_sum, Fintype.card_fin] at h
      rw [← h]; exact Fintype.card_congr (Equiv.refl _)
    rw [this, hV]; omega
  have card2 : Fintype.card {x : Fin c // ¬ ∃ i, a i = x} = c - r := by
    rw [Fintype.card_subtype_compl]
    have : Fintype.card {x : Fin c // ∃ i, a i = x} = r := by
      have h := Set.card_range_of_injective ha
      simp only [Fintype.card_fin] at h
      refine Eq.trans ?_ h; exact Fintype.card_congr (Equiv.refl _)
    rw [this, Fintype.card_fin]
  obtain ⟨φ⟩ : Nonempty ({x : V // ¬ ∃ p, g p = x} ≃ {x : Fin c // ¬ ∃ i, a i = x}) :=
    ⟨Fintype.equivOfCardEq (card1.trans card2.symm)⟩
  set idx : Fin r ⊕ Fin r → Fin r := Sum.elim id id with hidx
  set f : V → Fin c := fun x =>
    if h : ∃ p, g p = x then a (idx h.choose) else (φ ⟨x, h⟩).1 with hf
  have fin : ∀ p, f (g p) = a (idx p) := by
    intro p
    have h : ∃ q, g q = g p := ⟨p, rfl⟩
    have : h.choose = p := hginj h.choose_spec
    simp only [hf, dite_eq_left h, this]
  have fout : ∀ x (h : ¬ ∃ p, g p = x), f x = (φ ⟨x, h⟩).1 := by
    intro x h; simp only [hf, dite_eq_right h]
  refine ⟨f, fun x y hxy hfxy => ?_⟩
  by_cases hx : ∃ p, g p = x
  · obtain ⟨p, rfl⟩ := hx
    by_cases hy : ∃ p, g p = y
    · obtain ⟨q, rfl⟩ := hy
      rw [fin, fin] at hfxy
      have hidxeq := ha hfxy
      refine ⟨idx p, fin p, ?_⟩
      rcases p with p | p <;> rcases q with q | q <;> simp only [hidx, Sum.elim_inl, Sum.elim_inr,
        id] at hidxeq <;> subst hidxeq
      · exact absurd rfl hxy
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy
    · rw [fin, fout y hy] at hfxy
      exact absurd ⟨_, hfxy⟩ (φ ⟨y, hy⟩).2
  · by_cases hy : ∃ p, g p = y
    · obtain ⟨q, rfl⟩ := hy
      rw [fin, fout x hx] at hfxy
      exact absurd ⟨_, hfxy.symm⟩ (φ ⟨x, hx⟩).2
    · rw [fout x hx, fout y hy] at hfxy
      have := φ.injective (Subtype.ext hfxy)
      exact absurd (congrArg Subtype.val this) hxy

/-- Cutting a sequence of colored pairs into blocks of length `r`, one block per column. -/
lemma colorable_of_seq {c r N : ℕ} {V : Type*} [Fintype V] (hV : Fintype.card V = c + r)
    (hrc : r ≤ c) (u v : ℕ → V) (a : ℕ → Fin c)
    (hself : ∀ t, u t ≠ v t)
    (hwin : ∀ b < N, ∀ i < r, ∀ i' < r, i < i' →
      u (b * r + i) ≠ u (b * r + i') ∧ v (b * r + i) ≠ v (b * r + i') ∧
      u (b * r + i) ≠ v (b * r + i') ∧ v (b * r + i) ≠ u (b * r + i') ∧
      a (b * r + i) ≠ a (b * r + i'))
    (hinj : ∀ t < N * r, ∀ t' < N * r, a t = a t' → s(u t, v t) = s(u t', v t') → t = t') :
    Colorable c (c + r) N := by
  have hcol : ∀ b : Fin N, ∃ f : V → Fin c, ∀ x y, x ≠ y → f x = f y →
      ∃ i : Fin r, f x = a (b * r + i) ∧ s(x, y) = s(u (b * r + i), v (b * r + i)) := by
    intro b
    refine exists_column hV hrc (fun i => u (b * r + i)) (fun i => v (b * r + i))
      (fun i => a (b * r + i)) ?_ ?_ ?_ ?_
    · intro i i'
      rcases lt_trichotomy i.1 i'.1 with h | h | h
      · exact (hwin b b.2 i i.2 i' i'.2 h).2.2.1
      · rw [h]; exact hself _
      · exact (hwin b b.2 i' i'.2 i i.2 h).2.2.2.1.symm
    · intro i i' he
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact (hwin b b.2 i i.2 i' i'.2 h).1 he
      · exact (hwin b b.2 i' i'.2 i i.2 h).1 he.symm
    · intro i i' he
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact (hwin b b.2 i i.2 i' i'.2 h).2.1 he
      · exact (hwin b b.2 i' i'.2 i i.2 h).2.1 he.symm
    · intro i i' he
      by_contra hne
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
      · exact (hwin b b.2 i i.2 i' i'.2 h).2.2.2.2 he
      · exact (hwin b b.2 i' i'.2 i i.2 h).2.2.2.2 he.symm
  choose f hf using hcol
  refine colorable_of (R := V) (K := Fin N) (C := Fin c) (fun x b => f b x) ?_ hV.ge (by simp)
    (by simp)
  rintro x y b b' hxy hb ⟨h1, h2, h3⟩
  simp only at h1 h2 h3
  obtain ⟨i, e1, e2⟩ := hf b x y hxy h1
  obtain ⟨i', e1', e2'⟩ := hf b' x y hxy (h2.symm.trans h3)
  have lt : ∀ (b : Fin N) (i : Fin r), (b : ℕ) * r + i < N * r := fun b i =>
    calc (b : ℕ) * r + i < b * r + r := by have := i.2; omega
      _ = (b + 1) * r := by ring
      _ ≤ N * r := Nat.mul_le_mul_right r b.2
  have ht := hinj _ (lt b i) _ (lt b' i') (by rw [← e1, ← e1', h2]) (by rw [← e2, ← e2'])
  apply hb
  apply Fin.ext
  have hr : 0 < r := i.pos
  have d1 : ((b : ℕ) * r + i) / r = b := by
    rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt i.2, add_zero]
  have d2 : ((b' : ℕ) * r + i') / r = b' := by
    rw [mul_comm, Nat.mul_add_div hr, Nat.div_eq_of_lt i'.2, add_zero]
  rw [← d1, ← d2, ht]

/-- The color of the `t`-th pair, when the pairs repeat with period `E`. -/
def col (c E t : ℕ) : ℕ := (t + t / Nat.lcm E c) % c

lemma col_window {c E t t' : ℕ} (hE : 0 < E) (hlt : t < t') (hd : t' - t + 1 < c) :
    col c E t ≠ col c E t' := by
  intro h
  have hc : 0 < c := by omega
  set L := Nat.lcm E c with hL
  have hLpos : 0 < L := Nat.lcm_pos hE hc
  have hcL : c ≤ L := Nat.le_of_dvd hLpos (Nat.dvd_lcm_right E c)
  have k1 : t / L ≤ t' / L := Nat.div_le_div_right hlt.le
  have k2 : t' / L ≤ t / L + 1 := by
    rw [← Nat.add_div_right t hLpos]
    exact Nat.div_le_div_right (by omega)
  have hmod : t + t / L ≡ t' + t' / L [MOD c] := h
  have hdvd := (Nat.modEq_iff_dvd' (by omega)).1 hmod
  have := Nat.le_of_dvd (by omega) hdvd
  omega

lemma col_inj {c E t t' : ℕ} (hE : 0 < E) (hc : 0 < c) (ht : t < c * E) (ht' : t' < c * E)
    (hmod : t ≡ t' [MOD E]) (hcol : col c E t = col c E t') : t = t' := by
  set L := Nat.lcm E c with hL
  set g := Nat.gcd E c with hg
  have hLpos : 0 < L := Nat.lcm_pos hE hc
  have hgL : L * g = c * E := by rw [mul_comm, hg, hL, Nat.gcd_mul_lcm, mul_comm]
  have hk : t / L < g := Nat.div_lt_of_lt_mul (hgL ▸ ht)
  have hk' : t' / L < g := Nat.div_lt_of_lt_mul (hgL ▸ ht')
  have hcol' : t + t / L ≡ t' + t' / L [MOD c] := hcol
  have hgmod : t ≡ t' [MOD g] := hmod.of_dvd (Nat.gcd_dvd_left E c)
  have hgmod2 : t + t / L ≡ t' + t' / L [MOD g] := hcol'.of_dvd (Nat.gcd_dvd_right E c)
  have hkk : t / L = t' / L :=
    Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel hgmod hgmod2) hk hk'
  rw [hkk] at hcol'
  have hcmod : t ≡ t' [MOD c] := Nat.ModEq.add_right_cancel' _ hcol'
  have hL1 : t ≡ t' [MOD L] := Nat.modEq_and_modEq_iff_modEq_lcm.1 ⟨hmod, hcmod⟩
  have e1 := Nat.div_add_mod t L
  have e2 := Nat.div_add_mod t' L
  have e3 : t % L = t' % L := hL1
  rw [hkk, e3] at e1
  omega

/-- Equality in `ZMod ν` of two naturals at distance less than `ν`. -/
lemma zcast_eq {ν a b : ℕ} (h : (a : ZMod ν) = b) (h1 : a < b + ν) (h2 : b < a + ν) : a = b := by
  have hm := (ZMod.natCast_eq_natCast_iff a b ν).1 h
  rcases le_total a b with hab | hab
  · have := (Nat.modEq_iff_dvd' hab).1 hm
    rcases Nat.eq_zero_or_pos (b - a) with h0 | h0
    · omega
    · have := Nat.le_of_dvd h0 this; omega
  · have := (Nat.modEq_iff_dvd' hab).1 hm.symm
    rcases Nat.eq_zero_or_pos (a - b) with h0 | h0
    · omega
    · have := Nat.le_of_dvd h0 this; omega

/-- Quotients of nearby numbers. -/
lemma div_near {w t t' : ℕ} (hw : 0 < w) (hlt : t < t') (hd : t' - t < w) :
    (t' / w = t / w ∧ t' % w = t % w + (t' - t)) ∨
      (t' / w = t / w + 1 ∧ t' % w + w = t % w + (t' - t)) := by
  have e1 := Nat.div_add_mod t w
  have e2 := Nat.div_add_mod t' w
  have l1 := Nat.mod_lt t hw
  have l2 := Nat.mod_lt t' hw
  have k1 : t / w ≤ t' / w := Nat.div_le_div_right hlt.le
  have k2 : t' / w ≤ t / w + 1 := by
    rw [← Nat.add_div_right t hw]; exact Nat.div_le_div_right (by omega)
  rcases Nat.lt_or_ge (t / w) (t' / w) with h | h
  · right
    have h' : t' / w = t / w + 1 := by omega
    rw [h', mul_add, mul_one] at e2
    exact ⟨h', by omega⟩
  · left
    have h' : t' / w = t / w := by omega
    rw [h'] at e2
    exact ⟨h', by omega⟩

/-- `x ± d` determines `x` modulo an odd number. -/
lemma mod_of_sum {h x x' A B A' B' : ℕ}
    (e : (((A : ℕ) : ZMod (2 * h + 1)) = (A' : ℕ) ∧ ((B : ℕ) : ZMod (2 * h + 1)) = (B' : ℕ)) ∨
      (((A : ℕ) : ZMod (2 * h + 1)) = (B' : ℕ) ∧ ((B : ℕ) : ZMod (2 * h + 1)) = (A' : ℕ)))
    (hs : A + B = 2 * x + (2 * h + 1)) (hs' : A' + B' = 2 * x' + (2 * h + 1)) :
    x ≡ x' [MOD 2 * h + 1] := by
  have hsum : A + B ≡ A' + B' [MOD 2 * h + 1] := by
    rcases e with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact ((ZMod.natCast_eq_natCast_iff _ _ _).1 e1).add ((ZMod.natCast_eq_natCast_iff _ _ _).1 e2)
    · rw [add_comm A' B']
      exact ((ZMod.natCast_eq_natCast_iff _ _ _).1 e1).add ((ZMod.natCast_eq_natCast_iff _ _ _).1 e2)
  rw [hs, hs'] at hsum
  have h2 := Nat.ModEq.add_right_cancel' _ hsum
  refine Nat.ModEq.cancel_left_of_coprime ?_ h2
  have : Nat.Coprime 2 (2 * h + 1) := by
    rw [Nat.coprime_two_left]; exact ⟨h, rfl⟩
  exact this.symm

/-- Odd number of rows. -/
lemma colorable_odd {c r h N : ℕ} (hr : 1 ≤ r) (hrc : r + 1 ≤ c) (hn : c + r = 2 * h + 1)
    (hN : 2 * r * N ≤ c * ((c + r) * (c + r - 1))) : Colorable c (c + r) N := by
  have hh : 0 < h := by omega
  have hc : 0 < c := by omega
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have hNE : N * r ≤ c * ((2 * h + 1) * h) := by
    have e : c * ((c + r) * (c + r - 1)) = 2 * (c * ((2 * h + 1) * h)) := by
      rw [hn, Nat.add_sub_cancel]; ring
    rw [e] at hN
    nlinarith
  set E := (2 * h + 1) * h with hE
  have hEpos : 0 < E := by positivity
  set X : ℕ → ℕ := fun t => t / h with hX
  set D : ℕ → ℕ := fun t => t % h with hD
  have hDl : ∀ t, D t < h := fun t => Nat.mod_lt t hh
  refine colorable_of_seq (V := ZMod (2 * h + 1)) (by rw [ZMod.card, hn]) (by omega)
    (fun t => ((X t + (D t + 1) : ℕ) : ZMod (2 * h + 1)))
    (fun t => ((X t + (2 * h + 1) - (D t + 1) : ℕ) : ZMod (2 * h + 1)))
    (fun t => ⟨col c E t, Nat.mod_lt _ hc⟩) ?_ ?_ ?_
  · intro t he
    have l := hDl t
    have := zcast_eq he (by omega) (by omega)
    omega
  · intro b _ i hi i' hi' hlt
    set t := b * r + i with ht
    set t' := b * r + i' with ht'
    have hcolne : col c E t ≠ col c E t' := col_window hEpos (by omega) (by omega)
    have l1 := hDl t
    have l2 := hDl t'
    -- either `r ≤ h - 1`, or `r = h` and the block is aligned
    have hcase : (X t' = X t ∧ D t < D t') ∨ (X t' = X t + 1 ∧ D t' + 2 ≤ D t) := by
      rcases (by omega : r + 1 ≤ h ∨ r = h) with hrh | hrh
      · rcases div_near hh (show t < t' by omega) (by omega) with ⟨q1, q2⟩ | ⟨q1, q2⟩
        · exact Or.inl ⟨q1, by simp only [hD]; omega⟩
        · exact Or.inr ⟨q1, by simp only [hD]; omega⟩
      · left
        have d1 : X t = b := by
          simp only [hX]
          rw [ht, hrh, mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt (hrh ▸ hi), add_zero]
        have d2 : X t' = b := by
          simp only [hX]
          rw [ht', hrh, mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt (hrh ▸ hi'), add_zero]
        have m1 : D t = i := by
          simp only [hD]
          rw [ht, hrh, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hrh ▸ hi)]
        have m2 : D t' = i' := by
          simp only [hD]
          rw [ht', hrh, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (hrh ▸ hi')]
        rw [d1, d2, m1, m2]
        exact ⟨rfl, hlt⟩
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_⟩
    · rcases hcase with ⟨q, w⟩ | ⟨q, w⟩ <;> rw [q] at he <;>
        (have := zcast_eq he (by omega) (by omega); omega)
    · rcases hcase with ⟨q, w⟩ | ⟨q, w⟩ <;> rw [q] at he <;>
        (have := zcast_eq he (by omega) (by omega); omega)
    · rcases hcase with ⟨q, w⟩ | ⟨q, w⟩ <;> rw [q] at he <;>
        (have := zcast_eq he (by omega) (by omega); omega)
    · rcases hcase with ⟨q, w⟩ | ⟨q, w⟩ <;> rw [q] at he <;>
        (have := zcast_eq he (by omega) (by omega); omega)
    · exact hcolne (congrArg Fin.val he)
  · intro t ht t' ht' ha hst
    have l1 := hDl t
    have l2 := hDl t'
    have hx : X t ≡ X t' [MOD 2 * h + 1] :=
      mod_of_sum (Sym2.eq_iff.1 hst) (by omega) (by omega)
    have hd : D t = D t' := by
      have hx' : ((X t : ℕ) : ZMod (2 * h + 1)) = (X t' : ℕ) :=
        (ZMod.natCast_eq_natCast_iff _ _ _).2 hx
      rcases Sym2.eq_iff.1 hst with ⟨e1, -⟩ | ⟨e1, -⟩
      · have : ((D t + 1 : ℕ) : ZMod (2 * h + 1)) = (D t' + 1 : ℕ) := by
          have e := e1
          rw [Nat.cast_add (X t), Nat.cast_add (X t'), hx'] at e
          exact add_left_cancel e
        have := zcast_eq this (by omega) (by omega)
        omega
      · exfalso
        have : ((D t + 1 : ℕ) : ZMod (2 * h + 1)) = (2 * h + 1 - (D t' + 1) : ℕ) := by
          have e := e1
          rw [Nat.cast_add (X t), Nat.add_sub_assoc (by omega), Nat.cast_add (X t'), hx'] at e
          exact add_left_cancel e
        have := zcast_eq this (by omega) (by omega)
        omega
    refine col_inj hEpos hc (ht.trans_le hNE) (ht'.trans_le hNE) ?_ (congrArg Fin.val ha)
    have hm := (hx.mul_right' h).add_right (D t)
    have e1 : X t * h + D t = t := by rw [mul_comm]; exact Nat.div_add_mod t h
    have e2 : X t' * h + D t = t' := by rw [hd, mul_comm]; exact Nat.div_add_mod t' h
    rwa [e1, e2] at hm

/-- Even number of rows. -/
lemma colorable_even {c r h N : ℕ} (hr : 1 ≤ r) (hrc : r + 1 ≤ c) (hn : c + r = 2 * h + 2)
    (hN : 2 * r * N ≤ c * ((c + r) * (c + r - 1))) : Colorable c (c + r) N := by
  have hrh : r ≤ h := by omega
  have hh : 0 < h := by omega
  have hc : 0 < c := by omega
  have hw : 0 < h + 1 := by omega
  have : NeZero (2 * h + 1) := ⟨by omega⟩
  have hNE : N * r ≤ c * ((2 * h + 1) * (h + 1)) := by
    have e : c * ((c + r) * (c + r - 1)) = 2 * (c * ((2 * h + 1) * (h + 1))) := by
      rw [hn, show 2 * h + 2 - 1 = 2 * h + 1 by omega]; ring
    rw [e] at hN
    nlinarith
  set E := (2 * h + 1) * (h + 1) with hE
  have hEpos : 0 < E := by positivity
  set X : ℕ → ℕ := fun t => t / (h + 1) with hX
  set D : ℕ → ℕ := fun t => t % (h + 1) with hD
  have hDl : ∀ t, D t < h + 1 := fun t => Nat.mod_lt t hw
  set u : ℕ → Option (ZMod (2 * h + 1)) := fun t => some ((X t + D t : ℕ) : ZMod (2 * h + 1))
    with hu
  set v : ℕ → Option (ZMod (2 * h + 1)) := fun t =>
    if D t = 0 then none else some ((X t + (2 * h + 1) - D t : ℕ) : ZMod (2 * h + 1)) with hv
  refine colorable_of_seq (V := Option (ZMod (2 * h + 1)))
    (by rw [Fintype.card_option, ZMod.card, hn]) (by omega) u v
    (fun t => ⟨col c E t, Nat.mod_lt _ hc⟩) ?_ ?_ ?_
  · intro t he
    have l := hDl t
    simp only [hu, hv] at he
    split_ifs at he with h0
    have := zcast_eq (Option.some.inj he) (by omega) (by omega)
    omega
  · intro b _ i hi i' hi' hlt
    set t := b * r + i with ht
    set t' := b * r + i' with ht'
    have hcolne : col c E t ≠ col c E t' := col_window hEpos (by omega) (by omega)
    have l1 := hDl t
    have l2 := hDl t'
    have hcase : (X t' = X t ∧ D t < D t') ∨ (X t' = X t + 1 ∧ D t' + 2 ≤ D t) := by
      rcases div_near hw (show t < t' by omega) (by omega) with ⟨q1, q2⟩ | ⟨q1, q2⟩
      · exact Or.inl ⟨q1, by simp only [hD]; omega⟩
      · exact Or.inr ⟨q1, by simp only [hD]; omega⟩
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_, fun he => ?_⟩
    · simp only [hu] at he
      have he' := Option.some.inj he
      rcases hcase with ⟨q, w⟩ | ⟨q, w⟩ <;> rw [q] at he' <;>
        (have := zcast_eq he' (by omega) (by omega); omega)
    · simp only [hv] at he
      split_ifs at he with h0 h1 h1
      · rcases hcase with ⟨q, w⟩ | ⟨q, w⟩ <;> omega
      · have he' := Option.some.inj he
        rcases hcase with ⟨q, w⟩ | ⟨q, w⟩ <;> rw [q] at he' <;>
          (have := zcast_eq he' (by omega) (by omega); omega)
    · simp only [hu, hv] at he
      split_ifs at he with h0
      have he' := Option.some.inj he
      rcases hcase with ⟨q, w⟩ | ⟨q, w⟩ <;> rw [q] at he' <;>
        (have := zcast_eq he' (by omega) (by omega); omega)
    · simp only [hu, hv] at he
      split_ifs at he with h0
      have he' := Option.some.inj he
      rcases hcase with ⟨q, w⟩ | ⟨q, w⟩ <;> rw [q] at he' <;>
        (have := zcast_eq he' (by omega) (by omega); omega)
    · exact hcolne (congrArg Fin.val he)
  · intro t ht t' ht' ha hst
    have l1 := hDl t
    have l2 := hDl t'
    have hmain : X t ≡ X t' [MOD 2 * h + 1] ∧ D t = D t' := by
      simp only [hu, hv] at hst
      split_ifs at hst with h0 h1 h1
      · -- both pairs contain the point at infinity
        rcases Sym2.eq_iff.1 hst with ⟨e1, -⟩ | ⟨e1, -⟩
        · have e := (ZMod.natCast_eq_natCast_iff _ _ _).1 (Option.some.inj e1)
          rw [h0, h1, add_zero, add_zero] at e
          exact ⟨e, by omega⟩
        · exact absurd e1 (by simp)
      · exfalso
        rcases Sym2.eq_iff.1 hst with ⟨-, e⟩ | ⟨-, e⟩ <;> exact absurd e (by simp)
      · exfalso
        rcases Sym2.eq_iff.1 hst with ⟨-, e⟩ | ⟨e, -⟩ <;> exact absurd e (by simp)
      · have hst' := Sym2.eq_iff.1 hst
        simp only [Option.some.injEq] at hst'
        have hx : X t ≡ X t' [MOD 2 * h + 1] := mod_of_sum hst' (by omega) (by omega)
        refine ⟨hx, ?_⟩
        have hx' : ((X t : ℕ) : ZMod (2 * h + 1)) = (X t' : ℕ) :=
          (ZMod.natCast_eq_natCast_iff _ _ _).2 hx
        rcases hst' with ⟨e1, -⟩ | ⟨e1, -⟩
        · have : ((D t : ℕ) : ZMod (2 * h + 1)) = (D t' : ℕ) := by
            have e := e1
            rw [Nat.cast_add, Nat.cast_add (X t'), hx'] at e
            exact add_left_cancel e
          exact zcast_eq this (by omega) (by omega)
        · exfalso
          have : ((D t : ℕ) : ZMod (2 * h + 1)) = (2 * h + 1 - D t' : ℕ) := by
            have e := e1
            rw [Nat.cast_add, Nat.add_sub_assoc (by omega), Nat.cast_add (X t'), hx'] at e
            exact add_left_cancel e
          have := zcast_eq this (by omega) (by omega)
          omega
    obtain ⟨hx, hd⟩ := hmain
    refine col_inj hEpos hc (ht.trans_le hNE) (ht'.trans_le hNE) ?_ (congrArg Fin.val ha)
    have hm := (hx.mul_right' (h + 1)).add_right (D t)
    have e1 : X t * (h + 1) + D t = t := by rw [mul_comm]; exact Nat.div_add_mod t (h + 1)
    have e2 : X t' * (h + 1) + D t = t' := by
      rw [hd, mul_comm]; exact Nat.div_add_mod t' (h + 1)
    rwa [e1, e2] at hm

/-- **Exact criterion.**  For `1 ≤ r ≤ c - 1`, the grid `G_{c+r,m}` is `c`-colorable if and only
if `2 r m ≤ c (c+r)(c+r-1)`. -/
theorem colorable_iff {c r m : ℕ} (hr : 1 ≤ r) (hrc : r + 1 ≤ c) :
    Colorable c (c + r) m ↔ 2 * r * m ≤ c * ((c + r) * (c + r - 1)) := by
  constructor
  · intro h
    have h1 := count_bound h 1
    obtain ⟨n, hn⟩ : ∃ n, c + r = n + 1 := ⟨c + r - 1, by omega⟩
    have h2 : (2 * r * m : ℤ) ≤ c * ((c + r) * (c + r - 1)) := by
      push_cast at h1; nlinarith
    rw [hn, Nat.add_sub_cancel]
    have hn' : (c + r : ℤ) = n + 1 := by exact_mod_cast hn
    rw [hn'] at h2
    zify
    linarith
  · intro h
    rcases Nat.even_or_odd' (c + r) with ⟨k, hk | hk⟩
    · exact colorable_even (h := k - 1) hr hrc (by omega) h
    · exact colorable_odd hr hrc hk h

/-- The largest `m` such that `G_{c+r,m}` is `c`-colorable. -/
def top (c r : ℕ) : ℕ := c * ((c + r) * (c + r - 1)) / (2 * r)

/-- `c - 1` explicit members of `OBS_c`. -/
theorem mem_OBS {c r : ℕ} (hr : 1 ≤ r) (hrc : r + 1 ≤ c) : (c + r, top c r + 1) ∈ OBS c := by
  have hpos : 0 < 2 * r := by omega
  have htop : 2 * r * top c r ≤ c * ((c + r) * (c + r - 1)) := Nat.mul_div_le _ _
  refine ⟨fun h => ?_, fun n m hn hm hne => ?_⟩
  · have h1 := (colorable_iff hr hrc).1 h
    have h2 := Nat.lt_mul_div_succ (c * ((c + r) * (c + r - 1))) hpos
    simp only [top] at h1
    omega
  · simp only at hn hm
    rcases Nat.lt_or_ge m (top c r + 1) with hlt | hge
    · exact ((colorable_iff hr hrc).2 htop).mono le_rfl hn (by omega)
    · have hm' : m = top c r + 1 := le_antisymm hm hge
      have hn' : n ≤ c + r - 1 := by
        by_contra hcon
        exact hne (by rw [hm', show n = c + r by omega])
      rcases Nat.eq_or_lt_of_le hr with h1 | h1
      · exact colorable_small (by omega) m
      · obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
        obtain ⟨e, rfl⟩ : ∃ e, c = q + 2 + e := ⟨c - (q + 2), by omega⟩
        refine Colorable.mono (n := q + 2 + e + q) (m := m)
          ((colorable_iff (by omega) (by omega)).2 ?_) le_rfl (by omega) le_rfl
        rw [hm']
        set T := top (q + 2 + e) (q + 1)
        have e1 : q + 2 + e + (q + 1) - 1 = 2 * q + 2 + e := by omega
        have e2 : q + 2 + e + q - 1 = 2 * q + 1 + e := by omega
        rw [e1] at htop
        rw [e2]
        refine Nat.le_of_mul_le_mul_left ?_ (Nat.succ_pos q)
        have h3 := Nat.mul_le_mul_left q htop
        nlinarith [Nat.zero_le (q * q * q), Nat.zero_le (q * q * e), Nat.zero_le (q * e * e),
          Nat.zero_le (e * e * e), Nat.zero_le (q * q), Nat.zero_le (q * e), Nat.zero_le (e * e)]

lemma lt_top {c r : ℕ} (hr : 1 ≤ r) (hrc : r + 1 ≤ c) : c + r < top c r + 1 := by
  have : c + r ≤ top c r := by
    rw [top, Nat.le_div_iff_mul_le (by omega)]
    obtain ⟨n, hn⟩ : ∃ n, c + r = n + 1 := ⟨c + r - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel]
    have h1 : 2 * r ≤ n + 1 := by omega
    have h2 : 2 * r ≤ c * n := by
      calc 2 * r ≤ 2 * n := by omega
        _ ≤ c * n := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  omega

/-- **Lower bound.**  `2 (c - 1) ≤ |OBS_c|` for every `c ≥ 1`. -/
theorem obs_lower {c : ℕ} (hc : 1 ≤ c) : 2 * (c - 1) ≤ (OBS c).ncard := by
  set I := Finset.Icc 1 (c - 1) with hI
  set F₁ := I.image fun r => (c + r, top c r + 1) with hF₁
  set F₂ := I.image fun r => (top c r + 1, c + r) with hF₂
  have hmem : ∀ r ∈ I, 1 ≤ r ∧ r + 1 ≤ c := by
    intro r hr; rw [hI, Finset.mem_Icc] at hr; omega
  have c1 : F₁.card = c - 1 := by
    rw [hF₁, Finset.card_image_of_injective, hI, Nat.card_Icc]
    · omega
    · intro r r' h; simp only [Prod.mk.injEq] at h; omega
  have c2 : F₂.card = c - 1 := by
    rw [hF₂, Finset.card_image_of_injective, hI, Nat.card_Icc]
    · omega
    · intro r r' h; simp only [Prod.mk.injEq] at h; omega
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨r', hr', he⟩ := Finset.mem_image.1 h2
    have a := lt_top (hmem r hr).1 (hmem r hr).2
    have b := lt_top (hmem r' hr').1 (hmem r' hr').2
    simp only [Prod.mk.injEq] at he
    omega
  have hsub : ((F₁ ∪ F₂ : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) ⊆ OBS c := by
    intro p hp
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hp) with h | h
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h
      exact mem_OBS (hmem r hr).1 (hmem r hr).2
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 h
      exact OBS_symm (mem_OBS (hmem r hr).1 (hmem r hr).2)
  have h := Set.ncard_le_ncard hsub (obs_finite hc)
  rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj, c1, c2] at h
  omega

/-! ## Checks against the known sets `OBS_2`, `OBS_3`, `OBS_4` of the source -/

example : (3, 7) ∈ OBS 2 := mem_OBS (c := 2) (r := 1) (by norm_num) (by norm_num)
example : (4, 19) ∈ OBS 3 := mem_OBS (c := 3) (r := 1) (by norm_num) (by norm_num)
example : (5, 16) ∈ OBS 3 := mem_OBS (c := 3) (r := 2) (by norm_num) (by norm_num)
example : (5, 41) ∈ OBS 4 := mem_OBS (c := 4) (r := 1) (by norm_num) (by norm_num)
example : (6, 31) ∈ OBS 4 := mem_OBS (c := 4) (r := 2) (by norm_num) (by norm_num)
example : (7, 29) ∈ OBS 4 := mem_OBS (c := 4) (r := 3) (by norm_num) (by norm_num)

/-- The hypothesis of `obs_upper_of_prime_gaps` is satisfiable: it holds for `θ = 1`. -/
example : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∃ p : ℕ, p.Prime ∧ p ≤ c ∧ (c : ℝ) - (c : ℝ) ^ (1 : ℝ) ≤ p :=
  ⟨2, fun c hc => ⟨2, Nat.prime_two, hc, by rw [Real.rpow_one]; norm_num⟩⟩

/-- **Main theorem.**  For every prime power `c`,
`2(c-1) ≤ |OBS_c| ≤ 4c(⌊√c⌋+1)`. -/
theorem main_primePow {c : ℕ} (hc : IsPrimePow c) :
    (OBS c).Finite ∧ 2 * (c - 1) ≤ (OBS c).ncard ∧
      (OBS c).ncard ≤ 4 * c * (Nat.sqrt c + 1) :=
  ⟨obs_finite hc.pos, obs_lower hc.pos, obs_upper_primePow hc⟩

/-- **Main theorem, all `c`.**  `2(c-1) ≤ |OBS_c|` and `2|OBS_c| ≤ 3c² + 8c(⌊√c⌋+1)`. -/
theorem main_all {c : ℕ} (hc : 2 ≤ c) :
    (OBS c).Finite ∧ 2 * (c - 1) ≤ (OBS c).ncard ∧
      2 * (OBS c).ncard ≤ 3 * c ^ 2 + 8 * c * (Nat.sqrt c + 1) :=
  ⟨obs_finite (by omega), obs_lower (by omega), obs_upper_all hc⟩

end GridOBS
