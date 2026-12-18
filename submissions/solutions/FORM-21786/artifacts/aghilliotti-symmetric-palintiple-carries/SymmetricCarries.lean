import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace SymmetricCarries

/-- A zero-started homogeneous modular recurrence vanishes modulo each prime power
of its modulus, even when the recurrence multiplier is not invertible. -/
lemma prime_power_dvd {M a B p v : ℕ} (hp : p.Prime) (hd : p ^ v ∣ M)
    (hcop : a.Coprime B) (C : ℕ → ℕ) (h0 : C 0 = 0) (h1 : C 1 = 0)
    (hrec : ∀ j, B * (C j + C (j + 2)) ≡ a * C (j + 1) [MOD M]) :
    ∀ j, p ^ v ∣ C j := by
  by_cases hpB : p ∣ B
  · have hpa : ¬ p ∣ a := by
      intro hpa
      have hg := Nat.dvd_gcd hpa hpB
      rw [hcop.gcd_eq_one] at hg
      exact hp.not_dvd_one hg
    have step : ∀ r ≤ v, ∀ j, p ^ r ∣ C j := by
      intro r
      induction r with
      | zero => intro _ j; simp
      | succ r ih =>
        intro hr j
        cases j with
        | zero => simp [h0]
        | succ j =>
          have hprev := ih (Nat.le_of_succ_le hr)
          have hprod : p ^ (r + 1) ∣ B * (C j + C (j + 2)) := by
            rw [pow_succ']
            exact Nat.mul_dvd_mul hpB (dvd_add (hprev j) (hprev (j + 2)))
          have hpow : p ^ (r + 1) ∣ M := (pow_dvd_pow p hr).trans hd
          have hnext := ((hrec j).dvd_iff hpow).mp hprod
          exact ((hp.coprime_iff_not_dvd.mpr hpa).pow_left (r + 1)).dvd_of_dvd_mul_left hnext
    exact step v le_rfl
  · have hcop' := (hp.coprime_iff_not_dvd.mpr hpB).pow_left v
    have step : ∀ j, p ^ v ∣ C j ∧ p ^ v ∣ C (j + 1) := by
      intro j
      induction j with
      | zero => simp [h0, h1]
      | succ j ih =>
        refine ⟨ih.2, ?_⟩
        have hright : p ^ v ∣ a * C (j + 1) := dvd_mul_of_dvd_right ih.2 _
        have hleft := ((hrec j).dvd_iff hd).mpr hright
        exact (Nat.dvd_add_iff_right ih.1).mpr (hcop'.dvd_of_dvd_mul_left hleft)
    exact fun j => (step j).1

lemma modulus_dvd {M a B : ℕ} (hM : 0 < M) (hcop : a.Coprime B)
    (C : ℕ → ℕ) (h0 : C 0 = 0) (h1 : C 1 = 0)
    (hrec : ∀ j, B * (C j + C (j + 2)) ≡ a * C (j + 1) [MOD M]) :
    ∀ j, M ∣ C j := by
  intro j
  by_cases hzero : C j = 0
  · simp [hzero]
  apply (Nat.factorization_le_iff_dvd hM.ne' hzero).mp
  intro p
  by_cases hp : p.Prime
  · apply (hp.pow_dvd_iff_le_factorization hzero).mp
    exact prime_power_dvd hp (Nat.ordProj_dvd M p) hcop C h0 h1 hrec j
  · simp [Nat.factorization_eq_zero_of_not_prime M hp]

/-- `C` has the carries shifted one index to the right and is padded with zero.
`D` has the original digits, also padded with zero. `hpaired` is the equality
obtained by eliminating the reflected digit from the two column equations. -/
theorem paired_columns {n b : ℕ} (hn : 1 < n) (hb : 0 < b)
    (C D : ℕ → ℕ) (h0 : C 0 = 0) (h1 : C 1 = 0) (hfirst : 0 < C 2)
    (hbound : ∀ j, C j ≤ n - 1)
    (hpaired : ∀ j, (n + 1) * ((n - 1) * D j + C (j + 1)) =
      b * (C (j + 2) + n * C j)) :
    (n + 1) ∣ b ∧ ∀ j, C j = 0 ∨ C j = n - 1 := by
  let g := (n + 1).gcd b
  let a := (n + 1) / g
  let B := b / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hb
  have hga : g * a = n + 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hgB : g * B = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop : a.Coprime B := Nat.coprime_div_gcd_div_gcd hg
  have ha : 0 < a := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hga; omega
  have hmix (j : ℕ) : a ∣ C (j + 2) + n * C j := by
    have hd : (n + 1) ∣ b * (C (j + 2) + n * C j) := ⟨_, (hpaired j).symm⟩
    rw [← hga, ← hgB, mul_assoc] at hd
    exact hcop.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg hd)
  have hdiv : ∀ j, a ∣ C j := by
    have hstep : ∀ j, a ∣ C j ∧ a ∣ C (j + 1) := by
      intro j
      induction j with
      | zero => simp [h0, h1]
      | succ j ih =>
        exact ⟨ih.2, (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right ih.1 _)).mpr (hmix j)⟩
    exact fun j => (hstep j).1
  let E : ℕ → ℕ := fun j => C j / a
  have hCE (j : ℕ) : a * E j = C j := Nat.mul_div_cancel' (hdiv j)
  have hnorm (j : ℕ) : (n - 1) * D j + a * E (j + 1) =
      B * (E (j + 2) + n * E j) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < g * a by positivity)
    calc
      (g * a) * ((n - 1) * D j + a * E (j + 1)) =
          b * (C (j + 2) + n * C j) := by rw [hga, hCE]; exact hpaired j
      _ = (g * a) * (B * (E (j + 2) + n * E j)) := by
        rw [← hgB, ← hCE (j + 2), ← hCE j]
        ring
  have hrec (j : ℕ) : B * (E j + E (j + 2)) ≡ a * E (j + 1) [MOD n - 1] := by
    have hnmod : n ≡ 1 [MOD n - 1] :=
      ((Nat.modEq_iff_dvd' (show 1 ≤ n by omega)).mpr dvd_rfl).symm
    have heq : B * (E (j + 2) + n * E j) ≡ B * (E (j + 2) + E j) [MOD n - 1] := by
      simpa using ((hnmod.mul_right (E j)).add_left (E (j + 2))).mul_left B
    have hzero : (n - 1) * D j ≡ 0 [MOD n - 1] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
    have hstep := hzero.add_right (a * E (j + 1))
    rw [hnorm j] at hstep
    simpa [add_comm] using heq.symm.trans hstep
  have hediv := modulus_dvd (show 0 < n - 1 by omega) hcop E
    (by simp [E, h0]) (by simp [E, h1]) hrec
  have hE2 : 0 < E 2 := by
    by_contra! hz
    have hf := hCE 2
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hf
    omega
  have hMLE : n - 1 ≤ E 2 := Nat.le_of_dvd hE2 (hediv 2)
  have ha1 : a = 1 := by
    by_contra hne
    have hmul := Nat.mul_le_mul_right (E 2) (show 2 ≤ a by omega)
    rw [hCE 2] at hmul
    have hbnd := hbound 2
    omega
  have heqg : g = n + 1 := by simpa [ha1] using hga
  refine ⟨heqg ▸ Nat.gcd_dvd_right (n + 1) b, ?_⟩
  intro j
  by_cases hz : C j = 0
  · exact Or.inl hz
  · right
    have hej : E j = C j := by simpa [ha1] using hCE j
    have hd := hediv j
    rw [hej] at hd
    exact le_antisymm (hbound j) (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hd)

/-- For a symmetric carry word the current carry in the two reflected column
rules is the same, and the outgoing carry of the reflected column is the
previous carry of the original column. -/
theorem symmetric_columns {n b : ℕ} (hn : 1 < n) (hb : 0 < b)
    (C D reflected : ℕ → ℕ) (h0 : C 0 = 0) (h1 : C 1 = 0) (hdigit : 0 < D 0)
    (hbound : ∀ j, C j ≤ n - 1)
    (hcol : ∀ j, n * reflected j + C (j + 1) = D j + b * C (j + 2))
    (hreflect : ∀ j, n * D j + C (j + 1) = reflected j + b * C j) :
    (n + 1) ∣ b ∧ ∀ j, C j = 0 ∨ C j = n - 1 := by
  have hpaired (j : ℕ) : (n + 1) * ((n - 1) * D j + C (j + 1)) =
      b * (C (j + 2) + n * C j) := by
    obtain ⟨u, hnu⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
    subst n
    have hf := congrArg (fun x : ℕ => (1 + u) * x) (hreflect j)
    rw [Nat.add_comm 1 u, Nat.add_sub_cancel]
    nlinarith [hcol j, hf]
  have hfirst : 0 < C 2 := by
    by_contra! hz
    have heq := hpaired 0
    rw [Nat.eq_zero_of_le_zero hz, h0, h1] at heq
    have hp : 0 < (n + 1) * ((n - 1) * D 0) :=
      Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hdigit)
    simp at heq
    omega
  exact paired_columns hn hb C D h0 h1 hfirst hbound hpaired


/-- Direct finite-digit form of Holt's reflected-column conclusions. -/
theorem finite_symmetric_palintiple {n b k : ℕ} (hn : 1 < n) (hb : 0 < b)
    (c d : ℕ → ℕ) (hc0 : c 0 = 0) (hcarryEnd : c (k + 1) = 0)
    (hd0 : 0 < d 0) (hdigit : ∀ j ≤ k, d j < b)
    (hsym : ∀ j ≤ k, c (k - j) = c j)
    (hcolumn : ∀ j ≤ k, n * d (k - j) + c j = d j + b * c (j + 1)) :
    (n + 1) ∣ b ∧ ∀ j ≤ k + 1, c j = 0 ∨ c j = n - 1 := by
  have hbound : ∀ j ≤ k + 1, c j ≤ n - 1 := by
    intro j
    induction j with
    | zero => simp [hc0]
    | succ i ih =>
      intro hi
      have hik : i ≤ k := by omega
      have hd : d (k - i) + 1 ≤ b := by have := hdigit (k - i) (by omega); omega
      have hsum : n * d (k - i) + n ≤ n * b := by
        simpa [Nat.mul_add] using Nat.mul_le_mul_left n hd
      have hold := ih (by omega)
      have hcol := hcolumn i hik
      have hpred : n - 1 + 1 = n := by omega
      by_contra! h
      have hnext : n ≤ c (i + 1) := by omega
      have hprod := Nat.mul_le_mul_left b hnext
      rw [Nat.mul_comm b n] at hprod
      omega
  let C (i : ℕ) := if i = 0 ∨ k + 2 < i then 0 else c (i - 1)
  let D (j : ℕ) := if j ≤ k then d j else 0
  let V (j : ℕ) := if j ≤ k then d (k - j) else 0
  have hck : c k = 0 := by simpa [hc0] using hsym 0 (by omega)
  have hC (i : ℕ) (hi : 0 < i) (hi' : i ≤ k + 2) : C i = c (i - 1) := by
    simp [C, show i ≠ 0 by omega, show ¬ k + 2 < i by omega]
  have hCzero (i : ℕ) (hi : k + 1 ≤ i) : C i = 0 := by
    by_cases hi' : i ≤ k + 2
    · rw [hC i (by omega) hi']
      have hcases : i - 1 = k ∨ i - 1 = k + 1 := by omega
      rcases hcases with h | h <;> simp [h, hck, hcarryEnd]
    · simp [C, show k + 2 < i by omega]
  have hf (j : ℕ) : n * V j + C (j + 1) = D j + b * C (j + 2) := by
    by_cases hj : j ≤ k
    · simpa [D, V, hj, hC (j + 1) (by omega) (by omega),
        hC (j + 2) (by omega) (by omega)] using hcolumn j hj
    · simp [D, V, hj, hCzero (j + 1) (by omega), hCzero (j + 2) (by omega)]
  have hr (j : ℕ) : n * D j + C (j + 1) = V j + b * C j := by
    by_cases hj : j ≤ k
    · have h := hcolumn (k - j) (by omega)
      rw [show k - (k - j) = j by omega, hsym j hj] at h
      have hprev : c (k - j + 1) = C j := by
        by_cases hz : j = 0
        · subst j
          simp [C, hcarryEnd]
        rw [hC j (by omega) (by omega), ← hsym (j - 1) (by omega),
          show k - (j - 1) = k - j + 1 by omega]
      simpa [D, V, hj, hprev, hC (j + 1) (by omega) (by omega)] using h
    · simp [D, V, hj, hCzero j (by omega), hCzero (j + 1) (by omega)]
  have hCb (j : ℕ) : C j ≤ n - 1 := by
    by_cases hj : k + 1 ≤ j
    · rw [hCzero j hj]
      omega
    · by_cases hz : j = 0
      · simp [C, hz]
      · rw [hC j (by omega) (by omega)]
        exact hbound (j - 1) (by omega)
  obtain ⟨hdiv, hvals⟩ := symmetric_columns hn hb C D V (by simp [C])
    (by simp [C, hc0]) (by simpa [D] using hd0) hCb hf hr
  refine ⟨hdiv, ?_⟩
  intro j hj
  simpa [hC (j + 1) (by omega) (by omega)] using hvals (j + 1)

end SymmetricCarries
