import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Ring

/-!
# Long, terminating odd-greedy Egyptian fraction expansions

The construction is from Pihko, Remarks on the “Greedy Odd” Egyptian Fraction
Algorithm II, Sections 2–3. The trace records reduced positive numerators.
-/

namespace OddGreedy

/-- `d` is the least odd denominator with `1/d ≤ a/b`. The last two
    equalities express the remainder after subtracting `1/d` as `a'/b'`. -/
structure Step (a b d a' b' : ℕ) : Prop where
  positive : 0 < a
  oddDen : Odd b
  reduced : a.Coprime b
  oddChoice : Odd d
  fits : b ≤ a * d
  least : ∀ e : ℕ, Odd e → b ≤ a * e → d ≤ e
  remainder : ∃ c : ℕ, 0 < c ∧ a * d = b + c * a' ∧ b * d = c * b'

/-- A trace ending in a unit fraction. Its final greedy denominator is the
    given odd denominator, which subtracts the whole remainder. -/
inductive Trace : ℕ → ℕ → List ℕ → Prop where
  | unit {b} (hb : Odd b) : Trace 1 b [1]
  | next {a b d a' b' ns} (h : Step a b d a' b') (tail : Trace a' b' ns) :
      Trace a b (a :: ns)

/-- `product a k` is `a * (a+1) * ... * (a+k)`. -/
def product (a : ℕ) : ℕ → ℕ
  | 0 => a
  | k + 1 => a * product (a + 1) k

def numerators (a : ℕ) : ℕ → List ℕ
  | 0 => [a, 1]
  | k + 1 => a :: numerators (a + 1) k

private theorem product_pos (a k : ℕ) (ha : 0 < a) : 0 < product a k := by
  induction k generalizing a with
  | zero => exact ha
  | succ k ih => exact Nat.mul_pos ha (ih (a + 1) (by omega))

private theorem dvd_product (a k : ℕ) : a ∣ product a k := by
  cases k with
  | zero => exact dvd_rfl
  | succ k => exact ⟨product (a + 1) k, rfl⟩

private theorem coprime_product_of_prime {p : ℕ} (hp : p.Prime) (a k : ℕ)
    (ha : 0 < a) (hlt : a + k < p) : p.Coprime (product a k) := by
  induction k generalizing a with
  | zero =>
    exact hp.coprime_iff_not_dvd.mpr (fun h =>
      (not_le_of_gt (show a < p by omega)) (Nat.le_of_dvd ha h))
  | succ k ih =>
    change p.Coprime (a * product (a + 1) k)
    apply Nat.Coprime.mul_right
    · exact hp.coprime_iff_not_dvd.mpr (fun h =>
        (not_le_of_gt (show a < p by omega)) (Nat.le_of_dvd ha h))
    · exact ih (a + 1) (by omega) (by omega)

private theorem source_coprime {a b q : ℕ} (h : a * q = b + 1) : a.Coprime b := by
  apply Nat.Coprime.of_dvd_left (show a ∣ b + 1 from ⟨q, h.symm⟩)
  exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left b)

private theorem choice_properties {a b q : ℕ} (ha : 1 < a) (hq : Even q)
    (h : a * q = b + 1) :
    Odd b ∧ Odd (q + 1) ∧ a * (q + 1) = b + (a + 1) ∧
      (∀ e : ℕ, Odd e → b ≤ a * e → q + 1 ≤ e) := by
  have hqmod : q % 2 = 0 := Nat.even_iff.mp hq
  have hab : (a * q) % 2 = 0 := by simp [Nat.mul_mod, hqmod]
  rw [h] at hab
  refine ⟨Nat.odd_iff.mpr (by omega), hq.add_odd odd_one, ?_, ?_⟩
  · rw [Nat.mul_add, Nat.mul_one, h]
    omega
  · intro e he hefit
    have hemod := Nat.odd_iff.mp he
    by_contra hmin
    have hle : e + 1 ≤ q := by omega
    have hmul := Nat.mul_le_mul_left a hle
    rw [Nat.mul_add, Nat.mul_one, h] at hmul
    omega

private theorem trace_of_product {a b : ℕ} (k t : ℕ) (ha : 1 < a)
    (hb : b + 1 = product a k * (2 * t)) (hp : a + k + 1 ∣ b) :
    Trace a b (numerators a k) := by
  induction k generalizing a b t with
  | zero =>
    have heq : a * (2 * t) = b + 1 := hb.symm
    have heven : Even (2 * t) := ⟨t, by omega⟩
    obtain ⟨hodd, hchoice, hnum, hmin⟩ := choice_properties ha heven heq
    have hdiv : a + 1 ∣ b * (2 * t + 1) := dvd_mul_of_dvd_left (by simpa using hp) _
    obtain ⟨d', hd'⟩ := hdiv
    have hodd' : Odd d' := by
      have hm : Odd (b * (2 * t + 1)) := Nat.odd_mul.mpr ⟨hodd, hchoice⟩
      rw [hd'] at hm
      exact (Nat.odd_mul.mp hm).2
    exact Trace.next ⟨by omega, hodd, source_coprime heq, hchoice, by omega, hmin,
      ⟨a + 1, by omega, by simpa using hnum, hd'⟩⟩ (Trace.unit hodd')
  | succ k ih =>
    let q := product (a + 1) k * (2 * t)
    have heq : a * q = b + 1 := by
      rw [hb]
      simp only [product, q, mul_assoc]
    have heven : Even q := ⟨product (a + 1) k * t, by dsimp [q]; ring⟩
    obtain ⟨hodd, hchoice, hnum, hmin⟩ := choice_properties ha heven heq
    have hnext : b * (q + 1) + 1 = product (a + 1) k * (2 * (t * (b + a))) := calc
      b * (q + 1) + 1 = b * q + (b + 1) := by ring
      _ = b * q + a * q := by rw [heq]
      _ = product (a + 1) k * (2 * (t * (b + a))) := by dsimp [q]; ring
    have hdiv : (a + 1) + k + 1 ∣ b * (q + 1) := by
      rw [show (a + 1) + k + 1 = a + (k + 1) + 1 by omega]
      exact dvd_mul_of_dvd_left hp _
    exact Trace.next ⟨by omega, hodd, source_coprime heq, hchoice, by omega, hmin,
      ⟨1, by decide, by simpa using hnum, by simp⟩⟩
      (ih (t * (b + a)) (by omega) hnext hdiv)

/-- For each prime `p > a > 1`, give an arithmetic progression of starting
    denominators whose reduced trace is `a, a+1, …, p-1, 1`. -/
theorem prime_endpoint_progression (a p : ℕ) (ha : 1 < a) (hap : a < p) (hp : p.Prime) :
    ∃ t : ℕ, 0 < t ∧ ∀ j : ℕ,
      let b := product a (p - a - 1) * (2 * (t + p * j)) - 1
      a < b ∧ Trace a b (numerators a (p - a - 1)) := by
  let k := p - a - 1
  let m := product a k * 2
  have hcop : m.Coprime p := by
    apply Nat.Coprime.mul_left
    · exact (coprime_product_of_prime hp a k (by omega) (by omega)).symm
    · exact (hp.coprime_iff_not_dvd.mpr (fun h =>
        (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide) h))).symm
  obtain ⟨t, _, hmod⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop (by omega)
  have ht : 0 < t := by
    by_contra hn
    have hz : t = 0 := by omega
    simp [hz] at hmod
  refine ⟨t, ht, ?_⟩
  intro j
  change a < product a k * (2 * (t + p * j)) - 1 ∧
    Trace a (product a k * (2 * (t + p * j)) - 1) (numerators a k)
  let u := t + p * j
  let b := product a k * (2 * u) - 1
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hpa : a ≤ product a k := Nat.le_of_dvd (product_pos a k (by omega)) (dvd_product a k)
  have hlarge : 2 * a ≤ product a k * (2 * u) := by
    calc
      2 * a ≤ product a k * 2 := by omega
      _ ≤ product a k * (2 * u) := Nat.mul_le_mul_left _ (by omega)
  have hbeq : b + 1 = product a k * (2 * u) := by dsimp [b]; omega
  have hm : b + 1 = m * t + p * (m * j) := by rw [hbeq]; dsimp [m, u]; ring
  have hdiv : p ∣ b := by
    have h := congrArg (· % p) hm
    rw [Nat.add_mul_mod_self_left, hmod] at h
    have h'' := Nat.mod_add_div (b + 1) p
    rw [h] at h''
    exact ⟨(b + 1) / p, by omega⟩
  have hpend : a + k + 1 = p := by dsimp [k]; omega
  change a < b ∧ Trace a b (numerators a k)
  rw [← hbeq] at hlarge
  exact ⟨by omega, trace_of_product k u ha hbeq (hpend.symm ▸ hdiv)⟩

/-- The selected denominator is fixed by the greedy rule. -/
theorem choice_unique {a b d₁ d₂ a₁ a₂ b₁ b₂ : ℕ}
    (h₁ : Step a b d₁ a₁ b₁) (h₂ : Step a b d₂ a₂ b₂) : d₁ = d₂ :=
  le_antisymm (h₁.least d₂ h₂.oddChoice h₂.fits) (h₂.least d₁ h₁.oddChoice h₁.fits)

private theorem numerators_length (a k : ℕ) : (numerators a k).length = k + 2 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [numerators, List.length_cons, ih]

/-- Every fixed numerator above one admits arbitrarily long terminating runs. -/
theorem arbitrarily_long (a L : ℕ) (ha : 1 < a) :
    ∃ b : ℕ, ∃ ns : List ℕ, a < b ∧ L ≤ ns.length ∧ Trace a b ns := by
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (a + L + 1)
  obtain ⟨t, _, ht⟩ := prime_endpoint_progression a p ha (by omega) hp
  obtain ⟨hb, htrace⟩ := ht 0
  refine ⟨_, numerators a (p - a - 1), hb, ?_, htrace⟩
  rw [numerators_length]
  omega

end OddGreedy
