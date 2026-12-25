import Mathlib

/-!
# Audit of the protocols and definitions printed in the source of FORM-20218

Source: V. A. Oleshchuk and V. Zadorozhny, "Secure Multi-party Computations and Privacy Preservation:
Results and Open Problems", Telektronikk 103 (2), 2007, pp. 20-26.

The article defines secure computation by "each participant i knows only its input x_i and no more
information except output f(x_1, ..., x_n) is revealed to any participant". It names no adversary model,
no correctness requirement and no formal open problem. The theorems below show what that leaves open.

1. Secure sum: one honest participant learns nothing (`view_single`), but two neighbours of `P_i` recover
   `d_i` exactly, for every modulus and every number of parties (`collusion_recovers`).
2. Private matching: for every `b ∉ A` exactly `|A|` of the `|F|` choices of Bob's random `r` make Alice
   accept `b` as an element of the intersection (`false_matches`), so the printed claim "Alice learns whether
   b_k is in A" fails with probability `|A| / |F|`, which is never zero for nonempty `A`. A dishonest Alice who
   sends the zero polynomial learns every `b_k` (`zero_polynomial_reveals`).
3. Electronic surveillance: the article assumes that the identities `U` form a subset of the authorized set
   `S`. Then the requirement "Alice learns about p ∈ U if and only if p ∈ S" is met by revealing everything
   (`surveillance_vacuous`), and the trivial protocol fails as soon as `U ⊄ S` (`surveillance_nontrivial`).
4. The identity `E(y x) = E(x) ⊕ ... ⊕ E(x)` is stated for homomorphic encryption with RSA as the example.
   For RSA the product of `y` ciphertexts of `x` encrypts `x^y` (`rsa_power`), and not `y x` (`rsa_not_mul`).
-/

open scoped BigOperators

namespace SMCAudit

/-! ## Secure sum -/

/-- Message sent by party number `i` of the chain (the initiator is number 0): mask plus the data of
the parties `0, ..., i`. -/
def msg {G : Type*} [AddCommGroup G] (r : G) (d : ℕ → G) (i : ℕ) : G :=
  r + ∑ j ∈ Finset.range (i + 1), d j

/-- The recursion printed in the article: `P_{i+1}` adds its item to what it receives. -/
theorem msg_succ {G : Type*} [AddCommGroup G] (r : G) (d : ℕ → G) (i : ℕ) :
    msg r d (i + 1) = d (i + 1) + msg r d i := by
  unfold msg
  rw [Finset.sum_range_succ _ (i + 1)]
  abel

/-- The two neighbours of party `i + 1` together learn its private item exactly. -/
theorem collusion_recovers {G : Type*} [AddCommGroup G] (r : G) (d : ℕ → G) (i : ℕ) :
    msg r d (i + 1) - msg r d i = d (i + 1) := by
  rw [msg_succ]; abel

/-- A single message is uniformly distributed whatever the data are: every value is produced by exactly
one mask. -/
theorem view_single {G : Type*} [AddCommGroup G] (d : ℕ → G) (i : ℕ) (v : G) :
    ∃! r : G, msg r d i = v := by
  refine ⟨v - ∑ j ∈ Finset.range (i + 1), d j, by simp [msg], fun r hr => ?_⟩
  rw [← hr]; simp [msg]

/-- With two parties the output itself reveals the other input, so no protocol can hide it. -/
theorem two_party_output {G : Type*} [AddCommGroup G] (d0 d1 : G) : (d0 + d1) - d0 = d1 := by abel

/-! ## Private matching -/

section Matching

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Alice's polynomial `P(x) = ∏ (a - x)`. -/
def pol (A : Finset F) (x : F) : F := ∏ a ∈ A, (a - x)

/-- What Alice decrypts for Bob's element `b` when Bob uses the random number `r`. -/
def reply (A : Finset F) (r b : F) : F := r * pol A b + b

theorem pol_eq_zero (A : Finset F) (b : F) : pol A b = 0 ↔ b ∈ A := by
  unfold pol
  rw [Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, h⟩
    rwa [← sub_eq_zero.1 h]
  · exact fun h => ⟨b, h, sub_self b⟩

/-- Correct answer on the intersection. -/
theorem true_match (A : Finset F) (r b : F) (hb : b ∈ A) : reply A r b = b := by
  rw [reply, (pol_eq_zero A b).2 hb, mul_zero, zero_add]

/-- Outside the intersection exactly `|A|` of Bob's `|F|` random choices produce a false match. -/
theorem false_matches (A : Finset F) (b : F) (hb : b ∉ A) :
    (Finset.univ.filter fun r : F => reply A r b ∈ A).card = A.card := by
  have hp : pol A b ≠ 0 := fun h => hb ((pol_eq_zero A b).1 h)
  refine Finset.card_bij (fun r _ => reply A r b) ?_ ?_ ?_
  · intro r hr; exact (Finset.mem_filter.1 hr).2
  · intro r _ r' _ h
    exact mul_right_cancel₀ hp (add_right_cancel h)
  · intro a ha
    refine ⟨(a - b) / pol A b, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [reply, div_mul_cancel₀ _ hp, sub_add_cancel]; exact ha
    · rw [reply, div_mul_cancel₀ _ hp, sub_add_cancel]

/-- For nonempty `A` the printed protocol is never correct with certainty. -/
theorem never_certain (A : Finset F) (hA : A.Nonempty) (b : F) (hb : b ∉ A) :
    ∃ r : F, reply A r b ∈ A := by
  have h := false_matches A b hb
  have : 0 < (Finset.univ.filter fun r : F => reply A r b ∈ A).card := by
    rw [h]; exact hA.card_pos
  obtain ⟨r, hr⟩ := Finset.card_pos.1 this
  exact ⟨r, (Finset.mem_filter.1 hr).2⟩

/-- If Alice sends encryptions of the zero polynomial, Bob's reply is his element, for every `r`. -/
theorem zero_polynomial_reveals (r b : F) : r * (0 : F) + b = b := by rw [mul_zero, zero_add]

end Matching

/-! ## Electronic surveillance -/

/-- A disclosure rule meets the printed requirement when Alice learns about `p ∈ U` iff `p ∈ S`. -/
def Meets {α : Type*} (U S : Set α) (learns : α → Prop) : Prop := ∀ p ∈ U, (learns p ↔ p ∈ S)

/-- Under the printed assumption `U ⊆ S`, revealing everything meets the requirement. -/
theorem surveillance_vacuous {α : Type*} (U S : Set α) (h : U ⊆ S) : Meets U S fun _ => True :=
  fun _ hp => ⟨fun _ => h hp, fun _ => trivial⟩

/-- Without that assumption it does not. -/
theorem surveillance_nontrivial {α : Type*} (U S : Set α) (h : ¬ U ⊆ S) :
    ¬ Meets U S fun _ => True :=
  fun hm => h fun p hp => (hm p hp).1 trivial

/-! ## The homomorphic identity -/

/-- RSA encryption. -/
def rsa {n : ℕ} (e : ℕ) (x : ZMod n) : ZMod n := x ^ e

theorem rsa_mul {n : ℕ} (e : ℕ) (x y : ZMod n) : rsa e x * rsa e y = rsa e (x * y) := by
  simp [rsa, mul_pow]

/-- Combining `y` copies of the ciphertext of `x` gives the ciphertext of `x^y`. -/
theorem rsa_power {n : ℕ} (e y : ℕ) (x : ZMod n) : rsa e x ^ y = rsa e (x ^ y) := by
  simp only [rsa, ← pow_mul, mul_comm]

/-- It is not the ciphertext of `y x`: modulus `15`, exponent `3`, `x = 2`, `y = 3`. -/
theorem rsa_not_mul : rsa 3 (2 : ZMod 15) ^ 3 ≠ rsa 3 ((3 : ℕ) * 2 : ZMod 15) := by decide

end SMCAudit
