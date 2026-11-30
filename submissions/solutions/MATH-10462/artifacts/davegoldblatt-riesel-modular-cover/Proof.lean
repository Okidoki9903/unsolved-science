import Mathlib

namespace RieselCover
def divisors : List ℕ := [3,5,7,13,17,241]
theorem finite_cover :
    (List.range 24).all (fun r => divisors.any (fun q =>
      (2^24 % q == 1) && (509203 * 2^r % q == 1))) = true := by decide
theorem residues_prime : Nat.Prime 3 ∧ Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 13 ∧
    Nat.Prime 17 ∧ Nat.Prime 241 := by norm_num
theorem reduce_period {M : Type*} [Monoid M] (x : M) (h : x^24=1) (n : ℕ) :
    x^n=x^(n%24) := by
  calc
    x^n = x^(n%24+24*(n/24)) := by rw [Nat.mod_add_div]
    _ = x^(n%24) := by rw [pow_add,pow_mul,h,one_pow,mul_one]
end RieselCover
