"""Exact rate-denominator counterexample for an ideal pure-loss chain."""
from fractions import Fraction

eta_a = eta_b = Fraction(1, 2)
full_span = eta_a * eta_b
direct_inverse_survival = 1 / (1 - full_span)
per_paired_round = Fraction(1)
per_mode_ceiling = per_paired_round / 2
reported_per_mode = Fraction(3, 5)

# For a rational a/b, log2(x) < a/b iff x**b < 2**a.
assert direct_inverse_survival**reported_per_mode.denominator < 2**reported_per_mode.numerator
assert reported_per_mode > per_mode_ceiling
assert reported_per_mode * 2 > per_paired_round
assert 1 / (1 - min(eta_a, eta_b)) == 2
print("PASS: beats direct comparison, exceeds correctly normalized two-edge cut.")
