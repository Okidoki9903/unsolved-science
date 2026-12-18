"""Exact witness for PHYS-21106, focusing on Questions 2 and 3.

Run with Python 3: python phys21106_first_appearance.py

Start a continuous-time Markov chain in solution state S. A and B are
idealized first-arrival states for two polymorphs. For any strictly
positive equilibrium weights pi, total S exit rate lambda > 0, and
0 < p < 1, set q(S,A) = lambda*p and q(S,B) = lambda*(1-p).
Set q(j,S) = pi[S]*q(S,j)/pi[j] and optionally add a reversible A-B
edge. Detailed balance and zero row sums imply pi*Q = 0. Positivity
of the two S edges makes the chain irreducible. The generator is
reversible before stopping at the first exit from S.

The first holding time has survival exp(-lambda*t). The joint density
for exit to A at time t is lambda*p*exp(-lambda*t). Thus even knowledge
of pi and the full unlabeled first-exit time distribution does not
restrict p within (0,1). The two rational examples keep the equilibrium
weights (1/4, 1/4, 1/2) and lambda=1 fixed while exchanging p=9/10 and
p=1/10. B is more stable in both. At the common median time ln(2),
right-censored outcomes (A first, B first, neither) have probabilities
(9/20, 1/20, 1/2) and (1/20, 9/20, 1/2).

For the multiclass Brier loss sum_i (forecast_i - outcome_i)^2, expected
excess loss over the oracle is squared Euclidean distance from the true
probability vector. A predictor given only the shared inputs must use a
common forecast. For truths u and v, the average squared distance from
any forecast f is squared_distance(f, (u+v)/2) + ||u-v||^2/4.
The worst-case regret is therefore at least ||u-v||^2/4. The midpoint
attains this bound. Here the exact finite-horizon regret is 2/25.

This is a coarse-grained identifiability witness, with label detection
at first arrival and no growth delay. It supplies neither a molecular
rate law nor an empirical claim about any specific material. For real
crystallization, first nucleation, first detection and final phase
composition may differ. See Cruz-Cabeza et al. (2020), Questions 2-3,
and the tolfenamic-acid experiments in DOI 10.1021/acs.cgd.6c00631.
"""

from fractions import Fraction
from itertools import combinations


STATES = range(3)
SOLUTION, FORM_A, FORM_B = STATES
EQUILIBRIUM = (Fraction(1, 4), Fraction(1, 4), Fraction(1, 2))


def reversible_generator(probability_a):
    """Create the example with a positive direct A-B equilibrium flux."""
    fluxes = {
        (SOLUTION, FORM_A): EQUILIBRIUM[SOLUTION] * probability_a,
        (SOLUTION, FORM_B): EQUILIBRIUM[SOLUTION] * (1 - probability_a),
        (FORM_A, FORM_B): Fraction(1, 16),
    }
    generator = [[Fraction(0) for _ in STATES] for _ in STATES]
    for (i, j), flux in fluxes.items():
        generator[i][j] = flux / EQUILIBRIUM[i]
        generator[j][i] = flux / EQUILIBRIUM[j]
    for i in STATES:
        generator[i][i] = -sum(generator[i])
    return generator


def median_outcomes(generator):
    """Return exact outcomes at a horizon with survival probability 1/2."""
    exit_rate = -generator[SOLUTION][SOLUTION]
    survival = Fraction(1, 2)
    return (
        (1 - survival) * generator[SOLUTION][FORM_A] / exit_rate,
        (1 - survival) * generator[SOLUTION][FORM_B] / exit_rate,
        survival,
    )


def squared_distance(left, right):
    return sum((a - b) ** 2 for a, b in zip(left, right))


def verify():
    first = reversible_generator(Fraction(9, 10))
    second = reversible_generator(Fraction(1, 10))
    assert sum(EQUILIBRIUM) == 1
    assert EQUILIBRIUM[FORM_B] > EQUILIBRIUM[FORM_A]
    for generator in (first, second):
        assert all(sum(row) == 0 for row in generator)
        assert all(generator[i][j] > 0 for i in STATES for j in STATES if i != j)
        for i, j in combinations(STATES, 2):
            assert EQUILIBRIUM[i] * generator[i][j] == EQUILIBRIUM[j] * generator[j][i]
        for j in STATES:
            assert sum(EQUILIBRIUM[i] * generator[i][j] for i in STATES) == 0
        assert -generator[SOLUTION][SOLUTION] == 1

    outcomes_a = median_outcomes(first)
    outcomes_b = median_outcomes(second)
    assert outcomes_a == (Fraction(9, 20), Fraction(1, 20), Fraction(1, 2))
    assert outcomes_b == (Fraction(1, 20), Fraction(9, 20), Fraction(1, 2))
    midpoint = tuple((a + b) / 2 for a, b in zip(outcomes_a, outcomes_b))
    assert sum(midpoint) == 1
    lower_bound = squared_distance(outcomes_a, outcomes_b) / 4
    assert lower_bound == Fraction(2, 25)
    assert squared_distance(midpoint, outcomes_a) == lower_bound
    assert squared_distance(midpoint, outcomes_b) == lower_bound

    print("PASS: identical equilibrium weights and unlabeled induction-time law")
    print("Median-horizon outcomes (A first, B first, neither):")
    print("  Model 1:", ", ".join(map(str, outcomes_a)))
    print("  Model 2:", ", ".join(map(str, outcomes_b)))
    print("Exact minimax excess multiclass Brier loss:", lower_bound)


if __name__ == "__main__":
    verify()
