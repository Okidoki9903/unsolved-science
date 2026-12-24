"""Exact demonstration (fractions) that under 3-periodic HARVESTING the order of the quotas can decide survival
of a given initial population, for the Beverton-Holt map x -> K mu x/(K+(mu-1)x) - h_n.
mu = 2, K = 3, x0 = 677/1000; quotas [1/10, 1/2, 4/5] versus the reversed orientation [1/10, 4/5, 1/2]."""
from fractions import Fraction as F

MU, K, X0, STEPS = F(2), F(3), F(677, 1000), 300


def orbit(hs):
    x = X0
    for n in range(STEPS):
        x = K * MU * x / (K + (MU - 1) * x) - hs[n % 3]
        if x <= 0:
            return n + 1, x
    return None, x


for hs in ([F(1, 10), F(1, 2), F(4, 5)], [F(1, 10), F(4, 5), F(1, 2)]):
    step, x = orbit(hs)
    tag = "extinct at step %d (x = %.6f <= 0, exact sign)" % (step, float(x)) if step else "positive for %d steps, x_%d = %.9f" % (STEPS, STEPS, float(x))
    print([str(h) for h in hs], tag)
