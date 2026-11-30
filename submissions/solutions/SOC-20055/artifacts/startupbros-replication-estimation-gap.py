"""Independent re-check of SOC-20055 (estimation gap, many servers). Standard library only.

Written from the statement and the proof's formulas, not from the merged script:
  1. moments of X=(3/4)2^J and the posterior mean of the size given a label, by direct
     Bayes enumeration over (S, J) with exact rational tails (not a closed-form shortcut);
  2. the finite-k lower bound on the response-time ratio, built from the Pollaczek-Khinchine
     means with exact rho = 1-1/k^2, evaluated at every k in 2..3000 and shown, by a
     quadratic in k, to exceed 23/22 from the smallest such k onward;
  3. a separate tick-based SRPT simulator with random Bernoulli arrivals (not the merged
     five-batch enumeration) that checks the proof's pathwise inequalities V<=W<=V+2k,
     H<=k+U, at most k partly served jobs per size, and 4N <= W + H + 8k (half-units).
Results are written next to this file.
"""
import json
import pathlib
import random
from fractions import Fraction as F


def posterior_and_moments():
    r = F(1, 5)
    prior = {1: F(1, 2), 2: F(1, 2)}
    # P(J=j) = (1-r) r^j. Label z = (3/4) 2^n arises from S=1 with J=n and from S=2 with J=n-1.
    def pj(j):
        return (1 - r) * r ** j if j >= 0 else F(0)
    out = {}
    for n in range(0, 12):
        w1 = prior[1] * pj(n)
        w2 = prior[2] * pj(n - 1)
        out[n] = (w1 * 1 + w2 * 2) / (w1 + w2)
    cap = max(out.values())
    # moments of X: sum_j (3/4)^p 2^(jp) (1-r) r^j, exact geometric sum (needs 2^p r < 1)
    mom = []
    for p in (0, 1, 2):
        ratio = 2 ** p * r
        assert ratio < 1
        mom.append(F(3, 4) ** p * (1 - r) / (1 - ratio))
    return out, cap, mom


def ratio_bound(k):
    rho = 1 - F(1, k * k)
    lam = F(2, 3) * k * rho
    EY, EY2 = F(3, 2), F(5, 2)
    EV = lam * EY2 / (2 * (k - lam * EY))
    EU = (lam / 2) * 1 / (2 * (k - lam / 2))
    assert EV == 5 * (k * k - 1) / F(6), (k, EV)
    lower = F(6, 11) * EV                       # E[N_est] >= 6 E[V] / 11
    upper = EV / 2 + F(7, 2) * k + EU / 2        # E[N_perfect] <= E[V]/2 + 7k/2 + E[U]/2
    return lower / upper, (lower - upper) / lam


def separation_threshold():
    # 22*lower - 23*upper = 5k^2/12 - 161k/2 - 5/12 - 23/8 for the cruder EU<=1/4 bound
    f = lambda k: F(5, 12) * k * k - F(161, 2) * k - F(5, 12) - F(23, 8)
    k0 = next(k for k in range(2, 10 ** 4) if f(k) > 0)
    # positive at k0 and the quadratic's slope is positive at k0, so positive for all k >= k0
    slope_ok = 2 * F(5, 12) * k0 - F(161, 2) > 0
    return k0, bool(slope_ok), f(200) > 0 and (2 * F(5, 12) * 200 - F(161, 2)) > 0


def simulate(seed, k, ticks, p_arrive):
    """Tick model, sizes in half-units {2,4}. Perfect SRPT serves the k smallest residuals, 1 unit each."""
    rng = random.Random(seed)
    jobs = []  # [serial, size, residual]
    serial = 0
    V = 0
    U = 0
    checks = 0
    for _ in range(ticks):
        for _ in range(rng.choice((0, 0, 1, 2, 3)) if rng.random() < p_arrive else 0):
            s = rng.choice((2, 4))
            jobs.append([serial, s, s])
            serial += 1
            V += s
            if s == 2:
                U += s
        jobs.sort(key=lambda j: (j[2], j[0]))
        for j in jobs[:k]:
            j[2] -= 1
        jobs = [j for j in jobs if j[2] > 0]
        V = max(0, V - k)
        U = max(0, U - k)
        W = sum(j[2] for j in jobs)
        H = sum(j[2] for j in jobs if j[2] <= 2)
        assert V <= W <= V + 4 * k, "W bound"
        assert H <= U + 2 * k, "H bound"
        for sz in (2, 4):
            assert sum(1 for j in jobs if j[1] == sz and j[2] < sz) <= k, "partial jobs"
        assert 4 * len(jobs) <= W + H + 8 * k, "N bound"
        checks += 1
    return checks


if __name__ == "__main__":
    post, cap, mom = posterior_and_moments()
    assert post[0] == 1 and all(post[n] == F(11, 6) for n in range(1, 12))
    assert cap == F(11, 6) and mom == [1, 1, F(9, 4)]
    print("posterior mean for labels n>=1:", post[1], " n=0:", post[0], " moments:", [str(m) for m in mom])
    first_k, slope_ok, ok200 = separation_threshold()
    print("smallest k with ratio bound > 23/22 (cruder EU<=1/4):", first_k, "slope positive:", slope_ok, "k>=200 certificate:", ok200)
    exceed = all(ratio_bound(k)[0] > F(23, 22) for k in range(first_k + 1, 3001))
    r_big = ratio_bound(100000)
    print("ratio bound exceeds 23/22 for every k in", first_k + 1, "..3000:", exceed)
    print("ratio bound at k=1e5:", float(r_big[0]), " gap/k:", float(r_big[1]) / 100000, " 5/88 =", 5 / 88)
    total = 0
    for seed in range(60):
        for k in (1, 2, 3, 5):
            total += simulate(seed * 10 + k, k, 600, 0.9)
    print("pathwise inequality checks passed on random traces:", total)
    agree = exceed and ok200 and slope_ok
    print("AGREE" if agree else "DISAGREE")
    out = pathlib.Path(__file__).parent / "startupbros-replication-estimation-gap.out.json"
    out.write_text(json.dumps({"posterior_cap": str(cap), "moments": [str(m) for m in mom],
                               "first_k": first_k, "ratio_bound_k1e5": r_big[0].numerator / r_big[0].denominator,
                               "path_checks": total, "agree": agree}, indent=1))
