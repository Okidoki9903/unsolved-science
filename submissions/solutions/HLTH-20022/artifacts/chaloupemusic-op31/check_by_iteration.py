"""Independent check of the claimed p=3 reversal formula (Beverton-Holt, periodic stocking/harvesting),
by brute iteration of the model (no Möbius algebra)."""
import random

def cycle_avg(K, mu, hs, sign):
    x = K
    for n in range(20000):
        x = K * mu * x / (K + (mu - 1) * x) + sign * hs[n % 3]
        if x <= 0:
            return None
    s = 0.0
    for n in range(3):          # 20000 is a multiple of... use phase-aligned sum of one period
        x = K * mu * x / (K + (mu - 1) * x) + sign * hs[(20000 + n) % 3]
        s += x
    return s / 3

def formula(K, mu, h, sign):
    g = [K * (mu + 1) + sign * (mu - 1) * hi for hi in h]
    den = 3 * (g[0] * g[1] - mu * K * K) * (g[0] * g[2] - mu * K * K) * (g[1] * g[2] - mu * K * K)
    return sign * K**4 * mu**2 * (mu - 1)**2 * (h[0] - h[1]) * (h[1] - h[2]) * (h[2] - h[0]) / den

rng = random.Random(7)
for sign, label in ((1, "stocking"), (-1, "harvesting")):
    n = worst = 0; signs_ok = 0; tested_sign = 0
    while n < 3000:
        K, mu = rng.uniform(0.5, 10), rng.uniform(1.05, 8)
        h = [rng.uniform(0, K * (2 if sign > 0 else 0.25)) for _ in range(3)]
        a, b = cycle_avg(K, mu, h, sign), cycle_avg(K, mu, [h[0], h[2], h[1]], sign)
        if a is None or b is None:
            continue
        n += 1
        d, f = a - b, formula(K, mu, h, sign)
        worst = max(worst, abs(d - f) / max(1e-12, abs(f)) if abs(f) > 1e-9 else 0)
        if abs(f) > 1e-9:
            tested_sign += 1; signs_ok += (d > 0) == (f > 0)
    print(f"{label}: {n} cases, max relative error {worst:.2e}, sign agreement {signs_ok}/{tested_sign}")
