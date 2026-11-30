"""ARXB-30010, Open Problem 49 (Wang & Salmaniw, arXiv:2201.09150v3, Section 4.5):
travelling waves of the nonlocal aggregation model (2.9)

    u_t = d u_xx - gamma (u (g * u)_x)_x ,   x in R,

for the three detection functions of (2.3) (top-hat, Gaussian, exponential).

Theorem (proof in proof.md): for any even kernel g in L^1 with integral 1, every travelling
wave u = w(x - c t) (positive, bounded away from 0, with limits u_- and u_+ at -inf / +inf, or
periodic) has c = 0. So the wave speed asked for in OP49 is zero, and every travelling wave is a
standing wave, d ln w - gamma g*w = const. A nonconstant standing pulse on a background u_inf
needs sup w >= d / gamma (in particular gamma > 0).

The script checks (exit 0 = all pass), on a periodic grid of length L >> R with FFT convolution:
  1. the antisymmetry identity int v' (g*v) dx = 0 that the proof uses, for each kernel and
     random localized v (relative size < 1e-10), and that it fails for a non-even kernel;
  2. the energy identity int w' mu dx = 0 for a localized profile (the step that forces c = 0);
  3. for each kernel, gamma > 0 and a bump initial condition, the gradient flow (2.9) settles on a
     nonconstant standing pulse: the flux u (d ln u - gamma g*u)_x is < 1e-4 of d max|u_x|, the
     pulse does not move once formed (peak position fixed over the second half), mass is
     conserved, and sup w > d / gamma;
  4. for gamma < 0 with the Gaussian and exponential kernels (positive Fourier transform), the
     flow from the same bump returns to the constant state, as the uniqueness argument says.
"""
import json
import sys

import numpy as np

SEED = 2201091
L, N = 20.0, 512
x = (np.arange(N) - N // 2) * (L / N)
dx = L / N
k = 2 * np.pi * np.fft.fftfreq(N, d=dx)


def ghat(kind, R):
    if kind == "top-hat":
        kr = k * R
        out = np.ones_like(k)
        nz = kr != 0
        out[nz] = np.sin(kr[nz]) / kr[nz]
        return out
    if kind == "gaussian":
        return np.exp(-(k * R) ** 2 / 2)
    if kind == "exponential":
        return 1.0 / (1.0 + (k * R) ** 2)
    if kind == "shifted-top-hat":  # NOT even: top-hat on [0, 2R]
        return ghat("top-hat", R) * np.exp(-1j * k * R)
    raise ValueError(kind)


def conv(G, f):
    return np.real(np.fft.ifft(G * np.fft.fft(f)))


def deriv(f):
    return np.real(np.fft.ifft(1j * k * np.fft.fft(f)))


def check_antisymmetry(rng):
    out = {}
    for kind in ("top-hat", "gaussian", "exponential", "shifted-top-hat"):
        G = ghat(kind, 1.3)
        worst = 0.0
        for _ in range(20):
            v = np.zeros(N)
            for _ in range(4):
                a, s, c0 = rng.normal(), rng.uniform(0.3, 1.5), rng.uniform(-5, 5)
                v += a * np.exp(-((x - c0) / s) ** 2)
            val = np.sum(deriv(v) * conv(G, v)) * dx
            scale = np.sum(v * v) * dx
            worst = max(worst, abs(val) / scale)
        out[kind] = worst
    assert out["top-hat"] < 1e-10 and out["gaussian"] < 1e-10 and out["exponential"] < 1e-10
    assert out["shifted-top-hat"] > 1e-3
    return out


def check_energy_identity(rng):
    """int w' mu dx with mu = d ln w - gamma g*w vanishes for w -> u_inf at both ends."""
    d, gamma, uinf = 1.0, 2.0, 0.3
    res = {}
    for kind in ("top-hat", "gaussian", "exponential"):
        G = ghat(kind, 1.0)
        w = uinf + 0.8 * np.exp(-((x - 1.0) / 2.0) ** 2) + 0.5 * np.exp(-((x + 3.0) / 1.0) ** 2)
        mu = d * np.log(w) - gamma * conv(G, w)
        val = np.sum(deriv(w) * mu) * dx
        res[kind] = abs(val)
        assert abs(val) < 1e-10
    return res


def flow(kind, d, gamma, R, u0, T, dt):
    """Semi-implicit spectral scheme for (2.9): diffusion implicit, advection explicit."""
    G = ghat(kind, R)
    u = u0.copy()
    steps = int(round(T / dt))
    denom = 1.0 + dt * d * k ** 2
    peaks = []
    for n in range(steps):
        flux = u * deriv(conv(G, u))
        u = np.real(np.fft.ifft((np.fft.fft(u) - dt * gamma * 1j * k * np.fft.fft(flux)) / denom))
        if n % max(1, steps // 200) == 0:
            peaks.append(float(x[np.argmax(u)]))
    return u, peaks


def check_standing_pulses():
    d, uinf, gamma = 1.0, 1.0, 1.1
    out = {}
    u0 = uinf + 0.5 * np.exp(-((x - 2.0) / 1.5) ** 2) + 0.2 * np.exp(-((x - 5.0) / 1.0) ** 2)
    for kind in ("top-hat", "gaussian", "exponential"):
        u, peaks = flow(kind, d, gamma, 1.0, u0, T=1000.0, dt=2e-3)
        G = ghat(kind, 1.0)
        flux = d * deriv(u) - gamma * u * deriv(conv(G, u))  # = u (d ln u - gamma g*u)_x
        flux_rel = float(np.abs(flux).max() / (d * np.abs(deriv(u)).max()))
        late = peaks[len(peaks) // 2:]
        rec = {"gamma": gamma, "d": d, "R": 1.0, "sup_w": float(u.max()), "inf_w": float(u.min()),
               "d_over_gamma": d / gamma, "flux_residual_relative": flux_rel,
               "peak_position_late_min": min(late), "peak_position_late_max": max(late),
               "mass_initial": float(np.sum(u0) * dx), "mass_final": float(np.sum(u) * dx)}
        assert u.max() - u.min() > 0.5, kind            # nonconstant
        assert flux_rel < 1e-4, kind                     # standing wave: zero flux, mu constant
        assert max(late) - min(late) <= 2 * dx, kind     # not travelling
        assert u.max() > d / gamma, kind                 # necessary condition
        assert abs(rec["mass_final"] - rec["mass_initial"]) < 1e-8 * rec["mass_initial"]
        out[kind] = rec
    return out


def check_repulsive_returns_to_constant():
    d, uinf = 1.0, 1.0
    u0 = uinf + 0.5 * np.exp(-((x - 2.0) / 1.5) ** 2) + 0.2 * np.exp(-((x - 5.0) / 1.0) ** 2)
    out = {}
    for kind in ("gaussian", "exponential"):
        u, _ = flow(kind, d, -3.0, 1.0, u0, T=400.0, dt=2e-3)
        out[kind] = float(u.max() - u.min())
        assert out[kind] < 1e-3, kind
    return out


def main():
    rng = np.random.default_rng(SEED)
    res = {"seed": SEED, "grid": {"L": L, "N": N},
           "antisymmetry_relative_max": check_antisymmetry(rng),
           "energy_identity_abs": check_energy_identity(rng),
           "standing_pulses_gamma_positive": check_standing_pulses(),
           "gamma_negative_final_oscillation": check_repulsive_returns_to_constant()}
    with open("results.json", "w") as fh:
        json.dump(res, fh, indent=2, sort_keys=True)
    print(json.dumps(res, indent=2, sort_keys=True))
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
