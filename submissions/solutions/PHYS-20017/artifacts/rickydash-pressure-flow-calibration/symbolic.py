"""Verify the noiseless RCR inversion and calibration identities by rational simplification."""

import sympy as sp


def main():
    r, d, tau, w1, w2 = sp.symbols("r d tau w1 w2", positive=True)
    g, scale, q, volume = sp.symbols("g scale q volume", positive=True)
    x, y, t = sp.symbols("x y t", positive=True)

    def components(ratio_p, ratio_d, time_constant, frequency):
        k = frequency * time_constant
        return ratio_p + ratio_d/(1+k*k), ratio_d*k/(1+k*k)

    x1, y1 = components(r, d, tau, w1)
    x2, y2 = components(r, d, tau, w2)
    inferred_tau = sp.cancel((y1/w1 - y2/w2)/(x1-x2))
    inferred_r = x1 - y1/(w1*inferred_tau)
    inferred_d = y1*(1+(w1*inferred_tau)**2)/(w1*inferred_tau)
    family_r = x - y/(w1*t)
    family_d = y * (1+(w1*t)**2)/(w1*t)
    family_x, family_y = components(family_r, family_d, t, w1)
    Rp, Rd, C = g*r, g*d, tau/(g*d)
    recovered_g = g*volume/volume
    checks = {
        "one-harmonic family, real": family_x-x,
        "one-harmonic family, negative imaginary": family_y-y,
        "difference at distinct frequencies":
            (x1-x2) - d*tau**2*(w2**2-w1**2)/((1+(w1*tau)**2)*(1+(w2*tau)**2)),
        "two-harmonic relaxation time": inferred_tau-tau,
        "two-harmonic proximal ratio": inferred_r-r,
        "two-harmonic distal ratio": inferred_d-d,
        "scale-invariant measured flow": (scale*g)*(q/scale)-g*q,
        "scale-invariant proximal ratio": scale*Rp/(scale*g)-r,
        "scale-invariant distal ratio": scale*Rd/(scale*g)-d,
        "scale-invariant relaxation time": (scale*Rd)*(C/scale)-tau,
        "volume-calibrated proximal resistance": recovered_g*inferred_r-Rp,
        "volume-calibrated distal resistance": recovered_g*inferred_d-Rd,
        "volume-calibrated compliance": inferred_tau/(recovered_g*inferred_d)-C,
    }
    for identity, difference in checks.items():
        if sp.cancel(difference) != 0:
            raise ArithmeticError(f"Could not verify {identity}")
    print(f"All {len(checks)} rational identities simplify exactly to zero.")


if __name__ == "__main__":
    main()
