#!/usr/bin/env python3
"""Compare one-electron Dirac threshold charges at fixed outer and RMS radii."""
import json

import mpmath as mp

mp.mp.dps = 45
ALPHA_INV = mp.mpf("137.035999177")
LAMBDA_FM = mp.mpf("386.15926744")
# Potential coefficients in powers of (r/R)^2, and mean (r/R)^2.
PROFILES = {
    "shell": ((1,), mp.mpf(1)),
    "uniform_ball": ((mp.mpf(3)/2, -mp.mpf(1)/2), mp.mpf(3)/5),
    "linear_density": ((mp.mpf(15)/8, -mp.mpf(5)/4, mp.mpf(3)/8), mp.mpf(3)/7),
    "quadratic_density": ((mp.mpf(35)/16, -mp.mpf(35)/16,
                           mp.mpf(21)/16, -mp.mpf(5)/16), mp.mpf(1)/3),
}


def inside(q, radius, shape, order=40):
    potential = [q*s for s in shape]
    lower_potential = [2*radius - potential[0], *[-term for term in potential[1:]]]
    g = [mp.mpf(1)]
    f = [lower_potential[0]/3]
    for n in range(1, order+1):
        g.append(sum(coef*f[n-k-1]
                     for k,coef in enumerate(potential[:n]))/(2*n))
        f.append(sum(coef*g[n-k]
                     for k,coef in enumerate(lower_potential[:n+1]))/(2*n+3))
    step = len(shape)
    coefficient_sum = max(sum(abs(x) for x in potential),
                          sum(abs(x) for x in lower_potential))
    ratio = coefficient_sum / (2*(order+1))
    assert ratio < 1
    last_maximum = max(abs(x) for x in g[-step:] + f[-step:])
    tail = last_maximum*step*ratio/(1-ratio)
    return sum(g), sum(f), g, tail


def positive_interior_bound(g, tail):
    # Bound each polynomial term between the endpoints of each subinterval.
    grid = [mp.mpf(i)/32 for i in range(33)]
    bound = min(sum(c*(a if c >= 0 else b)**n for n,c in enumerate(g))
                for a,b in zip(grid, grid[1:]))
    return bound - tail


def exterior(q, radius):
    x = mp.sqrt(8*q*radius)
    sigma = 2*mp.sqrt(q*q-1)
    nu = 1j*sigma
    top = mp.re(mp.besselk(nu, x))
    derivative = -mp.re(mp.besselk(nu-1,x) + mp.besselk(nu+1,x))/2
    return top, x*derivative/2, x, sigma


def matching(charge, outer_fm, shape, order=40):
    q = charge / ALPHA_INV
    radius = outer_fm / LAMBDA_FM
    g, f, _, _ = inside(q, radius, shape, order)
    k, dk, _, _ = exterior(q, radius)
    return (g + q*f)*k - g*dk


def profile_case(radius_fm, mode, shape, normalized_second_moment):
    outer = radius_fm if mode == "outer_radius" else radius_fm/mp.sqrt(normalized_second_moment)
    previous_z = 138
    previous_f = matching(previous_z, outer, shape, 55)
    for z in range(140, 192, 2):
        value = matching(z, outer, shape, 55)
        if previous_f * value < 0:
            break
        previous_z, previous_f = z, value
    else:
        raise ValueError("No threshold found in range")
    root = mp.findroot(lambda z: matching(z, outer, shape, 65), (previous_z,z),
                       solver="secant", maxsteps=75)
    assert previous_z < root < z
    halfwidth = mp.mpf("1e-10")
    low, high = root-halfwidth, root+halfwidth
    assert matching(low, outer, shape, 50)*matching(high, outer, shape, 50) < 0
    assert abs(matching(root, outer, shape, 85)) < mp.mpf("1e-30"), (root, outer, shape)
    q, radius = root/ALPHA_INV, outer/LAMBDA_FM
    g, f, coefficients, tail = inside(q, radius, shape, 85)
    interior_lower = positive_interior_bound(coefficients,tail)
    k, _, x, sigma = exterior(q, radius)
    assert k > 0 and interior_lower > 0, (root, radius, shape, k, interior_lower)
    if x < sigma:
        assert mp.log(sigma/x) < mp.pi/sigma
        assert mp.re(mp.besselk(1j*sigma,sigma)) > 0
    if len(shape) == 1:
        wave_num = mp.sqrt(q*(q-2*radius))
        assert abs((g+q*f)/g - wave_num/mp.tan(wave_num)) < mp.mpf("1e-36")
    return {
        "critical_Z": float(mp.nint(root*10**10)/10**10),
        "outer_radius_fm": float(mp.nint(outer*10**10)/10**10),
        "interior_scaled_upper_lower_bound": float(mp.floor(interior_lower*10**9)/10**9),
        "interior_series_tail_bound": float(tail),
    }


def main():
    rows = {}
    for mode in ("outer_radius", "rms_radius"):
        rows[mode] = {}
        for radius in (4,5,6,7,8,10):
            rows[mode][str(radius)] = {
                name: profile_case(mp.mpf(radius),mode,*profile)
                for name,profile in PROFILES.items()
            }
    shell_reference = mp.mpf(str(rows["rms_radius"]["7"]["shell"]["critical_Z"]))
    shape, moment = PROFILES["quadratic_density"]
    equivalent = mp.findroot(
        lambda rms: matching(shell_reference, rms/mp.sqrt(moment), shape, 65),
        (7, mp.mpf("7.4")),
    )
    assert 7 < equivalent < 8
    print(json.dumps({
        "critical_1s_thresholds": rows,
        "quadratic_rms_matching_shell_at_7_fm": float(mp.nint(equivalent*10**10)/10**10),
    }, indent=2))


if __name__ == "__main__":
    main()
