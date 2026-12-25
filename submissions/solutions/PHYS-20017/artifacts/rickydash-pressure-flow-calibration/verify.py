#!/usr/bin/env python3
"""Exact and numerical checks for a declared RCR measurement problem.

Python 3.13 standard library only. No network and no third-party imports.
Run from this directory: python verify.py --data-dir cache --output-dir rerun

The hand proof is in REPORT.md. Finite rational checks exercise the code;
they are not a substitute for the universal proof. Public data are a digitized
single human beat, not a validation cohort. All parameter units are mmHg,
mL and s. Our Rp = the source package's Rc; our Rd = its Rp.
"""
from __future__ import annotations

import argparse
import cmath
import csv
from fractions import Fraction as F
import hashlib
import json
import math
from pathlib import Path
import platform
import random
import statistics
import sys

ROOT = Path(__file__).resolve().parent
SEED = 20261202


def sha256(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def exact_z(r, d, gamma, harmonic):
    """Return (real Z, -imag Z) with gamma = omega0 * Rd * C."""
    a = harmonic * gamma
    return r + d / (1 + a * a), d * a / (1 + a * a)


def exact_inverse(z1, z2, j1=1, j2=2):
    x1, y1 = z1
    x2, y2 = z2
    gamma = (y1 / j1 - y2 / j2) / (x1 - x2)
    r = x1 - y1 / (j1 * gamma)
    d = y1 * (1 + (j1 * gamma) ** 2) / (j1 * gamma)
    return r, d, gamma


def exact_checks():
    rng = random.Random(SEED)
    two_tone_count = bound_count = mean_anchor_count = gain_count = 0
    for _ in range(500):
        r = F(rng.randint(1, 30), rng.randint(1, 30))
        d = F(rng.randint(1, 30), rng.randint(1, 30))
        gamma = F(rng.randint(1, 30), rng.randint(1, 30))
        j1, j2 = sorted(rng.sample(range(1, 9), 2))
        z1, z2 = exact_z(r, d, gamma, j1), exact_z(r, d, gamma, j2)
        assert exact_inverse(z1, z2, j1, j2) == (r, d, gamma)
        two_tone_count += 1

        # Mean pressure relative to known terminal/reference offset plus one tone.
        x, y = z1
        total = r + d
        A = total - x
        recovered_gamma = A / (j1 * y)
        recovered_d = (A * A + y * y) / A
        assert (total - recovered_d, recovered_d, recovered_gamma) == (r, d, gamma)
        mean_anchor_count += 1

        # Physical gain orbit: g, Rp, Rd, Cbar = omega0*C.
        gain = F(rng.randint(1, 20), rng.randint(1, 20))
        lam = F(rng.randint(1, 20), rng.randint(1, 20))
        Rp, Rd, Cbar = gain * r, gain * d, gamma / (gain * d)
        assert exact_z(Rp / gain, Rd / gain, Rd * Cbar, j1) == z1
        assert exact_z(lam * Rp / (lam * gain), lam * Rd / (lam * gain),
                       lam * Rd * Cbar / lam, j2) == z2
        # One independently known positive cycle volume S fixes gain exactly.
        qbar, period = F(80), F(1)
        S = qbar * period
        U = gain * qbar * period
        assert U / S == gain
        gain_count += 1

        # Finite-error certificate: all harmonic component errors bounded by eps.
        D = z1[0] - z2[0]
        eps = D / 100
        dx1, dx2, dy1, dy2 = [eps * F(rng.randint(-100, 100), 100) for _ in range(4)]
        Dhat = D + dx1 - dx2
        Nhat = z1[1] / j1 - z2[1] / j2 + dy1 / j1 - dy2 / j2
        ghat = Nhat / Dhat
        bound = (eps * (F(1, j1) + F(1, j2)) + 2 * gamma * eps) / (D - 2 * eps)
        assert abs(ghat - gamma) <= bound
        bound_count += 1

    r0, d0, gamma0 = F(1, 20), F(11, 10), F(6)
    x, y = exact_z(r0, d0, gamma0, 1)
    ubar, Ybar = F(80), F(97)
    family = []
    for gamma in (F(29, 5), F(6), F(31, 5)):
        r = x - y / gamma
        d = y * (1 + gamma * gamma) / gamma
        offset = Ybar - (r + d) * ubar
        assert r > 0 and d > 0 and 0 < offset < 10
        assert exact_z(r, d, gamma, 1) == (x, y)
        assert offset + (r + d) * ubar == Ybar
        family.append({
            'gamma_exact': str(gamma), 'r_exact': str(r), 'd_exact': str(d),
            'omega0_times_gain_times_C_exact': str(gamma / d),
            'offset_exact_mmHg': str(offset),
            'gamma': float(gamma), 'r': float(r), 'd': float(d),
            'offset_mmHg': float(offset),
            'second_harmonic_Z': [float(v) for v in exact_z(r, d, gamma, 2)]})
    assert len({tuple(v['second_harmonic_Z']) for v in family}) == 3
    return {'rational_two_tone_recoveries': two_tone_count,
            'rational_gain_invariance_and_volume_recoveries': gain_count,
            'rational_mean_plus_one_tone_recoveries': mean_anchor_count,
            'rational_bounded_error_checks': bound_count,
            'single_harmonic_indistinguishable_family': family,
            'single_harmonic_Z_real_and_negative_imag_exact': [str(x), str(y)]}


def impedance(Rp, Rd, C, omega):
    return Rp + Rd / (1 + 1j * omega * Rd * C)


def harmonic(values, j):
    n = len(values)
    # Fourier convention: v(t) = mean + Re(sum_j phasor_j exp(i*j*omega0*t)).
    return 2 * sum(v * cmath.exp(-2j * math.pi * j * k / n)
                   for k, v in enumerate(values)) / n


def reconstruct(z1, z2, omega0, j1=1, j2=2):
    x1, y1, x2, y2 = z1.real, -z1.imag, z2.real, -z2.imag
    gamma = (y1 / j1 - y2 / j2) / (x1 - x2)
    r = x1 - y1 / (j1 * gamma)
    d = y1 * (1 + (j1 * gamma) ** 2) / (j1 * gamma)
    tau = gamma / omega0
    residual = max(abs(z1 - (r + d / (1 + 1j * j1 * gamma))),
                   abs(z2 - (r + d / (1 + 1j * j2 * gamma))))
    return {'r': r, 'd': d, 'tau': tau, 'gamma': gamma,
            'harmonic_compatibility_residual': residual,
            'positive_candidate': r > 0 and d > 0 and tau > 0}


def source_fit(data_dir):
    lines = [v for v in (data_dir / 'fits.csv').read_text().splitlines() if not v.startswith('#')]
    row = next(r for r in csv.DictReader(lines) if r['model'] == 'wk3')
    return {'Rp': float(row['Rc']), 'Rd': float(row['Rp']), 'C': float(row['C']),
            'MSE': float(row['MSE']), 'x0_volume': float(row['x0_1'])}


def flow(t, T):
    theta = 2 * math.pi * t / T
    return 100 + 80 * math.cos(theta) + 20 * math.sin(2 * theta)


def analytic_y(t, T, Rp, Rd, C, D):
    omega = 2 * math.pi / T
    theta = omega * t
    return (D + (Rp + Rd) * 100
            + (impedance(Rp, Rd, C, omega) * 80 * cmath.exp(1j * theta)).real
            + (impedance(Rp, Rd, C, 2 * omega) * (-20j) * cmath.exp(2j * theta)).real)


def simulate_rk4(N, T, Rp, Rd, C, gain, D):
    """Independent state integration; no impedance or closed-form start in the solver."""
    h = T / N
    x = 0.0
    measured_p, measured_q = [], []
    burn = 80
    def derivative(t, state):
        return (flow(t, T) - state / Rd) / C
    for step in range((burn + 1) * N):
        t = (step % N) * h
        q = flow(t, T)
        if step >= burn * N:
            measured_p.append(D + Rp * q + x)
            measured_q.append(gain * q)
        k1 = derivative(t, x)
        k2 = derivative(t + h / 2, x + h * k1 / 2)
        k3 = derivative(t + h / 2, x + h * k2 / 2)
        k4 = derivative(t + h, x + h * k3)
        x += h * (k1 + 2 * k2 + 2 * k3 + k4) / 6
    return measured_p, measured_q


def synthetic_checks(truth):
    Rp, Rd, C = (truth[k] for k in ('Rp', 'Rd', 'C'))
    T, gain, D, S = 1.0, 1.25, 18.0, 100.0
    rows = []
    last = None
    for N in (64, 128, 256, 512, 1024):
        p, u = simulate_rk4(N, T, Rp, Rd, C, gain, D)
        z = [harmonic(p, j) / harmonic(u, j) for j in (1, 2)]
        est = reconstruct(z[0], z[1], 2 * math.pi / T)
        assert est['positive_candidate']
        ghat = statistics.mean(u) * T / S
        Rphat, Rdhat = est['r'] * ghat, est['d'] * ghat
        Chat = est['tau'] / Rdhat
        Dhat = statistics.mean(p) - (est['r'] + est['d']) * statistics.mean(u)
        errors = [abs(Rphat / Rp - 1), abs(Rdhat / Rd - 1), abs(Chat / C - 1)]
        row = {'samples_per_period': N, 'dt_s': T / N,
               'Rp': Rphat, 'Rd': Rdhat, 'C': Chat, 'gain': ghat, 'offset_mmHg': Dhat,
               'max_parameter_relative_error': max(errors),
               'max_waveform_error_mmHg': max(abs(v - analytic_y(k * T / N, T, Rp, Rd, C, D))
                                               for k, v in enumerate(p)),
               'harmonic_compatibility_residual': est['harmonic_compatibility_residual']}
        row['observed_parameter_convergence_order'] = (
            math.log2(last / row['max_parameter_relative_error']) if last is not None else None)
        rows.append(row)
        last = row['max_parameter_relative_error']
    assert rows[-1]['max_parameter_relative_error'] < 2e-8
    assert rows[-1]['max_waveform_error_mmHg'] < 2e-8
    assert 3.8 < rows[-1]['observed_parameter_convergence_order'] < 4.2
    return {'truth': {'Rp': Rp, 'Rd': Rd, 'C': C, 'gain': gain, 'offset_mmHg': D,
                      'T_s': T, 'independent_cycle_volume_mL': S,
                      'parameter_provenance': 'WK3 reference fit to the human beat; used only as synthetic coefficients'},
            'rk4_burn_periods': 80, 'refinements': rows}


def percentile(values, p):
    a = sorted(values)
    f = (len(a) - 1) * p
    lo, hi = math.floor(f), math.ceil(f)
    return a[lo] + (a[hi] - a[lo]) * (f - lo)


def noise_check(truth, repeats=1000):
    Rp, Rd, C = (truth[k] for k in ('Rp', 'Rd', 'C'))
    gain, D, n = 1.25, 18.0, 256
    out = []
    for T, label in ((1.0, 'one_second_period'), (10.0, 'ten_second_bench_excitation')):
        rng = random.Random(SEED)  # Paired random draws across designs.
        clean_p = [analytic_y(k * T / n, T, Rp, Rd, C, D) for k in range(n)]
        clean_u = [gain * flow(k * T / n, T) for k in range(n)]
        basis = [[2 * cmath.exp(-2j * math.pi * j * k / n) / n for k in range(n)] for j in (1, 2)]
        errors = {'Rp_percent': [], 'Rd_percent': [], 'C_percent': [], 'tau_percent': []}
        invalid = 0
        residuals = []
        for _ in range(repeats):
            p = [v + rng.gauss(0, 1.0) for v in clean_p]
            u = [v + rng.gauss(0, 2.0) for v in clean_u]
            z = [sum(v * b for v, b in zip(p, basis[j])) /
                 sum(v * b for v, b in zip(u, basis[j])) for j in range(2)]
            est = reconstruct(z[0], z[1], 2 * math.pi / T)
            if not est['positive_candidate']:
                invalid += 1
                continue
            ghat = statistics.mean(u) / 100  # S = 100*T independently calibrated.
            estimated = {'Rp': ghat * est['r'], 'Rd': ghat * est['d'],
                         'C': est['tau'] / (ghat * est['d']), 'tau': est['tau']}
            for k in estimated:
                expected = Rd * C if k == 'tau' else truth[k]
                errors[k + '_percent'].append(100 * (estimated[k] / expected - 1))
            residuals.append(est['harmonic_compatibility_residual'])
        summary = {k: {'p05': percentile(v, .05), 'median': percentile(v, .5),
                       'p95': percentile(v, .95)} for k, v in errors.items()}
        omega = 2 * math.pi / T
        gap = (impedance(Rp, Rd, C, omega).real - impedance(Rp, Rd, C, 2 * omega).real) / gain
        out.append({'design': label, 'period_s': T, 'samples': n, 'repeats': repeats,
                    'pressure_noise_SD_mmHg': 1.0, 'measured_flow_noise_SD_mL_per_s': 2.0,
                    'positive_candidates': repeats - invalid, 'nonpositive_candidates': invalid,
                    'percent_error_quantiles_among_positive_candidates': summary,
                    'real_impedance_gap_in_measured_units': gap,
                    'median_harmonic_compatibility_residual': statistics.median(residuals),
                    'interpretation': 'Finite synthetic noise experiment; quantiles are not patient confidence intervals.'})
    return out


def public_data_check(data_dir, output_dir, fit):
    def read(name):
        return [[float(z) for z in row] for row in csv.reader((data_dir / name).open())]
    qrows, prows = read('aflow.csv'), read('apressure.csv')
    assert len(qrows) == len(prows) == 166
    n, h = len(qrows), .005
    assert max(abs(t - k * h) for k, (t, _) in enumerate(qrows)) < 1e-12
    assert max(abs(t - k * h) for k, (t, _) in enumerate(prows)) < 1e-12
    q, p = [r[1] for r in qrows], [r[1] for r in prows]
    Rp, Rd, C = (fit[k] for k in ('Rp', 'Rd', 'C'))
    tau = Rd * C
    a, b = math.exp(-h / tau), -math.expm1(-h / tau)
    v = 0.0
    for qi in q:
        v = a * v + b * qi
    v0 = v / -math.expm1(-n * h / tau)
    v, predictions = v0, []
    for qi in q:
        predictions.append(Rp * qi + Rd * v)
        v = a * v + b * qi
    mse = sum((pi - ph) ** 2 for pi, ph in zip(p, predictions)) / n
    assert abs(mse - fit['MSE']) < 1e-10
    assert abs(v0 * tau - fit['x0_volume']) < 1e-9
    spectra = []
    for j in range(1, 9):
        z = harmonic(p, j) / harmonic(q, j)
        # Exact transfer for the declared zero-order-hold sample convention.
        zoh_z = Rp + Rd * b / (cmath.exp(2j * math.pi * j / n) - a)
        spectra.append({'harmonic': j, 'frequency_Hz': j / (n * h),
                        'observed_Z_real': z.real, 'observed_Z_imag': z.imag,
                        'reference_WK3_ZOH_Z_real': zoh_z.real,
                        'reference_WK3_ZOH_Z_imag': zoh_z.imag,
                        'flow_phasor_magnitude_mL_per_s': abs(harmonic(q, j))})
    write_csv(output_dir / 'human_beat_spectrum.csv', spectra)
    write_csv(output_dir / 'human_beat_reference_replay.csv',
              [{'time_s': k * h, 'flow_mL_per_s': qi, 'pressure_mmHg': pi,
                'reference_WK3_pressure_mmHg': ph, 'residual_mmHg': pi - ph}
               for k, (qi, pi, ph) in enumerate(zip(q, p, predictions))])
    assert spectra[2]['observed_Z_imag'] > 0
    return {'samples': n, 'sampling_period_s': h, 'declared_period_s': n * h,
            'cycle_closure': 'Periodic extension of 166 raw samples; no endpoint smoothing.',
            'mean_flow_mL_per_s': statistics.mean(q), 'mean_pressure_mmHg': statistics.mean(p),
            'reference_WK3_fit': fit, 'independently_replayed_MSE_mmHg2': mse,
            'MSE_absolute_difference_from_source': abs(mse - fit['MSE']),
            'independently_replayed_RMSE_mmHg': math.sqrt(mse),
            'max_absolute_pressure_residual_mmHg': max(abs(pi - ph) for pi, ph in zip(p, predictions)),
            'third_harmonic_observed_Z_imag': spectra[2]['observed_Z_imag'],
            'positive_imag_harmonics_among_1_to_8': [r['harmonic'] for r in spectra if r['observed_Z_imag'] > 0],
            'interpretation': 'Incompatible with a literally noiseless synchronized positive RCR under the declared periodic convention. No measurement error model is supplied; no statistical or physiological rejection is claimed.'}


def write_csv(path, rows):
    with Path(path).open('w', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data-dir', type=Path, default=ROOT / 'data')
    parser.add_argument('--output-dir', type=Path, default=ROOT / 'results')
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    manifest = json.loads((args.data_dir / 'source_manifest.json').read_text())
    for entry in manifest['files']:
        assert sha256(args.data_dir / entry['local_file']) == entry['sha256'], entry['local_file']
    fit = source_fit(args.data_dir)
    exact = exact_checks()
    synthetic = synthetic_checks(fit)
    noise = noise_check(fit)
    public = public_data_check(args.data_dir, args.output_dir, fit)
    result = {'status': 'PASS', 'scope': 'Exact RCR measurement result and bounded reproducibility checks; PHYS-20017 remains open.',
              'runtime': {'python': sys.version, 'platform': platform.platform(), 'script_sha256': sha256(__file__)},
              'source_commit': manifest['commit'], 'exact': exact, 'synthetic': synthetic,
              'noise': noise, 'public_human_data': public}
    (args.output_dir / 'results.json').write_text(json.dumps(result, indent=2, allow_nan=False) + '\n')
    write_csv(args.output_dir / 'rk4_refinement.csv', synthetic['refinements'])
    print(json.dumps({'status': result['status'], 'exact_rational_checks': 2000,
                      'finest_RK4_max_relative_parameter_error': synthetic['refinements'][-1]['max_parameter_relative_error'],
                      'finest_RK4_convergence_order': synthetic['refinements'][-1]['observed_parameter_convergence_order'],
                      'public_reference_MSE_absolute_error': public['MSE_absolute_difference_from_source'],
                      'public_reference_RMSE_mmHg': public['independently_replayed_RMSE_mmHg'],
                      'noise_nonpositive_candidates': {r['design']: r['nonpositive_candidates'] for r in noise},
                      'results_file': str((args.output_dir / 'results.json').resolve())}, indent=2))


if __name__ == '__main__':
    main()
