"""Replay the CatWISE photometric dipole Fisher calculation."""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np
from astropy.io import fits

C_KM_S = 299792.458
BETA_CMB = 369.82 / C_KM_S
CMB_LON, CMB_LAT = np.deg2rad([264.021, 48.253])
MAG_FACTOR = 2.5 / np.log(10.0)
COLOR_SLOPE = 2.5 * np.log10(4.6 / 3.4)
COLOR_ZERO = 2.5 * np.log10(309.54 / 171.787)
FITS_SHA256 = "1fc8bcfc19da3602037dc7bdaa1a044a1d0c13cc76816b21c9e97e68f014605d"

DESIGNS = (
    ("primary", (13.4, 16.2, 7), (0.88, 1.68, 8)),
    ("coarse", (13.4, 16.2, 4), (0.88, 1.68, 4)),
    ("fine", (13.4, 16.2, 14), (0.88, 1.68, 16)),
    ("bright", (13.4, 15.8, 6), (0.88, 1.68, 8)),
)
HALF_WIDTHS = (0.02, 0.04, 0.06)


def load(path):
    with path.open("rb") as stream:
        checksum = hashlib.file_digest(stream, "sha256").hexdigest()
    assert checksum == FITS_SHA256
    with fits.open(path, memmap=True) as hdus:
        table = hdus[1].data
        assert len(table) == 1_604_392
        magnitude = np.array(table["w1"])
        color = magnitude - np.asarray(table["w2"])
        lon = np.deg2rad(table["l"])
        lat = np.deg2rad(table["b"])
    z = np.sin(lat) * np.sin(CMB_LAT) + np.cos(lat) * np.cos(CMB_LAT) * np.cos(lon - CMB_LON)
    valid = (
        np.isfinite(magnitude) & np.isfinite(color) & np.isfinite(z)
        & (np.abs(lat) >= np.deg2rad(30))
    )
    return magnitude[valid], color[valid], z[valid]


def counts_2d(m, c, m_edges, c_edges):
    return np.histogram2d(m, c, bins=(m_edges, c_edges))[0]


def strip(m, c, weights, levels, edges, h):
    integrals = []
    for edge in levels:
        choose = np.abs(m - edge) < h
        weighted = None if weights is None else weights[choose]
        counts = np.histogram(c[choose], bins=edges, weights=weighted)[0]
        integrals.append(counts / (2 * h))
    return np.asarray(integrals)


def bin_model(m, c, m_edges, c_edges, h):
    q = MAG_FACTOR * (1 + (c - COLOR_ZERO) / COLOR_SLOPE)
    rates = counts_2d(m, c, m_edges, c_edges)
    assert np.min(rates) >= 20
    # Boundary flux of density under negative shifts of magnitude and color.
    m_faces = strip(m, c, None, m_edges, c_edges, h)
    c_faces = strip(c, m, None, c_edges, m_edges, h).T
    q_faces = strip(m, c, q, m_edges, c_edges, h)
    gray = np.diff(m_faces, axis=0) / rates
    chromatic_zero_point = np.diff(c_faces, axis=1) / rates
    velocity = np.diff(q_faces, axis=0) / rates
    return rates, np.stack([gray, chromatic_zero_point, velocity], axis=-1)


def centers_and_residual(rates, scores):
    mass = rates.flatten() / rates.sum()
    scores = scores.reshape(-1, 3)
    centered = scores - mass @ scores
    gray, differential, doppler = centered.T
    design = np.column_stack([gray, differential])
    sqrt_mass = np.sqrt(mass)
    coefficients, _, rank, _ = np.linalg.lstsq(
        sqrt_mass[:, None] * design, sqrt_mass * doppler, rcond=None
    )
    assert rank == 2
    residual = doppler - design @ coefficients
    assert np.max(np.abs(design.T @ (mass * residual))) < 1e-10
    assert abs(mass @ residual) < 1e-10
    return mass, centered, residual, coefficients


def forecast(m, c, z, m_edges, c_edges, half_width):
    rates, scores = bin_model(m, c, m_edges, c_edges, half_width)
    mass, centered, residual, coefficients = centers_and_residual(rates, scores)
    admitted = (
        (m >= m_edges[0]) & (m <= m_edges[-1])
        & (c >= c_edges[0]) & (c <= c_edges[-1])
    )
    axis = z[admitted]
    assert len(axis) == rates.sum()
    axis_variance = axis.var()
    sky_information = len(axis) * axis_variance
    fixed_calibration_information = sky_information * (mass @ centered[:, 2] ** 2)
    free_calibration_information = sky_information * (mass @ residual**2)
    assert 0 < free_calibration_information <= fixed_calibration_information
    # Cross-check the joint Fisher Schur complement using direct block algebra.
    joint = sky_information * centered.T @ (mass[:, None] * centered)
    schur = joint[2, 2] - joint[2, :2] @ np.linalg.solve(joint[:2, :2], joint[:2, 2])
    assert np.isclose(free_calibration_information, schur, atol=1e-7, rtol=1e-10)
    return {
        "sources": len(axis),
        "minimum_bin_count": int(rates.min()),
        "axis_variance": axis_variance,
        "velocity_score_sd": np.sqrt(mass @ centered[:, 2] ** 2),
        "projected_score_sd": np.sqrt(mass @ residual**2),
        "gray_and_color_coefficients_mag_per_beta": coefficients.tolist(),
        "information_fraction_retained": free_calibration_information / fixed_calibration_information,
        "cmb_signal_sigma_fixed_calibration": BETA_CMB * np.sqrt(fixed_calibration_information),
        "cmb_signal_sigma_free_calibration": BETA_CMB * np.sqrt(free_calibration_information),
        "independent_sources_for_3sigma_same_design": int(
            np.ceil(len(axis) * 9 / (BETA_CMB**2 * free_calibration_information))
        ),
    }


def check_invariance(m, c, m_edges, c_edges):
    rates, scores = bin_model(m, c, m_edges, c_edges, 0.04)
    mass, _, residual, _ = centers_and_residual(rates, scores)
    shifted = scores.copy()
    shifted[:, :, 2] += 7 * scores[:, :, 0] - 2 * scores[:, :, 1] + 11
    _, _, shifted_residual, _ = centers_and_residual(rates, shifted)
    assert np.allclose(residual, shifted_residual, rtol=0, atol=1e-10)
    constant_alpha = scores.copy()
    constant_alpha[:, :, 2] = 2.3 * scores[:, :, 0]
    _, _, constant_residual, _ = centers_and_residual(rates, constant_alpha)
    assert np.max(np.abs(constant_residual)) < 1e-10
    # Replay a finite shift of the actual photometry rather than drawing a mock.
    q = MAG_FACTOR * (1 + (c - COLOR_ZERO) / COLOR_SLOPE)
    checks = {}
    for name, dm, dc in (
        ("gray", 1, 0),
        ("differential", 0, 1),
        ("doppler", q, 0),
    ):
        changes = []
        for epsilon in (0.005, 0.01):
            plus = counts_2d(m - epsilon * dm, c - epsilon * dc, m_edges, c_edges).ravel()
            minus = counts_2d(m + epsilon * dm, c + epsilon * dc, m_edges, c_edges).ravel()
            projected_derivative = float(
                residual @ (plus / plus.sum() - minus / minus.sum()) / (2 * epsilon)
            )
            changes.append(projected_derivative / (mass @ residual**2))
        checks[name] = changes
    return checks


def compute(path):
    m, c, z = load(path)
    output = {"source_sha256": FITS_SHA256, "designs": {}}
    for name, m_grid, c_grid in DESIGNS:
        m_edges = np.linspace(m_grid[0], m_grid[1], m_grid[2] + 1)
        c_edges = np.linspace(c_grid[0], c_grid[1], c_grid[2] + 1)
        output["designs"][name] = {
            "w1_edges": m_edges.tolist(),
            "color_edges": c_edges.tolist(),
            "bandwidths": {
                str(h): forecast(m, c, z, m_edges, c_edges, h) for h in HALF_WIDTHS
            },
        }
        if name == "primary":
            output["primary_finite_shift_response_ratios"] = check_invariance(m, c, m_edges, c_edges)
    return output


def compare(actual, expected):
    if isinstance(actual, dict):
        assert actual.keys() == expected.keys()
        for key in actual:
            compare(actual[key], expected[key])
    elif isinstance(actual, list):
        assert len(actual) == len(expected)
        for a, b in zip(actual, expected, strict=True):
            compare(a, b)
    elif isinstance(actual, float):
        assert np.isclose(actual, expected, rtol=1e-9, atol=1e-10), (actual, expected)
    else:
        assert actual == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("catalog", type=Path)
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    output = compute(args.catalog)
    if args.write:
        args.write.write_text(json.dumps(output, indent=2) + "\n")
    else:
        expected = json.loads(Path(__file__).with_name("results.json").read_text())
        compare(output, expected)
        print("PASS: 12 conditional Fisher calculations, raw finite shifts and null checks")


if __name__ == "__main__":
    main()
