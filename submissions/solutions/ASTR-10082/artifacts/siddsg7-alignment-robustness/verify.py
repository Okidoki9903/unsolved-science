"""Verify the axes and enclosure for the Frobenius-minimal perturbation."""

import argparse
import json
from pathlib import Path

import numpy as np
from scipy.special import sph_harm_y

RMS_PER_FROBENIUS = np.sqrt(2/15)
GRID_SIZE = 65536


def from_coefficients(pairs):
    return np.array([complex(*pair) for pair in pairs])


def momentum_axis(pos):
    l = len(pos) - 1
    values = np.arange(-l, l+1)
    a = np.concatenate((((-1.)**np.arange(l, 0, -1)) * np.conj(pos[:0:-1]), pos))
    raising = np.diag(np.sqrt(l*(l+1) - values[:-1]*(values[:-1]+1)), k=-1)
    angular = np.array([((raising + raising.T)/2) @ a,
                        ((raising - raising.T)/(2j)) @ a, values*a])
    val, vec = np.linalg.eigh((angular.conj() @ angular.T).real)
    return vec[:, -1], val


def quadrupole(pos):
    def temperature(n):
        colatitude = np.arccos(n[2])
        longitude = np.arctan2(n[1], n[0])
        values = sph_harm_y(2, np.arange(3), colatitude, longitude)
        return np.real(values @ (pos * [1, 2, 2]))

    axes = np.eye(3)
    q = np.diag([temperature(v) for v in axes])
    for i, j in ((0, 1), (0, 2), (1, 2)):
        q[i, j] = q[j, i] = temperature((axes[i] + axes[j])/np.sqrt(2)) - (q[i, i] + q[j, j])/2
    assert abs(np.trace(q)) < 1e-12
    q -= np.trace(q)*np.eye(3)/3
    assert abs((np.linalg.norm(q)*RMS_PER_FROBENIUS)**2 - np.sum(abs(pos)**2 * [1, 2, 2])/(4*np.pi)) < 1e-10
    return q


def angle(v, w):
    return float(np.degrees(np.arccos(np.clip(abs(v @ w), 0, 1))))


def nearest_for_axis(q, v, e1, e2):
    basis = np.array([e1, e2, v])
    frame = np.einsum('a...i,ij,b...j->...ab', basis, q, basis)
    c = frame[..., 2, 2]
    center = (frame[..., 0, 0] + frame[..., 1, 1])/2
    half_gap = np.hypot((frame[..., 0, 0] - frame[..., 1, 1])/2, frame[..., 0, 1])
    order_violation = np.maximum(abs(c-center) - half_gap, 0)
    return np.sqrt(2*np.sum(frame[..., :2, 2]**2, axis=-1) + order_violation**2/2)


def construct_for_axis(q, v, e1, e2):
    basis = np.array([e1, e2, v])
    frame = basis @ q @ basis.T
    bvals, bvecs = np.linalg.eigh(frame[:2, :2])
    c = frame[2, 2]
    if c < bvals[0]:
        c = bvals[0] = (c+bvals[0])/2
    if c > bvals[1]:
        c = bvals[1] = (c+bvals[1])/2
    result = np.zeros((3, 3))
    result[:2, :2] = bvecs @ np.diag(bvals) @ bvecs.T
    result[2, 2] = c
    return basis.T @ result @ basis


def circle(q, axis, threshold):
    theta = np.radians(threshold)
    reference = np.eye(3)[np.argmin(np.abs(axis))]
    x = np.cross(axis, reference)
    x /= np.linalg.norm(x)
    y = np.cross(axis, x)
    phi = np.arange(GRID_SIZE) * (2*np.pi/GRID_SIZE)
    radial = np.cos(phi)[:, None]*x + np.sin(phi)[:, None]*y
    tangent = -np.sin(phi)[:, None]*x + np.cos(phi)[:, None]*y
    v = np.cos(theta)*axis + np.sin(theta)*radial
    meridian = -np.sin(theta)*axis + np.cos(theta)*radial
    distances = nearest_for_axis(q, v, meridian, tangent)
    idx = int(np.argmin(distances))
    nearest = construct_for_axis(q, v[idx], meridian[idx], tangent[idx])
    upper = distances[idx]
    assert abs(np.linalg.norm(nearest-q) - upper) < 1e-10
    assert abs(np.trace(nearest)) < 1e-10
    assert np.linalg.norm(nearest@v[idx]-np.linalg.eigvalsh(nearest)[1]*v[idx]) < 1e-10
    assert abs(angle(v[idx], axis) - threshold) < 1e-9
    grid_margin = 2*np.linalg.norm(q)*np.pi/GRID_SIZE
    return [float(max(0, upper-grid_margin)*RMS_PER_FROBENIUS), float(upper*RMS_PER_FROBENIUS)]


def analyze(entry):
    recovered = {}
    for nside, harmonics in entry['alms_microkelvin'].items():
        a2 = from_coefficients(harmonics['2'])
        a3 = from_coefficients(harmonics['3'])
        q = quadrupole(a2)
        evals, evecs = np.linalg.eigh(q)
        axis2 = evecs[:, 1]
        independent2, _ = momentum_axis(a2)
        assert abs(axis2 @ independent2) > 1 - 1e-12
        axis3, _ = momentum_axis(a3)
        recovered[nside] = q, axis2, axis3, evals
    q, axis2, axis3, evals = recovered['256']
    start = angle(axis2, axis3)
    longitude, latitude = np.radians([264.021, 48.253])
    dipole = np.array([np.cos(latitude)*np.cos(longitude), np.cos(latitude)*np.sin(longitude), np.sin(latitude)])
    dipole_tensor = np.outer(dipole, dipole) - np.eye(3)/3
    changed = {}
    for coefficient in (-8, -4, 0, 4, 8):
        _, vectors = np.linalg.eigh(q + coefficient*dipole_tensor)
        changed[str(coefficient)] = angle(vectors[:, 1], axis3)
    return {
        'map': entry['map'],
        'unperturbed_axis_angle_degrees': start,
        'resolution_control_degrees': {k: angle(d2, d3) for k, (_, d2, d3, _) in recovered.items()},
        'eigenvalues_microkelvin': evals.tolist(),
        'quadrupole_rms_microkelvin': float(np.linalg.norm(q)*RMS_PER_FROBENIUS),
        'nearest_middle_axis_degeneracy_rms_microkelvin': float(np.min(np.diff(evals))*RMS_PER_FROBENIUS/np.sqrt(2)),
        'minimum_added_rms_microkelvin_bounds': {str(theta): [0., 0.] if start >= theta else circle(q, axis3, theta)
                                                 for theta in (15, 30, 45, 60, 90)},
        'axis_angle_under_additional_dipole_template_degrees': changed,
    }


def analytic_controls():
    # With the unperturbed middle axis as reference, rotate toward the closer
    # neighboring eigenvector. For tilt <= 45 degrees the variance bound is
    # attained. At and beyond 45 degrees the two eigenvalues can coalesce.
    rng = np.random.default_rng(381)
    checked = 0
    for gaps in ((1., 4.), (3., 1.), (2., 2.), (1.1, 1.4)):
        frame, _ = np.linalg.qr(rng.normal(size=(3, 3)))
        values = np.array([-gaps[0], 0, gaps[1]])
        values -= values.mean()
        q = frame @ np.diag(values) @ frame.T
        for theta in (7, 15, 30, 45, 60, 85):
            low, high = circle(q, frame[:, 1], theta)
            exact = RMS_PER_FROBENIUS * min(gaps) * np.sin(2*np.radians(min(theta, 45)))/np.sqrt(2)
            assert low - 1e-11 <= exact <= high + 1e-11
            checked += 1
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('alms', type=Path)
    args = parser.parse_args()
    rows = [analyze(entry) for entry in json.loads(args.alms.read_text())]
    print(json.dumps({'analytic_controls_checked': analytic_controls(), 'maps': rows}, indent=2))


if __name__ == '__main__':
    main()
