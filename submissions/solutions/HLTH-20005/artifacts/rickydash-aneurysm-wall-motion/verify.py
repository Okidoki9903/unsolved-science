"""Check the Abaqus calculations using labelled VTU displacements and independent interpolation."""

from argparse import ArgumentParser
import json
from pathlib import Path
from zipfile import ZipFile
from xml.etree import ElementTree as ET

import numpy as np
from scipy.linalg import eigvalsh

from mesh import read_mesh, LOCAL_NODES, shape, evaluate
from nearest import triangulate, closest
from analysis import sample, stretches


def vtu_field(archive):
    with ZipFile(archive) as z:
        root = ET.fromstring(z.read("Ground Truth/FE_nodes_displacement.vtu"))

    def values(name):
        return np.fromstring(root.find(f'.//DataArray[@Name="{name}"]').text, sep=" ")

    ids = values("_node_tags").astype(int)
    index = np.argsort(ids)
    assert np.array_equal(ids[index], np.arange(1, len(ids) + 1))
    return values("nodes").reshape(-1, 3)[index], values("U").reshape(-1, 3)[index]


def monomials(x, y):
    return np.array([1, x, y, x * y, x * x, y * y, x * x * y, x * y * y])


def basis(x, y):
    interpolation = np.array([monomials(u, v) for u, v in LOCAL_NODES])
    dx = np.array([0, 1, 0, y, 2 * x, 0, 2 * x * y, y * y])
    dy = np.array([0, 0, 1, x, 0, 2 * y, x * x, 2 * x * y])
    return np.stack(
        [np.linalg.solve(interpolation.T, row) for row in (monomials(x, y), dx, dy)]
    )


def integral(points, u, faces):
    ref = points[faces]
    displacement = u[faces]
    coords = (-np.sqrt(3 / 5), 0.0, np.sqrt(3 / 5))
    weights = (5 / 9, 8 / 9, 5 / 9)
    total = tangent = area = 0.0
    for i, s in enumerate(coords):
        for j, t in enumerate(coords):
            weights8, du, dv = basis(s, t)
            a = du @ ref
            b = dv @ ref
            cross = np.cross(a, b)
            jac = np.linalg.norm(cross, axis=1)
            w = weights[i] * weights[j] * jac
            motion = weights8 @ displacement
            area += w.sum()
            total += np.dot(w, (motion**2).sum(axis=1))
            tangent += np.dot(w, (np.cross(motion, cross) ** 2).sum(axis=1) / jac**2)
    return area, (total / area) ** 0.5, (tangent / area) ** 0.5, tangent / total


def exact_triangle_distances(q, tris):
    # Check all edges plus perpendicular projections interior to a triangle.
    a, b, c = np.moveaxis(tris, 1, 0)
    normal = np.cross(b - a, c - a)
    norm = np.linalg.norm(normal, axis=1)
    nhat = normal / norm[:, None]
    signed = np.sum((q - a) * nhat, axis=1)
    proj = q - signed[:, None] * nhat
    inside = np.ones(len(a), dtype=bool)
    squares = []
    for p, r in ((a, b), (b, c), (c, a)):
        edge = r - p
        inside &= np.einsum("ij,ij->i", np.cross(edge, proj - p), normal) >= -1e-12
        scalar = np.clip(
            np.einsum("ij,ij->i", q - p, edge) / np.sum(edge**2, axis=1), 0, 1
        )
        squares.append(((q - p - scalar[:, None] * edge) ** 2).sum(axis=1))
    squares.append(np.where(inside, signed * signed, np.inf))
    return np.min(squares) ** 0.5


def verify(archive, folder):
    source, target, faces, caps, _ = read_mesh(archive)
    points, u = vtu_field(archive)
    if max(abs(points - source).ravel()) > 6e-6:
        raise ValueError("VTU reference coordinates differ")
    field_max = np.max(np.linalg.norm((target - source) - u, axis=1))
    if field_max > 5e-5:
        raise ValueError(f"VTU displacement mismatch {field_max}")
    assert np.max(np.linalg.norm(u[caps], axis=1)) < 1e-9

    area, rms, trms, fraction = integral(points, u, faces)
    result = json.loads((folder / "result.json").read_text())
    original = result["surface_quadrature"]["3"]["whole_exterior"]
    for actual, key, tol in [
        (area, "reference_area_mm2", 0.01),
        (rms, "total_rms_mm", 0.00003),
        (trms, "tangential_rms_mm", 0.00003),
        (fraction, "fraction_squared_motion_tangential", 0.00005),
    ]:
        if abs(actual - original[key]) > tol:
            raise ValueError((key, actual, original[key]))

    checks = 0
    for s, t in [*LOCAL_NODES, (0.321, -0.478), (-0.2, 0.75)]:
        assert np.max(np.abs(shape(s, t) - basis(s, t))) < 1e-12
    flat = np.array([[s, t, 0.0] for s, t in LOCAL_NODES])[None, :, :]
    translated = flat + np.array([0.3, -0.4, 2.0])
    _, _, _, all_motion, tangent, _, lam = sample(flat, translated, 0.27, 0.44)
    assert (
        np.isclose(tangent[0], 0.5)
        and np.isclose(all_motion[0], np.sqrt(4.25))
        and np.max(abs(lam - 1)) < 1e-12
    )
    affine = flat * np.array([1.15, 0.87, 1.0])
    assert np.allclose(sample(flat, affine, -0.3, 0.4)[-1], [[0.87, 1.15]])
    rotation = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    assert np.allclose(sample(flat, flat @ rotation.T, 0, 0)[-1], [[1, 1]])
    assert (
        max(float(np.abs(basis(*node)[0][i] - 1)) for i, node in enumerate(LOCAL_NODES))
        < 1e-12
    )

    ids = np.linspace(0, len(faces) - 1, 12, dtype=int)
    for s, t in [(0.17, 0.63), (-0.1, -0.2)]:
        _, dx, dy = evaluate(source[faces[ids]], s, t)
        _, ex, ey = evaluate(target[faces[ids]], s, t)
        series = stretches(dx, dy, ex, ey)
        for k in range(len(ids)):
            j0 = np.column_stack((dx[k], dy[k]))
            j1 = np.column_stack((ex[k], ey[k]))
            expected = np.sqrt(eigvalsh(j1.T @ j1, j0.T @ j0))
            assert np.max(abs(expected - series[k])) < 1e-10
            checks += 1
    at = basis(0, 0)[0] @ source[faces[ids]]
    nearest_max = 0.0
    for level in (2, 4):
        tris = triangulate(target[faces], level)
        matched = closest(at, tris)
        for point, delta in zip(at, np.linalg.norm(matched - at, axis=1), strict=True):
            nearest_max = max(
                nearest_max, abs(delta - exact_triangle_distances(point, tris))
            )
    assert nearest_max < 1e-8
    receipt = {
        "vtu_nodes": len(points),
        "maximum_vtu_vs_deck_vector_discrepancy_mm": float(field_max),
        "independent_reference_area_mm2": float(area),
        "independent_total_rms_mm": float(rms),
        "independent_tangential_rms_mm": float(trms),
        "independent_fraction_squared_tangential": float(fraction),
        "independent_generalized_eigenvalue_checks": checks,
        "all_triangle_searches": 2 * len(ids),
        "largest_distance_difference_mm": float(nearest_max),
    }
    (folder / "verification.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("results", type=Path)
    a = p.parse_args()
    verify(a.archive, a.results)
