"""Test wall-normal and nearest-surface AAA displacement models against labelled tissue motion."""

import argparse
import json
from pathlib import Path
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.spatial import cKDTree

from mesh import read_mesh, evaluate
from nearest import triangulate, closest


def weighted_quantile(x, weights, p):
    indices = np.argsort(x, kind="stable")
    order = weights[indices].cumsum()
    return float(x[indices[np.searchsorted(order, p * order[-1])]])


def stretches(dx, dy, ex, ey):
    jac0 = np.stack((dx, dy), axis=1)
    jac1 = np.stack((ex, ey), axis=1)
    g0 = jac0 @ jac0.transpose(0, 2, 1)
    g1 = jac1 @ jac1.transpose(0, 2, 1)
    inv_l = np.linalg.inv(np.linalg.cholesky(g0))
    return np.sqrt(np.linalg.eigvalsh(inv_l @ g1 @ inv_l.transpose(0, 2, 1)))


def sample(ref, tar, x, y):
    pos, dx, dy = evaluate(ref, x, y)
    end, ex, ey = evaluate(tar, x, y)
    raw_normal = np.cross(dx, dy)
    area = np.linalg.norm(raw_normal, axis=1)
    if np.any(area < 1e-12):
        raise ValueError("Degenerate surface face")
    normal = raw_normal / area[:, None]
    u = end - pos
    comp = np.sum(normal * u, axis=1)
    remainder = u - comp[:, None] * normal
    lam = stretches(dx, dy, ex, ey)
    return (
        pos,
        end,
        area,
        np.linalg.norm(u, axis=1),
        np.linalg.norm(remainder, axis=1),
        comp,
        lam,
    )


def metrics(samples, tag):
    a, m, t, n, lmin, lmax = (
        samples[k] for k in ("area", "motion", "tangent", "normal", "small", "large")
    )
    mean = lambda v: float(np.average(v, weights=a))
    m2 = mean(m * m)
    t2 = mean(t * t)
    n2 = mean(n * n)
    if abs(m2 - t2 - n2) > 1e-9:
        raise ArithmeticError("Orthogonal decomposition failed")
    result = {
        "domain": tag,
        "reference_area_mm2": float(a.sum()),
        "quadrature_samples": len(a),
        "total_rms_mm": m2**0.5,
        "normal_rms_mm": n2**0.5,
        "tangential_rms_mm": t2**0.5,
        "fraction_squared_motion_tangential": t2 / m2,
    }
    for name, arr in (
        ("motion_mm", m),
        ("tangential_mm", t),
        ("minimum_principal_stretch", lmin),
        ("maximum_principal_stretch", lmax),
        ("area_ratio", lmin * lmax),
    ):
        result[name + "_median"] = weighted_quantile(arr, a, 0.5)
        result[name + "_p95"] = weighted_quantile(arr, a, 0.95)
    return result


def quadrature(ref, tar, cap_tree, order):
    co, w = leggauss(order)
    collected = {
        k: []
        for k in (
            "area",
            "motion",
            "tangent",
            "normal",
            "small",
            "large",
            "cap_distance",
        )
    }
    face_area = np.zeros(len(ref))
    for i, x in enumerate(co):
        for j, y in enumerate(co):
            pos, _, area, motion, tangent, normal, lam = sample(ref, tar, x, y)
            weight = area * w[i] * w[j]
            face_area += weight
            for key, z in zip(
                collected,
                (
                    weight,
                    motion,
                    tangent,
                    normal,
                    lam[:, 0],
                    lam[:, 1],
                    cap_tree.query(pos)[0],
                ),
                strict=True,
            ):
                collected[key].append(z)
    data = {k: np.concatenate(v) for k, v in collected.items()}
    core = data["cap_distance"] > 5
    return (
        {
            "whole_exterior": metrics(data, "all exterior faces"),
            "outside_5mm_caps": metrics(
                {k: x[core] for k, x in data.items()},
                "more than 5 mm from both sets of fixed nodes",
            ),
        },
        face_area,
    )


def surface_baseline(x, y, area, motion, tangent, tar, resolution):
    tris = triangulate(tar, resolution)
    match = closest(x, tris)
    err = np.linalg.norm(match - y, axis=1)
    true_sq = np.average(motion**2, weights=area)
    err_sq = np.average(err**2, weights=area)
    return {
        "resolution": resolution,
        "triangles": len(tris),
        "sample_centers": len(x),
        "true_rms_displacement_mm": float(np.sqrt(true_sq)),
        "nearest_point_vector_error_rms_mm": float(np.sqrt(err_sq)),
        "nearest_point_vector_error_median_mm": weighted_quantile(err, area, 0.5),
        "nearest_point_vector_error_p95_mm": weighted_quantile(err, area, 0.95),
        "squared_error_relative_to_true_squared_motion": float(err_sq / true_sq),
        "normal_oracle_vector_error_rms_at_same_centers_mm": float(
            np.sqrt(np.average(tangent**2, weights=area))
        ),
        "nearest_point_shift_rms_mm": float(
            np.sqrt(np.average(np.sum((match - x) ** 2, axis=1), weights=area))
        ),
    }


def run(archive, output):
    x, y, faces, cap, element_count = read_mesh(archive)
    ref = x[faces]
    tar = y[faces]
    cap_tree = cKDTree(x[cap])
    out = {
        "mesh_nodes": len(x),
        "volume_elements": element_count,
        "outer_quadratic_faces": len(faces),
        "fixed_cap_nodes": len(cap),
    }
    res = {}
    primary_area = None
    for order in (2, 3, 4):
        res[str(order)], face_area = quadrature(ref, tar, cap_tree, order)
        if order == 3:
            primary_area = face_area
    out["surface_quadrature"] = res
    center, endpoint, _, motion, tangent, _, _ = sample(ref, tar, 0, 0)
    out["nearest_surface"] = {
        str(k): surface_baseline(
            center, endpoint, primary_area, motion, tangent, tar, k
        )
        for k in (2, 4)
    }
    output.mkdir(parents=True, exist_ok=True)
    (output / "result.json").write_text(json.dumps(out, indent=2) + "\n")
    return out


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("archive", type=Path)
    p.add_argument("result_dir", type=Path)
    args = p.parse_args()
    result = run(args.archive, args.result_dir)
    print(json.dumps(result["surface_quadrature"]["3"], indent=2))
    print(json.dumps(result["nearest_surface"], indent=2))
