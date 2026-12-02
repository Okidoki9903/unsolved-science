"""Globally nearest points on a piecewise-linear approximation to the outer wall."""

import numpy as np
from scipy.spatial import cKDTree

from mesh import evaluate


def triangulate(elements, resolution):
    grid = np.linspace(-1.0, 1.0, resolution + 1)
    points = np.array([[evaluate(elements, x, y)[0] for y in grid] for x in grid])
    p = points[:-1, :-1]
    q = points[1:, :-1]
    r = points[1:, 1:]
    s = points[:-1, 1:]
    tris = np.concatenate(
        (np.stack((p, q, r), axis=-2), np.stack((p, r, s), axis=-2)), axis=0
    )
    return tris.reshape(-1, 3, 3)


def point_triangles(points, triangles):
    a, b, c = np.moveaxis(triangles, 1, 0)
    ab = b - a
    ac = c - a
    ap = points - a
    dot = lambda x, y: np.einsum("ij,ij->i", x, y)
    d00 = dot(ab, ab)
    d01 = dot(ab, ac)
    d11 = dot(ac, ac)
    d20 = dot(ap, ab)
    d21 = dot(ap, ac)
    det = d00 * d11 - d01 * d01
    if np.any(det <= 0):
        raise ValueError("Collapsed triangle")
    alpha = (d11 * d20 - d01 * d21) / det
    beta = (d00 * d21 - d01 * d20) / det
    inside = (alpha >= 0) & (beta >= 0) & (alpha + beta <= 1)
    projected = a + alpha[:, None] * ab + beta[:, None] * ac
    if not np.all(inside):
        excluded = ~inside
        q = points[excluded]
        candidates = []
        for tail, head in ((a, b), (b, c), (c, a)):
            tail = tail[excluded]
            edge = head[excluded] - tail
            t = np.clip(dot(q - tail, edge) / dot(edge, edge), 0, 1)
            candidates.append(tail + t[:, None] * edge)
        trial = np.stack(candidates, axis=1)
        nearest = ((trial - q[:, None, :]) ** 2).sum(axis=2).argmin(axis=1)
        projected[excluded] = trial[np.arange(len(q)), nearest]
    return projected


def closest(points, tris):
    centers = tris.mean(axis=1)
    max_radius = np.sqrt(np.max(np.sum((tris - centers[:, None, :]) ** 2, axis=2)))
    center_tree = cKDTree(centers)
    vertex_tree = cKDTree(tris.reshape(-1, 3))
    result = []
    for start in range(0, len(points), 128):
        query = points[start : start + 128]
        upper = vertex_tree.query(query)[0]
        # If any point on a triangle can beat the nearest vertex, its centroid
        # lies within this radius by the triangle inequality and convexity.
        rings = center_tree.query_ball_point(
            query, upper + max_radius + 1e-8, return_sorted=True
        )
        sizes = np.array([len(row) for row in rings])
        if np.any(sizes == 0):
            raise ArithmeticError("Nearest vertex not covered")
        which = np.concatenate(rings)
        repeated = np.repeat(query, sizes, axis=0)
        candidate = point_triangles(repeated, tris[which])
        cost = np.sum((repeated - candidate) ** 2, axis=1)
        offsets = np.r_[0, sizes.cumsum()]
        picked = [
            lo + int(np.argmin(cost[lo:hi]))
            for lo, hi in zip(offsets[:-1], offsets[1:])
        ]
        result.append(candidate[picked])
    return np.vstack(result)
