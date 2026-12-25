"""Independently recover worst localization error from actual intersecting cue disks."""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import numpy as np
from source import geo_distances


def geographic_caps(points):
    @lru_cache(None)
    def cap(mask):
        ids = [i for i in range(len(points)) if mask >> i & 1]
        xyz = points[ids]
        if len(ids) <= 1:
            return 0.0
        c = list(xyz)
        for a, b in combinations(xyz, 2):
            c.append(a + b)
        for a, b, d in combinations(xyz, 3):
            n = np.cross(b - a, d - a)
            if np.linalg.norm(n) > 1e-16:
                c.append(n if n @ a > 0 else -n)
        c = np.array(c)
        c /= np.linalg.norm(c, axis=1)[:, None]
        # Vectorized spherical angular distances for every candidate estimating point.
        cosine = c @ xyz.T
        sine = np.linalg.norm(np.cross(c[:, None, :], xyz[None, :, :]), axis=2)
        return float(6371.0088 * np.min(np.max(np.arctan2(sine, cosine), axis=1)))

    return cap


def arrangement(rows, known_year, r, cap, reconstructed=False):
    groups = defaultdict(list)
    for row in rows:
        groups[row["year"] if known_year else 0].append(row)
    best = 0.0
    maxsites = 1
    for v in groups.values():
        if reconstructed:
            z = np.array(
                [
                    [
                        s["F"] * np.cos(np.radians(s["I"])),
                        s["F"] * np.sin(np.radians(s["I"])),
                    ]
                    for s in v
                ]
            )
        else:
            z = np.array([[s["H"], s["Z"]] for s in v], float)
        bits = np.array([1 << s["index"] for s in v])
        i, j = np.triu_indices(len(z), 1)
        vec = z[j] - z[i]
        d2 = np.sum(vec**2, axis=1)
        ok = (d2 > 0) & (d2 <= 4 * r * r + 1e-8)
        i, j, vec, d2 = i[ok], j[ok], vec[ok], d2[ok]
        mid = (z[i] + z[j]) / 2
        perp = (
            np.stack((-vec[:, 1], vec[:, 0]), axis=1)
            * np.sqrt(np.maximum(0, r * r / d2 - 0.25))[:, None]
        )
        candidates = np.concatenate((z, mid + perp, mid - perp))
        masks = set()
        for k in range(0, len(candidates), 256):
            a = candidates[k : k + 256]
            inside = (
                np.sum((a[:, None, :] - z[None, :, :]) ** 2, axis=2) <= r * r + 1e-6
            )
            m = np.bitwise_or.reduce(np.where(inside, bits, 0), axis=1)
            masks.update(map(int, np.unique(m)))
        for mask in masks:
            best = max(best, cap(mask))
            maxsites = max(maxsites, mask.bit_count())
    return dict(minimax_error_km=best, largest_ambiguous_site_count=maxsites)
