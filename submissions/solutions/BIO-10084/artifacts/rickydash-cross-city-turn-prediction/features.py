"""Build common eligible focal-bird rows and strictly earlier predictor windows."""

import numpy as np

HORIZONS = (2, 4)
MODELS = ("own", "geometry", "nearest", "companions", "time_shift")


def dot(a, b):
    return np.sum(a * b, axis=-1)


def cross(a, b):
    return a[..., 0] * b[..., 1] - a[..., 1] * b[..., 0]


def windows(x, anchor, start, stop):
    left = anchor + start
    right = anchor + stop
    delta = x[right, :, :2] - x[left, :, :2]
    speed = np.linalg.norm(delta, axis=-1) * 5 / (stop - start)
    unit = delta / np.where(speed > 0, speed, 1.0)[..., None] * (5 / (stop - start))
    measured = np.where(np.isfinite(x[:, :, 2]), x[:, :, 2], 0.0)
    counts = np.concatenate([np.zeros_like(measured[:1]), measured.cumsum(axis=0)])
    good = (
        (counts[right + 1] - counts[left] >= (stop - start + 1) * 0.6)
        & np.isfinite(speed)
        & (speed >= 5)
        & (speed <= 35)
    )
    return unit, speed, good


def build(names, first, x):
    idx = np.arange((-first) % 5, len(x), 5)
    idx = idx[(idx >= 20) & (idx + 25 < len(x))]
    motion = [windows(x, idx, -lag - 4, -lag) for lag in (0, 4, 8, 16)]
    future = [windows(x, idx, h * 5, h * 5 + 5) for h in HORIZONS]
    head, speed, _ = motion[0]
    old, prior_speed, _ = motion[1]
    valid_neighbor = motion[0][2] & motion[1][2]
    focal_ok = np.logical_and.reduce([s[2] for s in motion + future])
    position = x[idx, :, :2]
    rows = []
    for j, bird in enumerate(names):
        u = head[:, j]
        rel = position - position[:, j : j + 1, :]
        ds = np.linalg.norm(rel, axis=-1)
        good = valid_neighbor & (ds <= 100) & np.isfinite(ds)
        good[:, j] = False
        count = good.sum(axis=1)
        select = focal_ok[:, j] & (count >= 3)
        if select.sum() < 40:
            continue
        ix = np.flatnonzero(select)
        closest = np.argmin(np.where(good, ds, np.inf), axis=1)
        time = np.arange(len(idx))
        near_dist = ds[time, closest]
        front = dot(u[:, None, :], rel)
        side = cross(u[:, None, :], rel)

        def avg(values):
            return np.where(good, values, 0.0).sum(axis=1) / np.maximum(count, 1)

        geometry = np.column_stack(
            [
                front[time, closest],
                side[time, closest],
                near_dist,
                avg(front),
                avg(side),
                np.sqrt(avg(ds**2)),
                count,
            ]
        )
        # Neighbor features use only its current and preceding 0.8 s displacements.
        companion_signals = [
            dot(u[:, None, :], head),
            cross(u[:, None, :], head),
            dot(old, head),
            cross(old, head),
            speed,
            speed - prior_speed,
        ]
        nearest = np.column_stack([a[time, closest] for a in companion_signals])
        companions = np.column_stack([avg(a) for a in companion_signals])
        # A shifted feature vector follows the donor's focal frame.
        aligned = companions[ix]
        shifted = np.roll(aligned, len(ix) // 2, axis=0)
        if not np.all(np.abs(idx[ix] - np.roll(idx[ix], len(ix) // 2)) >= 100):
            raise ValueError("Shift below 20 seconds")
        static = [speed[:, j]]
        for unit, s, _ in motion[1:]:
            static.extend([dot(unit[:, j], u), cross(unit[:, j], u), s[:, j]])
        ys = []
        own = []
        for h, (target, _, _) in zip(HORIZONS, future, strict=True):
            terms = list(static)
            for lag, (unit, _, _) in zip((0.8, 1.6), motion[1:3], strict=True):
                turn = (
                    np.arctan2(cross(unit[:, j], u), dot(unit[:, j], u))
                    * (h + 0.5 + 0.4)
                    / lag
                )
                terms.extend([np.cos(turn), np.sin(turn)])
            own.append(np.column_stack(terms)[ix])
            ys.append(
                np.column_stack([dot(u, target[:, j]), cross(u, target[:, j])])[ix]
            )
        rows.append(
            {
                "bird": bird,
                "cs": (first + idx[ix]) * 20,
                "own": np.stack(own, axis=1),
                "geometry": geometry[ix],
                "nearest": nearest[ix],
                "companions": aligned,
                "time_shift": shifted,
                "y": np.stack(ys, axis=1),
            }
        )
    if not rows:
        return None
    out = {
        k: np.concatenate([r[k] for r in rows])
        for k in ("cs", "own", "geometry", "nearest", "companions", "time_shift", "y")
    }
    out["birds"] = np.concatenate([np.repeat(r["bird"], len(r["cs"])) for r in rows])
    for k in out:
        if k != "birds" and not np.isfinite(out[k]).all():
            raise ValueError("Nonfinite features")
    if np.max(abs(np.linalg.norm(out["y"], axis=-1) - 1)) > 1e-10:
        raise ValueError("Targets are not unit vectors")
    return out


def design(flight, model, horizon):
    terms = [flight["own"][:, horizon]]
    if model != "own":
        terms.append(flight["geometry"])
    if model in ("nearest", "companions", "time_shift"):
        terms.append(flight[model])
    return np.column_stack(terms)
