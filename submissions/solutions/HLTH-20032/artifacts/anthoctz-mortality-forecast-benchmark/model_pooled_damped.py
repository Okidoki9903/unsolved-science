"""Pooled damped-trend forecaster with self-calibrated intervals (HLTH-20032 benchmark model).

Standard library only. Uses only the data passed in (years <= origin), no calendar year, no country.

For each series, on z = log(rate + 0.05):
  1. weighted local linear fit over the last W years (weights: exponential decay in time x deaths share),
     giving a smoothed level at the last observed year and a slope with its standard error;
  2. the slope is shrunk towards the median slope of the same site across all series (empirical Bayes);
  3. the trend is damped: z(last + k) = level + slope * sum_{i=1..k} PHI^i;
  4. the scale of each series is sigma = sd of the fit residuals, floored by the Poisson noise 1/sqrt(deaths);
  5. interval quantiles come from an inner backtest on the training data only: the same point forecaster is
     run from earlier origins, errors are divided by sigma, and pooled empirical quantiles per horizon are used.
"""
from __future__ import annotations

import math
import statistics

EPS = 0.05
W = 12
HALF_LIFE = 4.0
PHI = 0.85
INNER = 8          # inner backtest origins: origin-1 ... origin-INNER


def _tr(x: float) -> float:
    return math.log(max(x, 0.0) + EPS)


def _fit(years, z, deaths):
    ys, zs, ds = years[-W:], z[-W:], deaths[-W:]
    last = ys[-1]
    w = [0.5 ** ((last - y) / HALF_LIFE) * max(d, 1) / (max(d, 1) + 25) for y, d in zip(ys, ds)]
    sw = sum(w)
    xb = sum(wi * y for wi, y in zip(w, ys)) / sw
    zb = sum(wi * v for wi, v in zip(w, zs)) / sw
    sxx = sum(wi * (y - xb) ** 2 for wi, y in zip(w, ys))
    b = sum(wi * (y - xb) * (v - zb) for wi, y, v in zip(w, ys, zs)) / sxx if sxx > 0 else 0.0
    res = [v - (zb + b * (y - xb)) for y, v in zip(ys, zs)]
    n = len(ys)
    s2 = sum(wi * r * r for wi, r in zip(w, res)) / sw * n / max(n - 2, 1)
    se_b = math.sqrt(s2 / sxx) if sxx > 0 else 1.0
    level = zb + b * (last - xb)
    pois = 1 / math.sqrt(max(statistics.mean(ds[-3:]), 1))
    sigma = max(math.sqrt(s2), pois, 0.01)
    return level, b, se_b, sigma, last


def _points(series, origin):
    """{id: (level, slope_shrunk, sigma, last)} using data <= origin only."""
    fits = {}
    for s in series:
        idx = [i for i, y in enumerate(s["years"]) if y <= origin]
        if len(idx) < 6:
            continue
        ys = [s["years"][i] for i in idx]
        z = [_tr(s["asr"][i]) for i in idx]
        d = [s["deaths"][i] for i in idx]
        fits[s["id"]] = (s["site"],) + _fit(ys, z, d)
    by_site: dict[str, list[float]] = {}
    for site, level, b, se, sig, last in fits.values():
        by_site.setdefault(site, []).append(b)
    prior = {}
    for site, bs in by_site.items():
        med = statistics.median(bs)
        spread = statistics.median(abs(b - med) for b in bs) * 1.4826 if len(bs) > 2 else 0.02
        prior[site] = (med, max(spread, 0.002) ** 2)
    out = {}
    for sid, (site, level, b, se, sig, last) in fits.items():
        m, v = prior[site]
        wgt = v / (v + se * se)
        out[sid] = (level, wgt * b + (1 - wgt) * m, sig, last)
    return out


def _path(level, slope, k):
    return level + slope * sum(PHI ** i for i in range(1, k + 1))


def forecast(series, origin, horizons, quantiles):
    maxk = max(horizons) + 3
    # inner backtest for calibration (training data only)
    errs: dict[int, list[float]] = {k: [] for k in range(1, maxk + 1)}
    obs = {s["id"]: dict(zip(s["years"], (_tr(a) for a in s["asr"]))) for s in series}
    for t in range(origin - INNER, origin):
        pts = _points(series, t)
        for sid, (level, slope, sig, last) in pts.items():
            for y, zt in obs[sid].items():
                k = y - last
                if 1 <= k <= maxk and y <= origin:
                    errs[k].append((zt - _path(level, slope, k)) / sig)
    for k in range(2, maxk + 1):           # keep horizons with few errors usable
        if len(errs[k]) < 50:
            errs[k] = errs[k - 1] + errs[k]
    qtab = {}
    for k, e in errs.items():
        e = sorted(e) or [0.0]
        qtab[k] = [e[min(len(e) - 1, max(0, int(round(p * (len(e) - 1)))))] for p in quantiles]
    pts = _points(series, origin)
    out = {}
    for s in series:
        level, slope, sig, last = pts[s["id"]]
        out[s["id"]] = {}
        for h in horizons:
            k = min(origin + h - last, maxk)
            mu = _path(level, slope, k)
            qs = [max(math.exp(mu + sig * e) - EPS, 0.0) for e in qtab[k]]
            for i in range(1, len(qs)):
                qs[i] = max(qs[i], qs[i - 1])
            out[s["id"]][h] = qs
    return out
