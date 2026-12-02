#!/usr/bin/env python3
"""RM-W: reference-frame, depth-matched, bias-corrected rank test for two-group
differential abundance on sparse compositional count tables (frozen version 4).

Ingredients (none new on its own):
  * reference frame: each taxon is tested against a label-blind set of stable reference taxa
    (idea of DACOMP, Brill et al. 2022), not against the library total;
  * bias correction: the common log-ratio shift caused by reference taxa that do change is estimated
    as the mode over taxa and removed (idea of ANCOM-BC / LinDA), here by binomial thinning of the
    reference counts so that the data stay counts;
  * depth-equalised ranks (version 4): every pair of samples is compared at the depth of the shallower
    one, by rarefying only the deeper sample's (taxon, reference) pair. Each comparison is symmetric
    under the null whatever the two depths are, and because the comparisons are antisymmetric the
    cross-group statistic is a sum of per-sample scores, so a two-sample test with the permutation
    variance is exact when labels are exchangeable (as for the Wilcoxon test). No reads are discarded
    globally. Versions 1-3 instead trimmed each sample once to a rank-matched depth (TEST = "matched").

Requires numpy, scipy.
"""
from __future__ import annotations

import numpy as np
from scipy.stats import mannwhitneyu, norm

# Frozen hyper-parameters (fixed before any held-out evaluation)
REF_FRAC = 0.5      # reference = the half of tested taxa with the most stable pairwise log-ratios
DOM_CAP = 0.25      # no single taxon may hold more than 25% of the pooled reference counts
MIN_REF_TAXA = 10
TEST = "eqrank"     # "eqrank" (version 4) | "matched" (versions 1-3: rank-matched trimming + Wilcoxon)
N_DRAWS = 8         # random rarefactions averaged per pair of samples in the depth-equalised scores
MIN_POOL = 10       # a taxon enters the bias estimate with >= 2*MIN_POOL pooled reads over both groups
SYMMETRIC_ELIGIBILITY = True   # version 3; False reproduces versions 1-2 (>= MIN_POOL reads in each group)


def bh(p: np.ndarray) -> np.ndarray:
    q = np.full_like(p, np.nan, dtype=float)
    ok = ~np.isnan(p)
    m = int(ok.sum())
    if m == 0:
        return q
    pv = p[ok]
    order = np.argsort(pv)
    ranked = pv[order] * m / np.arange(1, m + 1)
    ranked = np.minimum.accumulate(ranked[::-1])[::-1]
    out = np.empty(m)
    out[order] = np.minimum(ranked, 1.0)
    q[ok] = out
    return q


def select_reference(X: np.ndarray) -> np.ndarray:
    """Label-blind reference selection. X: samples x tested taxa. Returns boolean mask over taxa."""
    m = X.shape[1]
    L = np.log(X + 0.5)
    C = np.atleast_2d(np.cov(L, rowvar=False))
    v = np.diag(C)
    sd = np.sqrt(np.maximum(v[:, None] + v[None, :] - 2.0 * C, 0.0))
    np.fill_diagonal(sd, np.nan)
    S = np.nanmedian(sd, axis=1)                       # typical sd of log-ratio to the other taxa
    ref = list(np.argsort(S, kind="stable")[: max(MIN_REF_TAXA, int(np.ceil(REF_FRAC * m)))])
    pooled = X.sum(axis=0).astype(float)
    while len(ref) > MIN_REF_TAXA:
        tot = pooled[ref].sum()
        k = int(np.argmax(pooled[ref]))
        if tot <= 0 or pooled[ref][k] <= DOM_CAP * tot:
            break
        ref.pop(k)
    mask = np.zeros(m, dtype=bool)
    mask[ref] = True
    return mask


BIAS_EST = "mode"   # "mode" (version 2, frozen) | "median" (version 1, kept for the record)


def common_shift(delta: np.ndarray) -> float:
    """Location of the bulk of per-taxon log-ratio shifts, i.e. of the taxa that do not change.
    Version 2 uses the kernel-density mode (as LinDA does for its bias term); it stays near the unchanged
    taxa when up to roughly 45% of taxa move the same way, where the median (version 1) drifts.
    Weighting taxa by read count was tried and rejected: it hands the estimate to the few most abundant
    taxa, including a dominant taxon that truly changes."""
    delta = np.asarray(delta, dtype=float)
    if BIAS_EST == "median":
        return float(np.median(delta))
    n = len(delta)
    q25, q75 = np.quantile(delta, [0.25, 0.75])
    sd = delta.std(ddof=1)
    scale = min(sd, (q75 - q25) / 1.349) if q75 > q25 else sd
    h = 0.9 * max(scale, 1e-3) * n ** (-0.2)                      # Silverman's rule on a robust scale
    grid = np.linspace(delta.min(), delta.max(), 512)
    dens = np.exp(-0.5 * ((grid[:, None] - delta[None, :]) / h) ** 2).sum(axis=1)
    return float(grid[int(np.argmax(dens))])


def matched_targets(T: np.ndarray, group: np.ndarray) -> np.ndarray:
    """Per column, give every sample a target depth <= its own so that both groups end up with
    (approximately, exactly for equal group sizes) the same depth distribution."""
    target = T.astype(np.int64).copy()
    g0, g1 = np.where(group == 0)[0], np.where(group == 1)[0]
    for a, b in ((g0, g1), (g1, g0)):
        Ta, Tb = T[a], T[b]
        ra = (np.argsort(np.argsort(Ta, axis=0, kind="stable"), axis=0) + 0.5) / len(a)   # rank fraction in own group
        Tb_sorted = np.sort(Tb, axis=0)
        idx = np.minimum((ra * len(b)).astype(int), len(b) - 1)                           # same quantile in other group
        other = np.take_along_axis(Tb_sorted, idx, axis=0)
        target[a] = np.minimum(Ta, other)
    return target


def equalised_scores(X: np.ndarray, Rt: np.ndarray, rng: np.random.Generator) -> np.ndarray:
    """Depth-equalised rank scores (samples x taxa). For every ordered pair (i, k) sample i's (taxon, reference)
    pair is rarefied to min(T_i, T_k); a_ik = sign(z_i - z_k) / 2 is antisymmetric and r_i = sum_k a_ik.
    Averaged over N_DRAWS random rarefactions."""
    n, m = X.shape
    T = X + Rt
    tmin = np.minimum(T[:, None, :], T[None, :, :])
    Xb = np.broadcast_to(X[:, None, :], (n, n, m))
    Rb = np.broadcast_to(Rt[:, None, :], (n, n, m))
    r = np.zeros((n, m))
    for _ in range(N_DRAWS):
        Z = rng.hypergeometric(Xb, Rb, tmin)               # Z[i, k]: sample i seen at depth min(T_i, T_k)
        r += np.sign(Z - Z.transpose(1, 0, 2)).sum(axis=1)
    return r / (2.0 * N_DRAWS)


def score_test(r: np.ndarray, group: np.ndarray) -> np.ndarray:
    """Two-sided normal test on the difference of mean scores. The variance is the larger of the exact
    permutation variance (scores sum to zero) and the unpooled two-sample variance, which keeps the test
    conservative when the groups' score variances differ (depth confounded with group)."""
    g1 = group == 1
    n0, n1 = int((~g1).sum()), int(g1.sum())
    diff = r[~g1].mean(axis=0) - r[g1].mean(axis=0)
    v_perm = (1.0 / n0 + 1.0 / n1) * (r ** 2).sum(axis=0) / (n0 + n1 - 1)
    v_unpooled = r[~g1].var(axis=0, ddof=1) / n0 + r[g1].var(axis=0, ddof=1) / n1
    v = np.maximum(v_perm, v_unpooled)
    with np.errstate(divide="ignore", invalid="ignore"):
        z = np.where(v > 0, diff / np.sqrt(v), 0.0)
    return 2.0 * norm.sf(np.abs(z))


def rmw_pvalues(counts: np.ndarray, group: np.ndarray, rng: np.random.Generator, prev_filter: float = 0.10,
                return_info: bool = False):
    counts = np.asarray(counts)
    group = np.asarray(group)
    p = counts.shape[1]
    tested = (counts > 0).mean(axis=0) >= prev_filter
    pvals = np.full(p, np.nan)
    X = counts[:, tested].astype(np.int64)
    if X.shape[1] < 3:
        return (pvals, {}) if return_info else pvals
    ref = select_reference(X)
    XR = X[:, ref].sum(axis=1)
    Rj = XR[:, None] - X * ref[None, :]                # reference total excluding the taxon itself
    g1 = group == 1
    # bias correction (uses labels once, for a single scalar)
    n0, n1 = X[~g1].sum(axis=0), X[g1].sum(axis=0)
    d0, d1 = Rj[~g1].sum(axis=0), Rj[g1].sum(axis=0)
    if SYMMETRIC_ELIGIBILITY:
        # Version 3: eligibility must not depend on the per-group counts, otherwise taxa that went up in a
        # read-poor group are preferentially kept and can outnumber the unchanged taxa among the eligible.
        ok = (n0 + n1 >= 2 * MIN_POOL) & (d0 > 0) & (d1 > 0)
        delta = np.log((n1[ok] + 0.5) / d1[ok]) - np.log((n0[ok] + 0.5) / d0[ok])
    else:
        ok = (n0 >= MIN_POOL) & (n1 >= MIN_POOL) & (d0 > 0) & (d1 > 0)
        delta = np.log(n1[ok] / d1[ok]) - np.log(n0[ok] / d0[ok])
    b = common_shift(delta) if ok.sum() >= 3 else 0.0
    theta = float(np.exp(-abs(b)))
    Rt = Rj.copy()
    # delta = log(n1/d1) - log(n0/d0). b > 0 means the group-0 reference is relatively inflated, so it is
    # thinned by exp(-b); b < 0 means the group-1 reference is inflated. Afterwards the median delta is ~0.
    rows = ~g1 if b > 0 else g1
    Rt[rows] = rng.binomial(Rj[rows], theta)
    T = X + Rt
    if TEST == "eqrank":
        pvals[tested] = score_test(equalised_scores(X, Rt, rng), group)
        kept = 1.0
    else:
        target = matched_targets(T, group)
        z = rng.hypergeometric(X, Rt, target)
        q = z / np.maximum(target, 1)                 # rarefied proportion (target is 0 only if the pair total is 0)
        res = mannwhitneyu(q[~g1], q[g1], axis=0, alternative="two-sided", method="asymptotic")
        pvals[tested] = np.where(np.isnan(res.pvalue), 1.0, res.pvalue)
        kept = float(target.sum() / max(T.sum(), 1))
    if return_info:
        return pvals, {"n_ref": int(ref.sum()), "bias_log": b, "ref_mask_tested": ref, "tested": tested,
                       "kept_read_fraction": kept}
    return pvals


def rmw_discoveries(counts, group, rng, alpha: float = 0.05, prev_filter: float = 0.10) -> np.ndarray:
    q = bh(rmw_pvalues(counts, group, rng, prev_filter))
    return np.nan_to_num(q, nan=1.0) <= alpha
