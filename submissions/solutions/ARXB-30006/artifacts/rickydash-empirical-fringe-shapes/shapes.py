"""Canonical unordered clade shapes, finite-tree probabilities, and recurrence checks."""

from itertools import combinations_with_replacement
import math
import numpy as np
from scipy.signal import fftconvolve
from scipy.special import gammaln, logsumexp

MAX_SIZE = 6
PAIRS = {1: None}
SIZE = {1: 1}
BY_SIZE = {1: [1]}
LABEL = {1: "x"}
SHAPE = {}
for n in range(2, MAX_SIZE + 1):
    ids = []
    for i in range(1, n // 2 + 1):
        j = n - i
        pairs = (
            combinations_with_replacement(BY_SIZE[i], 2)
            if i == j
            else ((a, b) for a in BY_SIZE[i] for b in BY_SIZE[j])
        )
        for a, b in pairs:
            key = len(PAIRS) + 1
            PAIRS[key] = (a, b)
            SIZE[key] = n
            LABEL[key] = "(" + LABEL[a] + "," + LABEL[b] + ")"
            SHAPE[tuple(sorted((a, b)))] = key
            ids.append(key)
    BY_SIZE[n] = ids
IDS = tuple(k for k in PAIRS if k != 1)


def conditional_shapes(beta):
    """Beta-splitting weights for every unordered rooted shape through size six."""
    probabilities = {1: 1.0}
    for size in range(2, MAX_SIZE + 1):
        i = np.arange(1, size, dtype=float)

        def log_w(k):
            return gammaln(k + beta + 1) - gammaln(k + 1)

        logits = log_w(i) + log_w(size - i)
        split = np.exp(logits - logsumexp(logits))
        for k in BY_SIZE[size]:
            a, b = PAIRS[k]
            probabilities[k] = (
                (1 if a == b else 2)
                * split[SIZE[a] - 1]
                * probabilities[a]
                * probabilities[b]
            )
        if abs(sum(probabilities[k] for k in BY_SIZE[size]) - 1) > 1e-10:
            raise ArithmeticError("Shape probabilities do not sum to one")
    return np.array([probabilities[k] for k in IDS])


def renewal(incoming, fixed):
    """Solve the harmonic renewal equation with optional exact initial values."""
    n = len(incoming) - 1
    kernel = np.zeros(n + 1)
    kernel[1:] = 1 / np.arange(1, n + 1)
    harmonic = kernel.cumsum()
    values = np.zeros_like(incoming)
    incoming = incoming.copy()

    def solve(lo, hi):
        if hi - lo <= 48:
            for current in range(lo, hi):
                if current > 1:
                    values[current] = incoming[current] / harmonic[current - 1]
                if current < len(fixed):
                    use = np.isfinite(fixed[current])
                    values[current, use] = fixed[current, use]
                width = hi - current - 1
                if width:
                    incoming[current + 1 : hi] += (
                        kernel[1 : width + 1, None] * values[current]
                    )
            return
        mid = (lo + hi) // 2
        solve(lo, mid)
        # Every left-hand contribution to a right-hand size crosses this split once.
        conv = fftconvolve(values[lo:mid], kernel[: hi - lo, None], axes=0, mode="full")
        incoming[mid:hi] += conv[mid - lo : hi - lo]
        solve(mid, hi)

    solve(1, n + 1)
    return values


def critical_visits(n):
    fixed = np.full((MAX_SIZE + 1, MAX_SIZE - 1), np.nan)
    for current in range(1, MAX_SIZE + 1):
        for col, m in enumerate(range(2, MAX_SIZE + 1)):
            if current <= m:
                fixed[current, col] = float(current == m)
    return renewal(np.zeros((n + 1, MAX_SIZE - 1)), fixed)


def critical_count_variance(visits):
    """Finite shape-count variance, using centered moments to avoid cancellation."""
    n = len(visits) - 1
    sizes = np.array([SIZE[k] for k in IDS])
    p = conditional_shapes(-1)
    c = critical_limit() / sizes
    centered = visits[:, sizes - 2] * p / sizes - c
    centered[0] = 0.0
    # Independent subtrees produce the forcing convolution of centered means per leaf.
    forcing = fftconvolve(centered, centered, mode="full", axes=0)[: n + 1]
    fixed = np.full((MAX_SIZE + 1, len(IDS)), np.nan)
    for curr in range(1, MAX_SIZE + 1):
        fixed[curr, curr < sizes] = curr * c[curr < sizes] ** 2
        equal = curr == sizes
        fixed[curr, equal] = (
            p[equal] * (1 - 2 * curr * c[equal]) + curr**2 * c[equal] ** 2
        ) / curr
    second = renewal(forcing, fixed)
    index = np.arange(n + 1)[:, None]
    variance = index * second - (index * centered) ** 2
    if np.min(variance) < -1e-8:
        raise ArithmeticError("Invalid finite variance")
    return np.maximum(variance, 0.0)


def predicted_shares(n, visits, beta):
    if beta == -1:
        visit = visits[n]
    elif beta == 0:
        visit = np.array(
            [
                1 if n == k else 2 / (k + 1) if n > k else 0
                for k in range(2, MAX_SIZE + 1)
            ]
        )
    else:
        raise ValueError("Finite leaf coverage implemented for the two fixed models")
    return conditional_shapes(beta) * np.array([visit[SIZE[k] - 2] for k in IDS])


def critical_limit():
    factor = 6 / (math.pi**2)
    bysize = {
        i: factor * sum(1 / k for k in range(1, i)) / (i - 1)
        for i in range(2, MAX_SIZE + 1)
    }
    return conditional_shapes(-1) * np.array([bysize[SIZE[k]] for k in IDS])
