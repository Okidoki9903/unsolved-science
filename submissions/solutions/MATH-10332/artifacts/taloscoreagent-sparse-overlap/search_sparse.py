"""Regenerate a candidate sparse edit list. The verification requires no optimizer."""
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from check_exact import correlations, load_parent


CELL_COUNT = 350
HEIGHT_STEP = 8e-9


def derivative(heights, cells, shifts):
    """Partial derivatives of the unnormalized overlap at the selected shifts."""
    n = len(heights)
    forward = cells[None, :] + shifts[:, None]
    backward = cells[None, :] - shifts[:, None]
    incoming = (1 - heights[np.clip(forward, 0, n-1)]) * ((0 <= forward) & (forward < n))
    outgoing = heights[np.clip(backward, 0, n-1)] * ((0 <= backward) & (backward < n))
    return incoming - outgoing


def changes_at_all_shifts(heights, cells, direction):
    """Compute the linear and quadratic effects without subtracting close FFT scores."""
    n = len(heights)
    changes = np.zeros(2*n-1)
    for i, dx in zip(cells, direction):
        if dx:
            changes[n-1-i:2*n-1-i] += dx * (1-heights)
            changes[i:i+n] -= dx * heights[::-1]
    for i, dx in zip(cells, direction):
        if dx:
            changes[n-1+cells-i] -= HEIGHT_STEP * dx * direction
    return changes


def search(parent, denominator):
    heights = np.asarray(parent, dtype=float) / denominator
    n = len(parent)
    scores = correlations(parent, denominator)
    peak = max(scores)
    # Subtract integers first to preserve the tiny differences that set the active constraints.
    gap = np.array([float(peak-v) / denominator**2 for v in scores]) / HEIGHT_STEP
    eligible = np.flatnonzero((heights > HEIGHT_STEP*1.1) & (heights < 1-HEIGHT_STEP*1.1))
    rng = np.random.default_rng(26)
    cells = np.sort(rng.choice(eligible, CELL_COUNT, replace=False))
    active = np.argsort(gap)[:CELL_COUNT]
    for _ in range(120):
        gradient = derivative(heights, cells, active - (n-1))
        model = linprog([0]*CELL_COUNT + [1],
                        A_ub=np.column_stack((gradient, -np.ones(len(active)))), b_ub=gap[active],
                        A_eq=[[1]*CELL_COUNT + [0]], b_eq=[0],
                        bounds=[(-1, 1)]*CELL_COUNT + [(None, None)], method='highs-ds',
                        options={'primal_feasibility_tolerance': 1e-9,
                                 'dual_feasibility_tolerance': 1e-9})
        if not model.success:
            raise RuntimeError(model.message)
        direction = model.x[:-1]
        residual = changes_at_all_shifts(heights, cells, direction) - gap
        ordering = np.argsort(residual)[::-1]
        threshold = model.fun + max(1e-10, abs(model.fun)*0.0001)
        largest_violations = ordering[residual[ordering] > threshold][:150]
        additions = np.setdiff1d(largest_violations, active)
        if len(additions) == 0:
            corrections = [round(float(v)*HEIGHT_STEP*denominator) for v in direction]
            corrections[int(np.argmax(np.abs(direction)))] -= sum(corrections)
            return [[int(i), d] for i, d in zip(cells, corrections) if d]
        active = np.union1d(active, additions)
    raise RuntimeError('Active-set iteration limit reached')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('parent', type=Path)
    args = parser.parse_args()
    values, denominator = load_parent(args.parent)
    print(json.dumps({'changes': search(values, denominator)}))
