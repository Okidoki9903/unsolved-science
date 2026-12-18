"""Sharp predation-risk bounds from the published plot and predator margins."""

from fractions import Fraction
import json
from pathlib import Path
import sys

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import lil_matrix

COLORS = ("white", "brown", "spotted_white", "spotted_brown")
CAUSES = ("bird", "rodent", "other_mammal", "unknown_present", "unknown_removed")
STATES = ("machinery", "intact", *CAUSES)
WHITE = (0, 2)


def exact(value):
    return {"fraction": str(value), "percentage_points": float(100 * value)}


def solve_arrays(rows, color_margins, habitat_margins, white_retained):
    # Each variable counts clutches of a given color and outcome in one plot.
    shape = (len(rows), len(COLORS), len(STATES))
    index = np.arange(np.prod(shape)).reshape(shape)
    constraints = []

    def equal(cells, value):
        constraints.append((cells.ravel(), value))

    for p, row in enumerate(rows):
        for c in range(len(COLORS)):
            equal(index[p, c, :], 4)
        equal(index[p, :, 0], 16 - row["retained"])
        equal(index[p, :, 2:], row["predated"])
    for cause in range(len(CAUSES)):
        for c in range(len(COLORS)):
            equal(index[:, c, cause + 2], color_margins[cause][c])
        for habitat, plots in enumerate((slice(0, 12), slice(12, 24))):
            equal(index[plots, :, cause + 2], habitat_margins[cause][habitat])
    equal(index[:, WHITE, 1:], white_retained)
    matrix = lil_matrix((len(constraints), index.size), dtype=float)
    rhs = []
    for k, (cells, value) in enumerate(constraints):
        matrix[k, cells] = 1
        rhs.append(value)
    answer = milp(
        np.zeros(index.size),
        integrality=np.ones(index.size),
        bounds=Bounds(0, 4),
        constraints=LinearConstraint(matrix.tocsr(), rhs, rhs),
    )
    if not answer.success:
        raise ArithmeticError(answer.message)
    witness = np.rint(answer.x).astype(int).reshape(shape)
    # Exact integer validation makes the witness independent of solver tolerances.
    if not np.array_equal(matrix.tocsr() @ witness.ravel(), rhs):
        raise ArithmeticError("Inconsistent witness")
    if witness.min() < 0 or witness.max() > 4:
        raise ArithmeticError("Invalid count")
    return witness.tolist()


def compute(source, output):
    raw = json.loads(source.read_text())
    rows = raw["plots"]
    color_margins = [raw["colors_by_predator"][name] for name in CAUSES]
    habitat_margins = [raw["habitats_by_predator"][name] for name in CAUSES]
    n = len(rows) * 8
    retained = sum(r["retained"] for r in rows)
    lower_w = sum(max(0, r["retained"] - 8) for r in rows)
    upper_w = sum(min(8, r["retained"]) for r in rows)
    endpoints = [lower_w, upper_w]
    witnesses = {
        str(w): solve_arrays(rows, color_margins, habitat_margins, w) for w in endpoints
    }

    def ground(values):
        return sum(values[i] for i in WHITE), sum(values[i] for i in (1, 3))

    all_attacks = ground(np.sum(color_margins, axis=0).tolist())
    bird = ground(color_margins[0])
    unknown = ground(np.sum(color_margins[-2:], axis=0).tolist())
    white, brown = all_attacks
    wb, bb = bird
    wu, bu = unknown
    result = {
        "assigned_per_ground_color": n,
        "retained": retained,
        "min_max_retained_white": endpoints,
        "all_attacks_white_brown": all_attacks,
        "identified_bird_white_brown": bird,
        "unknown_predator_white_brown": unknown,
        "observed_all_attacks_per_assigned": [exact(Fraction(white - brown, n))] * 2,
        "observed_all_attacks_per_retained": [
            exact(Fraction(white, upper_w) - Fraction(brown, retained - upper_w)),
            exact(Fraction(white, lower_w) - Fraction(brown, retained - lower_w)),
        ],
        "potential_bird_attacks_per_assigned": [
            exact(Fraction(wb - bb - bu, n)),
            exact(Fraction(wb + wu - bb, n)),
        ],
        "potential_bird_attacks_per_retained": [
            exact(Fraction(wb, upper_w) - Fraction(bb + bu, retained - upper_w)),
            exact(Fraction(wb + wu, lower_w) - Fraction(bb, retained - lower_w)),
        ],
        "complete_exposure_if_missing_fates_arbitrary": [
            exact(Fraction(white - brown - (n - (retained - upper_w)), n)),
            exact(Fraction(white + (n - lower_w) - brown, n)),
        ],
    }
    output.mkdir(parents=True, exist_ok=True)
    (output / "partridge.json").write_text(json.dumps(result, indent=2) + "\n")
    (output / "witnesses.json").write_text(
        json.dumps(
            {
                "colors": COLORS,
                "outcomes": STATES,
                "plots_by_white_retained": witnesses,
            },
            separators=(",", ":"),
        )
        + "\n"
    )
    return result


if __name__ == "__main__":
    print(json.dumps(compute(Path(sys.argv[1]), Path(sys.argv[2])), indent=2))
