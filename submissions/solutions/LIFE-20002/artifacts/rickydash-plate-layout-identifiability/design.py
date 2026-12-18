"""Exact identifiability and a minimum joint-count-preserving layout correction."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations


from flint import fmpq_mat, fmpz_mat


def composition(r):
    if r["mix"] in ("1", "2"):
        return "equal"
    return {
        "3": "H2228 pure",
        "4": "H1975 pure",
        "5": "HCC827 pure",
        "6": "H2228 enriched",
        "7": "H1975 enriched",
        "8": "HCC827 enriched",
    }[r["mix"]]


def record(row, grouping):
    group = composition(row) if grouping == "composition" else row["mix"]
    return (row["p_column"], int(row["p_row"]), group, F(row["mRNA_amount"]))


def levels(rows):
    return [sorted({r[i] for r in rows}) for i in range(4)]


def design(rows, coords, interaction):
    letters, numbers, groups, masses = coords
    cells = sorted({(g, m) for l, j, g, m in rows})
    matrix = []
    for l, j, g, m in rows:
        line = (
            [1]
            + [int(l == v) for v in letters[1:]]
            + [int(j == v) for v in numbers[1:]]
        )
        if interaction:
            line += [int((g, m) == cell) for cell in cells[1:]]
        else:
            line += [int(g == v) for v in groups[1:]] + [
                int(m == v) for v in masses[1:]
            ]
        matrix.append(line)
    return matrix


def exact_rank(x):
    return fmpz_mat(x).rank()


def scores(rows, coords):
    res = {}
    for model, interaction in [("additive", False), ("joint_treatment", True)]:
        X = design(rows, coords, interaction)
        rank = exact_rank(X)
        res[model] = {
            "rows": len(X),
            "parameters": len(X[0]),
            "rank": rank,
            "deficit": len(X[0]) - rank,
        }
    return res


def single_loss_certificate(matrix):
    """Every basis row has an exact replacement outside the basis."""
    size = len(matrix[0])
    echelon, rank = fmpq_mat(matrix).transpose().rref()
    assert rank == size
    candidates = [
        next(j for j in range(echelon.ncols()) if echelon[i, j]) for i in range(rank)
    ]
    pivot = set(candidates)
    B = fmpq_mat([matrix[i] for i in candidates])
    assert B.det() != 0
    other = [i for i in range(len(matrix)) if i not in pivot]
    coordinates = fmpq_mat([matrix[i] for i in other]) * B.inv()
    replacements = []
    for j, row in enumerate(candidates):
        k = next(k for k in range(len(other)) if coordinates[k, j] != 0)
        replacements.append({"basis_row": row, "replacement_row": other[k]})
    return dict(
        verified_deletions=len(matrix),
        rank_after_any_single_loss=size,
        index_convention="zero-based planned design order",
        replacement_pairs=replacements,
    )


def correction(rows, grouping, eligible):
    coords = levels(rows)
    gs, ms = coords[2:]
    # The anchor treatment and each single-factor change form a spanning tree of
    # the group-by-mass graph. Its treatment indicators are affinely independent.
    anchor = next(g for g in gs if g in ("equal", "1"))
    treatments = [(anchor, m) for m in ms] + [(g, ms[0]) for g in gs if g != anchor]
    selected = []
    for g, m in treatments:
        i = next(
            i
            for i, (l, j, h, d) in enumerate(rows)
            if (h, d) == (g, m) and l + str(j) in eligible
        )
        selected.append(i)
    new = rows.copy()
    for i, k in zip(selected, selected[1:] + selected[:1]):
        new[i] = rows[i][:2] + rows[k][2:]
    assert Counter(r[2:] for r in rows) == Counter(r[2:] for r in new)
    assert sum(a != b for a, b in zip(rows, new)) == len(selected)
    assert all(s["deficit"] == 0 for s in scores(new, coords).values())
    # Unchanged rows still span the original main-effects and saturated design.
    unchanged = [r for i, r in enumerate(rows) if i not in selected]
    before = scores(rows, coords)
    reduced = scores(unchanged, coords)
    for model in before:
        assert reduced[model]["rank"] == before[model]["rank"]
    dropout = []
    for i in selected:
        survivors = [r for j, r in enumerate(new) if j != i]
        verdict = scores(survivors, coords)
        assert all(s["deficit"] == 0 for s in verdict.values())
        dropout.append(
            dict(
                missing_well=rows[i][0] + str(rows[i][1]),
                ranks={k: v["rank"] for k, v in verdict.items()},
            )
        )
    pair_loss = {}
    for kind, saturated in (("additive", False), ("joint_treatment", True)):
        matrix = design(new, coords, saturated)
        histogram = Counter(
            exact_rank([row for i, row in enumerate(matrix) if i not in (a, b)])
            for a, b in combinations(selected, 2)
        )
        assert list(histogram) == [len(matrix[0]) - 1]
        pair_loss[kind] = {str(rank): count for rank, count in histogram.items()}
    moves = [
        dict(
            well=rows[i][0] + str(rows[i][1]),
            receives_original_contents_from=rows[k][0] + str(rows[k][1]),
            original_group=rows[i][2],
            original_pg=float(rows[i][3]),
            reassigned_group=new[i][2],
            reassigned_pg=float(new[i][3]),
        )
        for i, k in zip(selected, selected[1:] + selected[:1])
    ]
    return new, dict(
        changed=len(selected),
        preserved_joint_counts=True,
        changes=moves,
        full_corrected=scores(new, coords),
        unchanged_only=reduced,
        changed_well_dropouts=dropout,
        ranks_after_losing_two_changed_wells=pair_loss,
        all_single_well_losses={
            kind: single_loss_certificate(design(new, coords, flag))
            for kind, flag in [("additive", False), ("joint_treatment", True)]
        },
    )


def analyze_design(planned, observed):
    registered = {r["cell_name"]: r for r in planned}
    assert len(registered) == len(planned) == 384
    for pro, meta in observed.items():
        for r in meta:
            target = registered[r["cell_name"]]
            assert all(
                target[k] == r[k]
                for k in (
                    "p_column",
                    "p_row",
                    "mix",
                    "mRNA_amount",
                    "H2228_prop",
                    "H1975_prop",
                    "HCC827_prop",
                )
            )
    joint = set.intersection(*({r["cell_name"] for r in m} for m in observed.values()))
    result = {}
    for grouping in ("composition", "preparation"):
        rows = [record(r, grouping) for r in planned]
        coords = levels(rows)
        before = scores(rows, coords)
        assert all(len({r[2] for r in rows if r[0] == l}) == 1 for l in coords[0])
        assert all(len({r[3] for r in rows if r[1] == j}) == 1 for j in coords[1])
        new, repair = correction(rows, grouping, joint)
        real = {}
        for protocol, meta in observed.items():
            ids = {r["cell_name"] for r in meta}
            oldsub = [r for r in rows if r[0] + str(r[1]) in ids]
            newsub = [r for r in new if r[0] + str(r[1]) in ids]
            real[protocol] = dict(
                archived=scores(oldsub, coords),
                hypothetical_same_retained_positions=scores(newsub, coords),
            )
        result[grouping] = dict(
            as_planned=before,
            structurally_estimable_interaction_contrasts=before["joint_treatment"][
                "rank"
            ]
            - before["additive"]["rank"],
            correction=repair,
            retained=real,
        )
    return result
