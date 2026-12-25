"""Enumerate 2x2 inventory tables consistent with the three printed margins."""

from fractions import Fraction

TOTAL, OUTLINES, HISTOLOGY = 3369, 2240, 56


def main():
    feasible = []
    for both in range(TOTAL + 1):
        outline_only = OUTLINES - both
        histology_only = HISTOLOGY - both
        neither = TOTAL - both - outline_only - histology_only
        if min(both, outline_only, histology_only, neither) < 0:
            continue
        assert both + outline_only == OUTLINES
        assert both + histology_only == HISTOLOGY
        assert both + outline_only + histology_only + neither == TOTAL
        feasible.append(both)
    assert feasible == list(range(57))
    print(f"{len(feasible)} possible joint counts, from {feasible[0]} to {feasible[-1]}.")
    # Table 1, rows 1, 2 and 5. The second number counts pathology images as printed.
    rows = [(26, 26), (28, 16), (10, 14)]
    assert sum(images for _, images in rows) == 56
    max_pairs = sum(min(mri, images) for mri, images in rows)
    assert max_pairs == 52
    print(f"Three highlighted rows can support at most {max_pairs} one-to-one pairs within rows.")
    print("Marginal shares:", Fraction(OUTLINES, TOTAL), Fraction(HISTOLOGY, TOTAL))


if __name__ == "__main__":
    main()
