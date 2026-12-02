"""The same two-site placement rules for the arithmetic and literal replays."""

from operator import not_


def both(*items):
    return all(items)


def either(*items):
    return any(items)


def adjacent(site, and_=both, or_=either, invert=not_):
    """Return a site condition, two cap depths, and the associated placements."""
    odd = site % 2 == 1
    even = site % 2 == 0
    return (
        [
            (or_(site == 1, site == 2), (3, 1), (0, 0)),
            (site == 3, (1, 3), (0, 0)),
            (or_(site == 4, site == 6), (3, 1), (0, 3)),
            (site == 5, (1, 3), (3, 0)),
            (and_(site >= 7, odd), (1, 3), (3, 1)),
            (and_(site >= 8, even), (1, 5), (3, 1)),
        ],
        [
            (or_(site == 1, site == 3), (2, 3), (0, 1)),
            (site == 2, (3, 2), (0, 0)),
            (and_(site >= 4, even), (2, 3), (0, 3)),
            (site == 5, (2, 3), (1, 0)),
            (and_(site >= 7, odd), (2, 3), (1, 1)),
        ],
        [
            (site == 1, (2, 1), (0, 0)),
            (site == 2, (1, 2), (0, 1)),
            (site == 3, (2, 1), (0, 3)),
            (and_(site >= 4, even), (1, 2), (3, 1)),
            (site == 5, (1, 4), (3, 0)),
            (and_(site >= 7, odd), (1, 4), (3, 3)),
        ],
    )


def separated(i, j, and_=both, or_=either, invert=not_):
    d = j - i
    even = i % 2 == 0
    exceptional = or_(and_(i == 1, or_(j == 3, j == 5)), and_(i == 3, j == 7))
    return (
        [
            (and_(i == 1, j == 3), (2, 6), (3, 3)),
            (and_(i == 1, j == 6), (2, 4), (0, 3)),
            (and_(i == 1, j != 3, j != 6), (2, 4), (3, 3)),
            (and_(i != 1, d == 3, even), (1, 5), (3, 3)),
            (and_(i != 1, invert(and_(d == 3, even))), (1, 3), (3, 3)),
        ],
        [
            (and_(i == 1, j == 3), (2, 5), (3, 1)),
            (and_(d == 4, or_(i == 1, i == 3)), (2, 3), (0, 3)),
            (and_(invert(exceptional), d == 4, even), (2, 3), (3, 1)),
            (and_(invert(exceptional), d == 4, invert(even)), (3, 2), (3, 1)),
            (and_(invert(exceptional), d != 4), (2, 3), (3, 3)),
        ],
        [
            (and_(i == 1, j == 4), (2, 1), (0, 3)),
            (and_(i == 1, j != 4), (2, 1), (3, 3)),
            (and_(i != 1, d == 3, invert(even)), (1, 4), (3, 3)),
            (and_(i != 1, invert(and_(d == 3, invert(even)))), (1, 2), (3, 3)),
        ],
    )
