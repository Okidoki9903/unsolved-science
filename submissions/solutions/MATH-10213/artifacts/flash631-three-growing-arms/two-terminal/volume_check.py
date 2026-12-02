"""Small integer checks for the fixed-skeleton subdivision count."""

from math import comb


def site_interval(m, e):
    shift = 1 + 2 * m + (e != -1) + (e == -1 and m % 3 == 1)
    return shift + (m + 3) // 4, shift + m // 2


def check_claw():
    """Scan every unlabelled three-arm subdivision, weighting its distinct orders."""
    m, e = 576, 0
    total = 4 * m + e - 4
    lo, hi = site_interval(m, e)
    named_total = one = two = 0
    for short in range(total // 3 + 1):
        for middle in range(short, (total - short) // 2 + 1):
            long = total - short - middle
            weight = 1 if short == long else 3 if short == middle or middle == long else 6
            named_total += weight
            single = 72 * (4 + short + middle + 2) <= m
            mixed = lo <= long <= hi and 72 * (3 + short + 2) + 24 <= m
            if single and mixed:
                raise ValueError("claw families overlap")
            if mixed and not (3 * middle > total and 3 * short < total and 2 * long > total):
                raise ValueError("two outer segments not identifiable")
            one += weight * single
            two += weight * mixed
    bound = m // 72 - 2 - 4
    mixed_bound = (m - 24) // 72 - 2 - 3
    expected = (comb(total + 2, 2), 3 * comb(bound + 2, 2),
                6 * (hi - lo + 1) * (mixed_bound + 1))
    if (named_total, one, two) != expected:
        raise ValueError(("claw counts", named_total, one, two, expected))
    print(f"three-arm tree: {named_total} named vectors, {one} single, {two} mixed")


def check_two_centers():
    """Fix an oriented leaf-to-leaf path through adjacent branching triangles."""
    m = 576
    for e in (-1, 0, 1, 2):
        total = 4 * m + e - 6
        lo, hi = site_interval(m, e)
        count = adjacent = 0
        limit = (m - 48) // 72 - 2 - 4
        for left_off in range(limit + 3):
            for right_off in range(limit + 3):
                if 72 * (4 + left_off + right_off + 2) + 48 > m:
                    continue
                for first in range(lo - 1, hi + 2):
                    for inner in range(hi - lo + 2):
                        # The selected connector has first ordinary triangles, a
                        # branch triangle, inner ordinary triangles, then the next branch.
                        second_site = first + 1 + inner
                        if not (lo <= first <= hi and lo <= second_site <= hi):
                            continue
                        last = total - left_off - right_off - first - inner
                        if not 2 * first > total or not total < 3 * last < 2 * total:
                            raise ValueError("wrong ordering of outer segments")
                        if 2 * last >= total or 3 * max(inner, left_off, right_off) >= total:
                            raise ValueError("ambiguous path")
                        count += 1
                        adjacent += inner == 0
        width = hi - lo + 1
        outside = comb(limit + 2, 2)
        if (count, adjacent) != (comb(width, 2) * outside, (width - 1) * outside):
            raise ValueError(("two-center counts", e, count, adjacent))
        print(f"two-center tree e={e}: {count} on one oriented path, {adjacent} adjacent")


if __name__ == "__main__":
    check_claw()
    check_two_centers()
