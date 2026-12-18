"""Finite exact checks used in the all-index sign proof."""
from fractions import Fraction


VALUE_AT_ONE_CAP = (
    None, 1, 1, Fraction(7, 8), Fraction(49, 64),
    Fraction(63, 100), Fraction(43, 100), Fraction(21, 100), Fraction(7, 100),
)
ODD_COMPONENT_CAP = (
    None, 1, Fraction(1, 2), Fraction(82, 100), Fraction(72, 100),
    Fraction(44, 100), Fraction(18, 100), Fraction(6, 100), Fraction(26, 1000),
)


def full_tail(cap, power):
    base = (Fraction(cap) / 3) ** power
    return 3 * base / (1 - base ** 2)


def proper_tail(cap):
    base = Fraction(cap) / 3
    return 3 * base ** 3 / (1 - base ** 2)


def normalized_bounds(level):
    scale = 2 ** (2 ** (level - 1))
    one = Fraction(2, scale)
    odd = Fraction(18, scale ** 3)
    for previous in range(1, level):
        power = 2 ** (level - previous)
        weight = Fraction(1, power)
        one += weight * VALUE_AT_ONE_CAP[previous] ** power
        odd += weight * (
            VALUE_AT_ONE_CAP[previous] ** (3 * power)
            + full_tail(ODD_COMPONENT_CAP[previous], power)
        )
    return one, odd


def recurrence_prefix(limit):
    divisors = [[] for _ in range(limit + 1)]
    for d in range(1, limit + 1):
        for multiple in range(d, limit + 1, d):
            divisors[multiple].append(d)
    n = [0] * (limit + 1)
    for index in range(1, limit + 1):
        terms = divisors[index]
        remainder = sum(terms)
        for d in terms[:-1]:
            power = index // d
            change = d * n[d] ** power
            remainder += change if power % 2 == 0 else -change
        n[index], residue = divmod(remainder, index)
        assert residue == 0
    return n


def verify():
    for level in range(3, 9):
        one, odd = normalized_bounds(level)
        assert one <= VALUE_AT_ONE_CAP[level]
        assert odd <= ODD_COMPONENT_CAP[level]
        assert (
            Fraction(6, 2 ** level)
            > VALUE_AT_ONE_CAP[level] ** 9 + proper_tail(ODD_COMPONENT_CAP[level])
        )
    one, odd = normalized_bounds(9)
    assert one * 2 ** 9 < 8 and odd * 2 ** 9 < 8

    n = recurrence_prefix(2 ** 8 * 7)
    assert n[6] == 0 and n[10] == -4
    small_cases = [(level, odd) for level in range(3, 9) for odd in (3, 5, 7)]
    for level, odd in small_cases:
        assert n[2 ** level * odd] > 0
    print(f"Verified all rational bounds and {len(small_cases)} small positive cases.")
    print("The two level-one seed values are 0 and -4 as claimed.")


if __name__ == "__main__":
    verify()
