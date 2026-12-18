"""Exact certification of the FA-1f local generator identity."""
from fractions import Fraction
from itertools import product


def scaled_potential(infected, p):
    right = max(infected)
    previous = right - 1 in infected
    second_previous = right - 2 in infected
    denominator = 2 * (2 + p**2)
    return (
        denominator * right
        - p * (2 + p) * previous
        - p**2 * previous * second_previous
    )


def generator(infected, q):
    """Enumerate every legal site flip on the integer line from a finite set."""
    possible = {neighbor for site in infected for neighbor in (site - 1, site + 1)}
    old = scaled_potential(infected, 1 - q)
    return sum(
        ((1 - q) if site in infected else q)
        * (scaled_potential(infected ^ {site}, 1 - q) - old)
        for site in possible
    )


def main():
    count = 0
    for previous, second_previous, third_previous in product((0, 1), repeat=3):
        infected = {0}
        for offset, status in enumerate((previous, second_previous, third_previous), 1):
            if status:
                infected.add(-offset)
        # After scaling, the two sides are polynomials of degree at most three
        # in q. Agreement at these four distinct rational values proves identity.
        for q in (Fraction(0), Fraction(1, 3), Fraction(2, 3), Fraction(1)):
            p = 1 - q
            expected = (
                4 * q**2
                - p**2 * q * (1 - previous) * second_previous
                - p**3 * previous * second_previous * third_previous
            )
            assert generator(infected, q) == expected
            count += 1
    print(f"Exact polynomial generator identity verified on {count} checks.")
    for q in (Fraction(1, 20), Fraction(1, 10), Fraction(1, 2)):
        v = 2 * q**2 / (2 + (1 - q)**2)
        print(f"q={q}: speed ceiling {v}, mixing time per site >= {1 / (2 * v)}")


if __name__ == "__main__":
    main()
