"""Exact finite zeta-tail check, using four rational terms and a tail enclosure."""
from fractions import Fraction


def upper(x):
    return (
        Fraction(1, 5 * x**5)
        + Fraction(1, 2 * x**6)
        + Fraction(1, 2 * x**7)
        - Fraction(7, 15 * x**9)
        + Fraction(1, x**11)
    )


def polynomial(x):
    numerator = 480 * x**5 - 1200 * x**4 + 1800 * x**3 - 1500 * x**2 + 370 * x + 25
    return Fraction(numerator, 96)


def expected(n):
    if n <= 2:
        return (0, 57)[n - 1]
    return (polynomial(n) + Fraction(1625, 192 * n)).__floor__()


def main():
    departures = []
    for n in range(1, 813):
        x = n + 4
        hi = sum(Fraction(1, k**6) for k in range(n, x)) + upper(x)
        lo = hi - Fraction(33, 10 * x**13)
        target = expected(n)
        assert 0 < lo <= hi
        assert target * hi <= 1 < (target + 1) * lo, n
        if target != polynomial(n).__floor__():
            departures.append(n)
    assert departures[-1] == 781
    for n in range(829, 829 + 48):
        r = n % 48
        shift = 18 if n % 2 else 0
        hwang_song = (
            polynomial(n) - Fraction(25, 96) - Fraction(5*r + shift, 48)
            - Fraction(35 - shift - 5*r, 48).__floor__()
        )
        assert hwang_song == polynomial(n).__floor__()
    print("All 812 finite cases certified with rational arithmetic.")
    print("Last disagreement with the uncorrected polynomial floor:", departures[-1])
    print("Hwang–Song's eventual formula agrees on all 48 residue classes.")


if __name__ == "__main__":
    main()
