"""Evaluate the exact cubic-configuration lower-bound certificate."""
from fractions import Fraction
from math import prod


def choose(size, selected):
    return [(size, 1), (selected, -1), (size-selected, -1)]


def pairings(stubs, sign):
    return [(stubs, sign), (stubs//2, -sign)], -sign*(stubs//2)


def growth_power(order, branch, subdivisions, attached, roots):
    """Return B, the order-th power of the unnormalized growth bound."""
    selected = branch + subdivisions + attached
    outside = 3 * (order-selected)
    outbound = selected - branch
    leftover = outside - outbound
    assert order > selected > 0 and branch > 0 and subdivisions > 0 and attached > 0
    assert 0 < roots <= min(subdivisions, attached) and leftover > 0
    assert order % 2 == branch % 2 == 0

    kernel_edges = 3 * branch // 2
    core_factorials, core_two = pairings(3*branch, 1)
    ext_factorials, ext_two = pairings(leftover, 1)
    total_factorials, total_two = pairings(3*order, -1)
    factorials = [
        (order, 1), (order-selected, -1), (branch, -1),
        (subdivisions, -1), (attached, -1),
        # Permute the subdivision labels and forest labels.
        (subdivisions, 1), (attached, 1),
        # Injections onto the chosen outside stubs.
        (outside, 1), (leftover, -1),
    ] + core_factorials + ext_factorials + total_factorials \
      + choose(subdivisions + kernel_edges, kernel_edges) \
      + choose(subdivisions, roots) + choose(2*attached, attached-roots)

    # The factors m^(a*m) exp(-a*m) cancel in Stirling's formula.
    assert sum(arg*sign for arg, sign in factorials) == 0
    explicit_powers = (Fraction(2)**(core_two + ext_two + total_two)
                       * 6**subdivisions * 3**attached)
    return explicit_powers * prod(Fraction(arg)**(arg*sign)
                                  for arg, sign in factorials if arg)


if __name__ == "__main__":
    n = 200
    rate_power = growth_power(n, 10, 46, 69, 17)
    assert rate_power > Fraction(1811, 1000)**n
    assert rate_power < Fraction(1812, 1000)**n
    print("PASS: 1811/1000 < certificate base B^(1/200) < 1812/1000")
    print("One-sided lower bound on Vince’s extremum: c3 > 1811/2000")
