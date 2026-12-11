"""Verify exact proof constants and optionally replay a spatial discretization."""
from argparse import ArgumentParser
from fractions import Fraction
from math import factorial

AMPLITUDE = Fraction(1, 256)
MAX_BIAS = Fraction(1, 4)


def check_constants():
    # Positive Taylor partial sums justify e^(-1)<3/8 and e^(-2)<1/7.
    assert sum(Fraction(1, factorial(k)) for k in range(5)) > Fraction(8, 3)
    assert sum(Fraction(2**k, factorial(k)) for k in range(6)) > 7
    heat_minorization = 1 - 2 * (
        Fraction(3, 8) + Fraction(1, 7)**2 / (1 - Fraction(1, 7))
    )
    assert heat_minorization > Fraction(1, 5)

    a = AMPLITUDE
    max_load = a * MAX_BIAS / 16
    assert Fraction(4, 5) + a + max_load < Fraction(9, 10)
    assert Fraction(1, 1) / (1 - a) < 2
    assert Fraction(5, 16) - 8 * a >= Fraction(1, 4)
    assert 1 + 11 * a < 2
    ratio = a**2 / 512
    print(f"Exact constants give P >= {ratio} R for 0 < R <= 1/4.")


def numerical_replay():
    import numpy as np

    def held_action(n, force):
        dx = 2 * np.pi / n
        rates = np.zeros((n, n))
        x = np.arange(n)
        rates[x, (x + 1) % n] = 1 / dx**2 + force / (2 * dx)
        rates[x, (x - 1) % n] = 1 / dx**2 - force / (2 * dx)
        rates[x, x] = -2 / dx**2
        assert rates[x, (x + 1) % n].min() > 0
        assert rates[x, (x - 1) % n].min() > 0
        eigenvalues, basis = np.linalg.eig(rates)
        inverse = np.linalg.inv(basis)
        transition = (basis * np.exp(eigenvalues)) @ inverse
        assert np.abs(transition.imag).max() < 1e-9
        assert abs(transition.real.sum(axis=1) - 1).max() < 1e-9
        assert transition.real.min() > 0
        factor = np.ones(n, dtype=complex)
        nonzero = np.abs(eigenvalues) > 1e-12
        np.divide(np.expm1(eigenvalues), eigenvalues, out=factor, where=nonzero)
        displacement = basis @ (factor * (inverse @ force))
        assert np.abs(displacement.imag).max() < 1e-9
        return transition.real, displacement.real

    a = float(AMPLITUDE)
    for n in (24, 48, 96):
        sine = np.sin(2 * np.pi * np.arange(n) / n)
        for epsilon in (1 / 8, 1 / 32):
            load = a * epsilon / 16
            off, off_disp = held_action(n, np.full(n, -load))
            on, on_disp = held_action(n, a * sine - load)
            policy = 1 / 2 + epsilon * sine
            kernel = off + policy[:, None] * (on - off)
            system = np.eye(n) - kernel.T
            system[-1, :] = 1
            target = np.zeros(n)
            target[-1] = 1
            stationary = np.linalg.solve(system, target)
            assert np.all(stationary > 0)
            assert np.abs(stationary @ kernel - stationary).max() < 1e-10
            displacement = (1 - policy) * off_disp + policy * on_disp
            velocity = stationary @ displacement
            assert velocity > a * epsilon / 8
            print(f"grid={n}, bias={epsilon:.6f}, v/(a*bias)={velocity / (a*epsilon):.9f}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--numerical", action="store_true")
    opts = parser.parse_args()
    check_constants()
    if opts.numerical:
        numerical_replay()
