"""Check the exact thermal-vs-ground dephasing witness with rational matrices."""
from fractions import Fraction
from itertools import product
from math import comb


def evolved_density(gauge_bits, thermal, dephasing):
    """Diagonal gauge blocks of a |+> logical input, after dephasing."""
    blocks = {}
    for syndrome in product((0, 1), repeat=gauge_bits):
        is_ground = not any(syndrome)
        if thermal:
            weight = Fraction(2 ** (gauge_bits - sum(syndrome)), 3**gauge_bits)
        else:
            weight = Fraction(is_ground)
        coherence = weight * (dephasing if is_ground else 1) / 2
        blocks[syndrome] = ((weight / 2, coherence), (coherence, weight / 2))
    return blocks


def trace_norm_difference(before, after):
    # Every 2 x 2 difference block has zero diagonal and eigenvalues ±coherence.
    assert before.keys() == after.keys()
    distance = Fraction(0)
    for syndrome, block in before.items():
        target = after[syndrome]
        assert block[0][0] == target[0][0] and block[1][1] == target[1][1]
        assert block[0][1] == block[1][0] and target[0][1] == target[1][0]
        distance += 2 * abs(block[0][1] - target[0][1])
    return distance


def majority_failure(size, crossover):
    return sum(
        comb(size, count) * crossover**count * (1 - crossover)**(size - count)
        for count in range(size // 2 + 1, size + 1)
    )


def check_local_repetition():
    # At t = log(4m)/2 the crossover for an active dephaser is
    # (1 - 1/(4m))/2. The Gibbs gauge activates independently with p=2/3.
    for size in (3, 7, 15, 31):
        active = (1 - Fraction(1, 4 * size)) / 2
        thermal = Fraction(2, 3) * active
        ground_failure = majority_failure(size, active)
        thermal_failure = majority_failure(size, thermal)
        assert ground_failure >= Fraction(3, 8)
        assert thermal_failure < majority_failure(size, Fraction(1, 3))
        print(f"local repetition m={size}: thermal failure={float(thermal_failure):.9f}, "
              f"ground failure={float(ground_failure):.9f}")


def main():
    # At t = ln(2)/2 the dephasing multiplier exp(-2t) is exactly 1/2.
    for size in range(1, 13):
        thermal_start = evolved_density(size, thermal=True, dephasing=Fraction(1))
        thermal_end = evolved_density(size, thermal=True, dephasing=Fraction(1, 2))
        ground_start = evolved_density(size, thermal=False, dephasing=Fraction(1))
        ground_end = evolved_density(size, thermal=False, dephasing=Fraction(1, 2))
        assert sum(block[0][0] + block[1][1] for block in thermal_start.values()) == 1
        assert trace_norm_difference(thermal_start, thermal_end) == Fraction(2, 3)**size / 2
        assert trace_norm_difference(ground_start, ground_end) == Fraction(1, 2)
        # Gauge trace gives the same displacement since only one block changes.
        logical_off_diagonal = sum(block[0][1] for block in thermal_end.values())
        assert logical_off_diagonal == Fraction(1, 2) - Fraction(2, 3)**size / 4
        if size in (4, 8, 12):
            print(f"gauge bits={size}, thermal error={Fraction(2, 3)**size / 2}, ground error=1/2")
    print("Exact block checks passed for 1–12 gauge bits.")
    check_local_repetition()


if __name__ == "__main__":
    main()
