"""Verify finite overlap witnesses and their implications from cited lower bounds."""
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path


def ordered_pairs(word):
    a = [i for i, bit in enumerate(word) if bit == "1"]
    b = [i for i, bit in enumerate(word) if bit == "0"]
    counts = Counter(i - j for i in a for j in b)
    return [counts[k] for k in range(1 - len(word), len(word))]


def polynomial_product(word):
    # Coefficient length-1+k of A(X) X^(length-1) B(1/X) counts signed lag k.
    # Digits exceed every possible coefficient, so integer multiplication
    # recovers the polynomial product exactly without carries.
    bits = len(word).bit_length()
    mask = (1 << bits) - 1
    a = sum(1 << (i * bits) for i, char in enumerate(word) if char == "1")
    b_reversed = sum(1 << (i * bits) for i, char in enumerate(reversed(word)) if char == "0")
    product = a * b_reversed
    return [(product >> (i * bits)) & mask for i in range(2 * len(word) - 1)]


def main():
    data = json.loads(Path(__file__).with_name("witnesses.json").read_text())
    assert [(row["n"], row["minimum"]) for row in data] == [(58, 23), (71, 28)]
    for row in data:
        n, word, expected = row["n"], row["word"], row["minimum"]
        assert set(word) == {"0", "1"} and word.count("1") == word.count("0") == n
        counts = ordered_pairs(word)
        assert counts == polynomial_product(word)
        assert sum(counts) == n * n and counts[2 * n - 1] == 0
        assert max(counts) == expected
        # These constants are published computer-assisted inputs. This test
        # checks their finite arithmetic consequence, without rerunning Arb.
        ratio_to_exclude = Fraction(expected - 1, n)
        for external_bound in [Fraction("0.38055470"), Fraction("0.380627425")]:
            assert ratio_to_exclude < external_bound
        active = [i + 1 - len(word) for i, count in enumerate(counts) if count == expected]
        print(f"n={n}, pairs={sum(counts)}, signed peak={expected}, maximizing shifts={len(active)}, "
              f"excluded ratio={ratio_to_exclude}")


if __name__ == "__main__":
    main()
