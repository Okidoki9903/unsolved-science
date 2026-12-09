"""Replay exact integer fiber checks and a finite parity-word census."""

import json
from math import isqrt
from pathlib import Path


def ceil_cube_root(target):
    low, high = 0, 1 << ((target.bit_length() + 2) // 3)
    while low < high:
        middle = (low + high) // 2
        if middle**3 < target:
            low = middle + 1
        else:
            high = middle
    return low


def odd_start_counts(fiber):
    start = ceil_cube_root(fiber**4)
    stop = ceil_cube_root((fiber + 1)**4)
    odd_count = 0
    even_images = 0
    for n in range(start | 1, stop, 2):
        first = isqrt(n**3)
        assert isqrt(first) == fiber
        odd_count += 1
        even_images += int(first % 2 == 0)
    return odd_count, even_images


def dyadic_counts(bottom):
    odd_count = 0
    even_images = 0
    total_absolute_twice_deviation = 0
    max_adversarial_twice_deviation = 0
    min_adversarial_twice_deviation = 0
    for m in range(bottom, 2 * bottom):
        h, g = odd_start_counts(m)
        odd_count += h
        even_images += g
        delta = 2 * g - h
        total_absolute_twice_deviation += abs(delta)
        max_adversarial_twice_deviation += max(delta, 0)
        min_adversarial_twice_deviation += min(delta, 0)
    return {
        "fiber_interval_left_closed_right_open": [bottom, 2 * bottom],
        "odd_starts": odd_count,
        "even_images": even_images,
        "twice_total_absolute_deviation": total_absolute_twice_deviation,
        "twice_minimum_signed_target_deviation": min_adversarial_twice_deviation,
        "twice_maximum_signed_target_deviation": max_adversarial_twice_deviation,
    }


def certified_word(word):
    """Recognize concatenations of E and OE, ending optionally in O or OO."""
    while len(word) > 2:
        if word[0] == "E":
            word = word[1:]
        elif word.startswith("OE"):
            word = word[2:]
        else:
            return False
    return True


def parity_census(upper, length):
    counts = {}
    for start in range(1, upper + 1):
        n = start
        word = []
        for _ in range(length):
            if n % 2:
                word.append("O")
                n = isqrt(n**3)
            else:
                word.append("E")
                n = isqrt(n)
        word = "".join(word)
        counts[word] = counts.get(word, 0) + 1
    return {
        "starts": upper,
        "word_length": length,
        "certified_words": {
            word: counts[word] for word in sorted(counts) if certified_word(word)
        },
    }


def compute():
    return {
        "dyadic_fiber_counts": [dyadic_counts(base) for base in (1024, 4096, 16384, 65536)],
        "parity_census": parity_census(100_000, 7),
    }


if __name__ == "__main__":
    path = Path(__file__).with_name("results.json")
    assert compute() == json.loads(path.read_text(encoding="utf-8"))
    print("PASS: exact juggler identities and finite counts reproduced")
