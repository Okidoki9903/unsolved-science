#!/usr/bin/env python3
"""Exact finite controls for the flow-shop counter construction.

Use integer state exploration for the displayed small instances. The
manuscript uses Parikh images and fixed-dimensional ILP for arbitrary input.
"""
from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from random import Random


@dataclass(frozen=True)
class Move:
    need: tuple[int, int]
    change: tuple[int, int]


SHIFT = Move((0, 1), (1, -1))


def job_move(job):
    a, b, c = job
    return Move((a, b), (b - a, c - b))


def step(point, move):
    if all(x >= a for x, a in zip(point, move.need)):
        return tuple(x + d for x, d in zip(point, move.change))
    return None


def earliest_finish(order):
    finishes = [0] * 3
    for job in order:
        for i, duration in enumerate(job):
            finishes[i] = duration + max(finishes[i], finishes[i - 1] if i else 0)
    return finishes[-1]


def independent_optimum(jobs):
    """Enumerate possibly distinct machine orders and longest paths."""
    n = len(jobs)
    orders = list(permutations(range(n)))
    best = sum(map(sum, jobs))
    for choices in product(orders, repeat=3):
        finishes = [0] * n
        for machine, order in enumerate(choices):
            previous = 0
            for i in order:
                previous = max(previous, finishes[i]) + jobs[i][machine]
                finishes[i] = previous
        best = min(best, previous)
    return best


def explicit_parameters(jobs, target):
    counts = Counter(jobs)
    types = tuple(sorted(counts))
    moves = tuple(map(job_move, types)) + (SHIFT,)
    state = ((0, target - sum(job[2] for job in jobs)), tuple(map(counts.get, types)))
    return moves, state


def choices(moves, point, left):
    for k, move in enumerate(moves):
        if k < len(left) and not left[k]:
            continue
        dest = step(point, move)
        if dest is not None:
            remainder = tuple(c - (k == i) for i, c in enumerate(left))
            yield dest, remainder


def direct(moves, initial):
    if min(initial[0]) < 0:
        return False
    todo = [initial]
    seen = set(todo)
    while todo:
        point, left = todo.pop()
        if not any(left):
            return True
        for dest in choices(moves, point, left):
            if dest not in seen:
                seen.add(dest)
                todo.append(dest)
    return False


class Strip:
    """Finite control plus one nonnegative counter, along the two strips."""

    def __init__(self, threshold, pmax):
        self.threshold = threshold
        self.pmax = pmax
        self.switches = 0

    def encode(self, point):
        a, b = point
        h = self.threshold
        assert min(point) >= 0
        if a >= h > b:
            return "first", b, 0, a - h
        if b >= h > a:
            return "second", a, 0, b - h
        if a < h and b < h:
            return "finite", a, b, 0
        return None

    def decode(self, state):
        kind, a, b, stack = state
        if kind == "first":
            return self.threshold + stack, a
        if kind == "second":
            return a, self.threshold + stack
        return a, b

    def step(self, state, move, *, to_high=False):
        kind, a, b, stack = state
        h = self.threshold
        if kind == "finite":
            if a < move.need[0] or b < move.need[1]:
                return None
            new_point = a + move.change[0], b + move.change[1]
            if to_high:
                return new_point if min(new_point) >= h else None
            return self.encode(new_point)
        large = int(kind == "second")
        small = 1 - large
        if a < move.need[small]:
            return None
        new_finite = a + move.change[small]
        new_stack = stack + move.change[large]
        if new_stack >= 0 and new_finite < h:
            return None if to_high else (kind, new_finite, 0, new_stack)
        if new_stack < 0:
            assert stack < self.pmax
        if new_finite >= h:
            assert new_finite - h < self.pmax
        coordinates = (new_finite, h + new_stack)
        if not large:
            coordinates = coordinates[::-1]
        if to_high:
            return coordinates if min(coordinates) >= h else None
        encoded = self.encode(coordinates)
        if encoded is not None and encoded[0] != kind:
            self.switches += 1
        return encoded

    def walk(self, moves, initial):
        todo = [initial]
        seen = set(todo)
        while todo:
            state, left = todo.pop()
            for k, move in enumerate(moves):
                if k < len(left) and not left[k]:
                    continue
                remainder = tuple(c - (k == i) for i, c in enumerate(left))
                small = self.step(state, move)
                if small is not None:
                    dest = small, remainder
                    if dest not in seen:
                        seen.add(dest)
                        todo.append(dest)
                large = self.step(state, move, to_high=True)
                if large is not None:
                    yield large, remainder
            if not any(left):
                yield None, left


def split(moves, initial, strip):
    start, left = initial
    h = strip.threshold
    if min(start) < 0:
        return False
    encoded = strip.encode(start)
    prefixes = strip.walk(moves, (encoded, left)) if encoded is not None else (initial,)

    @lru_cache(maxsize=None)
    def suffix(point, counts):
        if not any(counts):
            return True
        for dest, remainder in choices(moves, point, counts):
            state = strip.encode(dest)
            if state is not None:
                if any(end is None for end, _ in strip.walk(moves, (state, remainder))):
                    return True
        return False

    for first, counts in prefixes:
        if first is None:
            return True
        maximum_shifts = first[1] + sum(
            count * max(0, move.change[1]) for count, move in zip(counts, moves)
        )
        for middle in product(*(range(n + 1) for n in counts), range(maximum_shifts + 1)):
            delta = tuple(sum(n * m.change[i] for n, m in zip(middle, moves)) for i in range(2))
            last = tuple(x + d for x, d in zip(first, delta))
            if min(last) < h:
                continue
            remainder = tuple(n - k for n, k in zip(counts, middle))
            if suffix(last, remainder):
                return True
    return False


def merged_witness(start, moves, copies):
    """Integer implementation of the equal-spacing order in the proof."""
    from fractions import Fraction

    events = [
        (Fraction(i, count), k)
        for k, count in enumerate(copies)
        for i in range(1, count + 1)
    ]
    point = start
    for _, k in sorted(events):
        point = step(point, moves[k])
        assert point is not None
    return point


def check():
    rand = Random(30062)
    positive_types = list(product((1, 2), repeat=3))
    examples = [
        jobs for n in range(1, 5)
        for jobs in combinations_with_replacement(positive_types, n)
    ]
    examples += [
        tuple(tuple(rand.randrange(4) for _ in range(3)) for _ in range(rand.randrange(1, 7)))
        for _ in range(60)
    ]
    real_schedules = 0
    threshold_checks = 0
    for jobs in examples:
        expected = min(map(earliest_finish, permutations(jobs)))
        if len(jobs) <= 3:
            assert independent_optimum(jobs) == expected
            real_schedules += 1
        pmax = max(1, max(map(max, jobs)))
        ntypes = (pmax + 1) ** 3 + 1
        strip = Strip((ntypes + 1) * pmax, pmax)
        for target in range(max(0, expected - 1), expected + 2):
            moves, state = explicit_parameters(jobs, target)
            assert direct(moves, state) == (target >= expected)
            assert split(moves, state, strip) == (target >= expected)
            threshold_checks += 1

    transition_checks = 0
    middle_checks = 0
    switches = 0
    active_splits = 0
    for pmax in (1, 2, 3):
        all_moves = tuple(map(job_move, product(range(pmax + 1), repeat=3))) + (SHIFT,)
        h = (len(all_moves) + 1) * pmax
        strip = Strip(h, pmax)
        for a, b in product((0, pmax, h - pmax, h - 1, h, h + pmax - 1, h + pmax, 3*h), repeat=2):
            state = strip.encode((a, b))
            if state is None:
                continue
            for move in all_moves:
                expected = step((a, b), move)
                low = strip.step(state, move)
                high = strip.step(state, move, to_high=True)
                want_low = None if expected is None else strip.encode(expected)
                want_high = expected if want_low is None else None
                assert low == want_low and high == want_high
                transition_checks += 1
        switches += strip.switches
        for _ in range(100):
            moves = tuple(rand.choices(all_moves, k=8))
            copies = tuple(rand.randrange(25) for _ in moves)
            delta = tuple(sum(n * m.change[i] for n, m in zip(copies, moves)) for i in range(2))
            start = tuple(h + max(0, -d) + rand.randrange(pmax+1) for d in delta)
            end = tuple(x + d for x, d in zip(start, delta))
            assert merged_witness(start, moves, copies) == end
            middle_checks += 1
        # Start immediately next to both high boundaries, inside high, and deep in a strip.
        # The independent direct solver checks possible paths including a bounded high middle.
        for point in ((h-1, h), (h, h), (h, h+1), (0, 2*h+2), (h+pmax, h-1)):
            for _ in range(8):
                moves = tuple(rand.choices(all_moves[:-1], k=3)) + (SHIFT,)
                initial = point, (1, 1, 1)
                assert direct(moves, initial) == split(moves, initial, strip)
                active_splits += 1
        # This job reduces the second counter, so the path must exit high.
        forced_exit = (job_move((1, pmax, 0)), SHIFT)
        assert split(forced_exit, ((h, h), (1,)), strip)
        active_splits += 1
    assert switches > 0
    print(f"Passed {real_schedules} unrestricted three-order controls and {threshold_checks} threshold cases.")
    print(f"Passed {transition_checks} strip-transition tests, {middle_checks} middle witnesses, "
          f"and {active_splits} boundary/high split cases.")


if __name__ == "__main__":
    check()
