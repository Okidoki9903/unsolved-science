#!/usr/bin/env python3
"""Compile nonnegative-integer witnesses of fixed linear equations to automata."""

from itertools import product


class BinaryEquations:
    """Recognize data y with some x >= 0 such that A*x + D*y + c = 0."""

    def __init__(self, witness, data, offset):
        self.witness = tuple(map(tuple, witness))
        self.data = tuple(map(tuple, data))
        self.offset = tuple(offset)
        if not self.offset or len(self.offset) != len(self.data) or len(self.offset) != len(self.witness):
            raise ValueError("expected matching nonempty row dimensions")
        nx = len(self.witness[0])
        self.ny = len(self.data[0])
        if any(len(row) != nx for row in self.witness) or any(len(row) != self.ny for row in self.data):
            raise ValueError("inconsistent column dimensions")
        self.bound = tuple(
            max(abs(c), sum(map(abs, a))+sum(map(abs, d)))
            for a, d, c in zip(self.witness, self.data, self.offset)
        )
        self.witness_effects = set()
        for bits in product((0, 1), repeat=nx):
            self.witness_effects.add(tuple(sum(a*b for a, b in zip(row, bits)) for row in self.witness))
        self.accepting = self._accepting_carries()

    def _accepting_carries(self):
        zero = (0,) * len(self.offset)
        accepting = {zero}
        todo = [zero]
        while todo:
            state = todo.pop()
            for effect in self.witness_effects:
                predecessor = tuple(2*k-d for k, d in zip(state, effect))
                if predecessor not in accepting and all(abs(k) <= b for k, b in zip(predecessor, self.bound)):
                    accepting.add(predecessor)
                    todo.append(predecessor)
        return accepting

    def check(self, data_values):
        data_values = tuple(data_values)
        if len(data_values) != self.ny or any(value < 0 for value in data_values):
            raise ValueError("data must be a vector of nonnegative integers")
        frontier = {self.offset}
        bit_count = max((x.bit_length() for x in data_values), default=0)
        for i in range(bit_count):
            bits = tuple((value >> i) & 1 for value in data_values)
            effect = tuple(sum(a*b for a, b in zip(row, bits)) for row in self.data)
            following = set()
            for before in frontier:
                adjusted = tuple(x+d for x, d in zip(before, effect))
                for increments in self.witness_effects:
                    numerators = tuple(x+d for x, d in zip(adjusted, increments))
                    if all(n % 2 == 0 for n in numerators):
                        next_state = tuple(n//2 for n in numerators)
                        assert all(abs(x) <= b for x, b in zip(next_state, self.bound))
                        following.add(next_state)
            frontier = following
            if not frontier:
                return False
        return not self.accepting.isdisjoint(frontier)


def check():
    from random import Random

    random = Random(30062)
    comparisons = 0
    for _ in range(100):
        rows = random.randint(1, 3)
        columns = random.randint(1, 3)
        a = [[random.randint(1, 4) for _ in range(columns)] for _ in range(rows)]
        d = [[-int(i == j) for j in range(rows)] for i in range(rows)]
        c = [random.randint(-3, 4) for _ in range(rows)]
        automaton = BinaryEquations(a, d, c)
        for _ in range(12):
            y = [random.randint(0, 7) for _ in range(rows)]
            cap = max(0, max(v-g for v, g in zip(y, c)))
            expected = any(
                all(sum(u*v for u,v in zip(row,x))+g == h for row,g,h in zip(a,c,y))
                for x in product(range(cap+1), repeat=columns)
            )
            assert automaton.check(y) == expected, (a, c, y)
            comparisons += 1
    oversized = BinaryEquations([[1], [1]], [[-91], [-91]], [0, 0])
    assert oversized.check([1])
    assert oversized.check([2**200+1])
    assert BinaryEquations([[1]], [[]], [-61]).check([])
    period = BinaryEquations([[6, 15]], [[-1]], [0])
    for y in list(range(100)) + [6*2**250, 6*2**250+1]:
        assert period.check([y]) == ((y >= 15 and y % 3 == 0) or y % 6 == 0)
        comparisons += 1
    print(f"Passed {comparisons} exact equation-language comparisons and three long-witness checks.")


if __name__ == "__main__":
    check()
