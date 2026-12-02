"""Integer endpoint formulas for the O'Keefe pairing."""

import z3


class Layout:
    def __init__(self, s, a, b, reverse, mode, sides):
        self.s, self.n, self.sides = s, 4 * s - 1, sides
        self.top = 12 * s - 2
        self.a, self.b = (4 * s - 2 - b, 4 * s - 2 - a) if reverse else (a, b)
        self.mode = mode
        self.remove = {"full": None, "C": 4 * s - 2, "F": 2 * s}[mode]
        self.length = self.n - int(self.remove is not None)

    def left_moves(self, i):
        if isinstance(i, int):
            i = z3.IntVal(i)
        a, b = self.a, self.b
        u = z3.If(i <= a, a, z3.If(i <= b, i, b))
        delta = z3.If((u - a) % 2 == 0, 0, z3.If(a % 2 == 0, 1, -1))
        return i / 2 + delta

    def moves_left(self, i):
        return self.left_moves(i + 1) > self.left_moves(i)

    def data(self, orig):
        s = self.s
        A, H, F, C = orig == 0, orig == 2 * s - 1, orig == 2 * s, orig == 4 * s - 2
        late = z3.And(orig > 2 * s, z3.Not(C))
        j = orig - 2 * s
        width = z3.If(A, self.top, z3.If(C, 5 * s, z3.If(orig < 2 * s,
                          12 * s - 3 - orig, 8 * s - 2 - j)))
        gap = z3.If(A, 4 * s - 1, z3.If(H, 4 * s - 2, z3.If(F, 2 * s - 1,
                        z3.If(C, 1, z3.If(late, 4 * s - 1 - 2 * j -
                              z3.If(j >= s, 2, 0), 4 * s - 2 - 2 * orig)))))
        return width, gap, (A, H, F, C, late)

    def raw(self, i):
        s = self.s
        orig = i if self.remove is None else i + z3.If(i >= self.remove, 1, 0)
        extras = [(1, 1), (2 * s, 2 * s - 1), (4 * s - 2, s)]
        if self.remove is not None:
            extras.append((self.remove, 1))
        left = self.left_moves(i)
        for index, amount in extras:
            moved = index if self.remove is None else index - z3.If(index > self.remove, 1, 0)
            left += z3.If(z3.And(i >= moved, self.moves_left(moved - 1)), amount, 0)
        width, gap, tags = self.data(orig)
        right = left + width
        flex = z3.Not(z3.Or(*tags))
        left_tip = z3.Or(*(tag for tag, side in zip(tags, self.sides, strict=True) if side == "1"))
        return left, right, gap, flex, z3.If(left_tip, left + gap, right - gap)

    def contains(self, i):
        return z3.And(0 <= i, i < self.length)
