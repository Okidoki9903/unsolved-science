"""Independent integer and free-group checks for Andrews-Curtis moves."""
from random import Random


def reduce_word(word):
    out = []
    for x in word:
        if out and out[-1] == -x:
            out.pop()
        else:
            out.append(x)
    return tuple(out)


def inv(word):
    return tuple(-x for x in reversed(word))


def move(state, op):
    kind, i, arg = op
    out = list(state)
    if kind == 'inv':
        out[i] = inv(out[i])
    elif kind == 'mul':
        assert i != arg
        out[i] = reduce_word(out[i] + out[arg])
    elif kind == 'conj':
        out[i] = reduce_word(arg + out[i] + inv(arg))
    else:
        raise ValueError(kind)
    return tuple(out)


def matrix(state, n):
    return [[sum((a == j + 1) - (a == -j - 1) for a in word)
             for j in range(n)] for word in state]


def det(a):
    if not a:
        return 1
    return sum((-1) ** j * a[0][j] * det([row[:j] + row[j + 1:]
               for row in a[1:]]) for j in range(len(a)))


def apply(state, op):
    if op[0] != 'mulinv':
        return move(state, op)
    i, j = op[1:]
    for elementary in (('inv', j, None), ('mul', i, j), ('inv', j, None)):
        state = move(state, elementary)
    return state


def main():
    assert reduce_word((1, 2, -2, -1, 2, -1, 1)) == (2,)
    assert inv((1, -2, 1)) == (-1, 2, -1)
    rng = Random(10042)
    for n in (2, 3):
        for _ in range(50):
            state = tuple((i + 1,) for i in range(n))
            expected = abs(det(matrix(state, n)))
            for _ in range(50):
                i = rng.randrange(n)
                kind = rng.randrange(3)
                if kind == 0:
                    op = ('inv', i, None)
                elif kind == 1:
                    j = rng.choice([j for j in range(n) if j != i])
                    op = ('mul', i, j)
                else:
                    w = tuple(rng.choice((-1, 1)) * rng.randrange(1, n + 1)
                              for _ in range(3))
                    op = ('conj', i, reduce_word(w))
                state = move(state, op)
                assert abs(det(matrix(state, n))) == expected

    x, y = (1,), (2,)
    braid = reduce_word(x + y + x + inv(y) + inv(x) + inv(y))
    examples = [(braid, reduce_word(x + inv(y + y))),
                (reduce_word(x + x + y), reduce_word(x + x + x + y + y))]
    certificates = [
        [('mulinv', 0, 1), ('conj', 0, (-1,)), ('conj', 1, (-2,)),
         ('mul', 0, 1), ('conj', 0, (-2,)), ('mulinv', 1, 0),
         ('inv', 1, None), ('mul', 0, 1)],
        [('conj', 1, (2,)), ('mulinv', 1, 0), ('conj', 0, (-1,)),
         ('mulinv', 0, 1), ('mulinv', 1, 0)],
    ]
    for start, sequence in zip(examples, certificates):
        state = start
        for op in sequence:
            state = apply(state, op)
        assert state == (x, y)
        print('Explicit AC certificate:', sequence)

    for k in range(1, 11):
        rel = (braid, reduce_word(x * k + inv(y * (k + 1))))
        assert matrix(rel, 2) == [[1, -1], [k, -k - 1]]
        assert det(matrix(rel, 2)) == -1
    # Miller-Schupp: <x,y | x^-1 y^2 x = y^3, x = w>,
    # for selected words w with zero exponent sum in x.
    first = reduce_word(inv(x) + y * 2 + x + inv(y * 3))
    for w in ((), y, (1, 2, -1, -2), (2, 1, 1, -2, -1, -1)):
        assert sum((a == 1) - (a == -1) for a in w) == 0
        rel = (first, reduce_word(x + inv(w)))
        y_sum = sum((a == 2) - (a == -2) for a in w)
        assert matrix(rel, 2) == [[0, -1], [1, -y_sum]]
        assert abs(det(matrix(rel, 2))) == 1
    print('All independent checks passed.')


if __name__ == '__main__':
    main()


