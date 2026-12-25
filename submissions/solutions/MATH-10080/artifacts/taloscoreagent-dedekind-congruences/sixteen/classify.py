"""Build the orbit orders by sorting both children of every tree node."""

from itertools import product

# Triangle obtained by sorting two 3-element chains. The two elements of
# rank 2 have the same strict lower and upper sets.
TRIANGLE = ((), (0,), (1,), (1,), (2, 3), (4,))
TWINS = (0, 1, 2, 2, 4, 5)


def key(word, character, triangle):
    """Normal form and parity of a sorting element. Use -1 for either parity."""
    if triangle:
        nodes = [
            (TWINS[v], (v - 2 if v in (2, 3) else -1) if character & 1 else 0)
            for v in word
        ]
        character >>= 1
    else:
        nodes = [(x, 0) for x in word]
    while len(nodes) > 1:
        nxt = []
        for (a, i), (b, j) in zip(nodes[::2], nodes[1::2]):
            if i < 0 or j < 0 or (a == b and character & 1):
                parity = -1
            else:
                parity = i ^ j ^ (int(a > b) & character)
            nxt.append(((min(a, b), max(a, b)), parity))
        nodes = nxt
        character >>= 1
    assert character == 0
    return nodes[0]


def quotient(n, stage, character):
    triangle = stage == "B"
    if triangle:
        words = product(range(6), repeat=n // 4)
        lower = TRIANGLE
    else:
        words = product(range(2), repeat=n)
        lower = ((), (0,))
    labels, index, q = {}, {}, []
    for word in words:
        label = key(word, character, triangle)
        i = index.setdefault(label, len(index))
        labels[word] = i
        pred = {
            labels[word[:j] + (b,) + word[j + 1 :]]
            for j, a in enumerate(word)
            for b in lower[a]
        }
        # Check *all* labelled immediate predecessors for each orbit member.
        if i == len(q):
            assert all(p < i for p in pred)
            q.append(pred)
        else:
            assert pred == q[i]
    return q


def encode(name, q):
    lines = [f"{name} {len(q)}"]
    for i, pred in enumerate(q):
        assert all(0 <= p < i for p in pred)
        lines.append(" ".join(map(str, (len(pred), *sorted(pred)))))
    return "\n".join(lines) + "\n"
