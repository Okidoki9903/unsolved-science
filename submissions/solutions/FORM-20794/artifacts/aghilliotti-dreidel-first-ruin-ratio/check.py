from collections import deque
from fractions import Fraction


def successors(state, *, variant):
    active, other, pot = state
    for face in "NGHS":
        a, b, p = active, other, pot
        if face == "G":
            a += p
            p = 0
        elif face == "H":
            half = (p + (variant == "dagstuhl")) // 2
            a += half
            p -= half
        elif face == "S":
            cost = 2 if variant == "dagstuhl" else 1
            if a < cost or (variant == "dagstuhl" and a == cost):
                yield None
                continue
            a -= cost
            p += cost
        if p == 0:
            minimum = 1 if variant == "dagstuhl" else 0
            if min(a, b) <= minimum:
                yield None
                continue
            a, b, p = a-1, b-1, 2
        yield b, a, p


def describe(start, variant):
    graph = {}
    pending = deque([start])
    while pending:
        state = pending.popleft()
        if state in graph:
            continue
        next_states = tuple(successors(state, variant=variant))
        graph[state] = next_states
        pending.extend(child for child in next_states if child is not None)
    return graph


def absorption_bound(graph):
    """Find a common finite spin bound on a path to ruin from every state."""
    reached = {None}
    steps = 0
    while len(reached) <= len(graph):
        previous = reached
        reached = previous | {
            state for state, children in graph.items() if any(child in previous for child in children)
        }
        assert len(reached) > len(previous), "a reachable state cannot lead to ruin"
        steps += 1
    return steps


def solve(matrix, target):
    rows = [list(map(Fraction, eq)) + [rhs] for eq, rhs in zip(matrix, target, strict=True)]
    for column in range(len(rows)):
        pivot = next(i for i in range(column, len(rows)) if rows[i][column])
        rows[column], rows[pivot] = rows[pivot], rows[column]
        pivot_value = rows[column][column]
        rows[column] = [entry / pivot_value for entry in rows[column]]
        for i, row in enumerate(rows):
            if i == column or not row[column]:
                continue
            scale = row[column]
            rows[i] = [a - scale * b for a, b in zip(row, rows[column], strict=True)]
    return [row[-1] for row in rows]


def compute(n, variant):
    start = (n-1, n-1, 2)
    graph = describe(start, variant)
    max_path = absorption_bound(graph)
    index = {state: i for i, state in enumerate(graph)}
    matrix = [[0] * len(graph) for _ in graph]
    for state, children in graph.items():
        i = index[state]
        matrix[i][i] = 4
        for child in children:
            if child is not None:
                matrix[i][index[child]] -= 1
    first = solve(matrix, [4] * len(graph))
    second = solve(matrix, [8 * mu - 4 for mu in first])
    assert first[0] > 0
    variance = second[0] - first[0] ** 2
    assert variance > 0
    return len(graph), max_path, first[0], second[0], first[0] ** 2 / variance


if __name__ == "__main__":
    fixtures = {
        ("dagstuhl", 3): (10, Fraction(74156, 17895), Fraction(3197231876, 106743675),
                         Fraction(1374778084, 1023145823)),
        ("ubc", 2): (10, Fraction(162592, 19519), Fraction(43715522528, 380991361),
                     Fraction(826129952, 539980127)),
    }
    for (variant, n), expected in fixtures.items():
        states, max_path, first, second, ratio = compute(n, variant)
        assert (states, first, second, ratio) == expected
        assert ratio != Fraction(2, 3)
        print(f"{variant}: n={n}, {states=}, {max_path=}, E[T]={first}, E[T²]={second}, "
              f"E[T]²/Var(T)={ratio}")
