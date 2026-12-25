"""Check the extension from three free order-eight orbits to 43 vertices.

The input representatives must cover the possible colorings of the first 24
vertices under relabelings that extend to the other vertices, possibly
changing the pair character. The extension check requires python-sat with
Glucose 4.1 and MiniSat 2.2.
"""

from collections.abc import Iterable
from itertools import chain, combinations, product
from typing import NamedTuple

from pysat.solvers import Solver


GROUPS = ("C8", "Q8", "C4xC2", "E", "D8")
ELEMENTS = range(8)
FREE = range(40)
PAIR = (40, 41)
X_BLOCKS = ((0, 0), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2))


class Result(NamedTuple):
    character: tuple[int, ...]
    variables: int
    clauses: int
    rup_steps: int


def _multiplication(group):
    def multiply(x, y):
        if group == "C8":
            return (x + y) % 8
        if group == "E":
            return x ^ y
        a, b = x % 4, x // 4
        c, d = y % 4, y // 4
        if b and group != "C4xC2":
            c = -c
        carry = 2 * b * d if group == "Q8" else 0
        return (a + c + carry) % 4 + 4 * (b ^ d)

    return tuple(tuple(multiply(x, y) for y in ELEMENTS) for x in ELEMENTS)


def _characters(table):
    for tail in product((0, 1), repeat=7):
        chi = (0,) + tail
        if all(
            chi[table[x][y]] == chi[x] ^ chi[y]
            for x, y in product(ELEMENTS, repeat=2)
        ):
            yield chi


def _edge_variables(table, chi):
    # The fixed vertex z is implicit. All other edges get one variable per orbit.
    actions = [
        tuple(8 * (v // 8) + row[v % 8] for v in FREE) + (40 + flip, 41 - flip)
        for row, flip in zip(table, chi)
    ]
    edges = [[0] * 42 for _ in range(42)]
    count = 0
    for u, v in chain(combinations(FREE, 2), product(FREE, PAIR), (PAIR,)):
        if not edges[u][v]:
            count += 1
            for action in actions:
                a, b = action[u], action[v]
                edges[a][b] = edges[b][a] = count
    return edges, count


def _clique_edges(edges, start, stop, size, pair_vertices):
    # Every subset here contains a free vertex. Translate its first free
    # vertex to identity in its orbit. This gives a subset enumerated below.
    for anchor in range(start, stop, 8):
        for rest in combinations(range(anchor + 1, stop), size - len(pair_vertices) - 1):
            vertices = (anchor,) + rest + pair_vertices
            yield tuple(sorted({edges[u][v] for u, v in combinations(vertices, 2)}))


def _clique_clauses(edges, with_pair):
    clauses = set()
    outside = ((40,), (41,), PAIR) if with_pair else ((),)
    for pair_vertices in outside:
        five = set(_clique_edges(edges, 0, 40, 5, pair_vertices))
        clauses.update(five)
        clauses.update(tuple(-v for v in clause) for clause in five)
        # Blue 4-cliques in the blue neighborhood of z give blue K5s with z.
        clauses.update(_clique_edges(edges, 24, 40, 4, pair_vertices))
    if not with_pair:
        # The red neighborhood of z is exactly the first three free orbits.
        clauses.update(tuple(-v for v in c) for c in _clique_edges(edges, 0, 24, 4, ()))
    return clauses


def _representative_clauses(edges, nvars, reps):
    tags = tuple(range(nvars + 1, nvars + len(reps) + 1))
    positions = [
        edges[8 * i][8 * j + offset] for i, j in X_BLOCKS for offset in ELEMENTS
    ]
    x_variables = {edges[u][v] for u, v in combinations(range(24), 2)}
    clauses = [tags]  # At least one tag is true and each true tag fixes all of X.
    for tag, rep in zip(tags, reps):
        colors = {}
        for bit, var in enumerate(positions):
            red = bool(rep & (1 << bit))
            if var == 0:
                if red:
                    raise ValueError(f"representative {rep:#014x} sets a diagonal bit")
            elif colors.setdefault(var, red) != red:
                raise ValueError(f"representative {rep:#014x} disagrees on an undirected edge")
        if colors.keys() != x_variables:
            raise RuntimeError("packing does not assign every edge orbit of X")
        clauses.extend((-tag, var if red else -var) for var, red in colors.items())
    return clauses


def _pair_restrictions(edges):
    # x and y are blue to z. Both red degrees lie between 18 and 24.
    # Red to one and blue to the other gives a (4,4)-good set.
    variables = sorted({edges[v][p] for v in FREE for p in PAIR} | {edges[40][41]})
    for bits in product((0, 1), repeat=len(variables)):
        color = dict(zip(variables, bits))
        x = {v for v in FREE if color[edges[v][40]]}
        y = {v for v in FREE if color[edges[v][41]]}
        xy = color[edges[40][41]]
        if (any(not 18 <= len(s)+xy <= 24 for s in (x, y))
                or len(x-y) > 17 or len(y-x) > 17):
            yield tuple(-v if color[v] else v for v in variables)


def _replay_rup(clauses, proof, nvars):
    # Adding C is sound if assuming all literals of C false gives a unit
    # propagation conflict. Keeping deleted clauses is sound for RUP.
    steps = 0
    with Solver(name="minisat22", bootstrap_with=clauses) as checker:
        for line in proof:
            fields = line.split()
            if not fields or fields[0] == "d":
                continue
            integers = tuple(map(int, fields))
            if integers[-1] != 0 or any(not 0 < abs(v) <= nvars for v in integers[:-1]):
                raise RuntimeError(f"malformed proof line: {line!r}")
            clause = integers[:-1]
            if checker.propagate(assumptions=[-v for v in clause])[0]:
                raise RuntimeError(f"RUP failed at addition {steps + 1}: {clause}")
            steps += 1
            if not clause:
                return steps
            checker.add_clause(clause)
        # A trace may omit the empty clause after a direct unit conflict.
        if not checker.propagate()[0]:
            return steps
    raise RuntimeError("RUP replay did not establish an empty clause")


def verify(t: str, reps: Iterable[int]) -> tuple[Result, ...]:
    """Return one replay-checked UNSAT result per character, or raise on failure.

    Each element of reps is a six-byte little-endian 48-bit integer. For each
    block in X_BLOCKS, its eight bits indicate red edges from the identity in
    the first listed orbit to elements 0 through 7 in the second. The pair
    action is translation by the character, including the trivial character.
    """
    if t not in GROUPS:
        raise ValueError(f"unknown group {t!r}")
    reps = tuple(reps)
    if not reps or any(type(rep) is not int or not 0 <= rep < 1 << 48 for rep in reps):
        raise ValueError("expected a nonempty list of 48-bit integer representatives")

    table = _multiplication(t)
    # Free-edge orbits are numbered first, so this part is the same for every chi.
    free_edges, _ = _edge_variables(table, (0,) * 8)
    base = sorted(_clique_clauses(free_edges, with_pair=False))
    results = []
    for chi in _characters(table):
        edges, edge_count = _edge_variables(table, chi)
        selectors = _representative_clauses(edges, edge_count, reps)
        clauses = base + sorted(_clique_clauses(edges, with_pair=True)) + selectors + list(_pair_restrictions(edges))
        with Solver(name="glucose4", bootstrap_with=clauses, with_proof=True) as solver:
            if solver.solve() is not False:
                raise RuntimeError(f"{t}, character {chi}: expected UNSAT")
            proof = solver.get_proof()
        nvars = edge_count + len(reps)
        try:
            steps = _replay_rup(clauses, proof, nvars)
        except RuntimeError as error:
            raise RuntimeError(f"{t}, character {chi}: {error}") from error
        results.append(Result(chi, nvars, len(clauses), steps))
        del proof
    return tuple(results)
