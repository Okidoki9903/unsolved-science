"""CP-SAT model of an induced path in a subset of the hypercube Q_n."""
from ortools.sat.python import cp_model

from snake_check import check

DUMMY = -1  # extra node that closes the path into a circuit


def build_model(n, allowed):
    """Return (model, x, arc): x[v] says vertex v is used, arc[u, w] that w follows u."""
    m = cp_model.CpModel()
    x = {v: m.NewBoolVar(f"x{v}") for v in allowed}
    index = {v: i + 1 for i, v in enumerate(allowed)}
    index[DUMMY] = 0
    arc, circuit = {}, []
    for v in allowed:
        circuit.append((index[v], index[v], x[v].Not()))
        neighbours = [(v, v ^ (1 << b)) for b in range(n) if v ^ (1 << b) in x]
        for u, w in [(DUMMY, v), (v, DUMMY)] + neighbours:
            arc[u, w] = m.NewBoolVar(f"a{u}_{w}")
            circuit.append((index[u], index[w], arc[u, w]))
    m.AddCircuit(circuit)
    for v in allowed:
        for b in range(n):
            w = v ^ (1 << b)
            if v < w and w in x:  # induced: two used neighbours must be consecutive
                m.AddBoolOr([x[v].Not(), x[w].Not(), arc[v, w], arc[w, v]])
    return m, x, arc


def extract_path(solver, arc):
    successor = {u: w for (u, w), literal in arc.items() if solver.Value(literal)}
    path, v = [], successor[DUMMY]
    while v != DUMMY:
        path.append(v)
        v = successor[v]
    return path


def read_snake(filename):
    with open(filename) as f:
        n = int(f.readline())
        snake = [int(v) for v in f.readline().split()]
    assert check(n, snake) is None
    return n, snake
