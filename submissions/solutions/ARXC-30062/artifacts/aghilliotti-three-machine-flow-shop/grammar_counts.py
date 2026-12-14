#!/usr/bin/env python3
"""Compile and check exact production-count witnesses of a finite grammar.

A rule is (left nonterminal, ordered right-hand side). The alphabet markers V
and T distinguish nonterminals and terminals. The solver uses exact bounded
carry automata from binary_equations.py.
"""
from collections import Counter, defaultdict, deque
from itertools import combinations

from binary_equations import BinaryEquations


def variable(name):
    return False, name


def terminal(name):
    return True, name


def symbols(rules):
    nonterminals = {lhs for lhs, _ in rules}
    terminals = set()
    for _, body in rules:
        for is_terminal, name in body:
            (terminals if is_terminal else nonterminals).add(name)
    return sorted(nonterminals), sorted(terminals)


def rhs_variables(body):
    return [name for is_terminal, name in body if not is_terminal]


def dependency_closure(start, rules):
    adjacency = defaultdict(list)
    for r, (lhs, body) in enumerate(rules):
        for child in rhs_variables(body):
            adjacency[lhs].append((child, r))
    path = {start: []}
    todo = deque([start])
    while todo:
        nonterminal = todo.popleft()
        for other, production in adjacency[nonterminal]:
            if other not in path:
                path[other] = path[nonterminal] + [(nonterminal, other, production)]
                todo.append(other)
    return path


def rule_signature(rule, nonterminals, terminals):
    lhs, rhs = rule
    counts = Counter(rhs)
    balance = [int(lhs == key) - counts[variable(key)] for key in nonterminals]
    output = [counts[terminal(key)] for key in terminals]
    return balance + output


def connected_supports(start, rules):
    """Enumerate nonempty production supports reachable from the start."""
    names, _ = symbols(rules)
    if start not in names:
        return
    for n in range(1, len(rules) + 1):
        for chosen in combinations(rules, n):
            reached = dependency_closure(start, chosen)
            if all(lhs in reached for lhs, _ in chosen):
                yield start, names, chosen


def support_systems(start, rules, terminal_names):
    """Enumerate fixed signed equation systems for the rule-count support."""
    for start, names, chosen in connected_supports(start, rules):
        coefficients = list(map(list, zip(*(rule_signature(r, names, terminal_names) for r in chosen))))
        data = [
            [-int(i == j) if i >= 0 else 0 for j in range(len(terminal_names))]
            for i in range(-len(names), len(terminal_names))
        ]
        # One use of each chosen rule is compulsory. Variables count additional uses.
        offset = [sum(row) for row in coefficients]
        offset[names.index(start)] -= 1
        yield coefficients, data, offset


def has_parikh_vector(start, rules, target, terminal_names=None):
    if terminal_names is None:
        _, terminal_names = symbols(rules)
    return any(BinaryEquations(*system).check(target)
               for system in support_systems(start, rules, terminal_names))


def reconstruct(start, rules, counts):
    """Construct a derivation tree from exact feasible production counts.

    Returns the terminal string, or None when the counts fail the constraints.
    The input witness size here is the expanded total count.
    """
    chosen = [rule for rule, count in zip(rules, counts) if count]
    paths = dependency_closure(start, chosen)
    if any(lhs not in paths for lhs, _ in chosen):
        return None

    nodes = [(None, (variable(start),))]
    exemplar = {}
    for index, (rule, count) in enumerate(zip(rules, counts)):
        if count:
            exemplar[index] = len(nodes)
            nodes.extend([rule] * count)
    chosen_indices = sorted(exemplar)
    child_slots = defaultdict(list)
    targets = defaultdict(list)
    for j, (lhs, rhs) in enumerate(nodes):
        if j:
            targets[lhs].append(j)
        for k, (is_terminal, name) in enumerate(rhs):
            if not is_terminal:
                child_slots[name].append((j, k))
    keys = child_slots.keys() | targets.keys()
    if any(len(child_slots[key]) != len(targets[key]) for key in keys):
        return None

    parent = {}
    child = {}
    for key in keys:
        for slot, node in zip(child_slots[key], targets[key]):
            parent[node] = slot
            child[slot] = node

    def roots():
        found = {0}
        todo = [0]
        while todo:
            j = todo.pop()
            for k, (is_terminal, _) in enumerate(nodes[j][1]):
                if not is_terminal:
                    target = child[j, k]
                    assert target not in found
                    found.add(target)
                    todo.append(target)
        return found

    def cycles():
        in_cycle = set()
        inspected = {0}
        for j in range(1, len(nodes)):
            if j in inspected:
                continue
            active = {}
            while j not in inspected and j not in active:
                active[j] = len(active)
                j = parent[j][0]
            if j in active:
                in_cycle.update(v for v, idx in active.items() if idx >= active[j])
            inspected.update(active)
        return in_cycle

    def exchange(u, v):
        assert nodes[u][0] == nodes[v][0]
        parent[u], parent[v] = parent[v], parent[u]
        child[parent[u]], child[parent[v]] = u, v

    while isolated := cycles():
        cycle_vertex = min(isolated)
        cycle_kind = nodes[cycle_vertex][0]
        for source, _, rule_idx in paths[cycle_kind]:
            current = roots()
            inside = next(j for j in current if nodes[j][0] == source)
            outside = exemplar[chosen_indices[rule_idx]]
            if outside in current:
                continue
            exchange(inside, outside)
            if outside in isolated:
                break
        else:
            if cycle_vertex not in roots():
                root_witness = next(j for j in roots() if nodes[j][0] == cycle_kind)
                exchange(root_witness, cycle_vertex)
        assert len(cycles()) < len(isolated)
    assert len(roots()) == len(nodes)
    word = []

    def emit(j):
        for k, (is_terminal, name) in enumerate(nodes[j][1]):
            if is_terminal:
                word.append(name)
            else:
                emit(child[j, k])

    emit(0)
    return word


def check():
    # Dyck grammar plus an intentionally disconnected production family.
    v, t = variable, terminal
    rules = (
        ("S", (v("A"),)),
        ("A", (t("a"), v("A"), t("b"), v("A"))),
        ("A", ()),
        ("X", (t("a"), v("X"))),
    )
    for a in range(8):
        for b in range(8):
            assert has_parikh_vector("S", rules, (a, b)) == (a == b)
    for n in range(10):
        counts = (1, n, n+1, 0)
        assert Counter(reconstruct("S", rules, counts)) == Counter({"a": n, "b": n})
    assert reconstruct("S", rules, (1, 2, 3, 1)) is None
    assert reconstruct("S", rules, (1, 2, 2, 0)) is None

    # The A->B node can be in an outside tree when the root initially uses A->a.
    tricky = (
        ("S", (v("A"),)),
        ("A", (t("a"),)),
        ("A", (v("B"),)),
        ("B", (v("B"), v("A"), t("b"))),
        ("B", (t("c"),)),
    )
    assert Counter(reconstruct("S", tricky, (1, 1, 1, 1, 1))) == {"a":1,"b":1,"c":1}
    print("Passed 64 exact grammar-vector decisions and 13 witness controls.")


if __name__ == "__main__":
    check()
