"""Check the split-tree criterion against induced diamonds on original leaves."""

from functools import cache
from itertools import combinations, product


def pairs(items):
    return combinations(items, 2)


@cache
def connected_labels(size):
    """Enumerate labeled, connected, simple graphs on the given number of ports."""
    possible = tuple(pairs(range(size)))
    graphs = []
    for mask in range(1 << len(possible)):
        edges = frozenset(edge for i, edge in enumerate(possible) if mask & (1 << i))
        reached = {0}
        while True:
            grown = reached | {u for u, v in edges if v in reached} | {
                v for u, v in edges if u in reached
            }
            if grown == reached:
                break
            reached = grown
        if len(reached) == size:
            graphs.append(edges)
    return tuple(graphs)


@cache
def quartets(size):
    return tuple(tuple(pairs(group)) for group in combinations(range(size), 4))


def is_diamond_free(edge, size):
    return all(sum(edge(a, b) for a, b in quartet) != 5 for quartet in quartets(size))


class Fixture:
    """A path of label nodes, with extra incident edges ending at original leaves."""

    def __init__(self, degrees):
        internal = len(degrees)
        self.nodes = range(internal)
        ports = [
            [neighbor for neighbor in (node - 1, node + 1) if 0 <= neighbor < internal]
            for node in self.nodes
        ]
        self.leaf_parents = []
        for node, degree in enumerate(degrees):
            for _ in range(degree - len(ports[node])):
                ports[node].append(internal + len(self.leaf_parents))
                self.leaf_parents.append(node)
        self.port_index = [{other: i for i, other in enumerate(row)} for row in ports]
        self.degrees = degrees
        self.leaves = range(len(self.leaf_parents))
        self.recipes = {}
        for left, right in pairs(self.leaves):
            first = self.leaf_parents[left]
            last = self.leaf_parents[right]
            step = 1 if first <= last else -1
            route = [internal + left, *range(first, last + step, step), internal + right]
            self.recipes[left, right] = tuple(
                (node, self.edge_for_ports(node, before, after))
                for before, node, after in zip(route, route[1:], route[2:])
            )

    def edge_for_ports(self, node, before, after):
        a = self.port_index[node][before]
        b = self.port_index[node][after]
        return (a, b) if a < b else (b, a)

    def compare(self, labels):
        @cache
        def message(previous, node):
            if node >= len(self.nodes):
                return False, False
            neighbors = tuple(
                other for other in self.port_index[node]
                if other != previous and self.edge_for_ports(node, previous, other) in labels[node]
            )
            flags = tuple(message(node, other) for other in neighbors)
            cross_edges = tuple(
                self.edge_for_ports(node, left, right) in labels[node]
                for left, right in pairs(neighbors)
            )
            return (
                any(edge for edge, _ in flags) or any(cross_edges),
                any(nonedge for _, nonedge in flags) or not all(cross_edges),
            )

        computed = all(
            is_diamond_free(lambda a, b: (a, b) in label, size)
            for label, size in zip(labels, self.degrees)
        )
        for left in range(len(self.nodes) - 1):
            right = left + 1
            le, ln = message(right, left)
            re, rn = message(left, right)
            computed &= not ((le and rn) or (ln and re))

        actual_edges = {
            pair for pair, recipe in self.recipes.items()
            if all(edge in labels[node] for node, edge in recipe)
        }
        observed = is_diamond_free(lambda a, b: (a, b) in actual_edges, len(self.leaves))
        assert computed == observed, (self.degrees, labels, computed, observed)
        return observed


def main():
    total = diamond_free = 0
    choices = [(3,), (4,), (5,), *product((3, 4), repeat=2), *product((3, 4), repeat=3)]
    for degrees in choices:
        fixture = Fixture(degrees)
        for labels in product(*(connected_labels(size) for size in degrees)):
            diamond_free += fixture.compare(labels)
            total += 1
    assert 0 < diamond_free < total
    print(f"{total} labeled trees checked, including {diamond_free} diamond-free compositions.")


if __name__ == "__main__":
    main()
