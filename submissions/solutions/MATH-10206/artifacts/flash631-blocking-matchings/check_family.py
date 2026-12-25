"""Verify the partitions and Alice's prescribed replies on three finite graphs."""

from functools import cache
from itertools import combinations


def make_graph(m):
    p, q, z = 2*m, 2*m+1, 2*m+2
    vertices = set(range(z+1))
    missing = {v: set() for v in vertices}
    edges = [(v, (v+1) % m) for v in range(m)]
    edges += [(v, m+v) for v in range(m)] + [(p, z), (z, q)]
    for u, v in edges:
        missing[u].add(v)
        missing[v].add(u)
    graph = {v: vertices - {v} - missing[v] for v in vertices}
    return graph, missing


def maximum_matchings(missing, vertices):
    @cache
    def count(left):
        if not left:
            return 0, 1
        v = min(left)
        rest = left - {v}
        size, ways = count(rest)
        for w in missing[v] & rest:
            previous, number = count(rest - {w})
            matched = previous + 1
            if matched > size:
                size, ways = matched, number
            elif matched == size:
                ways += number
        return size, ways
    return count(frozenset(vertices))


def verify(m):
    graph, missing = make_graph(m)
    k = m + 2
    p, q, z = 2*m, 2*m+1, 2*m+2
    assert all(w not in missing[v] for u in missing for v, w in combinations(missing[u], 2))
    assert min(map(len, graph.values())) == 2*m - 1
    assert maximum_matchings(missing, graph) == (m+1, 2)
    assert maximum_matchings(missing, set(graph)-{z}) == (m, 1)
    pairs = [(v, m+v) for v in range(m)] + [(p,q)]
    palette = set(range(k))
    replies = 0
    # Completed cycle pairs can be renamed in any order. The two endpoints of
    # the separate edge can also be exchanged without changing the graph.
    for mask in range(1 << len(pairs)):
        board = {z: 0}
        if mask >> m:
            board.update({p: 0, q: 1})
        for i, (v, w) in enumerate(pairs[:-1]):
            if mask & (1 << i):
                board[v] = board[w] = len(set(board.values()))
        used = set(board.values())
        for i, (v, w) in enumerate(pairs):
            if mask & (1 << i):
                continue
            for first, second in ((v,w),(w,v)):
                prohibited = {board[x] for x in graph[first] if x in board}
                for color in palette - prohibited:
                    after = board | {first: color}
                    if i < m:
                        assert color not in used
                        response = color
                    elif color == 0:
                        response = min(palette - used)
                    else:
                        response = 0
                    assert all(after[x] != response for x in graph[second] if x in after)
                    completed = after | {second: response}
                    assert len(set(completed.values())) == len(used)+1
                    replies += 1
    return replies


if __name__ == "__main__":
    for m in (5, 7, 9):
        print(f"m={m}: verified the partitions and {verify(m)} legal replies")
