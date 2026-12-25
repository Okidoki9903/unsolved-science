"""Verify two palette reversals after legal prefixes in ordinary graph coloring."""

from functools import cache
from itertools import combinations


def graph(copies, left_size, colored):
    """Each copy has an isolate, a complete bipartite graph, and a trigger."""
    width = left_size + 4
    size = 3 + width * copies
    edges = list(combinations(range(3), 2))
    parts = []
    for i in range(copies):
        first = 3 + i * width
        left = tuple(range(first + 1, first + 1 + left_size))
        right = (left[-1] + 1, left[-1] + 2)
        trigger = right[-1] + 1
        edges.extend((2, v) for v in left + right)
        edges.extend((u, v) for u in left for v in right)
        edges.extend((v, trigger) for v in (0, 1) + left[1:] + right)
        parts.append((first, left, right, trigger))
    neighbors = [set() for _ in range(size)]
    for u, v in edges:
        assert 0 <= u < v < size and v not in neighbors[u]
        neighbors[u].add(v)
        neighbors[v].add(u)
    start = tuple(v if v in colored else -1 for v in range(size))
    return neighbors, start, parts


def options(neighbors, board, v, colors):
    return colors - {board[w] for w in neighbors[v]}


def moves(neighbors, board, colors):
    return [(v, options(neighbors, board, v, colors)) for v,c in enumerate(board) if c < 0]


def blocked(neighbors, board, colors):
    return any(not allowed for _, allowed in moves(neighbors, board, colors))


def play(neighbors, board, v, c, colors):
    assert board[v] == -1 and c in options(neighbors, board, v, colors)
    return board[:v] + (c,) + board[v+1:]


def check_prefix(neighbors, target, colors):
    board = (-1,) * len(target)
    for v, c in enumerate(target):
        if c >= 0:
            assert not blocked(neighbors, board, colors)
            board = play(neighbors, board, v, c, colors)
    assert board == target and not blocked(neighbors, board, colors)


def exact(neighbors, start, colors):
    """Minimax on literal boards, without color or graph symmetry reductions."""
    check_prefix(neighbors, start, colors)

    @cache
    def alice_wins(board):
        remaining = moves(neighbors, board, colors)
        if not remaining:
            return True
        if any(not allowed for _, allowed in remaining):
            return False
        alice = (len(board) - len(remaining)) % 2 == 0
        for v, allowed in remaining:
            for c in sorted(allowed):
                if alice_wins(play(neighbors, board, v, c, colors)) == alice:
                    return alice
        return not alice

    result = alice_wins(start)
    return result, alice_wins.cache_info().currsize


def lower_pairs(neighbors, start, parts):
    colors = {0, 1, 2}
    board = play(neighbors, start, 1, 1, colors)
    assert not blocked(neighbors, board, colors)
    for isolate, left, right, trigger in parts:
        assert not neighbors[isolate]
        assert options(neighbors, board, trigger, colors) == {2}
        neutral = play(neighbors, board, trigger, 2, colors)
        assert all(options(neighbors, neutral, v, colors) == {0,1} for v in left + right)
        assert len(left + right) % 2 == 0
        for side, other in ((left, right), (right, left)):
            for v in side:
                for c in (0, 1):
                    one = play(neighbors, board, v, c, colors)
                    two = play(neighbors, one, other[0], 1-c, colors)
                    assert all(options(neighbors, two, w, colors) == {c} for w in side if w != v)
                    assert all(options(neighbors, two, w, colors) == {1-c} for w in other[1:])


def upper_attack(neighbors, board, parts, colors):
    """Verify the local steps after Alice's first move from the prefix."""
    isolate, left, right, trigger = next(
        part for part in parts if all(board[v] < 0 for v in (*part[1], *part[2], part[0], part[3]))
    )
    assert sum(c < 0 for c in board) % 2 == 0
    d = board[2]
    x = min(colors - set(board[:3]))
    a, b = sorted(colors - {d,x})
    special = left[0]
    raised = play(neighbors, board, trigger, x, colors)
    outside = sum(c < 0 for c in raised) - len(left + right)
    assert outside > 0 and outside % 2 == 1
    for v in left + right:
        assert neighbors[v] <= set(left + right + (trigger, 2))
        assert options(neighbors, raised, v, colors) == ({a,b,x} if v == special else {a,b})
    replies = 0
    for special_played in (False, True):
        stage = play(neighbors, raised, special, x, colors) if special_played else raised
        for side, other in ((left,right),(right,left)):
            open_side = [v for v in side if stage[v] < 0]
            assert len(open_side) >= 2
            target = next(v for v in other if v != special)
            for v in open_side:
                reply = next(w for w in open_side if w != v)
                for c, opposite in ((a,b),(b,a)):
                    one = play(neighbors, stage, v, c, colors)
                    two = play(neighbors, one, reply, opposite, colors)
                    assert two[target] < 0 and not options(neighbors, two, target, colors)
                    replies += 1
    return replies


def upper_openings(neighbors, start, parts):
    colors = {0, 1, 2, 3}
    count = 0
    replies = 0
    for v, allowed in moves(neighbors, start, colors):
        for c in sorted(allowed):
            one = play(neighbors, start, v, c, colors)
            if not blocked(neighbors, one, colors):
                replies += upper_attack(neighbors, one, parts, colors)
            count += 1
    return count, replies


def main():
    neighbors, start, _ = graph(copies=1, left_size=3, colored=(0,1,2))
    low, states_low = exact(neighbors, start, {0,1,2})
    high, states_high = exact(neighbors, start, {0,1,2,3})
    assert low and not high
    print(f"10 vertices, Bob next: Alice wins at 3 ({states_low} boards), Bob wins at 4 ({states_high} boards)")

    neighbors, start, parts = graph(copies=2, left_size=4, colored=(0,2))
    for colors in ({0,1,2}, {0,1,2,3}):
        check_prefix(neighbors, start, colors)
    for isolate, left, right, trigger in parts:
        group = set(left + right + (isolate, trigger))
        assert all(neighbors[v] <= group | {0,1,2} for v in group)
    lower_pairs(neighbors, start, parts)
    count, replies = upper_openings(neighbors, start, parts)
    assert (count, replies) == (52, 1144)
    print(f"19 vertices, Alice next: checked the lower pairs, {count} openings, and {replies} upper blocking replies")


if __name__ == "__main__":
    main()
