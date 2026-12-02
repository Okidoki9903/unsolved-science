"""Cross-check ordinary and batched minimax on deterministic controls."""

from functools import cache
from itertools import combinations
from random import Random
import subprocess
import sys


def masks_for(order, edges):
    masks = [0] * order
    for u, v in edges:
        masks[u] |= 1 << v
        masks[v] |= 1 << u
    return masks


def graph6(masks):
    bits = [bool(masks[v] & (1 << u)) for v in range(len(masks)) for u in range(v)]
    bits.extend([False] * ((-len(bits)) % 6))
    return chr(63 + len(masks)) + ''.join(
        chr(63 + sum(bit << (5 - j) for j, bit in enumerate(bits[i:i + 6])))
        for i in range(0, len(bits), 6)
    )


def named_game(masks, palette, start, alice):
    neighbors = [[u for u in range(len(masks)) if mask & (1 << u)] for mask in masks]

    @cache
    def wins(state, turn):
        moves = []
        for v, label in enumerate(state):
            if label:
                continue
            forbidden = {state[u] for u in neighbors[v]}
            allowed = range(1, palette + 1)
            choices = [(v, color) for color in allowed if color not in forbidden]
            if not choices:
                return False
            moves.extend(choices)
        if not moves:
            return True
        for v, color in moves:
            after = state[:v] + (color,) + state[v + 1:]
            if wins(after, not turn) == turn:
                return turn
        return not turn

    return wins(tuple(start), alice)


def position(palette, masks, start, alice):
    return ' '.join(map(str, [palette, len(masks), *masks, int(alice), *start]))


def execute(args, lines):
    return subprocess.run(
        args, input='\n'.join(lines) + '\n', capture_output=True, text=True, check=True,
    ).stdout.splitlines()


def check_named(ordinary):
    rng = Random(10206)
    rows, expected = [], []
    for _ in range(32):
        n = rng.randrange(4, 8)
        masks = masks_for(n, (pair for pair in combinations(range(n), 2) if rng.random() < 0.53))
        root = rng.randrange(n)
        for k in (3, 4):
            for alice in (True, False):
                start = [0] * n
                if not alice:
                    start[root] = 1
                rows.append(position(k, masks, start, alice))
                expected.append(str(int(named_game(masks, k, start, alice))))
    assert execute([ordinary, 'position'], rows) == expected
    print(f'Named-color minimax agreed on {len(rows)} positions.')


def check_rooted(ordinary, rooted, body):
    n = len(body)
    root = n
    order = 13
    start = [0] * order
    start[root] = 1
    rows = []
    for attached in range(1 << n):
        for v in range(n):
            if not attached & (1 << v):
                continue
            if any(
                not attached & (1 << u)
                and (body[u] & ~((1 << u) | (1 << v))) == (body[v] & ~((1 << u) | (1 << v)))
                for u in range(v)
            ):
                break
        else:
            masks = [mask | ((1 << root) if attached & (1 << v) else 0) for v, mask in enumerate(body)]
            masks.append(attached)
            masks.extend([0] * (order - len(masks)))
            rows.extend(position(k, masks, start, False) for k in (3, 4))
    outcomes = execute([ordinary, 'position'], rows)
    smaller = outcomes[::2]
    larger = outcomes[1::2]
    assert all(low != '1' or high == '1' for low, high in zip(smaller, larger, strict=True))
    summary = execute([rooted, '0', '1', str(n)], [graph6(body)])[-1].split()
    assert summary[:4] == ['end', '1', str(len(smaller)), str(smaller.count('1'))]
    print(f'Batched census agreed with separate expanded-graph minimax over {len(rows)} outcomes at body order {n}.')


def main():
    ordinary, rooted = sys.argv[1:]
    check_named(ordinary)
    bipartite_edges = [(v, (v + 1) % 8) for v in range(8)] + [(0, 8), (3, 9), (6, 10)]
    tree_edges = [(v, v + 1) for v in range(10)] + [(4, 11)]
    check_rooted(ordinary, rooted, masks_for(11, bipartite_edges))
    check_rooted(ordinary, rooted, masks_for(12, tree_edges))


if __name__ == '__main__':
    main()
