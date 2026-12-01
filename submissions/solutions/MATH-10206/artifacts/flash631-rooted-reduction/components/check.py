"""Independent named-color controls for the even Bob-next decomposition."""

from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import combinations_with_replacement, product
import json
from pathlib import Path
from time import process_time

import networkx as nx

HERE = Path(__file__).resolve().parent


def adjacency(graph):
    return tuple(tuple(sorted(graph.neighbors(v))) for v in range(len(graph)))


@cache
def proper_boards(adj, k):
    edges = [(v, w) for v, neighbors in enumerate(adj) for w in neighbors if v < w]
    return tuple(board for board in product(range(-1, k), repeat=len(adj))
                 if all(board[v] < 0 or board[v] != board[w] for v, w in edges))


class NamedGame:
    """Literal moves, both named players, and no decomposition in the recurrence."""

    def __init__(self, adj, k, lists=None):
        self.adj = adj
        self.k = k
        self.lists = lists if lists is not None else (tuple(range(k)),) * len(adj)
        self.solve = cache(self.visit)

    def visit(self, board, alice):
        blank = [v for v, color in enumerate(board) if color < 0]
        if not blank:
            return True
        moves = []
        for v in blank:
            forbidden = {board[w] for w in self.adj[v]}
            legal = [c for c in self.lists[v] if c not in forbidden]
            if not legal:
                return False
            moves.append((v, legal))
        for v, legal in moves:
            for color in legal:
                child = board[:v] + (color,) + board[v + 1:]
                if self.solve(child, not alice) == alice:
                    return alice
        return not alice


def projection_games(adj, k):
    return NamedGame(adj, k), NamedGame(adj + ((),), k)


def union_adj(parts):
    out = []
    for part in parts:
        start = len(out)
        out.extend(tuple(v + start for v in neighbors) for neighbors in part)
    return tuple(out)


def tuple_cases(catalogue):
    small = [adj for adj in catalogue if len(adj) <= 4]
    for parts in combinations_with_replacement(small, 2):
        if sum(map(len, parts)) <= 7:
            yield parts, (1, 2, 3)
    for parts in combinations_with_replacement([adj for adj in small if len(adj) <= 3], 3):
        if sum(map(len, parts)) <= 7:
            yield parts, (1, 2, 3)
    for adj in catalogue:
        if len(adj) == 5:
            for mate in small:
                if len(mate) <= 2:
                    yield (adj, mate), (4,)


def check_unions(catalogue):
    inventory = Counter()
    evidence = sha256()
    for parts, palettes in tuple_cases(catalogue):
        full = union_adj(parts)
        for k in palettes:
            solver = NamedGame(full, k)
            projected = [projection_games(adj, k) for adj in parts]
            inventory[f"component_shapes_{len(parts)}_k{k}"] += 1
            for boards in product(*(proper_boards(adj, k) for adj in parts)):
                opens = [board.count(-1) for board in boards]
                if sum(opens) % 2:
                    continue
                position = sum(boards, ())
                observed = solver.solve(position, False)
                local = [games[count % 2].solve(board + (-1,) * (count % 2), False)
                         for count, board, games in zip(opens, boards, projected, strict=True)]
                assert observed == all(local), (parts, k, position, observed, local)
                inventory["proper_even_bob_positions"] += 1
                inventory["whole_alice_wins" if observed else "whole_bob_wins"] += 1
                inventory["positions_with_a_precolor"] += int(any(color >= 0 for color in position))
                if sum(count % 2 for count in opens) == 2:
                    inventory["two_odd_pieces"] += 1
                    inventory["two_odd_pieces_alice_wins" if observed else "two_odd_pieces_bob_wins"] += 1
                evidence.update(bytes(c + 1 for c in position) + bytes((int(observed),)))
            inventory["named_union_memo_states"] += solver.solve.cache_info().currsize
            solver.solve.cache_clear()
            for pair in projected:
                for game in pair:
                    game.solve.cache_clear()
    return dict(inventory), evidence.hexdigest()


def check_padding(catalogue):
    count = 0
    for adj in (g for g in catalogue if len(g) <= 4):
        for k in (1, 2, 3):
            solvers = [NamedGame(adj + ((),) * i, k) for i in range(4)]
            for board in proper_boards(adj, k):
                for alice in (False, True):
                    for parity in (0, 1):
                        before = solvers[parity].solve(board + (-1,) * parity, alice)
                        after = solvers[parity + 2].solve(board + (-1,) * (parity + 2), alice)
                        assert before == after, (adj, k, board, alice, parity)
                        count += 1
            for game in solvers:
                game.solve.cache_clear()
    return count


@cache
def local_with_lists(adj, lists, k):
    solver = NamedGame(adj, k, lists)
    result = solver.solve((-1,) * len(adj), False)
    solver.solve.cache_clear()
    return result


def check_colored_separators(graphs):
    inventory = Counter()
    for graph in graphs:
        adj = adjacency(graph)
        for k in (2, 3):
            whole = NamedGame(adj, k)
            for board in proper_boards(adj, k):
                open_vertices = [v for v, c in enumerate(board) if c < 0]
                if len(open_vertices) % 2 or not open_vertices or len(open_vertices) == len(board):
                    continue
                parts = [sorted(p) for p in nx.connected_components(graph.subgraph(open_vertices))]
                if len(parts) <= 1:
                    continue
                local = []
                for nodes in parts:
                    index = {v: i for i, v in enumerate(nodes)}
                    induced = tuple(tuple(index[w] for w in adj[v] if w in index) for v in nodes)
                    lists = tuple(tuple(c for c in range(k) if c not in {board[w] for w in adj[v]})
                                  for v in nodes)
                    if len(nodes) % 2:
                        induced += ((),)
                        lists += (tuple(range(k)),)
                    local.append(local_with_lists(induced, lists, k))
                winner = whole.solve(board, False)
                assert winner == all(local), (adj, k, board, local)
                inventory["proper_separator_positions"] += 1
                inventory["separator_alice_wins" if winner else "separator_bob_wins"] += 1
            whole.solve.cache_clear()
    return dict(inventory)


def main():
    start = process_time()
    graphs = [g for g in nx.graph_atlas_g() if 1 <= len(g) <= 5 and nx.is_connected(g)]
    catalogue = [adjacency(g) for g in graphs]
    unions, digest = check_unions(catalogue)
    checks = {"verified": True, "networkx": nx.__version__, "connected_atlas_graphs_through_five": len(catalogue),
              "union_cases": unions, "ordered_union_outcome_digest": digest,
              "two_extra_isolate_checks_both_starters": check_padding(catalogue),
              "colored_separator_cases": check_colored_separators(graphs),
              "source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
              "cpu_seconds": round(process_time() - start, 6)}
    (HERE / "checks.json").write_text(json.dumps(checks, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(checks, indent=2), flush=True)


if __name__ == "__main__":
    main()
