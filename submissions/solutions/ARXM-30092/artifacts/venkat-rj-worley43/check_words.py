"""Replay the finite ingredients of the Problem 43 proof using downward covers."""
from collections import defaultdict


def lower_covers(word, colors):
    # A zero is a double. Positive letters are singleton colors.
    first = next((i for i, letter in enumerate(word) if letter), len(word))
    result = {
        word[:i] + (color,) + word[i + 1:]
        for i in range(first)
        for color in range(1, colors + 1)
    }
    if first < len(word):
        result.add(word[:first] + word[first + 1:])
    return result


def ranked_words(colors, depth):
    levels = [{()}]
    for rank in range(1, depth + 1):
        level = {(c,) + w for w in levels[-1] for c in range(1, colors + 1)}
        if rank >= 2:
            level.update((0,) + w for w in levels[-2])
        levels.append(level)
    return levels


def degree_bound(rank, colors):
    return colors * (rank // 2 + 1) + rank % 2


def check(colors, depth):
    levels = ranked_words(colors, depth + 1)
    up = defaultdict(set)
    down = {}
    # Encode principal ideals as bit sets. Edges come solely from downward moves.
    ideal = {}
    bit = {}
    by_length = [0] * (depth + 2)
    for rank, level in enumerate(levels):
        for w in sorted(level):
            bit[w] = 1 << len(bit)
            by_length[len(w)] |= bit[w]
            down[w] = lower_covers(w, colors)
            mask = bit[w]
            for v in down[w]:
                assert v in levels[rank - 1]
                up[v].add(w)
                mask |= ideal[v]
            ideal[w] = mask

    words = degree_tests = cofinal_tests = same_count_tests = profile_tests = 0
    for rank in range(depth + 1):
        level = levels[rank]
        assert max(len(up[w]) for w in level) == degree_bound(rank, colors)
        for w in level:
            words += 1
            h = next((i for i, letter in enumerate(w) if letter), len(w))
            assert len(up[w]) == colors * (h + 1) + (h < len(w))
            degree_tests += 1
            t = w.count(0)
            required = sum(by_length[:t + 1])
            assert ideal[w] & required == required
            cofinal_tests += required.bit_count()
            same = [v for v in down[w] if v.count(0) == t]
            assert len(same) == int(h < len(w))
            same_count_tests += 1

        for root_rank in range(rank + 1):
            for root in levels[root_rank]:
                if len(root) <= rank // 2:
                    # Reachability and degrees here are taken from the actual graph.
                    actual = max(len(up[w]) for w in level if ideal[w] & bit[root])
                    assert actual == degree_bound(rank, colors)
                    profile_tests += 1

    a, b, c = (1, 0, 0), (0, 1, 0), (0, 0, 1)
    for v in (a, b, c):
        assert (0, 0) in down[v] and v in down[(0, 0, 0)]
    for i in range(depth + 1):
        assert ideal[(1,) * i].bit_count() == i + 1
    return words, degree_tests, cofinal_tests, same_count_tests, profile_tests


if __name__ == "__main__":
    for r, depth in [(1, 12), (2, 8), (3, 7)]:
        counts = check(r, depth)
        print(f"r={r} through rank {depth}: words={counts[0]}, degrees={counts[1]}, "
              f"cofinal pairs={counts[2]}, same-double tests={counts[3]}, "
              f"rooted maximum tests={counts[4]}")
