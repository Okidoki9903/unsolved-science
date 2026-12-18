from fractions import Fraction as F


def value(density, left, right):
    return sum(
        rate * max(F(0), min(right, F(k + 1)) - max(left, F(k)))
        for k, rate in enumerate(density)
    )


def cut_candidates(density, left, right, target):
    # A flat solution interval contributes its endpoints, which suffice for min and max.
    candidates = set()
    prefix = F(0)
    for k, rate in enumerate(density):
        lo, hi = max(left, F(k)), min(right, F(k + 1))
        if lo >= hi:
            continue
        if rate:
            cut = lo + (target - prefix) / rate
            if lo <= cut <= hi:
                candidates.add(cut)
        elif prefix == target:
            candidates.update((lo, hi))
        prefix += rate * (hi - lo)
    return sorted(candidates)


def even_paz(profile, agents, left, right, choose):
    if len(agents) == 1:
        return {agents[0]: (left, right)}
    group_size = len(agents) // 2
    fraction = F(group_size, len(agents))
    marks = {}
    for agent in agents:
        density = profile[agent]
        target = fraction * value(density, left, right)
        candidates = cut_candidates(density, left, right, target)
        marks[agent] = choose(agent, left, right, candidates)
    order = sorted(agents, key=lambda agent: (marks[agent], agent))
    cut = marks[order[group_size - 1]]
    pieces = even_paz(profile, order[:group_size], left, cut, choose)
    pieces.update(even_paz(profile, order[group_size:], cut, right, choose))
    return pieces


def shares(profile, choose):
    # Every whole-cake value in these fixtures is strictly positive.
    agents = sorted(profile)
    pieces = even_paz(profile, agents, F(0), F(8), choose)
    return tuple(
        value(profile[agent], *pieces[agent]) / value(profile[agent], F(0), F(8))
        for agent in agents
    )


def first(_agent, _left, _right, candidates):
    return candidates[0]


def last(_agent, _left, _right, candidates):
    return candidates[-1]


def possible_a_shares(profile):
    # A has three candidates at the first split and one or three at the second.
    def choose_indices(first_index, second_index):
        def choose(agent, left, right, candidates):
            if agent != 'A' or len(candidates) == 1:
                return candidates[0]
            index = first_index if (left, right) == (0, 8) else second_index
            return candidates[index]
        return choose

    return {
        shares(profile, choose_indices(i, j))[0]
        for i in range(3)
        for j in range(3)
    }


uniform = (1,) * 8
mixed = (4, -4, 1, 1, 1, 1, 1, 1)
original = {'A': mixed, 'B': uniform, 'C': uniform, 'D': uniform}
mirror = {**original, 'A': mixed[::-1]}
control = {**original, 'A': (4, 0, 1, 1, 1, 1, 1, 1)}
quarter = F(1, 4)
assert shares(original, first) == (F(1, 6), F(15, 32), quarter, quarter)
assert shares(original, last) == (F(1, 3), quarter, quarter, quarter)
assert shares(mirror, first) == (F(1, 3), quarter, quarter, quarter)
assert shares(mirror, last) == (0, quarter, quarter, quarter)
assert shares(control, first) == shares(control, last) == (F(3, 10), F(13, 32), quarter, quarter)
assert possible_a_shares(original) == {F(1, 6), F(1, 3)}
assert possible_a_shares(mirror) == {F(0), F(1, 6), F(1, 3)}

for profile, pieces in (
    (original, {'A': (0, 1), 'B': (1, 3), 'C': (3, 5), 'D': (5, 8)}),
    (mirror, {'A': (7, 8), 'B': (0, 2), 'C': (2, 4), 'D': (4, 7)}),
):
    ordered = sorted(pieces.values())
    assert ordered[0][0] == 0 and ordered[-1][1] == 8
    assert all(left < right for left, right in ordered)
    assert all(earlier[1] == later[0] for earlier, later in zip(ordered, ordered[1:]))
    for agent, (left, right) in pieces.items():
        density = profile[agent]
        assert 4 * value(density, F(left), F(right)) >= value(density, F(0), F(8))
