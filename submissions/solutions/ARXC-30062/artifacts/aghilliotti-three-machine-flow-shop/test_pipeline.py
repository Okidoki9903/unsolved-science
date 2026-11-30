#!/usr/bin/env python3
"""Finite exact cross-checks of the implemented parameterized compiler."""

import argparse
from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random

from grammar_counts import reconstruct, terminal, variable
from one_counter import FIRST, SECOND, SLACK, phase_automaton
from three_machine_fpt import EquationPlan, feasible, plans_for_types, transitions
from verify import earliest_finish


def accepts(automaton, quotas, height_limit):
    labels = sorted(quotas)
    target = tuple(quotas[name] for name in labels)
    index = {name: i for i, name in enumerate(labels)}
    successors = defaultdict(list)
    for source, dest, op, letter in automaton.arcs:
        successors[source].append((dest, op, letter))
    initial = automaton.start, 0, (0,) * len(labels)
    todo = [initial]
    seen = set(todo)
    while todo:
        state, height, counts = todo.pop()
        if state == automaton.final and height == 0 and counts == target:
            return True
        for dest, op, letter in successors[state]:
            if op == "zero":
                if height:
                    continue
                updated = height
            else:
                updated = height + op
                if not 0 <= updated <= height_limit:
                    continue
            next_counts = counts
            if letter is not None:
                i = index.get(letter)
                if i is None or counts[i] == target[i]:
                    continue
                next_counts = counts[:i] + (counts[i]+1,) + counts[i+1:]
            point = dest, updated, next_counts
            if point not in seen:
                seen.add(point)
                todo.append(point)
    return False


def direct_phase(phase, start, end, moves, quotas, h):
    keys = sorted(quotas)
    remaining = [quotas[k] for k in keys]
    if phase == "leave-high":
        moves = {
            label: (tuple(a+d for a,d in zip(need, delta)), tuple(-d for d in delta))
            for label, (need, delta) in moves.items()
        }
    current_states = {(start, tuple(remaining))}
    for _ in range(sum(remaining)):
        following = set()
        for state, left in current_states:
            if min(state) >= h:
                continue
            for index, label in enumerate(keys):
                if left[index] == 0:
                    continue
                need, delta = moves[label]
                if any(v < a for v,a in zip(state,need)):
                    continue
                point = tuple(v+d for v,d in zip(state,delta))
                nleft = left[:index] + (left[index]-1,) + left[index+1:]
                following.add((point, nleft))
        current_states = following
    if phase == "low":
        return any(min(point) < h for point, _ in current_states)
    return (end, (0,)*len(keys)) in current_states


def test_strip_compiler():
    moves = transitions(((1,2,1),(2,1,2)))
    h = 3
    rand = Random(30062)
    tests = 0
    machines = {
        phase: phase_automaton(moves, h, phase)
        for phase in ("low", "enter-high", "leave-high")
    }
    for _ in range(100):
        phase = rand.choice(sorted(machines))
        additions = {key: rand.randrange(3) for key in moves}
        if phase == "leave-high":
            end = tuple(rand.randrange(h, h+3) for _ in range(2))
            # Reverse run length is at most six and changes each coordinate by at most one.
            starts = product(range(max(end)+sum(additions.values())+1), repeat=2)
            correct = any(direct_phase(phase, start, end, moves, additions, h)
                          for start in starts if min(start) < h)
            tallies = {FIRST:end[0], SECOND:end[1]}
        elif phase == "enter-high":
            start = (0,rand.randrange(9))
            end = tuple(rand.randrange(h, h+3) for _ in range(2))
            correct = direct_phase(phase, start, end, moves, additions, h)
            tallies = {SLACK:start[1], FIRST:end[0], SECOND:end[1]}
        else:
            start = (0,rand.randrange(9))
            correct = direct_phase(phase, start, None, moves, additions, h)
            tallies = {SLACK:start[1]}
        assert accepts(machines[phase], additions | tallies, 20) == correct
        tests += 1
    return tests


def test_production_witness():
    rand = Random(300627)
    types = ["S","A","B","C"]
    outputs = [terminal("0"), terminal("1")]
    cases = 0
    for _ in range(200):
        rules = []
        output = Counter()
        frontier = ["S"]
        depth_budget = rand.randrange(1,21)
        while frontier:
            left = frontier.pop()
            rhs = rand.choices(outputs, k=rand.randrange(3))
            output.update(c for _,c in rhs)
            if depth_budget:
                depth_budget -= 1
                children = rand.choices(types,k=rand.randrange(3))
                rhs.extend(map(variable,children))
                frontier.extend(children)
            rand.shuffle(rhs)
            rules.append((left,tuple(rhs)))
        counts = Counter(rules)
        order = list(counts)
        rand.shuffle(order)
        assert Counter(reconstruct("S", order, [counts[r] for r in order])) == output
        cases += 1
    return cases


def test_self_contained_eq():
    plan = EquationPlan(("even", "second"))
    x, y, z = (plan.new_var() for _ in range(3))
    plan.eq(((x, 2),), (("even", -1),))
    plan.eq(((x, 1), (y, 2), (z, 4)), (("second", -1),))
    machine = plan.machine()
    for a,b in product(range(12), repeat=2):
        assert machine.check((a,b)) == (a%2 == 0 and b >= a//2 and (b-a//2)%2 == 0)
    return 144


def check(mixed=False, extended=False):
    types = list(product(range(3), repeat=3))
    identical = 0
    for job in types:
        for repeats in range(1,9):
            optimum = earliest_finish([job]*repeats)
            assert feasible(Counter({job:repeats}), optimum)
            assert not feasible(Counter({job:repeats}), optimum-1)
            identical += 1
    print(f"Passed {test_strip_compiler()} strip-language controls, "
          f"{test_production_witness()} production-witness constructions, "
          f"{test_self_contained_eq()} complete equation-plan controls, and "
          f"{identical} identical-type threshold pairs.")
    if mixed or extended:
        from exact_lia import satisfiable

        instances = [
            [(1, 1, 0), (0, 1, 1)],
            [(0, 1, 1), (1, 1, 0), (1, 1, 0)],
            [(1, 2, 1), (2, 1, 2)],
            [(1, 2, 1), (1, 2, 1), (2, 1, 2)],
        ]
        if extended:
            rand = Random(3006211)
            positive_types = list(product((1,2), repeat=3))
            for _ in range(8):
                distinct = rand.sample(positive_types, 2)
                instances.append(rand.choices(distinct, k=3) + distinct)
        for jobs in instances:
            answer = min(map(earliest_finish, permutations(jobs)))
            counts = Counter(jobs)
            assert not feasible(counts, answer-1, ranked=True)
            assert feasible(counts, answer, ranked=True)
        counts = Counter(instances[0])
        types = tuple(sorted(counts))
        plans = list(plans_for_types(types, ranked=True))
        data = (25,) + tuple(counts[job] for job in types)
        assert len(plans) == 3
        assert all(satisfiable(plan.smt(data)) for plan in plans)
        print(f"Passed {len(instances)} mixed-type optimum pairs and all three decomposition branches.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--mixed", action="store_true", help="add exact mixed-type replay using libz3")
    parser.add_argument("--extended", action="store_true", help="add eight longer mixed instances using libz3")
    args = parser.parse_args()
    check(args.mixed, args.extended)
