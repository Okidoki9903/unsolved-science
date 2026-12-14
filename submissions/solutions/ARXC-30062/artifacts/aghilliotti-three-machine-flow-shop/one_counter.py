#!/usr/bin/env python3
"""Construct strip automata and compile them to balanced-path grammars."""
from collections import defaultdict
from itertools import product

from grammar_counts import terminal, variable

# L tallies initial slack. U and V tally high endpoint coordinates.
SLACK, FIRST, SECOND = "input", "first-coordinate", "second-coordinate"


class CounterAutomaton:
    """A finite labeled control graph with one nonnegative counter."""

    def __init__(self):
        self.states = 0
        self.arcs = set()
        self.start = self.state()
        self.final = self.state()

    def state(self):
        number = self.states
        self.states += 1
        return number

    def arc(self, source, dest, op=0, symbol=None):
        assert op in [-1, 0, 1, "zero"]
        self.arcs.add((source, dest, op, symbol))

    def macro(self, source, dest, actions):
        actions = list(actions) or [(0, None)]
        for index, (op, symbol) in enumerate(actions):
            next_state = dest if index == len(actions)-1 else self.state()
            self.arc(source, next_state, op, symbol)
            source = next_state

    def change(self, source, dest, amount, symbol=None):
        sign = 1 if amount > 0 else -1
        actions = [(0, symbol)] + [(sign, None)] * abs(amount)
        self.macro(source, dest, actions)

    def reset(self, source, dest, previous, following, symbol=None):
        actions = [(0, symbol)] + [(-1, None)] * previous
        actions += [("zero", None)] + [(1, None)] * following
        self.macro(source, dest, actions)

    def grammar(self):
        """Balanced paths as CFG with a nonterminal per base sign and state pair."""
        flat = defaultdict(list)
        inc = defaultdict(list)
        dec = []
        for source, dest, op, name in self.arcs:
            word = () if name is None else (terminal(name),)
            if op == 1:
                inc[source].append((dest, word))
            elif op == -1:
                dec.append((source, dest, word))
            else:
                flat[source].append((dest, op, word))

        # Create only nonterminals reachable by grammar productions from the start.
        start = (False, self.start, self.final)
        stack = [start]
        seen = {start}
        rules = []
        while stack:
            root = stack.pop()
            positive, source, dest = root

            def add(body):
                rules.append((root, tuple(body)))
                for is_terminal, symbol in body:
                    if not is_terminal and symbol not in seen:
                        seen.add(symbol)
                        stack.append(symbol)

            if source == dest:
                add(())
            for following, op, word in flat[source]:
                if op == 0 or not positive:
                    add(word + (variable((positive, following, dest)),))
            for after_push, in_word in inc[source]:
                for before_pop, after_pop, out_word in dec:
                    add(in_word + (variable((True, after_push, before_pop)),) + out_word
                        + (variable((positive, after_pop, dest)),))
        return start, remove_useless_rules(list(dict.fromkeys(rules)), start)


def remove_useless_rules(rules, start):
    productive = set()
    while True:
        following = {
            lhs for lhs, rhs in rules
            if all(k or name in productive for k, name in rhs)
        }
        if following == productive:
            break
        productive = following
    useful = [
        (lhs, rhs) for lhs, rhs in rules
        if lhs in productive and all(k or name in productive for k, name in rhs)
    ]
    by_lhs = defaultdict(list)
    for lhs, rhs in useful:
        by_lhs[lhs].append(rhs)
    reachable = {start}
    stack = [start]
    while stack:
        for rhs in by_lhs[stack.pop()]:
            for is_terminal, name in rhs:
                if not is_terminal and name not in reachable:
                    reachable.add(name)
                    stack.append(name)
    return [(lhs, rhs) for lhs, rhs in useful if lhs in reachable]


def phase_automaton(moves, threshold, phase):
    """Construct one of the three strip phases.

    moves maps each type to (required coordinates, displacement).
    phase is low, enter-high, or leave-high. The last uses reversed moves.
    """
    if phase not in {"low", "enter-high", "leave-high"}:
        raise ValueError("unknown phase")
    if phase == "leave-high":
        moves = {
            name: (tuple(a+b for a,b in zip(need, delta)), tuple(-d for d in delta))
            for name, (need, delta) in moves.items()
        }

    h = threshold
    aut = CounterAutomaton()
    finite = {point: aut.state() for point in product(range(h), repeat=2)}
    large = {
        (side, value): aut.state()
        for side in (0, 1) for value in range(h)
    }
    exit_states = {}

    def outlet(side, other):
        tag = (side, other)
        if tag not in exit_states:
            exit_states[tag] = aut.state()
        return exit_states[tag]

    if phase == "leave-high":
        for state in finite.values():
            aut.arc(aut.start, state)
        init_stack = aut.state()
        aut.arc(aut.start, init_stack)
        aut.arc(init_stack, init_stack, 1)
        for state in large.values():
            aut.arc(init_stack, state)
    else:
        initial = aut.start
        for v in range(h):
            aut.arc(initial, finite[0, v])
            following = aut.state()
            aut.arc(initial, following, symbol=SLACK)
            initial = following
        aut.arc(initial, initial, 1, SLACK)
        aut.arc(initial, large[1, 0])

    def exact_destination(source, old_counter, point, name):
        u, v = point
        if u < h and v < h:
            aut.reset(source, finite[point], old_counter, 0, name)
        elif u >= h > v:
            aut.reset(source, large[0, v], old_counter, u-h, name)
        elif v >= h > u:
            aut.reset(source, large[1, u], old_counter, v-h, name)
        elif phase != "low":
            # Both absolute coordinates are known in this case. Keep u on the stack.
            aut.reset(source, outlet(0, v), old_counter, u-h, name)

    for point, source in finite.items():
        for name, (need, delta) in moves.items():
            if all(a >= b for a, b in zip(point, need)):
                after = tuple(x+d for x,d in zip(point, delta))
                exact_destination(source, 0, after, name)
    for (side, other), source in large.items():
        small = 1-side
        for name, (need, delta) in moves.items():
            assert h >= need[side]
            if other < need[small]:
                continue
            change_c = delta[side]
            changed_other = other + delta[small]
            if changed_other < h:
                aut.change(source, large[side, changed_other], change_c, name)
            elif phase != "low":
                aut.change(source, outlet(side, changed_other), change_c, name)
            # The changed large coordinate can become small only for these offsets.
            for before in range(max(0, -change_c)):
                point = (h + before + change_c, changed_other)
                if side == 1:
                    point = point[::-1]
                exact_destination(source, before, point, name)

    if phase == "low":
        drain = aut.state()
        aut.arc(drain, drain, -1)
        aut.arc(drain, aut.final, "zero")
        for state in finite.values():
            aut.arc(state, aut.final, "zero")
        for state in large.values():
            aut.arc(state, drain)
    else:
        names = (FIRST, SECOND)
        for (side, other), source in exit_states.items():
            drain = aut.state()
            finite_symbol = names[1-side]
            stack_symbol = names[side]
            aut.macro(source, drain, [(0, finite_symbol)]*other + [(0, stack_symbol)]*h)
            aut.arc(drain, drain, -1, stack_symbol)
            aut.arc(drain, aut.final, "zero")
    return aut


def check():
    from binary_equations import BinaryEquations
    from grammar_counts import support_systems

    aut = CounterAutomaton()
    middle = aut.state()
    aut.arc(aut.start, aut.start, 1, "a")
    aut.arc(aut.start, middle, "zero")
    # A proper change from the push phase to the pop phase can be taken at any height.
    aut.arc(aut.start, middle)
    aut.arc(middle, middle, -1, "b")
    aut.arc(middle, aut.final, "zero")
    start, grammar = aut.grammar()
    programs = [BinaryEquations(*system) for system in support_systems(start, grammar, ["a","b"])]
    for a in range(5):
        for b in range(5):
            assert any(program.check((a,b)) for program in programs) == (a == b)
    print("Passed 25 exact one-counter-to-grammar decisions.")


if __name__ == "__main__":
    check()
