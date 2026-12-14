#!/usr/bin/env python3
"""Exact parameterized decision algorithm, with expensive preprocessing.

Each parameter-sized compilation enumerates grammar production supports. It
then compiles their linear arithmetic into finite binary automata. This is
an existence-oriented implementation of the FPT proof.
"""
import argparse
from collections import Counter
from itertools import chain
import json

from binary_equations import BinaryEquations
from grammar_counts import connected_supports, rule_signature, symbols
from one_counter import FIRST, SECOND, SLACK, phase_automaton


SHIFT = "shift"


class EquationPlan:
    def __init__(self, data):
        self.data = tuple(data)
        self.witness_count = 0
        self.equations = []
        self.constraints = []

    def new_var(self):
        slot = self.witness_count
        self.witness_count += 1
        return slot

    def eq(self, witness_terms=(), data_terms=(), offset=0):
        self.equations.append((tuple(witness_terms), tuple(data_terms), offset))

    def machine(self):
        if self.constraints:
            raise ValueError("compile the parameter-only production supports first")
        witness, data, offset = [], [], []
        data_index = {symbol: i for i, symbol in enumerate(self.data)}
        for terms, inputs, c in self.equations:
            a = [0] * self.witness_count
            d = [0] * len(self.data)
            for var, weight in terms:
                a[var] += weight
            for name, weight in inputs:
                d[data_index[name]] += weight
            witness.append(a)
            data.append(d)
            offset.append(c)
        return BinaryEquations(witness, data, offset)

    def smt(self, data):
        values = dict(zip(self.data, data))

        def constant(x):
            return str(x) if x >= 0 else f"(- {-x})"

        text = ["(set-logic QF_LIA)"]
        for var in range(self.witness_count):
            text += [f"(declare-const x{var} Int)", f"(assert (>= x{var} 0))"]
        for terms, inputs, offset in self.equations:
            terms_text = [f"(* {constant(k)} x{i})" for i, k in terms]
            offset += sum(k * values[name] for name, k in inputs)
            terms_text.append(constant(offset))
            expression = "(+ " + " ".join(terms_text) + ")" if len(terms_text) > 1 else terms_text[0]
            text.append(f"(assert (= {expression} 0))")
        text.extend(f"(assert {constraint})" for constraint in self.constraints)
        return "\n".join(text)


def add_grammar(plan, support, observed):
    start, nonterminals, rules = support
    num_states = len(nonterminals)
    columns = [[] for _ in range(num_states + len(observed))]
    constants = [-int(key == start) for key in nonterminals] + [0]*len(observed)
    for rule in rules:
        witness = plan.new_var()
        coef = rule_signature(rule, nonterminals, observed)
        for i, coefficient in enumerate(coef):
            if coefficient:
                columns[i].append((witness, coefficient))
                constants[i] += coefficient
    for i in range(num_states):
        plan.eq(columns[i], offset=constants[i])
    return {
        key: (columns[num_states+i], constants[num_states+i]) for i, key in enumerate(observed)
    }


def add_grammar_with_ranks(plan, grammar, observed):
    """Use nonterminal ranks as existential certificates of support connectivity."""
    start, rules = grammar
    all_types, _ = symbols(rules)
    types = sorted(set(all_types) | {start})
    index = {key: i for i, key in enumerate(types)}
    columns = [[] for _ in range(len(types) + len(observed))]
    ranks = {key: plan.new_var() for key in types}
    used = {key: [] for key in types}
    parents = {key: [] for key in types}
    for rule in rules:
        lhs, rhs = rule
        variable = plan.new_var()
        used[lhs].append(f"(> x{variable} 0)")
        for is_terminal, name in rhs:
            if not is_terminal and name != lhs:
                parents[name].append(f"(and (> x{variable} 0) (< x{ranks[lhs]} x{ranks[name]}))")
        for i, coefficient in enumerate(rule_signature(rule, types, observed)):
            if coefficient:
                columns[i].append((variable, coefficient))
    for key, i in index.items():
        plan.eq(columns[i], offset=-int(key == start))
        if key == start or not used[key]:
            continue
        occurs = "(or " + " ".join(used[key]) + ")"
        has_parent = "(or " + " ".join(parents[key]) + ")" if parents[key] else "false"
        plan.constraints.append(f"(=> {occurs} {has_parent})")
    return {name: (columns[len(types)+i], 0) for i, name in enumerate(observed)}


def job_label(job):
    return "job:" + ",".join(map(str, job))


def transitions(jobs):
    result = {job_label((a,b,c)): ((a,b), (b-a,c-b)) for a,b,c in jobs}
    result[SHIFT] = ((0,1), (1,-1))
    return result


def plans_for_types(jobs, ranked=False):
    """Compile all disjuncts for this finite set of job types."""
    moves = transitions(jobs)
    labels = tuple(map(job_label, jobs))
    pmax = max(1, max(map(max, jobs)))
    h = (len(moves) + 1)*pmax
    def options(grammar):
        return (grammar,) if ranked else connected_supports(*grammar)

    add = add_grammar_with_ranks if ranked else add_grammar
    grammar_low = phase_automaton(moves, h, "low").grammar()
    inputs = (SLACK,) + labels
    for low_support in options(grammar_low):
        plan = EquationPlan(inputs)
        observed = add(plan, low_support, inputs)
        for name in inputs:
            terms, offset = observed[name]
            plan.eq(terms, [(name, -1)], offset)
        yield plan

    grammar_in = phase_automaton(moves, h, "enter-high").grammar()
    grammar_out = phase_automaton(moves, h, "leave-high").grammar()
    for entering_support in options(grammar_in):
        for leaving_support in chain((None,), options(grammar_out)):
            plan = EquationPlan(inputs)
            entering = add(plan, entering_support, inputs+(FIRST,SECOND))
            leaving = (add(plan, leaving_support, labels+(FIRST,SECOND))
                       if leaving_support is not None else {})
            src = [plan.new_var(), plan.new_var()]
            dest = [plan.new_var(), plan.new_var()]
            mids = {name: plan.new_var() for name in moves}

            slack, c = entering[SLACK]
            plan.eq(slack, [(SLACK, -1)], c)
            for label in labels:
                lhs, p = entering[label]
                rhs, q = leaving.get(label, ([], 0))
                plan.eq(lhs+rhs+[(mids[label], 1)], [(label, -1)], p+q)
            for i, coordinate in enumerate((FIRST,SECOND)):
                observed, n = entering[coordinate]
                plan.eq(observed+[(src[i], -1)], offset=n-h)
                if leaving_support is not None:
                    observed, n = leaving[coordinate]
                    plan.eq(observed+[(dest[i], -1)], offset=n-h)
                net = [(mids[label], delta[i]) for label, (_, delta) in moves.items() if delta[i]]
                plan.eq(net+[(src[i], 1), (dest[i], -1)])
            yield plan


def feasible(job_counts, bound, ranked=False):
    """Return whether a schedule meets bound for a Counter of nonnegative types."""
    if type(bound) is not int:
        raise ValueError("the makespan bound must be an integer")
    for job, count in job_counts.items():
        if (len(job) != 3 or any(type(t) is not int or t < 0 for t in job)
                or type(count) is not int or count < 0):
            raise ValueError("expected three nonnegative integer processing times and a count")
    if bound < 0:
        return False
    job_counts = +job_counts
    if not job_counts:
        return True
    slack = bound - sum(count*job[2] for job,count in job_counts.items())
    if slack < 0:
        return False
    jobs = tuple(sorted(job_counts))
    if len(jobs) == 1:
        a,b,c = jobs[0]
        # The same three-machine job repeated: filled pipeline and then one
        # bottleneck-cycle time for each additional repeat.
        return bound >= a+b+c+(job_counts[jobs[0]]-1)*max(a,b,c)
    data = (slack,) + tuple(job_counts[job] for job in jobs)
    if ranked:
        from exact_lia import satisfiable
        return any(satisfiable(plan.smt(data)) for plan in plans_for_types(jobs, ranked=True))
    return any(plan.machine().check(data) for plan in plans_for_types(jobs))


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("instance", help="JSON file with makespan and types fields")
    cli.add_argument("--z3", action="store_true", help="use Z3 and production ranks for practical replay")
    args = cli.parse_args()
    with open(args.instance, encoding="utf8") as source:
        instance = json.load(source)
    jobs = Counter()
    for a,b,c,quantity in instance["types"]:
        if type(quantity) is not int or quantity < 0:
            raise ValueError("processing multiplicities must be nonnegative integers")
        jobs[a,b,c] += quantity
    print("FEASIBLE" if feasible(jobs, instance["makespan"], ranked=args.z3) else "INFEASIBLE")


if __name__ == "__main__":
    main()
