"""Independent re-check of Counterexample 8 of Ekberg, ECRTS 2019 (doi:10.4230/LIPIcs.ECRTS.2019.14).

Task set (e, p): (8,19), (13,29), (9,151), (14,197), synchronous, implicit deadlines, preemptive
uniprocessor. Utilization 16390550/16390597 < 1, so EDF meets all deadlines. Claim checked: no
dual-priority configuration (any order of the 8 priorities, any integer phase change points
0 <= phi_i <= p_i) meets all deadlines.

Method (different from the configuration-by-configuration simulation of the paper): simulate with
undetermined priorities and phase change points and branch only when the next decision depends on
them. A node stores the simulation state, the transitive closure of the priority comparisons made
so far, and an interval for each phi_i. A branch ends at its first deadline miss.

Usage: python check_counterexample8.py            self-test, then phi_1 = 0 (under a minute)
       python check_counterexample8.py START STEP  phi_1 = START, START+STEP, ... <= 19
All 20 values of phi_1 take about 45 CPU minutes. Needs numpy and numba.
"""
import itertools
import random
import sys
from math import factorial, lcm, prod

import numpy as np
from numba import njit


@njit(cache=True)
def search(e, p, n, H, lo0, hi0, count):
    """count=0: stop at the first schedulable configuration, return (found, nodes, 0).
    count=1: return (schedulable, unschedulable, nodes) numbers of configurations."""
    m = 2 * n  # level 2i: task i in phase 1, level 2i+1: task i in phase 2
    SZ = 4000
    Sab = np.zeros((SZ, m), np.int64)  # Sab[s, l]: bitmask of levels with lower priority than l
    Slo = np.zeros((SZ, n), np.int64)
    Shi = np.zeros((SZ, n), np.int64)
    St = np.zeros(SZ, np.int64)
    Srem = np.zeros((SZ, n), np.int64)
    Slo[0] = lo0
    Shi[0] = hi0
    Srem[0] = e
    ab = np.zeros(m, np.int64)
    lo = np.zeros(n, np.int64)
    hi = np.zeros(n, np.int64)
    rem = np.zeros(n, np.int64)
    lev = np.zeros(n, np.int64)
    full = (1 << m) - 1
    ways = np.zeros(1 << m, np.int64)
    sp, nodes, good, bad = 1, 0, 0, 0
    while sp > 0:
        sp -= 1
        ab[:] = Sab[sp]
        lo[:] = Slo[sp]
        hi[:] = Shi[sp]
        rem[:] = Srem[sp]
        t = St[sp]
        nodes += 1
        outcome = 0  # 1 schedulable, 2 deadline miss, 3 branched
        while outcome == 0:
            if t >= H:
                outcome = 1
                break
            step = p[0]
            for i in range(n):
                step = min(step, p[i] - t % p[i])
            na, w = 0, -1
            for i in range(n):
                if rem[i] > 0:
                    na += 1
                    w = i
            if na > 1:
                br = -1
                for i in range(n):
                    if rem[i] > 0:
                        a = t % p[i]
                        if hi[i] <= a:
                            lev[i] = 2 * i + 1
                        elif lo[i] > a:
                            lev[i] = 2 * i
                        else:
                            br = i
                            break
                if br >= 0:  # phase undetermined: branch on phi_br <= age or > age
                    a = t % p[br]
                    Sab[sp] = ab
                    Slo[sp] = lo
                    Shi[sp] = hi
                    St[sp] = t
                    Srem[sp] = rem
                    Slo[sp, br] = a + 1
                    sp += 1
                    hi[br] = a
                    continue
                w, other = -1, -1
                for i in range(n):
                    if rem[i] > 0:
                        if w < 0:
                            w = i
                        elif (ab[lev[w]] >> lev[i]) & 1:
                            pass
                        elif (ab[lev[i]] >> lev[w]) & 1:
                            w = i
                        else:
                            other = i
                            break
                if other >= 0:  # comparison undetermined: branch on both orders
                    for k in range(2):
                        u = lev[w] if k == 0 else lev[other]
                        v = lev[other] if k == 0 else lev[w]
                        Slo[sp] = lo
                        Shi[sp] = hi
                        St[sp] = t
                        Srem[sp] = rem
                        down = ab[v] | (1 << v)
                        for q in range(m):
                            if q == u or (ab[q] >> u) & 1:
                                Sab[sp, q] = ab[q] | down
                            else:
                                Sab[sp, q] = ab[q]
                        sp += 1
                    outcome = 3
                    break
                for i in range(n):  # stop where a phase may change
                    if rem[i] > 0 and hi[i] > t % p[i]:
                        step = min(step, lo[i] - t % p[i])
            if w >= 0:
                step = min(step, rem[w])
                rem[w] -= step
            t += step
            for i in range(n):
                if t % p[i] == 0:
                    if rem[i] > 0:
                        outcome = 2
                    rem[i] = e[i]
        if outcome == 1 and count == 0:
            return 1, nodes, 0
        if outcome != 3 and count == 1:  # linear extensions times phase change points
            ways[:] = 0
            ways[0] = 1
            for s in range(full):
                if ways[s]:
                    for q in range(m):
                        if not (s >> q) & 1:
                            free = True
                            for u in range(m):
                                if (ab[u] >> q) & 1 and not (s >> u) & 1:
                                    free = False
                            if free:
                                ways[s | (1 << q)] += ways[s]
            c = ways[full]
            for i in range(n):
                c *= hi[i] - lo[i] + 1
            if outcome == 1:
                good += c
            else:
                bad += c
    if count == 1:
        return good, bad, nodes
    return 0, nodes, 0


def run(tasks, count=0, phi1=None):
    e = np.array([x for x, _ in tasks], np.int64)
    p = np.array([y for _, y in tasks], np.int64)
    lo, hi = np.zeros(len(tasks), np.int64), p.copy()
    if phi1 is not None:
        lo[0] = hi[0] = phi1
    return search(e, p, len(tasks), lcm(*[y for _, y in tasks]), lo, hi, count)


def brute(tasks):
    n, H, good = len(tasks), lcm(*[p for _, p in tasks]), 0
    for prio in itertools.permutations(range(2 * n)):
        for phi in itertools.product(*[range(p + 1) for _, p in tasks]):
            rem, ok = [0] * n, True
            for t in range(H):
                for i, (e, p) in enumerate(tasks):
                    if t % p == 0:
                        ok = ok and rem[i] == 0
                        rem[i] = e
                if not ok:
                    break
                act = [i for i in range(n) if rem[i]]
                if act:
                    rem[min(act, key=lambda i: prio[2 * i + (t % tasks[i][1] >= phi[i])])] -= 1
            good += ok and not any(rem)
    return good


def self_test(number=40, seed=5):
    """Counts of schedulable configurations agree with brute force, and nothing is left out."""
    rng, done = random.Random(seed), 0
    while done < number:
        n = rng.choice([2, 2, 2, 3])
        ps = [rng.randrange(2, 10 if n == 2 else 5) for _ in range(n)]
        tasks = [(rng.randrange(1, p + 1), p) for p in ps]
        if not 0.6 <= sum(e / p for e, p in tasks) <= 1.2 or lcm(*ps) > 24:
            continue
        good, bad, _ = run(tasks, count=1)
        assert good == brute(tasks), tasks
        assert good + bad == factorial(2 * n) * prod(p + 1 for p in ps), tasks
        done += 1
    print("self-test passed on", done, "task sets")


if __name__ == "__main__":
    CE8 = [(8, 19), (13, 29), (9, 151), (14, 197)]
    self_test()
    start, step = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (0, 20)
    for v in range(start, 20, step):
        found, nodes, _ = run(CE8, phi1=v)
        print("phi_1 =", v, "schedulable configuration found:", bool(found), "nodes:", nodes, flush=True)
        assert not found
