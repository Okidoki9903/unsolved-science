"""Finite checks and illustrative values for weighted harmonic descent."""

from fractions import Fraction
from math import comb, fsum, log, sqrt
import json

import mpmath as mp


def exact_finite_checks():
    size = 24
    h = [Fraction()]
    for n in range(1, size + 1):
        h.append(h[-1] + Fraction(1, n))
    cases = 0
    # A basis of the full space of rewards through the chosen cutoff. At state
    # j+1 the reward is g[j]/H_j. The single nonzero g[j] below equals one.
    for target in range(1, size + 1):
        path = [Fraction()]
        for n in range(1, size + 1):
            path.append((int(n == target) + sum(path[i] / (n-i) for i in range(n))) / h[n])
            if n < target:
                continue
            # In B_{n,target}(x) the coefficient of x^k is this signed product.
            coefficients = [(k, (-1)**(k-target) * comb(n, target) * comb(n-target, k-target))
                            for k in range(target, n + 1)]
            integrated_true = sum(Fraction(a, 1) / h[k] for k, a in coefficients)
            integrated_reference = sum(Fraction(a, k) for k, a in coefficients)
            assert integrated_true == path[n]
            assert integrated_reference == Fraction(1, target)
            cases += 1

    probability_cases = 0
    for n in range(25):
        for p in (Fraction(0), Fraction(1, 7), Fraction(1, 2), Fraction(6, 7), Fraction(1)):
            inv = sum(comb(n, j) * p**j * (1-p)**(n-j) / ((j+1)*(j+2)) for j in range(n+1))
            tail = 1 - (1-p)**(n+2) - (n+2)*p*(1-p)**(n+1)
            assert (n+1)*(n+2)*p*p*inv == tail
            probability_cases += 1
    return cases, probability_cases


def path_totals(g, h):
    path = [0.0]
    for n in range(1, len(g)):
        path.append((g[n] + fsum(path[i] / (n-i) for i in range(n))) / h[n])
    return path


def numerical_checks():
    mp.mp.dps = 50
    c = 1 / mp.zeta(2)
    s1 = mp.findroot(lambda z: mp.digamma(z) - mp.digamma(1), (-0.8, -0.4))
    beta = 1 - s1
    residue = 1 / mp.polygamma(1, s1)
    positive = 1 / (mp.digamma(mp.mpf('1.5')) - mp.digamma(1)) - 2*c
    slow = mp.zeta(3) / mp.zeta(2)**2
    small_clade = residue * mp.gamma(beta) * (1/(2-beta) - mp.mpf('0.5'))
    sizes = (64, 256, 1024, 2048)
    h = [0.0]
    for j in range(1, max(sizes)+1):
        h.append(h[-1]+1/j)

    def inspect(weights, scale, limit):
        values = path_totals(weights, h)
        rows = {}
        for n in sizes:
            approx = float(c) * fsum(weights[j] / j for j in range(1, n+1))
            rows[str(n)] = round((values[n]-approx) / scale(n), 8)
        return {'normalized_difference': rows, 'theoretical_limit': float(mp.nstr(limit, 12))}

    index = range(1, len(h))
    power = [0.0] + [sqrt(j) for j in index]
    slow_weight = [0.0] + [log(j+2) for j in index]
    # Choose g_j so that g_j Gamma(j+beta)/Gamma(j+1) = 1/j exactly.
    critical = [0.0, float(1/mp.gamma(1+beta))]
    for j in range(1, len(h)-1):
        critical.append(critical[-1] * j / (j+float(beta)))
    fast = [0.0] + [1/((j+1)*(j+2)) for j in index]
    finite = {
        'g_j = sqrt(j), scale g_N': inspect(power, power.__getitem__, positive),
        'g_j = log(j+2), scale g_N': inspect(slow_weight, slow_weight.__getitem__, slow),
        'critical gamma weight, scale N^-beta H_N': inspect(
            critical, lambda n: n**(-float(beta))*h[n], residue),
        'g_j = 1/((j+1)(j+2)), scale N^-beta': inspect(
            fast, lambda n: n**(-float(beta)), small_clade),
    }

    # Compare the tagged-chain identity with the independent full binary-tree
    # root split, adding m^(3/2) at each internal root and recursing on both children.
    nmax = 128
    g = [0.0] + [h[j]*sqrt(j+1) for j in range(1,nmax)]
    tagged = path_totals(g, h)
    tree = [0.0, 0.0]
    for n in range(2, nmax+1):
        subtrees = fsum((tree[i]+tree[n-i])/(i*(n-i)) for i in range(1,n))
        tree.append(n**1.5 + n*subtrees/(2*h[n-1]))
        assert abs(tree[n]-n*tagged[n-1]) <= 1e-12*tree[n]
    return {'beta': float(mp.nstr(beta, 14)), 'subtree_p_1.5_coefficient': float(mp.nstr(positive+2*c, 14)),
            'whole_tree_checks': nmax-1, 'finite_examples': finite}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to execute every check.')
    impulses, probabilities = exact_finite_checks()
    report = {'exact_state_rewards': impulses, 'exact_inverse_moment_checks': probabilities,
              **numerical_checks()}
    print(json.dumps(report, indent=2))
