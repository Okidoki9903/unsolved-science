"""Independently audit the order-63 finite inequalities and integer factors."""

from argparse import ArgumentParser
from collections import Counter
from copy import deepcopy
from fractions import Fraction
from hashlib import sha256
import json
from math import lcm
from pathlib import Path
from random import Random

from flint import ctx, fmpz_mat

ctx.threads = 1
N, L, CAP = 63, 126, 24
FACTOR_UNIT, BUDGET, SHIFT = 2**33, 2**24, 42
INPUT = Path(__file__).resolve().parent.parent
if not (INPUT/'coefficients.json').is_file():
    INPUT /= 'verified'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def direct_counts(bits):
    return Counter(i-j for i, a in enumerate(bits) for j, b in enumerate(bits) if a == 1 and b == 0)


def check_upper(path):
    word = json.loads(path.read_bytes())['word']
    require(len(word) == L and word.count('1') == word.count('0') == N, 'unbalanced upper word')
    overlaps = direct_counts(list(map(int, word)))
    require(sum(overlaps.values()) == N*N and max(overlaps.values()) == CAP+1, 'upper word mismatch')
    return word


def positive(matrix):
    # A real symmetric K has only real eigenvalues. All coefficients of
    # det(t I + K) are strictly positive, so K has no eigenvalue <= 0.
    characteristic = list((-fmpz_mat(matrix)).charpoly())
    require(len(characteristic) == len(matrix)+1 and all(c > 0 for c in characteristic),
            'Gram matrix has a nonpositive characteristic coefficient')
    return len(characteristic)


def reconstruct(cert):
    weights, diag, mult = (cert[key] for key in ('weights', 'diagonal', 'multipliers'))
    lo, hi = map(Fraction, cert['interval'])
    require(len(weights) == 2*(L-1) and len(diag) == N+1 and len(mult) == 3, 'certificate dimensions')
    require(all(type(x) is int for x in weights+diag+mult) and all(x >= 0 for x in weights+mult)
            and sum(weights) > 0 and 0 <= lo < hi <= 1, 'invalid coefficient or interval')
    den = lcm(N*N, lo.denominator, hi.denominator)
    gram_scale = 2*den*den
    gram = [[0]*(L+1) for _ in range(L+1)]

    def product(left, right, coefficient):
        # Add 2 times the scaled quadratic polynomial coefficient * left * right.
        for i, a in left.items():
            for j, b in right.items():
                value = coefficient*a*b
                gram[i][j] += value
                gram[j][i] += value

    for i in range(L):
        for j in range(i+1, L):
            wp, wn = weights[2*(j-i-1):2*(j-i)]
            product({0: den, i+1: -den}, {0: den, j+1: den}, wp)
            product({0: den, i+1: den}, {0: den, j+1: -den}, wn)
    for coordinate in range(L+1):
        index = 0 if coordinate == 0 else 1+min(coordinate-1, L-coordinate)
        gram[coordinate][coordinate] -= gram_scale*diag[index]

    # On the balanced subspace h=sum(i*s_i)/n^2. This generates a different
    # unprojected matrix from the centered centroid, with the same restriction.
    a = {i+1: i*(den//(N*N)) for i in range(L)}
    a[0] = -int(lo*den)
    b = {i: -v for i, v in a.items()}
    b[0] = int(hi*den)
    product(a, b, -mult[0])
    product({0: den}, a, -mult[1])
    product({0: den}, b, -mult[2])

    # Even coordinates are mirror averages except the last, implied by balance.
    even = [{i+1: 1, L-i: 1, N: -1, N+1: -1} for i in range(N-1)]
    odd = [{0: 1}] + [{i+1: 1, L-i: -1} for i in range(N)]

    def entry(u, v):
        return sum(a*b*gram[i][j] for i, a in u.items() for j, b in v.items())

    require(not any(entry(u, v) for u in even for v in odd), 'reflection blocks couple')
    blocks = [[[entry(u, v) for v in basis] for u in basis] for basis in (even, odd)]
    lower4 = diag[0] + 2*sum(diag[1:])
    slack = sum(4*w*min(CAP, L-1-i//2) for i, w in enumerate(weights))-lower4
    return blocks, gram_scale, lower4, slack


def factors(data, cert, blocks, gram_scale, slack):
    weights = cert['weights']
    require(slack > 0 and BUDGET * (1 << SHIFT) == FACTOR_UNIT*FACTOR_UNIT, 'wrong normalization')
    _, hi = map(Fraction, cert['interval'])
    require({k: data[k] for k in ('n', 'cap', 'Q', 'qshift', 'moment')} ==
            dict(n=N, cap=CAP, Q=BUDGET, qshift=SHIFT, moment=(N*N*hi).__floor__()), 'wrong search metadata')

    def price(w):
        return (4*BUDGET*w)//slack

    for sign, key in enumerate(('pos', 'neg')):
        expected = [price(sum(weights[2*(d-1)+sign] for d in {h, L-h})) for h in range(1, N+1)]
        require(data[key] == expected, f'{key} signed path prices')
    expected = [price(p+q) for p, q in zip(weights[::2], weights[1::2])]
    require(data['lag'] == expected, 'common-deficit lag prices')
    require(all(0 <= value < 2**31 for key in ('pos', 'neg', 'lag') for value in data[key]),
            'price outside signed C# Int32')

    row_norms = []
    sizes = []
    for label, block in zip(('e', 'o'), blocks):
        form = data[label]
        size = len(block)
        require(len(form) == size and all(len(row) == size for row in form), 'factor size')
        require(all(type(x) is int and (i >= j or x == 0) for i, row in enumerate(form)
                    for j, x in enumerate(row)), 'factor is not integral lower triangular')
        row_norms.extend(sum(map(abs, row)) for row in form)
        residual = [[block[i][j]*FACTOR_UNIT**2 - gram_scale*slack*sum(a*b for a, b in zip(u, v))
                     for j, v in enumerate(zip(*form))] for i, u in enumerate(zip(*form))]
        sizes.append(positive(residual))
    maxnorm = max(row_norms)
    maxcharge = maxnorm*maxnorm >> SHIFT
    maxcost = len(row_norms)*maxcharge + N*sum(max(x, y) for x, y in zip(data['pos'], data['neg']))
    require(maxnorm < 2**63 and maxnorm*maxnorm < 2**127 and maxcost < 2**63,
            'factor evaluation can overflow C# arithmetic')
    return dict(characteristicTerms=sizes, maxRowL1=maxnorm, maxCharge=maxcharge, maxCostSafeBound=maxcost)


def literal_identity(cert, blocks, gram_scale, lower4, slack, data):
    lo, hi = map(Fraction, cert['interval'])
    weights, mult = cert['weights'], cert['multipliers']
    random = Random(63024)
    words = []
    for moment in (1, 3, 11, 39, 41, 63, 107, 123, 125):
        at = (L-1-moment)//2
        equal = random.sample([i for i in range(N) if i != at], N//2)
        word = [0]*L
        for i in equal:
            word[i] = word[L-1-i] = 1
        word[L-1-at] = 1
        words.extend((word, word[::-1]))
    for i in range(24):
        ones = set(random.sample(range(L), N))
        words.append([int(i in ones) for i in range(L)])

    for word in words:
        counts = direct_counts(word)
        h = Fraction(sum((2*i+1-L)*a for i, a in enumerate(word)), N*N)
        penalty = mult[0]*(h-lo)*(hi-h) + mult[1]*(h-lo) + mult[2]*(hi-h)
        directed = sum(w*counts[(i//2+1)*(-1 if i%2 else 1)] for i, w in enumerate(weights))
        expected = gram_scale*(4*directed-lower4-penalty)
        e = [word[i]+word[L-1-i]-1 for i in range(N-1)]
        o = [1]+[word[i]-word[L-1-i] for i in range(N)]
        actual = sum(sum(x*y*value for x, row in zip(v, block) for y, value in zip(v, row))
                     for v, block in zip((e, o), blocks))
        require(actual == expected, 'literal spin polynomial identity')
        if data is not None:
            squared = sum(sum(a*b for a, b in zip(row, v))**2
                          for v, key in zip((e, o), ('e','o')) for row in data[key])
            require(squared*slack*gram_scale <= actual*FACTOR_UNIT**2, 'literal squared-minorant sample')
    return len(words)


def reject_malformed(data, cert, blocks, scale, slack):
    cases = []
    for label in ('sign', 'lag', 'upper_triangle', 'oversize_factor', 'shift', 'moment'):
        bad = deepcopy(data)
        if label == 'sign':
            bad['pos'], bad['neg'] = bad['neg'], bad['pos']
        elif label == 'lag':
            bad['lag'][17] += 1
        elif label == 'upper_triangle':
            bad['o'][0][1] = 1
        elif label == 'oversize_factor':
            bad['e'][0][0] += 1 << 45
        elif label == 'shift':
            bad['qshift'] -= 1
        elif label == 'moment':
            bad['moment'] += 1
        try:
            factors(bad, cert, blocks, scale, slack)
        except ValueError:
            cases.append(label)
        else:
            raise ValueError(f'negative control passed: {label}')
    return cases


def audit(directory, controls):
    upper = check_upper(directory/'upper.json')
    certs = json.loads((directory/'coefficients.json').read_bytes())
    row = directory/'row-0.json'
    if not row.is_file():
        row = directory/'sphere.json'
    data = json.loads(row.read_bytes())
    require([tuple(map(Fraction, c['interval'])) for c in certs] == [(0, Fraction(1,100)), (Fraction(1,100), 1)],
            'moment intervals do not cover the required range')
    output = []
    for index, cert in enumerate(certs):
        blocks, scale, lower4, slack = reconstruct(cert)
        record = dict(interval=cert['interval'], lower=str(Fraction(lower4, 4*sum(cert['weights']))),
                      slack4=slack, characteristicTerms=[positive(b) for b in blocks])
        if index == 0:
            record['factors'] = factors(data, cert, blocks, scale, slack)
            if controls:
                record['negativeControls'] = reject_malformed(data, cert, blocks, scale, slack)
        else:
            require(slack < 0, 'high moment not excluded')
        if controls:
            record['literalPolynomialChecks'] = literal_identity(cert, blocks, scale, lower4, slack,
                                                                 data if index == 0 else None)
        output.append(record)
    sha = {name: sha256(path.read_bytes()).hexdigest() for name, path in
           (('coefficients.json', directory/'coefficients.json'), ('upper.json', directory/'upper.json'),
            ('sphere.json', row))}
    print(json.dumps(dict(order=N, cap=CAP, upper=CAP+1, directedPairs=N*N, witness=upper,
                          inputHashes=sha, intervals=output), separators=(',', ':')))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, default=INPUT)
    parser.add_argument('--controls', action='store_true')
    args = parser.parse_args()
    audit(args.input, args.controls)
