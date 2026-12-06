"""Check both overlap bounds from all grid shifts using only Python integers."""
import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path


PARENT_DIGEST = '5e14d4c358d8890c4eabf60c2979cc044ee31494ddd2f02e32cb87992f65dfbd'
PARENT_BOUND = Fraction(45863549657311634054951521347561961,
                        120422400000000000000000000000000000)


def load_parent(path):
    raw = path.read_bytes()
    if sha256(raw).hexdigest() != PARENT_DIGEST:
        raise ValueError('Parent file differs from the pinned source')
    record = json.loads(raw)
    values = record['values']
    if (record['N'], record['denominator'], len(values)) != (301056, 10**16, 301056):
        raise ValueError('Unexpected parent dimensions')
    return values, record['denominator']


def check_mass_and_range(values, denominator):
    if any(type(v) is not int or not 0 <= v <= denominator for v in values):
        raise ValueError('A cell height is outside the admissible range')
    if 2 * sum(values) != len(values) * denominator:
        raise ValueError('The integral of the step function differs from one')


def apply_edits(values, edits):
    result = values.copy()
    used = set()
    for index, delta in edits:
        if type(index) is not int or type(delta) is not int or not 0 <= index < len(values):
            raise ValueError('Invalid cell or integer correction')
        if index in used or delta == 0:
            raise ValueError('Repeated or unchanged cell')
        used.add(index)
        result[index] += delta
    return result


def correlations(values, denominator):
    n = len(values)
    # Every coefficient in the product is at most n * D², strictly below
    # the positional base. Thus no carry can alter any correlation sum.
    width = ((n * denominator**2).bit_length() + 7) // 8

    def pack(sequence):
        return int.from_bytes(b''.join(v.to_bytes(width, 'little') for v in sequence), 'little')

    product = pack(reversed(values)) * pack(denominator - v for v in values)
    digits = product.to_bytes(width * (2*n - 1), 'little')
    return [int.from_bytes(digits[i:i+width], 'little') for i in range(0, len(digits), width)]


def maximum(values, denominator):
    check_mass_and_range(values, denominator)
    n = len(values)
    scores = correlations(values, denominator)
    peak = max(scores)
    shifts = [i - (n - 1) for i, score in enumerate(scores) if score == peak]
    for shift in {*shifts, 1-n, 0, n-1}:
        direct = sum(values[i] * (denominator - values[i+shift])
                     for i in range(max(0, -shift), min(n, n-shift)))
        if direct != scores[n-1+shift]:
            raise ValueError('Independent signed-shift dot product disagrees')
    return Fraction(2 * peak, n * denominator**2), shifts, peak


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('parent', type=Path)
    parser.add_argument('edits', type=Path, nargs='?', default=Path(__file__).with_name('edits.json'))
    args = parser.parse_args()
    parent, denominator = load_parent(args.parent)
    certificate = json.loads(args.edits.read_text())
    if certificate['source_sha256'] != PARENT_DIGEST or len(certificate['changes']) != 350:
        raise ValueError('Incorrect certificate source or edit count')
    baseline, shifts, _ = maximum(parent, denominator)
    if baseline != PARENT_BOUND or shifts != [-55072]:
        raise ValueError('The independently computed parent bound differs')
    result = apply_edits(parent, certificate['changes'])
    bound, shifts, peak = maximum(result, denominator)
    if (bound != Fraction(certificate['expected_fraction']) or bound >= baseline
            or shifts != [certificate['expected_maximizing_shift']]
            or peak != certificate['expected_peak_integer']):
        raise ValueError('The reconstruction disagrees with the claimed improvement')
    print(f'Shifts checked per witness: {2*len(parent)-1}')
    print(f'Parent:   {baseline}')
    print(f'Improved: {bound} at signed shift {shifts[0]}')
    print(f'Exact decrease: {baseline - bound}')


if __name__ == '__main__':
    main()
