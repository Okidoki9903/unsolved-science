"""Verify a full parent witness, optionally applying a sparse delta before all shifts.

c++ -O3 -std=c++17 overlap_ntt.cpp -o overlap_ntt
python3 verify_overlap.py parent.json [delta.json] [--binary ./overlap_ntt]
"""
from argparse import ArgumentParser
from decimal import Decimal, localcontext
from fractions import Fraction
import json
from pathlib import Path
import subprocess


def verify(parent_path, delta_path, binary):
    parent = json.loads(parent_path.read_text())
    n, denominator, values = parent['N'], parent['denominator'], parent['values']
    if type(n) is not int or type(denominator) is not int or len(values) != n:
        raise ValueError('Invalid parent dimensions')
    if not all(type(v) is int and 0 <= v <= denominator for v in values):
        raise ValueError('Invalid parent values')
    if 2 * sum(values) != n * denominator:
        raise ValueError('Unbalanced parent')
    if delta_path:
        changed = set()
        for index, correction in json.loads(delta_path.read_text())['changes']:
            if type(index) is not int or type(correction) is not int or not 0 <= index < n or index in changed:
                raise ValueError('Invalid or repeated delta index')
            changed.add(index)
            values[index] += correction
    if not all(0 <= v <= denominator for v in values) or 2 * sum(values) != n * denominator:
        raise ValueError('Reconstructed witness is not admissible')
    data = f'{n} {denominator}\n' + '\n'.join(map(str, values)) + '\n'
    result = subprocess.run([str(binary.resolve())], input=data, capture_output=True, text=True, check=True)
    peak, shift, ties, crt_product, shifts_checked = map(int, result.stdout.split())
    upper = Fraction(2*peak,n*denominator**2)
    with localcontext() as ctx:
        ctx.prec = 60
        display = str(Decimal(upper.numerator)/Decimal(upper.denominator))
    return {'N': n, 'D':denominator, 'maximum':str(peak), 'first_maximizing_shift':shift,
            'count_maximizing_shifts':ties, 'shifts_checked':shifts_checked,
            'crt_product':str(crt_product), 'U_numerator': str(upper.numerator),
            'U_denominator': str(upper.denominator), 'U_decimal':display}


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('parent', type=Path)
    parser.add_argument('delta', type=Path, nargs='?')
    parser.add_argument('--binary', type=Path, default=Path(__file__).with_name('overlap_ntt'))
    args=parser.parse_args()
    print(json.dumps(verify(args.parent,args.delta,args.binary),indent=2))
