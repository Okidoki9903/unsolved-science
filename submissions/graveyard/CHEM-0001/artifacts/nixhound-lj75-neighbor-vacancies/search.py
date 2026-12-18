"""Generate and quench 75-atom seeds. Requires Python 3.10+ and a C99 compiler."""
import argparse
import concurrent.futures
import csv
import ctypes
from collections import Counter
import itertools
import json
import math
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
ROWS = 75
Vector = ctypes.c_double * (3 * ROWS)


def points(inputs, label):
    return [tuple(map(float, s.split())) for s in (inputs / f'{label}.txt').read_text().splitlines() if s.strip()]


def vacancies(inputs, label, removed):
    parent = points(inputs, label)
    for indices in itertools.combinations(range(len(parent)), removed):
        yield f'LJ{label}_vacancy', '-'.join(str(i + 1) for i in indices), [p for i, p in enumerate(parent) if i not in indices]


def adatoms(inputs):
    parent = points(inputs, 74)
    # From infinity, find the first contact with a radius-1.10 sphere about an atom.
    # This includes edge and vertex sites as well as terraces.
    samples, radius = 800, 1.10
    for i in range(samples):
        z = 1 - 2 * (i + 0.5) / samples
        phi = i * math.pi * (3 - math.sqrt(5))
        xy = math.sqrt(1 - z*z)
        u = (xy * math.cos(phi), xy * math.sin(phi), z)
        exits = []
        for p in parent:
            along = sum(x*y for x,y in zip(u,p))
            radicand = radius**2 - sum(x*x for x in p) + along**2
            if radicand >= 0:
                exits.append(along + math.sqrt(radicand))
        r = max(exits)
        yield 'LJ74_adatom', str(i), parent + [tuple(r*x for x in u)]


def close_packed():
    # Build six triangular layers, sampling all 16 continuations of AB.
    # Crop the 75 closest sites to each of 12 trial center offsets.
    spacing = 1.10
    for choices in itertools.product((1, -1), repeat=4):
        stack = [0, 1]
        for c in choices:
            stack.append((stack[-1] + c) % 3)
        label = ''.join('ABC'[k] for k in stack)
        lattice = []
        for layer, s in enumerate(stack):
            for i,j in itertools.product(range(-5, 6), repeat=2):
                lattice.append((i+j/2+s/2, math.sqrt(3)*(j/2+s/6), math.sqrt(2/3)*(layer-2.5)))
        for k, center in enumerate(itertools.product((0.07, 0.29, 0.47), (0.09, 0.31), (-0.12, 0.17))):
            selected = sorted(lattice, key=lambda p: sum((v-w)**2 for v,w in zip(p,center)))[:ROWS]
            yield 'close_packed', f'{label}-{k}', [tuple(spacing*v for v in p) for p in selected]


def load_relax(library):
    global quench
    quench = ctypes.CDLL(str(library)).relax
    quench.argtypes = [ctypes.POINTER(ctypes.c_double)] * 3
    quench.restype = ctypes.c_int


def run_trial(job):
    family, label, coords = job
    assert len(coords) == ROWS
    x = Vector(*itertools.chain.from_iterable(coords))
    energy, grad = ctypes.c_double(), ctypes.c_double()
    it = quench(x, ctypes.byref(energy), ctypes.byref(grad))
    return family, label, it, energy.value, grad.value, [list(x[i:i+3]) for i in range(0,len(x),3)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--inputs', type=Path, required=True, help='directory of CCD coordinate files')
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--workers', type=int, default=4)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    counts, levels, best = {}, {}, {}
    trials = itertools.chain(vacancies(args.inputs, 76, 1), vacancies(args.inputs, 77, 2), adatoms(args.inputs), close_packed())
    with tempfile.TemporaryDirectory() as tmp:
        library = Path(tmp)/'relax.so'
        subprocess.run(['cc','-O3','-std=c99','-shared','-fPIC',str(ROOT/'relax.c'),'-lm','-o',str(library)], check=True)
        load_relax(library)
        with concurrent.futures.ThreadPoolExecutor(args.workers) as pool, (args.out/'trials.csv').open('w',newline='') as f:
            writer = csv.writer(f)
            writer.writerow(('family','seed','iterations','energy','max_abs_gradient'))
            for fam, label, it, energy, grad, coords in pool.map(run_trial, trials):
                writer.writerow((fam,label,it,'%.12f'%energy,'%.4e'%grad))
                counts.setdefault(fam, Counter())['converged' if it >= 0 else 'unfinished'] += 1
                levels.setdefault(fam, set()).add(round(energy,5))
                groups = [fam]
                if energy > -397.492331 + 1e-5 and abs(energy - (-396.282249)) > 1e-5:
                    groups.append('other_energy')
                for group in groups:
                    if group not in best or energy < best[group]['energy']:
                        best[group] = dict(family=fam, seed=label, energy=energy, max_abs_gradient=grad, coordinates=coords)
        for label in ('75','75i'):
            fam, seed, it, energy, grad, coords = run_trial(('reference',label,points(args.inputs, label)))
            best['reference_'+label] = dict(family=fam,seed=seed,energy=energy,max_abs_gradient=grad,coordinates=coords)
    (args.out/'structures.json').write_text(json.dumps(best,indent=1)+'\n')
    summary = {k:{**v,'energy_levels_at_5_decimals':len(levels[k]),'best_seed':best[k]['seed'],'best_energy':best[k]['energy']} for k,v in counts.items()}
    (args.out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(json.dumps(summary,indent=2))


if __name__ == '__main__':
    main()
