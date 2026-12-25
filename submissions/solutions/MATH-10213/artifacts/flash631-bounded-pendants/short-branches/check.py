"""Replay split and chain branches on the published windmill partitions."""
import argparse
import gzip
import json
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
NEIGHBOR = HERE.parent / 'mixed-windmills'
MIXED = run_path(str(NEIGHBOR / 'check.py'))
CAPS = (9, 12, 15, 18)


def need(value, message):
    if not value:
        raise ValueError(message)


def read(name):
    return json.loads((HERE / name).read_text(encoding='utf-8'))


def classify(rows, r):
    """Recover branches from incidences, without relying on stored group order."""
    need(len(rows) == 3 * r, ('triangle count', r))
    need(all(len(row) == len(set(row)) == 3 for row in rows), ('triangle vertices', r))
    blocks = list(map(set, rows))
    need(len(set().union(*blocks)) == 6 * r + 1, ('vertex count', r))
    adjacent = [set() for row in rows]
    for i, j in combinations(range(len(rows)), 2):
        shared = blocks[i] & blocks[j]
        need(len(shared) <= 1, ('triangles share an edge', r, i, j))
        if shared - {0}:
            adjacent[i].add(j)
            adjacent[j].add(i)
    roots = [i for i, block in enumerate(blocks) if 0 in block]
    need(len(roots) == r, ('hub branches', r))
    seen = set()
    chains = 0
    for root in roots:
        component, queue = {root}, [root]
        while queue:
            node = queue.pop()
            for child in adjacent[node] - component:
                component.add(child)
                queue.append(child)
        need(len(component) == 3 and not component & seen, ('branch size or overlap', r, root))
        need(sum(i in roots for i in component) == 1, ('extra hub in branch', r, root))
        degrees = sorted(len(adjacent[i]) for i in component)
        need(degrees == [1, 1, 2], ('branch is not a three-block path', r, root))
        middle = next(i for i in component if len(adjacent[i]) == 2)
        a, b = adjacent[middle]
        need((blocks[middle] & blocks[a]).isdisjoint(blocks[middle] & blocks[b]),
             ('branch joints coincide', r, root))
        chains += int(root != middle)
        seen.update(component)
    need(len(seen) == len(rows), ('unconnected triangle', r))
    return chains


def partition(rows):
    return sorted(tuple(sorted(abs(a-b) for a,b in combinations(row, 2))) for row in rows)


def literal(rows, r, chains, reference):
    need(classify(rows, r) == chains, ('wrong branch mix', r, chains))
    target = MIXED['target'](3*r)
    need(set().union(*map(set, rows)) <= target | {0}, ('label outside spectrum', r, chains))
    actual = partition(rows)
    need(actual == sorted(map(tuple, reference)), ('wrong triangle partition', r, chains))
    need(Counter(x for row in actual for x in row) == Counter(target), ('edge spectrum', r, chains))


def flat(packet, name, expected):
    groups = packet[name]
    need(len(groups) == expected and all(len(entry[1]) == 3 for entry in groups), ('group header', name))
    return [row for _, branch in groups for row in branch]


def symbolic(rows, r, chains, forms, reference):
    need(classify(rows, r) == chains, ('symbolic branch mix', r, chains))
    need(MIXED['symbolic'](rows, forms) == reference, ('symbolic triangle partition', r, chains))


def evaluate(rows, marks):
    return [tuple(marks[i] for i in row) for row in rows]


def main(pure):
    if not __debug__:
        raise RuntimeError('Run without -O to enable certificate checks')
    groups = json.loads((NEIGHBOR / 'groups.json').read_text(encoding='utf-8'))
    finite = json.loads(gzip.decompress((NEIGHBOR / 'finite/finite.json.gz').read_bytes()))
    bulk = read('bulk.json')
    pure_rows = {0:flat(bulk, '0,0,4,0,0', 4), 4:flat(bulk, '0,0,0,0,4', 4)}
    bulk_forms = MIXED['bulk_forms']()
    bulk_ref = MIXED['symbolic'](groups['bulk']['0,0'], bulk_forms)
    for count, rows in pure_rows.items():
        symbolic(rows, 4, count, bulk_forms, bulk_ref)
    small = read('completed-small.json')
    need(set(small) == set(map(str, range(1, 23))), 'small inventory')
    small_count = 0
    for r in range(1, 23):
        cases = {str(r):small[str(r)][str(r)]} if pure else small[str(r)]
        need(set(cases) == set(map(str, [r] if pure else range(r+1))), ('small profile inventory', r))
        for c, rows in cases.items():
            literal(rows, r, int(c), finite[str(3*r)]['triples'])
            small_count += 1
    caps = {}
    for t in CAPS:
        size = t // 3
        entry = groups['caps'][str(t)]
        forms = MIXED['cap_forms'](t, entry['g'])
        reference = MIXED['symbolic'](entry['profiles']['0,0'], forms)
        saved = read(f'combined-{t}.json')
        caps[t] = {str(size): saved[str(size)]} if pure else saved
        need(set(caps[t]) == set(map(str, [size] if pure else range(size+1))), ('cap profile inventory', t))
        for c, rows in caps[t].items():
            symbolic(rows, size, int(c), forms, reference)
    rulers = MIXED['RULERS']
    m = 6*len(rulers)
    need(sorted(y-x for ruler in rulers for x,y in combinations(ruler,2)) == list(range(3,m+3)), 'ruler differences')
    boundary_cases = 0
    for t in CAPS:
        r = 4*len(rulers) + t//3
        g = groups['caps'][str(t)]['g']
        K = 2*m+4+g
        all_marks = []
        for ruler in rulers:
            a,b,c = (y-x for x,y in zip(ruler,ruler[1:]))
            differences = (a,b,c,a+b,b+c,a+b+c)
            all_marks.append([0, *(j*K+sign*x for j,sign in MIXED['LAYERS'] for x in differences)])
        all_marks.append([0, *(q*m+b for q,b in MIXED['cap_forms'](t,g))])
        need(sorted(x for marks in all_marks for x in marks[1:]) == sorted(MIXED['target'](3*r)), ('boundary marks',r))
        baseline = [*groups['bulk']['0,0']]
        reference_rows = [tri for marks in all_marks[:-1] for tri in evaluate(baseline, marks)]
        reference_rows += evaluate(groups['caps'][str(t)]['profiles']['0,0'], all_marks[-1])
        reference = partition(reference_rows)
        for chains in ([r] if pure else range(r+1)):
            k = min(chains//4, len(rulers))
            cap_chains = chains-4*k
            need(cap_chains <= t//3, ('uncovered allocation',r,chains))
            selected = [pure_rows[4]]*k + [pure_rows[0]]*(len(rulers)-k)
            rows = [tri for group,marks in zip(selected,all_marks[:-1]) for tri in evaluate(group,marks)]
            rows += evaluate(caps[t][str(cap_chains)], all_marks[-1])
            literal(rows, r, chains, reference)
            boundary_cases += 1
    print(json.dumps({'mode':'pure' if pure else 'mixed', 'small_r':[1,22],
                      'small_cases':small_count, 'boundary_r':[23,24,25,26],
                      'boundary_cases':boundary_cases, 'caps':list(CAPS),
                      'symbolic_domain':'m >= 30'}, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--pure', action='store_true')
    main(parser.parse_args().pure)
