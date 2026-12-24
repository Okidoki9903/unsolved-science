"""Summarise the logs in logs/."""
import json, glob, collections
def rows(pat): return [json.loads(l) for f in sorted(glob.glob(pat)) for l in open(f) if l.startswith('{')]
for name in ('exact256', 'exact128'):
    R = rows(f'logs/{name}.log')
    print(name, 'partitions', len(R), dict(collections.Counter((r['status'], r['best']) for r in R)))
T = rows('logs/tabu_*.log'); agg = collections.defaultdict(list)
for r in T: agg[(r['order'], 'record' if r['from_record'] else 'empty')].append(r['best'])
for k in sorted(agg): print('tabu order', k[0], 'start', k[1], 'runs', len(agg[k]), 'sizes', dict(sorted(collections.Counter(agg[k]).items())))
print('tabu outputs re-verified as caps:', all(r['verified_cap'] for r in T), len(T))
for r in rows('logs/singer.log'):
    if r.get('best', 0) > 1: print('singer d', r['d'], 'frobenius', r['frobenius'], 'orbits', r['usable_orbits'], r['status'], 'best', r['best'], 'bound', r['bound'])
