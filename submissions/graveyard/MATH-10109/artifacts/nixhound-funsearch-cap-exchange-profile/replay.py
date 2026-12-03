"""Standard-library reimplementation of the local exchange search in F_3^8."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product
from pathlib import Path
import json

HERE = Path(__file__).parent
N = 3**8


def encode(coords):
    return sum(value * 3**i for i, value in enumerate(coords))


def coordinates(p):
    return tuple(p // 3**i % 3 for i in range(8))


def funsearch_cap():
    # Romera-Paredes et al., Figure 4c and Supplement Figure E.23.
    supports = set("0123 0125 0127 0126 0137 0167 0367 0567 0157 1346 1456 0236 "
                   "2347 2457 0267 0256 1247 1246 1347 1467 1457 2346 2467 2456".split())
    zeroes = set("047 024 014 046 126 267 127 167".split())
    answer = []
    for p in range(N):
        x = coordinates(p)
        rho = sum(x[j] == x[8-j] for j in (1,2,3))
        nonzero = ''.join(str(i) for i in range(8) if x[i])
        zero = ''.join(str(i) for i in range(8) if not x[i])
        weight8 = len(nonzero) == 8 and rho >= 2
        weight4 = nonzero in supports and rho <= 1
        weight5 = (zero in zeroes and rho <= 1 and
                   x[1]*x[7] % 3 != 1 and x[2]*x[6] % 3 != 1)
        if weight8 or weight4 or weight5:
            answer.append(p)
    return answer


def chunk_third(x, y):
    return sum((-(x//f + y//f)) % 3 * f for f in (1,3,9,27))


CHUNK = [[chunk_third(x,y) for y in range(81)] for x in range(81)]


def third(x,y):
    return CHUNK[x % 81][y % 81] + 81*CHUNK[x//81][y//81]


def cap_check(points):
    return all(third(a,b) not in points for a,b in combinations(points,2))


def root_orbits(seed):
    # Discover coordinate permutations and sign changes preserving the cap.
    coords = {i: coordinates(i) for i in seed}
    shape = {tuple(j for j in range(8) if x[j]) for x in coords.values() if x.count(0)==4}
    perms = []
    for perm in permutations(range(8)):
        if any(tuple(sorted(perm[j] for j in support)) not in shape for support in shape):
            continue
        if all(sum(3**perm[i]*v for i,v in enumerate(x)) in seed for x in coords.values()):
            perms.append(perm)
    signs = [s for s in product((1,2),repeat=8)
             if all(encode(tuple(v*s[i] % 3 for i,v in enumerate(x))) in seed
                    for x in coords.values())]
    unseen = set(range(N))-seed
    roots = []
    while unseen:
        p = min(unseen)
        roots.append(p)
        x = coordinates(p)
        for perm in perms:
            for s in signs:
                unseen.discard(sum(3**perm[i]*(x[i]*s[i]%3) for i in range(8)))
    return roots


class CapSearch:
    def __init__(self, source):
        self.seed = set(source)
        self.position = {p:i for i,p in enumerate(source)}
        self.rows = [[] for _ in range(N)]
        for i,j in combinations(range(len(source)),2):
            self.rows[third(source[i],source[j])].append((1<<i)|(1<<j))
        self.endpoints = [sum(row) for row in self.rows]
        self.roots = root_orbits(self.seed)

    def forces(self, inserted):
        forced = 0
        for a,b in combinations(inserted,2):
            c = third(a,b)
            if c in inserted:
                return None
            if c in self.position:
                forced |= 1 << self.position[c]
        return forced

    def lower(self, inserted):
        used = self.forces(inserted)
        if used is None:
            return len(self.seed)+1
        count = used.bit_count()
        for x in inserted:
            for e in self.rows[x]:
                if not used & e:
                    count += 1
                    used |= e
        return count

    def admits(self, inserted, budget):
        forced = self.forces(inserted)
        if forced is None:
            return False
        edges = tuple(e for x in inserted for e in self.rows[x] if not e & forced)

        @lru_cache(None)
        def can_cover(edges, spare):
            if not edges:
                return spare >= 0
            if spare <= 0:
                return False
            degrees = Counter()
            for e in edges:
                x = e & -e
                degrees[x] += 1
                degrees[e ^ x] += 1
            for e in edges:
                x = e & -e
                y = e ^ x
                # A neighbor of a leaf can replace the leaf in a minimum cover.
                if degrees[x]==1 or degrees[y]==1:
                    take = y if degrees[x]==1 else x
                    return can_cover(tuple(g for g in edges if not g & take), spare-1)
            e = max(edges, key=lambda g: degrees[g & -g] + degrees[g ^ (g & -g)])
            x = e & -e
            return any(can_cover(tuple(g for g in edges if not g & v), spare-1)
                       for v in (x,e^x))

        return can_cover(edges,budget-forced.bit_count())

    def decision(self, k, budget):
        size = list(map(len,self.rows))
        pool = sorted((p for p in range(N) if p not in self.seed and size[p]<=budget),
                      key=lambda p:(size[p],p))
        roots = set(self.roots)
        smaller = {p:set() for p in pool}
        root_pool = {p:set() for p in pool if p in roots}
        for i,p in enumerate(pool):
            for q in pool[:i]:
                # Every shared endpoint can save at most one deletion.
                overlap = (self.endpoints[p] & self.endpoints[q]).bit_count()
                if size[p]+size[q]-overlap > budget:
                    continue
                smaller[p].add(q)
                if p in roots:
                    root_pool[p].add(q)
                if q in roots and size[p]==size[q]:
                    root_pool[q].add(p)

        def extend(chosen, available):
            if len(chosen)+len(available)<k or self.lower(chosen)>budget:
                return False
            if len(chosen)==k:
                return self.admits(chosen,budget)
            if len(chosen)>=2:
                available={q for q in available if self.lower(chosen+(q,))<=budget}
                if len(chosen)+len(available)<k:
                    return False
            return any(extend(chosen+(q,),available & smaller[q]) for q in available)

        return any(extend((p,),candidates) for p,candidates in root_pool.items())


if __name__ == '__main__':
    source = funsearch_cap()
    stored = list(map(int,(HERE/'seed-ids.txt').read_text().split()))
    if source != stored or len(source)!=512 or not cap_check(set(source)):
        raise ValueError('published cap identity or cap property failed')
    cert = json.loads((HERE/'certificate.json').read_text())
    search = CapSearch(source)
    for record in cert['witnesses']:
        k,d = len(record['insert']),len(record['delete'])
        add,remove = set(record['insert']),set(record['delete'])
        if (len(add)!=k or len(remove)!=d or add & search.seed or not remove<=search.seed
                or not cap_check((search.seed-remove)|add)):
            raise ValueError('invalid upper-bound witness')
        if search.decision(k,d-1):
            raise ValueError(f'false lower bound for {k} insertions')
        print(f'{k} insertions require exactly {d} deletions',flush=True)
    k,d=cert['excluded']
    if search.decision(k,d):
        raise ValueError('final exclusion failed')
    if not search.decision(3,12):
        raise ValueError('positive search control failed')
    print(f'{k} insertions are impossible with {d} deletions\nPASS')
