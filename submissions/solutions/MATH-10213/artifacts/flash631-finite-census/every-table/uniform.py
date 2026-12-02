"""Label a prescribed hub-rooted triangular cactus with the fixed table of order n."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import bank, check_table, inventory


SMALL = {
    1: ((1, 2),),
    2: ((3, 5), (1, 2)),
    3: ((1, 4), (5, 7), (2, 3)),
    4: ((1, 5), (3, 6), (2, 4), (7, 8)),
    5: ((1, 6), (3, 7), (5, 8), (2, 4), (9, 10)),
    6: ((1, 7), (3, 8), (2, 6), (10, 13), (9, 11), (4, 5)),
}


def fixed_table(n):
    if type(n) is not int or n < 1:
        raise ValueError("positive integer order required")
    if n in SMALL:
        return SMALL[n]
    return bank(n)


class Menus:
    """Generate candidates at the current parent without storing all incidences."""

    def __init__(self, rows, sparse_budget=None):
        self.rows = rows
        self.n = n = len(rows)
        e = (0, 1, 2, -1)[n % 4]
        self.m = m = (n - e) // 4
        self.hosts = range((m + 7)//8, 3*m//8 + 1)
        self.low, self.upper = m, 7*m//2
        if e == 2:
            self.late = range(2*m + 1, n)
        elif e == -1:
            self.late = range(2*m + 1, n - 1)
        else:
            self.late = range(2*m + 2, n - 1)
        self.early = range((3*m + 1)//2, 7*m//4 + 1)
        if sparse_budget is not None:
            if type(sparse_budget) is not int or sparse_budget < 1:
                raise ValueError("positive integer sparse budget required")
            t = 40*(sparse_budget+1)
            if m < 30*t:
                raise ValueError("sparse pattern requires m >= 30T")
            reference = fixed_table(n)
            indices = {row: i for i, row in enumerate(rows)}
            def remap(pool):
                try:
                    return tuple(indices[reference[i]] for i in pool)
                except KeyError as error:
                    raise ValueError("missing prescribed sparse row") from error
            self.hosts = remap(range(2*t, 4*t+1))
            self.early = remap(range(2*m-3*t, 2*m-2*t+1))
            self.late = remap(i for i in self.late
                              if any(abs(s-2*m) <= 17*t for s in reference[i]))
            self.low, self.upper = 2*m-12*t, 2*m+18*t
        self.left = {n + rows[i][0]: i for i in self.hosts}
        self.right = {n + rows[i][1]: i for i in self.hosts}
        self.by_slot = {s: j for j in self.late for s in rows[j]}

    def candidate(self, high, donor, host):
        h = high - self.n
        p, q = self.rows[donor]
        a, b = h - q, h - p
        gap = self.rows[host][1] - self.rows[host][0]
        if self.low <= a < b <= self.upper and gap not in (a, b):
            return (high, a, b), donor
        return None

    def at(self, parent):
        if parent > self.n:
            if parent in self.right:
                host, donors = self.right[parent], self.early
            else:
                host, donors = self.left[parent], self.late
            for j in donors:
                item = self.candidate(parent, j, host)
                if item is not None:
                    yield item
        else:
            for high, host in self.left.items():
                j = self.by_slot.get(high - self.n - parent)
                if j is not None:
                    item = self.candidate(high, j, host)
                    if item is not None:
                        yield item


def build(n, decorated, parents, *, sparse_budget=None, supplied_rows=None):
    """Root tips are 0..2r-1. Off-hub triangle j adds tips 2r+2j and 2r+2j+1."""
    if supplied_rows is None:
        rows = fixed_table(n)
    else:
        if sparse_budget is None or len(supplied_rows) != n:
            raise ValueError("supplied table needs matching order and sparse budget")
        rows = tuple(tuple(row) for row in supplied_rows)
        check_table(rows)
    parents = tuple(parents)
    k = len(parents)
    if sparse_budget is not None and k > sparse_budget:
        raise ValueError("too many off-hub triangles for sparse budget")
    r = decorated
    if type(r) is not int or not 0 <= r <= min(k, n-k):
        raise ValueError("invalid decorated vane count")
    if any(type(v) is not int or not 0 <= v < 2*(r+j) for j, v in enumerate(parents)):
        raise ValueError("each parent must already exist")
    if {v//2 for v in parents if v < 2*r} != set(range(r)):
        raise ValueError("each named vane must have a decorated tip")
    blocks = [(0, n+p, n+q) for p, q in rows]
    if not parents:
        return rows, blocks, (), ()
    menus = Menus(rows, sparse_budget)
    hosts = tuple(menus.hosts[:r])
    if len(hosts) != r:
        raise ValueError("too few paired roots")
    label = [n+s for i in hosts for s in rows[i]]
    occupied = set(label)
    protected = set(hosts)
    moves = []
    for parent_id in parents:
        v = label[parent_id]
        for triangle, donor in menus.at(v):
            high = triangle[0]
            new = tuple(x for x in triangle if x != v)
            if donor in protected or occupied.intersection(new):
                continue
            if high != v:
                host = menus.left[high]
                p, q = rows[host]
                if host in protected or q-p in occupied:
                    continue
                blocks[host] = (0, q-p, n+q)
                protected.add(host)
                occupied.add(q-p)
            protected.add(donor)
            blocks[donor] = triangle
            occupied.update(new)
            label.extend(new)
            moves.append(donor)
            break
        else:
            raise ValueError("no compatible candidate at this parent")
    return rows, blocks, hosts, tuple(moves)


def verify(rows, blocks, hosts, parents, moves):
    """Check literal row spectra and an injective isomorphism fixing all named tips."""
    n = len(rows)
    inventory(rows, blocks)
    if len(moves) != len(parents) or len(set(moves) | set(hosts)) != len(moves)+len(hosts):
        raise ValueError("incorrect donor or root inventory")
    if any(blocks[i] != (0, n+rows[i][0], n+rows[i][1]) for i in hosts):
        raise ValueError("paired root changed")
    label = [x for i in hosts for x in blocks[i][1:]]
    hubs = [block for block in blocks if 0 in block]
    occupied = {x for block in hubs for x in block}
    if len(hubs) != n-len(moves) or len(occupied) != 1+2*len(hubs):
        raise ValueError("incorrect hub incidence")
    for parent_id, row in zip(parents, moves, strict=True):
        parent = label[parent_id]
        tri = blocks[row]
        if set(tri) & occupied != {parent}:
            raise ValueError("incorrect off-hub incidence")
        new = [x for x in tri if x != parent]
        label.extend(new)
        occupied.update(new)
    return len(occupied)
