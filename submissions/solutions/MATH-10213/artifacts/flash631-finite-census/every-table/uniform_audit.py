"""Run with python -B uniform_audit.py. All checks use integer arithmetic."""
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from uniform import Menus, build, fixed_table, verify
from check import inventory, shape


PARENTS = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17,
           6, 6, 19, 32, 33, 34)


def require(condition, reason):
    if not condition:
        raise AssertionError(reason)


def expected(n, r, parents):
    hub_count = n-len(parents)
    tips = list(range(1, 2*r+1))
    blocks = [(0, 2*i+1, 2*i+2) for i in range(hub_count)]
    for j, v in enumerate(parents):
        a = 2*(hub_count+j)+1
        blocks.append((tips[v], a, a+1))
        tips.extend((a, a+1))
    return blocks


def example(n, parents, detailed=False):
    rows, blocks, hosts, moves = build(n, 3, parents)
    vertices = verify(rows, blocks, hosts, parents, moves)
    require(shape(blocks) == shape(expected(n, 3, parents)), "unordered rooted shape")
    literal = json.dumps(blocks, separators=(",", ":")).encode()
    record = dict(n=n, vertices=vertices, edges=3*n,
                  literal_sha256=sha256(literal).hexdigest())
    if detailed:
        record.update(hosts=hosts, donors=moves,
                      changed_rows=[[i, list(b)] for i, b in enumerate(blocks)
                                    if b != (0, n+rows[i][0], n+rows[i][1])])
        occupied = {x for block in blocks for x in block if 0 < x <= n}
        optional = [i for i, (p, q) in enumerate(rows)
                    if i not in hosts and blocks[i] == (0, n+p, n+q) and q-p not in occupied]
        require(len(optional) >= n-len(hosts)-3*len(parents), "optional row count")
        label_sets = set()
        for subset in range(16):
            altered = list(blocks)
            for t, i in enumerate(optional[:4]):
                if subset & (1 << t):
                    p, q = rows[i]
                    altered[i] = (0, q-p, n+q)
            verify(rows, altered, hosts, parents, moves)
            marks = frozenset(x for tri in altered for x in tri)
            require({i for i, (p, q) in enumerate(rows) if n+q not in marks} == set(moves),
                    "donor set cannot be recovered")
            label_sets.add(marks)
        require(len(label_sets) == 16, "optional subsets have repeated vertex-label sets")
        record.update(optional_rows=len(optional), checked_optional_subsets=len(label_sets))
    return record


def check_menus(n):
    rows = fixed_table(n)
    menu = Menus(rows)
    m = menu.m
    absent = len(set(range(1, 4*m+1)) - set(menu.by_slot))
    require(absent <= 6, "missing late slots")
    offsets = sorted({sum(rows[j])-4*m for j in menu.late})
    require(len(offsets) <= 2 and min(offsets) >= -1 and max(offsets) <= 4, "late sums")
    def degree(v):
        return sum(1 for item in menu.at(v))
    degrees = [min(degree(v) for v in marks)
               for marks in (menu.left, menu.right, range(m, 7*m//2+1))]
    require(16*min(degrees) >= m-160, "minimum degree")
    return dict(n=n, absent=absent, offsets=offsets, min_left_right_low=degrees)


def reject(fn, message):
    try:
        fn()
    except ValueError as e:
        require(message in str(e), str(e))
        return str(e)
    raise AssertionError(message)


def main():
    cases = [example(n, PARENTS, True) for n in range(1023, 1027)]
    near = [example(n, PARENTS) for n in range(25600, 25604)]
    smaller = {n: reject(lambda: build(n, 3, PARENTS), "no compatible")
               for m in (32, 48, 64, 96, 128) for n in range(4*m-1, 4*m+3)}
    rows, blocks, hosts, moves = build(1024, 3, PARENTS)
    corrupt = list(blocks)
    corrupt[moves[0]], corrupt[moves[1]] = corrupt[moves[1]], corrupt[moves[0]]
    controls = [
        reject(lambda: inventory(rows, corrupt), "row difference"),
        reject(lambda: verify(rows, blocks, hosts, (1,)+PARENTS[1:], moves),
               "off-hub incidence"),
        reject(lambda: build(1024, 3, (6,)+PARENTS[1:]), "already exist"),
        reject(lambda: build(1024, 2, (0, 1)), "each named vane"),
    ]
    for n in range(1, 17):
        rows, blocks, hosts, moves = build(n, 0, ())
        require(verify(rows, blocks, hosts, (), moves) == 2*n+1, "plain windmill")
    record = dict(parents=PARENTS, decorated_vanes=3, k=len(PARENTS),
                  examples=cases, at_or_above_bound=near, failed_smaller_orders=smaller,
                  controls=controls, plain_orders=list(range(1, 17)),
                  degree_checks=[check_menus(n) for n in range(1023, 1031)])
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
