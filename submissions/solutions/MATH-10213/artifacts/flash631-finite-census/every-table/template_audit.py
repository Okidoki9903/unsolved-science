"""Exact mask and graph checks. Run with python -B template_audit.py."""
from hashlib import sha256
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))

from template import (build, check_langford, complete, extremal, parameters, shift,
                      translate, triple, verify)
from check import check_table, inventory, shape
from uniform_audit import expected, reject, require
from uniform import fixed_table


def fingerprint(rows):
    return sha256(json.dumps(sorted(rows), separators=(",", ":")).encode()).hexdigest()


def tiny(length, defect):
    """Return a perfect Langford witness by backtracking on its largest remaining gap."""
    def visit(gap, free):
        if gap < defect:
            return []
        for a in sorted(free):
            b = a+gap
            if b in free:
                branch = visit(gap-1, free-{a, b})
                if branch is not None:
                    return [(a, b)]+branch
        return None
    answer = visit(defect+length-1, set(range(1, 2*length+1)))
    if answer is None:
        raise ValueError("no tiny perfect table")
    check_langford(answer, defect)
    return answer


def hooked_34():
    # This local trade augments an ordinary 33-pair table into a hooked 34-pair table.
    ordinary = triple(extremal(6), 6, 557)
    extra = [(17, 67), (36, 55), (1, 28), (21, 69), (4, 49), (23, 66), (9, 47),
             (26, 61), (12, 44), (29, 58), (13, 41), (32, 57), (18, 38), (35, 52)]
    replaced_slots = {x for row in extra for x in row}
    out = [row for row in ordinary if replaced_slots.isdisjoint(row)]+extra
    check_langford(out, 17, True)
    return out


def score(seed, seed_blocks, hosts, moves, parents, target, offset):
    blocks, mapping = translate(seed, seed_blocks, target, offset)
    vertices = verify(target, blocks, [mapping[i] for i in hosts], parents, [mapping[i] for i in moves])
    require(shape(blocks) == shape(expected(len(target), len(hosts), parents)), "wrong unlabelled shape")
    return vertices


def small():
    seed = fixed_table(4)
    # One literal off-hub triangle shares the right tip of another row.
    n = len(seed)
    seed_blocks = [(0, n+p, n+q) for p, q in seed]
    owner, donor = 1, 2
    h = seed[owner][1]
    p, q = seed[donor]
    seed_blocks[donor] = (n+h, h-q, h-p)
    inventory(seed, seed_blocks)
    base = tiny(4, 2)
    records = []
    for final, tail in ((49, extremal(17)), (50, hooked_34())):
        for last in (False, True):
            tables = set()
            for mask in range(16):
                target, offset = complete(seed, base, mask, tail, final, seed_last=last)
                vertices = score(seed, seed_blocks, [owner], [donor], (1,), target, offset)
                tables.add(tuple(sorted(target)))
            require(len(tables) == 16, "mask collision after forgetting row order")
            records.append(dict(n=final, offset=offset, masks=16, distinct_tables=len(tables),
                                vertices=vertices, edges=3*final))
    return records, base


def large():
    parents = (0, 1, 2, 4)
    m = 5128
    seed, blocks, hosts, moves = build(m, 1, parents)
    d = (m+2)//3
    first = extremal(d)
    base = first+shift(extremal(d+len(first)), 2*len(first))
    t = len(base)
    r = m+3*t
    final = 3*r+1
    require(parameters(m, final) == (d, t, r), "incorrect maximal t")
    require(m >= 1024*(len(parents)+1), "seed below uniform threshold")
    tail = extremal(r+1)
    records = []
    seen = set()
    for name, mask, last in (("all lower swaps", 0, False),
                             ("alternating swaps", ((1 << t)-1)//3, False),
                             ("all upper swaps", (1 << t)-1, True)):
        target, offset = complete(seed, base, mask, tail, final, seed_last=last)
        vertices = score(seed, blocks, hosts, moves, parents, target, offset)
        digest = fingerprint(target)
        require(digest not in seen, "large witness repeated")
        seen.add(digest)
        records.append(dict(n=final, m=m, d=d, t=t, prefix=r, mask=name, offset=offset,
                            vertices=vertices, edges=3*final, sorted_table_sha256=digest))
    invalid = reject(lambda: translate(seed, blocks, target, 0), "translated seed row absent")
    return records, invalid


def main():
    small_cases, base = small()
    large_cases, invalid = large()
    negative = [invalid, reject(lambda: triple(base, 2, 16), "mask outside"),
                reject(lambda: parameters(4, 48), "too small")]
    for m in range(4, 125, 12):
        for n in range(9*m+13, 9*m+401):
            d, t, r = parameters(m, n)
            require(3*r+1 <= n < 3*(r+12)+1 and t % 4 == 0 and t >= 2*d-1
                    and 9*t > n-3*m-37, "parameter arithmetic")
    record = dict(small_base=base, small=small_cases, large=large_cases,
                  parameter_cases=11*388, negative_controls=negative,
                  hooked_terminal=hooked_34())
    print(json.dumps(record, indent=2))


if __name__ == "__main__":
    main()
