"""Check the cutoff coverage and construct literal labels at both midsection sizes."""

from collections import Counter
from itertools import combinations
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
helpers = runpy.run_path(str(HERE / "check.py"))
pairing, require = helpers["pairing"], helpers["require"]

# Local starting slots by increasing gap for the two defect-ten controls.
TAIL_STARTS = {
    77: (9, 11, 8, 10, 26, 29, 1, 37, 31, 27, 12, 24, 30, 28, 18, 16,
         7, 21, 25, 5, 13, 4, 15, 6, 2, 3, 14),
    80: (38, 10, 12, 15, 3, 14, 34, 32, 7, 1, 27, 22, 31, 33, 30, 26,
         13, 18, 16, 23, 5, 11, 4, 8, 6, 2, 19, 9),
}


def parameters(n):
    hooked = n % 4 >= 2
    s = {(False, 0): 4, (False, 2): 8, (True, 0): 1, (True, 2): 2}[hooked, n % 3]
    return (n-1-2*s)//3, s, hooked


def covered_analytically(n):
    if n % 3 == 1:
        return True
    r, s, hooked = parameters(n)
    return r >= (max(s+4, 2*s+2) if hooked else 2*s+4)


def pair_blocks(n):
    r, s, hooked = parameters(n)
    smaller = 2*r+1
    front_end = 2*smaller+2*s
    bulk = [(x, (3*r+2 if x <= r else 5*r+3)-x+2*s) for x in range(1, smaller+1)]
    if hooked:
        middle = [(1, 2)] if s == 1 else [(1, 4), (2, 3)]
    else:
        middle = pairing(2, s+1, set(range(1, 2*s+1)))
    front = bulk+[(smaller+p, smaller+q) for p, q in middle]
    if n in TAIL_STARTS:
        tail = [(front_end+p, front_end+p+d) for d, p in enumerate(TAIL_STARTS[n], s+2)]
    else:
        tail = pairing(s+2, r+2*s, set(range(front_end+1, 2*n-1)))
    bridge = (2*n-1, 2*n+int(hooked))
    all_pairs = [*front, *tail, bridge]
    slots = [p for row in all_pairs for p in row]
    require(sorted(slots) == [*range(1, 2*n), 2*n+int(hooked)], "Skolem slots")
    require(sorted(q-p for p, q in all_pairs) == list(range(1, n+1)), "Skolem gaps")
    return front, tail, bridge


def component_choices(front, n):
    r, s, hooked = parameters(n)
    owner = {p: i for i, row in enumerate(front) for p in row}
    neighbors = [set() for _ in front]
    complement = n+int(hooked)
    for p, i in owner.items():
        if (q := complement-p) in owner:
            neighbors[i].add(owner[q])
    remaining = set(range(len(front)))
    groups = []
    while remaining:
        stack = [remaining.pop()]
        group = set(stack)
        while stack:
            for j in neighbors[stack.pop()] & remaining:
                remaining.remove(j)
                group.add(j)
                stack.append(j)
        groups.append(group)
    residual = r-2*s+2-int(hooked)
    expected = [1]*(residual % 2)+[2]*(residual//2)
    if hooked:
        expected += [1]*r+[3]*s
    else:
        expected += [r+2]+[3]*(s-1)
    require(sorted(map(len, groups)) == sorted(expected), "component sizes")
    choices = {0: set()}
    for group in groups:
        choices.update({count+len(group): selected | group for count, selected in choices.items()})
    needed = set(range(len(front)+1)) if hooked else {0, *range(2, len(front)-1), len(front)}
    require(needed <= choices.keys(), "component subset-size coverage")
    return choices


def check_order(n):
    front, tail, bridge = pair_blocks(n)
    moves = component_choices(front, n)
    top = 3*n+int(n % 4 >= 2)
    minor = 3*n-1
    expected_edges = [*range(1, 3*n), top]
    extra = tail[0]
    predecessors = {p-1 for p in extra}
    other_tail = [row for row in tail[1:] if predecessors.isdisjoint(row)]
    checked = 0
    for c in range((n-1)//3+1):
        for b in range(c, (n-1-c)//2+1):
            a = n-1-b-c
            extra_big = b not in moves
            require(not extra_big or b == 1, "unexpected front subset-size gap")
            small = set((other_tail if extra_big else tail)[:c])
            require(len(small) == c, "insufficient tail petals")
            big = moves[b-int(extra_big)]
            blocks = [(0, n+bridge[0], n+bridge[1])]
            for i, (p, q) in enumerate(front):
                blocks.append((top, top-n-p, top-n-q) if i in big else (0, n+p, n+q))
            for p, q in tail:
                if (p, q) in small:
                    blocks.append((minor, minor-n-p, minor-n-q))
                elif extra_big and (p, q) == extra:
                    blocks.append((top, top-n-p, top-n-q))
                else:
                    blocks.append((0, n+p, n+q))
            require(blocks[0] == (0, minor, top), "bridge")
            hubs = set(blocks[0])
            labels = Counter(v for row in blocks for v in row)
            require(len(labels) == 2*n+1 and min(labels) == 0 and max(labels) == top, "vertex set")
            require([labels[0], labels[top], labels[minor]] == [a+1, b+1, c+1], "fan loads")
            require(all(len(hubs.intersection(row)) == 1 for row in blocks[1:]), "petal incidences")
            edges = sorted(abs(p-q) for row in blocks for p, q in combinations(row, 2))
            require(edges == expected_edges, "literal edge spectrum")
            checked += 1
    return checked


def main():
    data = json.loads((HERE.parent / "central-finite" / "central.json").read_bytes())
    finite = {row["n"] for row in data}
    required = [n for n in range(1, 77) if not covered_analytically(n)]
    require(set(required) <= finite, "missing finite order below the universal threshold")
    require(all(covered_analytically(n) for n in range(77, 89)), "gap in one residue class")
    # The parameters r increase by four when n increases by twelve.
    orders = sorted({
        min(n for n in range(1, 90) if n % 12 == residue and covered_analytically(n))
        for residue in range(12) if residue % 3 != 1
    } | {69, 77})
    total = 0
    for n in orders:
        count = check_order(n)
        total += count
        print(f"n={n}: {count} literal central label lists")
    print(f"PASS {total} midpoint label lists and cutoff inventory over the twelve residues")
    print(f"Finite orders needed: {required}")


if __name__ == "__main__":
    main()
