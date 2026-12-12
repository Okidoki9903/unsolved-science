"""Enumerate designated roots with at most two nonneighbors and necessary local structure."""

from collections import Counter
from functools import cache
from itertools import permutations, product
from pathlib import Path
import argparse
import json
import subprocess

HERE = Path(__file__).resolve().parent


def normal(left, right, k):
    """Paired vertices come first. Only simultaneous permutations preserve their missing edges."""
    left, right = tuple(left), tuple(right)
    def orient(a, b):
        pairs = sorted(zip(a[:k], b[:k]))
        aa = tuple(x for x, y in pairs) + tuple(sorted(a[k:]))
        bb = tuple(y for x, y in pairs) + tuple(sorted(b[k:]))
        return (len(a), len(b), k, aa, bb)
    if not right or len(left) < len(right):
        return orient(left, right)
    if len(left) > len(right):
        return orient(right, left)
    return min(orient(left, right), orient(right, left))


def flip(piece):
    _, _, k, a, b = piece
    swap = (0, 2, 1, 3)
    return normal([swap[x] for x in a], [swap[y] for y in b], k)


@cache
def pieces(size, exterior):
    if size == 1:
        return tuple(normal([c], [], 0) for c in range(1 << exterior))
    result = set()
    for p in range(1, size//2 + 1):
        q = size-p
        for k in range(p+1):
            # Among K_{p,q} minus a matching, these and only these are disconnected.
            if (p == 1 and k) or (p == q == k == 2):
                continue
            contacts = [0]
            for start, length, opposite in ((0,p,q), (p,q,p)):
                for mask in range(1, 1 << length):
                    omitted = ((1 << length)-1) ^ mask
                    if opposite >= 2 and (omitted.bit_count() > 1 or omitted & ((1 << k)-1)):
                        continue
                    contacts.append(mask << start)
            for neighbors in product(contacts, repeat=exterior):
                colors = [sum(((mask >> v) & 1) << j for j, mask in enumerate(neighbors))
                          for v in range(size)]
                result.add(normal(colors[:p], colors[p:], k))
    return tuple(sorted(result))


def admissible(parts, exterior):
    # A vertex touching two nontrivial components needs the other exterior vertex
    # to cover each opposite side. Both vertices then have the same touched components.
    for j in range(exterior):
        touched = [(a,b) for _,q,_,a,b in parts if q and any(c >> j & 1 for c in a+b)]
        if len(touched) < 2:
            continue
        if exterior == 1:
            return False
        for a, b in touched:
            if not any(c >> j & 1 for c in a):
                a,b = b,a
            if not all(c == 1 << j for c in a) or not all(c == 1 << (1-j) for c in b):
                return False
    return True


def representatives(n, exterior):
    d = n-1-exterior
    options = [c for size in range(1,d+1) for c in pieces(size, exterior)]
    def visit(left, first, parts):
        if left == 0:
            if not admissible(parts, exterior):
                return
            key = tuple(sorted(parts))
            if exterior < 2 or key <= tuple(sorted(map(flip,key))):
                yield key
            return
        for i in range(first,len(options)):
            piece = options[i]
            size = piece[0]+piece[1]
            if size > left:
                break
            yield from visit(left-size, i, parts+(piece,))
    for parts in visit(d,0,()):
        for edge in range(2 if exterior == 2 else 1):
            yield exterior, edge, parts


def adjacency(n, rep):
    exterior, edge, parts = rep
    rows = [0]*n
    def link(i,j):
        rows[i] |= 1 << j
        rows[j] |= 1 << i
    if edge:
        link(1,2)
    first = 1+exterior
    for p,q,k,a,b in parts:
        for i,c in enumerate(a+b):
            link(0,first+i)
            for j in range(exterior):
                if c >> j & 1:
                    link(1+j,first+i)
        for i in range(p):
            for j in range(q):
                if i != j or i >= k:
                    link(first+i,first+p+j)
        first += p+q
    assert first == n
    return rows


def atlas_rep(g,r):
    """Read a labeled rooted graph back independently by finding connected components."""
    import networkx as nx
    neighbors = set(g[r])
    out = set(g) - neighbors - {r}
    if len(out) > 2:
        return None
    keys = []
    for ordering in permutations(out):
        def color(v):
            return sum(1 << i for i,z in enumerate(ordering) if g.has_edge(v,z))
        parts = []
        for group in nx.connected_components(g.subgraph(neighbors)):
            if len(group) == 1:
                parts.append(normal([color(next(iter(group)))],[],0))
                continue
            h = g.subgraph(group)
            if not nx.is_bipartite(h):
                return None
            x,y = nx.bipartite.sets(h)
            holes = [(v,w) for v in x for w in y if not h.has_edge(v,w)]
            l,rgt = [v for v,w in holes], [w for v,w in holes]
            if len(set(l)) != len(l) or len(set(rgt)) != len(rgt):
                return None
            for z in out:
                touched_x, touched_y = x & set(g[z]), y & set(g[z])
                if touched_x and touched_y:
                    return None
                for touched,side,other in ((touched_x,x,y),(touched_y,y,x)):
                    if touched and len(other) >= 2:
                        missing = side-touched
                        if len(missing)>1 or any(set(h[v]) != other for v in missing):
                            return None
            left = l + list(x-set(l))
            right = rgt + list(y-set(rgt))
            parts.append(normal(list(map(color,left)),list(map(color,right)),len(holes)))
        if not admissible(parts,len(out)):
            return None
        keys.append(tuple(sorted(parts)))
    edge = int(len(out) == 2 and g.has_edge(*out))
    return len(out),edge,min(keys)


def check_atlas():
    import networkx as nx
    from hashlib import sha256
    def brute_force(rows,palette,initial):
        neighbors = [tuple(i for i in range(len(rows)) if mask >> i & 1) for mask in rows]
        @cache
        def win(board):
            blanks = [v for v,x in enumerate(board) if x<0]
            if not blanks:
                return True
            alice = (len(rows)-len(blanks)) % 2 == 0
            move = False
            for v in blanks:
                for color in range(palette):
                    if all(board[w] != color for w in neighbors[v]):
                        move = True
                        if win(board[:v]+(color,)+board[v+1:]) == alice:
                            return alice
            return move and not alice
        return "ALICE" if win(initial) else "BOB"
    atlas = nx.graph_atlas_g()
    result = {}
    for n in range(1,8):
        expected = {}
        excluded = 0
        for g in atlas:
            if len(g) != n:
                continue
            rows = tuple(sum(1 << u for u in g[v]) for v in range(n))
            for r in g:
                if g.degree(r) < n-3:
                    continue
                board = tuple(0 if v==r else -1 for v in range(n))
                key = atlas_rep(g,r)
                low = brute_force(rows,3,initial=board)
                if key is None:
                    assert low == "BOB"
                    excluded += 1
                    continue
                if key not in expected:
                    high = brute_force(rows,4,initial=board) if low == "ALICE" else "NOT_RUN"
                    expected[key] = (low,high)
        generated = [rep for e in range(min(n,3)) for rep in representatives(n,e)]
        assert len(set(generated)) == len(generated) and set(generated) == set(expected)
        counts = Counter("/".join(pair) for pair in expected.values())
        digest = sha256()
        for rep in generated:
            row = ",".join(map(str,adjacency(n,rep)))
            answer = "/".join(expected[rep])
            digest.update(f"{row} {answer}\n".encode())
        assert run(n,True)["decision"]["sha256"] == digest.hexdigest()
        result[n] = dict(representatives=len(generated), excluded_labeled_roots=excluded,
                         outcomes=counts, named_solver_sha256=digest.hexdigest())
    return result


def run(n, solve):
    counts = {}
    worker = None
    if solve:
        worker = subprocess.Popen(["pwsh","-NoProfile","-File",str(HERE/"solve_dense.ps1")],
                                  stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True)
    try:
        for e in range(min(n,3)):
            counts[e] = 0
            for rep in representatives(n,e):
                counts[e] += 1
                if worker:
                    print(",".join(map(str,adjacency(n,rep))),file=worker.stdin)
        result = {"order":n, "representatives_by_exterior_count":counts}
        if worker:
            worker.stdin.close()
            output = worker.stdout.read()
            if worker.wait():
                raise RuntimeError("The compiled solver exited unsuccessfully")
            result["decision"] = json.loads(output)
            assert result["decision"]["total"] == sum(counts.values())
        return result
    finally:
        if worker and worker.poll() is None:
            worker.kill()
            worker.wait()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("n", type=int)
    parser.add_argument("--solve", action="store_true")
    parser.add_argument("--atlas", action="store_true")
    args = parser.parse_args()
    report = run(args.n, args.solve)
    if args.atlas:
        report["atlas"] = check_atlas()
    print(json.dumps(report,indent=2))
