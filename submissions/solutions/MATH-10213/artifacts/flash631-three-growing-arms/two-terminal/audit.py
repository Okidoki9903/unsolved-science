"""Independently score the labeled graph emitted by the two-terminal constructor."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import json


HERE = Path(__file__).resolve().parent
BRIDGE = HERE / "bridge.py"


class Capture:
    """Keep the physical rows. The construction's abstract vertex IDs are unused."""

    def __init__(self, n, residue):
        self.hook = int(residue in (-1, 2))
        self.top = 3*n + self.hook
        self.residue = residue
        self.n = n
        self.rows = []
        captures.append(self)

    def emit(self, p, q, triangle, identities):
        if self.residue == -1:
            triangle = tuple(self.top-v for v in triangle)
        self.rows.append(triangle)

    def finish(self):
        if len(self.rows)!=self.n:
            raise ValueError("incomplete emission")


def check_spectrum(rows, e):
    """Verify the physical vertex, edge, and slot inventories."""
    n = len(rows)
    hooked = int(e in (-1, 2))
    high = 3*n+hooked
    vertices = set()
    edges = set()
    slots = set()
    gaps = set()
    for row in rows:
        a, b, c = sorted(row)
        if not 0 <= a < b < c <= high or hooked and 3*n in row:
            raise ValueError("vertex range or repeated vertex", row)
        vertices.update(row)
        g, w_g, w = sorted((b-a, c-b, c-a))
        p, q = w_g-n, w-n
        if not 1 <= g <= n or g != q-p or not 1 <= p < q <= 2*n+hooked:
            raise ValueError("row does not give a Skolem pair", row)
        if g in gaps or p in slots or q in slots:
            raise ValueError("reused Skolem gap or slot", row)
        gaps.add(g)
        slots.update((p, q))
        if {g, w_g, w} & edges:
            raise ValueError("reused edge difference", row)
        edges.update((g, w_g, w))
    if len(vertices) != 2*n+1 or gaps != set(range(1, n+1)):
        raise ValueError("wrong vertex or gap inventory")
    expected_edges = set(range(1, high+1))
    expected_slots = set(range(1, 2*n+hooked+1))
    if hooked:
        expected_edges.remove(3*n)
        expected_slots.remove(2*n)
    if edges != expected_edges or slots != expected_slots:
        raise ValueError("wrong edge or slot inventory")
    return vertices


def score(rows, e, parents, sites=(), vertex_sites=()):
    n,k = len(rows),len(parents)
    vertices = check_spectrum(rows,e)
    # In emission order, the two transitions are the last two rows of the snake.
    first, last = rows[n-k-2:n-k]
    scaffold = [first, *rows[:n-k-2], last]
    m = (n-e)//4
    g_start = 1+2*m+int(e!=-1)+int(e==-1 and m%3==1)
    pendants = {g_start+j for j in vertex_sites}
    snake = [row for pos,row in enumerate(scaffold) if pos not in pendants]
    owners = defaultdict(list)
    for i, row in enumerate(snake):
        for v in row:
            owners[v].append(i)
    intersections = set()
    for indices in owners.values():
        if len(indices)==1:
            continue
        if len(indices)!=2 or indices[1] != indices[0]+1 or indices[0] in intersections:
            raise ValueError("wrong snake block incidence", indices)
        intersections.add(indices[0])
    if intersections != set(range(len(snake)-1)):
        raise ValueError("disconnected snake")
    roots = [first[1], last[1]]
    if owners[roots[0]]!=[0] or owners[roots[1]]!=[len(snake)-1]:
        raise ValueError("a decoration is not at a private end vertex")
    seen = set(owners)
    for j in sites:
        position = g_start+j
        row = scaffold[position]
        spine_pos = position-sum(p<position for p in pendants)
        if position in pendants:
            joint, = set(snake[spine_pos-1]).intersection(snake[spine_pos])
            if joint not in row or set(row).intersection(seen)!={joint}:
                raise ValueError("pendant is on a different shared vertex")
            children = set(row)-{joint}
            seen.update(children)
            # The continuation may use either of the two private children.
            attached = [child for child in children if any(
                block[0]==child for block in rows[n-k:])]
            if len(attached)>1:
                raise ValueError("both children of the pendant carry a continuation")
            roots.append(attached[0] if attached else min(children))
        else:
            private = [v for v in row if owners[v]==[spine_pos]]
            if len(private)!=1:
                raise ValueError("internal site has no unique private vertex")
            roots.extend(private)

    named = roots[:]
    for parent, (joint, low_or_upper, upper_or_low) in zip(parents, rows[n-k:], strict=True):
        if joint != named[parent] or low_or_upper in seen or upper_or_low in seen:
            raise ValueError("wrong attachment or reused decoration child")
        named.extend((low_or_upper, upper_or_low))
        seen.update((low_or_upper, upper_or_low))
    if seen != vertices:
        raise ValueError("missing graph vertices")
    return n


def growing_forest():
    # Grow two paths and put a branch at both low and high child indices.
    parents = [0, 1]
    for i in range(2, 35):
        parents.append(0 if i % 7 == 0 else 1 if i % 7 == 1 else 2*(i-2)+2+i%2)
    return tuple(parents)


def main():
    global captures
    captures = []
    build = run_path(str(BRIDGE))["build"]
    build.__globals__["shared"] = dict(build.__globals__["shared"], Inventory=Capture)
    tested = Counter()
    outcomes = Counter()
    for e in (-1, 0, 1, 2):
        forests = (
            (0,1), (1,0), (0,1,3,5,7,9,11), (1,0,3,5,7,9,11),
            (0,1,2,2,3,4,4,6,9,10,10,13), (1,)*(15)+(0,)*15,
            growing_forest(),
        )
        for parents in forests:
            for shift in ((0,1,2,3,4,5) if len(parents)==2 else (0,2,5)):
                m = max(432,72*(len(parents)+2))+shift
                _, n = build(m,e,parents)
                graph = captures.pop()
                if score(graph.rows,e,parents)!=n:
                    raise ValueError("wrong order")
                tested["two nontrivial roots"] += 1
                tested["triangles"] += n
                outcomes[e] += 1
        for parents in ((0,), (1,), (0,3,5,7), (1,2,3,6)):
            for shift in (0,1,2):
                m = max(432,72*(len(parents)+2))+shift
                _, n = build(m,e,parents)
                graph = captures.pop()
                if score(graph.rows,e,parents)!=n:
                    raise ValueError("wrong order with trivial root")
                tested["one trivial root"] += 1
                tested["triangles"] += n
                outcomes[e] += 1

    build(432,0,(0,1))
    graph = captures.pop()
    for rows, roots in ((graph.rows,(1,0)),
                        (graph.rows[:-1]+[graph.rows[-2]],(0,1)),
                        (graph.rows[:1]+graph.rows[2:3]+graph.rows[1:2]+graph.rows[3:],(0,1))):
        try:
            score(rows,0,roots)
        except ValueError:
            tested["rejected corrupted graph controls"] += 1
        else:
            raise ValueError("corrupted graph passed")
    for case in ((431,0,(0,1)),(72*7-1,0,(0,1,2,3,4)),
                 (432,3,(0,1)),(432,0,()),(432,0,(0,4))):
        try:
            build(*case)
        except ValueError as error:
            if str(error)!="input outside two-root family":
                raise
            tested["rejected invalid inputs"] += 1
        else:
            raise ValueError("invalid input passed")
    hashes = {
        name: sha256((HERE/name).read_bytes()).hexdigest()
        for name in ("bridge.py", "audit.py", "../terminal/check.py")
    }
    print(json.dumps({"source_sha256":hashes,
                      "graphs_by_residue":dict(outcomes),"totals":dict(tested)},indent=2))


if __name__=="__main__":
    main()
