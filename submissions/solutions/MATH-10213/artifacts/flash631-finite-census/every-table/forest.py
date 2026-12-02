"""Build rooted triangle forests from any supplied ordinary or hooked table."""

from collections import defaultdict, deque
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import check_table, inventory, shape


def incidence_core(rows):
    """Return a nonempty minimum-degree core and its row-colored triangles."""
    check_table(rows)
    n = len(rows)
    edges = []
    incident = defaultdict(set)
    owner = {n + p: i for i, (p, q) in enumerate(rows)}
    for high, host in owner.items():
        h = high - n
        host_gap = rows[host][1] - h
        for donor, (p, q) in enumerate(rows):
            if q < h <= p + n:
                lows = (h - q, h - p)
                if host_gap in lows:
                    continue
                tri = (high, *lows)
                edge = len(edges)
                edges.append((tri, donor))
                for v in tri:
                    incident[v].add(edge)
    if not edges:
        raise ValueError("empty incidence graph")
    # Removing fewer than this many edges per deleted vertex cannot empty it.
    threshold = max(1, len(edges) // (2 * n))
    queue = deque(v for v in incident if len(incident[v]) < threshold)
    while queue:
        v = queue.popleft()
        for edge in tuple(incident[v]):
            for w in edges[edge][0]:
                incident[w].remove(edge)
                if len(incident[w]) == threshold - 1:
                    queue.append(w)
    return owner, edges, {v: ids for v, ids in incident.items() if ids}


def normalize(piece):
    """Each vertex carries zero or more child triangles with two rooted tips."""
    result = []
    for pair in piece:
        if len(pair) != 2:
            raise ValueError("each child triangle must specify its two tips")
        result.append(tuple(sorted(normalize(tip) for tip in pair)))
    return tuple(sorted(result))


def size(piece):
    return sum(1 + size(first) + size(second) for first, second in piece)


def build(rows, pieces):
    """Place each nonempty rooted piece on one tip of a different hub vane."""
    check_table(rows)
    n = len(rows)
    pieces = tuple(normalize(piece) for piece in pieces)
    if not all(pieces):
        raise ValueError("omit empty pieces from the prescription")
    k = sum(map(size, pieces))
    plain = n - k - len(pieces)
    if plain < 0:
        raise ValueError("too few triangles to hold the prescription")
    blocks = [(0, n + p, n + q) for p, q in rows]
    if not pieces:
        return blocks, tuple(range(n)), 0
    owner, edges, graph = incidence_core(rows)
    high_roots = sorted((v for v in graph if v > n), key=lambda v: (-len(graph[v]), v))
    roots = high_roots[:len(pieces)]
    if len(roots) != len(pieces):
        raise ValueError("too few active high roots")
    protected = {owner[v] for v in roots}
    occupied = set(roots)
    pending = deque(zip(roots, pieces))
    while pending:
        parent, piece = pending.popleft()
        for left, right in piece:
            for edge in sorted(graph[parent]):
                tri, donor = edges[edge]
                high = tri[0]
                new = tuple(v for v in tri if v != parent)
                if donor in protected or occupied.intersection(new):
                    continue
                if high != parent:
                    host = owner[high]
                    p, q = rows[host]
                    gap = q - p
                    if host in protected or gap in occupied:
                        continue
                    blocks[host] = (0, gap, n + q)
                    occupied.add(gap)
                    protected.add(host)
                blocks[donor] = tri
                protected.add(donor)
                occupied.update(new)
                pending.extend(zip(new, (left, right)))
                break
            else:
                raise ValueError("no compatible edge at current vertex")
    expected = tuple(sorted([((), ())] * plain + [((), piece) for piece in pieces]))
    inventory(rows, blocks)
    if shape(blocks) != expected:
        raise AssertionError("literal triangle incidence disagrees with the prescription")
    optional = tuple(i for i, (p, q) in enumerate(rows)
                     if i not in protected and q - p not in occupied)
    return blocks, optional, min(map(len, graph.values()))


def flipped(rows, blocks, optional):
    result = list(blocks)
    for i in optional:
        p, q = rows[i]
        if result[i] != (0, len(rows) + p, len(rows) + q):
            raise ValueError("row is not an untouched hub vane")
        result[i] = (0, q - p, len(rows) + q)
    return result
