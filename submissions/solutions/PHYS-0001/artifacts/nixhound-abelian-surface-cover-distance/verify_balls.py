"""Verify the finite cover's lower distance bound in its lifted radius-five balls."""
import argparse
import hashlib
import json
from collections import defaultdict, deque
from pathlib import Path


def indexed(rows):
    edges = defaultdict(list)
    for cell, row in enumerate(rows):
        for edge in row:
            edges[edge].append(cell)
    assert set(edges) == set(range(330))
    assert all(len(pair) == 2 for pair in edges.values())
    return edges


def face_offsets(faces, stars, voltage):
    """Track sheets around each face. A lifted edge is named at its smaller endpoint."""
    offsets = []
    for face in faces:
        incident = defaultdict(list)
        for edge in face:
            for vertex in stars[edge]:
                incident[vertex].append(edge)
        assert len(incident) == len(face) == 5
        assert all(len(pair) == 2 for pair in incident.values())
        root = min(incident)
        vertex, sheet = root, 0
        edge = incident[root][0]
        row = {}
        for _ in face:
            u, v = stars[edge]
            assert edge not in row
            row[edge] = sheet if u == vertex else sheet ^ voltage[edge]
            vertex = u if v == vertex else v
            sheet ^= voltage[edge]
            e, f = incident[vertex]
            edge = e if f == edge else f
        assert vertex == root and sheet == 0
        offsets.append(row)
    return offsets


def ball_rank_test(root, adjacency, faces, face_ends):
    # Each vertex in this finite lift is (base vertex, sheet). Regular deck
    # translations make the ball independent of which starting sheet is used.
    seen = {(root, 0)}
    queue = deque([(root, 0, 0)])
    tree = set()
    while queue:
        v, s, depth = queue.popleft()
        if depth == 5:
            continue
        for w, edge, step, offset in adjacency[v]:
            neighbor = (w, s ^ step)
            if neighbor not in seen:
                seen.add(neighbor)
                tree.add((edge, s ^ offset))
                queue.append((*neighbor, depth + 1))

    edges = {(edge, s ^ offset) for v, s in seen
             for w, edge, step, offset in adjacency[v] if (w, s ^ step) in seen}
    chords = {edge: i for i, edge in enumerate(sorted(edges - tree))}
    assert len(chords) == len(edges) - len(seen) + 1
    candidate_faces = {(f, s ^ faces[f][e]) for e, s in chords for f in face_ends[e]}
    pivots = {}
    for face, s in candidate_faces:
        boundary = [(e, s ^ offset) for e, offset in faces[face].items()]
        if all(edge in edges for edge in boundary):
            bits = sum(1 << chords[edge] for edge in boundary if edge in chords)
            while bits:
                p = bits.bit_length() - 1
                if p not in pivots:
                    pivots[p] = bits
                    break
                bits ^= pivots[p]
    if len(pivots) != len(chords):
        raise ValueError(f"Unfilled cycle space at root {root}: rank {len(pivots)}/{len(chords)}")
    return (len(seen), len(chords))


def adjacency_for(stars, star_ends):
    adjacency = [[] for _ in stars]
    for e, (u, v) in star_ends.items():
        step = stars[u][e] ^ stars[v][e]
        adjacency[u].append((v, e, step, stars[u][e]))
        adjacency[v].append((u, e, step, stars[v][e]))
    return adjacency


def verify_short_logical(edges, ends, offsets, opposite, sheet_count):
    # If the dual remains connected after removing *all* lifts of these six
    # edges, the lift of any single simple circuit on them is nonseparating.
    incident = defaultdict(list)
    step = 0
    assert len(set(edges)) == len(edges) == 6
    for e in edges:
        u, v = ends[e]
        incident[u].append(v)
        incident[v].append(u)
        step ^= offsets[u][e] ^ offsets[v][e]
    assert len(incident) == 6 and all(len(row) == 2 for row in incident.values())
    reached = {next(iter(incident))}
    todo = list(reached)
    for v in todo:
        for w in incident[v]:
            if w not in reached:
                reached.add(w)
                todo.append(w)
    assert len(reached) == 6 and step != 0
    # Accumulate fundamental cycle voltages in the cut graph. Their span
    # gives the set of sheets reachable above a fixed base vertex.
    forbidden = set(edges)
    sheets = {0: 0}
    todo = [0]
    pivots = {}
    for v in todo:
        for w, e, delta, _ in opposite[v]:
            if e in forbidden:
                continue
            proposed = sheets[v] ^ delta
            if w not in sheets:
                sheets[w] = proposed
                todo.append(w)
            value = proposed ^ sheets[w]
            while value:
                pivot = value.bit_length() - 1
                if pivot not in pivots:
                    pivots[pivot] = value
                    break
                value ^= pivots[pivot]
    assert len(sheets) == len(opposite) and 1 << len(pivots) == sheet_count
    return 2 * len(edges)


def verify_side(adjacency, faces, face_ends):
    sizes = [ball_rank_test(i, adjacency, faces, face_ends) for i in range(len(adjacency))]
    return {"roots": len(sizes), "ball_vertices": sorted({x for x, _ in sizes}),
            "cycle_ranks": sorted({y for _, y in sizes})}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("base", type=Path)
    p.add_argument("certificate", type=Path)
    args = p.parse_args()
    raw = args.base.read_bytes()
    cert = json.loads(args.certificate.read_text())
    assert hashlib.sha256(raw).hexdigest() == cert["base_sha256"]
    checks = json.loads(raw)["checks"]
    voltage = cert["primal_edge_voltages"]
    assert len(voltage) == 330
    assert all(type(v) is int and 0 <= v < cert["lift"]["sheets"] for v in voltage)
    stars, faces = indexed(checks["X"]), indexed(checks["Z"])
    primal = [{e: 0 if stars[e][0] == v else voltage[e] for e in row}
              for v, row in enumerate(checks["X"])]
    dual = face_offsets(checks["Z"], stars, voltage)
    pa, da = adjacency_for(primal, stars), adjacency_for(dual, faces)
    # A cycle of length at most 11 fits inside the induced radius-five ball
    # of any of its vertices. Full boundary rank makes every such cycle trivial.
    result = {}
    for name, adjacency, other_faces, other_ends, ends, offsets, other_adj in (
        ("primal", pa, dual, faces, stars, primal, da),
        ("dual", da, primal, stars, faces, dual, pa),
    ):
        side = verify_side(adjacency, other_faces, other_ends)
        cycle = cert[name]["six_cycle_pair"][0]
        side["logical_weight"] = verify_short_logical(cycle, ends, offsets, other_adj,
                                                      cert["lift"]["sheets"])
        result[name] = side
    result["distance"] = 12
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
