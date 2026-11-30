"""Generate all connected triangular cacti with t blocks, up to isomorphism.

Usage: python generate.py T_MAX FOLDER
Each line of cactus_t.txt: triangles "a,b,c" separated by spaces (vertices 0..2t).
A triangle is attached at every vertex of every smaller cactus; duplicates are removed
with a canonical code of the block-vertex tree.
"""
import sys


def canonical_code(triangles):
    nv = 2 * len(triangles) + 1
    adj = [[] for _ in range(nv + len(triangles))]
    for j, t in enumerate(triangles):
        for v in t:
            adj[v].append(nv + j)
            adj[nv + j].append(v)
    degree = [len(a) for a in adj]
    layer = [i for i in range(len(adj)) if degree[i] <= 1]
    remaining = len(adj)
    while remaining > 1:  # the centre is unique: every leaf is a vertex node
        remaining -= len(layer)
        next_layer = []
        for u in layer:
            for w in adj[u]:
                degree[w] -= 1
                if degree[w] == 1:
                    next_layer.append(w)
        layer = next_layer
    assert len(layer) == 1

    def code(u, parent):
        children = sorted(code(w, u) for w in adj[u] if w != parent)
        return ("v" if u < nv else "t") + "(" + "".join(children) + ")"

    return code(layer[0], -1)


def main():
    t_max, folder = int(sys.argv[1]), sys.argv[2]
    current = [[(0, 1, 2)]]
    for t in range(1, t_max + 1):
        if t > 1:
            seen = {}
            for triangles in current:
                nv = 2 * len(triangles) + 1
                for v in range(nv):
                    new = triangles + [(v, nv, nv + 1)]
                    seen.setdefault(canonical_code(new), new)
            current = [seen[k] for k in sorted(seen)]
        with open(f"{folder}/cactus_{t}.txt", "w") as f:
            for triangles in current:
                f.write(" ".join(",".join(map(str, x)) for x in triangles) + "\n")
        print(f"t={t}: {len(current)} cacti", flush=True)


if __name__ == "__main__":
    main()
