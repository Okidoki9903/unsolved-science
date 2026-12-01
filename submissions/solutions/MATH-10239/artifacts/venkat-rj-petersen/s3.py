"""Check every normalized S3 voltage assignment on the Petersen graph."""
from collections import Counter
from itertools import permutations, product
import json

BASE = sorted({tuple(sorted(edge)) for i in range(5) for edge in
               ((i,(i+1)%5), (i,5+i), (5+i,5+(i+2)%5))})
TREE = {(i,i+1) for i in range(4)} | {(i,5+i) for i in range(5)}
CHORDS = sorted(set(BASE)-TREE)
ELEMENTS = list(permutations(range(3)))
MUL = [[ELEMENTS.index(tuple(a[b[i]] for i in range(3))) for b in ELEMENTS]
       for a in ELEMENTS]
INV = [row.index(0) for row in MUL]
CONJ = [[MUL[MUL[h][g]][INV[h]] for g in range(6)] for h in range(6)]


def generated_group(shifts):
    seen = {0}
    todo = [0]
    while todo:
        x = todo.pop()
        for shift in shifts:
            y = MUL[x][shift]
            if y not in seen:
                seen.add(y)
                todo.append(y)
    return seen


def graph(shifts):
    voltages = dict(zip(CHORDS, shifts))
    adj = [[] for _ in range(60)]
    for a, b in BASE:
        for g in range(6):
            u, v = 6*a+g, 6*b+MUL[g][voltages.get((a,b),0)]
            adj[u].append(v)
            adj[v].append(u)
    return adj


def find_cycle(adj,length,starts):
    def extend(path,used):
        if len(path)==length:
            return path if path[0] in adj[path[-1]] else None
        for vertex in adj[path[-1]]:
            if vertex not in used:
                found = extend(path+[vertex], used|{vertex})
                if found:
                    return found
        return None
    for start in starts:
        found = extend([start], {start})
        if found:
            return found


def main():
    visited = set()
    totals = Counter()
    classes = Counter()
    for shifts in product(range(6), repeat=len(CHORDS)):
        if shifts in visited:
            continue
        orbit = {tuple(c[g] for g in shifts) for c in CONJ}
        visited.update(orbit)
        if len(generated_group(shifts)) < 6:
            totals['disconnected'] += len(orbit)
            continue
        adj = graph(shifts)
        for length in (8,16,32):
            witness = find_cycle(adj,length,range(0,60,6))
            if witness:
                assert len(witness) == len(set(witness)) == length
                assert all(v in adj[u] for u,v in zip(witness, witness[1:]+witness[:1]))
                break
        else:
            raise ValueError(f'Assignment survives 8, 16 and 32: {shifts}')
        totals[str(length)] += len(orbit)
        classes[str(length)] += 1
    assert len(visited) == sum(totals.values()) == 6**len(CHORDS)
    print(json.dumps(dict(normalized_assignments=totals,connected_conjugacy_classes=classes)))


if __name__ == '__main__':
    main()
