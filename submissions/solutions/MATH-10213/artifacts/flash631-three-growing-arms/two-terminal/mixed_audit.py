"""Check simultaneous end and interior attachments using the physical labeled graph."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
from pathlib import Path
from runpy import run_path
import json


HERE = Path(__file__).resolve().parent
audit = run_path(str(HERE / "audit.py"))
build = run_path(str(HERE / "bridge.py"))["build"]
receiver = []
audit["Capture"].__init__.__globals__["captures"] = receiver
build.__globals__["shared"] = dict(build.__globals__["shared"], Inventory=audit["Capture"])


def check(m, residue, sites, parents, last, counts):
    def select(step, menu):
        if len(menu) < (m-38)//24 - 3*step-len(sites)-4:
            raise ValueError("donor menu smaller than its proved bound")
        return menu[-1] if last else menu[0]

    stats, n = build(m, residue, parents, select, sites=sites)
    graph = receiver.pop()
    if audit["score"](graph.rows, residue, parents, sites) != n:
        raise ValueError("order mismatch")
    counts.update(stats)
    counts["graphs"] += 1
    counts["triangles"] += n
    return graph.rows


def recover_sites(rows, k):
    """Use only incidence, ignoring triangle order, vertex labels and prescribed roots."""
    offset = max(max(row) for row in rows)+1
    graph = {}
    for block,row in enumerate(reversed(rows),offset):
        graph[block] = set(row)
        for vertex in row:
            graph.setdefault(vertex,set()).add(block)
    degree = {v:len(nodes) for v,nodes in graph.items()}
    leaves = {v for v,d in degree.items() if d==1}
    for _ in range(2*k+3):
        for v in leaves:
            del degree[v]
        next_leaves = set()
        for v in leaves:
            for w in graph[v]:
                if w in degree:
                    degree[w] -= 1
                    if degree[w]==1:
                        next_leaves.add(w)
        leaves = next_leaves
    ends = [v for v,d in degree.items() if d==1]
    if len(ends)!=2 or max(degree.values())!=2:
        raise ValueError("trimmed tree is not a path")
    path = [ends[0]]
    while path[-1]!=ends[1]:
        step = graph[path[-1]].intersection(degree)
        if len(path)>1:
            step.remove(path[-2])
        nxt, = step
        path.append(nxt)
    active = []
    for index,block in enumerate(path[1:-1],1):
        if block<offset:
            continue
        branch, = graph[block].difference((path[index-1],path[index+1]))
        if len(graph[branch])==1:
            continue
        size = 0
        queue = [(branch,block)]
        while queue:
            v,parent = queue.pop()
            size += int(v>=offset)
            queue.extend((w,v) for w in graph[v] if w!=parent)
        active.append((index,size))
    if not active or not (all(2*i<len(path)-1 for i,_ in active) or
                          all(2*i>len(path)-1 for i,_ in active)):
        raise ValueError("active sites do not orient the path")
    if 2*active[0][0]<len(path)-1:
        active = sorted((len(path)-1-i,size) for i,size in active)
    return tuple(active)


def main():
    counts = Counter()
    for residue in (-1,0,1,2):
        for parents in ((2,), (2,3,2), (0,1,4,2,3,2), (0,1,2,3,4,5,6,7,8)):
            k = len(parents)
            for shift in (0,1,2):
                m = max(432,72*(k+2)+24*min(k,3))+shift
                for j in ((m+3)//4,m//3,m//2-2):
                    sites = tuple(range(j,j+min(k,3)))
                    for last in (False,True):
                        check(m,residue,sites,parents,last,counts)
        parents = (0,1,*range(2,14),*range(14,26))
        m = 72*(len(parents)+2)+24*12
        middle = m//3
        for sites in (tuple(range(middle,middle+12)),tuple((m+3)//4+i*(m//48) for i in range(12))):
            check(m,residue,sites,parents,True,counts)

    parents = (0,1,2,3,2)
    m, residue = 96*(len(parents)+2), 0
    j = m//3
    sites = (j,j+1)
    graph = check(m,residue,sites,parents,False,counts)
    for wrong_sites,wrong_parents in (((j-1,j+1),parents), (sites,(0,1,3,2,2))):
        try:
            audit["score"](graph,residue,wrong_parents,wrong_sites)
        except ValueError:
            counts["rejected physical graph controls"] += 1
        else:
            raise ValueError("accepted a different prescribed attachment")
    for bad_sites in ((j,j),(j+1,j),(m//2+1,),(m//4-1,)):
        try:
            build(m,residue,parents,sites=bad_sites)
        except ValueError:
            counts["rejected input controls"] += 1
        else:
            raise ValueError("accepted invalid attachment positions")
    for e in (-1,0,1,2):
        signatures = set()
        shifts = set()
        m,k = 560,5
        for sites in combinations(range(170,175),2):
            for parents,sizes in (((0,1,2,3,3),(1,2)), ((0,1,2,2,3),(2,1))):
                graph = check(m,e,sites,parents,False,counts)
                observed = recover_sites(graph,k)
                if tuple(size for _,size in observed)!=sizes:
                    raise ValueError("unlabelled interior shapes recovered in the wrong order")
                for j,(position,_) in zip(sites,observed,strict=True):
                    p = 1+2*m+int(e!=-1)+int(e==-1 and m%3==1)+j
                    shifts.add(2*p-position)
                signatures.add(observed)
        if len(signatures)!=20 or len(shifts)!=1:
            raise ValueError("unlabelled site choices were not distinguished")
        counts["unlabelled site arrangements distinguished"] += len(signatures)
    if not all(counts[key] for key in ("unit up","unit down","upper","low")):
        raise ValueError("missing placement coverage")
    return dict(counts=counts, source_sha256={name:sha256((HERE/name).read_bytes()).hexdigest()
                for name in ("bridge.py","audit.py","mixed_audit.py","../terminal/check.py")})


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
