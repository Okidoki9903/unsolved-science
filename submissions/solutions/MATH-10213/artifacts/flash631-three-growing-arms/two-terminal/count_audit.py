"""Replay complete small choice trees and recover their donor sets from unlabelled blocks."""
from collections import defaultdict, deque
from hashlib import sha256
from itertools import permutations
from math import factorial, prod
from pathlib import Path
from runpy import run_path
import json


HERE = Path(__file__).resolve().parent
audit = run_path(str(HERE / "audit.py"))
build = run_path(str(HERE / "bridge.py"))["build"]
receivers = []
audit["Capture"].__init__.__globals__["captures"] = receivers
build.__globals__["shared"] = dict(build.__globals__["shared"], Inventory=audit["Capture"])


def require(condition, description):
    if not condition:
        raise ValueError(description)


def markers(m, e):
    h1 = 2*(5*m//16)
    if e == -1:
        b = int(m%3 == 1)
        h1 = 3*m//4
        h1 -= (h1-2*(b+1))%6
    h2 = 13*m//16
    h2 -= (h2-1)%2
    opening = 4*m+2 if e == 2 else 4*m-1 if e == -1 else 4*m-1+2*e
    return opening-2*h1, opening-2*h2


def decode(rows, m, e, k, end_gaps):
    """Ignore emission and vertex order. Triangle nodes are negative gap numbers."""
    tree = defaultdict(list)
    partition = {}
    for row in rows:
        a,b,c = sorted(row)
        gaps = tuple(sorted((b-a,c-b,c-a)))
        node = -gaps[0]
        require(node not in tree, "repeated smallest edge difference")
        partition[-node] = gaps
        for vertex in row:
            tree[node].append(vertex)
            tree[vertex].append(node)
    left,right = (-g for g in end_gaps)
    require(left in tree and right in tree and left != right, "missing end row")
    parent = {left:None}
    todo = deque([left])
    while todo and right not in parent:
        node = todo.popleft()
        for other in tree[node]:
            if other not in parent:
                parent[other] = node
                todo.append(other)
    require(right in parent,"disconnected end rows")
    spine = set()
    node = right
    while node is not None:
        spine.add(node)
        node = parent[node]
    require(sum(node < 0 for node in spine) == len(rows)-k,"wrong marked spine length")
    pieces = []
    signatures = []
    for marker in (left,right):
        seen = {marker}
        todo = [marker]
        while todo:
            for other in tree[todo.pop()]:
                if other not in spine and other not in seen:
                    seen.add(other)
                    todo.append(other)
        pieces.append({-node for node in seen if node < 0 and node != marker})

        # The finite end piece is a rooted tree with distinct colors on its blocks.
        def signature(node, prev):
            children = sorted(signature(other,node) for other in tree[node]
                              if other in seen and other != prev)
            return max(-node,0),tuple(children)

        signatures.append(signature(marker,None))
    require(len(pieces[0])+len(pieces[1]) == k and pieces[0].isdisjoint(pieces[1]),
            "off-spine triangles do not split between the two marked ends")
    reserve = e != 2 and not (e == -1 and m%3 == 1)
    if reserve:
        require(1 in pieces[0] | pieces[1],"reserved unit row missing")
        for piece in pieces:
            piece.discard(1)
    gamma = 2 if e == 2 else 3
    for piece in pieces:
        require(all(g > gamma and (g-gamma)%4 == 0 for g in piece),"invalid regular gap")
    sets = tuple(tuple(sorted((g-gamma)//2 for g in piece)) for piece in pieces)
    return sets,tuple(partition[g] for g in sorted(partition)),tuple(signatures)


def block_group_size(signatures, gaps):
    """Try every permutation on these small sets; all other block colors are fixed."""
    def recolor(node, permutation):
        color,children = node
        return (permutation.get(color,color),
                tuple(sorted(recolor(child,permutation) for child in children)))

    size = 0
    for images in permutations(gaps):
        permutation = dict(zip(gaps,images))
        if tuple(recolor(tree,permutation) for tree in signatures) == signatures:
            size += 1
    return size


def literal_options(m, e, rows, parents, distances, options_by_prefix):
    """Enumerate all placements of each donor's difference triple at its anchor."""
    n,k = len(rows),len(parents)
    if e == -1:
        rows = [tuple(3*n+1-v for v in row) for row in rows]
    first,last = rows[n-k-2:n-k]
    width = 6*m+{ -1:1, 0:2, 1:4, 2:5 }[e]
    gamma = 2 if e == 2 else 3
    residue = {-1:8*m+1,0:8*m+2,1:8*m+5,2:8*m+6+int(m%2 == 0)}[e]
    named = [first[1],last[1]]
    lows,highs = set(named),set()
    reserve = len(distances) != k
    zwidth = 5*m if e == -1 else 5*m+1+2*e
    forbidden = {row[2]-zwidth+1 for row in (first,last)} if reserve else set()
    modes = set()
    for i,distance in enumerate(distances):
        prefix = distances[:i]
        anchor = named[parents[i]]
        u = anchor-width if anchor >= width else anchor
        direction = 1 if 2*u <= 9*m else -1
        modes.add(("high" if anchor >= width else "low") + (" up" if direction == 1 else " down"))
        expected = set()
        for d in range(2,6*((m-38)//24)+1,2):
            if d in prefix:
                continue
            w,g = width+d,gamma+2*d
            for middle in (g,w-g):
                relative = (0,middle,w)
                for index,position in enumerate(relative):
                    lo,physical_hi = sorted(anchor+t-position for j,t in enumerate(relative)
                                            if j != index)
                    hi = physical_hi-width
                    if not all(4*m+16 <= v <= 5*m-16 and direction*(v-u) > 0 for v in (lo,hi)):
                        continue
                    if (physical_hi-residue)%3 or physical_hi in highs or lo in forbidden:
                        continue
                    if all(abs(lo-old)>1 for old in lows):
                        expected.add(d)
        require(expected == set(options_by_prefix[prefix]),"literal placement menu disagrees")
        joint,*children = rows[n-k+i]
        require(joint == anchor,"wrong anchor during literal enumeration")
        lows.add(min(children))
        highs.add(max(children))
        named.extend(children)
    return modes


def ends_of_blocks(parents):
    owners = [0,1]
    ends = []
    for p in parents:
        ends.append(owners[p])
        owners.extend((owners[p],owners[p]))
    return ends


class Branch(Exception):
    pass


def exhaustive(m,e,parents):
    k = len(parents)
    reserve = e != 2 and not (e == -1 and m%3 == 1)
    r = k-int(reserve)
    ends = ends_of_blocks(parents)[:r]
    a = (m-38)//24
    gap_ends = markers(m,e)
    menus = {}
    recovered = defaultdict(int)
    colored = defaultdict(int)
    partition = None
    controls = 0
    todo = [()]
    graph_count = 0
    while todo:
        prefix = todo.pop()

        def choose(i, options):
            if i < len(prefix):
                return prefix[i]
            require(len(options) == len(set(options)), "duplicate distance")
            require(len(options) >= a-3*i-4, "too few branches")
            menus[prefix] = options
            raise Branch

        receivers.clear()
        try:
            build(m,e,parents,choose)
        except Branch:
            todo.extend(prefix+(d,) for d in menus[prefix])
            continue
        require(len(prefix) == r and len(receivers) == 1,"unexpected complete prefix")
        rows = receivers.pop().rows
        n = audit["score"](rows,e,parents)
        require(n == 4*m+e,"wrong scored order")
        literal_options(m,e,rows,parents,prefix,menus)
        # Shuffling rows and the vertices of each triangle destroys the emission convention.
        shuffled = [row[::-1] for row in reversed(rows)]
        parts,current,signatures = decode(shuffled,m,e,k,gap_ends)
        expected = tuple(tuple(sorted(d for d,end in zip(prefix,ends) if end == side))
                         for side in (0,1))
        require(parts == expected,"recovered donor sets differ")
        if partition is None:
            partition = current
            gamma = 2 if e == 2 else 3
            group = block_group_size(signatures,tuple(gamma+2*d for d in prefix))
            complemented = [tuple(3*n+int(e in (-1,2))-v for v in row) for row in shuffled]
            require(decode(complemented,m,e,k,gap_ends) == (parts,current,signatures),
                    "reflection changed gaps or rooted colors")
            for corrupt,markers_ in ((shuffled[:-1]+shuffled[:1],gap_ends),
                                    (shuffled,(gap_ends[0],gap_ends[0]))):
                try:
                    decode(corrupt,m,e,k,markers_)
                except ValueError:
                    controls += 1
                else:
                    raise ValueError("corrupted marked tree passed")
        else:
            require(partition == current,"edge-difference partition changed")
        recovered[parts] += 1
        colored[signatures] += 1
        graph_count += 1
    factor = factorial(ends.count(0))*factorial(ends.count(1))
    lower = prod(a-3*i-4 for i in range(r))
    require(graph_count >= lower and max(recovered.values()) <= factor,"counting bound failed")
    require(len(recovered)*factor >= lower, "insufficient inequivalent donor sets")
    require(1 <= group <= factor and max(colored.values()) <= group and len(colored)*group >= lower,
            "rooted block-group bound failed")
    return dict(m=m,e=e,parents=list(parents),regular=r,ordered=graph_count,
                guaranteed_ordered=lower,distinct_end_set_pairs=len(recovered),
                maximum_multiplicity=max(recovered.values()),factorial_bound=factor,
                rooted_block_group_size=group,distinct_rooted_colorings=len(colored),
                exact_menus=len(menus),rejected_controls=controls)


def boundary_paths():
    parents = audit["growing_forest"]()
    k = len(parents)
    ends = ends_of_blocks(parents)
    counts = defaultdict(int)
    modes = set()
    for e in (-1,0,1,2):
        for shift in (0,1,2,5,14):
            m = 72*(k+2)+shift
            distances = []
            menus = {}

            def choose(i, options):
                require(len(options) >= (m-38)//24-3*i-4,"short menu near threshold")
                menus[tuple(distances)] = options
                d = options[-1] if shift != 5 or i%2 == 0 else options[0]
                distances.append(d)
                return d

            receivers.clear()
            build(m,e,parents,choose)
            rows = receivers.pop().rows
            n = audit["score"](rows,e,parents)
            modes.update(literal_options(m,e,rows,parents,tuple(distances),menus))
            parts,_,_ = decode(rows[::-1],m,e,k,markers(m,e))
            expected = tuple(tuple(sorted(d for d,end in zip(distances,ends) if end == side))
                             for side in (0,1))
            require(parts == expected,"wrong donor sets near threshold")
            counts["graphs"] += 1
            counts["triangles"] += n
            counts["menus"] += len(menus)
            counts["maximum_distance_selected"] += 6*((m-38)//24) in distances
    require(len(modes) == 4 and counts["maximum_distance_selected"] > 0,
            "large-distance paths missed an anchor mode or the distance endpoint")
    return dict(counts,triangles_in_pieces=k,anchor_modes=sorted(modes))


def main():
    cases = [(432,e,(0,)) for e in (-1,0,1,2)]
    cases += [(432,e,(0,1)) for e in (-1,0,1,2)]
    cases += [(433,-1,(0,1)),(432,2,(1,1)),(432,2,(0,3)),
              (432,0,(0,3,5)),(432,1,(1,2,2))]
    outcomes = [exhaustive(*case) for case in cases]
    try:
        build(432,2,(0,),lambda i,choices:0)
    except ValueError as error:
        require(error.args[0] == "selected distance is not an allowed row","wrong selector error")
    else:
        raise ValueError("invalid distance passed")
    print(json.dumps(dict(cases=outcomes,boundary_paths=boundary_paths(),
        totals=dict(ordered=sum(row["ordered"] for row in outcomes),
                    triangles=sum((4*row["m"]+row["e"])*row["ordered"] for row in outcomes),
                    exact_menus=sum(row["exact_menus"] for row in outcomes),
                    rejected_controls=1+sum(row["rejected_controls"] for row in outcomes)),
        source_sha256={p:sha256((HERE/p).read_bytes()).hexdigest() for p in
                       ("bridge.py","audit.py","count_audit.py","../terminal/check.py")}),indent=2))


if __name__ == "__main__":
    main()
