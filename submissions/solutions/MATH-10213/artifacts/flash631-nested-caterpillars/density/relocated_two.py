"""Literal verification of four near-graceful run relocations."""
from collections import Counter, deque
from itertools import combinations, groupby
from pathlib import Path
from runpy import run_path

TABLE = run_path(str(Path(__file__).with_name("density_one_two.py")))
ALPHABET = str.maketrans("LR", "RL")


def choose(options):
    assignment, owner = {}, {}
    for root in sorted(range(len(options)), key=lambda i:len(options[i])):
        queue = deque([root])
        visited = {root}
        from_row = {}
        while queue:
            row = queue.popleft()
            for tip in options[row]:
                if tip in from_row:
                    continue
                from_row[tip] = row
                if tip not in owner:
                    while tip is not None:
                        row = from_row[tip]
                        owner[tip] = row
                        old = assignment.get(row)
                        assignment[row] = tip
                        tip = old
                    queue.clear()
                    break
                next_row=owner[tip]
                if next_row not in visited:
                    visited.add(next_row)
                    queue.append(next_row)
            else:
                continue
            break
        else:
            return None, tuple(sorted(visited))
    return assignment, ()


def source_rows(m, family):
    if family == "H":
        return TABLE["raw"](m)
    rows = [(12*m+7, 4*m+2, "A")]
    rows.extend((12*m+6-i, 4*m+1-2*i, "B") for i in range(1,m))
    rows.append((11*m+6, 1, "C"))
    rows.extend((11*m+5-i, 2*m+1-2*i, "D") for i in range(1,m))
    rows.extend(((10*m+5, 2*m+1, "E"), (10*m+4, 4*m+1, "F")))
    rows.extend((8*m+4-j, 4*m+2-2*j, "late") for j in range(1,2*m+1))
    return rows


def withheld_rows(m, family, high, d):
    if family == "O":
        return [2*m+1+j for j in range(m, m+d)]
    if not high:
        return [2*m+2+j for j in range(5*m//6, 5*m//6+d)]
    residue = next(r for r in range(3) if (4*m+2+r) % 3 != 0)
    first = m + (residue-m) % 3
    return [2*m+2+first+3*i for i in range(d)]


def inventory(m, rows):
    n = 4*m+2
    edges = sorted(a for width, gap, _ in rows for a in (gap, width-gap, width))
    slots = sorted(a-n for width, gap, _ in rows for a in (width-gap,width))
    if edges != [*range(1,3*n), 3*n+1] or slots != [*range(1,2*n), 2*n+1]:
        raise ValueError(("invalid source table",m))


def graph_check(m, word, graph):
    """Full independent audit, with exact forward block-incidence runs."""
    n = 4*m+2
    if len(graph) != n or len(word) != n-1:
        raise ValueError("triangle count")
    marks, edges, joints = set(), Counter(), []
    for i, row in enumerate(graph):
        intersect = marks.intersection(row)
        if len(set(row)) != 3 or len(intersect) != bool(i):
            raise ValueError(("a block meets the existing cactus incorrectly",i,row))
        if i:
            joint = intersect.pop()
            if joint not in graph[i-1]:
                raise ValueError(("nonconsecutive joint",i,joint))
            joints.append(joint)
        marks.update(row)
        edges.update(abs(x-y) for x,y in combinations(row,2))
    runs = [len(list(q)) for _,q in groupby(joints)]
    expected = [len(list(q)) for _,q in groupby(word)]
    if runs != expected or len(runs) != len(set(joints)):
        raise ValueError(("prescribed run word",runs,expected))
    if (len(marks) != 2*n+1 or min(marks) != 0 or max(marks) != 3*n+1
            or 3*n in marks or edges != Counter([*range(1,3*n),3*n+1])):
        raise ValueError("label range, hooked vertex, or edge spectrum")


def core_choices(m, physical, family, framed):
    c = 2*m
    upper = framed[-1][0]
    H = framed[c+2][1]
    e = framed[c][0]
    special = e + (8*m+4 if physical[c] == "R" else 2*m+1)
    cutoff = e+2*m-3
    options, blocked = [], []
    for i,(left,right,gap,kind) in enumerate(framed):
        low, high = left+gap, right-gap
        if kind == "C":
            pick = low if physical[i] == "L" else high
        elif family == "O":
            if kind in ("A","F"):
                pick = low
            elif kind == "E":
                pick = special
            elif kind == "late":
                pick = high
            elif low > upper and low != special:
                pick = low
            elif high > H:
                pick = high
            else:
                blocked.append(i)
                pick = low
        elif kind == "A":
            pick = 2 if physical[0] == "L" else 12*m+5
        elif kind == "early":
            pick = low if low <= cutoff else high
            if pick == e+8*m+1:
                blocked.append(i)
        elif kind == "late":
            pick = low
        else:
            pick = high
        if pick not in (low, high):
            raise ValueError(("not a private mark",m,family,i,pick,low,high))
        options.append(pick)
    return options, blocked


def splice(m, word, start, d, family, *, run_hall=False):
    # The first d letters are deleted. One move of the original run remains.
    if len(word) != 4*m+1 or set(word) - {"L","R"} or d not in (12,13):
        raise ValueError("expected near-2 word and 12 or 13 relocated moves")
    segment = word[start:start+d+1]
    if len(segment) != d+1 or len(set(segment)) != 1 or not 0 <= start < 2*m-2:
        raise ValueError("expected the prescribed monochromatic front run")
    short = word[:start]+word[start+d:]
    c = 2*m
    physical = TABLE["base"]["orient"](short,c+1 if family == "O" else c,
                                       "R" if family == "O" else "L")
    if family == "H" and physical[c-1:c+2] != "RLR":
        raise ValueError("traded Hilton requires an isolated central letter")
    ceiling = 12*m+7
    hole = 1 if physical[0] == "L" else ceiling-1
    high = physical[start] == "L"
    branch = family + ("-high" if high else "-low")
    table = source_rows(m,family)
    missing = withheld_rows(m,family,high,d)
    if min(missing) <= c+2 or max(missing) >= len(table):
        return None, {"branch":branch,"status":"withholding outside late interior"}
    index = set(missing)
    framed = TABLE["base"]["frame"]([row for i,row in enumerate(table) if i not in index],physical)
    side = int(high)
    anchor = framed[start][side]
    if anchor != framed[start+1][side]:
        raise ValueError("a graft does not land on the retained joint")
    grafts = []
    for i in missing:
        width,gap,_ = table[i]
        if high:
            row = (anchor,anchor-gap,anchor-width)
        elif family == "O":
            row = (anchor,anchor+width-gap,anchor+width)
        else:
            row = (anchor,anchor+gap,anchor+width)
        if sorted(abs(x-y) for x,y in combinations(row,2)) != [gap,width-gap,width]:
            raise ValueError("graft edge differences")
        grafts.append(row)
    endpoints = {a for left,right,_,_ in framed for a in (left,right)} | {hole}
    buds = {a for _,p,q in grafts for a in (p,q)}
    if len(buds) != 2*d or buds & endpoints or min(buds) < 0 or max(buds) > ceiling:
        return None, {"branch":branch,"status":"graft on used endpoint or graft","anchor":anchor}
    picks, blocked = core_choices(m,physical,family,framed)
    initial = set(picks)
    reserved = endpoints | buds
    hall = None
    if run_hall:
        options = [tuple(v for v in dict.fromkeys((left+gap,right-gap)) if v not in reserved)
                   for left,right,gap,_ in framed]
        assignment, deficiency = choose(options)
        hall = () if assignment is not None else deficiency
        if assignment is not None:
            if (len(assignment) != len(framed) or len(set(assignment.values())) != len(framed)
                    or any(v not in options[i] for i,v in assignment.items())):
                raise ValueError("invalid matching control")
        elif not len({v for i in hall for v in options[i]}) < len(hall):
            raise ValueError("invalid Hall obstruction")
    result = {"branch":branch,"status":"pass","anchor":anchor,
              "first_reflected":physical[0]=="L","hall":hall,"blocked":blocked,
              "late_switches":0,"early_switches":0}
    if blocked:
        result["status"] = "core rejection"
        return None,result
    if len(initial) != len(picks) or initial & endpoints:
        result["status"] = "core collision"
        return None,result
    repair = buds.copy()
    for i,(left,right,gap,kind) in enumerate(framed):
        if kind == "late" and picks[i] in buds and branch in ("O-low","H-high"):
            picks[i] = left+gap if family == "O" else right-gap
            repair.add(picks[i])
            result["late_switches"] += 1
    for i,(left,right,gap,kind) in enumerate(framed):
        if (picks[i] in repair and picks[i] == left+gap
                and ((branch == "O-low" and kind in ("B","D"))
                     or (branch == "H-low" and kind == "early"))):
            picks[i] = right-gap
            result["early_switches"] += 1
    if len(set(picks)) != len(picks) or reserved.intersection(picks):
        result["status"] = "private repair collision"
        multiplicity = Counter(picks)
        result["collisions"] = [i for i,p in enumerate(picks)
                                if p in endpoints or p in buds or multiplicity[p] > 1]
        return None,result
    graph = [(left,right,p) for (left,right,_,_),p in zip(framed,picks,strict=True)]
    graph[start+1:start+1] = grafts
    if physical[0] == "L":
        graph = [tuple(ceiling-a for a in row) for row in graph]
    graph_check(m,word,graph)
    TABLE["base"]["audit"](graph,word)
    if run_hall and hall:
        raise ValueError("literal witness contradicts Hall obstruction")
    return graph,result
