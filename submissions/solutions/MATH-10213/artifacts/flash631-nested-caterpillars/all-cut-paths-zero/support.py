'''Ordinary pairings, endpoint frames, matching and literal scoring.

The row formulas are from the earlier reversed Skolem, direct Skolem and Davies
constructions. Read the proofs and primary attributions in README.md.
'''
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, groupby


def ordinary_rows(m, residue):
    early = [(12*m-i, 4*m-3-2*i, "early") for i in range(m-1)]
    early.append((11*m+1, 1, "unit"))
    early += [(12*m-1-i, 4*m-3-2*i, "early") for i in range(m,2*m-2)]
    return early + [(10*m+1, 2*m-1, "middle"), (10*m, 4*m-1, "large")] + [
        (8*m+1-j, 4*m-2*j, "late") for j in range(2*m)]


def frame(rows, word):
    if len(word)+1 != len(rows):
        raise ValueError("move count")
    left = 0
    right = rows[0][0]
    out = []
    for i,(width,gap,part) in enumerate(rows):
        if i and word[i-1] == "L":
            left = right-width
        else:
            right = left+width
        out.append((left,right,gap,part))
    return out


def orient(word, index, letter):
    return word if word[index] == letter else word.translate(str.maketrans("LR","RL"))


def audit(triples,word):
    n = len(triples)
    near = n%4 >= 2
    labels = set()
    differences = Counter()
    positions = []
    gaps = []
    joints = []
    for i,row in enumerate(triples):
        previous = set(row) & labels
        if len(previous) != int(i>0):
            raise ValueError(("intersection",n,i,row,word))
        if i:
            joint, = previous
            if joint not in triples[i-1]:
                raise ValueError("nonconsecutive intersection")
            joints.append(joint)
        labels.update(row)
        d = sorted(abs(a-b) for a,b in combinations(row,2))
        differences.update(d)
        gaps.append(d[0])
        positions.extend([d[1]-n,d[2]-n])
    measured = [len(list(g)) for _,g in groupby(joints)]
    desired = [len(list(g)) for _,g in groupby(word)]
    required = list(range(1,3*n)) + [3*n+near]
    if (len(labels) != 2*n+1 or min(labels)!=0 or max(labels)!=required[-1]
            or (near and 3*n in labels) or differences!=Counter(required)
            or sorted(gaps)!=list(range(1,n+1))
            or sorted(positions)!=list(range(1,2*n))+[2*n+near]
            or len(set(joints)) != len(measured) or measured not in (desired,desired[::-1])):
        raise ValueError(("label or incidence spectrum",n,word))


def davies_rows(m):
    rows = [(12*m, 1, "unit")]
    rows.extend((12*m-1-i, 4*m-1-2*i, "early") for i in range(1,m))
    rows.append((11*m-1, 4*m-1, "H"))
    rows.extend((12*m-1-i, 4*m-2*i, "early") for i in range(m+1,2*m))
    rows.extend(((10*m-1,4*m,"J"), (8*m,2*m,"F")))
    rows.extend((8*m-j-int(j>=m), 4*m-2*j-int(j>=m), "late") for j in range(1,2*m-1))
    return rows


def placed(m,word,turn):
    c = 2*m-1
    word = orient(word,c,"L")
    rows = ordinary_rows(m,0)
    if turn:
        width,_,role = rows[m-1]
        rows[m-1] = (width-1,1,role)
    visits = frame(rows,word)
    middle_left = word[c-1]=="L"
    limit = visits[c+1][0]-1-int(middle_left)
    triangles = []
    for i,(left,right,gap,part) in enumerate(visits):
        if part=="early":
            p = left+gap if left+gap<=limit else right-gap
        elif part=="unit":
            if turn:
                p = left-1 if word[i-1]=="L" else right+1
            else:
                p = left+1 if word[i]=="L" else right-1
        elif part=="large" or (part=="middle" and not middle_left):
            p = right-gap
        else:
            p = left+gap
        if part=="middle" and not middle_left and any(p==q for _,_,q in triangles):
            return None
        triangles.append((left,right,p))
    return triangles


def davies_high(m,w):
    visits=frame(davies_rows(m),w)
    u=visits[2*m][0]
    out=[]
    for l,r,g,kind in visits:
        if kind=="unit":
            p=1 if w[0]=="L" else 12*m-1
        elif kind=="early":
            p=l+g if l+g<=u+2*m-2 else r-g
        elif kind=="late":
            p=l+g
        else:
            p=r-g
        out.append((l,r,p))
    return out


def repair(m, w):
    graph = davies_high(m,w)
    idx = 2*m+1
    tip = graph[idx][2]
    if all(t != tip for _,_,t in graph[:idx]):
        return graph, "original"
    rows = frame(davies_rows(m),w)
    l,r,g,_ = rows[idx]
    low = l+g
    graph[idx] = (l,r,low)
    for j in range(idx+1,len(rows)):
        if graph[j][2] == low:
            l,r,g,_ = rows[j]
            graph[j] = (l,r,r-g)
            return graph, "late switch"
    return graph, "middle switch"


def turn_middle(m, word):
    center = 2*m-1
    word = orient(word, center-1, "L")
    if word[center-2] != "L":
        raise ValueError("the two moves preceding the center must agree")
    rows = ordinary_rows(m, 0)
    middle = rows.pop(center-1)
    width, gap, _ = middle
    rows.insert(center, (width-gap, gap, "turned"))
    visits = frame(rows, word)
    first_after_jump = visits[center][0]
    graph = []
    for i, (left, right, gap, kind) in enumerate(visits):
        if kind == "turned":
            tip = left-gap
        elif kind == "early":
            tip = left+gap if left+gap < first_after_jump else right-gap
        elif kind == "unit":
            tip = left+1 if word[i] == "L" else right-1
        elif kind == "large":
            tip = right-gap
        else:
            tip = left+gap
        graph.append((left, right, tip))
    return graph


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



@lru_cache(None)
def tables(m):
    n=4*m
    direct=[(12*m-i,4*m-2*i,"early") for i in range(2*m)]
    direct += [(10*m,4*m-1,"large"),(8*m-1,2*m-1,"middle")]
    direct += [(8*m-1-j,4*m-1-2*j-2*(j>=m),"late") for j in range(1,2*m-2)]
    direct += [(5*m+1,1,"terminal")]
    options=(ordinary_rows(m,0),direct,davies_rows(m))
    for rows in options:
        slots=sorted(v for w,g,_ in rows for v in (w-n-g,w-n))
        gaps=sorted(g for _,g,_ in rows)
        if slots!=list(range(1,2*n+1)) or gaps!=list(range(1,n+1)):
            raise ValueError("invalid ordinary pairing",m)
    return options


def matching(m,word):
    for moves in (word,word[::-1]):
        for rows in tables(m):
            turned=[i for i,(w,g,_) in enumerate(rows)
                    if 0<i<len(rows)-1 and g==1
                    and rows[i-1][0]-w>=1 and w-rows[i+1][0]>=2]
            for unit in [-1,*turned]:
                framed=frame([(w-(j==unit),g,kind)
                              for j,(w,g,kind) in enumerate(rows)],moves)
                ends={v for l,r,_,_ in framed for v in (l,r)}
                options=[]
                for i,(l,r,g,_) in enumerate(framed):
                    labels=(l-1 if moves[i-1]=="L" else r+1,) if i==unit else (l+g,r-g)
                    options.append([v for v in dict.fromkeys(labels) if v not in ends])
                if any(not vals for vals in options):
                    continue
                tips,_=choose(options)
                if tips is not None:
                    graph=[(l,r,tips[i]) for i,(l,r,_,_) in enumerate(framed)]
                    audit(graph,word)
                    return graph
    return None
