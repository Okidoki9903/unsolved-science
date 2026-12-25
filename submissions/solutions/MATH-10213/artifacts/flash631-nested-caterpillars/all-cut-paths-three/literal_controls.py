"""Independent row inventories and literal tests of the two finite equal-center repairs."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from random import Random
from runpy import run_path

HERE = Path(__file__).resolve().parent


def pieces(s):
    # A row is (first index, last index, width there, gap there).
    # Within a part the width falls by 1 and its gap by 2 at every step.
    return {
        "shifted O": (
            (0,0,12*s-2,4*s-1),(1,1,12*s-4,2*s-1),
            (2,s-1,12*s-5,4*s-5),(s,s,11*s-3,1),
            (s+1,2*s-2,11*s-5,2*s-3),(2*s-1,2*s-1,10*s-4,4*s-3),
            (2*s,2*s,8*s-2,4*s-2),(2*s+1,4*s-2,8*s-3,4*s-4),
        ),
        "shifted Bang": (
            (0,0,12*s-2,2),(1,1,12*s-5,4*s-4),
            (2,s-1,12*s-6,4*s-7),(s,s,11*s-4,1),
            (s+1,2*s-3,11*s-6,2*s-5),(2*s-2,2*s-2,10*s-3,4*s-3),
            (2*s-1,2*s-1,10*s-4,4*s-5),(2*s,2*s,8*s,4*s-1),
            (2*s+1,2*s+1,8*s-2,4*s-2),(2*s+2,4*s-3,8*s-3,4*s-6),
            (4*s-2,4*s-2,6*s-1,2*s-3),
        ),
        "shifted neighbor": (
            (0,0,12*s-2,2),(1,1,12*s-5,4*s-2),
            (2,s-1,12*s-6,4*s-5),(s,s,11*s-4,1),
            (s+1,2*s-2,11*s-6,2*s-3),(2*s-1,2*s-1,10*s-4,4*s-1),
            (2*s,2*s,10*s-5,4*s-3),(2*s+1,2*s+1,8*s-2,2*s-1),
            (2*s+2,4*s-2,8*s-4,4*s-4),
        ),
        "direct O": (
            (0,0,12*s-2,4*s-1),(1,2*s-2,12*s-4,4*s-4),
            (2*s-1,2*s-1,10*s-2,4*s-2),(2*s,2*s,8*s-2,2*s-1),
            (2*s+1,3*s-1,8*s-3,4*s-3),(3*s,4*s-3,7*s-2,2*s-3),
            (4*s-2,4*s-2,5*s,1),
        ),
    }


def rows(s, name):
    return [(w-i,g-2*i) for a,b,w,g in pieces(s)[name] for i in range(b-a+1)]


def inventory():
    import z3

    s,i,j = z3.Ints("s i j")
    n = 4*s-1
    def coordinates(row, k):
        a,b,w,g = row
        q = w-(k-a)-n
        gap = g-2*(k-a)
        return z3.And(a <= k,k <= b), gap, (q-gap,q)
    for name, parts in pieces(s).items():
        bad = []
        for index, (a,b,w,g) in enumerate(parts):
            adjacent = parts[index+1] if index+1 < len(parts) else None
            bad.extend([a>b, b+1!=(adjacent[0] if adjacent else n)])
            if adjacent:
                bad.append(w-(b-a)<=adjacent[2])
            valid, gap, (p,q) = coordinates(parts[index],i)
            bad.append(z3.And(valid,z3.Or(gap<1,gap>n,p<1,q>2*n+1,p==2*n,q==2*n)))
            for other in parts[index:]:
                more, delta, (x,y) = coordinates(other,j)
                bad.append(z3.And(valid,more,i<j,z3.Or(gap==delta,p==x,p==y,q==x,q==y)))
        solver = z3.SolverFor("QF_LIA")
        solver.set(threads=1,timeout=20000)
        solver.add(s>=8,z3.Or(parts[0][0]!=0,*bad))
        result = solver.check()
        if result != z3.unsat:
            raise ValueError("row inventory not established",name,str(result))
        print(name,"unbounded row inventory UNSAT")


def frame(table, moves):
    left, right = 0, table[0][0]
    visits = []
    if len(table)!=len(moves)+1:
        raise ValueError("wrong move count")
    for i, (width,gap) in enumerate(table):
        visits.append((left,right,gap))
        if i < len(moves):
            shrink = width-table[i+1][0]
            if moves[i]=="L":
                left += shrink
            else:
                right -= shrink
    return visits


def unit(visits, moves, s, turn):
    l,r,_ = visits[s]
    if turn:
        return l-1 if moves[s-1]=="L" else r+1
    return l+1 if moves[s]=="L" else r-1


def reflect_if_needed(s, word, triangles):
    if word[0]=="L":
        return [tuple(12*s-2-x for x in tri) for tri in triangles]
    return triangles


def neighboring(s, word, turn, central_low):
    table = rows(s,"shifted neighbor")
    if turn:
        table[s] = (table[s][0]-1,1)
    visits = frame(table,word)
    c = 2*s
    selected = {}
    for i in (1,c-1,c,c+1):
        l,r,g = visits[i]
        selected[i] = l+g if central_low or i in (1,c+1) else r-g
    fixed = set(selected.values())
    selected.update({0:2 if word[0]=="L" else 12*s-4,s:unit(visits,word,s,turn)})
    switched = 0
    for i,(l,r,g) in enumerate(visits[c+2:],c+2):
        switch = l+g in fixed
        selected[i] = r-g if switch else l+g
        switched += switch
    occupied = set(selected.values()) | {x for l,r,_ in visits for x in (l,r)}
    for i,(l,r,g) in enumerate(visits):
        if i not in selected:
            tip = l+g if l+g not in occupied else r-g
            selected[i] = tip
            occupied.add(tip)
    return reflect_if_needed(s,word,[(l,r,selected[i]) for i,(l,r,g) in enumerate(visits)]),switched


def donated(s, word, turn, d):
    c = 2*s-1
    table = rows(s,"shifted O")
    if turn:
        table[s] = (table[s][0]-1,1)
    moves = word[:c]+word[c+d:]
    visits = frame(table[:-d],moves)
    H = visits[c][1]
    U = visits[-1][0]
    l,r,g = visits[1]
    K = l+g if l+g>U else r-g
    triples = []
    for i,(l,r,g) in enumerate(visits):
        if i==s:
            tip = unit(visits,moves,s,turn)
        elif i==1:
            tip = K
        elif i>c+1 or (2<=i<c and (l+g<=U or l+g==K)):
            tip = r-g
        else:
            tip = l+g
        triples.append((l,r,tip))
    triples[c:c] = [(H,H-W,H-g) for W,g in table[-d:]]
    return reflect_if_needed(s,word,triples)


def prefixes(word):
    p = [0]
    for bit in word:
        p.append(p[-1]+(bit=="L"))
    return p


def controls():
    import z3

    checks = run_path(str(HERE/"symbolic.py"))
    score = run_path(str(HERE/"native.py"))["verify_graph"]
    rng = Random(396215)
    result = Counter()
    for s in (9,12,15):
        c = 2*s-1
        for _ in range(60):
            word = [rng.choice("LR") for i in range(2*c)]
            word[c-1:c+1] = "LL"
            w = "".join(word)
            v = w if w[2*s]=="L" else w.translate(str.maketrans("LR","RL"))
            p = prefixes(v)
            for turn in (0,1):
                for central_low in (0,1):
                    if z3.is_false(z3.simplify(checks["switched_neighbor"](s,p,turn,central_low))):
                        triples,switched = neighboring(s,v,turn,central_low)
                        score(s,w,triples)
                        result["neighbor checked"] += 1
                        result["neighbor checks with actual switches"] += bool(switched)
                    else:
                        result["neighbor declined"] += 1
            alpha = len(w[:c])-len(w[:c].rstrip("L"))
            d = len(w[c:])-len(w[c:].lstrip("L"))
            if alpha<d:
                w,d = w[::-1],alpha
            p = prefixes(w)
            for turn in (0,1):
                if z3.is_false(z3.simplify(checks["donor_risk"](s,p,turn,d))):
                    score(s,w,donated(s,w,turn,d))
                    result["donation checked"] += 1
                else:
                    result["donation declined"] += 1
    if min(result["neighbor checked"],result["donation checked"])<100 or not result["neighbor checks with actual switches"]:
        raise ValueError("insufficient literal controls",result)
    print(dict(result))


if __name__=="__main__":
    parser = ArgumentParser()
    parser.add_argument("--skip-literal",action="store_true")
    args = parser.parse_args()
    inventory()
    if not args.skip_literal:
        controls()
