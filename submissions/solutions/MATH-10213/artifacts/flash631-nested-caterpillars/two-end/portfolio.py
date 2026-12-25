"""Matching and terminal-fan placements for two decorated end joints."""

from collections import deque
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from runpy import run_path

HERE=Path(__file__).resolve().parent
ARTIFACT=HERE.parent
PATH=run_path(str(ARTIFACT/"density"/"path_density.py"))
DAVIES=run_path(str(ARTIFACT/"alternating"/"alternating_davies.py"))
HILTON=run_path(str(ARTIFACT/"density"/"density_one_two.py"))
SHIFTED=run_path(str(ARTIFACT/"density"/"density_one_three.py"))
audit=PATH["audit"]


def near_two(m, family):
    if family == "O":
        pairs = [(8*m+5,4*m+2)]
        pairs += [(8*m+4-i,4*m+1-2*i) for i in range(1,m)]
        unit = m
        pairs += [(7*m+4,1)]
        pairs += [(7*m+3-i,2*m+1-2*i) for i in range(1,m)]
        pairs += [(6*m+3,2*m+1),(6*m+2,4*m+1)]
        pairs += [(4*m+2-i,4*m+2-2*i) for i in range(1,2*m+1)]
        return [(4*m+2+q,g) for q,g in pairs], unit
    if family == "H0":
        pairs = [(8*m+5,2*m+3)]
        pairs += [(8*m+4-i,4*m+1-2*i) for i in range(1,m-1)]
        unit = m-1
        pairs += [(7*m+5,1)]
        pairs += [(8*m+3-i,4*m+1-2*i) for i in range(m,2*m)]
        pairs += [(6*m+3,4*m+1)]
        pairs += [(4*m+3-j,4*m+2-2*j) for j in range(2*m+1)]
        return [(4*m+2+q,g) for q,g in pairs], unit
    rows = [(w,g) for w,g,_ in HILTON["raw"](m)]
    return rows, m-2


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


def shifted_neighbor(s):
    rows=[(12*s-2,2,"unit A"),(12*s-5,4*s-2,"early B")]
    rows.extend((12*s-4-i,4*s-1-2*i,"regular") for i in range(2,s))
    rows.append((11*s-4,1,"unit C"))
    rows.extend((12*s-5-i,4*s-1-2*i,"regular") for i in range(s+1,2*s-1))
    rows.extend(((10*s-4,4*s-1,"H"),(10*s-5,4*s-3,"F"),(8*s-2,2*s-1,"K")))
    rows.extend((8*s-3-j,4*s-2-2*j,"late") for j in range(1,2*s-2))
    return rows


def word(n, a, b):
    middle=n-1-a-b
    if min(a,b)<1 or middle<0:
        raise ValueError("invalid run lengths",n,a,b)
    return "L"*a+("RL"*((middle+1)//2))[:middle]+("L" if middle%2 else "R")*b


@lru_cache
def pair_tables(n):
    m,r=divmod(n,4)
    tables={}
    if r in (0,1) and m>=2:
        tables["reverse Bang" if r else "reverse Skolem"]=PATH["ordinary_rows"](m,r)
    if r==0 and m>=2:
        table=[(12*m-i,4*m-2*i,"early") for i in range(2*m)]
        table += [(10*m,4*m-1,"H"),(8*m-1,2*m-1,"F")]
        table += [(8*m-1-j,4*m-1-2*j-2*(j>=m),"late") for j in range(1,2*m-2)]
        tables["Skolem"]=table+[(5*m+1,1,"Z")]
        tables["Davies"]=DAVIES["raw"](m)
    if r==1 and m>=2:
        table=[(12*m+3-j,4*m-2*j,"early") for j in range(2*m)]
        table += [(10*m+3,4*m+1,"H"),(8*m+2,2*m-1,"F")]
        table += [(8*m+2-a,4*m+1-2*a,"late") for a in range(1,m+1)]
        table += [(7*m+2-b,2*m-1-2*b,"late") for b in range(1,m-1)]
        tables["Bang"]=table+[(5*m+3,1,"Z")]
    if r==2 and m>=2:
        for name in ("O","H0","H"):
            if m==2 and name=="H":
                continue
            rows,unit=near_two(m,name)
            tables[name]=[(w,g,"unit" if i==unit else ("K" if i==2*m+1 else "row"))
                          for i,(w,g) in enumerate(rows)]
    if r==3 and m>=2:
        s=m+1
        tables["shifted O"]=SHIFTED["okeefe"](s)
        tables["shifted Bang"]=SHIFTED["bang"](s)
        tables["shifted neighbor"]=shifted_neighbor(s)
        tables["direct O"]=[(12*s-2,4*s-1,"A")]
        tables["direct O"] += [(12*s-3-i,4*s-2-2*i,"early") for i in range(1,2*s-1)]
        tables["direct O"] += [(10*s-2,4*s-2,"H"),(8*s-2,2*s-1,"F")]
        tables["direct O"] += [(8*s-2-j,4*s-1-2*j-2*(j>=s),"late") for j in range(1,2*s-2)]
        tables["direct O"] += [(5*s,1,"Z")]
        tables["Hilton three"]=[(12*m+10,2*m+1,"A")]
        tables["Hilton three"] += [(12*m+8-j,4*m+1-2*j-2*(j>=m),"early") for j in range(2*m-1)]
        tables["Hilton three"] += [(10*m+8,4*m+3,"H"),(9*m+8,1,"C")]
        tables["Hilton three"] += [(8*m+6-j,4*m+2-2*j,"late") for j in range(2*m+1)]
    for name,rows in tables.items():
        slots=sorted(x for w,g,_ in rows for x in (w-n-g,w-n))
        required=list(range(1,2*n+(r<2)))+([2*n+1] if r>=2 else [])
        if slots!=required or sorted(g for _,g,_ in rows)!=list(range(1,n+1)):
            raise ValueError("invalid normal pairing",n,name)
    return tables


def placements(anchor, width, gap):
    for inner in (gap,width-gap):
        for x in (0,inner,width):
            yield tuple(sorted(anchor+y-x for y in (0,inner,width) if y!=x))


def construct(n, moves, table, turn=-1, withheld=()):
    cap=tuple(table[i] for i in withheld)
    omit=set(withheld)
    keep=[(w-(i==turn),g,tag) for i,(w,g,tag) in enumerate(table) if i not in omit]
    word0=moves[:len(keep)-1]
    framed=PATH["frame"](keep,word0)
    maximum=3*n+(n%4>=2)
    if keep[0][0]!=maximum:
        return None
    hole=(1 if moves[0]=="L" else maximum-1) if n%4>=2 else -1
    endpoints={v for l,r,_,_ in framed for v in (l,r)}
    if hole in endpoints:
        return None
    endpoints.add(hole)
    opts=[]
    for i,(l,r,g,_) in enumerate(framed):
        if i==turn-sum(j<turn for j in withheld) and turn>=0:
            candidates=[l-1 if word0[i-1]=="L" else r+1]
        else:
            candidates=[l+g,r-g]
        choices=list(dict.fromkeys(v for v in candidates if v not in endpoints and 0<=v<=maximum))
        if not choices:
            return None
        opts.append(choices)
    if cap:
        if not word0 or moves[len(word0)-1:] != moves[-1]*(len(cap)+1):
            return None
        l,r,_,_=framed[-1]
        anchor=r if moves[-1]=="L" else l
    else:
        anchor=0

    def add_cap(caps, occupied):
        if len(caps)==len(cap):
            options=[[v for v in row if v not in occupied] for row in opts] if cap else opts
            selected,_=choose(options)
            if selected is None:
                return None
            return [(l,r,selected[i]) for i,(l,r,_,_) in enumerate(framed)]+caps
        width,gap,_=cap[len(caps)]
        for x,y in placements(anchor,width,gap):
            if 0<=x<y<=maximum and x not in occupied and y not in occupied:
                graph=add_cap(caps+[(anchor,x,y)],occupied|{x,y})
                if graph is not None:
                    return graph
        return None

    graph=add_cap([],endpoints)
    if graph is not None:
        if n%4>=2 and moves[0]=="L":
            graph=[tuple(maximum-v for v in row) for row in graph]
        audit(graph,moves)
    return graph


def schedules(n,table,terminal):
    units=[i for i,(w,g,_) in enumerate(table)
           if 0<i<n-1 and g==1 and table[i-1][0]-w>=1 and w-table[i+1][0]>=2]
    for i in (-1,*units):
        yield i,()
    if terminal<2:
        return
    indices=[n-1]
    indices += [i for i,(w,g,tag) in enumerate(table)
                if 1<=i<n-1 and (tag in ("F","middle","Z","K") or g==1)]
    for i in sorted(set(indices)):
        yield -1,(i,)
    if terminal>=3:
        for chosen in combinations(sorted(set(indices)),2):
            yield -1,chosen


def solve(n,a,b,use_caps=True):
    w=word(n,a,b)
    tables=pair_tables(n)
    for ncap in range(3 if use_caps else 1):
        for name,table in tables.items():
            for reverse, moves in enumerate((w,w[::-1])):
                terminal=a if reverse else b
                for turn, cap in schedules(n,table,terminal):
                    if len(cap)!=ncap:
                        continue
                    graph=construct(n,moves,table,turn,cap)
                    if graph is not None:
                        return (name,reverse,turn,cap),graph
    return None,None
