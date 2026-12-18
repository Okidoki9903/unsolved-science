"""Disperse a bounded relocation among distinct joints of one color."""
from collections import Counter, defaultdict
from itertools import combinations, groupby
from pathlib import Path
from runpy import run_path

SINGLE = run_path(str(Path(__file__).resolve().parent.parent/"relocated_two.py"))
CORE = SINGLE["TABLE"]["base"]


def run_sites(word, m, color, scale=100):
    """Eligible starts in the open window (m-2m/scale, m-m/scale)."""
    pos = 0
    for letter, group in groupby(word):
        length = sum(1 for _ in group)
        if letter == color and length >= 2 and (scale-2)*m < scale*pos < (scale-1)*m:
            yield pos
        pos += length


def select_sites(m, word, color, d, isolated, scale=100):
    sites = list(run_sites(word, m, color, scale))
    c = 2*m
    if not isolated or color != word[c+d]:
        return sites[:d]
    # Hilton fixes its center to L. Removed L moves leave all right spans unchanged.
    physical = CORE["orient"](word,c+d,"L")
    buckets = defaultdict(list)
    right_moves = 0
    eligible = set(sites)
    for pos, move in enumerate(physical[:m-2]):
        if pos in eligible:
            anchor = 12*m+7-right_moves-2*(physical[0]=="R")
            buckets[anchor%3].append(pos)
        right_moves += move=="R"
    return max(buckets.values(),key=len,default=[])[:d]


def choose_grafts(m, family, high, anchors, table):
    d = len(anchors)
    offset = 2*m+1 if family=="O" else 2*m+2
    begin = 5*m//6 if family=="H" and not high else m
    residue = next(r for r in range(3) if (4*m+2+r)%3)
    chosen, tips, grafts = set(), set(), []
    tip_rejections = 0
    for anchor in anchors:
        for j in range(begin,min(begin+16*d+2,2*m-1)):
            if family=="H" and high and j%3!=residue:
                continue
            index = offset+j
            if index in chosen:
                continue
            width,gap,_ = table[index]
            if high:
                pair = anchor-gap,anchor-width
            elif family=="H":
                pair = anchor+gap,anchor+width
            else:
                pair = anchor+width-gap,anchor+width
            if not tips.isdisjoint(pair):
                tip_rejections += 1
                continue
            triple = anchor,*pair
            edges = sorted(abs(a-b) for a,b in combinations(triple,2))
            if edges != [gap,width-gap,width]:
                raise ValueError("withheld edge inventory")
            tips.update(pair)
            chosen.add(index)
            grafts.append(triple)
            break
        else:
            raise ValueError("bounded donor search exhausted")
    return grafts,chosen,tips,tip_rejections


def check_degrees(graph, word):
    shared = [(set(a)&set(b)).pop() for a,b in zip(graph,graph[1:])]
    joints = [label for label,_ in groupby(shared)]
    degrees = Counter(v for row in graph for v in row)
    expected = [2*(len(list(run))+1) for _,run in groupby(word)]
    if [2*degrees[v] for v in joints] != expected:
        raise ValueError("prescribed cut-degree order")
    if {v for v,k in degrees.items() if k>1} != set(joints):
        raise ValueError("extra cut vertex")


def construct(m, word, sites, family):
    d = len(sites)
    k,c = (2*m-1)//3,2*m
    if (len(word)!=4*m+1 or d not in (12,13) or sites!=sorted(set(sites))
            or any(not k<b<m-2 or word[b-1]==word[b] or word[b]!=word[b+1] for b in sites)
            or len({word[b] for b in sites})!=1):
        raise ValueError("use 12 or 13 distinct starts of repeat runs of one color, before the unit")
    table = SINGLE["source_rows"](m,family)
    deleted = set(sites)
    reduced = "".join(letter for i,letter in enumerate(word) if i not in deleted)
    physical = CORE["orient"](reduced,c+1 if family=="O" else c,
                              "R" if family=="O" else "L")
    high = physical[sites[0]]=="L"
    if family=="H" and physical[c-1:c+2]!="RLR":
        raise ValueError("Hilton requires an isolated center")
    front = CORE["frame"](table[:m],physical[:m-1])
    locs = [site-i for i,site in enumerate(sites)]
    anchors = [front[i][int(high)] for i in locs]
    if len(set(anchors))!=d or any(front[i+1][int(high)]!=a for i,a in zip(locs,anchors,strict=True)):
        raise ValueError("the marked rails are not distinct retained joints")
    if family=="H" and high and len({a%3 for a in anchors})!=1:
        raise ValueError("high Hilton rails require a common residue")
    grafts,chosen,tips,tip_rejections = choose_grafts(m,family,high,anchors,table)
    framed = CORE["frame"]([row for i,row in enumerate(table) if i not in chosen],physical)
    ceiling = 12*m+7
    hole = 1 if physical[0]=="L" else ceiling-1
    reserved = {v for l,r,_,_ in framed for v in (l,r)} | {hole}
    if reserved & tips:
        raise ValueError("graft tip hits a rail or the hook")
    picks,blocked = SINGLE["core_choices"](m,physical,family,framed)
    evidence = {"branch":family+("-high" if high else "-low"),"blocked":blocked,
                "d":d,"anchors":anchors,"donor_rows":sorted(chosen),
                "tip_rejections":tip_rejections,"reflected":physical[0]=="L",
                "late_switches":0,"early_switches":0}
    if blocked:
        return None,evidence
    changed = set(tips)
    for i,(l,r,g,part) in enumerate(framed):
        if part=="late" and picks[i] in tips and (family=="H")==high:
            picks[i] = r-g if family=="H" else l+g
            changed.add(picks[i])
            evidence["late_switches"] += 1
    for i,(l,r,g,part) in enumerate(framed):
        regular = part in (("B","D") if family=="O" else ("early",))
        if not high and regular and picks[i]==l+g and picks[i] in changed:
            picks[i] = r-g
            evidence["early_switches"] += 1
    if len(set(picks))!=len(picks) or (reserved|tips).intersection(picks):
        raise ValueError("private-label repair left a collision")
    inserts = dict(zip(locs,grafts,strict=True))
    graph = []
    for i,((l,r,_,_),p) in enumerate(zip(framed,picks,strict=True)):
        graph.append((l,r,p))
        if i in inserts:
            graph.append(inserts[i])
    if physical[0]=="L":
        graph = [tuple(ceiling-v for v in row) for row in graph]
    SINGLE["graph_check"](m,word,graph)
    CORE["audit"](graph,word)
    check_degrees(graph,word)
    return graph,evidence


def dispatch(m, word, scale=100):
    if len(word)!=4*m+1 or set(word)-{"L","R"}:
        raise ValueError("expect the complete LR move word")
    c = 2*m
    d = 12 if word[c+12]==word[c+13] else 13
    isolated = word[c+d]!=word[c+d+1]
    log = []
    for color in "LR":
        sites = select_sites(m,word,color,d,isolated,scale)
        if len(sites)<d:
            continue
        for family in ("O","H") if isolated else ("O",):
            graph,evidence = construct(m,word,sites,family)
            log.append(evidence)
            if graph is not None:
                return graph,log
    return None,log


def word_from_runs(lengths):
    return "".join("LR"[i%2]*s for i,s in enumerate(lengths))
