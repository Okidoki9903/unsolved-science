'''Central run relocation with no bound on the run length.'''
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
CORE = run_path(str(HERE.parent / "support.py"))
BASE, FLIP = CORE, CORE["FLIP"]


def central_lengths(word):
    c = len(word)//2
    a = 0
    while c-1-a >= 0 and word[c-1-a] == "L":
        a += 1
    d = 0
    while c+d < len(word) and word[c+d] == "L":
        d += 1
    return a, d


def place(m, word, drops):
    c = 2*m
    a,d = central_lengths(word)
    if not a >= d > 0 or len(set(drops)) != d:
        raise ValueError("invalid central splice",m,a,d,drops)
    work = (word[:c]+word[c+d:]).translate(FLIP)
    if work[c-1:c+1] != "RL":
        raise ValueError("central splice must change direction")
    pairing = [(12*m+4-p,g,kind) for p,g,kind in BASE["parts"](m)]
    omit = {c+1+z for z in drops}
    if not all(0 <= z < 2*m for z in drops):
        raise ValueError("only late donors are allowed")
    frame = []
    left,right = 0,12*m+3
    kept = [row for i,row in enumerate(pairing) if i not in omit]
    for i,(width,gap,kind) in enumerate(kept):
        if i and work[i-1]=="L":
            left = right-width
        else:
            right = left+width
        frame.append((left,right,gap,kind))
    u = frame[c][0]
    donors = [(u,u+pairing[i][1],u+pairing[i][0]) for i in sorted(omit)]
    donor_lows = {row[1] for row in donors}
    graph = []
    for i,(left,right,gap,kind) in enumerate(frame):
        low,high = left+gap,right-gap
        tip = low
        if (kind=="early" and (low > u+2*m-2 or low in donor_lows)
                or kind=="large" or (kind=="unit" and work[i]=="R")):
            tip = high
        graph.append((left,right,tip))
    graph[c:c] = donors
    try:
        BASE["audit"](graph,word)
    except ValueError:
        return None
    return graph


def constructive(m, word, wide=False):
    '''Try the proved terminal blocks and one adjustable interior row.'''
    for reading in (word,word[::-1]):
        a,d = central_lengths(reading)
        if not a >= d > 0 or a+d > m+1:
            continue
        if a>d:
            drops = tuple(range(2*m-d,2*m))
            graph = place(m,reading,drops)
            if graph is not None:
                return graph,("unequal",drops)
        else:
            tail = tuple(range(2*m-d+1,2*m))
            bound = min(2*m-d,(3*m-1)//2)
            if wide:
                bound = 2*m-d
            for z in range(m+1,bound+1):
                drops = (z,*tail)
                graph = place(m,reading,drops)
                if graph is not None:
                    return graph,("symmetric",drops)
    return None,None
