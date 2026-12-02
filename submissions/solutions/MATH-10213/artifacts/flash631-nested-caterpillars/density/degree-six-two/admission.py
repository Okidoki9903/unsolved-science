"""Exact no-triple interval DP for the O'Keefe and traded Hilton core rails."""
from pathlib import Path
from runpy import run_path

SINGLE=run_path(str(Path(__file__).with_name("pairings.py")))["SINGLE"]
# States 0..3 store the last two bits, states 4,5 one bit, and state 6 no bits.
STEP = ((-1,1),(2,3),(0,1),(2,-1),(0,1),(2,3),(4,5))
EMPTY = 6


def legal(pins,i,s):
    return tuple((b,v) for b,v in enumerate(STEP[s])
                 if v>=0 and (i not in pins or pins[i]==b))


def reachable(length,pins):
    states = [{EMPTY}]
    for i in range(length):
        states.append({v for s in states[-1] for _,v in legal(pins,i,s)})
    return states


def backward(weights,pins,lo,hi,object_bit,targets,choose):
    """Extremal sum on every subinterval [i,hi), with prescribed end states."""
    rows = [None]*(hi-lo+1)
    rows[-1] = [0 if s in targets else None for s in range(7)]
    for i in range(hi-1,lo-1,-1):
        following = rows[i-lo+1]
        values = []
        for s in range(7):
            options = [following[v]+weights[i]*(b==object_bit)
                       for b,v in legal(pins,i,s) if following[v] is not None]
            values.append(choose(options) if options else None)
        rows[i-lo] = values
    return rows


def front_extrema(weights,pins,forward,stop,target,choose):
    by_start = backward(weights,pins,0,stop,1,{target},choose)
    answer = []
    for i,row in enumerate(by_start):
        choices = [row[s] for s in forward[i] if row[s] is not None]
        answer.append(choose(choices) if choices else None)
    return answer


def core_margin(m,family,turned,donor,center):
    """Return worst rail margins and a safe bound for Hilton's F margin.

    Donor is an original late index, or None for the full table.
    Bits encode physical L as 1 and physical R as 0.
    """
    original = SINGLE["source_rows"](m,family)
    if donor is not None:
        withheld = 2*m+(1 if family=="O" else 2)+donor
    else:
        withheld = -1
    table = [(w-int(kind=="C" and turned),g,kind)
             for i,(w,g,kind) in enumerate(original) if i!=withheld]
    weights = [a[0]-b[0] for a,b in zip(table,table[1:])]
    c = 2*m
    if family=="O":
        F = c+1
        pins = {c:center,c+1:0}
        tailbit = 1
    else:
        F = c
        pins = {c-1:0,c:1,c+1:0}
        tailbit = 0
    n = len(weights)
    forward = reachable(n,pins)
    tail = backward(weights,pins,F,n,tailbit,range(4),max)[0]
    results = {"rail":None,"above_F":None,"last_forced":None,"late_E":None}
    for state in forward[F]:
        B = tail[state]
        if B is None:
            continue
        upper = front_extrema(weights,pins,forward,F,state,max)
        lower = front_extrema(weights,pins,forward,F,state,min) if family=="H" else None
        if family=="O" and center:
            # With E->F left, E uses its low. It must exceed the final left rail.
            margin = 2*m+1-weights[c]-B
            current = results["late_E"]
            if current is None or margin<current:
                results["late_E"]=margin
        for i,(W,g,kind) in enumerate(table[:F]):
            A = upper[i]
            if A is None or kind not in (("B","D") if family=="O" else ("early",)):
                continue
            if family=="O":
                if A+B<g:
                    continue
                # Agreeing center means E is H+1, so demand strictly more.
                margin = (W-g)-table[F+1][0]-A-int(not center)
            else:
                amin = lower[i]
                ceiling = g-2*m+2
                if amin is None or amin>ceiling:
                    continue
                margin = table[F][0]-B-(W-g)+amin
                lower_F = (W-g)-(table[F][0]-table[F][1])-min(A,ceiling)
                candidate = (lower_F,i,state)
                if results["above_F"] is None or candidate<results["above_F"]:
                    results["above_F"]=candidate
            candidate = (margin,i,state)
            if results["rail"] is None or candidate<results["rail"]:
                results["rail"]=candidate
            current = results["last_forced"]
            if current is None or i>current:
                results["last_forced"]=i
    return results


def hilton_original(m,turned):
    """Sufficient original-Hilton margins for each regular right choice."""
    c=2*m
    table=[(12*m+7,2*m+3,"A")]
    table.extend((12*m+6-i,4*m+1-2*i,"early") for i in range(1,m-1))
    table.append((11*m+7-int(turned),1,"C"))
    table.extend((12*m+5-i,4*m+1-2*i,"early") for i in range(m,c))
    table.append((10*m+5,4*m+1,"F"))
    table.extend((8*m+5-j,4*m+2-2*j,"late") for j in range(2*m+1))
    weights=[a[0]-b[0] for a,b in zip(table,table[1:])]
    pins={c:0}
    N=len(weights)
    reach=reachable(N,pins)
    tail=backward(weights,pins,c,N,1,range(4),max)[0]
    found=[]
    for end in reach[c]:
        if tail[end] is None:
            continue
        upp=front_extrema(weights,pins,reach,c,end,max)
        for i,(W,g,part) in enumerate(table[:c]):
            if part!="early" or upp[i] is None:
                continue
            # The raw no-three lower bound on the early left rail suffices.
            low_can_equal_A=i//3+g<=2*m+3
            if g<=upp[i]+tail[end] or low_can_equal_A:
                found.append((W-g-table[c+1][0]-upp[i],i,end))
    return min(found)


def admission(m):
    failures = []
    minimum = {}
    cases = 0
    for f in ("O","H"):
        for j in (None,m,m+1,m+2,*([5*m//6] if f=="H" else [])):
            for turned in (False,True):
                for center in ((0,1) if f=="O" else (1,)):
                    found = core_margin(m,f,turned,j,center)
                    cases += 1
                    for key in ("rail","above_F","late_E"):
                        value = found[key]
                        if value is None:
                            continue
                        number = value[0] if isinstance(value,tuple) else value
                        loc = (number,j if j is not None else -1,turned,center)
                        name = f+" "+key
                        if name not in minimum or loc<minimum[name]:
                            minimum[name]=loc
                        if number<=0:
                            failures.append((name,j,turned,center,value))
                    if f=="H" and found["last_forced"] is not None and found["last_forced"]>=m-2:
                        failures.append(("H forced past unit",j,turned,center,found["last_forced"]))
    return {"m":m,"cases":cases,"minimum":minimum,"exceptions":failures}
