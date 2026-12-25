"""Replace a pendant in a repeated run by a prescribed late Skolem row."""
from pathlib import Path
from random import Random
from runpy import run_path


local = Path(__file__).resolve().parent
last = run_path(str(local/"ordinary_critical_repair.py"))
old, audit = last["old"], last["audit"]


def build(m, original, layout, turn=False):
    c = 2*m-1
    index = m-1
    v = original[:index]+original[index+1:]
    if v[c-1:c+2] != "RLR" or original[index-1:index+1] != "LL":
        raise ValueError("relocation does not identify the prescribed pendant")
    is_table = layout == "table12"
    if is_table:
        rows = old["base"]["support"]["ordinary_rows"](m,0)
        j0 = m+1
        remove = c+1+j0
        w = v
        if turn:
            W,g,kind=rows[m-1]
            rows[m-1]=(W-1,g,kind)
    else:
        rows=old["davies"]["raw"](m)
        j0 = (5*m)//6
        remove = c+2+j0
        w=v.translate(str.maketrans("LR","RL"))
    W,g,_ = rows.pop(remove)
    visits=old["frame"](rows,w)
    # The two original equal moves met at the same vertex in both layouts.
    anchor=visits[index-1][1 if is_table else 0]
    add = (anchor,anchor-g,anchor-W) if is_table else (anchor,anchor+g,anchor+W)
    u=visits[c if is_table else c+1][0]
    graph=[]
    switched=0
    for i,(left,right,gap,kind) in enumerate(visits):
        if kind=="unit":
            if not is_table:
                tip=1 if w[0]=="L" else 12*m-1
            elif turn:
                tip=left-1 if w[i-1]=="L" else right+1
            else:
                tip=left+1 if w[i]=="L" else right-1
        elif kind=="early":
            low=left+gap
            if low<=u+2*m-2 and (is_table or low!=add[1]):
                tip=low
            else:
                tip=right-gap
                switched+=int(not is_table and low==add[1] and low<=u+2*m-2)
        elif kind=="late":
            if is_table and left+gap==add[2]:
                tip=right-gap
                switched+=1
            else:
                tip=left+gap
        else:
            tip=right-gap
        graph.append((left,right,tip))
    graph.insert(index,add)
    return graph,switched


if __name__=="__main__":
    rng=Random(331166)
    for m in (54, 501, 1200):
        totals={}
        for j in range(192):
            w=last["sample_half"](m,rng,True)+"R"+last["sample_half"](m,rng,True)[::-1]
            if not last["residual"](m,w):
                raise ValueError("lost residual control")
            i,c=2*(m//3)-1,2*m-1
            v=w[:m-1]+w[m:]
            if v[i:c].count("L") != 2*(m//3)-1 or (5*m+1)%3 == 0:
                raise ValueError("compressed suffix or graft congruence")
            for name,turn in (("table12",False),("davies",False)):
                G,switched=build(m,w,name,turn)
                try:
                    audit(G,w)
                except ValueError:
                    continue
                key=(name,turn,switched)
                totals[key]=totals.get(key,0)+1
                break
            else:
                totals["uncovered"]=totals.get("uncovered",0)+1
        if totals.get("uncovered",0):
            raise ValueError(("both constructions failed",m,totals))
        print(m,totals)
