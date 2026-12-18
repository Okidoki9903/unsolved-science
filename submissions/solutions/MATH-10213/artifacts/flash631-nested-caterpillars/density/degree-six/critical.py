"""Necessary collisions for the five nested interval layouts in SMALL.md."""
from z3 import And, Int, Or, SolverFor, sat, unsat


def second_pairing(s):
    n = 4*s-1
    rows = [(12*s-2,2),(12*s-5,4*s-2)]
    rows += [(12*s-4-i,4*s-1-2*i) for i in range(2,s)]
    rows += [(11*s-4,1)]
    rows += [(12*s-5-i,4*s-1-2*i) for i in range(s+1,2*s-1)]
    rows += [(10*s-4,4*s-1),(10*s-5,4*s-3),(8*s-2,2*s-1)]
    rows += [(8*s-3-j,4*s-2-2*j) for j in range(1,2*s-2)]
    for turned in (False,True):
        table = rows.copy()
        if turned:
            width,gap = table[s]
            table[s] = (width-1,-gap)
        spectrum = sorted(x for width,gap in table for x in (width,abs(gap),width-gap))
        if spectrum != [*range(1,3*n),3*n+1] or any(a[0]<=b[0] for a,b in zip(table,table[1:])):
            raise ValueError("second table edge inventory or decreasing widths")


def bang_risk(s, p):
    length = 4*s-2
    center = 2*s-1
    bit = lambda i: p[i+1]-p[i]
    first = bit(0)
    gamma = 1-bit(s)
    extra = 1-bit(2*s)
    last = 1-bit(length-1)
    first_high = 8*s-1+3*first
    terminal = 8*s+p[length]-(2*s-1)+2*first-gamma-extra-2*last
    right = terminal+2*s-3
    # Equality with the first high is repaired whenever the last move is L.
    collisions = [And(terminal == first_high, last == 1)]
    for i in range(2, s):
        forced = 2*i+p[center]-p[i]+1-gamma <= 2*s+1
        high = 8*s-1+i+p[i]+2*first
        collisions.append(And(forced, Or(high >= right, high == terminal)))
    return Or(*collisions)


def first_okeefe_risk(s, p, turned):
    """This input names the central move R."""
    c = 2*s-1
    bit = lambda i: p[i+1]-p[i]
    f = bit(0)
    gamma = bit(s-int(turned))
    bonus = f+gamma+bit(c-1)
    u, last_left = p[c]+bonus, p[-1]+bonus
    k_low, k_high = 2*s-1+2*f, 10*s-3+2*f
    collisions = []
    for i in range(2, 2*s-1):
        if i == s:
            continue
        after = int(i>s)
        left = p[i]+f+after*gamma
        low = left+4*s-1-2*i
        high = left+8*s-2+i-after
        forced = Or(low <= last_left, low == k_low)
        collisions.append(And(forced, Or(high <= u+8*s-2,
                                         And(k_low <= last_left, high == k_high))))
    return Or(*collisions)


def second_okeefe_risk(s, p, turned):
    """This input names move 2s L."""
    h, length = 2*s, 4*s-2
    bit = lambda i: p[i+1]-p[i]
    f = bit(0)
    gamma = bit(s-int(turned))
    v = p[h]+2*f+gamma
    k = v+8*s-4
    right_count = length-h-1-(p[-1]-p[h+1])
    last_right = v+10*s-5-right_count-(1-bit(h+1))
    collisions = []
    for i in range(2, 2*s-1):
        if i == s:
            continue
        after = int(i>s)
        left = p[i]+2*f+after*gamma
        low = left+4*s-1-2*i
        high = left+8*s-3+i-after
        collisions.append(And(low > v+2*s-4, Or(high >= last_right, high == k)))
    return Or(*collisions)


def all_risks(s, p):
    q = [i-x for i,x in enumerate(p)]
    second = Or(*(And(p[2*s+1]-p[2*s] == b,
                      *(second_okeefe_risk(s,p if b else q,turn) for turn in (False,True)))
                  for b in (0,1)))
    return And(bang_risk(s,p), first_okeefe_risk(s,q,False),
               first_okeefe_risk(s,q,True), second)


def solve(s, same):
    length = 4*s-2
    c = 2*s-1
    p = [Int("p"+str(i)) for i in range(length+1)]
    solver = SolverFor("QF_LIA")
    solver.add(p[0]==0, p[c+1]-p[c]==1, p[c]-p[c-1]==int(same))
    solver.add(*(And(0<=p[i+1]-p[i], p[i+1]-p[i]<=1) for i in range(length)))
    solver.add(*(And(1<=p[i+3]-p[i], p[i+3]-p[i]<=2) for i in range(length-2)))
    rev = [p[-1]-p[length-i] if same else i-p[-1]+p[length-i] for i in range(length+1)]
    solver.add(all_risks(s,p), all_risks(s,rev))
    return solver.check()


if __name__ == "__main__":
    for s in range(10,27):
        second_pairing(s)
        answers = tuple(solve(s,same) for same in (False,True))
        if answers != ((sat,sat) if s==10 else (unsat,unsat)):
            raise ValueError((s,answers))
        print(s,*answers,flush=True)
