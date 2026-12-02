"""Hilton's nested 4m+2 construction with a prescribed word of endpoint moves."""
from itertools import combinations, groupby
from random import Random


def hilton(m, word, turn_unit=False):
    """Return a full certificate or the two rows competing for one private label."""
    n=4*m+2
    if m<2 or len(word)!=n-1 or set(word)-{'L','R'}:
        raise ValueError("need m >= 2 and n-1 moves; check small orders literally")
    if word[2*m]=='L':
        word=word.translate(str.maketrans("LR","RL"))
    count=0
    regular=True
    for i,bit in enumerate(word[:2*m],1):
        count+=bit=='L'
        regular &= 20*abs(2*count-i)<=2*m
    regular &= 20*abs(word[2*m+1:].count("L")-m)<=m
    sparse=sum(a==b for a,b in zip(word,word[1:]))<=3
    if not regular and not sparse and ('LLL' in word or 'RRR' in word):
        raise ValueError("outside the proved prefix or maximum-run assumptions")
    pairs=[(8*m+5,2*m+3,"A")]
    pairs += [(8*m+4-i,4*m+1-2*i,"B") for i in range(1,m-1)]
    pairs += [(7*m+5-int(turn_unit),1,"C")]
    pairs += [(8*m+3-i,4*m+1-2*i,"D") for i in range(m,2*m)]
    pairs += [(6*m+3,4*m+1,"F")]
    pairs += [(4*m+3-j,4*m+2-2*j,"G") for j in range(2*m+1)]
    L,R=0,3*n+1
    data=[]
    for i,(q,g,tag) in enumerate(pairs):
        if i and word[i-1]=='R': R=L+n+q
        else: L=R-n-q
        data.append((L,R,g,tag))
    last_left=L
    A=2*m+3 if last_left<2*m+3 else 10*m+4
    triangles=[]
    for i,(L,R,g,tag) in enumerate(data):
        if tag=="A": v=A
        elif tag=="C":
            if turn_unit:v=L-1 if word[i-1]=='L' else R+1
            else:v=L+1 if word[i]=='L' else R-1
        elif tag=="F": v=L+g
        elif tag=="G": v=R-g
        else:
            v=L+g if L+g>last_left and L+g!=A else R-g
            if v==A:
                return None,(i,L+g,R-g,last_left)
        triangles.append((L,v,R))
    if word[0]=='L':
        triangles=[tuple(3*n+1-x for x in row) for row in triangles]
    return triangles,None


def verify(word,rows):
    n=len(rows)
    labels=set(x for row in rows for x in row)
    assert len(labels)==2*n+1 and labels<=set(range(3*n))|{3*n+1}
    assert sorted(abs(x-y) for row in rows for x,y in combinations(row,2))==[*range(1,3*n),3*n+1]
    joins=[]
    for a,b in zip(rows,rows[1:]):
        common=set(a)&set(b)
        assert len(common)==1
        joins.append(common.pop())
    expected=[len(list(g)) for _,g in groupby(word)]
    got=[(v,len(list(g))) for v,g in groupby(joins)]
    assert len(got)==len(set(joins)) and [r for _,r in got]==expected


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    rng=Random(7401)
    passed=blocked=0
    records=[]
    for m in (30,31,47,80):
        for _ in range(300):
            word=""
            while len(word)<4*m+1:
                w=rng.choice("LR")
                if not word.endswith(w+w):word+=w
            rows,collision=hilton(m,word)
            if rows:
                verify(word,rows)
                passed+=1
            else:
                blocked+=1
                if not records:records.append((m,word,collision))
    print(f"{passed} literal certificates, {blocked} exact obstructions to this nested orientation.")
    print("First obstruction:",records[0])
    eligible=forward=both_blocked=0
    for m in (120,240):
        for _ in range(500):
            w=''.join(rng.choice("LR") for _ in range(4*m+1))
            try:
                a,_=hilton(m,w)
                b,_=hilton(m,w[::-1])
            except ValueError:
                continue
            eligible+=1
            for v,rows in ((w,a),(w[::-1],b)):
                if rows:verify(v,rows)
            forward+=bool(a)
            both_blocked+=not (a or b)
    print(f"Unrestricted draws: {eligible} regular in both directions, {forward} forward successes, {both_blocked} blocked both ways.")
