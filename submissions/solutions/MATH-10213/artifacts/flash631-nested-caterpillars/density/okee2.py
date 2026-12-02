"""O'Keefe's nested 4m+2 table, including the isolated-center test."""
from itertools import combinations,groupby
from random import Random


def construct(m,word):
    n=4*m+2
    assert len(word)==n-1
    if word[2*m+1]=="L":word=word.translate(str.maketrans("LR","RL"))
    pairs=[(8*m+5,4*m+2,"A")]
    pairs.extend((8*m+4-i,4*m+1-2*i,"B") for i in range(1,m))
    pairs.append((7*m+4,1,"C"))
    pairs.extend((7*m+3-i,2*m+1-2*i,"D") for i in range(1,m))
    pairs.extend([(6*m+3,2*m+1,"E"),(6*m+2,4*m+1,"F")])
    pairs.extend((4*m+2-i,4*m+2-2*i,"G") for i in range(1,2*m+1))
    l,r=0,3*n+1
    visits=[]
    for i,(q,g,part) in enumerate(pairs):
        if i and word[i-1]=="L":l=r-n-q
        else:r=l+n+q
        visits.append((l,r,g,part))
    U=visits[-1][0]
    H=visits[2*m+2][1]
    e=visits[2*m][0]
    special=e+(8*m+4 if word[2*m]=="R" else 2*m+1)
    out=[]
    for i,(l,r,g,part) in enumerate(visits):
        if part=="A" or part=="F":v=l+g
        elif part=="G":v=r-g
        elif part=="C":v=l+1 if word[i]=="L" else r-1
        elif part=="E":v=special
        elif l+g>U and l+g!=special:v=l+g
        elif r-g>H:v=r-g
        else:return None
        out.append((l,v,r))
    if word[0]=="L":out=[tuple(3*n+1-x for x in row) for row in out]
    return out


def fails_walk(m,word):
    mid=2*m
    if word[mid]==word[mid+1]:return False
    if word[mid]=="R":word=word.translate(str.maketrans("LR","RL"))
    T=0
    for k,j in enumerate(range(mid-1,-1,-1),1):
        T+=1+(word[j]=="R")-(j==m and word[j]=="L")
        if T==2*m and k>=2*m-(2*m-1)//3 and 1<=mid-k<=m-1:return True
    return False


def literal(rows,word):
    n=len(rows)
    vs={v for row in rows for v in row}
    assert len(vs)==2*n+1 and vs<=set(range(3*n))|{3*n+1}
    diffs=[sorted(abs(x-y) for x,y in combinations(row,2)) for row in rows]
    assert sorted(d for row in diffs for d in row)==[*range(1,3*n),3*n+1]
    assert sorted(row[0] for row in diffs)==list(range(1,n+1))
    assert sorted(d-n for row in diffs for d in row[1:])==[*range(1,2*n),2*n+1]
    joints=[set(a)&set(b) for a,b in zip(rows,rows[1:])]
    assert all(len(j)==1 for j in joints)
    joints=[j.pop() for j in joints]
    runs=[len(list(g)) for _,g in groupby(joints)]
    assert len(runs)==len(set(joints)) and runs==[len(list(g)) for _,g in groupby(word)]


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    rng=Random(40452)
    complete=blocked=0
    for m in (24,60,120,250):
        for _ in range(550):
            word="".join(rng.choices("LR",k=4*m+1))
            for w in (word,word[::-1]):
                rows=construct(m,w)
                if rows:
                    literal(rows,w)
                    assert not fails_walk(m,w)
                    complete+=1
                else:
                    assert fails_walk(m,w)
                    blocked+=1
    print(f"{complete} complete hooked graphs; {blocked} one-sided walk obstructions correctly predicted.")
