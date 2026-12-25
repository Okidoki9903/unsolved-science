"""Label a prescribed path of cut vertices of degree four or six at order 4m+1."""
from collections import Counter
from itertools import combinations, groupby
from random import Random


def parts(m):
    return ([(p,4*m+1-2*p,"early") for p in range(1,m+1)]
            + [(m+1,1,"unit")]
            + [(p,4*m+3-2*p,"early") for p in range(m+3,2*m+1)]
            + [(2*m+1,4*m+1,"large"),(2*m+2,2*m-1,"middle")]
            + [(p,12*m+4-2*p,"late") for p in range(4*m+2,6*m+2)])


def make(m,word):
    if len(word)!=4*m or set(word)-{"L","R"} or "LLL" in word or "RRR" in word:
        raise ValueError("Invalid move word")
    if word[2*m]=="R":
        word=word.translate(str.maketrans("LR","RL"))
    visits=[]
    L,R=0,12*m+3
    for i,(p,g,role) in enumerate(parts(m)):
        w=12*m+4-p
        if i and word[i-1]=="L":
            L=R-w
        else:
            R=L+w
        visits.append((L,R,g,role))
    first_late=visits[2*m+1][0]
    out=[]
    for i,(L,R,g,role) in enumerate(visits):
        use_right=(role=="large" or (role=="early" and L+g>=first_late-1)
                   or (role=="unit" and word[i]=="R"))
        out.append((L,R,R-g if use_right else L+g))
    return out


def check(m,word):
    audit(make(m,word),word)


def audit(rows,word):
    n=len(rows)
    labels=Counter(v for row in rows for v in row)
    positions=[]
    small=[]
    seen=set()
    joints=[]
    for row in rows:
        meet=set(row)&seen
        if seen:
            if len(meet)!=1:raise ValueError(("incidence",n,row))
            joint,=meet
            joints.append(joint)
        seen.update(row)
        a,b,c=sorted(abs(v-w) for v,w in combinations(row,2))
        if not a<=n<b or c!=a+b:raise ValueError(("Skolem triangle",row))
        small.append(a)
        positions.extend((b-n,c-n))
    target=[len(list(g))+1 for _,g in groupby(word)]
    profile=[len(list(g))+1 for _,g in groupby(joints)]
    if (len(labels)!=2*n+1 or sorted(small)!=list(range(1,n+1))
            or sorted(positions)!=list(range(1,2*n+1))
            or min(labels)!=0 or max(labels)!=3*n or
            profile not in (target,target[::-1]) or
            any(v not in rows[i] or v not in rows[i+1] for i,v in enumerate(joints)) or
            len(set(joints))!=len(profile)):
        raise ValueError((n,word))


def all_early_safe(m):
    # A bound valid for every move word. Only the relative right-endpoint location
    # of an early right placement and the final right endpoint needs this check.
    for i,(p,g,role) in enumerate(parts(m)):
        if role!="early":
            continue
        a_min=(2*m-i)//3
        b_max=(2*(2*m-1)+2)//3
        if g>=a_min+2*m-1 and g<=2*m+2-p-a_min+b_max:
            return False
    return True


if __name__=="__main__":
    rng=Random(3794)
    count=0
    for m in list(range(13,101))+[150,201,257]:
        if not all_early_safe(m):
            raise ValueError(m)
        for j in range(18):
            word=""
            while len(word)<4*m:
                if j<4:
                    preferred=["LR","LLR","LRR","LLRR"][j]
                    word=(preferred*(4*m))[:4*m]
                else:
                    letters=[s for s in "LR" if not word.endswith(s+s)]
                    word+=rng.choice(letters)
            check(m,word)
            count+=1
    print(count,"literal prescribed profiles; all finite scalar inequalities at m=13..49 passed")
