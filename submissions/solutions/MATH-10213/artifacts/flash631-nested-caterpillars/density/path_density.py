"""Construct labelings of prescribed cut paths with unrestricted vertex degrees."""
from collections import Counter
from itertools import combinations, groupby
from math import comb
from random import Random


def ordinary_rows(m, residue):
    if residue == 1:
        early = [(12*m+3-i, 4*m-1-2*i, "early") for i in range(m)]
        early.append((11*m+3, 1, "unit"))
        early += [(12*m+2-i, 4*m-1-2*i, "early") for i in range(m+1,2*m-1)]
        return early + [(10*m+3, 4*m+1, "large"), (10*m+2, 2*m-1, "middle")] + [
            (8*m+2-j, 4*m-2*j, "late") for j in range(2*m)]
    early = [(12*m-i, 4*m-3-2*i, "early") for i in range(m-1)]
    early.append((11*m+1, 1, "unit"))
    early += [(12*m-1-i, 4*m-3-2*i, "early") for i in range(m,2*m-2)]
    return early + [(10*m+1, 2*m-1, "middle"), (10*m, 4*m-1, "large")] + [
        (8*m+1-j, 4*m-2*j, "late") for j in range(2*m)]


def frame(rows, word):
    if len(word)+1 != len(rows):
        raise ValueError("move count")
    left = 0
    right = rows[0][0]
    out = []
    for i,(width,gap,part) in enumerate(rows):
        if i and word[i-1] == "L":
            left = right-width
        else:
            right = left+width
        out.append((left,right,gap,part))
    return out


def orient(word, index, letter):
    return word if word[index] == letter else word.translate(str.maketrans("LR","RL"))


def ordinary(m,residue,word):
    center = 2*m-1+residue
    word = orient(word,center,"L")
    visits = frame(ordinary_rows(m,residue),word)
    first_late = visits[center+1][0]
    final_right = visits[-1][1]
    triples = []
    for i,(left,right,gap,part) in enumerate(visits):
        if part == "early":
            value = left+gap if left+gap <= first_late-2 else right-gap
            if value == right-gap and value >= final_right:
                return None
        elif part == "unit":
            value = left+1 if word[i] == "L" else right-1
        elif part == "large":
            value = right-gap
        elif part == "middle" and residue == 0 and word[center-1] == "R":
            value = right-gap
            if value >= final_right or any(value == v for _,_,v in triples):
                return None
        else:
            value = left+gap
        triples.append((left,right,value))
    return triples


def hooked_three(m,word):
    word = orient(word,0,"R")
    if word[2*m-1:2*m+2] != "RLL":
        return None
    front = word[1:2*m-1]
    height = peak = 0
    for letter in front:
        height += 1 if letter == "L" else -1
        peak = max(peak,height)
    left_count = front.count("L")
    tail_right = word[2*m+2:].count("R")
    if left_count > m-1 or tail_right > m-3-(peak-height):
        return None
    rows = [(12*m+10,2*m+1,"top")] + [
        (12*m+8-j,4*m+1-2*j-2*(j>=m),"early") for j in range(2*m-1)]
    rows += [(10*m+8,4*m+3,"large"),(9*m+8,1,"unit")] + [
        (8*m+6-j,4*m+2-2*j,"late") for j in range(2*m+1)]
    triples = []
    for left,right,gap,part in frame(rows,word):
        use_right = part == "large" or (part == "early" and left+gap >= left_count+m)
        triples.append((left,right,right-gap if use_right else left+gap))
    return triples


def audit(triples,word):
    n = len(triples)
    near = n%4 >= 2
    labels = set()
    differences = Counter()
    positions = []
    gaps = []
    joints = []
    for i,row in enumerate(triples):
        previous = set(row) & labels
        if len(previous) != int(i>0):
            raise ValueError(("intersection",n,i,row,word))
        if i:
            joint, = previous
            if joint not in triples[i-1]:
                raise ValueError("nonconsecutive intersection")
            joints.append(joint)
        labels.update(row)
        d = sorted(abs(a-b) for a,b in combinations(row,2))
        differences.update(d)
        gaps.append(d[0])
        positions.extend([d[1]-n,d[2]-n])
    measured = [len(list(g)) for _,g in groupby(joints)]
    desired = [len(list(g)) for _,g in groupby(word)]
    required = list(range(1,3*n)) + [3*n+near]
    if (len(labels) != 2*n+1 or min(labels)!=0 or max(labels)!=required[-1]
            or (near and 3*n in labels) or differences!=Counter(required)
            or sorted(gaps)!=list(range(1,n+1))
            or sorted(positions)!=list(range(1,2*n))+[2*n+near]
            or len(set(joints)) != len(measured) or measured not in (desired,desired[::-1])):
        raise ValueError(("label or incidence spectrum",n,word))


def count_hooked_three(m):
    # Exact favorable word count, after normalizing the first jump to R.
    length = 2*m-2
    tails = []
    total = 0
    for b in range(2*m+1):
        total += comb(2*m,b)
        tails.append(total)
    ways = 0
    for deficit in range(m-2):
        # Reverse and negate the front walk. Its maximum is deficit and its
        # endpoint is nonnegative. Subtract two reflection-principle counts.
        count = 0
        for end in range(0,min(deficit,length)+1,2):
            def below(a):
                if a < end:
                    return 0
                k = (length+2*a+2-end)//2
                return comb(length,(length+end)//2) - (comb(length,k) if k<=length else 0)
            count += below(deficit)-below(deficit-1)
        ways += count*tails[m-3-deficit]
    return ways


def main():
    rng = Random(10213)
    for residue in (0,1,3):
        seen = 0
        for m in (22,30,63,101,251):
            for _ in range(400):
                word = "".join(rng.choices("LR",k=4*m+residue-1))
                triples = None
                for trial in (word,word[::-1]):
                    triples = hooked_three(m,trial) if residue==3 else ordinary(m,residue,trial)
                    if triples is not None:
                        audit(triples,trial)
                        seen += 1
                        break
        if seen == 0:
            raise ValueError("no witnesses")
        print("residue",residue,"literal witnesses",seen,"out of 2000")
    for m in (3,4):
        from itertools import product
        count = 0
        for letters in product("LR",repeat=4*m+1):
            word = "R"+"".join(letters)
            graph = hooked_three(m,word)
            if graph is not None:
                audit(graph,word)
                count += 1
        if count != count_hooked_three(m):
            raise ValueError(("reflection count",m,count,count_hooked_three(m)))
    for m in (20,100,300):
        print("hooked three, exact one-direction fraction",m,count_hooked_three(m)/2**(4*m+1))
    count = 0
    for m in (6,9,22,52,100,201):
        for k in sorted({0,1,(4*m-21)//3,max(0,(4*m-21)//3-1)}):
            for placement in range(12):
                runs = [1]*(4*m-k)
                for j in range(k):
                    site = (0,len(runs)//2,len(runs)-1)[placement] if placement<3 else rng.randrange(len(runs))
                    runs[site] += 1
                word = "".join(("LR"[j%2])*r for j,r in enumerate(runs))
                for oriented in (word,word[::-1]):
                    graph = ordinary(m,1,oriented)
                    if graph is not None:
                        audit(graph,oriented)
                        break
                else:
                    raise ValueError(("deterministic pendant bound",m,k,placement))
                count += 1
    print(count,"prescribed distributions including all added triangles at one joint")


if __name__=="__main__":
    main()
