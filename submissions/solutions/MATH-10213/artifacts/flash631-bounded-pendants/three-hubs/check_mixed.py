"""Construct full mixed-high/low labelings at all four order residues."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
high = runpy.run_path(str(HERE / "check_high.py"))
low = runpy.run_path(str(HERE / "check_local.py"))
require = high["require"]


def from_starts(starts, defect):
    return [(p, p+d) for d, p in enumerate(starts, defect)]


def check_pairing(pairs, start, defect, hooked=False):
    end = 2*len(pairs)
    require(sorted(p for row in pairs for p in row)
            == [*range(start+1, start+end), start+end+int(hooked)], "pairing slots")
    require(sorted(q-p for p, q in pairs) == list(range(defect, defect+len(pairs))), "pairing gaps")


def verify(blocks, reference, expected_edges, n):
    counts = Counter(v for row in blocks for v in row)
    require(len(blocks) == n and len(counts) == 2*n+1, "literal vertex count")
    require(min(counts) == 0 and max(counts) == expected_edges[-1], "literal label range")
    require(all(counts[v] == load for v, load in reference.items()), "literal hub incidences")
    actual = sorted(abs(a-b) for row in blocks for a, b in combinations(row, 2))
    require(actual == expected_edges, "literal edge spectrum")


def control(R, data):
    S, W, U = 4, 3, 8
    hooked = R % 4 >= 2
    hole = from_starts(data["hole"], R+1)
    s = len(hole)
    pad = from_starts(data["padding"], S+1)
    require(len(pad) == R-S, "padding size")
    check_pairing(pad, 0, S+1, hooked)
    check_pairing(hole, 0, R+1)
    D = R+s+1
    head = high["double"](D)
    j = len(head)
    n = 9*R+5*s+9*j+4
    r = (n-1-2*s)//3
    B = 2*r+s+1
    M = 2*B
    K = r+s-R
    H = 3*n-2*R
    choices = [s0 for s0 in range(4*R+12, 4*R+48) if s0%4==0 and (n-4-5*s0)%9==0]
    require(choices == [s] and n%4 == R%4 and n >= 119*R+1094, "unified CRT choice")
    require(3*r == n-1-2*s and K == 3*j+2*D-1, "middle parameters")

    front = [(x, n+1-x if x<=r else 5*r+3-x+2*s) for x in range(1, 2*r+2)]
    front.extend((2*r+1+x, 2*r+1+y) for x, y in hole)
    rows = high["extremal"](D+j)
    suffix = [(M+x, M+y) for x,y in head]
    suffix.extend((M+2*j+x, M+2*j+y) for x,y in rows)
    require(len(front) == B and len(suffix) == K, "pair count")
    check_pairing(front+suffix, 0, R+1)
    check_pairing(suffix, M, D)

    # The gap-two vane on slots (5,7) has been reflected to H+8.
    protected = [(0,H+4,H+8), (H+8,3,1), (0,H+1,H+2), (0,H+3,H+6)]
    protected.extend((0,H+2*S+p,H+2*S+q) for p,q in pad)
    original = Counter(v for row in protected for v in row)
    require(len(original) == 2*R+1 and original[W] == 1, "protected core")
    groups = high["components"](front, n-2*R+U)
    by_slot = {x:i for i, row in enumerate(suffix) for x in row}
    eligible = [i for i in range(j,K) if max(suffix[i])<=2*(n-R)-W]
    require(len(eligible) == 2*(D+j)-1-W, "eligible suffix rows")
    split = (n-2)//3
    cases = {(0,0),(2,0),(2,1),(3,1),(2,2),(3,2),(4*W,4*W),(4*W+1,4*W+1),
             (4*W+2,4*W),(split,split),((n-2)//2,0)}
    expected_edges = [*range(1,3*n), 3*n+int(hooked)]
    rejected = extras = 0
    for b,c in sorted(cases):
        if b<=4*W+1 and c<=4*W:
            sizes = low["lane_sizes"](c,W)
            small = {j+i+level*W for i,size in enumerate(sizes) for level in range(1,size+1)}
        elif c<=len(eligible):
            small = set(eligible[:c])
        else:
            small = set(range(j)) | set(eligible[:c-j])
        require(len(small)==c, "requested translated load")
        X = {x for i in small for x in suffix[i]}
        spilled = {x+W for x in X} - X
        forced = {by_slot[x] for x in spilled}
        require(not (small & forced) and len(forced)<=min(b,4*W), "forced high owners")
        big = forced.copy()
        front_count = b-len(big)
        if front_count == 1:
            extras += 1
            big.add(next(i for i in range(K) if i not in small|big))
            front_count = 0
        front_moves = high["choose"](groups, front_count)
        blocks = list(protected)
        for i,(x,y) in enumerate(front):
            base = (0,n+x,n+y)
            blocks.append(tuple(H+U-v for v in base) if i in front_moves else base)
        for i,(x,y) in enumerate(suffix):
            base = (0,n+x,n+y)
            if i in small:
                blocks.append(tuple(v+W for v in base))
            elif i in big:
                blocks.append(tuple(H+U-v for v in base))
            else:
                blocks.append(base)
        reference = original.copy()
        reference.update({0:n-R-b-c, W:c, H+U:b})
        verify(blocks,reference,expected_edges,n)
        if (b,c)==(3,1):
            require(len(forced)==2, "negative control requires both forced owners")
            missing = min(forced)
            p,q = suffix[missing]
            broken = list(blocks)
            broken[R+B+missing] = (0,n+p,n+q)
            try:
                verify(broken,reference,expected_edges,n)
            except ValueError as error:
                require(str(error)=="literal vertex count", "forced-owner collision diagnostic")
                rejected += 1
            else:
                raise ValueError("kept a forced owner stationary")
    return dict(order=n, literalLabelings=len(cases), extraSuffixCases=extras, rejected=rejected)


def pruning_controls():
    tested = 0
    for n in range(1,5):
        for parents in product(*(range(2*i+1) for i in range(n))):
            blocks = [{p,2*i+1,2*i+2} for i,p in enumerate(parents)]
            degrees = Counter(v for row in blocks for v in row)
            for marks in map(set,combinations(range(2*n+1),3)):
                d = sum(not row & marks for row in blocks)
                e = sum(len(row & marks)!=1 or any(degrees[v]>1 for v in row-marks)
                        for row in blocks)
                require(1<=e<=2*d+4, "three-mark pruning")
                tested += 1
    return tested


if __name__ == "__main__":
    witnesses = json.loads((HERE/"mixed-witnesses.json").read_bytes())
    require(set(map(int,witnesses))=={13,14,15,16}, "witness residues")
    cases = [control(int(R),data) for R,data in witnesses.items()]
    print(json.dumps(dict(mixedCases=cases, pruningControls=pruning_controls()),indent=2))
