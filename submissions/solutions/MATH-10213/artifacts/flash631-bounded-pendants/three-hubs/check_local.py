"""Check the suffix lemma directly on ordinary Langford position pairings."""
from itertools import chain
import json


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def simple(a):
    return [(x, 3*a+3-x if x <= a+1 else 5*a+4-x) for x in range(1, 2*a+2)]


def offset(pairs, n):
    return [(x+n, y+n) for x,y in pairs]


def verify_pairing(pairs, D):
    m = len(pairs)
    need(sorted(chain.from_iterable(pairs)) == list(range(1,2*m+1)), 'pairing positions')
    need(sorted(y-x for x,y in pairs) == list(range(D,D+m)), 'pairing gaps')


def ordinary(k, D):
    return k >= 2*D-1 and k%4 in ((0,1) if D%2 else (0,3))


def check_crt():
    count = 0
    for R in range(1,25):
        for n in range(119*R+1094,119*R+1094+36):
            if R%4 != n%4:
                continue
            choices = [s for s in range(4*R+12,4*R+48) if s%4==0 and (n-4-5*s)%9==0]
            need(len(choices)==1, 'global CRT')
            s = choices[0]
            D = R+s+1
            r = (n-1-2*s)//3
            k = r+s-R
            j = (n-4-5*s-9*R)//9
            need(3*r == n-1-2*s and k == 3*j+2*D-1 and ordinary(j,D), 'head size/residue')
            count += 1
    return count


def lane_sizes(c,W):
    sizes = []
    if c==1:
        return [1]
    while c:
        size = 3 if c==5 else min(4,c)
        need(size>=2, 'undersized run')
        sizes.append(size)
        c -= size
    need(len(sizes)<=W, 'too many progressions')
    return sizes


def check_instance(D, head, W):
    j = len(head)
    a = D+j-1
    F = 2*a+1
    k = F+j
    verify_pairing(head,D)
    rows = offset(simple(a),2*j)
    all_pairs = rows+head
    verify_pairing(all_pairs,D)
    by_slot = {x:i for i,pair in enumerate(all_pairs) for x in pair}
    safe = [i for i,pair in enumerate(rows) if max(pair)<=2*k-W]
    need(safe==list(range(a+1))+list(range(a+1+W,F)), 'top excluded owners')
    need(j <= len(safe)+1, 'two count intervals separated')

    def evaluate(ids):
        X = {u for i in ids for u in all_pairs[i]}
        shifted = {u+W for u in X}
        need(all(u in by_slot for u in shifted), 'translation left suffix')
        outside = shifted-X
        forced = {by_slot[u] for u in outside}
        need(not (ids & forced), 'unselected owner membership')
        stationary = {u for i,pair in enumerate(all_pairs) if i not in ids|forced for u in pair}
        need(not (stationary & shifted), 'translated/stationary collision')
        return X, outside, forced

    prefix_checks = lane_checks = 0
    for c in range(k-W+1):
        if c<=len(safe):
            ids = set(safe[:c])
        else:
            ids = set(range(F,k)) | set(safe[:c-j])
        need(len(ids)==c, 'prefix requested count')
        X, spill, forced = evaluate(ids)
        need(sum(u-1 not in X for u in X)<=4, 'interval count')
        need(len(forced)<=len(spill)<=4*W, 'prefix spill')
        prefix_checks += 1
    if a+1>=6*W:
        for c in range(4*W+1):
            ids = {i+level*W for i,size in enumerate(lane_sizes(c,W))
                   for level in range(1,size+1)}
            need(len(ids)==c, 'progression requested count')
            _,_,forced = evaluate(ids)
            need(len(forced)<=max(2,c), 'progression spill')
            if c==1 and W<D:
                need(len(forced)==2, 'one shift must force two owners')
            lane_checks += 1
    return prefix_checks,lane_checks


def main():
    checks = [0,0]
    instances = 0
    for D in (1,2,5,8):
        first = simple(D-1)
        second = offset(simple(3*(D-1)+1),2*len(first))
        for head in [first,first+second]:
            for reverse in [False,True]:
                actual = head if not reverse else [(2*len(head)+1-y,2*len(head)+1-x) for x,y in head]
                a = D+len(head)-1
                for W in sorted({1,2,3,max(1,(a+1)//6),max(1,a)}):
                    if W>a or len(head)>2*a+2-W:
                        continue
                    values = check_instance(D,actual,W)
                    checks = [u+v for u,v in zip(checks,values)]
                    instances += 1
    return dict(crtCases=check_crt(),pairingsAndTranslations=instances,
                allCountPrefixChecks=checks[0],shortRunChecks=checks[1])


if __name__=='__main__':
    print(json.dumps(main(),indent=2))
