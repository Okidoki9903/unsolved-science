"""Exact arithmetic and literal graph controls for the root-cap construction."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import isqrt


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def choose(N):
    n = 4 * (isqrt(N) // 136)
    Q = 6*n+1
    delta = int(N % 4 >= 2)
    upper = (N-n)//Q
    k = upper-(upper-(N-n-2*delta)) % 8
    B = (N-n-Q*k)//2
    need(n >= 4 and k >= 8 and k % 4 < 2, "base admissibility")
    need(0 <= B and B % 4 == delta and k >= 7*B+1, "cap admissibility")
    need((6*k+1)*n+k+2*B == N, "physical order")
    need((68*n)**2 >= N and 1156*n*n <= N, "snake size")
    need((26*k+4+4*B)**2 <= 310**2*N, "degree bound")


def extremal(d):
    a = d-1
    return ([(x, 3*a+3-x) for x in range(1,a+2)]
            + [(x, 5*a+4-x) for x in range(a+2,2*a+2)])


def factor(k):
    seq = []
    d = 4
    while len(seq) < k-1:
        shift = 2*len(seq)
        seg = extremal(d)
        seq.extend((a+shift,b+shift) for a,b in seg)
        d += len(seg)
    check_pairs(seq,k-1,4)
    P = {0:0}
    for a,b,c in [(1,2,3)]+[(y-x,k+2+x,k+2+y) for x,y in seq]:
        cycle = [-a,-c,-b,a,c,b]
        P.update(zip(cycle,cycle[1:]+cycle[:1]))
    S = set(range(-3*k,3*k+1))
    need(set(P)==set(P.values())=={P[x]-x for x in P}==S,"signed rows")
    return seq,P


def check_pairs(seq, length, d, hooked=False):
    slots = list(range(1,2*length+1))
    if hooked:
        slots[-1] += 1
    need(sorted(z for row in seq for z in row)==slots,"pairing slots")
    need(sorted(b-a for a,b in seq)==list(range(d,d+length)),"pairing gaps")


def ordinary(k):
    """Ordinary order-4m Skolem table."""
    m = k//4
    need(k==4*m and m>0,"ordinary table")
    return ([(i,4*m-i) for i in range(1,m)]
            +[(m-1+i,3*m-1-i) for i in range(1,m)]
            +[(2*m-1,6*m-1),(3*m-1,3*m),(6*m,8*m)]
            +[(4*m-1+i,8*m-i) for i in range(1,2*m)])


def cap(n,k,B,defect_four):
    r,L = 3*B,k-B
    if B==0:
        low = ordinary(k)
    elif B==1:
        low = defect_four
    else:
        low = extremal(r+1)
    check_pairs(low,L,r+1)
    if r == 0:
        high = []
    elif r == 3:
        high = [(1,2),(3,5),(4,7)]
    elif r == 12:
        high = ordinary(r)
    else:
        # Order-39 hooked control from the finite path inventory; verified below.
        starts = [11,2,58,35,70,22,65,1,5,21,7,20,17,57,40,52,24,59,60,
                  43,23,45,53,49,26,3,15,6,33,36,25,37,13,16,19,38,27,10,8]
        high = [(x,x+i) for i,x in enumerate(starts,1)]
    check_pairs(high,r,1,B%4==1)
    T = 3*((6*k+1)*n+k)
    return [(0,r+L+x,r+L+y) for x,y in low]+[(0,T+x,T+y) for x,y in high]


def rooted(triangles):
    at = defaultdict(list)
    for i,tri in enumerate(triangles):
        for x in tri:
            at[x].append(i)
    queue,done,seen,rows = [0],set(),{0},[]
    for x in queue:
        for i in at[x]:
            if i in done:
                continue
            done.add(i)
            y,z = (u for u in triangles[i] if u!=x)
            need(y not in seen and z not in seen and y!=z,"cactus incidence")
            queue.extend((y,z)); seen.update((y,z)); rows.append((x,y,z))
    need(len(rows)==len(triangles),"connected cactus")
    return rows


def shape(base,k,B,P,cap_rows,word):
    n,t = len(base),6*k+1
    N = n*t+k+2*B
    states = iter(word)
    rows=[]
    for z,x,y in base:
        state = next(states) if z else 0
        moved = set() if state==0 else ({-1,-2,3} if state==1 else {-1,-2,3,-3,1,2})
        for u,p in P.items():
            h = -u-p if u in moved else 0
            rows.append((t*z+h,t*x+u+h,t*y+p+h))
    rows.extend(cap_rows)
    need(len(rows)==N,"counted triangles")
    rooted(rows)
    counts = Counter(x for row in rows for x in row)
    gaps=sorted(abs(x-y) for row in rows for x,y in combinations(row,2))
    near = int(N % 4 >= 2)
    need(gaps==list(range(1,3*N))+[3*N+near],"literal edge spectrum")
    need(len(counts)==2*N+1 and min(counts)==0 and max(counts)==3*N+near
         and (not near or 3*N not in counts),"literal vertex labels")
    largest=max(counts.values())
    need([x for x in counts if counts[x]==largest]==[0],"unique root")
    need(largest in {t+k+2*B,2*t+k+2*B},"root incidence")
    sign = {x:(t+1-d)//3 for x,d in counts.items() if d in (t+1,t-2,t-5)}
    if largest>2*t:
        sign[0]=-1
    need(len(sign)==n-1,"distinguished old cut path")
    adj={x:set() for x in sign}
    for row in rows:
        for x,y in combinations([u for u in row if u in sign],2):
            adj[x].add(y);adj[y].add(x)
    ends=[x for x in adj if len(adj[x])==1]
    need(len(ends)==2 and all(len(a) in (1,2) for a in adj.values()),"cut path degrees")
    x=ends[0]; walked=[]; seen=set()
    while True:
        seen.add(x);walked.append(sign[x])
        nxt=adj[x]-seen
        if not nxt:
            break
        x,=nxt
    need(len(walked)==n-1,"connected old cut path")
    need(2*largest<=26*k+4+4*B,"literal max degree")
    return min(tuple(walked),tuple(reversed(walked)))


def main():
    orders=set(range(18496,250001))
    for h in (2,3,4,7,31,103,10**3,10**6,10**12,10**30):
        orders.update((136*h)**2+x for x in range(-16,17))
    for N in orders:
        choose(N)
    a=[(0,1,12),(1,11,4),(11,2,6),(2,8,10)]
    b=[(12,8,0),(0,9,11),(11,4,1),(1,6,7)]
    c=[(0,1,15),(1,14,6),(14,2,4),(2,9,13),(9,3,12)]
    tested=0
    physical=set()
    for k,B in [(8,0),(8,1),(29,4),(92,13),(848,0),(848,1)]:
        seq,P=factor(k)
        for base in (a,b,c):
            base=rooted(base)
            n=len(base); count=sum(z!=0 for z,_,_ in base)
            cuts=cap(n,k,B,seq)
            words=(product(range(3),repeat=count) if k==8 else
                   [tuple((j+i)%3 for j in range(count)) for i in range(3)])
            certificates={shape(base,k,B,P,cuts,w) for w in words}
            if k==8:
                need(2*len(certificates)>=3**count,"signature count after reversal")
            tested+=3**count if k==8 else 3
            physical.add((6*k+1)*n+k+2*B)
    print(f"{len(orders)} arithmetic checks; {tested} literal graphs; "
          f"orders {sorted(physical)}")


if __name__=="__main__":
    main()
