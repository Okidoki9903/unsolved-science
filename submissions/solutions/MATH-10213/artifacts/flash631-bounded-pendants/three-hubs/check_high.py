"""Independent literal checks of both-high placement on non-windmill protected seeds."""
from collections import Counter
from itertools import combinations


def require(ok,text):
    if not ok:
        raise ValueError(text)


def extremal(d):
    return ([(x,3*d-x) for x in range(1,d+1)]+[(x,5*d-1-x) for x in range(d+1,2*d)])


def double(d):
    A=extremal(d)
    B=extremal(d+len(A))
    return A+[(2*len(A)+x,2*len(A)+y) for x,y in B]


def skolem(R):
    slots={*range(1,2*R),2*R+int(R%4>=2)}
    def visit(d,free):
        if not d: return []
        for x in sorted(free):
            if x+d in free:
                T=visit(d-1,free-{x,x+d})
                if T is not None:
                    return T+[(x,x+d)]
    return visit(R,slots)


def components(F,k):
    own={x:i for i,qr in enumerate(F) for x in qr}
    near={i:set() for i in range(len(F))}
    for x in own:
        if k-x in own:
            near[own[x]].add(own[k-x])
    unseen=set(near)
    groups=[]
    while unseen:
        stack=[unseen.pop()]
        group=set(stack)
        while stack:
            for i in near[stack.pop()]&unseen:
                unseen.remove(i)
                stack.append(i)
                group.add(i)
        groups.append(group)
    return groups


def choose(groups,k):
    # Select backwards from the bitset of achievable totals at each step.
    hist=[1]
    for G in groups:
        hist.append(hist[-1]|(hist[-1]<<len(G)))
    require(hist[-1]>>k&1,"missing front sum")
    result=set()
    for i in reversed(range(len(groups))):
        if not (hist[i]>>k&1):
            result|=groups[i]
            k-=len(groups[i])
    require(k==0,"invalid subset reconstruction")
    return result


def sample(R):
    seed=skolem(R)
    cap=2*R+int(R%4>=2)
    # Keep one permanent satellite by reflecting one of the small seed triangles.
    # Select two high labels on other triangles that clear those new low vertices.
    for drop,(lo,hi) in enumerate(seed):
        if hi>=cap: continue
        low=cap-lo
        good=[(w,i) for i,pair in enumerate(seed) if i!=drop for w in pair if low<w<=2*R]
        options=next(((w,y) for w,i in good for y,j in good if i!=j and w!=cap and y!=cap),None)
        if options: break
    require(options is not None,"test seed has no protected hubs")
    hole=double(R+1)
    s=len(hole)
    suffix=double(R+s+1)
    r=len(suffix)-s+R
    n=3*r+1+2*s
    T=3*n-2*R
    F=[(x,n+1-x if x<=r else 5*r+3-x+2*s) for x in range(1,2*r+2)]
    F.extend((2*r+1+x,2*r+1+y) for x,y in hole)
    M=2*len(F)
    K=[(M+x,M+y) for x,y in suffix]
    old=[]
    for i,(x,y) in enumerate(seed):
        tri=(0,T+x,T+y)
        old.append(tuple(T+cap-u for u in tri) if i==drop else tri)
    occupied=Counter(u for tri in old for u in tri)
    count=0
    for V,W in (options,options[::-1]):
        imp=2*R-V+1
        G=components(F,n+1-imp)
        first_ends={2*r+2*s+1-p for p in range(imp)}
        j=sum((x in first_ends and y in first_ends) for x,y in F[2*r+1:])
        # Identify the small components by row membership rather than size.
        small=[g for g in G if all(i>=r for i in g)]
        require(sum(map(len,small))==r+s-2*imp+1+3*j,"small component total")
        all_sum=1
        for g in G: all_sum|=all_sum<<len(g)
        require(all((all_sum>>k)&1 for k in range(2,len(F)-1)),"front inventory")
        for b,c in [(0,0),(1,0),(1,1),(2,2),((n-R)//3,(n-R)//3),((n-R)//2,0)]:
            fro=choose(G,b) if b!=1 else set()
            pos={u:i for i,qr in enumerate(K) for u in qr}
            excluded={pos[u] for u in range(M+1,M+1+abs(V-W))}
            big=set()
            if b==1:
                big={0}
                excluded|=big|{pos[u+W-V] for u in K[0] if u+W-V in pos}
            little=set(i for i in range(len(K)) if i not in excluded)
            little=set(sorted(little)[:c])
            require(len(little)==c,"suffix capacity")
            blocks=list(old)
            for i,(x,y) in enumerate(F):
                tri=(0,n+x,n+y)
                blocks.append(tuple(T+V-u for u in tri) if i in fro else tri)
            for i,(x,y) in enumerate(K):
                tri=(0,n+x,n+y)
                h=T+V if i in big else T+W if i in little else 0
                blocks.append(tuple(h-u for u in tri) if h else tri)
            cnt=Counter(v for tri in blocks for v in tri)
            require(len(cnt)==2*n+1 and min(cnt)==0 and max(cnt)==3*n+int(n%4>=2),"vertex labels")
            req={v:d+(n-R-b-c if v==0 else b if v==T+V else c if v==T+W else 0)
                 for v,d in occupied.items()}
            require(all(cnt[v]==d for v,d in req.items()),"old core and fan multiplicities")
            spectrum=sorted(abs(x-y) for tri in blocks for x,y in combinations(tri,2))
            require(spectrum==[*range(1,3*n),3*n+int(n%4>=2)],"literal spectrum")
            count+=1
    return n,count


if __name__=="__main__":
    for R in [5,6,7,8,9]:
        print(R,sample(R),flush=True)
