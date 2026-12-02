from itertools import accumulate,product


def distance(a,b):
    if b>=a:
        length=b-a
        return length-length//3
    return -((a-b)//3)


def metric_realize(checkpoints,length):
    """Construct the integral minimum of the pinned shortest-path potentials."""
    values={0:0}
    for p,q in checkpoints:
        if not 0<=p<=length or p in values and values[p]!=q:
            return None
        values[p]=q
    if any(y-x>distance(a,b) for a,x in values.items() for b,y in values.items()):
        return None
    prefix=[min(x+distance(a,j) for a,x in values.items()) for j in range(length+1)]
    return "".join("RL"[b-a] for a,b in zip(prefix,prefix[1:]))


def projection_controls():
    nprofiles=0
    for n in range(1,9):
        full=[]
        for bits in product((0,1),repeat=n):
            if any(bits[i]==bits[i+1]==bits[i+2] for i in range(n-2)):
                continue
            full.append((0,*accumulate(bits)))
        for mask in range(1<<(n-1)):
            stops=(0,*(i for i in range(1,n) if (mask>>(i-1))&1),n)
            literal={tuple(a[i] for i in stops) for a in full}
            def grow(past):
                if len(past)==len(stops):
                    yield past
                    return
                i=stops[len(past)]
                for q in range(i+1):
                    if all(q-x<=distance(a,i) and x-q<=distance(i,a)
                           for a,x in zip(stops,past)):
                        yield from grow((*past,q))
            metric=set(grow((0,)))
            if metric!=literal:
                raise ValueError("projected count mismatch",n,stops,metric^literal)
            for values in metric:
                w=metric_realize(list(zip(stops,values,strict=True)),n)
                if "LLL" in w or "RRR" in w or any(w[:p].count("L")!=q for p,q in zip(stops,values)):
                    raise ValueError("invalid projected witness",n,stops,values,w)
                nprofiles+=1
    return nprofiles
