"""Build rooted triangular cactus lifts with fixed per-column signed differences."""
from collections import Counter, defaultdict, deque

BASES = {
    3: (3,0,2,-3,-2,1,-1),
    4: (2,3,-1,4,-4,1,-3,-2,0),
    5: (0,2,3,1,5,-4,4,-5,-2,-1,-3),
    6: (0,2,6,-1,3,-4,4,5,-3,-5,1,-2,-6),
}
PAIRS = {
    3: ((1,4),(5,7),(2,3)),
    4: ((1,5),(3,6),(2,4),(7,8)),
    5: ((1,6),(3,7),(5,8),(2,4),(9,10)),
    6: ((1,7),(3,8),(2,6),(10,13),(9,11),(4,5)),
}

def digits(base):
    s = len(base)//2
    domain = tuple(range(-s,s+1))
    b = tuple(a+i for a,i in zip(base,domain))
    if len(base)!=len(domain) or set(base)!=set(domain) or set(b)!=set(domain):
        raise ValueError('base columns lack the three digit permutations')
    return domain,b

def mappings(s,base=None):
    """Enumerate shifted first-child permutations, checking the second child in parallel."""
    domain = tuple(range(-s,s+1))
    order = sorted(range(len(domain)),key=lambda i:-abs(domain[i]))
    choices = [[(a,1<<(a+s),1<<(a+e+s)) for a in domain if -s<=a+e<=s
                and (base is None or abs(a-base[i])<=s)] for i,e in enumerate(domain)]
    row = [0]*len(domain)
    def visit(depth,first_mask,second_mask):
        if depth==len(domain):
            yield tuple(row)
            return
        i = order[depth]
        for a,first,second in choices[i]:
            if first_mask&first or second_mask&second:
                continue
            row[i]=a
            yield from visit(depth+1,first_mask|first,second_mask|second)
    yield from visit(0,0,0)

def solutions(base):
    digits(base)
    for shifted in mappings(len(base)//2,base):
        yield tuple(a-b for a,b in zip(shifted,base))

def profile(rule):
    return tuple(sorted(Counter(rule).values(),reverse=True))

def menu(base):
    representatives={}
    count=0
    for rule in solutions(base):
        count+=1
        representatives.setdefault(profile(rule),rule)
    return count,representatives

def orient(seed):
    incident=defaultdict(list)
    lengths=[]
    for i,triangle in enumerate(seed):
        if len(triangle)!=3 or len(set(triangle))!=3:
            raise ValueError('invalid source triangle')
        a,b,c=sorted(triangle)
        lengths.extend((b-a,c-b,c-a))
        for v in triangle:incident[v].append(i)
    q=3*len(seed)
    if not seed or min(incident)!=0 or max(incident)!=q or sorted(lengths)!=list(range(1,q+1)):
        raise ValueError('source spectrum or endpoints')
    vertices={0};used=set();queue=deque([0]);oriented=[]
    while queue:
        parent=queue.popleft()
        for i in incident[parent]:
            if i in used:continue
            # Put the continuing joint in A on a pure snake. Labels break other ties.
            a,b=sorted((v for v in seed[i] if v!=parent),key=lambda v:(len(incident[v])==1,v))
            if a in vertices or b in vertices:raise ValueError('cycle or extra intersection')
            oriented.append((parent,a,b))
            vertices.update((a,b));queue.extend((a,b));used.add(i)
    if len(used)!=len(seed):raise ValueError('disconnected source')
    return oriented

def cap_rows(s,q,kind):
    T=(2*s+1)*q+s
    if kind=='high':
        return [(0,T+a,T+b) for a,b in PAIRS[s]],s%4 in (2,3)
    if (s,kind)==(3,'low'):
        return [(0,1,3)],False
    if (s,kind)==(4,'split'):
        return [(0,1,4),(0,T+1,T+3)],True
    if (s,kind)==(6,'split'):
        return [(0,2,6),*((0,T+a,T+b) for a,b in [(1,6),(2,5),(3,4)])],False
    raise ValueError('unknown cap')

def lift(seed,base,rules,cap):
    domain,b=digits(base); valid=set(domain);t=len(domain)
    oriented=orient(seed);out=[]
    if len(rules)!=len(oriented):raise ValueError('wrong number of local rules')
    for (parent,x,y),rule in zip(oriented,rules):
        if len(rule)!=t or any(z not in valid for z in rule):
            raise ValueError('invalid parent digits')
        if parent==0 and any(rule):raise ValueError('nonzero shift at zero vertex')
        ax=tuple(a+z for a,z in zip(base,rule));by=tuple(a+z for a,z in zip(b,rule))
        if set(ax)!=valid or set(by)!=valid:raise ValueError('child cells not filled')
        out.extend((t*parent+z,t*x+a,t*y+c) for z,a,c in zip(rule,ax,by))
    extra,hook=cap_rows(len(base)//2,3*len(seed),cap)
    return out+extra,hook
