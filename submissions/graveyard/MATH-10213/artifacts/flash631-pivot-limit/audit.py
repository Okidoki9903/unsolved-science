"""Exact checks for the conventional Skolem pivot and two cactus counts."""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import comb
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


def pair_count(seq, size):
    pairs = sum(seq[i] * seq[size-i] for i in range(size+1))
    pairs += seq[size//2] if size%2==0 else 0
    require(pairs%2==0, "unordered pair count is not integral")
    return pairs//2


def add_factor(poly, weight, kinds):
    """Multiply a truncated series by (1-z**weight)**(-kinds)."""
    if kinds == 0:
        return
    for n in range(len(poly)-1,weight-1,-1):
        poly[n] += sum(poly[n-j*weight] * comb(kinds+j-1,j)
                       for j in range(1,n//weight+1))


def rooted_counts(max_order):
    product = [1]+[0]*max_order
    recurrent = [1]+[0]*max_order
    derivative = [0]*(max_order+1)
    for size in range(1,max_order+1):
        kinds = pair_count(product,size-1)
        add_factor(product,size,kinds)
        for j in range(size,max_order+1,size):
            derivative[j] += size*kinds
        n = sum(derivative[j]*recurrent[size-j] for j in range(1,size+1))
        require(n%size==0,"rooted recurrence did not divide")
        recurrent[size] = n//size
        require(recurrent[size]==product[size],"rooted generating function computations disagree")
    return product


def configuration_counts(rooted, max_order):
    counts=[1]+[0]*max_order
    for n in range(1,max_order+1):
        add_factor(counts,n,pair_count(rooted,n))
    return counts


def unrooted_count(rooted, n):
    """Leroux's dissymmetry identity in the block-count variable."""
    cube=sum(rooted[a]*rooted[b]*rooted[n-1-a-b] for a in range(n) for b in range(n-a))
    diagonal=rooted[(n-1)//3] if n%3==1 else 0
    require((diagonal-cube)%3==0,"dissymmetry count is not integral")
    return rooted[n]+(diagonal-cube)//3


def unrooted_avoiding(vanes, limit):
    """Count cacti with no vertex incident to exactly 'vanes' blocks."""
    # multisets[k][w] counts k unordered child triangles of total weight w.
    multisets = [[0] * (limit + 1) for _ in range(limit + 1)]
    multisets[0][0] = 1
    branch = [int(vanes != 1)]
    answer = [1]
    for weight in range(1, limit + 1):
        kinds = pair_count(branch, weight - 1)
        if kinds:
            for k in range(limit - 1, -1, -1):
                for old_weight in range(k, limit - weight + 1):
                    ways = multisets[k][old_weight]
                    if not ways:
                        continue
                    for copies in range(1, (limit - old_weight) // weight + 1):
                        multisets[k+copies][old_weight+copies*weight] += (
                            ways * comb(kinds+copies-1, copies))
        total = sum(row[weight] for row in multisets)
        branch.append(total - multisets[vanes-1][weight])
        vertex_rooted = total - multisets[vanes][weight]
        cube = sum(branch[a]*branch[b]*branch[weight-1-a-b]
                   for a in range(weight) for b in range(weight-a))
        diagonal = branch[(weight-1)//3] if weight % 3 == 1 else 0
        require((diagonal-cube) % 3 == 0, "nonintegral unrooted avoidance count")
        answer.append(vertex_rooted+(diagonal-cube)//3)
    return answer


@cache
def grow(node):
    """Adjoin a leaf triangle to each vertex in the rooted incidence description."""
    collection={tuple(sorted((*node,((),()))))}
    for i,(left,right) in enumerate(node):
        keep=node[:i]+node[i+1:]
        for side,other in ((left,right),(right,left)):
            for child in grow(side):
                collection.add(tuple(sorted((*keep,tuple(sorted((child,other)))))))
    return collection


def rooted_catalog(max_order):
    current={()}
    turns=[current]
    for _ in range(max_order):
        current={item for node in current for item in grow(node)}
        turns.append(current)
    return turns


def triples_of(node):
    rows=[]

    def walk(node,parent):
        for left,right in node:
            index=2*len(rows)+1
            rows.append((parent,index,index+1))
            walk(left,index)
            walk(right,index+1)

    walk(node,0)
    return rows


def incidence(triples):
    vertices={}
    for i,row in enumerate(triples):
        for x in row:
            vertices.setdefault(x,[]).append(i)
    return vertices


def rooted_codes(triples, vertices):
    """Canonical nested codes at all vertices of a known incidence tree."""
    @cache
    def code(v, previous):
        return tuple(sorted(tuple(sorted(code(w,i) for w in triples[i] if w!=v))
                            for i in vertices[v] if i!=previous))

    return {v:code(v,-1) for v in vertices}


def valid_cactus(triples, vertices):
    if len(vertices)!=2*len(triples)+1:
        return False
    visited=set()
    todo=[next(iter(vertices))]
    while todo:
        x=todo.pop()
        if x not in visited:
            visited.add(x)
            for i in vertices[x]:
                todo.extend(triples[i])
    return len(visited)==len(vertices)


def allowed_hubs(triples, vertices):
    cut={v for v,blocks in vertices.items() if len(blocks)>1}
    hubs=set(vertices)
    for row in triples:
        if set(row)<=cut:
            hubs.intersection_update(row)
    return hubs


def snake(triples, vertices):
    cut={v for v,blocks in vertices.items() if len(blocks)>1}
    return all(len(blocks)<=2 for blocks in vertices.values()) and all(
        sum(x in cut for x in row)<=2 for row in triples)


def skolem(n):
    hooked=n%4 in (2,3)
    top=2*n+hooked
    forbidden=(1<<(2*n-1)) if hooked else 0
    rows=[]
    for i in range(1,n+1):
        choices=[]
        for a in range(1,top-i+1):
            b=a+i
            mask=(1<<(a-1))|(1<<(b-1))
            if not mask & forbidden:
                choices.append((a,b,mask))
        rows.append(choices)
    witness=[None]*n

    def visit(i,used):
        if i==0:
            yield tuple(witness)
            return
        for a,b,mask in rows[i-1]:
            if not mask & used:
                witness[i-1]=(a,b)
                yield from visit(i-1,used|mask)

    yield from visit(n,forbidden)


def pivot_images(n, snake_only=False):
    """Exhaust the displayed translations for all perfect or hooked pairings."""
    hooked=n%4 in (2,3)
    rooted=set()
    unrooted=set()
    pairings=masks=valid=snakes=0
    example=None
    snake_example=None
    for pairs in skolem(n):
        pairings+=1
        choices=[i for i,(_,b) in enumerate(pairs,1)
                 if b+i<=2*n+hooked and not (hooked and b+i==2*n)]
        first=max(0,n-2) if snake_only else 0
        for k in range(first,len(choices)+1):
            for selected in combinations(choices,k):
                masks+=1
                starts={pairs[i-1][0] for i in selected}
                if any(pairs[i-1][1]+i in starts for i in selected):
                    continue
                triples=[]
                for i,(a,b) in enumerate(pairs,1):
                    t=i if i in selected else 0
                    triples.append((t,n+a+t,n+b+t))
                vertices=incidence(triples)
                if not valid_cactus(triples,vertices):
                    continue
                valid+=1
                for i in selected:
                    require(len(vertices[i])==1,"pivot lost its private vertex")
                require(0 in allowed_hubs(triples,vertices),"zero misses a triangle of cut vertices")
                lengths=sorted(abs(a-b) for t in triples for a,b in combinations(t,2))
                require(lengths==[*range(1,3*n),3*n+hooked],"wrong literal pivot differences")
                codes=rooted_codes(triples,vertices)
                rooted.add(codes[0])
                unrooted.add(min(codes.values()))
                if example is None and k and n in (4,6):
                    example={"pairs":pairs,"pivots":selected,"triples":triples}
                if snake(triples,vertices):
                    snakes+=1
                    if snake_example is None:
                        snake_example={"pairs":pairs,"pivots":selected,"triples":triples}
    return rooted,unrooted,{"pairings":pairings,"testedPivotSets":masks,
                            "validLabelings":valid,"nonemptyExample":example,
                            "snakeLabelings":snakes,"snakeExample":snake_example}


def obstruction(d):
    require(d>=5,"obstruction requires at least five off-hub triangles")
    blocks=[(0,1,2),(0,3,4),(3,5,6)]

    def add(parent):
        a=2*len(blocks)+1
        blocks.append((parent,a,a+1))

    for p in (1,2,5,6):
        add(p)
    for _ in range(d-5):
        add(1)
    for _ in range(3*d-2):
        add(0)
    return blocks


def count_math_controls():
    x=F(1,3)
    c=F(6,5)
    require(c*c*x*x<=c-1,"plane-tree majorant fails")
    tail=c*(x*x/2+x**3/(3*(1-x)))
    z=(1-x)/(1+x)
    lower_log=2*(z+z**3/3+z**5/5)
    require(tail==F(4,45) and lower_log>1+tail,"tree-series induction has no margin")
    require((1-x)**-6==F(729,64),"wrong rooted envelope bound")
    return {"rootedTreeLogLower":str(lower_log),"rootedTreeTailUpper":str(tail),
            "rootedEnvelopeAtOneThird":"729/64"}


def audit():
    rooted=rooted_counts(40)
    k=next(i for i,r in enumerate(rooted) if r>3**(i+1))
    configurations=configuration_counts(rooted,16)
    known=[1,1,4,11,38,119]
    require(configurations[:len(known)]==known,"configuration controls disagree")
    catalog=rooted_catalog(8)
    observed={}
    trimmed=[set() for _ in range(5)]
    avoided={v:unrooted_avoiding(v,25) for v in range(1,14)}
    boundary_counts={}
    for m in range(2,13):
        sharp=unrooted_count(rooted,2*m)-avoided[m][2*m]
        stable=unrooted_count(rooted,2*m+1)-avoided[m+1][2*m+1]
        require(sharp+1==configurations[m]==stable,"stabilization threshold failed")
        boundary_counts[m]={"atVanesEqualM":sharp,"atVanesEqualMPlusOne":stable}
    for n in range(1,len(catalog)):
        require(len(catalog[n])==rooted[n],"literal rooted enumeration disagrees")
        all_unrooted=set()
        eligible=set()
        eligible_rooted=set()
        by_vanes={v:set() for v in range(1,n+1)}
        for shape in catalog[n]:
            triples=triples_of(shape)
            vertices=incidence(triples)
            codes=rooted_codes(triples,vertices)
            require(codes[0]==shape,"rooted code round-trip failed")
            key=min(codes.values())
            all_unrooted.add(key)
            for v in {len(incident) for incident in vertices.values()}:
                by_vanes[v].add(key)
            if allowed_hubs(triples,vertices):
                eligible.add(key)
            if 0 in allowed_hubs(triples,vertices):
                eligible_rooted.add(shape)
            m=n-len(shape)
            if m<len(trimmed):
                trimmed[m].add(tuple(pair for pair in shape if pair!=((),())))
        pivoted_root,pivoted,data=pivot_images(n)
        require(pivoted_root<=eligible_rooted and pivoted<=eligible,"pivot images exceed structural bound")
        require(len(all_unrooted)==unrooted_count(rooted,n),"literal unrooted census disagrees with Leroux")
        require(all(len(keys)==len(all_unrooted)-avoided[v][n] for v,keys in by_vanes.items()),
                "unmarked windmill count disagrees with literal enumeration")
        data.update({"rootedCacti":len(catalog[n]),"unrootedCacti":len(all_unrooted),
                     "eligibleByStructure":len(eligible),"conventionalPivotImages":len(pivoted)})
        observed[n]=data

    require([len(bucket) for bucket in trimmed]==configurations[:len(trimmed)],
            "literal pendant configurations disagree with Euler transform")
    for m,bucket in enumerate(trimmed):
        unmarked=set()
        vanes=m+2
        for core in bucket:
            padded=tuple(sorted(core+(((),()),)*(vanes-len(core))))
            triples=triples_of(padded)
            vertices=incidence(triples)
            require(len(vertices[0])==vanes and all(len(row)<vanes for v,row in vertices.items() if v),
                    "stabilized windmill has no unique maximum-degree hub")
            unmarked.add(min(rooted_codes(triples,vertices).values()))
        require(len(unmarked)==configurations[m],"unmarked windmills lost a stabilized configuration")
    for n in (9,10):
        _,_,observed[n]=pivot_images(n,snake_only=True)
        observed[n]["snakeOnly"]=True
    require([observed[n]["snakeLabelings"] for n in range(1,11)]==[1,2,5,3,1,0,0,0,0,0],
            "snake controls disagree")
    for d in range(5,41):
        blocks=obstruction(d)
        vertices=incidence(blocks)
        require(valid_cactus(blocks,vertices) and len(blocks)==4*d,"invalid obstruction")
        require(sum(0 not in row for row in blocks)==d,"wrong off-hub count")
        require(not allowed_hubs(blocks,vertices),"a hub survives in the counterexample")
    small=obstruction(5)[:7]
    require(valid_cactus(small,incidence(small)) and not allowed_hubs(small,incidence(small)),
            "seven-block obstruction failed")
    return {"rootedCoefficientsThrough40":rooted,"firstGrowthCertificate":{
                "k":k,"rootedCount":rooted[k],"comparison":3**(k+1)},
            "configurationCoefficientsThrough16":configurations,
            "literalConfigurationOrders":4, "finitePivotChecks":observed,
            "unmarkedCensusThroughOrder":8, "unmarkedThresholdChecks":boundary_counts,
            "obstructionOrders4d":[5,40], "unextendedObstruction":small,
            "analyticNumeratorChecks":count_math_controls()}


if __name__=="__main__":
    print(json.dumps(audit(),indent=2))
