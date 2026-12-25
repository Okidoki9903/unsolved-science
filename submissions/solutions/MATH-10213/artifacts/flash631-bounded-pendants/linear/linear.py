"""Direct linear-size ordinary affine seeds for rooted triangular cores."""

from dataclasses import dataclass
from itertools import combinations, combinations_with_replacement
import json


def require(condition, message):
    if not condition:
        raise ValueError(message)


@dataclass(frozen=True)
class Plan:
    span: int
    vertices: tuple
    switches: tuple
    helpers: tuple

    @property
    def prefix(self):
        e = self.span // 3
        return 4 * ((7 * e + 3) // 4)

    @property
    def r(self):
        return 3 * self.prefix + 1

    @property
    def boundary(self):
        return 4 * self.r + 2

    @property
    def seed_order(self):
        return 3 * self.r + 1


def choices(span, colour, mark):
    """Return the admissible triples of marks in A, B, C order."""
    if colour == "A" and mark == 0:
        return ((0, v, -v) for v in range(1, span+1))
    if colour == "A":
        lo, hi = max(1, mark-3*span), min(2*span, mark-1)
        return ((mark, mark-t, t) for t in range(lo, hi+1))
    if colour == "B":
        lo, hi = max(1, span+1-mark), min(2*span, 4*span-mark)
        return ((mark+t, mark, t) for t in range(lo, hi+1))
    lo, hi = max(1, span+1-mark), min(3*span, 4*span-mark)
    return ((v+mark, v, mark) for v in range(lo, hi+1))


def plan(parents):
    """A parent ID p for block i satisfies 0 <= p <= 2*i."""
    span = 3 * len(parents)
    vertices = [("A", 0)]
    used = {"A": {0}, "B": set(), "C": set()}
    sums = set()
    switches = []
    for i, parent in enumerate(parents):
        require(type(parent) is int and 0 <= parent <= 2*i, "invalid core parent")
        colour, mark = vertices[parent]
        child_colours = [c for c in "ABC" if c != colour]
        for x,v,t in choices(span, colour, mark):
            s = x+v
            row = dict(zip("ABC",(x,v,t),strict=True))
            if s not in sums and all(row[c] not in used[c] for c in child_colours):
                break
        else:
            raise ValueError("greedy mark range exhausted")
        for c in child_colours:
            vertices.append((c,row[c]))
            used[c].add(row[c])
        switches.append((s,parent,2*i+1,2*i+2))
        sums.add(s)
    helpers = tuple(sorted(t for t in used["C"] if t > 0))
    return Plan(span,tuple(vertices),tuple(switches),helpers)


def end_pos(r, a):
    return 3*r+3-a if a <= r+1 else 5*r+4-a


def extremal_pairs(r):
    for start in range(1, 2*r+2):
        yield start, end_pos(r,start)


def ordinary_pairs(r):
    """Köhler construction, Dyer et al. (2012), Table 8."""
    require(r >= 0 and r%4 == 0, "Köhler order must be a nonnegative multiple of four")
    if r == 0:
        return
    m = r//4
    for i in range(1,m):
        yield i,4*m-i
        yield m-1+i,3*m-1-i
    yield 2*m-1,6*m-1
    yield 3*m-1,3*m
    for i in range(1,2*m):
        yield 4*m-1+i,8*m-i
    yield 6*m,8*m


def label_mark(data, colour, mark):
    if colour == "A":
        return 2*mark
    if colour == "B":
        return 3*data.r-2*mark
    return -(data.boundary+mark)


def coefficients(a, b):
    a,b = sorted((a,b))
    return (1,-a-b) if a < 0 <= b else (0,b-a)


def spectrum(triple):
    return sorted(coefficients(a,b) for a,b in combinations(triple,2))


def check_plan(parents, data):
    """Check every altered edge and the global free slots without expanding the seed."""
    span,r,prefix,n0 = data.span,data.r,data.prefix,data.seed_order
    b = data.boundary
    e = len(parents)
    require(span==3*len(parents) and len(data.vertices)==2*len(parents)+1,
            "incomplete core")
    require(data.vertices[0]==("A",0) and len(set(data.vertices))==len(data.vertices),
            "duplicate colour mark or invalid hub")
    require(len(data.switches)==len(parents) and len({row[0] for row in data.switches})==len(parents),
            "repeated or missing switch")
    require(7*e<=prefix<=7*e+3 and prefix%4==0 and 3*n0+1<=189*e+94,
            "wrong linear threshold")
    labels = [label_mark(data,*v) for v in data.vertices]
    require(len(set(labels))==len(labels),"core labels collide")
    require(all(label%2==0 if colour=="A" else label>r if colour=="B" else label<0
                for ((colour,_),label) in zip(data.vertices,labels,strict=True)),
            "core label separation failed")
    negative_origins = set()
    dropped_first = set()
    for i, (s,p,u,v) in enumerate(data.switches):
        require((p,u,v)==(parents[i],2*i+1,2*i+2),"wrong topology")
        row = dict(data.vertices[j] for j in (p,u,v))
        require(set(row)==set("ABC"),"core triangle is not three-coloured")
        x,y,t = (row[c] for c in "ABC")
        require((x==0 and p==0) or span+1<=x<=4*span,"out-of-range A mark")
        require(1<=y<=3*span and t==x-y,"bad B mark or mark relation")
        c_vertex = next(j for j in (p,u,v) if data.vertices[j][0]=="C")
        if p == 0:
            require(1<=y<=span and t<0,"bad hub triangle C mark")
            negative_origins.add(c_vertex)
        if t < 0:
            require(c_vertex in negative_origins,"negative C mark has no root origin")
        else:
            require(1<=t<=2*span,"out-of-range C mark")
        require(s==x+y and 1<=s+1<=r,"switch is outside the second extremal family")
        start = r+2+s
        a, q = start, end_pos(r,start)
        require(q==b-s and q-a==3*r-2*s and not {a,q}&dropped_first,"wrong released slots")
        dropped_first.update((a,q))
        require(spectrum((labels[p],labels[u],labels[v]))==spectrum((0,-a,-q)),
                "switched triangle changed an edge length")
    require(negative_origins=={i for i,(c,t) in enumerate(data.vertices) if c=="C" and t<0},
            "wrong negative C inventory")
    require({-labels[i] for i in negative_origins}<=dropped_first,"negative C labels were not freed")
    require(data.helpers==tuple(sorted(t for c,t in data.vertices if c=="C" and t>0)),
            "helper inventory does not match positive C marks")
    helper_lows = set()
    for t in data.helpers:
        require(1<=t<=prefix+1,"helper is outside the first extremal family")
        end = end_pos(prefix,t)
        gap, q = end-t,b+end
        require(1<=gap<=r and gap%2==1 and gap not in helper_lows,"bad fixed helper label")
        helper_lows.add(gap)
        require(spectrum((0,gap,-q))==spectrum((0,-(b+t),-q)),
                "helper changed an edge length")
    require(all(0<=a<=n0 or 1<=-a<=2*n0 for a in labels),"label outside final box")


def materialize(data):
    """Build the explicit symbolic graph only for moderate replay sizes."""
    r,prefix,b = data.r,data.prefix,data.boundary
    labels = [label_mark(data,*v) for v in data.vertices]
    blocks = [(p,a,c) for _,p,a,c in data.switches]

    def append(a,b):
        index = len(labels)
        labels.extend((a,b))
        blocks.append((0,index,index+1))

    replaced = {r+2+s for s,_,_,_ in data.switches}
    for a,b0 in extremal_pairs(r):
        if a not in replaced:
            append(-a,-b0)
    helpers = set(data.helpers)
    for a,b0 in extremal_pairs(prefix):
        append(b0-a if a in helpers else -(b+a),-(b+b0))
    tail = b + 4*prefix+2
    for a,b0 in ordinary_pairs(prefix):
        append(-(tail+a),-(tail+b0))
    return labels,blocks


def check_graph(labels, blocks, n):
    """Check literal differences from endpoints without symbolic edge bookkeeping."""
    order = len(blocks)
    actual = [a if a>=0 else n-a for a in labels]
    require(len(actual)==2*order+1 and len(set(actual))==len(actual)
            and actual[0]==0 and max(actual)<=n+2*order,"invalid literal vertex labels")
    edges = []
    for p,a,b in blocks:
        x,y,z = actual[p],actual[a],actual[b]
        edges.extend((abs(x-y),abs(x-z),abs(y-z)))
    require(sorted(edges)==[*range(1,order+1),*range(n+1,n+2*order+1)],
            "invalid literal difference spectrum")


def all_vertex_types(max_order):
    """Build every rooted incidence tree by its multiset of child triangles."""
    vertex = [[()]]
    blocks = []
    for size in range(1,max_order+1):
        for a in range((size-1)//2+1):
            b = size-1-a
            pairs = (combinations_with_replacement(vertex[a],2) if a==b else
                     ((u,v) for u in vertex[a] for v in vertex[b]))
            blocks.extend((tuple(sorted(row)),size) for row in pairs)

        def bags(length,first):
            if not length:
                yield ()
                return
            for i in range(first,len(blocks)):
                block,weight = blocks[i]
                if weight<=length:
                    for tail in bags(length-weight,i):
                        yield (block,) + tail

        vertex.append(sorted({tuple(sorted(row)) for row in bags(size,0)}))
    return vertex


def rooted_core(shape):
    parents = []

    def visit(node, parent):
        for left,right in node:
            if parent==0 and not left and not right:
                continue
            first = 2*len(parents)+1
            parents.append(parent)
            visit(left,first)
            visit(right,first+1)

    visit(shape,0)
    return tuple(parents)


def controls():
    width_checks = 0
    for span in (1,2,3,9,24):
        marks = [("A",0)]
        marks.extend(("A",x) for x in range(span+1,4*span+1))
        marks.extend(("B",v) for v in range(1,3*span+1))
        marks.extend(("C",t) for t in range(-span,2*span+1) if t)
        for colour,mark in marks:
            rows = list(choices(span,colour,mark))
            require(len(rows)>=span,"parent range has too few choices")
            offset = "ABC".index(colour)
            require(all(row[offset]==mark for row in rows),"choices changed the parent")
            candidates = [[row[j] for row in rows] for j in range(3) if j != offset]
            candidates.append([x+v for x,v,_ in rows])
            require(all(len(set(row))==len(rows) for row in candidates),"a mark map is not injective")
            width_checks += 1

    counts = {}
    literal = 0
    for e,types in enumerate(all_vertex_types(8)):
        counts[e] = len(types)
        for shape in types:
            core = rooted_core(shape)
            data = plan(core)
            check_plan(core,data)
            labels,blocks = materialize(data)
            require(len(blocks)==data.seed_order and sum(p!=0 for p,_,_ in blocks)==sum(p!=0 for p in core),
                    "materialization changed the core or order")
            check_graph(labels,blocks,data.seed_order)
            literal += 1

    large = {
        "path_256": (0,)+tuple(2*i for i in range(1,256)),
        "branched_255": (0,)+tuple(i for i in range(1,255)),
        "reused_negative_parent": (0,)+(2,)*129,
        "multiple_hub_and_negative_parents": (0,0,2,4,2,6,4,8,0,18),
    }
    negative = {}
    for name,core in large.items():
        data = plan(core)
        check_plan(core,data)
        negative[name]=sum(c=="C" and t<0 for c,t in data.vertices)
    repeated = plan(large["reused_negative_parent"])
    require(repeated.vertices[2][0]=="C" and repeated.vertices[2][1]<0,
            "repeated parent control must use a negative C mark")

    demo=plan(large["multiple_hub_and_negative_parents"])
    labels,blocks=materialize(demo)
    check_graph(labels,blocks,demo.seed_order+13)
    literal+=1
    final=3*demo.seed_order+1
    for a,b in extremal_pairs(demo.seed_order):
        i=len(labels)
        labels.extend((-(2*demo.seed_order+a),-(2*demo.seed_order+b)))
        blocks.append((0,i,i+1))
    check_graph(labels,blocks,final)
    literal+=1

    base_r=plan((0,0,0,0,0)).prefix
    pair=list(ordinary_pairs(base_r))
    require(sorted(x for p in pair for x in p)==list(range(1,2*base_r+1))
            and sorted(b-a for a,b in pair)==list(range(1,base_r+1)),"bad initial Skolem table")
    good = plan((0,))
    rejected=0
    for bad in (
        lambda: plan((1,)),
        lambda: plan((0,-1)),
        lambda: check_plan((0,), Plan(good.span,good.vertices,good.switches,(1,))),
        lambda: check_plan((0,), Plan(good.span,good.vertices,((0,0,1,2),),good.helpers)),
    ):
        try:
            bad()
        except ValueError:
            rejected+=1
        else:
            raise ValueError("invalid control was accepted")
    return {"parentRangeChecks":width_checks,
            "allRootedShapesByOrder":counts, "compactShapeChecks":sum(counts.values())+len(large),
            "literalChecks":literal, "compactLargeCores":{name:len(core) for name,core in large.items()},
            "negativeCMarksByControl":negative,"literalFinalOrder":final,"invalidControlsRejected":rejected}


if __name__ == "__main__":
    print(json.dumps(controls(),indent=2))
