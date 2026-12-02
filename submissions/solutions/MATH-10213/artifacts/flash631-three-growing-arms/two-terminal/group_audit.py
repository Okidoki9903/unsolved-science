"""Recover grouped junctions and rooted continuations from physical triangles."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from runpy import run_path
import json


HERE = Path(__file__).resolve().parent
audit = run_path(str(HERE/"audit.py"))
build = run_path(str(HERE/"bridge.py"))["build"]
captures = []
audit["Capture"].__init__.__globals__["captures"] = captures
native_inventory = build.__globals__["shared"]["Inventory"]


def gap(row):
    a,b,c = sorted(row)
    return min(b-a,c-b)


def require(condition, message, *details):
    if not condition:
        raise ValueError(message,*details)


def marker_gaps(m, e, groups):
    """Derive marker gaps from the declared sites and the width-bank formula."""
    q = left = 0
    for a,r in groups:
        left += r*((a-q)%2)
        q += r
    f = q%2
    if e==-1:
        shift = left-q//2
        b = int(m%3==1)
        h1 = max(j for j in range(3*m//4-5,3*m//4+1)
                 if j%2==f and (j+b+1+f+shift)%3==0)
    else:
        h1 = 7*m//8-(7*m//8-f)%2
    h2 = 15*m//16-(15*m//16-1+f)%2
    opening = {-1:4*m-1,0:4*m-1,1:4*m+1,2:4*m+2}[e]
    return opening,(-opening+2*h1,-opening+2*h2)


def score_groups(rows, e, parents, sites, groups, *, absorbed=False):
    """Ignore row order and vertex order. Identify triangles by their physical gaps."""
    n,k = len(rows),len(parents)
    audit["check_spectrum"](rows,e)
    m = (n-e)//4
    require(n==4*m+e,"order has the wrong residue")
    opening,(start,end) = marker_gaps(m,e,tuple((a-1,r) for a,r in groups) if absorbed else groups)
    tree = defaultdict(list)
    for row in rows:
        node = -gap(row)
        tree[node].extend(row)
        for vertex in row:
            tree[vertex].append(node)
    require(start in tree and end in tree and start!=end,"missing end markers")
    predecessor = {start:None}
    search = [start]
    for node in search:
        for other in tree[node]:
            if other==predecessor[node]:
                continue
            require(other not in predecessor,"cycle in physical incidence tree")
            predecessor[other] = node
            search.append(other)
    require(len(search)==len(tree),"disconnected physical incidence tree")
    path = [end]
    while path[-1]!=start:
        path.append(predecessor[path[-1]])
    path.reverse()
    if absorbed:
        roots = [v for v in tree[start] if v!=path[1] and len(tree[v])>1]
        require(len(roots)==1,"missing unique absorbed endpoint root")
        joint = roots[0]
        branches = set(tree[joint])-{start}
        require(len(branches)==1,"missing unique absorbed triangle")
        block = branches.pop()
        predecessor[start],predecessor[joint],predecessor[block] = joint,block,None
        path[:0] = [block,joint]
        start = block
    spine = set(path)
    q = sum(r for _,r in groups)
    require(len(path)==2*(n-k-q)-1,"wrong marked spine length")

    # Intern rooted shapes so comparison stays iterative even for deep pieces.
    codes = {}

    def shape(triangle, children):
        key = triangle,tuple(sorted(children))
        return codes.setdefault(key,len(codes))

    actual,size = {},{}
    for node in reversed(search):
        if node not in spine:
            children = [other for other in tree[node] if predecessor[other]==node]
            actual[node] = shape(node<0,(actual[other] for other in children))
            size[node] = int(node<0)+sum(size[other] for other in children)
    host_count = len(sites)+2
    named = [[] for _ in range(host_count+2*k)]
    for i in range(k-1,-1,-1):
        first = host_count+2*i
        block = shape(True,(shape(False,named[first]),shape(False,named[first+1])))
        named[parents[i]].append(block)
    expected = [shape(False,children) for children in named[:host_count]]
    empty = shape(False,())

    def continuation(block, parent=None):
        roots = [v for v in tree[block] if v not in spine and v!=parent]
        active = [root for root in roots if size[root]]
        require(len(active)<=1,"both private vertices carry a continuation")
        return (actual[active[0]],size[active[0]]) if active else (empty,0)

    observed = {}
    consumed = 0
    for block,wanted in zip((start,end),expected[:2],strict=True):
        rooted,blocks = continuation(block)
        require(rooted==wanted,"wrong end continuation")
        consumed += blocks

    first_g = 1+2*m+int(e!=-1)+int(e==-1 and m%3==1)
    site_ids = {j:i for i,j in enumerate(sites,2)}
    events = [(j,0) for j in sites
              if not any(a<=j<a+r for a,r in groups)] + list(groups)
    removed = 0
    for a,r in sorted(events):
        position = first_g+a-removed
        if r:
            hub = path[2*position-1]
            branches = set(tree[hub])-spine
            offshoots = {-opening+2*(j-absorbed) for j in range(a,a+r)}
            require(branches==offshoots,"wrong offshoots at physical hub",a,r)
            for j in range(a,a+r):
                block = -opening+2*(j-absorbed)
                rooted,blocks = continuation(block,hub)
                require(rooted==(expected[site_ids[j]] if j in site_ids else empty),
                        "wrong offshoot continuation",j)
                if j in site_ids:
                    observed[j] = rooted
                consumed += blocks
            removed += r
        else:
            block = path[2*position]
            require(block==-opening+2*(a-absorbed),"wrong physical T triangle",a)
            rooted,blocks = continuation(block)
            require(rooted==expected[site_ids[a]]!=empty,"wrong T continuation",a)
            observed[a] = rooted
            consumed += blocks
    require(set(observed)==set(sites) and consumed==k,"unrecovered rooted triangles")


class VerifiedCapture(audit["Capture"]):
    """Check the constructor's identity map before the independent scoring pass."""

    def __init__(self, n, e):
        super().__init__(n,e)
        self.inventory = native_inventory(n,e)

    def emit(self, p, q, triangle, identities):
        self.inventory.emit(p,q,triangle,identities)
        super().emit(p,q,triangle,identities)

    def finish(self):
        self.inventory.finish()
        super().finish()


build.__globals__["shared"] = dict(build.__globals__["shared"], Inventory=VerifiedCapture)


def check_emission(rows, e, parents, sites):
    """Check restoration of the parent list after placing the reserved leaf."""
    n,k = len(rows),len(parents)
    m = (n-e)//4
    first,last = rows[n-k-2:n-k]
    first_g = 1+2*m+int(e!=-1)+int(e==-1 and m%3==1)
    named = [first[1],last[1],*[rows[first_g+j-1][2] for j in sites]]
    for parent,row in zip(parents,rows[-k:],strict=True):
        require(row[0]==named[parent],"graft order changed during reservation")
        named.extend(row[1:])
    unit = next((i for i,row in enumerate(rows[-k:]) if gap(row)==1),None)
    return unit,named[:len(sites)+2]


def threshold(q, k, s):
    return 1024*(q+1)+72*(k+2)+24*s


def arrange(m, profile, extra_sites, at_upper):
    j = (m+3)//4+4*int(extra_sites)
    q = 0
    groups = []
    for left,r in profile:
        j += (int(left)+q-j)%2
        groups.append((j,r))
        j += r+2
        q += r
    t_sites = (groups[0][0]-3,groups[0][0]-2,j) if extra_sites else ()
    if at_upper:
        rightmost = max((*[a+r-1 for a,r in groups],*t_sites))
        shift = 2*((m//2-rightmost)//2)
        groups = [(a+shift,r) for a,r in groups]
        t_sites = tuple(v+shift for v in t_sites)
    return tuple(groups),t_sites


def run_case(counts, m, e, parents, sites, groups, upper_choice):
    q = sum(r for _,r in groups)
    bound = (m-38-8*q)//24

    def select(i, menu):
        require(len(menu)>=bound-3*i-len(sites)-4,"short grouped donor menu")
        counts["menus"] += 1
        return menu[-1] if upper_choice is True or upper_choice is None and i%2 else menu[0]

    modes,n = build(m,e,parents,select,sites=sites,groups=groups)
    rows = captures.pop().rows
    require(len(rows)==n,"wrong reported order")
    physical = [row[::-1] for row in rows[::-1]]
    score_groups(physical,e,parents,sites,groups)
    unit,roots = check_emission(rows,e,parents,sites)
    if e!=2 and not (e==-1 and m%3==1):
        hosts = 2+len(sites)
        leaves = [i for i in range(len(parents))
                  if all(hosts+2*i+s not in parents for s in (0,1))]
        nested = [i for i in leaves if parents[i]>=hosts]
        direction = -1 if e==-1 else 1
        expected_leaf = (nested[0] if nested else
                         min(leaves,key=lambda i:(direction*roots[parents[i]],i)))
        require(unit==expected_leaf,"wrong leaf reserved")
        counts["nested reserved leaves"] += bool(nested)
        counts["reserved leaf moved"] += unit!=len(parents)-1
    else:
        require(unit is None,"unexpected unit donor")
    if e==-1 and m%3==1:
        before = surplus = 0
        for a,r in groups:
            surplus += r*((a-before)%2)
            before += r
        surplus -= q//2
        center = 2*(m-surplus)//3
        for j in range(center-2,center+3):
            if j+(j+1-q%2)//2!=m-surplus:
                continue
            tip = 3*n+1-rows[2*m+1+j][2]
            require(tip==6*m+1-3*j,"wrong O'Keefe splice repair",j)
            counts["checked O'Keefe splice repairs"] += 1
            counts["O'Keefe splice repairs below 4m"] += tip<4*m
    counts.update(modes)
    counts["graphs"] += 1
    counts["triangles"] += n
    counts["compulsory offshoots"] += q
    counts["maximum group size"] = max(counts["maximum group size"],max(r for _,r in groups))
    return rows,roots


def rejects(callback, message=None):
    try:
        callback()
    except ValueError as error:
        if message is not None:
            require(error.args[0]==message,"unexpected rejection",error)
    else:
        raise ValueError("negative control passed")


def main():
    counts = Counter()
    profiles = (
        ((False,1),), ((True,1),), ((False,2),), ((True,2),),
        ((False,3),), ((False,5),),
        ((False,3),(True,2)), ((True,3),(False,2)),
        ((True,2),(False,2)), ((False,2),(True,2)),
        ((True,1),(False,1),(True,2)),
    )
    by_residue,signs = Counter(),defaultdict(set)
    for e in (-1,0,1,2):
        for i,profile in enumerate(profiles):
            q = sum(r for _,r in profile)
            surplus = sum(r for left,r in profile if left)-q//2
            for shift in range(6):
                has_t = (i+shift)%2==0
                active_count = (shift%3)*q//2
                s = 3*has_t+active_count
                hosts = 2+s
                parents = (0,*range(2,hosts),0,hosts+1,hosts+3)
                m = threshold(q,len(parents),s)+shift
                if e==2 and surplus>0:
                    continue
                groups,t_sites = arrange(m,profile,has_t,at_upper=bool(i%2))
                pendants = [j for a,r in groups for j in range(a,a+r)]
                sites = tuple(sorted((*t_sites,*pendants[:active_count])))
                run_case(counts,m,e,parents,sites,groups,upper_choice=(False,True,None)[shift%3])
                by_residue[e] += 1
                signs[(e,e==-1 and m%3==1,q%2)].add((surplus>0)-(surplus<0))

    groups = ((1801,3),)
    sites = (1801,1802,1803)
    parents = (2,3,4,3)
    m = threshold(3,len(parents),len(sites))
    for e in (-1,0,1):
        m_e = m+int(e==-1 and m%3==1)
        rows,roots = run_case(counts,m_e,e,parents,sites,groups,upper_choice=True)
        require(set((roots[3]-1,roots[3]+1))=={roots[2],roots[4]},
                "last parent is not blocked on both sides")
        counts["deliberately blocked last parents"] += 1
        by_residue[e] += 1
    parents = (2,6,8,10,3,4,3)
    m = threshold(3,len(parents),len(sites))
    rows,_ = run_case(counts,m,0,parents,sites,groups,upper_choice=True)
    counts["deep nested reservation case"] += 1
    by_residue[0] += 1

    q = 31
    parents = (1,1,0,3,4,6)
    m = threshold(q,len(parents),0)
    groups,_ = arrange(m,((False,q),),False,at_upper=True)
    run_case(counts,m,2,parents,(),groups,upper_choice=True)
    counts["large entirely bare group"] += 1
    by_residue[2] += 1
    m += (1-m)%3
    groups,_ = arrange(m,((False,q),),False,at_upper=True)
    run_case(counts,m,-1,parents,(),groups,upper_choice=True)
    counts["large entirely bare group"] += 1
    by_residue[-1] += 1

    groups = ((1801,3),)
    sites = (1801,1802,1803)
    m = threshold(3,7,3)
    invalid_groups = (
        (m,((1801,0),)), (m,((m//4-1,2),)), (m,((m//2,2),)),
        (m+1024,((1801,3),(1805,1))), (m+1024,((1801,3),(1800,1))),
    )
    for bad_size,bad_groups in invalid_groups:
        rejects(lambda: build(bad_size,0,(0,1),groups=bad_groups),
                "invalid or insufficiently separated junction group")
        counts["rejected invalid inputs"] += 1
    rejects(lambda: build(m,0,(0,1),groups=groups,sites=(1801,)),
            "input outside high-degree junction family")
    rejects(lambda: build(m,0,(2,),groups=groups,sites=(1801,),vertex_sites=(1801,)),
            "input outside high-degree junction family")
    counts["rejected invalid inputs"] += 2
    for j in (1800,1804):
        rejects(lambda: build(m,0,(2,),sites=(j,),groups=groups),
                "attachment site touches a junction group")
        counts["rejected invalid inputs"] += 1
    for m_bad,e_bad,p_bad,g_bad,s_bad,msg in (
        (m-1,0,(2,6,8,10,3,4,3),groups,sites,"input outside high-degree junction family"),
        (m,2,(0,),groups,(),"junction rail surplus has the wrong sign"),
    ):
        rejects(lambda: build(m_bad,e_bad,p_bad,sites=s_bad,groups=g_bad),msg)
        counts["rejected invalid inputs"] += 1
    for suspect,wrong_parents,wrong_sites,wrong_groups in (
        (rows, (3,6,8,10,2,4,3), sites, groups),
        (rows, (2,6,8,10,3,4,3), (1801,1802,1805), groups),
        (rows, (2,6,8,10,3,4,3), sites, ((1803,3),)),
        (rows[:-1]+rows[:1], (2,6,8,10,3,4,3), sites, groups),
    ):
        rejects(lambda: score_groups(suspect,0,wrong_parents,wrong_sites,wrong_groups))
        counts["rejected physical graph controls"] += 1
    sign_profiles = {}
    for (e,spliced,f),values in sorted(signs.items()):
        require(values==({-1,0} if e==2 else {-1,0,1}),"missing sign/phase case")
        sign_profiles[f"{e}/{int(spliced)}/{f}"] = sorted(values)
    require(len(sign_profiles)==10 and counts["O'Keefe splice repairs below 4m"]>0,
            "missing residue/phase case or low splice repair")
    return {"source_sha256":{p:sha256((HERE/p).read_bytes()).hexdigest()
                             for p in ("bridge.py","audit.py","group_audit.py","../terminal/check.py")},
            "graphs_by_residue":dict(by_residue),"signs_by_residue_splice_phase":sign_profiles,
            "totals":dict(counts)}


if __name__=="__main__":
    print(json.dumps(main(),indent=2))
