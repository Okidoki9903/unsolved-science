"""Independent integer replay of protected gadgets, finite labels and extension examples."""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import json

HERE=Path(__file__).resolve().parent


def require(ok, why):
    if not ok:
        raise ValueError(why)


def core(name):
    if name == "path":
        blocks=[(0,1,4),(1,2,5),(2,3,6)]
    elif name == "star":
        blocks=[(0,1,4),(0,2,5),(0,3,6)]
    else:
        require(name=="mixed","unknown skeleton")
        blocks=[(0,1,2),(0,3,4)]
    degree=Counter(v for block in blocks for v in block)
    last=max(degree)
    for i in range(4):
        if degree[i]==1:
            blocks.append((i,last+1,last+2))
            last+=2
    return blocks


def cases():
    for name in ("mixed","path","star"):
        # Automorphisms are recalculated directly on the subset of cut vertices in every block.
        blocks=core(name)
        cutsets=sorted(tuple(sorted(x for x in b if x<4)) for b in blocks)
        sym=[p for p in permutations(range(4))
             if sorted(tuple(sorted(p[x] for x in s)) for s in cutsets)==cutsets]
        for a,b in permutations(range(4),2):
            if (a,b)==min((p[a],p[b]) for p in sym):yield name,a,b


def unpack(task,rec):
    name,root,second=task
    r,u=rec["R"],rec["U"]
    labels={int(i):v for i,v in rec["labels"].items()}
    require(labels[root]==0 and labels[second]==-u,"anchor")
    blocks=[b for b in core(name) if not (root in b and sum(v<4 for v in b)==1)]
    require(set(labels)==set().union(*map(set,blocks)),"core vertex IDs")
    require(len(labels)==len(set(labels.values())),"duplicated fixed vertex")
    fixed=[tuple(labels[v] for v in b) for b in blocks]
    extra=[tuple(b) for b in rec["root"]]
    require(all(len(b)==3 and b[0]==0 for b in extra),"plain root triple")
    require(len(fixed)+len(extra)==r,"source order")
    return fixed,extra,tuple(labels[i] for i in range(4))


def expand(triples,t):
    return [tuple(x if x>=0 else t-x for x in block) for block in triples]


def labels_ok(task,triangles,hubs,n,b):
    name,root,second=task
    eps=int(n%4 in (2,3))
    vertices=Counter(v for tri in triangles for v in tri)
    require(len(triangles)==n and len(vertices)==2*n+1,"graph order")
    require(0<=min(vertices) and max(vertices)<=3*n+eps,"label range")
    gaps=sorted(abs(x-y) for tri in triangles for x,y in combinations(tri,2))
    require(gaps==list(range(1,3*n))+[3*n+eps],"edge differences")
    blocks=core(name)
    expected=Counter(v for tri in blocks for v in tri if v<4)
    expected[root]+=n-len(blocks)-b
    expected[second]+=b
    require(set(hubs)=={v for v,d in vertices.items() if d>1},"cut vertices")
    require(all(vertices[hubs[v]]==expected[v] for v in range(4)),"hub loads")
    # Check incidence of every bridge independently of the degree sequence.
    actual_bridges=sorted(sorted(i for i,v in enumerate(hubs) if v in tri)
                          for tri in triangles if sum(v in tri for v in hubs)>1)
    expected_bridges=sorted(sorted(v for v in tri if v<4) for tri in blocks
                            if sum(v<4 for v in tri)>1)
    require(actual_bridges==expected_bridges,"bridge topology")


def seed_ok(task,rec):
    fixed,extra,hubs=unpack(task,rec)
    r,u=rec['R'],rec['U']
    require(r>=len(core(task[0])) and 1<=u<=r,"protected order or offset")
    vertices={v for tri in fixed+extra for v in tri}
    require(len(vertices)==2*r+1,"symbolic distinctness")
    require(all(x<u for x in vertices if x>=0),"seed low band")
    eps=int(r%4 in (2,3))
    require(all(-x<=2*r+eps for x in vertices if x<0),"seed high band")
    # (0,x) is a constant difference, (1,x) is T+x.
    actual=[]
    for tri in fixed+extra:
        for x,y in combinations(tri,2):
            if (x<0)==(y<0):
                actual.append((0,abs(x-y)))
            else:
                actual.append((1,-min(x,y)-max(x,y)))
    expected=[(0,j) for j in range(1,r+1)]+[(1,j) for j in range(1,2*r)]+[(1,2*r+eps)]
    require(sorted(actual)==expected,"symbolic edge bands")
    # At T=r this is already a literal cactus with R−e extras at the root.
    labels_ok(task,expand(fixed+extra,r),expand([hubs],r)[0],r,0)


def test_extension(task,rec):
    r,u=rec["R"],rec["U"]
    n=3*r+1
    t=3*n-2*r
    pairs=[(i,3*r+3-i) for i in range(1,r+2)]
    pairs.extend((r+1+j,4*r+3-j) for j in range(1,r+1))
    require(sorted(y-x for x,y in pairs)==list(range(r+1,n+1)),"extremal gaps")
    require(sorted(x for pair in pairs for x in pair)==list(range(1,2*(n-r)+1)),"extremal slots")
    owners={q:i for i,pair in enumerate(pairs) for q in pair}
    K=n-2*r+u
    edges={tuple(sorted((owners[j],owners[K-j]))) for j in range(1,(K+1)//2)
           if owners[j]!=owners[K-j]}
    components=[{i} for i in range(len(pairs))]
    for i,j in edges:
        left=next(c for c in components if i in c)
        right=next(c for c in components if j in c)
        if left is not right:
            components.remove(right);left.update(right)
    choices={0:set()}
    for comp in components:
        choices.update({k+len(comp):old|comp for k,old in choices.items()})
    require(set(choices)==set(range(len(pairs)+1)),"component counts")
    fixed,extra,hubs=unpack(task,rec)
    fixed=expand(fixed+extra,t)
    counts=range((n-len(core(task[0])))//2+1)
    for b in counts:
        triangles=fixed.copy()
        for j,(x,y) in enumerate(pairs):
            tri=(0,n+x,n+y)
            triangles.append(tuple(t+u-v for v in tri) if j in choices[b] else tri)
        labels_ok(task,triangles,expand([hubs],t)[0],n,b)
    return len(counts)


def main():
    seeds=json.loads((HERE/"seeds.json").read_bytes())
    finite=json.loads((HERE/"finite.json").read_bytes())
    expected_seeds=set();expected_finite=set()
    nfinite=nextended=0
    for task in cases():
        name,a,b=task
        e=len(core(name))
        for eps in range(2):
            key=f"{name},{a},{b},{eps}"
            expected_seeds.add(key)
            rec=seeds[key]
            seed_ok(task,rec)
            require((rec['R']%4>=2)==bool(eps),"protected parity")
            nextended+=test_extension(task,rec)
            for n in range(e,3*rec['R']+1):
                if (n%4>=2)!=bool(eps):continue
                fkey=f"{name},{a},{b},{n}"
                expected_finite.add(fkey)
                row=finite[fkey]
                loads=set(range((n-e)//2+1))
                require(set(map(int,row['plans']))==loads,"finite scope")
                for amount in loads:
                    ix,mask=row['plans'][str(amount)]
                    layout=row['layouts'][ix]
                    require(layout["R"]==n,"finite order")
                    fixed,extra,hubs=unpack(task,layout)
                    H=n+layout["U"]
                    triangles=expand(fixed,n)
                    require(mask>=0 and mask<1<<len(extra),"finite mask")
                    for j,tri in enumerate(expand(extra,n)):
                        triangles.append(tuple(H-v for v in tri) if mask>>j&1 else tri)
                    labels_ok(task,triangles,expand([hubs],n)[0],n,amount)
                    nfinite+=1
    require(set(seeds)==expected_seeds and set(finite)==expected_finite,"file inventory")
    print(f"{len(expected_seeds)} symbolic seeds; {len(expected_finite)} small-order groups, "
          f"{nfinite} finite graphs; {nextended} direct extension checks")


if __name__=="__main__":main()
