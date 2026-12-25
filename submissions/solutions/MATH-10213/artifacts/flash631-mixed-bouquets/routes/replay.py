"""Replay the finite digit enumeration and check lifted graphs directly from triples."""
from collections import Counter, defaultdict, deque
from itertools import product
from pathlib import Path
from runpy import run_path
import json

R=run_path(str(Path(__file__).with_name('routes.py')))
SEED4=[(12,0,9),(12,1,8),(11,1,3),(11,5,10)]
SEED5=[(0,1,15),(1,14,6),(14,2,4),(2,9,13),(9,3,12)]

def independent_menu(base):
    s=len(base)//2;digits=tuple(range(-s,s+1));stats=Counter()
    def assign(i,x,y,shifts):
        if i==len(base):
            stats[tuple(sorted(Counter(shifts).values(),reverse=True))]+=1
            return
        a=base[i];b=a+digits[i]
        for z in digits:
            if a+z in x and b+z in y:
                assign(i+1,x-{a+z},y-{b+z},shifts+(z,))
    assign(0,set(digits),set(digits),())
    return stats

def signed(tris):
    return tuple((b-a,c-a,c-b) for a,b,c in tris)

def audit(tris,hook):
    N=len(tris);top=3*N+int(hook)
    incident=defaultdict(list);ds=[]
    for i,row in enumerate(tris):
        a,b,c=sorted(row)
        if not 0<=a<b<c<=top:raise ValueError('invalid literal triple')
        ds.extend((b-a,c-a,c-b))
        for v in row:incident[v].append(i)
    if sorted(ds)!=list(range(1,3*N))+[top] or len(incident)!=2*N+1:
        raise ValueError('invalid full inventories')
    if 0 not in incident or top not in incident or hook and top-1 in incident:
        raise ValueError('invalid label endpoints')
    # The connected bipartite incidence graph has 3N+1 vertices and 3N edges.
    distance={0:0};queue=deque([0])
    while queue:
        v=queue.popleft()
        for i in incident[v]:
            for w in tris[i]:
                if w not in distance:distance[w]=distance[v]+1;queue.append(w)
    if len(distance)!=len(incident):raise ValueError('disconnected graph')
    return incident,distance

def recover(inc,dist,depth):
    return tuple(tuple(sorted((len(ids)-1 for v,ids in inc.items() if dist[v]==j and len(ids)>1),reverse=True))
                 for j in range(1,depth+1))

def unrooted(tris,inc,cache):
    # One rooted recursive type per vertex. Only maximal-degree roots can minimize here.
    def encode(v,parent):
        children=[]
        for idx in inc[v]:
            if idx!=parent:
                children.append(tuple(sorted(encode(w,idx) for w in tris[idx] if w!=v)))
        key=tuple(sorted(children))
        return cache.setdefault(key,len(cache)+1)
    largest=max(map(len,inc.values()))
    return min(encode(v,None) for v,ix in inc.items() if len(ix)==largest)

def check_root(tris,inc,s,kind,profiles):
    root=len(inc[0]);caps=len(R['cap_rows'](s,12,kind)[0])
    if root!=2*s+1+caps:raise ValueError('incorrect root degree')
    tied=[v for v in inc if len(inc[v])==root]
    if kind!='low':
        if tied!=[0]:raise ValueError('root not distinguished by degree')
    elif profiles and profiles[0]==(3,2,2):
        def bare(v):return sum(all(len(inc[x])==1 for x in tris[i] if x!=v) for i in inc[v])
        if [v for v in tied if bare(v)==5]!=[0]:raise ValueError('bare-triangle root test failed')

def family(seed,s,kind,exhaustive):
    base=R['BASES'][s];_,menu=R['menu'](base);t=2*s+1
    zero=(0,)*t;n=len(seed);keys=sorted(menu);cache={};shapes=set();pinned=set()
    if exhaustive:targets=product(keys,repeat=n-1)
    else:targets=(tuple(keys[(i+j)%len(keys)] for j in range(n-1)) for i in range(len(keys)))
    old_blocks=R['orient'](seed)
    if any(a!=next_block[0] for (_,a,_),next_block in zip(old_blocks,old_blocks[1:])):
        raise ValueError('pure-snake continuation is not in child A')
    template,hook=R['lift'](seed,base,[zero]*n,kind)
    sig=signed(template);labels={x for tri in template for x in tri}
    expected={t*f+d for tri in seed for f in tri if f for d in range(-s,s+1)}|{0}
    extra,_=R['cap_rows'](s,3*n,kind);expected.update(v for row in extra for v in row)
    if labels!=expected:raise ValueError('label cells inconsistent')
    if kind=='split' and s==6 and not any(max(labels) in row for row in extra):
        raise ValueError('maximum does not lie in the fixed cap')
    count=0
    for choices in targets:
        rows,h=R['lift'](seed,base,[zero]+[menu[p] for p in choices],kind)
        inc,dist=audit(rows,h)
        if h!=hook or sig!=signed(rows) or labels!=set(inc) or recover(inc,dist,n-1)!=choices:
            raise ValueError('fixed indexed rows, cells or recovered profiles differ')
        if (kind=='split' and s==6 or kind=='high') and len(inc[max(labels)])!=1:
            raise ValueError('fixed maximum is not private')
        check_root(rows,inc,s,kind,choices)
        shape=unrooted(rows,inc,cache)
        if shape in shapes and kind!='low':raise ValueError('unrooted collision')
        shapes.add(shape)
        if kind=='low' and choices[0]==(3,2,2):
            if shape in pinned:raise ValueError('pinned unrooted collision')
            pinned.add(shape)
        count+=1
    return dict(seed=n,s=s,cap=kind,order=len(template),exhaustive=exhaustive,rooted=count,
                unrooted=len(shapes),pinned=len(pinned),labels=len(labels),edges=3*len(template))

def rejects(fn):
    try:fn()
    except ValueError:return 1
    raise ValueError('corruption passed')


def mixed_columns(path):
    """Use the existing outer-layer routines on new, reflected 13n+4 seeds."""
    outer=run_path(str(path))
    s=6;t=13;base=R['BASES'][s];n=len(SEED4);N=t*n+4;top=3*N
    old={0:1}
    for parent,a,b in R['orient'](SEED4):
        old[a],old[b]=[v for v in (1,2,3) if v!=old[parent]]
    cmap={t*x+d:k for x,k in old.items() if x for d in range(-s,s+1)};cmap[0]=1
    for _,a,b in R['cap_rows'](s,3*n,'split')[0]:
        cmap[a],cmap[b]=2,3
    cmap[top]=0;color={top-v:c for v,c in cmap.items()}
    columns=outer['outer_columns']();_,menu=R['menu'](base);keys=sorted(menu);seeds=[]
    source_codes=set()
    for j in range(len(columns)):
        rules=[(0,)*t]+[menu[keys[(j+i)%len(keys)]] for i in range(n-1)]
        tri,_=R['lift'](SEED4,base,rules,'split')
        tri=[tuple(top-v for v in row) for row in tri]
        if set(color)!=set(v for row in tri for v in row):
            raise ValueError('reflected label domains differ')
        colors=tuple(tuple(color[v] for v in row) for row in tri)
        if any(len(set(tip))!=3 for tip in colors):raise ValueError('improper coloring')
        props=colors,signed(tri)
        if seeds and props!=reference:raise ValueError('incompatible outer seeds')
        reference=props
        [(size,code)]=outer['tree'](tri)
        if size!=3*N or code in source_codes:raise ValueError('branches not distinct')
        source_codes.add(code);seeds.append(tri)
    out=[]
    for b in (0,1):
        graph=outer['assemble'](seeds,columns,color,b)
        ctrl=outer['assemble']([seeds[0]]*len(columns),columns,color,b)
        for item in (graph,ctrl):outer['verify_spectrum'](item,bool(b))
        if signed(graph)!=signed(ctrl) or outer['literal_vertices'](graph)!=outer['literal_vertices'](ctrl):
            raise ValueError('mixed outer data changed')
        info=outer['tree'](graph)
        if Counter(size for size,_ in info)!={3*N:49,3:8+2*b}:raise ValueError('outer branch size')
        if {code for size,code in info if size==3*N}!=source_codes:raise ValueError('outer branch recovery')
        out.append(dict(order=len(graph),hooked=bool(b),different_large_branches=len(seeds),
                        vertex_labels_sha256=outer['digest'](sorted(outer['literal_vertices'](graph))),
                        signed_partition_sha256=outer['digest'](signed(graph))))
    return out

def main(columns_path):
    menu_receipt={}
    for s,base in R['BASES'].items():
        stats=Counter(R['profile'](rule) for rule in R['solutions'](base))
        if stats!=independent_menu(base):raise ValueError('independent menu differs')
        menu_receipt[s]=dict(A=base,B=R['digits'](base)[1],shifts=sum(stats.values()),profiles=len(stats),
                              multiplicities=[[list(p),num] for p,num in sorted(stats.items())])
    base=R['BASES'][3];bad=(2,3,-1,4,-4,1,-3,0,-2)
    empty=(0,)*7;good=next(z for z in R['solutions'](base) if any(z))
    broken=[empty]*4;broken[2]=(2,)*7
    rows,hook=R['lift'](SEED4,base,[empty]*4,'high')
    flaws=[lambda:R['digits'](bad),lambda:R['lift'](SEED4,base,[good]*4,'low'),
           lambda:R['lift'](SEED4,base,broken,'low'),lambda:audit(rows[:-1]+[rows[1]],hook),
           lambda:audit(rows[:-1]+[(0,1,3*len(rows))],hook)]
    cases=[family(SEED4,s,kind,s in (3,4)) for s,kind in
           [(3,'high'),(3,'low'),(4,'high'),(4,'split'),(5,'high'),(6,'high'),(6,'split')]]
    cases += [family(SEED5,s,'split' if s in (4,6) else 'high',False) for s in (3,4,5,6)]
    return dict(menus=menu_receipt,families=cases,negative_controls=sum(rejects(fn) for fn in flaws),outer=mixed_columns(columns_path))
if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser()
    cli.add_argument('--columns',type=Path,default=Path(__file__).resolve().parent.parent/'columns.py')
    print(json.dumps(main(cli.parse_args().columns),separators=(',',':')))
