"""Verify literal triangle coordinates and derive their 14 Hall inequalities."""
from collections import Counter
from itertools import combinations, permutations


def require(test,reason):
    if not test:
        raise ValueError(reason)


def verify(layouts,directory,skeleton):
    named=set()
    certificates=0
    alphabet="0123456789ABCDEFGHIJKLMN"
    for source,words in layouts:
        name,n,hubs,core,pairs=source
        blocks=skeleton(name)
        target=Counter(tuple(sorted(h for h in tri if h<4)) for tri in blocks)
        require(len(hubs)==len(set(hubs))==4,'four named hubs')
        actual=Counter(tuple(h for h in range(4) if hubs[h] in tri) for tri in core)
        require(set(actual)<=set(target)|{(h,) for h in range(4)},'unrecognized block')
        require(all(actual[t]==target[t] for t in target if len(t)>1),'bridge multiplicities')
        require(all(len(tri)==len(set(tri))==3 for tri in core),'fixed triangle')
        counts=Counter(v for tri in core for v in tri)
        top=3*n+n%4//2
        require(all(v in counts for v in hubs) and all(0<=q<=top and (c==1 or q in hubs) for q,c in counts.items()),'fixed vertices')
        credit=[actual[h,]-target[h,] for h in range(4)]
        require(len(core)+len(pairs)==n and sum(credit)==len(core)-len(blocks),'order')
        edges=[abs(a-b) for tri in core for a,b in combinations(tri,2)]
        for x,y in pairs:
            require(0<x<y,'pair positions')
            edges.extend((y-x,n+x,n+y))
        require(sorted(edges)==[*range(1,3*n),top],'whole edge spectrum')
        automorphisms=[p for p in permutations(range(4)) if
            Counter({tuple(sorted(p[h] for h in t)):z for t,z in target.items()})==target]
        for word in words:
            options=word.split('.')
            require(len(options)==len(pairs) and all(options),'missing row option')
            masks=[];occupied=set(counts)
            for (x,y),letters in zip(pairs,options):
                vertices=(0,n+x,n+y);private=set();mask=0
                for letter in letters:
                    code=alphabet.index(letter);hub=code//6;anchor=code%6//2;sign=1-2*(code%2)
                    outside={hubs[hub]+sign*(v-vertices[anchor]) for v in vertices if v!=vertices[anchor]}
                    require(len(outside)==2 and not outside&occupied and 0<=min(outside)<=max(outside)<=top,'row collision or label range')
                    private.update(outside);mask|=1<<hub
                occupied.update(private);masks.append(mask)
            caps=[sum(bool(mask&S) for mask in masks) for S in range(1,15)]
            for p in automorphisms:
                projected=[0]*14;paid=[0]*4
                for S,cap in enumerate(caps,1):
                    image=sum(1<<p[h] for h in range(4) if S>>h&1)
                    projected[image-1]=cap
                for h in range(4):paid[p[h]]=credit[h]
                named.add((name,n,*paid,*projected))
            certificates+=1
    (directory/'physical-hall.txt').write_text('\n'.join(' '.join(map(str,row)) for row in sorted(named))+'\n',encoding='ascii')
    print(f'{certificates} literal Hall certificates, {len(named)} named polyhedra',flush=True)
