"""Derive the finite integer parameters from the checked symbolic cores."""
from functools import lru_cache
from itertools import permutations
import json


def prepare(directory):
    from absorb import seed,extend,literal_absorption,threshold,direct,registry,orientations,skeleton
    from fixed_validate import inventory
    from tiny_check import ingest
    from pack_check import export
    from check import langford_ok,need
    def read(file):return json.loads((directory/file).read_bytes())
    def write(file,rows):
        (directory/file).write_text('\n'.join(' '.join(map(str,z)) for z in rows)+'\n',encoding='ascii')
    front=read('front-seeds.json');ordered=read('ordered-four.json');small=read('small-absorptions.json')
    fixed=inventory();tiny=ingest();irregular=ingest(True);layouts=registry();special={};fixed_rows=set()
    for file,outfile,hole in [('actual-suffixes.json','actual-suffixes.txt',False),('optional-holes.json','hole-slots.txt',True)]:
        output=[]
        for key,P in sorted(read(file).items()):
            first,second=map(int,key.split(','));k,d=(second,first+1) if hole else (first,second)
            need(langford_ok(k,d) and sorted(v for pair in P for v in pair)==list(range(1,2*k+1)) and
                 sorted(y-x for x,y in P)==list(range(d,d+k)),'literal Langford pairing')
            output.append((first,second,*[v for pair in P for v in pair]))
        write(outfile,output)
    export()
    @lru_cache(None)
    def cores(name,ids,near):
        sources=[front[','.join(map(str,(name,*ids,z)))] for z in range(12) if z%4//2==near]
        sources.extend(v for k,v in ordered.items() if k.startswith(f'{name},{ids[0]},') and v['R']%4//2==near)
        return [(rec,seed((name,*ids),rec)) for rec in {json.dumps(r,sort_keys=True):r for r in sources}.values()]
    @lru_cache(None)
    def params(name,ids,near,d):
        o,b,c=ids;w=6-sum(ids);ret=set()
        for rec,validated in cores(name,ids,near):
            z=extend(name,ids,rec,d,validated)
            if z:
                R,U,V,mode=z;ret.add((R,U,V,mode[1]-d if mode[0]=='cover' else 0))
        if (name,o,w,d,near) in fixed:
            R,lab=fixed[name,o,w,d,near];ret.add((R,-lab[b],-lab[c],0))
        key=','.join(map(str,(name,*ids,near,d)))
        if key in small:
            source,word=small[key]
            ret.add(literal_absorption(name,ids,front[source],word,d))
        return ret
    lines=[];groups=set()
    for name in ('path','star','mixed'):
        sk=skeleton(name);e=len(sk);cutsets=[{v for v in tri if v<4} for tri in sk]
        sym=[p for p in permutations(range(4)) if all({p[v] for v in t} in cutsets for t in cutsets)]
        for ids in orientations(name):
            hubs=(*ids,6-sum(ids));o,b,c,w=hubs
            for near in (0,1):
                for d in range(53):
                    for p in sym:
                        for R,U,V,cost in params(name,ids,near,d):
                            fixed_rows.add((name,near,p[o],p[b],p[c],p[w],d,R,U,V,cost))
            ordinary=set()
            for _,(old,lab,R,U,V) in cores(name,ids,0):
                ordinary.add((R,U,V,lab[w],max(x for t in old for x in t if x>=0)))
            for nr in range(12):
                need((name,ids,nr) not in groups,'duplicate normalized type')
                groups.add((name,ids,nr))
                near=nr%4//2;fronts=set()
                for o1,i,j,k in permutations(range(4)):
                    key=name,hubs[o1],hubs[i],hubs[j],hubs[k]
                    ref=layouts.get((*key,near))
                    if ref:
                        _,rec,_,R,spread=ref
                        us=tuple(sorted(-v for h,v in rec['labels'].items() if int(h)<4 and v<0))
                        fronts.add((o1,i,k,R,spread,-1,*us))
                        if nr%3==1:fronts.add((o1,i,k,R,spread,0,*us))
                    for s in range(12):
                        if (nr-1-2*s)%3:continue
                        for inventory0 in (tiny,irregular):
                            z=inventory0.get((*key,s,near))
                            if not z:continue
                            R,spread,us,*extra=z
                            r=(1200+nr-1-2*s)//3;K=r+s-R;D=R+s+1
                            if K%4 not in ((0,1) if D%2 else (0,3)):continue
                            option=(o1,i,k,R,spread,s,*us)
                            if extra:
                                slots=tuple(x for pair in extra[0] for x in pair)
                                if slots not in special:special[slots]=len(special)+1
                                option+=special[slots],
                            fronts.add(option)
                lines.append(('G',name,*ids,nr,e,len(fronts),53,len(ordinary)))
                lines.extend(sorted(fronts));lines.extend(sorted(ordinary))
                for d in range(53):
                    ps={(R,min(U,V),abs(V-U),cost) for R,U,V,cost in params(name,ids,near,d)}
                    cuts=[threshold(e+d+cost,R,u,u+spread,nr) for R,u,spread,cost in ps]
                    prior=direct(layouts,name,ids,d,nr)
                    if prior:cuts.append(prior[0])
                    need(bool(cuts),'missing threshold')
                    lines.append((d,min(cuts),len(ps)));lines.extend(sorted(ps))
    need(len(groups)==336,'incomplete 28 orientations by 12 residues')
    write('special-holes.txt',[(value,*key) for key,value in special.items()])
    write('fixed-permute.txt',sorted(fixed_rows))
    write('regions.dat',lines)
