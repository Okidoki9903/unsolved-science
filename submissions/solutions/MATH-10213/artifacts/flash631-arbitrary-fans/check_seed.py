"""Check the modular seed from literal positions, graph labels and differences."""
from collections import Counter
from itertools import combinations
import json


def need(test, why):
    if not test:
        raise ValueError(why)


def extremal(a):
    return [(x,3*a+3-x if x<=a+1 else 5*a+4-x) for x in range(1,2*a+2)]


def repeated(a, count):
    rows = []
    for _ in range(count):
        shift = 2*len(rows)
        rows.extend((shift+x,shift+y) for x,y in extremal(a))
        a=3*a+1
    return rows


def ordinary(q):
    if not q:
        return []
    m=q//4
    rows=[(i,4*m-i) for i in range(1,m)]+[(m-1+i,3*m-1-i) for i in range(1,m)]
    rows += [(2*m-1,6*m-1),(3*m-1,3*m),(6*m,8*m)]
    rows += [(4*m-1+i,8*m-i) for i in range(1,2*m)]
    return rows


def pairing(rows, d, hooked=False):
    k=len(rows)
    slots=set(range(1,2*k+1))
    if hooked:
        slots ^= {2*k,2*k+1}
    need(sorted(y-x for x,y in rows)==list(range(d,d+k)), 'Langford gaps')
    need({p for pair in rows for p in pair}==slots, 'Langford slots')


def marks(parents):
    D=max(3*len(parents),12)
    vertices=[('A',0)]
    used={'A':{0},'B':set(),'C':set()}
    sums=set()
    for i,p in enumerate(parents):
        col,mark=vertices[p]
        children=[c for c in 'ABC' if c!=col]
        if p==0:
            options=((0,v,-v) for v in range(1,D+1))
        elif col=='A':
            options=((mark,mark-t,t) for t in range(max(1,mark-3*D),min(2*D,mark-1)+1))
        elif col=='B':
            options=((mark+t,mark,t) for t in range(max(1,D+1-mark),min(2*D,4*D-mark)+1))
        else:
            options=((v+mark,v,mark) for v in range(max(1,D+1-mark),min(3*D,4*D-mark)+1))
        for x,v,t in options:
            values=dict(zip('ABC',(x,v,t)))
            if x+v not in sums and all(values[c] not in used[c] for c in children):
                break
        else:
            raise ValueError('mark choice')
        sums.add(x+v)
        for c in children:
            used[c].add(values[c]); vertices.append((c,values[c]))
    return vertices


def build(parents,g,q,small,corrupt_delta=False):
    p=len(small); a=p+3*q; r=3*a+1; B=4*r+2; A0=3*r+1
    need(g%60==1 and q%4==p%4==0 and 0<=q<4*g and (5*r+4)%g==0, 'modular parameters')
    delta=(3*r*pow(2,-1,g))%g+int(corrupt_delta)
    pairing(small,3*q+1)
    initial=ordinary(q)
    pairing(initial,1)
    verts=marks(parents)
    transform={'A':lambda x:g*x, 'B':lambda v:g*v+delta, 'C':lambda t:g*t-delta}
    lifted=[(c,transform[c](v)) for c,v in verts]
    marks_at={'A':lambda x:2*x,'B':lambda v:3*r-2*v,'C':lambda t:-(B+t)}
    labels=[marks_at[c](v) for c,v in lifted]
    need(all(v%g==0 for v in labels),'modular core labels')
    need(all((v<0 and A0< -v<=2*(A0-3*q)) if c=='C' else
             (v==0 or 3*q<v<=A0) for (c,_),v in zip(lifted,labels)), 'core bands')
    blocks=[]; removed=set()
    for i,parent in enumerate(parents):
        ids=parent,2*i+1,2*i+2
        row=dict(lifted[v] for v in ids)
        x,v,t=(row[c] for c in 'ABC')
        s=x+v
        need(t==x-v and 1<=s+1<=r and s not in removed,'core replacement index')
        removed.add(s)
        blocks.append(tuple(labels[j] for j in ids))
    positive={t for c,t in lifted if c=='C' and t>0}
    need(all(1<=t<=a+1 for t in positive),'helper index')
    blocks += [(0,q+x,q+y) for x,y in initial]
    for x,y in extremal(r):
        if x-(r+2) not in removed:
            blocks.append((0,-x,-y))
    for x,y in extremal(a):
        if x in positive:
            need(y-x>3*q,'helper overlaps low-only block')
        blocks.append((0,y-x if x in positive else -(B+x),-(B+y)))
    shift=B+4*a+2
    blocks.extend((0,-(shift+x),-(shift+y)) for x,y in small)
    need(len(blocks)==A0-2*q,'seed order')
    return A0,labels,blocks


def literal(blocks,q,A,H,hooked=False,parents=()):
    expected_high=2*(A-3*q)
    allowed_hi={H+x for x in range(1,expected_high+1)}
    if hooked:
        allowed_hi ^= {H+expected_high,H+expected_high+1}
    required=set(range(1,A+1))|allowed_hi
    graph=[tuple(x if x>=0 else H-x for x in tri) for tri in blocks]
    vertices=Counter(v for tri in graph for v in tri)
    need(len(graph)==A-2*q and len(vertices)==2*len(graph)+1,'vertex injectivity')
    need(0<=min(vertices) and max(vertices)<=max(required),'vertex range')
    diffs=[abs(u-v) for tri in graph for u,v in combinations(tri,2)]
    need(len(diffs)==len(set(diffs)) and set(diffs)==required, 'literal differences')
    need(all(tri[0]==0 for tri in graph[len(parents):]), 'off-core attachments')


def inflate(rows, scale):
    # Each old pair gives all centered gaps around its scaled old difference.
    return [(scale*(p-1)+1+i,scale*(q-1)+1+(2*i)%scale)
            for p,q in rows for i in range(scale)]


def main():
    core=(0,1,2)
    outputs=[]
    for g,q,count in [(1,0,4),(61,4,4),(61,200,2)]:
        small=repeated(3*q,count)
        A0,labels,blocks=build(core,g,q,small)
        literal(blocks,q,A0,A0+19,parents=core)
        outputs.append(dict(g=g,q=q,p=len(small),lowEnd=A0,seedOrder=len(blocks)))
        if q==4:
            # An ordinary defect-8, order-23 pairing. Stretch it to defect 9113.
            starts=[4,6,35,25,18,9,26,27,16,2,5,24,21,13,7,8,20,14,11,1,10,17,3]
            tiny=[(p,p+d) for d,p in enumerate(starts,8)]
            pairing(tiny,8)
            tail=inflate(tiny,1215)
            pairing(tail,A0+1)
            A=A0+len(tail); ell=(g-1)//2
            n=A-2*q+4*g*7; z=n+2*q; m=z-A; H=z+2*m
            need(A>=3*A0+1 and A%g==z%g==ell and A%4==n%4 and (m//g)%4==0,
                 'effective order and modular bulk')
            shift=2*(A0-3*q)
            complete=blocks+[(0,-(shift+x),-(shift+y)) for x,y in tail]
            literal(complete,q,A,H,parents=core)
            need(H+2*(A-3*q)==3*n,'physical high endpoint')
            outputs[-1].update(extendedEffectiveOrder=A,extendedPhysicalOrder=len(complete),
                               finalOrderForBulk=n,modularBulk=m//g)
    # A small hooked Langford padding exercises the last-slot replacement literally.
    pad=[(1,15),(3,16),(2,13),(7,19),(8,18),(12,21),(10,17),(5,11),(6,14),(4,9)]
    pairing(pad,5,True)
    seed=[(0,-p,-q) for p,q in ordinary(4)]
    ext=seed+[(0,-(8+x),-(8+y)) for x,y in pad]
    literal(ext,0,14,100,True)
    rejected=0
    for reason,action in (
        ('modular core labels',lambda: build(core,61,4,repeated(12,4),True)),
        ('modular parameters',lambda: build(core,61,8,repeated(24,4))),
        ('Langford slots',lambda: pairing(pad,5,False)),
        ('vertex injectivity',lambda: literal(ext[:-1]+[ext[0]],0,14,100,True)),
    ):
        try:action()
        except ValueError as exc:
            need(str(exc)==reason,'wrong failure in corruption control')
            rejected+=1
        else:raise ValueError('corrupted construction accepted')
    residues=0
    for g in (1,61,121,181,241):
        for n in range(4*g):
            q=4*((((g-1)//2-n)*pow(8,-1,g))%g)
            lo=3*g*(12+1)+3*q+4
            p=lo+(-lo)%4
            p+=4*((-(5*(3*(p+3*q)+1)+4)*pow(60,-1,g))%g)
            r=3*(p+3*q)+1
            A0=3*r+1
            A=3*A0+1
            A+=(n-A)%4
            A+=4*((((g-1)//2-A)*pow(4,-1,g))%g)
            delta=(3*r*pow(2,-1,g))%g
            need(0<=q<=4*g-4 and (5*r+4)%g==0 and (4*r+2-delta)%g==0,'seed CRT')
            need(lo<=p<lo+4*g and A0<=(27*12+279)*g+31,'uniform mark bounds')
            need(3*A0+1<=A<=3*A0+4*g and A%4==n%4,'padding bound')
            need((n+2*q-A)%(4*g)==0 and A%g==(g-1)//2,'bulk congruence')
            residues+=1
    return dict(ordinary=outputs,hookedPaddingPhysicalOrder=14,
                completeResidueCases=residues,corruptionsRejected=rejected)


if __name__=='__main__':
    print(json.dumps(main(),indent=2))
