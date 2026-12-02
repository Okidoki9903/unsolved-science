"""Check the split-count obstruction for the specified regular and joint placement menus."""
from argparse import ArgumentParser
from collections import defaultdict
from gzip import decompress
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
DEFAULT=HERE.parent/'cactus-all-short-rulers/release/placements.json.gz'
EXPECTED='571e1e0c0287bd6cafc3cb4d602cd5bccb2f0f1ae3364150d3de5d725938b544'


def signature(rows):
    gaps=((1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,1,1))
    layers=((0,1),(1,-1),(1,1),(2,-1),(2,1),(3,-1))
    marks=[(0,0,0,0)]+[(j,*(s*a for a in z)) for j,s in layers for z in gaps]
    inv={}
    for i,m in enumerate(marks[1:],1):
        inv[m]=inv[tuple(-v for v in m)]=i
    def triple(t):
        return tuple(sorted(inv.get(tuple(a-b for a,b in zip(marks[i],marks[j])),0)
                            for i,j in combinations(t,2)))
    return sorted(triple(t) for t in rows),triple


def regular_counts(rows):
    """Enumerate all four-arm split/stack packings on the given formal partition."""
    part,triple=signature(rows)
    assert sorted(x for row in part for x in row)==list(range(1,37))
    slot={row:i for i,row in enumerate(part)}
    options=[(row,slot[sig]) for row in combinations(range(37),3)
             if (sig:=triple(row)) in slot]
    roots=[(r,i) for r,i in options if r[0]==0]
    children=[(set(r),i) for r,i in options if r[0]!=0]
    byslot=defaultdict(set)
    for root,i in roots:
        tips=set(root[1:])
        anchored=[(r,j,tips&r) for r,j in children if len(tips&r)==1]
        for (u,j,at),(v,k,bt) in combinations(anchored,2):
            if len({i,j,k})<3 or u&v!=at&bt: continue
            used=u|v|tips
            assert len(used)==6
            record=(sum(1<<x for x in (i,j,k)),sum(1<<z for z in used),int(at!=bt))
            for h in (i,j,k): byslot[h].add(record)
    counts=set()
    def walk(left,occupied,d):
        if not left:
            counts.add(d)
            return
        i=(left&-left).bit_length()-1
        for ds,vs,split in byslot[i]:
            if left&ds==ds and occupied&vs==0: walk(left^ds,occupied|vs,d+split)
    walk((1<<12)-1,0,0)
    return counts


def sparse(keys,r):
    return {d for b,s,d,p,c in (map(int,k.split(',')) for k in keys) if b==r and s==0 and c==0}


def main(path):
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()==EXPECTED
    data=json.loads(decompress(raw))
    pure={k:regular_counts(next(iter(v.values()))) for k,v in data['bulk'].items()}
    assert pure=={'base':{4},'1':{0}}
    results={}
    for ts,cap in data['caps'].items():
        t=int(ts)
        D,r=divmod(t,3)
        ordinary=sparse(cap['profiles'],r)
        assert ordinary==set(range(D+1))
        offsets=set(ordinary)
        joint={}
        for name,cases in cap['joint'].items():
            # k counts ALL A rulers, including the one used by a joint certificate.
            delta=sparse(cases,r)
            if name=='base': delta={x-4 for x in delta}
            offsets.update(delta)
            if delta: joint[name]=sorted(delta)
        h=min(D,3)
        assert h in ordinary
        # d=4k+h can also equal 4j+e only if e == h mod 4.
        assert {e for e in offsets if (e-h)%4==0}=={h}
        results[t]={'T_div_3':D,'r':r,'new_joint_offsets':sorted(offsets-ordinary),
                    'joint_sparse_offsets_by_bank':joint,'forced_offset':h}
    print(json.dumps(dict(positive_archive_sha256=EXPECTED,
                          pure_group_possible_split_counts={k:sorted(v) for k,v in pure.items()},
                          certificate=results),indent=2))


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without -O to enable checks.')
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('archive',nargs='?',type=Path,default=DEFAULT)
    main(parser.parse_args().archive)
