"""Check rejected literal mutations and stress the boundary of the ordered shortcut."""
from copy import deepcopy
import gzip
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE));sys.path.insert(0,str(HERE.parent/'four-independent'))
from check import skeleton,need,langford_ok
from literal import verify


def mutations():
    layout,words=json.loads(gzip.decompress((HERE/'literal.json.gz').read_bytes()))[0]
    with TemporaryDirectory() as d:
        for what in ('duplicate hub','missing free row','changed private label','impossible placement'):
            trial=deepcopy(layout);word=words[0]
            if what=='duplicate hub':trial[2][1]=trial[2][0]
            if what=='missing free row':trial[4].pop()
            if what=='changed private label':trial[3][0][1]=trial[3][0][0]
            if what=='impossible placement':
                opts=word.split('.');h=trial[2].index(0)
                opts[0]='0123456789ABCDEFGHIJKLMN'[6*h+1];word='.'.join(opts)
            try:verify([(trial,[word])],Path(d),skeleton)
            except ValueError:continue
            raise ValueError('accepted '+what)
    print('Rejected four changed literal certificates')


def boundary():
    # The default census routes every 2s <= delta case out of its interval shortcut.
    # Here test the previously omitted start/end comparisons on all splits for sample
    # boundary geometries. Each pivot is checked using its actual numerical label.
    total=old_collisions=0
    for s in range(4):
        U=(2,4,8);delta=U[-1]-U[0];R=6
        for r in range(22,29):
            K=r+s-R
            if not langford_ok(K,R+s+1):continue
            n=3*r+1+2*s;F=2*r+1;B=F+s;m=n-R;T=3*n-2*R
            pairs=sorted(((x,n+1-x if x<=r else 5*r+3+2*s-x) for x in range(1,F+1)),key=lambda q:-q[1])
            for a in range(F+1):
                for b in range(F-a+1):
                    us=[U[0]]*a+[U[1]]*b+[U[2]]*(F-a-b)
                    ends={2*m+v-y for (_,y),v in zip(pairs,us)}
                    holes={2*m+U[2]-q for q in range(F+1,F+2*s+1)}
                    need(len(ends)==F and not ends&holes,'fixed ends')
                    used=ends|holes;cost=0;cross=False
                    for (x,y),v in zip(pairs,us):
                        start=2*m+v-x
                        cross|=start in ends
                        alt=T+v-(y-x)
                        if x<=delta or start in used:
                            need(alt not in used and 0<alt<=T,'direct pivot collision')
                            used.add(alt)
                            cost+=n+2*B+1<=alt<=T
                        else:used.add(start)
                    need(cost<=2*delta,'pivot owner budget')
                    total+=1;old_collisions+=int(cross)
    need(old_collisions>0,'missing negative control for strict separation')
    print(f'{total} complete simple-row splits checked, {old_collisions} have a normal start meeting a fixed end')


if __name__=='__main__':mutations();boundary()
