from pathlib import Path
src=Path('../source/eight.py').read_text()
s=src.index('CALENDAR='); e=src.index('def phase_layers',s)
src=src[:s]+'''
CALENDAR=json.loads(Path(__file__).with_name("calendar_8.json").read_text())["calendar"]
MODEL=json.loads(Path(__file__).with_name("construction.json").read_text())
from types import SimpleNamespace
SCHEMES=("parallel","serial","padded")
@lru_cache(maxsize=1)
def geometry(period):
    assert period==203
    q,m,mult=(MODEL[k] for k in ("q","m","multiplier"))
    n=q*m*MODEL["qubit_blocks"]; c=q*m*8
    ordered={}; words={}; layers={s:[[] for _ in range(8)] for s in ("X","Z")}; checks={}
    for s in ("X","Z"):
        ordered[s]=[]; checks[s]=[]; start=8*(s=="Z")
        for label,row in enumerate(MODEL["checks"][s]):
            ticks=CALENDAR[start+label]
            words[s+str(label)]=tuple("F1" if i in ticks[6:] else "D" for i in range(1,9))
            for b in range(m):
                for i in range(q):
                    r=label*q*m+b*q+i
                    data=[u*q*m+((b+y)%m)*q+(i+pow(mult,b,q)*x)%q for u,x,y in row]
                    checks[s].append(data)
                    ordered[s].append([q0 for _,q0 in sorted(zip(ticks[:6],data))])
                    for target,tick in zip(data+[n+c+r]*2,ticks):
                        a,bb=(n+r,target) if s=="X" else (target,n+r)
                        layers[s][tick-1].append((a,bb))
        ordered[s]=np.asarray(ordered[s],dtype=np.int32)
    return SimpleNamespace(n=n,c=c,hx=checks["X"],hz=checks["Z"],ordered=ordered,local_words=words,side_layers=layers)

'''+src[e:]
Path('cover_eight.py').write_text(src)
p=src.replace('            for ends,active in matchings:\n','            for slot,(ends,active) in enumerate(matchings,1):\n')
q='                    idle([q for q in wires if q not in active])\n                circuit.append("TICK")'
assert q in p
p=p.replace(q,q+'\n                if slot in (3,5):\n                    idle(wires)\n                    circuit.append("TICK")')
p=p.replace('idle_only=12 if scheme=="padded" else 0','idle_only=(12 if scheme=="padded" else 0)+2*len(phases)')
Path('cover_padded.py').write_text(p)
s=Path('../source/short_decoder.py').read_text()
s=s.replace('class ShortTerminal:', 'class CoverTerminal:').replace('for t in range(2)','for t in range(8)').replace('m=self.c//2','m=self.c//8')
s=s.replace('degree=np.array([4]*(4*(geo.n//5))+[8]*(geo.n//5))','degree=np.bincount(np.ravel(geo.hx+geo.hz),minlength=geo.n)')
s=s.replace('ticks=10 if scheme=="parallel" else 20','ticks=12 if scheme=="padded" else 10')
Path('cover_decoder.py').write_text(s)
s=Path('../compare.py').read_text().replace('from three import joint_tables','import sys\nsys.path.insert(0,str(Path(__file__).resolve().parent.parent))\nfrom three import joint_tables')
s=s.replace('import parallel_circuit\nimport eight\nfrom short_decoder import ShortTerminal','import cover_padded\nimport cover_eight\nfrom cover_decoder import CoverTerminal').replace('{8:eight,10:parallel_circuit}','{8:cover_eight,10:cover_padded}')
s=s.replace('(ShortTerminal if depth==8 else Terminal)(geo,checks,basis,p,4,\'parallel\')','CoverTerminal(geo,checks,basis,p,4,"padded" if depth==10 else "parallel")')
s=s.replace('for T in ([1] if a.smoke else [5,6])','for T in [203]')
s=s.replace('s=189340000','s=929340000+(round(p*1000000)-1500)*10000')
s=s.replace("f'cell_{period}{basis}_{depth}_{bank}_{shots}.json'","f'cover_{round(p*1000000):05d}_{period}{basis}_{depth}_{bank}_{shots}.json'")
s=s.replace("ap.add_argument('--workers',type=int,default=4);","ap.add_argument('--p',nargs='+',type=float,default=[.0015]);ap.add_argument('--workers',type=int,default=4);")
s=s.replace("jobs=[(T,B,D,.0015,a.shots,i) for T in [203]","jobs=[(T,B,D,p,a.shots,i) for p in a.p for T in [203]")
Path('compare_cover.py').write_text(s)
