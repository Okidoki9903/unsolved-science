from pathlib import Path
from runpy import run_path
from functools import lru_cache
from itertools import product

HERE=Path(__file__).resolve().parent
from collections import defaultdict
from itertools import combinations,combinations_with_replacement
from math import comb
P=run_path(str(HERE/"prefixes.py"))
UP=8;K=3;OVER=UP+K+2
portfolio=run_path(str(HERE.parent.parent/"two-end"/"portfolio.py"))

def bank(s,l,r,maximum,want):
    j,x,y,f=l;h,X,Y,F=r;p=s-j;amax=s+y-j-x
    if Y>5:return maximum+1,[]
    table=P['outcomes'](l,r,s,UP,K,True)
    if not table:return 0,[]
    outers=defaultdict(list)
    for exceptions in combinations(range(1,p),x-(1-f)):
        holes=set(exceptions) if f else {0,*exceptions}
        seq=''.join('R' if v in holes else 'L' for v in range(p))
        left,right=seq.find('LL'),seq.rfind('LL')+1
        if min(left,right)<0:raise ValueError('unexpected no LL')
        key=(seq[:left].count('R'),seq[:right].count('R'))
        if key not in table:continue
        prefix=0;hits=set()
        for t,letter in enumerate(seq):
            if left<t<right:hits.add(t+prefix-amax)
            prefix+=int(letter=='L')
        outers[key].append((seq,hits))
    rows=[];amount=0
    for (b,B),choices in table.items():
        for places in choices:
            head=''.join('R'*places.count(i)+'L' for i in range(OVER+1));poss=set()
            for q in range(1,UP+1):
                pos=[i for i,ch in enumerate(head) if ch=='L'][q];hR=pos-q
                pat=tuple(int(v=='R') for v in head[pos+1:pos+1+K])
                for shift,base in ((1,b),(-1,B)):
                    lev=q+shift
                    if s>=max(P['at'](l,r,base,q,hR,pat,shift),4*b+2-(amax-s)-lev,
                              2*j+4*(x-B)+x+(amax-s)+lev+3):poss.add(lev)
            survivors=[seq for seq,hits in outers[b,B] if poss<=hits]
            if not survivors:continue
            left=s+h-1-Y;num=places.count(OVER)
            ways=comb(left-OVER+num,num) if num else 1
            amount+=ways*len(survivors)
            if amount>maximum:return maximum+1,[]
            if not want:continue
            fixed=tuple(v for v in places if v<OVER)
            for end in combinations_with_replacement(range(OVER,left+1),num):
                actual=fixed+end
                inner=''.join('R'*actual.count(i)+('L' if i<left else '') for i in range(left+1))
                rows.extend(a+' '+inner for a in survivors)
    return amount,rows

def schedules(s):
    n=4*s-1;tables=portfolio['pair_tables'](n);rows=[]
    for name in ('shifted neighbor','shifted Bang','shifted O','direct O','Hilton three'):
        table=tables[name]
        if sorted(v for w,g,_ in table for v in (w,g,w-g))!=list(range(1,3*n))+[3*n+1]:raise ValueError('spectrum')
        for turn,_ in portfolio['schedules'](n,table,0):
            ww=[w-int(ii==turn) for ii,(w,g,_) in enumerate(table)]
            if ww[0]!=3*n+1 or any(u<=v for u,v in zip(ww,ww[1:])) or (turn>=0 and table[turn][1]!=1):raise ValueError('schedule')
            rows.append(' '.join(str(v) for ii,(w,g,_) in enumerate(table) for v in (ww[ii],-1 if ii==turn else g)))
    return rows

def rows(s):
    n=4*s-1;res=[];seen=set()
    for table in portfolio['pair_tables'](n).values():
        base=[(w,g) for w,g,_ in table]
        for i in range(1,n):
            signs=tuple(sorted(((w-g,-g) if k==i else (w,g) for k,(w,g) in enumerate(base)),reverse=True))
            if signs in seen:continue
            seen.add(signs)
            spec=sorted(a for w,g in signs for a in (abs(g),w,w-g))
            if spec!=list(range(1,3*n))+[3*n+1] or signs[0][0]!=(3*n+1) or len(set(w for w,_ in signs))!=n:raise ValueError('turned spectrum')
            res.append(' '.join(str(v) for item in signs for v in item))
    return res
