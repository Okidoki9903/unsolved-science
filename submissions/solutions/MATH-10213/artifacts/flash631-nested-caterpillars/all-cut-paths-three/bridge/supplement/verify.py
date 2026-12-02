"""Verify every additional cell against the original two-pivot inventory."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
import json,os,re,subprocess
HERE=Path(__file__).resolve().parent
def require(ok,msg):
    if not ok:raise ValueError(msg)
def main():
    cli=ArgumentParser();cli.add_argument('mode',choices=('inventory','high','low','mirror'));cli.add_argument('orders',type=int,nargs='*')
    cli.add_argument('--base',type=Path,default=HERE.parent,help='path to the original bridge')
    cli.add_argument('--only',type=int,nargs='+',help='explicit cell indices for partial replay')
    a=cli.parse_args();base=a.base.resolve();old=run_path(str(base/'verify.py'));D=old['load']('donors');B=old['load']('banks');Q=old['load']('queries');pair=run_path(str(HERE/'paired.py'))
    src=json.loads((base/'certificate.json').read_bytes());extra=json.loads((HERE/'certificate.json').read_bytes())
    cases=D['cases']();sizes=a.orders or ([35] if a.mode=='mirror' else [int(s) for s,rows in extra.items() if a.mode=='inventory' or (a.mode=='low')==all(v[1]=='boundary' for v in rows)])
    require(set(sizes)<=set(map(int,extra)),'order outside this supplement')
    with TemporaryDirectory() as tmp:
        folder=Path(tmp);encoded=folder/'input.txt'
        if a.mode in ('high','mirror'):
            exe=folder/'Finite.exe';source=HERE/'Finite.cs'
            if os.name=='nt':
                cc=Path(os.environ['WINDIR'])/'Microsoft.NET/Framework64/v4.0.30319/csc.exe'
                subprocess.run([cc,'/nologo','/optimize+','/out:'+str(exe),source],check=True);cmd=[str(exe)]
            else:
                subprocess.run(['mcs','-optimize+','-out:'+str(exe),source],check=True);cmd=['mono',str(exe)]
        if a.mode=='low':cmd=old['compile_cs']('ExtraHalf',folder)
        for s in sizes:
            proofs=extra[str(s)]
            oldcells={i for i,lo,hi,*_ in src['symbolic']+src['prefix'] if lo<=s<=hi}
            needs=[i for i,(_,l,r) in enumerate(cases) if i not in oldcells and s<min(D['sufficient'](l,r),D['sufficient'](r,l))]
            require(needs==[row[0] for row in proofs],('coverage gap',s))
            if a.mode=='inventory':print(s,dict(Counter(v[1] for v in proofs)),flush=True);continue
            schedules=B['schedules'](s);tally=Counter()
            if a.mode=='mirror':
                require(s==35 and a.only is None,'mirror control uses s=35, cell 11')
                _,l,r=cases[11];require(l==r,'symmetric record')
                n,words=B['bank'](s,l,r,125000,True);require(n==len(words)==len(set(words))==8856,'symmetric bank')
                lines=[s,n,*words,n,*words,len(schedules),*schedules]
                encoded.write_text('\n'.join(map(str,lines))+'\n',encoding='ascii')
                out=subprocess.check_output([*cmd,encoded,'mirror'],text=True).strip()
                require(out=='s=35 banks=8856,8856 labeled=39218796 unmatched=0 terminal=75078',out)
                print(out,flush=True);continue
            if a.mode=='low':
                basic=folder/'basic.txt';ex=folder/'single.txt';basic.write_text('\n'.join(schedules)+'\n',encoding='ascii');ex.write_text('\n'.join(B['rows'](s))+'\n',encoding='ascii')
            for row_number,(i,mode,*expected) in enumerate(proofs):
                if a.only and i not in a.only:continue
                _,l,r=cases[i]
                if mode=='boundary':
                    require(a.mode=='low','wrong command for low order')
                    result=subprocess.check_output([*cmd,str(s),','.join(map(str,l)),','.join(map(str,r)),'1000000',basic,'300000',ex],text=True).splitlines()[-1]
                    v={key:int(val) for key,val in re.findall(r'(\w+)=(\d+)',result)}
                    half=lambda t:comb(s-t[0]-1,t[1]-(1-t[3]))*comb(s+t[0]-2,t[2])
                    require(v['halves']==half(l)+(half(r) if l!=r else 0) and v['pairs']==expected[0] and v['untested']==v['misses']==0,(s,i,result))
                    tally['compatible half pairs']+=v['pairs']
                elif mode=='integer':
                    stages=['counts','O','Bang','direct','neighbor'];families=stages[1:stages.index(expected[0])+1]
                    status,_,_=Q['solve'](l,r,s,s,8,families,120);require(status=='unsat',(s,i,status))
                else:
                    require(a.mode=='high','wrong command for high order')
                    l,r=min(((l,r),(r,l)),key=lambda terms:terms[1][2])
                    na,A=B['bank'](s,l,r,125000,True)
                    if na:nb,V=(na,A) if l==r else B['bank'](s,r,l,125000,True)
                    else:nb,V=0,[]
                    if mode=='empty':require(na*nb==0,(s,i,na,nb))
                    else:
                        require(na==len(A) and nb==len(V),'unexpanded positive bank')
                        require(na*nb==expected[0],(s,i,na,nb,expected))
                        data=[];arg=[]
                        if mode=='paired':
                            bank=B['P']['bank']
                            g=pair['classes'](bank,s,l,r,A);h=g if l==r else pair['classes'](bank,s,r,l,V);x=list(g);y=list(h)
                            jobs=[];total=0
                            for ix,jy in product(range(len(x)),range(len(y))):
                                X,Y=x[ix],y[jy]
                                if pair['compare'](X,Y) or pair['compare'](Y,X):continue
                                jobs.append(f'{ix} {jy}');total+=len(g[X])*len(h[Y])
                            require(total==expected[1],(s,i,total,expected))
                            form=lambda group,keys:[f'{w} {k}' for k,label in enumerate(keys) for w in group[label]]
                            A=form(g,x);V=form(h,y);data=[len(jobs),*jobs];arg=['groups']
                        else:require(mode=='full','unknown clause');total=na*nb
                        if total:
                            lines=[s,na,*A,nb,*V,*data,len(schedules),*schedules]
                            encoded.write_text('\n'.join(map(str,lines))+'\n',encoding='ascii')
                            result=subprocess.check_output([*cmd,encoded,*arg],text=True).strip()
                            require(result==f's={s} banks={na},{nb} labeled={total} unmatched=0 terminal={expected[-1]}',(s,i,result))
                            tally['whole-word matches']+=total;tally['terminal repairs']+=expected[-1]
                        tally['bank pairs']+=na*nb
                tally[mode]+=1
                if row_number%25==24:print(f's={s} checked through row {row_number}',flush=True)
            print(s,dict(tally),flush=True)
if __name__=='__main__':main()
