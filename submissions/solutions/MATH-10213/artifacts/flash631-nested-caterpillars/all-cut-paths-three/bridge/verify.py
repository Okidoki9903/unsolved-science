"""Replay the finite interval proofs, donor choices, signed banks and boundary matchings."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path
from tempfile import TemporaryDirectory
import json
import os
import re
import subprocess

HERE=Path(__file__).resolve().parent
def load(name):return run_path(str(HERE/(name+'.py')))
def require(ok,message):
    if not ok:raise ValueError(message)
def summary(key,data):print(json.dumps({key:data},sort_keys=True),flush=True)
def compile_cs(name,folder):
    source=HERE/(name+'.cs'); exe=folder/(name+'.exe')
    if os.name=='nt':
        csc=Path(os.environ['WINDIR'])/'Microsoft.NET/Framework64/v4.0.30319/csc.exe'
        subprocess.run([csc,'/nologo','/optimize+','/out:'+str(exe),source],check=True)
        return [str(exe)]
    subprocess.run(['mcs','-optimize+','-out:'+str(exe),source],check=True)
    return ['mono',str(exe)]

def inventory(cert,cases,d):
    targets={}
    for i,(_,l,r) in enumerate(cases):
        cut=min(d['sufficient'](l,r),d['sufficient'](r,l))
        targets[i]={s for s in (16,*range(38,cut)) if s<cut}
    for i,a,b,*_ in cert['symbolic']+cert['prefix']:targets[i]-=set(range(a,b+1))
    for s,i,*_ in cert['finite']:targets[i].discard(s)
    for i in cert['boundary16']:targets[i].discard(16)
    require(not any(targets.values()),'gap in certified order inventory')
    require(len(cases)==759 and sum(1+(l!=r) for _,l,r in cases)==1468,'four-piece inventory')
    require(max(min(d['sufficient'](l,r),d['sufficient'](r,l)) for _,l,r in cases)==70,'two-pivot cutoff')
    summary('proof inventory',{k:len(v) for k,v in cert.items()})

def query(cert,cases,args):
    q=load('queries');stages=['counts','O','Bang','direct','neighbor']
    passed=0
    for row,(i,a,b,stage,signed) in enumerate(cert['symbolic']):
        if not args.start<=row<args.stop:continue
        _,l,r=cases[i];fams=stages[1:stages.index(stage)+1]
        for sec in dict.fromkeys((min(2,args.seconds),min(4,args.seconds),args.seconds)):
            result,used,word=q['solve'](l,r,a,b,sec,fams,max(20,5*sec),q['restrict'] if signed else None)
            if result in ('sat','unsat'):break
        require(result=='unsat',(row,i,a,b,stage,result,used,word))
        passed+=1
        if passed<=3 or passed%25==0:print(f'interval queries passed {passed}, last row {row}',flush=True)
    summary('UNSAT queries',passed)

def prefix(cert,cases):
    p=load('prefixes')
    for i,a,b,u,k,parity in cert['prefix']:
        _,l,r=cases[i]
        require(not parity or a==b,'parity span')
        orders=sorted(((l,r),(r,l)),key=lambda item:item[1][2])
        require(any(not p['outcomes'](left,right,a,u,k,parity) for left,right in orders if right[2]<=5),(i,a,b))
    summary('empty signed prefix tests',len(cert['prefix']))

def full43(b,s,l,r):
    j,x,y,f=l;h,X,Y,F=r;p=s-j
    table=b['P']['outcomes'](l,r,s,8,3,True);half=[]
    for exc in combinations(range(1,p),x-(1-f)):
        holes=set(exc) if f else {0,*exc}
        outer=''.join('R' if z in holes else 'L' for z in range(p))
        key=(outer[:outer.index('LL')].count('R'),outer[:outer.rindex('LL')].count('R'))
        for places in table.get(key,()):
            require(13 not in places,'unexpected overflow in special bank')
            count=s+h-1-Y
            inner=''.join('R'*places.count(i)+('L' if i<count else '') for i in range(count+1))
            half.append(outer+' '+inner)
    require(len(half)==780,'special order-43 bank')
    return len(half),half

def finite(cert,cases):
    b=load('banks');totals=Counter();repairs=Counter()
    with TemporaryDirectory() as tmp:
        folder=Path(tmp);cmd=compile_cs('Finite',folder);path=folder/'input.txt'
        for s,i,n,t in cert['finite']:
            _,l,r=cases[i];special=s==43
            get=lambda l,r:full43(b,s,l,r) if special else b['bank'](s,l,r,50000,True)
            nl,left=get(l,r)
            if nl:
                nr,right=(nl,left) if l==r else get(r,l)
            else:nr,right=0,[]
            require(nl*nr==n,(s,i,nl,nr,n))
            if not n:continue
            require(nl==len(left) and nr==len(right),'unexpanded positive bank')
            rows=b['schedules'](s)
            path.write_text('\n'.join(map(str,[s,nl,*left,nr,*right,len(rows),*rows]))+'\n',encoding='ascii')
            res=subprocess.check_output([*cmd,path],text=True).strip()
            require(res==f's={s} banks={nl},{nr} labeled={n} unmatched=0 terminal={t}',(s,i,res))
            totals[s]+=n;repairs[s]+=t
    summary('full labels and terminal repairs',{s:[totals[s],repairs[s]] for s in range(38,44)})

def boundary(cert,cases,args):
    b=load('banks');s=16;totals=Counter()
    with TemporaryDirectory() as tmp:
        folder=Path(tmp);cmd=compile_cs('ExtraHalf',folder)
        basic=folder/'basic.txt';extra=folder/'single.txt'
        basic.write_text('\n'.join(b['schedules'](s))+'\n',encoding='ascii')
        extra.write_text('\n'.join(b['rows'](s))+'\n',encoding='ascii')
        for row,i in enumerate(cert['boundary16']):
            if not args.start<=row<args.stop:continue
            _,l,r=cases[i]
            def halves(t):
                j,x,y,f=t
                return comb(s-j-1,x-(1-f))*comb(s+j-2,y)
            expected=halves(l)+(halves(r) if l!=r else 0)
            res=subprocess.check_output([*cmd,str(s),','.join(map(str,l)),','.join(map(str,r)),'400000',basic,'220000',extra],text=True).strip()
            vals={k:int(v) for k,v in re.findall(r'(\w+)=(\d+)',res)}
            require(vals.get('untested')==vals.get('misses')==0 and vals.get('halves')==expected,(i,expected,res))
            for k in ('pairs','residual','donors','turned'):totals[k]+=vals[k]
            totals['completed records']+=1
            if totals['completed records']%10==0:print(f'boundary records {totals["completed records"]}',flush=True)
    summary('order 16',totals)

def main():
    p=ArgumentParser();p.add_argument('mode',choices=('inventory','examples','symbolic','prefix','finite','boundary','control'))
    p.add_argument('--start',type=int,default=0);p.add_argument('--stop',type=int,default=10000)
    p.add_argument('--seconds',type=int,default=16,help='time limit per Z3 check; unknown fails')
    args=p.parse_args();cert=json.loads((HERE/'certificate.json').read_bytes())
    d=load('donors');cases=d['cases']()
    if args.mode=='inventory':inventory(cert,cases,d)
    if args.mode=='control':
        with TemporaryDirectory() as tmp:
            folder=Path(tmp);cmd=compile_cs('ExtraHalf',folder);src=folder/'tables.txt'
            src.write_text('\n'.join(load('banks')['schedules'](16))+'\n',encoding='ascii')
            answer=subprocess.check_output([*cmd,'16',src],text=True).strip()
            require(answer=='s=16 literal matches=16592 misses=33388 agreement=49980',answer)
            print(answer)
    if args.mode=='examples':summary('literal donors',load('pivot_examples')['replay']())
    if args.mode=='symbolic':query(cert,cases,args)
    if args.mode=='prefix':prefix(cert,cases)
    if args.mode=='finite':finite(cert,cases)
    if args.mode=='boundary':boundary(cert,cases,args)
if __name__=='__main__':main()
