"""Replay the residual fixed-order cells using the four-piece matching test."""
import argparse
from array import array
from collections import Counter
from functools import lru_cache
from math import comb
import json
import os
from pathlib import Path
import re
from runpy import run_path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
flip=str.maketrans('LR','RL')
def encode(word):return int(''.join('1' if ch=='L' else '0' for ch in reversed(word)),2)
def write(s,l,r,rows,f):
    f.write(struct.pack('<i',len(rows)));a=s+l[2]-l[0]-l[1]
    for word in rows:
        A,C=word.split();v=encode(A);w=encode(C[::-1].translate(flip))<<(s-r[0]);gaps=tuple(map(len,C.split('R')))
        offers=pair['requirements'](bank['P']['bank'],s,l,r,pair['outer_record'](A,a),C)
        f.write(struct.pack('<QQBB',v,w,len(offers),len(gaps)));f.write(bytes(min(255,k) for k in offers));f.write(bytes(gaps))
@lru_cache(None)
def offer_flags(s,l,r):
    j,x,y,f=l;h,X,Y,F=r;k=y-j-x;delta=k-(Y-h-X);data=array('H',[0])*((x+1)*17*(Y+1)*16)
    # A bit marks a safe anchor count. The exact first-piece walk and availability
    # of a long R run in the partner are checked by the native caller.
    for base in range(x+1):
        for q in range(max(1,-delta),17):
            if s<max(12,j+2*x+2,2*j+x+k+q+2):continue
            for hR in range(Y+1):
                rr=q+hR-1;rem=Y-hR;v=k-1+q+f;z=k+q+base+2
                for code in range(1,16):
                    pat=tuple(map(int,bin(code)[3:]))
                    if sum(pat)>rem:continue
                    mask=0
                    for free in range(y+1):
                        val=bank['P']['bank'](z,q+free,rr,rem,pat)
                        if val is None:continue
                        last,depth,upper,_=val
                        if s>=max(v+upper+2,depth+1,rr+depth-h+3,(depth+last+4)//2,last+3,
                                  rr+2,k+q-delta+3,(depth+delta+rr-k-q-2)//3+1):mask|=1<<free
                    data[(((base*17+q)*(Y+1)+hR)*16)+code]=mask
    if sys.byteorder!='little':data.byteswap()
    return struct.pack('<i',len(data))+data.tobytes()

def build(folder):
    source=HERE/'Join.cs';exe=folder/'Join.exe'
    if os.name=='nt':
        compiler=Path(os.environ['WINDIR'])/'Microsoft.NET/Framework64/v4.0.30319/csc.exe'
        subprocess.run([compiler,'/nologo','/warn:0','/optimize+','/out:'+str(exe),source],check=True)
        return [str(exe)]
    subprocess.run(['mcs','-optimize+','-out:'+str(exe),source],check=True)
    return ['mono',str(exe)]

def main():
    global bank,pair
    parser=argparse.ArgumentParser()
    parser.add_argument('orders',type=int,nargs='+')
    parser.add_argument('--base',type=Path,default=HERE.parent,help='original bridge directory')
    parser.add_argument('--supplement',type=Path,default=HERE.parent/'supplement')
    parser.add_argument('--only',type=int,nargs='+')
    parser.add_argument('--bank-limit',type=int,default=230000)
    parser.add_argument('--inventory',action='store_true',help='check the complete cell list against the original proof')
    parser.add_argument('--control',action='store_true')
    parser.add_argument('--recorded',action='store_true',help='use the methods indexed in the original census')
    args=parser.parse_args()
    base=args.base.resolve();source=run_path(str(base/'verify.py'));bank=source['load']('banks');donors=source['load']('donors')
    pair=run_path(str(args.supplement.resolve()/'paired.py'))
    replay=run_path(str(HERE/'recorded.py'))['replay'];compilers={}
    parent=json.loads((base/'certificate.json').read_bytes());cases=donors['cases']()
    with TemporaryDirectory() as tmp:
        folder=Path(tmp);cmd=[] if args.inventory else build(folder);basic=folder/'rows.txt';turn=folder/'turns.txt';dat=folder/'bank.bin'
        for s in args.orders:
            if not 18<=s<=31:raise ValueError('this checker covers only s=18..31')
            covered={i for i,lo,hi,*_ in parent['symbolic']+parent['prefix'] if lo<=s<=hi}
            need=[i for i,(_,l,r) in enumerate(cases) if i not in covered and min(donors['sufficient'](l,r),donors['sufficient'](r,l))>s]
            index=json.loads((HERE/'index.json').read_bytes())[str(s)]
            by_id={row[0]:row for row in index}
            if [r[0] for r in index]!=need:raise ValueError(('incomplete index',s))
            if args.inventory:
                print(s,len(need),dict(Counter(row[1] for row in index)),flush=True)
                continue
            if args.only and not set(args.only)<=set(need):raise ValueError('requested cell is outside this fixed-order residual list')
            basic.write_text('\n'.join(bank['schedules'](s))+'\n',encoding='ascii');turn.write_text('\n'.join(bank['rows'](s))+'\n',encoding='ascii')
            evidence=Counter()
            for i in (args.only or need):
                _,l,r=cases[i]
                def half_count(rec):
                    j,x,y,f=rec
                    return comb(s-j-1,x-(1-f))*comb(s+j-2,y)
                if half_count(l)*half_count(r)>=2**63:raise OverflowError("cell exceeds the native integer range")
                mode=by_id[i][1]
                if args.recorded and not args.control and mode in ('physical','whole','integer'):
                    out=replay(by_id[i],s,i,l,r,source,bank,base,args.supplement.resolve(),folder,basic,turn,compilers,half_count)
                    print(s,i,mode,out,flush=True);evidence[mode]+=1;continue
                na,A=bank['bank'](s,l,r,args.bank_limit,True);nb,V=(na,A) if l==r else bank['bank'](s,r,l,args.bank_limit,True)
                if na*nb==0:
                    evidence['empty']+=1;print(s,i,'empty signed bank',flush=True);continue
                wildA=na!=len(A);wildB=nb!=len(V)
                if args.control:
                    if wildA or wildB:raise ValueError('control needs both signed banks')
                    A=A[::max(1,len(A)//80)][:100];V=V[::max(1,len(V)//80)][:100]
                with dat.open('wb') as f:
                    for u,v,entries,wild in ((l,r,A,wildA),(r,l,V,wildB)):
                        if wild:f.write(struct.pack('<i',-1))
                        else:write(s,u,v,entries,f)
                    for u,v,flag in ((l,r,wildA),(r,l,wildB)):
                        f.write(offer_flags(s,u,v) if flag or args.control else struct.pack('<i',0))
                out=subprocess.check_output([*cmd,str(s),','.join(map(str,l)),','.join(map(str,r)),'1000000000',basic,turn,'1000000000',dat,*(['control'] if args.control else [])],text=True)
                nums={k:int(v) for k,v in re.findall(r'([A-Za-z-]+)=(-?\d+)',out)}
                if args.control:
                    if nums['direct-compatible']+nums['direct-excluded']!=len(A)*len(V) or nums['validated-donor-vectors']!=len(A)+len(V):raise ValueError((s,i,out))
                elif nums.get('untested')!=0 or nums.get('misses')!=0 or nums['signedDonors']+nums['labeled']!=nums['joined']:raise ValueError((s,i,out))
                if not args.control and (s,i)==(23,113):
                    fields=('physical','joined','signedDonors','labeled','donors','turned')
                    if [nums[k] for k in fields]!=by_id[i][2:]:raise ValueError(('last cell tally',out))
                print(s,i,' '.join(out.splitlines()),flush=True);evidence['checked']+=1
            print('covered cells',s,dict(evidence),'of',len(need),flush=True)

if __name__=='__main__':main()