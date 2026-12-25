"""Inspect literal graph witnesses from the native full-word matcher."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from random import Random
from runpy import run_path
from tempfile import TemporaryDirectory
import os, subprocess
H=Path(__file__).resolve().parent
HELPER=r"""
    static void Certificate(int[] tab,bool rev,bool comp,int deleted,int cap1,int cap2){
        var rows=new List<string>();int left=0,right=top;
        int[] privateMark=new int[n];for(int v=0;v<=top;v++)if(owner[v]>=0)privateMark[owner[v]]=v;
        int length=(deleted<0?n:n-1);
        for(int i=0;i<length;i++){
            if(i>0){int k=i-1+((deleted>=0&&i-1>=deleted)?1:0);bool go=w[rev?n-2-k:k]^comp;
                if(go)left=right-tab[2*i];else right=left+tab[2*i];}
            rows.Add(left+","+right+","+privateMark[i]);
            if(i==deleted){bool side=w[rev?n-2-deleted:deleted]^comp;rows.Add((side?right:left)+","+cap1+","+cap2);}
        }
        Console.WriteLine(string.Join(" ",rows.ToArray()));
    }
    static int forcedRoute=0;
    public static void Main(string[] args){
        int s=int.Parse(args[0]),c=2*s-1;Setup(s,args[1]);Load(args[2]);string row;
        while((row=Console.ReadLine())!=null){
            ulong a=0,b=0;for(int i=0;i<c;i++){if(row[i]=='L')a|=1UL<<i;if(row[2*c-1-i]=='R')b|=1UL<<i;}
            Console.WriteLine("method "+Full(a,b,c));forcedRoute=(forcedRoute+1)%3;
        }
    }
"""
def main():
    p=ArgumentParser();p.add_argument('--base',type=Path,default=H.parent);p.add_argument('--per-order',type=int,default=150)
    args=p.parse_args();base=args.base.resolve();old=run_path(str(base/'verify.py'));banks=old['load']('banks');D=old['load']('donors')
    adapt=run_path(str(base.parent/'adaptive.py'));metric=adapt['direct']['score'];rand=Random(77933);tot=Counter();cases=D['cases']();negative=0
    text=(H/'Join.cs').read_text(encoding='utf8').split('class Half {')[0].rstrip()
    t=text.index('    static bool Terminal');f=text.rfind('return true;',0,t)
    text=text[:f]+'Certificate(tab,rev,comp,-1,0,0);'+text[f:]
    text=text.replace('if(ok)return true;','if(ok){Certificate(tab,rev,comp,pos,v1,v2);return true;}')
    text=text.replace("foreach(var table in tables)if(Match(table,false,false)","if(forcedRoute==0)foreach(var table in tables)if(Match(table,false,false)").replace("if(Repair())return 2;","if(forcedRoute!=2&&Repair())return 2;")
    with TemporaryDirectory() as tmp:
        folder=Path(tmp);source=folder/'Probe.cs';source.write_text(text[:-1]+HELPER+'}',encoding='utf8');exe=folder/'Probe.exe'
        if os.name=='nt':
            cc=Path(os.environ['WINDIR'])/'Microsoft.NET/Framework64/v4.0.30319/csc.exe'
            subprocess.run([cc,'/nologo','/optimize+','/out:'+str(exe),source],check=True);cmd=[str(exe)]
        else:
            subprocess.run(['mcs','-optimize+','-out:'+str(exe),source],check=True);cmd=['mono',str(exe)]
        for s in (18,20,22,24,26,28,30):
            rb=folder/'rows.txt';rt=folder/'turns.txt';rb.write_text('\n'.join(banks['schedules'](s))+'\n',encoding='ascii');rt.write_text('\n'.join(banks['rows'](s))+'\n',encoding='ascii')
            words=[]
            for j in range(args.per_order):
                _,l,r=cases[(11,63,113,189,259,264,282,368)[j%8]]
                words.append(adapt['half'](s,l,rand)+adapt['half'](s,r,rand)[::-1].translate(adapt['flip']))
            lines=subprocess.check_output([*cmd,str(s),rb,rt],input='\n'.join(words)+'\n',text=True).splitlines()
            graph=None;seen=0
            for line in lines:
                if not line.startswith('method '):
                    if graph is not None:raise ValueError('duplicate graph record')
                    graph=[tuple(map(int,v.split(','))) for v in line.split()];continue
                method=int(line.split()[1]);w=words[seen];seen+=1
                if bool(method)!=(graph is not None):raise ValueError('missing graph witness')
                if graph is not None:
                    mx=12*s-2
                    if mx-1 in {v for tr in graph for v in tr}:graph=[tuple(mx-v for v in tr) for tr in graph]
                    metric(s,w,graph)
                    if seen==1:
                        bad=graph.copy();v=bad[0];bad[0]=(v[0],v[0],v[2])
                        try:metric(s,w,bad)
                        except ValueError:negative+=1
                        else:raise ValueError("duplicate vertex was accepted")
                tot[method]+=1;graph=None
            if graph is not None or seen!=len(words):raise ValueError('missing terminal record')
    if min(tot[k] for k in (1,2,3))==0 or negative!=7:raise ValueError("unexercised labeling methods")
    print(dict(tot),"corruptions rejected",negative)
if __name__=='__main__':main()