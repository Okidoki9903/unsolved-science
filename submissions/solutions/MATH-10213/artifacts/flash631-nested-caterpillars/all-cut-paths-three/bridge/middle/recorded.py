"""Replay the whole-bank, fixed-order integer and original physical-half methods."""
from array import array
from pathlib import Path
import os,re,subprocess,sys
def compiler(source,exe):
    if os.name=='nt':
        csc=Path(os.environ['WINDIR'])/'Microsoft.NET/Framework64/v4.0.30319/csc.exe'
        subprocess.run([csc,'/nologo','/warn:0','/optimize+','/out:'+str(exe),source],check=True)
        return [str(exe)]
    subprocess.run(['mcs','-optimize+','-out:'+str(exe),source],check=True)
    return ['mono',str(exe)]
def dump(stream,s,l,r,b):
    n,rows=b['bank'](s,l,r,360000,True)
    if n!=len(rows):
        stream.write((-1).to_bytes(4,'little',signed=True));return
    stream.write(n.to_bytes(4,'little',signed=True));m=array('Q')
    for line in rows:
        for segment in line.split():
            v=0
            for i,ch in enumerate(segment):
                if ch=='L':v+=1<<i
            m.append(v)
    if sys.byteorder!='little':m.byteswap()
    m.tofile(stream)
def physical_compiler(base,folder):
    file=base/'ExtraHalf.cs';t=file.read_text(encoding='utf8')
    one='ulong take=bits&(~bits+1);bits^=take;residualCount++;'
    if t.count(one)!=1:raise ValueError('native hook')
    t=t.replace(one,'''ulong take=bits&(~bits+1);bits^=take;int j=(k<<6)+BitIndex(take);
                    if(Certified(a[i],b[j])){signedCount++;continue;}residualCount++;''').replace('int j=(k<<6)+BitIndex(take);int val=Check.Full(a[i],b[j],c);','int val=Check.Full(a[i],b[j],c);')
    t=t.replace('    static int BitIndex(','''    static int p0,p1;static long signedCount;
    static Dictionary<ulong,HashSet<ulong>> bank0,bank1;
    static Dictionary<ulong,HashSet<ulong>> ReadWords(BinaryReader rd){
        int n=rd.ReadInt32();if(n<0)return null;
        var bank=new Dictionary<ulong,HashSet<ulong>>();
        for(int i=0;i<n;i++){ulong first=rd.ReadUInt64(),third=rd.ReadUInt64();
            HashSet<ulong> inners;if(!bank.TryGetValue(first,out inners)){inners=new HashSet<ulong>();bank.Add(first,inners);}
            if(!inners.Add(third))throw new Exception("duplicate bank entry");}
        return bank;
    }
    static bool Absent(Dictionary<ulong,HashSet<ulong>> bank,ulong f,ulong g,int w0,int w1){
        if(bank==null)return false;HashSet<ulong> inners;
        if(!bank.TryGetValue(f&((1UL<<w0)-1),out inners))return true;
        ulong third=0;for(int i=c-1;i>=w1;i--)if(((g>>i)&1)==0)third |= 1UL<<(c-1-i);
        return !inners.Contains(third);
    }
    static bool Certified(ulong a,ulong b){return Absent(bank0,a,b,p0,p1)||Absent(bank1,b,a,p1,p0);}
    static int BitIndex(''').replace('int classCap=int.Parse(args[5]);','''p0=s-a[0];p1=s-b[0];
        using(var rd=new BinaryReader(File.OpenRead(args[7]))){bank0=ReadWords(rd);bank1=ReadWords(rd);}
        int classCap=int.Parse(args[5]);''').replace('turned={10}"','turned={10} signed={11}"').replace('timeLimitSkip,memorySkip,extraWins);','timeLimitSkip,memorySkip,extraWins,signedCount);')
    f=folder/'Source.cs';f.write_text(t,encoding='utf8');return compiler(f,folder/'Replay.exe')

def replay(row,s,i,l,r,source,banks,base,sup,folder,basic,turn,cache,half_count):
    mode=row[1]
    if mode=='integer':
        q=source['load']('queries');stages=['counts','O','Bang','direct','neighbor'];families=stages[1:stages.index(row[2])+1]
        answer,_,_=q['solve'](l,r,s,s,8,families,120)
        if answer!='unsat':raise ValueError((s,i,answer))
        return answer
    if mode=='whole':
        if mode not in cache:cache[mode]=compiler(sup/'Finite.cs',folder/'Finite.exe')
        na,A=banks['bank'](s,l,r,360000,True);nb,B=(na,A) if l==r else banks['bank'](s,r,l,360000,True)
        if na!=len(A) or nb!=len(B) or na*nb!=row[2]:raise ValueError((s,i,na,nb))
        schedules=basic.read_text(encoding='ascii').splitlines();meta=folder/'whole.txt'
        meta.write_text('\n'.join(map(str,[s,na,*A,nb,*B,len(schedules),*schedules]))+'\n',encoding='ascii')
        out=subprocess.check_output([*cache[mode],meta],text=True).strip()
        if f'labeled={row[2]} unmatched=0 terminal={row[3]}' not in out:raise ValueError((s,i,out))
        return out
    if mode=='physical':
        if mode not in cache:cache[mode]=physical_compiler(base,folder)
        meta=folder/'physical.bin'
        with meta.open('wb') as f:dump(f,s,l,r,banks);dump(f,s,r,l,banks)
        out=subprocess.check_output([*cache[mode],str(s),','.join(map(str,l)),','.join(map(str,r)),'1000000000',basic,'400000',turn,meta],text=True).splitlines()[-1]
        nums={key:int(v) for key,v in re.findall(r'(\w+)=(\d+)',out)}
        if nums.get('pairs')!=row[2] or nums.get('untested')!=0 or nums.get('misses')!=0 or nums.get('halves')!=half_count(l)+(half_count(r) if l!=r else 0):raise ValueError((s,i,out))
        return out
    raise ValueError('unknown certificate type')